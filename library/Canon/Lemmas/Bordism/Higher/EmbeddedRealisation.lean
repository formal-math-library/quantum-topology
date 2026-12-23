import Canon.Bordism.Higher.Comparison
import Canon.Lemmas.Bordism.Higher.BoxVertex
import Canon.Lemmas.Bordism.Higher.Cup
import Canon.Lemmas.Bordism.Higher.EmbeddedCopies
import Canon.Lemmas.Bordism.Higher.EmbeddedImage
import Canon.Lemmas.Bordism.Unoriented.Collar
import Canon.Lemmas.Manifold.CollarFunction
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# Every bordism is a slab, with prescribed ends

Let `W` be a bordism from `M` to `N`, let `M` and `N` be embedded in one space `ℝ^r` and let
`c + 4 ≤ c'` be two heights. Then `W` embeds as the slab of a morphism of the bordisms cut along
one direction, over whose first interval the manifold is `M` times an interval around `c` and
over whose second interval it is `N` times an interval around `c'`, each in the given place. The
height is affine in the two collar coordinates near the ends, and the coordinates transverse to
the ends come from a cutoff of the collars and from an embedding of `W` in a Euclidean space.

## Main results

* `HigherBord.exists_isEmbeddedBordism_of_embeddings`.
-/

open CategoryTheory Opposite Simplicial Set Function
open scoped Manifold ContDiff

noncomputable section

namespace HigherBord

/-- A smooth function on a collar that vanishes far out extends by zero to a smooth function. -/
theorem contMDiff_extend_collar {E₀ H F G : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E₀ H} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace G] {J : ModelWithCorners ℝ F G} {N : Type*} [TopologicalSpace N]
    [ChartedSpace G N] [CompactSpace N] {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
    [T2Space X] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {col : EuclideanHalfSpace 1 × N → X} (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ col)
    (hinj : Injective col) {f : EuclideanHalfSpace 1 × N → V}
    (hf : ContMDiff ((𝓡∂ 1).prod J) 𝓘(ℝ, V) ∞ f) {R : ℝ}
    (hR : ∀ q, R ≤ Manifold.halfLineCoord q.1 → f q = 0) :
    ContMDiff I 𝓘(ℝ, V) ∞ (extend col f 0) := by
  intro w
  by_cases hw : w ∈ range col
  · obtain ⟨q, rfl⟩ := hw
    have hq := hc q
    refine ((hf.contMDiffAt.comp (col q) hq.localInverse_contMDiffAt) :
      ContMDiffAt I 𝓘(ℝ, V) ∞ (f ∘ hq.localInverse) (col q)).congr_of_eventuallyEq ?_
    filter_upwards [hq.localInverse.open_source.mem_nhds hq.localInverse_mem_source] with w' hw'
    have h4 : col (hq.localInverse w') = w' := hq.localInverse_right_inv hw'
    conv_lhs => rw [← h4]
    exact hinj.extend_apply f 0 _
  · have hcl : IsClosed (col '' {q | Manifold.halfLineCoord q.1 ≤ R}) :=
      Manifold.isClosed_image_halfLineCoord_le hc.contMDiff.continuous R
    refine (contMDiffAt_const (c := (0 : V))).congr_of_eventuallyEq ?_
    filter_upwards [hcl.isOpen_compl.mem_nhds fun ⟨q, _, h⟩ => hw ⟨q, h⟩] with w' hw'
    by_cases h : ∃ q, col q = w'
    · obtain ⟨q, rfl⟩ := h
      rw [hinj.extend_apply]
      exact hR q (le_of_lt (not_le.1 fun hle => hw' ⟨q, hle, rfl⟩))
    · exact extend_apply' f (0 : X → V) _ h

/-- The differential of the coordinate of the half line is the coordinate projection. -/
theorem hasMFDerivAt_halfLineCoord (p : EuclideanHalfSpace 1) :
    HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℝ) Manifold.halfLineCoord p
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) := by
  refine ⟨Manifold.continuous_halfLineCoord.continuousAt, ?_⟩
  have key : ∀ q : EuclideanHalfSpace 1,
      writtenInExtChartAt (𝓡∂ 1) 𝓘(ℝ, ℝ) p Manifold.halfLineCoord ((𝓡∂ 1) q) =
        (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) ((𝓡∂ 1) q) := by
    intro q
    simp only [writtenInExtChartAt, extChartAt, chartAt_self_eq, mfld_simps]
    rfl
  have hpt : extChartAt (𝓡∂ 1) p p = (𝓡∂ 1) p := by
    simp only [extChartAt, chartAt_self_eq, mfld_simps]
  rw [hpt]
  refine (ContinuousLinearMap.hasFDerivAt _).hasFDerivWithinAt.congr ?_ (key p)
  rintro x ⟨q, rfl⟩
  exact key q

section

variable {k : ℕ} {M : Unoriented.BordismB.ClosedManifold k} {X : Type}
  [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (k + 1)) X] {r : ℕ}

/-- A map that near a point of a collar is, in the collar coordinates, an embedding of the end
times an affine height has injective differential there. -/
theorem injective_mfderiv_of_eventuallyEq_collar
    {col : EuclideanHalfSpace 1 × M.carrier → X}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 k)) (𝓡∂ (k + 1)) ∞ col)
    {e : M.carrier → Fin r → ℝ} (he : ContMDiff (𝓡 k) 𝓘(ℝ, Fin r → ℝ) ∞ e)
    (hd : ∀ x, Injective (mfderiv (𝓡 k) 𝓘(ℝ, Fin r → ℝ) e x)) {c₀ s : ℝ} (hs : s ≠ 0)
    {Φ : X → (Fin r → ℝ) × ℝ} (hΦ : ContMDiff (𝓡∂ (k + 1)) 𝓘(ℝ, (Fin r → ℝ) × ℝ) ∞ Φ)
    {q : EuclideanHalfSpace 1 × M.carrier}
    (h : ∀ᶠ q' in nhds q, Φ (col q') = (e q'.2, c₀ + s * Manifold.halfLineCoord q'.1)) :
    Injective (mfderiv (𝓡∂ (k + 1)) 𝓘(ℝ, (Fin r → ℝ) × ℝ) Φ (col q)) := by
  obtain ⟨t, x⟩ := q
  let π : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  let De : EuclideanSpace ℝ (Fin k) →L[ℝ] (Fin r → ℝ) := mfderiv (𝓡 k) 𝓘(ℝ, Fin r → ℝ) e x
  let D : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin k) →L[ℝ] (Fin r → ℝ) × ℝ :=
    (De.comp (ContinuousLinearMap.snd ℝ _ _)).prod
      ((s • π).comp (ContinuousLinearMap.fst ℝ _ _))
  have h₂ : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 k)) 𝓘(ℝ, ℝ)
      (fun q' : EuclideanHalfSpace 1 × M.carrier => c₀ + s * Manifold.halfLineCoord q'.1) (t, x)
      ((s • π).comp (ContinuousLinearMap.fst ℝ _ _)) := by
    have ha : HasFDerivAt (fun u : ℝ => c₀ + s * u) (s • ContinuousLinearMap.id ℝ ℝ)
        (Manifold.halfLineCoord t) :=
      ((hasFDerivAt_id _).const_mul s).const_add c₀
    exact ((ha.hasMFDerivAt.comp t (hasMFDerivAt_halfLineCoord t)).comp (t, x)
      (hasMFDerivAt_fst (I := 𝓡∂ 1) (I' := 𝓡 k) (t, x)) :)
  have h₁ : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 k)) 𝓘(ℝ, Fin r → ℝ)
      (fun q' : EuclideanHalfSpace 1 × M.carrier => e q'.2) (t, x)
      (De.comp (ContinuousLinearMap.snd ℝ _ _)) :=
    ((he x).mdifferentiableAt (by simp)).hasMFDerivAt.comp (t, x)
      (hasMFDerivAt_snd (I := 𝓡∂ 1) (I' := 𝓡 k) (t, x))
  have hD : Injective D := by
    intro v w hvw
    obtain ⟨h₃, h₄⟩ := Prod.ext_iff.1 hvw
    refine Prod.ext ?_ (hd x h₃)
    ext i
    rw [Subsingleton.elim i 0]
    exact mul_left_cancel₀ hs h₄
  have h₅ : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 k)) 𝓘(ℝ, (Fin r → ℝ) × ℝ)
      (fun q' : EuclideanHalfSpace 1 × M.carrier =>
        (e q'.2, c₀ + s * Manifold.halfLineCoord q'.1)) (t, x) D :=
    ⟨h₁.1.prodMk h₂.1, h₁.2.prodMk h₂.2⟩
  have h₆ := (h₅.congr_of_eventuallyEq h).mfderiv
  change mfderiv _ _ (Φ ∘ col) (t, x) = D at h₆
  rw [mfderiv_comp (g := Φ) (t, x) ((hΦ _).mdifferentiableAt (by simp))
    ((hc.contMDiff _).mdifferentiableAt (by simp))] at h₆
  let A := (hc (t, x)).mfderivToContinuousLinearEquiv (by simp)
  intro v w hvw
  obtain ⟨v, rfl⟩ := A.surjective v
  obtain ⟨w, rfl⟩ := A.surjective w
  refine congrArg A (hD ?_)
  rw [← h₆]
  simp only [← IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe (hc (t, x)) (by simp)]
  exact hvw

end

/-- A place in `ℝ^r` times an open interval, as a subset of `ℝ^r × ℝ^1`, is a submanifold on
which the height is submersive. -/
theorem exists_isSubmersiveOnAt_of_isSubmanifold {k r : ℕ} {S : Set (Fin r → ℝ)}
    (hS : IsSubmanifold k S) (i : Fin (1 + 0)) (y : (Fin r → ℝ) × (Fin (1 + 0) → ℝ))
    (hy : y.1 ∈ S) :
    IsSubmersiveOnAt (1 + k) (ContinuousLinearMap.fst ℝ (Fin r → ℝ) (Fin (1 + 0) → ℝ) ⁻¹' S)
      ((LinearMap.pi fun m : {m : Fin (1 + 0) // i ≤ m} => LinearMap.proj (m : Fin (1 + 0))) ∘ₗ
        LinearMap.snd ℝ (Fin r → ℝ) (Fin (1 + 0) → ℝ)) ⊤ y := by
  obtain ⟨c, F, hc, hF⟩ := hS y.1 hy
  refine ⟨hy, c, F ∘ _, ?_, hF.comp_linear _ (fun z => ?_), fun _ _ => trivial, fun w _ =>
    ⟨(0, fun j => if h : i ≤ j then w ⟨j, h⟩ else 0), ?_, ?_⟩⟩
  · rw [Module.finrank_fin_fun] at hc
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]
    omega
  · obtain ⟨v, hv⟩ := hF.2.1 z
    exact ⟨(v, 0), hv⟩
  · rw [fderiv_comp_linear hF.1 _ y]
    exact (fderiv ℝ F y.1).map_zero
  · funext j
    show (if h : i ≤ j.1 then w ⟨j.1, h⟩ else 0) = w j
    rw [dif_pos j.2]

/-- Zero followed by zero is zero. -/
theorem append_zero_zero {a b : ℕ} :
    Fin.append (fun _ : Fin a => (0 : ℝ)) (0 : Fin b → ℝ) = 0 := by
  funext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;> simp

/-- Extension by zero to `ℝ^∞` forgets zeros appended at the end. -/
theorem extendZero_append_zero {r n : ℕ} (a : Fin r → ℝ) :
    extendZero (r + n) (Fin.append a 0) = extendZero r a := by
  funext i
  unfold extendZero
  by_cases h : i < r
  · rw [dif_pos h, dif_pos (Nat.lt_add_right n h)]
    exact Fin.append_left a 0 ⟨i, h⟩
  · rw [dif_neg h]
    split
    · next h' =>
      rw [show (⟨i, h'⟩ : Fin (r + n)) = Fin.natAdd r ⟨i - r, by omega⟩ from
        Fin.ext (show i = r + (i - r) by omega)]
      exact Fin.append_right a 0 _
    · rfl

/-- Every bordism embeds as the slab of a morphism of the bordisms cut along one direction with
the two ends in prescribed places at prescribed heights, and with the manifold a product over
the two intervals. -/
theorem exists_isEmbeddedBordism_of_embeddings {k r : ℕ}
    {M N : Unoriented.BordismB.ClosedManifold k} (W : Unoriented.BordismB M N)
    {e : M.carrier → Fin r → ℝ} (he : ContMDiff (𝓡 k) 𝓘(ℝ, Fin r → ℝ) ∞ e) (hei : Injective e)
    (hed : ∀ x, Injective (mfderiv (𝓡 k) 𝓘(ℝ, Fin r → ℝ) e x))
    {e' : N.carrier → Fin r → ℝ} (he' : ContMDiff (𝓡 k) 𝓘(ℝ, Fin r → ℝ) ∞ e')
    (hei' : Injective e') (hed' : ∀ x, Injective (mfderiv (𝓡 k) 𝓘(ℝ, Fin r → ℝ) e' x))
    {c c' : ℝ} (hc : c + 4 ≤ c') :
    ∃ q : (((PBordGamma (1 + k) (1 + 0)).obj (1 : ℕ)).obj (op fun _ => ⦋1⦌)) _⦋0⦌,
      (∃ J : W.carrier → TotalInf (1 + 0) 0, PBordGamma.IsEmbeddedBordism (k := k) q
          (Fin.addNat 0 0) (PBordGamma.midpoint q (Fin.addNat 0 0) 0)
          (PBordGamma.midpoint q (Fin.addNat 0 0) (Fin.last _)) W J ∧
        (∀ x, J (W.inEnd x) = Total.toInf (e x, fun _ => c, ExtSimplex.vertex 0)) ∧
        ∀ y, J (W.outEnd y) = Total.toInf (e' y, fun _ => c', ExtSimplex.vertex 0)) ∧
      PBordGamma.intervals q (Fin.addNat 0 0) = IntSimplex.pair 0 (c - 1 / 4) (c + 1 / 4)
        (c' - 1 / 4) (c' + 1 / 4) (by linarith) (by linarith) (by linarith) (by linarith) ∧
      (∀ z : TotalInf (1 + 0) 0,
        (z ∈ PBordGamma.total q 0 ∧ z.2.1 (Fin.addNat 0 0) < c + 1 / 4) ↔
          (∃ x, z.1 = extendZero r (e x)) ∧
            c - 1 / 4 < z.2.1 (Fin.addNat 0 0) ∧ z.2.1 (Fin.addNat 0 0) < c + 1 / 4) ∧
      ∀ z : TotalInf (1 + 0) 0,
        (z ∈ PBordGamma.total q 0 ∧ c' - 1 / 4 < z.2.1 (Fin.addNat 0 0)) ↔
          (∃ y, z.1 = extendZero r (e' y)) ∧
            c' - 1 / 4 < z.2.1 (Fin.addNat 0 0) ∧ z.2.1 (Fin.addNat 0 0) < c' + 1 / 4 := by
  -- an embedding of `W`
  obtain ⟨p, β₀, hβ₀, hβemb, hβd⟩ := exists_embedding_euclidean_of_compact (I := 𝓡∂ (k + 1))
    (M := W.carrier)
  let Le : EuclideanSpace ℝ (Fin p) ≃L[ℝ] (Fin p → ℝ) := EuclideanSpace.equiv (Fin p) ℝ
  let β : W.carrier → Fin p → ℝ := fun w => Le (β₀ w)
  have hβ : ContMDiff (𝓡∂ (k + 1)) 𝓘(ℝ, Fin p → ℝ) ∞ β :=
    (Le : EuclideanSpace ℝ (Fin p) →L[ℝ] (Fin p → ℝ)).contMDiff.comp hβ₀
  have hβi : Injective β := Le.injective.comp hβemb.injective
  have hβd' : ∀ w, Injective (mfderiv (𝓡∂ (k + 1)) 𝓘(ℝ, Fin p → ℝ) β w) := fun w => by
    have h1 : mfderiv (𝓡∂ (k + 1)) 𝓘(ℝ, Fin p → ℝ) β w =
        (Le : EuclideanSpace ℝ (Fin p) →L[ℝ] (Fin p → ℝ)).comp
          (mfderiv (𝓡∂ (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) β₀ w) :=
      ((Le : EuclideanSpace ℝ (Fin p) →L[ℝ] (Fin p → ℝ)).hasMFDerivAt.comp w
        ((hβ₀ w).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    rw [h1]
    exact Le.injective.comp (hβd w)
  -- the cutoffs
  let χ : ℝ → ℝ := fun t => Real.smoothTransition (3 - t)
  let χ' : ℝ → ℝ := fun t => Real.smoothTransition (2 - t)
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  have hχ' : ContDiff ℝ ∞ χ' :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  have hχ1 : ∀ t, t ≤ 2 → χ t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hχ0 : ∀ t, 3 ≤ t → χ t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hχ'0 : ∀ t, 2 ≤ t → χ' t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hχ'1 : ∀ t, χ' t = 1 ↔ t ≤ 1 := fun t => ⟨fun h => by
    by_contra ht
    exact (Real.smoothTransition.lt_one_of_lt_one (by linarith : 2 - t < 1)).ne h,
    fun ht => Real.smoothTransition.one_of_one_le (by linarith)⟩
  -- the functions on `W`
  set m : ℝ := (c + c') / 2 with hm
  let A : W.carrier → Fin r → ℝ := fun w =>
    extend W.inCollar (fun q => χ (Manifold.halfLineCoord q.1) • e q.2) 0 w +
      extend W.outCollar (fun q => χ (Manifold.halfLineCoord q.1) • e' q.2) 0 w
  let ρ : W.carrier → ℝ := fun w => 1 -
    (extend W.inCollar (fun q => χ' (Manifold.halfLineCoord q.1)) 0 w +
      extend W.outCollar (fun q => χ' (Manifold.halfLineCoord q.1)) 0 w)
  let h : W.carrier → ℝ := fun w => m +
    (extend W.inCollar (fun q => χ (Manifold.halfLineCoord q.1) *
        (c + Manifold.halfLineCoord q.1 - m)) 0 w +
      extend W.outCollar (fun q => χ (Manifold.halfLineCoord q.1) *
        (c' - Manifold.halfLineCoord q.1 - m)) 0 w)
  have hcoord {P : Unoriented.BordismB.ClosedManifold k} : ContMDiff ((𝓡∂ 1).prod (𝓡 k))
      𝓘(ℝ, ℝ) ∞ (fun q : EuclideanHalfSpace 1 × P.carrier => Manifold.halfLineCoord q.1) :=
    Manifold.contMDiff_halfLineCoord.comp contMDiff_fst
  have hA : ContMDiff (𝓡∂ (k + 1)) 𝓘(ℝ, Fin r → ℝ) ∞ A :=
    (contMDiff_extend_collar W.isLocalDiffeomorph_inCollar W.injective_inCollar
      ((hχ.contMDiff.comp hcoord).smul (he.comp contMDiff_snd))
      (R := 3) (fun q hq => by simp [hχ0 _ hq])).add
    (contMDiff_extend_collar W.isLocalDiffeomorph_outCollar W.injective_outCollar
      ((hχ.contMDiff.comp hcoord).smul (he'.comp contMDiff_snd))
      (R := 3) (fun q hq => by simp [hχ0 _ hq]))
  have hρ : ContMDiff (𝓡∂ (k + 1)) 𝓘(ℝ, ℝ) ∞ ρ :=
    contMDiff_const.sub
      ((contMDiff_extend_collar W.isLocalDiffeomorph_inCollar W.injective_inCollar
        (hχ'.contMDiff.comp hcoord) (R := 2) (fun q hq => hχ'0 _ hq)).add
      (contMDiff_extend_collar W.isLocalDiffeomorph_outCollar W.injective_outCollar
        (hχ'.contMDiff.comp hcoord) (R := 2) (fun q hq => hχ'0 _ hq)))
  have hh : ContMDiff (𝓡∂ (k + 1)) 𝓘(ℝ, ℝ) ∞ h := by
    have h₁ : ContDiff ℝ ∞ fun t => χ t * (c + t - m) :=
      hχ.mul ((contDiff_const.add contDiff_id).sub contDiff_const)
    have h₂ : ContDiff ℝ ∞ fun t => χ t * (c' - t - m) :=
      hχ.mul ((contDiff_const.sub contDiff_id).sub contDiff_const)
    exact contMDiff_const.add
      ((contMDiff_extend_collar W.isLocalDiffeomorph_inCollar W.injective_inCollar
        (h₁.contMDiff.comp hcoord) (R := 3) (fun q hq => by simp [hχ0 _ hq])).add
      (contMDiff_extend_collar W.isLocalDiffeomorph_outCollar W.injective_outCollar
        (h₂.contMDiff.comp hcoord) (R := 3) (fun q hq => by simp [hχ0 _ hq])))
  -- their values
  have vin : ∀ q, A (W.inCollar q) = χ (Manifold.halfLineCoord q.1) • e q.2 ∧
      ρ (W.inCollar q) = 1 - χ' (Manifold.halfLineCoord q.1) ∧
      h (W.inCollar q) = m + χ (Manifold.halfLineCoord q.1) *
        (c + Manifold.halfLineCoord q.1 - m) := fun q => by
    have hn : ¬ ∃ q', W.outCollar q' = W.inCollar q := fun ⟨q', hq'⟩ =>
      W.inCollar_ne_outCollar q q' hq'.symm
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [A, ρ, h, W.injective_inCollar.extend_apply, extend_apply' _ _ _ hn]
  have vout : ∀ q, A (W.outCollar q) = χ (Manifold.halfLineCoord q.1) • e' q.2 ∧
      ρ (W.outCollar q) = 1 - χ' (Manifold.halfLineCoord q.1) ∧
      h (W.outCollar q) = m + χ (Manifold.halfLineCoord q.1) *
        (c' - Manifold.halfLineCoord q.1 - m) := fun q => by
    have hn : ¬ ∃ q', W.inCollar q' = W.outCollar q := fun ⟨q', hq'⟩ =>
      W.inCollar_ne_outCollar q' q hq'
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [A, ρ, h, W.injective_outCollar.extend_apply, extend_apply' _ _ _ hn]
  have vno : ∀ w, (¬ ∃ q, W.inCollar q = w) → (¬ ∃ q, W.outCollar q = w) →
      ρ w = 1 ∧ h w = m := fun w hi ho => by
    simp [ρ, h, extend_apply' _ _ _ hi, extend_apply' _ _ _ ho]
  -- heights
  have low : ∀ t : ℝ, 0 ≤ t → c ≤ m + χ t * (c + t - m) ∧ m + χ t * (c + t - m) < c' - 1 / 2 ∧
      (m + χ t * (c + t - m) < c + 1 / 2 → t < 1 / 2 ∧ m + χ t * (c + t - m) = c + t) := by
    intro t ht
    have hb₀ := Real.smoothTransition.nonneg (3 - t)
    have hb₁ := Real.smoothTransition.le_one (3 - t)
    rcases le_or_gt t 2 with h2 | h2
    · rw [hχ1 t h2]
      exact ⟨by linarith, by linarith, fun h' => ⟨by linarith, by ring⟩⟩
    · rcases le_or_gt 3 t with h3 | h3
      · rw [hχ0 t h3]
        exact ⟨by linarith, by linarith, fun h' => by linarith⟩
      · change c ≤ m + Real.smoothTransition (3 - t) * (c + t - m) ∧ _
        exact ⟨by nlinarith, by nlinarith, fun h' => by nlinarith⟩
  have high : ∀ t : ℝ, 0 ≤ t →
      m + χ t * (c' - t - m) ≤ c' ∧ c + 1 / 2 < m + χ t * (c' - t - m) ∧
      (c' - 1 / 2 < m + χ t * (c' - t - m) → t < 1 / 2 ∧ m + χ t * (c' - t - m) = c' - t) := by
    intro t ht
    have hb₀ := Real.smoothTransition.nonneg (3 - t)
    have hb₁ := Real.smoothTransition.le_one (3 - t)
    rcases le_or_gt t 2 with h2 | h2
    · rw [hχ1 t h2]
      exact ⟨by linarith, by linarith, fun h' => ⟨by linarith, by ring⟩⟩
    · rcases le_or_gt 3 t with h3 | h3
      · rw [hχ0 t h3]
        exact ⟨by linarith, by linarith, fun h' => by linarith⟩
      · change m + Real.smoothTransition (3 - t) * (c' - t - m) ≤ c' ∧ _
        exact ⟨by nlinarith, by nlinarith, fun h' => by nlinarith⟩
  have nearIn : ∀ w, h w < c + 1 / 2 → ∃ q, W.inCollar q = w ∧
      Manifold.halfLineCoord q.1 < 1 / 2 ∧ h w = c + Manifold.halfLineCoord q.1 := by
    intro w hw
    by_cases hi : ∃ q, W.inCollar q = w
    · obtain ⟨q, rfl⟩ := hi
      rw [(vin q).2.2] at hw ⊢
      exact ⟨q, rfl, (low _ (Manifold.halfLineCoord_nonneg _)).2.2 hw⟩
    · by_cases ho : ∃ q, W.outCollar q = w
      · obtain ⟨q, rfl⟩ := ho
        rw [(vout q).2.2] at hw
        linarith [(high _ (Manifold.halfLineCoord_nonneg q.1)).2.1]
      · rw [(vno w hi ho).2] at hw
        linarith
  have nearOut : ∀ w, c' - 1 / 2 < h w → ∃ q, W.outCollar q = w ∧
      Manifold.halfLineCoord q.1 < 1 / 2 ∧ h w = c' - Manifold.halfLineCoord q.1 := by
    intro w hw
    by_cases ho : ∃ q, W.outCollar q = w
    · obtain ⟨q, rfl⟩ := ho
      rw [(vout q).2.2] at hw ⊢
      exact ⟨q, rfl, (high _ (Manifold.halfLineCoord_nonneg _)).2.2 hw⟩
    · by_cases hi : ∃ q, W.inCollar q = w
      · obtain ⟨q, rfl⟩ := hi
        rw [(vin q).2.2] at hw
        linarith [(low _ (Manifold.halfLineCoord_nonneg q.1)).2.1]
      · rw [(vno w hi ho).2] at hw
        linarith
  have mem : ∀ w, c ≤ h w ∧ h w ≤ c' := by
    intro w
    constructor <;> by_contra hw <;> push Not at hw
    · obtain ⟨q, -, -, hq⟩ := nearIn w (by linarith)
      linarith [Manifold.halfLineCoord_nonneg q.1]
    · obtain ⟨q, -, -, hq⟩ := nearOut w (by linarith)
      linarith [Manifold.halfLineCoord_nonneg q.1]
  have ρzero : ∀ w, ρ w = 0 →
      (∃ q, W.inCollar q = w ∧ Manifold.halfLineCoord q.1 ≤ 1) ∨
        ∃ q, W.outCollar q = w ∧ Manifold.halfLineCoord q.1 ≤ 1 := by
    intro w hw
    by_cases hi : ∃ q, W.inCollar q = w
    · obtain ⟨q, rfl⟩ := hi
      rw [(vin q).2.1] at hw
      exact .inl ⟨q, rfl, (hχ'1 _).1 (by linarith)⟩
    · by_cases ho : ∃ q, W.outCollar q = w
      · obtain ⟨q, rfl⟩ := ho
        rw [(vout q).2.1] at hw
        exact .inr ⟨q, rfl, (hχ'1 _).1 (by linarith)⟩
      · rw [(vno w hi ho).1] at hw
        exact absurd hw one_ne_zero
  -- the embedding
  let P : (Fin r → ℝ) × (Fin 1 → ℝ) × (Fin p → ℝ) →L[ℝ] (Fin (r + (1 + p)) → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun u => Fin.append u.1 (Fin.append u.2.1 u.2.2)
        map_add' := fun u v => by
          funext i
          refine Fin.addCases (fun a => ?_) (fun b => ?_) i
          · simp
          · refine Fin.addCases (fun a => ?_) (fun b => ?_) b <;> simp
        map_smul' := fun a u => by
          funext i
          refine Fin.addCases (fun a => ?_) (fun b => ?_) i
          · simp
          · refine Fin.addCases (fun a => ?_) (fun b => ?_) b <;> simp }
  let J' : W.carrier → (Fin (r + (1 + p)) → ℝ) × (Fin (1 + 0) → ℝ) := fun w =>
    (P (A w, fun _ => ρ w, ρ w • β w), fun _ => h w)
  have hJ : ContMDiff (𝓡∂ (k + 1)) 𝓘(ℝ, (Fin (r + (1 + p)) → ℝ) × (Fin (1 + 0) → ℝ)) ∞ J' :=
    (P.contMDiff.comp (hA.prodMk_space
      ((contMDiff_pi_space.2 fun _ => hρ).prodMk_space (hρ.smul hβ)))).prodMk_space
      (contMDiff_pi_space.2 fun _ => hh)
  -- projections
  let πA : (Fin (r + (1 + p)) → ℝ) × (Fin (1 + 0) → ℝ) →L[ℝ] (Fin r → ℝ) × ℝ :=
    ((ContinuousLinearMap.pi fun i : Fin r =>
        ContinuousLinearMap.proj (R := ℝ) (Fin.castAdd (1 + p) i)).comp
      (ContinuousLinearMap.fst ℝ _ _)).prod
    ((ContinuousLinearMap.proj (R := ℝ) (Fin.addNat 0 0 : Fin (1 + 0))).comp
      (ContinuousLinearMap.snd ℝ _ _))
  let πρ : (Fin (r + (1 + p)) → ℝ) × (Fin (1 + 0) → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (Fin.natAdd r (Fin.castAdd p (0 : Fin 1)))).comp
      (ContinuousLinearMap.fst ℝ _ _)
  let πβ : (Fin (r + (1 + p)) → ℝ) × (Fin (1 + 0) → ℝ) →L[ℝ] (Fin p → ℝ) :=
    (ContinuousLinearMap.pi fun i : Fin p =>
        ContinuousLinearMap.proj (R := ℝ) (Fin.natAdd r (Fin.natAdd 1 i))).comp
      (ContinuousLinearMap.fst ℝ _ _)
  have prA : ∀ w, πA (J' w) = (A w, h w) := fun w =>
    Prod.ext (funext fun i => Fin.append_left _ _ i) rfl
  have prρ : ∀ w, πρ (J' w) = ρ w := fun w =>
    (Fin.append_right _ _ _).trans (Fin.append_left _ _ _)
  have prβ : ∀ w, πβ (J' w) = ρ w • β w := fun w =>
    funext fun i => (Fin.append_right _ _ _).trans (Fin.append_right _ _ i)
  have hJi : Injective J' := by
    intro w w' hww
    have e₁ : ρ w = ρ w' := by rw [← prρ, ← prρ, hww]
    by_cases hz : ρ w = 0
    · have e₂ : (A w, h w) = (A w', h w') := by rw [← prA, ← prA, hww]
      obtain ⟨eA, eh⟩ := Prod.ext_iff.1 e₂
      rcases ρzero w hz with ⟨q, rfl, hq⟩ | ⟨q, rfl, hq⟩ <;>
        rcases ρzero w' (e₁ ▸ hz) with ⟨q', rfl, hq'⟩ | ⟨q', rfl, hq'⟩
      · simp only [(vin q).1, (vin q').1, (vin q).2.2, (vin q').2.2,
          hχ1 _ (hq.trans one_le_two), hχ1 _ (hq'.trans one_le_two), one_smul, one_mul] at eA eh
        exact congrArg W.inCollar
          (Prod.ext (Manifold.halfLine_ext (by linarith)) (hei eA))
      · simp only [(vin q).2.2, (vout q').2.2,
          hχ1 _ (hq.trans one_le_two), hχ1 _ (hq'.trans one_le_two), one_mul] at eh
        linarith
      · simp only [(vout q).2.2, (vin q').2.2,
          hχ1 _ (hq.trans one_le_two), hχ1 _ (hq'.trans one_le_two), one_mul] at eh
        linarith
      · simp only [(vout q).1, (vout q').1, (vout q).2.2, (vout q').2.2,
          hχ1 _ (hq.trans one_le_two), hχ1 _ (hq'.trans one_le_two), one_smul, one_mul] at eA eh
        exact congrArg W.outCollar
          (Prod.ext (Manifold.halfLine_ext (by linarith)) (hei' eA))
    · have e₃ : ρ w • β w = ρ w' • β w' := by rw [← prβ, ← prβ, hww]
      rw [← e₁] at e₃
      exact hβi (smul_right_injective _ hz e₃)
  have hJd : ∀ w, Injective
      (mfderiv (𝓡∂ (k + 1)) 𝓘(ℝ, (Fin (r + (1 + p)) → ℝ) × (Fin (1 + 0) → ℝ)) J' w) := by
    intro w
    have hdiff := (hJ w).mdifferentiableAt (by simp)
    by_cases hz : ρ w = 0
    · have key : Injective (mfderiv (𝓡∂ (k + 1)) 𝓘(ℝ, (Fin r → ℝ) × ℝ) (πA ∘ J') w) := by
        rcases ρzero w hz with ⟨q, rfl, hq⟩ | ⟨q, rfl, hq⟩
        · refine injective_mfderiv_of_eventuallyEq_collar W.isLocalDiffeomorph_inCollar he hed
            (c₀ := c) one_ne_zero (πA.contMDiff.comp hJ) ?_
          filter_upwards [(isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst)
            continuous_const).mem_nhds (show q ∈ {q' : EuclideanHalfSpace 1 × M.carrier |
              Manifold.halfLineCoord q'.1 < 2} from lt_of_le_of_lt hq one_lt_two)] with q' hq'
          rw [Function.comp_apply, prA, (vin q').1, (vin q').2.2,
            hχ1 _ (le_of_lt (show Manifold.halfLineCoord q'.1 < 2 from hq')), one_smul]
          exact Prod.ext rfl (by simp)
        · refine injective_mfderiv_of_eventuallyEq_collar W.isLocalDiffeomorph_outCollar he' hed'
            (c₀ := c') (s := -1) (by norm_num) (πA.contMDiff.comp hJ) ?_
          filter_upwards [(isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst)
            continuous_const).mem_nhds (show q ∈ {q' : EuclideanHalfSpace 1 × N.carrier |
              Manifold.halfLineCoord q'.1 < 2} from lt_of_le_of_lt hq one_lt_two)] with q' hq'
          rw [Function.comp_apply, prA, (vout q').1, (vout q').2.2,
            hχ1 _ (le_of_lt (show Manifold.halfLineCoord q'.1 < 2 from hq')), one_smul]
          exact Prod.ext rfl (by simp; ring)
      rw [(πA.hasMFDerivAt.comp w hdiff.hasMFDerivAt).mfderiv] at key
      exact fun v v' hvv => key (congrArg πA hvv)
    · let Q : (Fin (r + (1 + p)) → ℝ) × (Fin (1 + 0) → ℝ) → (Fin p → ℝ) := fun u =>
        (πρ u)⁻¹ • πβ u
      have hQ : DifferentiableAt ℝ Q (J' w) :=
        (πρ.differentiableAt.inv (by rw [prρ]; exact hz)).smul πβ.differentiableAt
      have hev : β =ᶠ[nhds w] Q ∘ J' := by
        filter_upwards [(hρ.continuous.isOpen_preimage _ isOpen_compl_singleton).mem_nhds
          (show w ∈ ρ ⁻¹' {(0 : ℝ)}ᶜ from hz)] with w' hw'
        simp only [Q, Function.comp_apply, prρ, prβ]
        rw [smul_smul, inv_mul_cancel₀ hw', one_smul]
      have h₁ := hβd' w
      rw [hev.mfderiv_eq, (hQ.hasFDerivAt.hasMFDerivAt.comp w hdiff.hasMFDerivAt).mfderiv] at h₁
      exact fun v v' hvv => h₁ (congrArg (fderiv ℝ Q (J' w)) hvv)
  have hinEnd : ∀ x, J' (W.inEnd x) = (Fin.append (e x) 0, fun _ => c) := fun x => by
    have ht : Manifold.halfLineCoord (Manifold.halfLineMk 0) = 0 :=
      Manifold.halfLineCoord_mk_of_nonneg le_rfl
    obtain ⟨hA₀, hρ₀, hh₀⟩ := vin (Manifold.halfLineMk 0, x)
    simp only [ht, hχ1 0 zero_le_two, (hχ'1 0).2 zero_le_one, one_smul, sub_self] at hA₀ hρ₀ hh₀
    refine Prod.ext ?_ (funext fun _ => ?_)
    · show Fin.append (A (W.inCollar (Manifold.halfLineMk 0, x)))
        (Fin.append (fun _ : Fin 1 => ρ (W.inCollar (Manifold.halfLineMk 0, x)))
          (ρ (W.inCollar (Manifold.halfLineMk 0, x)) • β (W.inCollar (Manifold.halfLineMk 0, x)))) =
        Fin.append (e x) 0
      rw [hA₀, hρ₀, zero_smul]
      rw [append_zero_zero]
    · show h (W.inCollar _) = c
      rw [hh₀]; ring
  have houtEnd : ∀ y, J' (W.outEnd y) = (Fin.append (e' y) 0, fun _ => c') := fun x => by
    have ht : Manifold.halfLineCoord (Manifold.halfLineMk 0) = 0 :=
      Manifold.halfLineCoord_mk_of_nonneg le_rfl
    obtain ⟨hA₀, hρ₀, hh₀⟩ := vout (Manifold.halfLineMk 0, x)
    simp only [ht, hχ1 0 zero_le_two, (hχ'1 0).2 zero_le_one, one_smul, sub_self] at hA₀ hρ₀ hh₀
    refine Prod.ext ?_ (funext fun _ => ?_)
    · show Fin.append (A (W.outCollar (Manifold.halfLineMk 0, x)))
        (Fin.append (fun _ : Fin 1 => ρ (W.outCollar (Manifold.halfLineMk 0, x)))
          (ρ (W.outCollar (Manifold.halfLineMk 0, x)) •
            β (W.outCollar (Manifold.halfLineMk 0, x)))) =
        Fin.append (e' x) 0
      rw [hA₀, hρ₀, zero_smul]
      rw [append_zero_zero]
    · show h (W.outCollar _) = c'
      rw [hh₀]; ring
  -- the manifold: the slab and products with the intervals
  let S : Set (Fin (r + (1 + p)) → ℝ) := range fun x => Fin.append (e x) 0
  let S' : Set (Fin (r + (1 + p)) → ℝ) := range fun y => Fin.append (e' y) 0
  let i₀ : Fin (1 + 0) := Fin.addNat 0 0
  let X : Set ((Fin (r + (1 + p)) → ℝ) × (Fin (1 + 0) → ℝ)) :=
    {z | z ∈ range J' ∨ (z.1 ∈ S ∧ c - 1 / 4 < z.2 i₀ ∧ z.2 i₀ ≤ c) ∨
      (z.1 ∈ S' ∧ c' ≤ z.2 i₀ ∧ z.2 i₀ < c' + 1 / 4)}
  have hfun : ∀ v : Fin (1 + 0) → ℝ, v = fun _ => v i₀ := fun v =>
    funext fun i => congrArg v (Subsingleton.elim (α := Fin 1) i i₀)
  have Xlow : ∀ z, z.2 i₀ < c + 1 / 2 → (z ∈ X ↔ z.1 ∈ S ∧ c - 1 / 4 < z.2 i₀) := by
    intro z hz
    constructor
    · rintro (⟨w, rfl⟩ | ⟨hS, h₁, -⟩ | ⟨-, h₁, -⟩)
      · obtain ⟨q, rfl, hq, hh'⟩ := nearIn w hz
        obtain ⟨hA₀, hρ₀, -⟩ := vin q
        rw [hχ1 _ (by linarith), one_smul] at hA₀
        rw [(hχ'1 _).2 (by linarith), sub_self] at hρ₀
        refine ⟨⟨q.2, ?_⟩, by show c - 1 / 4 < h _; linarith [(mem (W.inCollar q)).1]⟩
        show Fin.append (e q.2) 0 = Fin.append (A _) (Fin.append (fun _ => ρ _) (ρ _ • β _))
        rw [hA₀, hρ₀, zero_smul]
        rw [append_zero_zero]
      · exact ⟨hS, h₁⟩
      · linarith
    · rintro ⟨⟨x, hx⟩, h₁⟩
      rcases le_or_gt (z.2 i₀) c with h₂ | h₂
      · exact .inr (.inl ⟨⟨x, hx⟩, h₁, h₂⟩)
      · refine .inl ⟨W.inCollar (Manifold.halfLineMk (z.2 i₀ - c), x), ?_⟩
        obtain ⟨hA₀, hρ₀, hh₀⟩ := vin (Manifold.halfLineMk (z.2 i₀ - c), x)
        rw [Manifold.halfLineCoord_mk_of_nonneg (by linarith : (0 : ℝ) ≤ z.2 i₀ - c)] at hA₀ hρ₀ hh₀
        rw [hχ1 _ (by linarith)] at hA₀ hh₀
        rw [(hχ'1 _).2 (by linarith), sub_self] at hρ₀
        refine Prod.ext ?_ ((funext fun _ => ?_).trans (hfun z.2).symm)
        · show Fin.append (A _) (Fin.append (fun _ : Fin 1 => ρ _) (ρ _ • β _)) = z.1
          rw [hA₀, hρ₀, zero_smul, one_smul, ← hx]
          rw [append_zero_zero]
        · show h _ = z.2 i₀
          rw [hh₀]; ring
  have Xhigh : ∀ z, c' - 1 / 2 < z.2 i₀ → (z ∈ X ↔ z.1 ∈ S' ∧ z.2 i₀ < c' + 1 / 4) := by
    intro z hz
    constructor
    · rintro (⟨w, rfl⟩ | ⟨-, -, h₁⟩ | ⟨hS, -, h₁⟩)
      · obtain ⟨q, rfl, hq, hh'⟩ := nearOut w hz
        obtain ⟨hA₀, hρ₀, -⟩ := vout q
        rw [hχ1 _ (by linarith), one_smul] at hA₀
        rw [(hχ'1 _).2 (by linarith), sub_self] at hρ₀
        refine ⟨⟨q.2, ?_⟩, by show h _ < c' + 1 / 4; linarith [(mem (W.outCollar q)).2]⟩
        show Fin.append (e' q.2) 0 = Fin.append (A _) (Fin.append (fun _ => ρ _) (ρ _ • β _))
        rw [hA₀, hρ₀, zero_smul]
        rw [append_zero_zero]
      · linarith
      · exact ⟨hS, h₁⟩
    · rintro ⟨⟨x, hx⟩, h₁⟩
      rcases le_or_gt c' (z.2 i₀) with h₂ | h₂
      · exact .inr (.inr ⟨⟨x, hx⟩, h₂, h₁⟩)
      · refine .inl ⟨W.outCollar (Manifold.halfLineMk (c' - z.2 i₀), x), ?_⟩
        obtain ⟨hA₀, hρ₀, hh₀⟩ := vout (Manifold.halfLineMk (c' - z.2 i₀), x)
        rw [Manifold.halfLineCoord_mk_of_nonneg (by linarith : (0 : ℝ) ≤ c' - z.2 i₀)]
          at hA₀ hρ₀ hh₀
        rw [hχ1 _ (by linarith)] at hA₀ hh₀
        rw [(hχ'1 _).2 (by linarith), sub_self] at hρ₀
        refine Prod.ext ?_ ((funext fun _ => ?_).trans (hfun z.2).symm)
        · show Fin.append (A _) (Fin.append (fun _ : Fin 1 => ρ _) (ρ _ • β _)) = z.1
          rw [hA₀, hρ₀, zero_smul, one_smul, ← hx]
          rw [append_zero_zero]
        · show h _ = z.2 i₀
          rw [hh₀]; ring
  -- submanifolds
  let L := ContinuousLinearMap.fst ℝ (Fin (r + (1 + p)) → ℝ) (Fin (1 + 0) → ℝ)
  let pad : (Fin r → ℝ) →L[ℝ] (Fin (r + (1 + p)) → ℝ) := P.comp (ContinuousLinearMap.inl ℝ _ _)
  have hpad : ∀ v, pad v = Fin.append v 0 := fun v => by
    show Fin.append v (Fin.append (0 : Fin 1 → ℝ) (0 : Fin p → ℝ)) = _
    exact congrArg (Fin.append v) append_zero_zero
  have hpi : Injective pad := fun v w hvw => by
    rw [hpad, hpad] at hvw
    funext i
    simpa using congrFun hvw (Fin.castAdd (1 + p) i)
  have sub : ∀ {Q : Unoriented.BordismB.ClosedManifold k} {u : Q.carrier → Fin r → ℝ},
      ContMDiff (𝓡 k) 𝓘(ℝ, Fin r → ℝ) ∞ u → Injective u →
      (∀ x, Injective (mfderiv (𝓡 k) 𝓘(ℝ, Fin r → ℝ) u x)) →
      IsSubmanifold k (range fun x => Fin.append (u x) (0 : Fin (1 + p) → ℝ)) := by
    intro Q u hu hui hud
    have hs : ContMDiff (𝓡 k) 𝓘(ℝ, Fin (r + (1 + p)) → ℝ) ∞ (pad ∘ u) := pad.contMDiff.comp hu
    have h' := isSubmanifold_range_of_isClosedEmbedding hs
      (hs.continuous.isClosedEmbedding (hpi.comp hui)) fun x => by
        rw [(pad.hasMFDerivAt.comp x ((hu x).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv]
        exact hpi.comp (hud x)
    rw [finrank_euclideanSpace_fin] at h'
    simpa only [Function.comp_def, hpad] using h'
  have hS : IsSubmanifold k S := sub he hei hed
  have hS' : IsSubmanifold k S' := sub he' hei' hed'
  have hi₀ : Continuous fun z : (Fin (r + (1 + p)) → ℝ) × (Fin (1 + 0) → ℝ) => z.2 i₀ :=
    (continuous_apply i₀).comp continuous_snd
  let cut := fun i : Fin (1 + 0) =>
    ((LinearMap.pi fun m : {m : Fin (1 + 0) // i ≤ m} => LinearMap.proj (m : Fin (1 + 0))) ∘ₗ
      LinearMap.snd ℝ (Fin (r + (1 + p)) → ℝ) (Fin (1 + 0) → ℝ))
  have eqlow : ∀ z ∈ X, z.2 i₀ < c + 1 / 2 → ∀ i, IsSubmersiveOnAt (1 + k) X (cut i) ⊤ z := by
    intro z hz hlt i
    obtain ⟨hzS, hgt⟩ := (Xlow z hlt).1 hz
    refine (exists_isSubmersiveOnAt_of_isSubmanifold hS i z hzS).congr_inter
      ((isOpen_lt continuous_const hi₀).inter (isOpen_lt hi₀ continuous_const))
      (show z ∈ {u | c - 1 / 4 < u.2 i₀} ∩ {u | u.2 i₀ < c + 1 / 2} from ⟨hgt, hlt⟩) ?_
    ext u
    exact ⟨fun ⟨h₁, h₂⟩ => ⟨(Xlow u h₂.2).2 ⟨h₁, h₂.1⟩, h₂⟩,
      fun ⟨h₁, h₂⟩ => ⟨((Xlow u h₂.2).1 h₁).1, h₂⟩⟩
  have eqhigh : ∀ z ∈ X, c' - 1 / 2 < z.2 i₀ → ∀ i, IsSubmersiveOnAt (1 + k) X (cut i) ⊤ z := by
    intro z hz hgt i
    obtain ⟨hzS, hlt⟩ := (Xhigh z hgt).1 hz
    refine (exists_isSubmersiveOnAt_of_isSubmanifold hS' i z hzS).congr_inter
      ((isOpen_lt continuous_const hi₀).inter (isOpen_lt hi₀ continuous_const))
      (show z ∈ {u | c' - 1 / 2 < u.2 i₀} ∩ {u | u.2 i₀ < c' + 1 / 4} from ⟨hgt, hlt⟩) ?_
    ext u
    exact ⟨fun ⟨h₁, h₂⟩ => ⟨(Xhigh u h₂.1).2 ⟨h₁, h₂.2⟩, h₂⟩,
      fun ⟨h₁, h₂⟩ => ⟨((Xhigh u h₂.1).1 h₁).1, h₂⟩⟩
  have hsub : IsSubmanifold (1 + k) X := by
    intro z hz
    by_cases h₁ : z.2 i₀ < c + 1 / 2
    · obtain ⟨-, d, F, hd, hF, -⟩ := eqlow z hz h₁ i₀
      exact ⟨d, F, hd, hF⟩
    by_cases h₂ : c' - 1 / 2 < z.2 i₀
    · obtain ⟨-, d, F, hd, hF, -⟩ := eqhigh z hz h₂ i₀
      exact ⟨d, F, hd, hF⟩
    push Not at h₁ h₂
    rcases hz with ⟨w, rfl⟩ | ⟨-, -, h₃⟩ | ⟨-, h₃, -⟩
    · have h₁' : c + 1 / 2 ≤ h w := h₁
      have h₂' : h w ≤ c' - 1 / 2 := h₂
      have hint : (𝓡∂ (k + 1)).IsInteriorPoint w := by
        rcases (𝓡∂ (k + 1)).isInteriorPoint_or_isBoundaryPoint w with hi | hb
        · exact hi
        · exfalso
          have hb' : w ∈ (𝓡∂ (k + 1)).boundary W.carrier := hb
          rw [W.boundary_eq] at hb'
          rcases hb' with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
          · rw [(vin q).2.2, show Manifold.halfLineCoord q.1 = 0 from hq,
              hχ1 0 zero_le_two] at h₁'
            linarith
          · rw [(vout q).2.2, show Manifold.halfLineCoord q.1 = 0 from hq,
              hχ1 0 zero_le_two] at h₂'
            linarith
      obtain ⟨d, F, hd, hF⟩ := exists_isLocalEquation_range_of_isInteriorPoint hJ
        (hJ.continuous.isClosedEmbedding hJi) hJd hint
      rw [finrank_euclideanSpace_fin] at hd
      refine ⟨d, F, by omega, hF.congr_inter
        ((isOpen_lt continuous_const hi₀).inter (isOpen_lt hi₀ continuous_const))
        (show J' w ∈ {u | c < u.2 i₀} ∩ {u | u.2 i₀ < c'} from
          ⟨show c < h w by linarith, show h w < c' by linarith⟩) ?_⟩
      ext u
      refine ⟨fun ⟨h₄, h₅⟩ => ⟨.inl h₄, h₅⟩, ?_⟩
      rintro ⟨h₄ | ⟨-, -, h₄⟩ | ⟨-, h₄, -⟩, h₅, h₆⟩
      · exact ⟨h₄, h₅, h₆⟩
      · exact absurd h₅ (not_lt.2 h₄)
      · exact absurd h₆ (not_lt.2 h₄)
    · linarith
    · linarith
  -- the vertex
  let I : IntSimplex 1 0 := IntSimplex.pair 0 (c - 1 / 4) (c + 1 / 4) (c' - 1 / 4) (c' + 1 / 4)
    (by linarith) (by linarith) (by linarith) (by linarith)
  have hSc : IsCompact S := isCompact_range
    ((pad.continuous.comp he.continuous).congr fun x => hpad (e x))
  have hS'c : IsCompact S' := isCompact_range
    ((pad.continuous.comp he'.continuous).congr fun x => hpad (e' x))
  obtain ⟨σ, hσI, hσM⟩ := PBordSimplex.exists_of_isSubmanifold (n := 1 + k)
    (fun _ : Fin (1 + 0) => I) X
    (fun z hz i => by
      rw [show z.2 i = z.2 i₀ from congrFun (hfun z.2) i]
      show c - 1 / 4 < z.2 i₀ ∧ z.2 i₀ < c' + 1 / 4
      rcases hz with ⟨w, rfl⟩ | ⟨-, h₁, h₂⟩ | ⟨-, h₁, h₂⟩
      · show c - 1 / 4 < h w ∧ h w < c' + 1 / 4
        constructor <;> linarith [(mem w).1, (mem w).2]
      · exact ⟨h₁, by linarith⟩
      · exact ⟨by linarith, h₂⟩)
    (((isCompact_range (continuous_fst.comp hJ.continuous)).union
      (hSc.union hS'c)).isBounded.subset (by
      rintro _ ⟨z, hz | hz | hz, rfl⟩
      · obtain ⟨w, rfl⟩ := hz
        exact .inl ⟨w, rfl⟩
      · exact .inr (.inl hz.1)
      · exact .inr (.inr hz.1)))
    (by
      intro z hz hbox
      obtain ⟨hb₁, hb₂⟩ := hbox i₀
      change c - 1 / 4 < z.2 i₀ at hb₁
      change z.2 i₀ < c' + 1 / 4 at hb₂
      have hcl : IsClosed (range J' ∪ ((L ⁻¹' S ∩ {u | u.2 i₀ ≤ c}) ∪
          (L ⁻¹' S' ∩ {u | c' ≤ u.2 i₀}))) :=
        (isCompact_range hJ.continuous).isClosed.union
          (((hSc.isClosed.preimage L.continuous).inter (isClosed_le hi₀ continuous_const)).union
            ((hS'c.isClosed.preimage L.continuous).inter (isClosed_le continuous_const hi₀)))
      have hz' : z ∈ range J' ∪ ((L ⁻¹' S ∩ {u | u.2 i₀ ≤ c}) ∪
          (L ⁻¹' S' ∩ {u | c' ≤ u.2 i₀})) := by
        refine closure_minimal ?_ hcl hz
        rintro u (hu | ⟨h₁, -, h₂⟩ | ⟨h₁, h₂, -⟩)
        · exact .inl hu
        · exact .inr (.inl ⟨h₁, h₂⟩)
        · exact .inr (.inr ⟨h₁, h₂⟩)
      rcases hz' with hu | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact .inl hu
      · exact .inr (.inl ⟨h₁, hb₁, h₂⟩)
      · exact .inr (.inr ⟨h₁, h₂, hb₂⟩))
    hsub
    (by
      intro i j z hz hj₁ hj₂
      rw [show z.2 i = z.2 i₀ from congrFun (hfun z.2) i] at hj₁ hj₂
      obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      · change z.2 i₀ ≤ c + 1 / 4 at hj₂
        exact eqlow z hz (by linarith) i
      · change c' - 1 / 4 ≤ z.2 i₀ at hj₁
        exact eqhigh z hz (by linarith) i)
  let q : (((PBordGamma (1 + k) (1 + 0)).obj (1 : ℕ)).obj (op fun _ => ⦋1⦌)) _⦋0⦌ :=
    ⟨(fun _ => I, fun _ => Total.toInf '' σ.M),
      ⟨r + (1 + p), fun _ => ⟨σ, hσI, rfl⟩⟩,
      fun β β' hne => absurd (Subsingleton.elim β β') hne⟩
  have htot : ∀ z : TotalInf (1 + 0) 0, z ∈ PBordGamma.total q 0 ↔
      ∃ u ∈ X, z.1 = extendZero (r + (1 + p)) u.1 ∧ z.2.1 = u.2 := by
    intro z
    change z ∈ Total.toInf '' σ.M ↔ _
    rw [hσM]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨(u.1, u.2.1), hu, rfl, rfl⟩
    · rintro ⟨u, hu, h₁, h₂⟩
      exact ⟨(u.1, u.2, ExtSimplex.vertex 0), hu,
        Prod.ext h₁.symm (Prod.ext h₂.symm (ExtSimplex.eq_vertex_zero _).symm)⟩
  let J : W.carrier → TotalInf (1 + 0) 0 := fun w =>
    Total.toInf ((J' w).1, (J' w).2, ExtSimplex.vertex 0)
  have hm₀ : PBordGamma.midpoint q (Fin.addNat 0 0) 0 = c := by
    change (c - 1 / 4 + (c + 1 / 4)) / 2 = c
    ring
  have hm₁ : PBordGamma.midpoint q (Fin.addNat 0 0) (Fin.last _) = c' := by
    change (c' - 1 / 4 + (c' + 1 / 4)) / 2 = c'
    ring
  have hJin : ∀ x, J (W.inEnd x) = Total.toInf (e x, fun _ => c, ExtSimplex.vertex 0) := fun x =>
    Prod.ext ((congrArg (extendZero _) (congrArg Prod.fst (hinEnd x))).trans
      (extendZero_append_zero _)) (congrArg (·, ExtSimplex.vertex 0)
        (congrArg Prod.snd (hinEnd x)))
  have hJout : ∀ y, J (W.outEnd y) = Total.toInf (e' y, fun _ => c', ExtSimplex.vertex 0) :=
    fun y => Prod.ext ((congrArg (extendZero _) (congrArg Prod.fst (houtEnd y))).trans
      (extendZero_append_zero _)) (congrArg (·, ExtSimplex.vertex 0)
        (congrArg Prod.snd (houtEnd y)))
  refine ⟨q, ⟨J, ⟨PBordGamma.midpoint_lt_and_exists_cutInterval
    (by rw [hm₀, hm₁]; exact (by linarith : c < c').ne), _, J', hJ, hJi, hJd, fun _ => rfl, ?_, ?_,
      ?_⟩, hJin, hJout⟩, rfl, ?_, ?_⟩
  · ext z
    rw [mem_inter_iff, mem_ofPred_eq, hm₀, hm₁, htot]
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨⟨J' w, .inl ⟨w, rfl⟩, rfl, rfl⟩, mem w⟩
    · rintro ⟨⟨u, hu, h₁, h₂⟩, h₃, h₄⟩
      rw [h₂] at h₃ h₄
      have hu' : u ∈ range J' := by
        rcases hu with hu | ⟨hS, -, h₅⟩ | ⟨hS, h₅, -⟩
        · exact hu
        · obtain ⟨x, hx⟩ := hS
          exact ⟨W.inEnd x, (hinEnd x).trans (Prod.ext hx
            ((funext fun _ => le_antisymm h₃ h₅).trans (hfun u.2).symm))⟩
        · obtain ⟨x, hx⟩ := hS
          exact ⟨W.outEnd x, (houtEnd x).trans (Prod.ext hx
            ((funext fun _ => le_antisymm h₅ h₄).trans (hfun u.2).symm))⟩
      obtain ⟨w, rfl⟩ := hu'
      exact ⟨w, Prod.ext h₁.symm (Prod.ext h₂.symm (ExtSimplex.eq_vertex_zero _).symm)⟩
  · ext z
    rw [mem_inter_iff, mem_ofPred_eq, hm₀, htot]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨⟨J' (W.inEnd x), .inl ⟨_, rfl⟩, rfl, rfl⟩, ?_⟩
      rw [Function.comp_apply, hJin]
      rfl
    · rintro ⟨⟨u, hu, h₁, h₂⟩, h₃⟩
      rw [h₂] at h₃
      obtain ⟨⟨x, hx⟩, -⟩ := (Xlow u (by rw [show u.2 i₀ = c from h₃]; linarith)).1 hu
      refine ⟨x, ?_⟩
      rw [Function.comp_apply, hJin]
      exact Prod.ext ((extendZero_append_zero _).symm.trans ((congrArg _ hx).trans h₁.symm))
        (Prod.ext ((funext fun _ => h₃.symm).trans ((hfun u.2).symm.trans h₂.symm))
          (ExtSimplex.eq_vertex_zero _).symm)
  · ext z
    rw [mem_inter_iff, mem_ofPred_eq, hm₁, htot]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨⟨J' (W.outEnd x), .inl ⟨_, rfl⟩, rfl, rfl⟩, ?_⟩
      rw [Function.comp_apply, hJout]
      rfl
    · rintro ⟨⟨u, hu, h₁, h₂⟩, h₃⟩
      rw [h₂] at h₃
      obtain ⟨⟨x, hx⟩, -⟩ := (Xhigh u (by rw [show u.2 i₀ = c' from h₃]; linarith)).1 hu
      refine ⟨x, ?_⟩
      rw [Function.comp_apply, hJout]
      exact Prod.ext ((extendZero_append_zero _).symm.trans ((congrArg _ hx).trans h₁.symm))
        (Prod.ext ((funext fun _ => h₃.symm).trans ((hfun u.2).symm.trans h₂.symm))
          (ExtSimplex.eq_vertex_zero _).symm)
  · intro z
    rw [htot]
    constructor
    · rintro ⟨⟨u, hu, h₁, h₂⟩, h₃⟩
      rw [h₂] at h₃ ⊢
      obtain ⟨⟨x, hx⟩, h₄⟩ := (Xlow u (h₃.trans (by linarith))).1 hu
      exact ⟨⟨x, h₁.trans ((congrArg _ hx.symm).trans (extendZero_append_zero _))⟩, h₄, h₃⟩
    · rintro ⟨⟨x, hx⟩, h₁, h₂⟩
      refine ⟨⟨(Fin.append (e x) 0, z.2.1), ?_, hx.trans (extendZero_append_zero _).symm, rfl⟩, h₂⟩
      exact (Xlow _ (h₂.trans (by linarith))).2 ⟨⟨x, rfl⟩, h₁⟩
  · intro z
    rw [htot]
    constructor
    · rintro ⟨⟨u, hu, h₁, h₂⟩, h₃⟩
      rw [h₂] at h₃ ⊢
      obtain ⟨⟨x, hx⟩, h₄⟩ := (Xhigh u (lt_trans (by linarith) h₃)).1 hu
      exact ⟨⟨x, h₁.trans ((congrArg _ hx.symm).trans (extendZero_append_zero _))⟩, h₃, h₄⟩
    · rintro ⟨⟨x, hx⟩, h₁, h₂⟩
      refine ⟨⟨(Fin.append (e' x) 0, z.2.1), ?_, hx.trans (extendZero_append_zero _).symm, rfl⟩, h₁⟩
      exact (Xhigh _ (lt_trans (by linarith) h₁)).2 ⟨⟨x, rfl⟩, h₂⟩

end HigherBord
