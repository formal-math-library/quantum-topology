/-
Filling a square of bands.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.BandAgreement
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.FrameSquare
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.SeamFamilyEdge

/-!
# Filling squares of bands

Four bands on the sides of a square that agree at the corners, over an open set of the line that
contains the unit interval, are, flattened at the corners, the sides of a band over the plane.
Its intervals and its extended points are convex combinations of those of the sides, one more
block of coordinates makes it an embedding, and its frames are those of the equivariant square.

## Main definitions and results

* `FusionFieldTheory.combineIntervals`: convex combinations of intervals.
* `FusionFieldTheory.IsBand.exists_mix`: the combination of bands with one more block.
* `FusionFieldTheory.exists_bandFill`: **the square of four bands.**
-/

open Bundle Module Set Filter Topology CategoryTheory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory

/-- Weights that sum to one and only see values equal to one of them give this value. -/
theorem sum_smul_eq_of_forall_eq {ι M : Type*} [Fintype ι] [AddCommGroup M] [Module ℝ M]
    {w : ι → ℝ} (hw : ∑ j, w j = 1) {v : ι → M} {i : ι} (h : ∀ j, w j = 0 ∨ v j = v i) :
    ∑ j, w j • v j = v i := by
  have e : ∀ j, w j • v j = w j • v i := fun j => by
    rcases h j with h | h
    · rw [h, zero_smul, zero_smul]
    · rw [h]
  rw [Finset.sum_congr rfl fun j _ => e j, ← Finset.sum_smul, hw, one_smul]

/-- A strict inequality is kept by weights that are not negative and sum to one. -/
theorem sum_mul_lt_sum_mul {ι : Type*} [Fintype ι] {w a b : ι → ℝ} (h0 : ∀ j, 0 ≤ w j)
    (h1 : ∑ j, w j = 1) (h : ∀ j, a j < b j) : ∑ j, w j * a j < ∑ j, w j * b j := by
  obtain ⟨j, hj⟩ : ∃ j, 0 < w j := by
    by_contra hc
    refine zero_ne_one (α := ℝ) ?_
    rw [← h1]
    exact (Finset.sum_eq_zero fun j _ => le_antisymm (not_lt.1 fun h => hc ⟨j, h⟩) (h0 j)).symm
  exact Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (h j).le (h0 j))
    ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_left (h j) hj⟩

/-- Convex combinations of intervals, with weights that move with the parameters. -/
def combineIntervals {k : Fin 3 → ℕ} {n l : ℕ} (w : Fin n → (Fin l → ℝ) → ℝ)
    (hw : ∀ j, ContDiff ℝ ∞ (w j)) (h0 : ∀ j t, 0 ≤ w j t) (h1 : ∀ t, ∑ j, w j t = 1)
    (I : Fin n → ∀ i, IntSimplex (k i) l) : ∀ i, IntSimplex (k i) l := fun i =>
  { a e s := ∑ j, w j (fun a => s.1 a.succ) * (I j i).a e s
    b e s := ∑ j, w j (fun a => s.1 a.succ) * (I j i).b e s
    smooth_a e := by
      choose G hG hGa using fun j => (I j i).smooth_a e
      exact ⟨fun x => ∑ j, w j (fun a => x a.succ) * G j x,
        ContDiff.sum fun j _ => ((hw j).comp (contDiff_pi.2 fun a =>
          contDiff_apply ℝ ℝ a.succ)).mul (hG j), fun s => by simp only [hGa]⟩
    smooth_b e := by
      choose G hG hGb using fun j => (I j i).smooth_b e
      exact ⟨fun x => ∑ j, w j (fun a => x a.succ) * G j x,
        ContDiff.sum fun j _ => ((hw j).comp (contDiff_pi.2 fun a =>
          contDiff_apply ℝ ℝ a.succ)).mul (hG j), fun s => by simp only [hGb]⟩
    lt e s := sum_mul_lt_sum_mul (fun j => h0 j _) (h1 _) fun j => (I j i).lt e s
    a_mono e e' h s := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left ((I j i).a_mono e e' h s) (h0 j _)
    b_mono e e' h s := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left ((I j i).b_mono e e' h s) (h0 j _) }

/-- The flattened time is zero up to a third. -/
theorem flatTime_eq_zero {t : Fin 1 → ℝ} (h : t 0 ≤ 1 / 3) : flatTime t = fun _ => 0 :=
  funext fun _ => Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The flattened time is one from two thirds on. -/
theorem flatTime_eq_one {t : Fin 1 → ℝ} (h : 2 / 3 ≤ t 0) : flatTime t = fun _ => 1 :=
  funext fun _ => Real.smoothTransition.one_of_one_le (by linarith)

/-- The flattened time does not see the parameters outside the unit interval. -/
theorem flatTime_projIcc (v : ℝ) :
    flatTime (fun _ => (projIcc (0 : ℝ) 1 zero_le_one v : ℝ)) = flatTime fun _ => v := by
  rcases le_total v 0 with hv | hv
  · rw [projIcc_of_le_left _ hv, flatTime_eq_zero (by norm_num),
      flatTime_eq_zero (by linarith)]
  rcases le_total v 1 with hv' | hv'
  · rw [projIcc_of_mem _ ⟨hv, hv'⟩]
  · rw [projIcc_of_right_le _ hv', flatTime_eq_one (by norm_num),
      flatTime_eq_one (by linarith)]

variable {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup 3) Q] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]
  {pr : Q → X} {φ : Q → OrthonormalFrameB 3 E} {o : Manifold.Orientation (𝓡 2) S}

omit [TopologicalSpace X] [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 3) Q]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E] in
/-- A band with more coordinates is one. -/
theorem IsBand.pad {r R l : ℕ} {I : ∀ i : Fin 3, IntSimplex (surfaceSteps i) l}
    {J : (Fin l → ℝ) → S × ℝ → (Fin r → ℝ) × (Fin 3 → ℝ)} {g : (Fin l → ℝ) × (S × ℝ) → X}
    {A : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g q)} (h : IsBand φ o I J g A) (hr : r ≤ R) :
    IsBand φ o I (fun t p => padProd r R 3 (J t p)) g A where
  contMDiff := (padProd r R 3).contMDiff.comp h.contMDiff
  injective t := (padProd_leftInverse hr 3).injective.comp (h.injective t)
  mfderiv_injective t p := injective_mfderiv_linear_comp _ (padProd_leftInverse hr 3).injective
    ((h.contMDiff_at t).mdifferentiableAt (by simp)) (h.mfderiv_injective t p)
  isBounded := by
    let P : (Fin r → ℝ) →L[ℝ] (Fin R → ℝ) := (ContinuousLinearMap.fst ℝ _ (Fin 3 → ℝ)).comp
      ((padProd r R 3).comp (ContinuousLinearMap.inl ℝ (Fin r → ℝ) (Fin 3 → ℝ)))
    refine (P.lipschitz.isBounded_image h.isBounded).subset (range_subset_iff.2 fun q => ?_)
    exact ⟨_, ⟨q, rfl⟩, rfl⟩
  between t p := h.between t p
  height t := h.height t
  continuous_frame := h.continuous_frame
  isBandFrame := h.isBandFrame

omit [TopologicalSpace X] [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 3) Q]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E] in
/-- **The combination of bands.** A convex combination of bands with one more block of
coordinates, zero only where the combination is near each height one of the bands, is a band on
the combined intervals, for any band frames. -/
theorem IsBand.exists_mix [T2Space S] [CompactSpace S] {r l n : ℕ}
    {I : Fin n → ∀ i : Fin 3, IntSimplex (surfaceSteps i) l}
    {J : Fin n → (Fin l → ℝ) → S × ℝ → (Fin r → ℝ) × (Fin 3 → ℝ)}
    {g' : Fin n → (Fin l → ℝ) × (S × ℝ) → X}
    {A' : ∀ j q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g' j q)}
    (h : ∀ j, IsBand φ o (I j) (J j) (g' j) (A' j))
    (w : Fin n → (Fin l → ℝ) → ℝ) (hw : ∀ j, ContDiff ℝ ∞ (w j)) (h0 : ∀ j t, 0 ≤ w j t)
    (h1 : ∀ t, ∑ j, w j t = 1) (c : (Fin l → ℝ) × ℝ → ℝ) (hc : ContDiff ℝ ∞ c) {C : ℝ}
    (hcC : ∀ z, |c z| ≤ C)
    (hrim : ∀ t u, c (t, u) = 0 →
      ∃ i, ∀ᶠ u' in 𝓝 u, ∀ x, ∑ j, w j t • J j t (x, u') = J i t (x, u'))
    {g : (Fin l → ℝ) × (S × ℝ) → X} {A : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g q)}
    (hA : Continuous fun z : (Fin l → ℝ) × TangentBundle ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (g (z.1, z.2.1)) (A (z.1, z.2.1) z.2.2))
    (hA' : ∀ q, IsBandFrame φ o q.2.1 (A q)) :
    ∃ (R : ℕ) (J' : (Fin l → ℝ) → S × ℝ → (Fin R → ℝ) × (Fin 3 → ℝ)),
      IsBand φ o (combineIntervals w hw h0 h1 I) J' g A ∧
      ∀ t p, c (t, p.2) = 0 →
        extendZeroProd R 3 (J' t p) = extendZeroProd r 3 (∑ j, w j t • J j t p) := by
  obtain ⟨N, f, hf, hemb, hdf⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 2) (M := S)
  let ι : S → Fin N → ℝ := (EuclideanSpace.equiv (Fin N) ℝ).toContinuousLinearMap ∘ f
  have hι : ContMDiff (𝓡 2) 𝓘(ℝ, Fin N → ℝ) ∞ ι :=
    (EuclideanSpace.equiv (Fin N) ℝ).toContinuousLinearMap.contMDiff.comp hf
  have hιi : Function.Injective ι :=
    (EuclideanSpace.equiv (Fin N) ℝ).injective.comp hemb.injective
  have hιd : ∀ x, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, Fin N → ℝ) ι x) := fun x =>
    injective_mfderiv_linear_comp _ (EuclideanSpace.equiv (Fin N) ℝ).injective
      (hf.mdifferentiableAt (by simp)) (hdf x)
  -- the two blocks
  let V := (Fin r → ℝ) × (Fin 3 → ℝ)
  let W := (Fin (r + N) → ℝ) × (Fin 3 → ℝ)
  let P : V →L[ℝ] W := padProd r (r + N) 3
  let θ : W →L[ℝ] V := padProd (r + N) r 3
  let b : (Fin N → ℝ) →L[ℝ] W := (ContinuousLinearMap.pi (Fin.addCases (fun _ : Fin r => 0)
    fun k => ContinuousLinearMap.proj k)).prod 0
  let χ : W →L[ℝ] (Fin N → ℝ) := (ContinuousLinearMap.pi fun k : Fin N =>
    ContinuousLinearMap.proj (Fin.natAdd r k)).comp (ContinuousLinearMap.fst ℝ _ _)
  let ρ : W →L[ℝ] ℝ := (ContinuousLinearMap.proj 2).comp (ContinuousLinearMap.snd ℝ _ _)
  have hb₁ : ∀ y (k : Fin r), (b y).1 (Fin.castAdd N k) = 0 := fun y k => by
    change (Fin.addCases (fun _ => 0) (fun k => ContinuousLinearMap.proj k) (Fin.castAdd N k) :
      (Fin N → ℝ) →L[ℝ] ℝ) y = 0
    rw [Fin.addCases_left]
    rfl
  have hb₂ : ∀ y (k : Fin N), (b y).1 (Fin.natAdd r k) = y k := fun y k => by
    change (Fin.addCases (fun _ => 0) (fun k => ContinuousLinearMap.proj k) (Fin.natAdd r k) :
      (Fin N → ℝ) →L[ℝ] ℝ) y = y k
    rw [Fin.addCases_right]
    rfl
  have hθ : ∀ u y, θ (P u + b y) = u := fun u y => by
    rw [map_add, padProd_leftInverse (Nat.le_add_right r N) 3 u]
    refine add_eq_left.2 (Prod.ext (funext fun k => ?_) rfl)
    have hk : (k : ℕ) < r + N := Nat.lt_add_right N k.2
    change padCLM (r + N) r (b y).1 k = 0
    simp only [padCLM, ContinuousLinearMap.pi_apply, dif_pos hk, ContinuousLinearMap.proj_apply]
    exact hb₁ y k
  have hχ : ∀ u y, χ (P u + b y) = y := fun u y => funext fun k => by
    change padCLM r (r + N) u.1 (Fin.natAdd r k) + (b y).1 (Fin.natAdd r k) = y k
    rw [hb₂]
    simp [padCLM]
  have hρ : ∀ u y, ρ (P u + b y) = u.2 2 := fun u y => add_zero _
  -- the combination
  let G : (Fin l → ℝ) → S × ℝ → (Fin r → ℝ) × (Fin 3 → ℝ) := fun t p => ∑ j, w j t • J j t p
  let J' : (Fin l → ℝ) → S × ℝ → W := fun t p => P (G t p) + b (c (t, p.2) • ι p.1)
  have hG : ContMDiff (𝓘(ℝ, Fin l → ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, V) ∞
      fun q : (Fin l → ℝ) × (S × ℝ) => G q.1 q.2 :=
    contMDiff_finsetSum fun j _ => ((hw j).contMDiff.comp contMDiff_fst).smul (h j).contMDiff
  have hcι : ContMDiff (𝓘(ℝ, Fin l → ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, Fin N → ℝ) ∞
      fun q : (Fin l → ℝ) × (S × ℝ) => c (q.1, q.2.2) • ι q.2.1 :=
    (hc.contMDiff.comp (contMDiff_fst.prodMk_space (contMDiff_snd.comp contMDiff_snd))).smul
      (hι.comp (contMDiff_fst.comp contMDiff_snd))
  have hJ : ContMDiff (𝓘(ℝ, Fin l → ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, W) ∞
      fun q : (Fin l → ℝ) × (S × ℝ) => J' q.1 q.2 :=
    (P.contMDiff.comp hG).add (b.contMDiff.comp hcι)
  have hJt : ∀ t, ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, W) ∞ (J' t) := fun t =>
    (hJ.comp (contMDiff_const.prodMk contMDiff_id) :)
  let lo : (Fin l → ℝ) → ℝ := fun t => ∑ j, w j t * (I j 2).a 0 (timePoint t)
  let hi : (Fin l → ℝ) → ℝ := fun t => ∑ j, w j t * (I j 2).b (Fin.last _) (timePoint t)
  have hlh : ∀ t, lo t < hi t := fun t => sum_mul_lt_sum_mul (fun j => h0 j t) (h1 t) fun j =>
    ((I j 2).lt 0 _).trans_le ((I j 2).b_mono _ _ (Fin.le_last _) _)
  have hheight : ∀ t x u, ρ (J' t (x, u)) = (1 - u) * lo t + u * hi t := fun t x u => by
    rw [hρ]
    simp only [G, Prod.snd_sum, Finset.sum_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      (h _).height, lo, hi, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  refine ⟨r + N, J', ⟨hJ, fun t p q e => ?_, fun t p => ?_, ?_, fun t p i hi' => ?_,
    fun t x u => ?_, hA, hA'⟩, fun t p hp => ?_⟩
  · obtain ⟨x, u⟩ := p
    obtain ⟨x', u'⟩ := q
    obtain rfl : u = u' := by
      have e' := congrArg ρ e
      rw [hheight, hheight] at e'
      have := sub_ne_zero.2 (hlh t).ne'
      exact mul_left_cancel₀ this (by linear_combination e')
    by_cases hcu : c (t, u) = 0
    · obtain ⟨i, hi⟩ := hrim t u hcu
      refine (h i).injective t (((hi.self_of_nhds x).symm.trans ?_).trans (hi.self_of_nhds x'))
      exact (hθ _ _).symm.trans ((congrArg θ e).trans (hθ _ _))
    · have e' := congrArg χ e
      rw [hχ, hχ] at e'
      exact Prod.ext (hιi (smul_right_injective _ hcu e')) rfl
  · obtain ⟨x, u⟩ := p
    by_cases hcu : c (t, u) = 0
    · obtain ⟨i, hi⟩ := hrim t u hcu
      have e : θ ∘ J' t =ᶠ[𝓝 (x, u)] J i t := by
        filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds hi] with p hp
        exact (hθ _ _).trans (hp p.1)
      have hd := (h i).mfderiv_injective t (x, u)
      rw [← e.mfderiv_eq] at hd
      exact fun v v' hv => hd ((mfderiv_linear_comp θ ((hJt t).mdifferentiableAt (by simp)) v).trans
        ((congrArg θ hv).trans
          (mfderiv_linear_comp θ ((hJt t).mdifferentiableAt (by simp)) v').symm))
    · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have hJd := (hJt t).mdifferentiableAt (x := (x, u)) (n := ∞) (by simp)
      -- the height sees the vector of the line
      let ψ : ℝ → ℝ := fun u' => (1 - u') * lo t + u' * hi t
      have hψ : HasFDerivAt ψ ((hi t - lo t) • ContinuousLinearMap.id ℝ ℝ) u := by
        refine hasFDerivAt_iff_hasDerivAt.2 ?_
        refine (((((hasDerivAt_id' u).const_sub 1).mul_const (lo t))).add
          ((hasDerivAt_id' u).mul_const (hi t))).congr_deriv ?_
        simp
        ring
      have h₂ := (hψ.hasMFDerivAt.comp (x, u)
        (hasMFDerivAt_snd (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)) (x, u))).mfderiv
      rw [show ψ ∘ Prod.snd = ρ ∘ J' t from funext fun p => (hheight t p.1 p.2).symm] at h₂
      have hv₂ : v.2 = 0 := by
        have e := (congrArg (fun L => L v) h₂).symm.trans
          ((mfderiv_linear_comp ρ hJd v).trans ((congrArg ρ hv).trans (map_zero ρ)))
        exact (mul_eq_zero.1 (show (hi t - lo t) * v.2 = 0 from e)).resolve_left
          (sub_ne_zero.2 (hlh t).ne')
      -- the block sees the vector of the surface
      obtain ⟨v₁, v₂⟩ := v
      obtain rfl : v₂ = 0 := hv₂
      have hχd : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Fin N → ℝ) (χ ∘ J' t) (x, u) :=
        (χ.contMDiff.comp (hJt t)).mdifferentiableAt (n := ∞) (by simp)
      have h₁ := mfderiv_linear_comp χ hJd ((v₁, 0) : EuclideanSpace ℝ (Fin 2) × ℝ)
      have hl := (hχd.hasMFDerivAt.comp x
        ((hasMFDerivAt_id (I := 𝓡 2) x).prodMk
          (hasMFDerivAt_const (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)) u x))).mfderiv
      rw [show (χ ∘ J' t) ∘ (fun y => (id y, u)) =
          ((c (t, u)) • ContinuousLinearMap.id ℝ (Fin N → ℝ)) ∘ ι from
        funext fun y => hχ _ _] at hl
      have e := (mfderiv_linear_comp _ (hι.mdifferentiableAt (by simp)) v₁).symm.trans
        ((congrArg (fun L => L v₁) hl).trans (h₁.trans ((congrArg χ hv).trans (map_zero χ))))
      have e' : c (t, u) • mfderiv (𝓡 2) 𝓘(ℝ, Fin N → ℝ) ι x v₁ = 0 := e
      exact Prod.ext ((injective_iff_map_eq_zero _).1 (hιd x) v₁
        ((smul_eq_zero.1 e').resolve_left hcu)) rfl
  · choose B hB using fun j => (h j).isBounded.exists_norm_le
    obtain ⟨D, hD⟩ := (isCompact_range hι.continuous).isBounded.exists_norm_le
    let T : V →L[ℝ] (Fin (r + N) → ℝ) := (ContinuousLinearMap.fst ℝ _ _).comp (P.comp
      ((ContinuousLinearMap.inl ℝ (Fin r → ℝ) (Fin 3 → ℝ)).comp
        (ContinuousLinearMap.fst ℝ (Fin r → ℝ) (Fin 3 → ℝ))))
    let T' : (Fin N → ℝ) →L[ℝ] (Fin (r + N) → ℝ) := (ContinuousLinearMap.fst ℝ _ _).comp b
    refine isBounded_iff_forall_norm_le.2 ⟨‖(ContinuousLinearMap.fst ℝ _ _).comp (P.comp
      (ContinuousLinearMap.inl ℝ (Fin r → ℝ) (Fin 3 → ℝ)))‖ * (∑ j, B j) + ‖T'‖ * (C * D), ?_⟩
    rintro _ ⟨⟨t, x, u⟩, rfl⟩
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine le_trans (le_of_eq ?_) ((((ContinuousLinearMap.fst ℝ _ _).comp (P.comp
        (ContinuousLinearMap.inl ℝ (Fin r → ℝ) (Fin 3 → ℝ)))).le_opNorm (G t (x, u)).1).trans
        (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)))
      · rfl
      · simp only [G, Prod.fst_sum, Prod.smul_fst]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_smul, Real.norm_of_nonneg (h0 j t)]
        refine le_trans ?_ (hB j _ ⟨(t, x, u), rfl⟩)
        refine mul_le_of_le_one_left (norm_nonneg _) ?_
        exact (h1 t).le.trans' (Finset.single_le_sum (fun k _ => h0 k t) (Finset.mem_univ j))
    · refine (T'.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      rw [norm_smul]
      exact mul_le_mul (hcC _) (hD _ ⟨x, rfl⟩) (norm_nonneg _)
        ((abs_nonneg _).trans (hcC (t, u)))
  · have hs : ∀ j, (I j i).b 0 (timePoint t) < (J j t p).2 i ∧
        (J j t p).2 i < (I j i).a (Fin.last _) (timePoint t) := fun j => (h j).between t p i hi'
    have e : (J' t p).2 i = ∑ j, w j t * (J j t p).2 i := by
      change (G t p).2 i + 0 = _
      simp [G, Prod.snd_sum, Finset.sum_apply]
    rw [e]
    simp only [combineIntervals, timePoint, Fin.cons_succ]
    exact ⟨sum_mul_lt_sum_mul (fun j => h0 j t) (h1 t) fun j => (hs j).1,
      sum_mul_lt_sum_mul (fun j => h0 j t) (h1 t) fun j => (hs j).2⟩
  · refine (hheight t x u).trans ?_
    simp [lo, hi, combineIntervals, timePoint]
  · refine (congrArg (extendZeroProd _ 3) ?_).trans
      (extendZeroProd_padProd (Nat.le_add_right r N) 3 _)
    change P _ + b (c (t, p.2) • ι p.1) = _
    rw [hp, zero_smul, map_zero, add_zero]

variable [T2Space S] [CompactSpace S] {rl rt rq rr : ℕ}
  {Il It Iq Ir : ∀ i : Fin 3, IntSimplex (surfaceSteps i) 1}
  {Jl : (Fin 1 → ℝ) → S × ℝ → (Fin rl → ℝ) × (Fin 3 → ℝ)}
  {Jt : (Fin 1 → ℝ) → S × ℝ → (Fin rt → ℝ) × (Fin 3 → ℝ)}
  {Jq : (Fin 1 → ℝ) → S × ℝ → (Fin rq → ℝ) × (Fin 3 → ℝ)}
  {Jr : (Fin 1 → ℝ) → S × ℝ → (Fin rr → ℝ) × (Fin 3 → ℝ)}
  {gl gt gq gr : (Fin 1 → ℝ) × (S × ℝ) → X}
  {Al : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (gl q)}
  {At : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (gt q)}
  {Aq : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (gq q)}
  {Ar : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (gr q)}

/-- **The square of four bands.** The band on the sides of the square, flattened at the corners,
where they agree over an open set containing the unit interval. -/
theorem exists_bandFill
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
      Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr φ)
    (hl : IsBand φ o Il Jl gl Al) (ht : IsBand φ o It Jt gt At)
    (hq : IsBand φ o Iq Jq gq Aq) (hr : IsBand φ o Ir Jr gr Ar)
    (ha : BandsAgreeAt Jl gl Al Jq gq Aq (fun _ => 0) (fun _ => 0) (Ioo (-1 / 2) (3 / 2)))
    (hc : BandsAgreeAt Jl gl Al Jt gt At (fun _ => 1) (fun _ => 0) (Ioo (-1 / 2) (3 / 2)))
    (hb : BandsAgreeAt Jq gq Aq Jr gr Ar (fun _ => 1) (fun _ => 0) (Ioo (-1 / 2) (3 / 2)))
    (hd : BandsAgreeAt Jr gr Ar Jt gt At (fun _ => 1) (fun _ => 1) (Ioo (-1 / 2) (3 / 2)))
    (haI : comapIntervals Il (fun _ : Fin 0 → ℝ => fun _ => 0) contDiff_const =
      comapIntervals Iq (fun _ : Fin 0 → ℝ => fun _ => 0) contDiff_const)
    (hcI : comapIntervals Il (fun _ : Fin 0 → ℝ => fun _ => 1) contDiff_const =
      comapIntervals It (fun _ : Fin 0 → ℝ => fun _ => 0) contDiff_const)
    (hbI : comapIntervals Iq (fun _ : Fin 0 → ℝ => fun _ => 1) contDiff_const =
      comapIntervals Ir (fun _ : Fin 0 → ℝ => fun _ => 0) contDiff_const)
    (hdI : comapIntervals Ir (fun _ : Fin 0 → ℝ => fun _ => 1) contDiff_const =
      comapIntervals It (fun _ : Fin 0 → ℝ => fun _ => 1) contDiff_const) :
    ∃ (R : ℕ) (I : ∀ i : Fin 3, IntSimplex (surfaceSteps i) 2)
      (J : (Fin 2 → ℝ) → S × ℝ → (Fin R → ℝ) × (Fin 3 → ℝ)) (g : (Fin 2 → ℝ) × (S × ℝ) → X)
      (A : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g q)),
      IsBand φ o I J g A ∧
      ∀ (c : (Fin 1 → ℝ) → Fin 2 → ℝ) (hc : ContDiff ℝ ∞ c),
        (c = (fun v => ![0, v 0]) →
          comapIntervals I c hc = comapIntervals Il flatTime contDiff_flatTime ∧
            ∀ v, BandsAgreeAt J g A Jl gl Al (c v) (flatTime v) (Ioo 0 1)) ∧
        (c = (fun v => ![v 0, 1]) →
          comapIntervals I c hc = comapIntervals It flatTime contDiff_flatTime ∧
            ∀ v, BandsAgreeAt J g A Jt gt At (c v) (flatTime v) (Ioo 0 1)) ∧
        (c = (fun v => ![v 0, 0]) →
          comapIntervals I c hc = comapIntervals Iq flatTime contDiff_flatTime ∧
            ∀ v, BandsAgreeAt J g A Jq gq Aq (c v) (flatTime v) (Ioo 0 1)) ∧
        (c = (fun v => ![1, v 0]) →
          comapIntervals I c hc = comapIntervals Ir flatTime contDiff_flatTime ∧
            ∀ v, BandsAgreeAt J g A Jr gr Ar (c v) (flatTime v) (Ioo 0 1)) := by
  classical
  -- the four sides over the plane, in common coordinates
  let σ : (Fin 2 → ℝ) → Fin 1 → ℝ := fun t => flatTime fun _ => t 0
  let υ : (Fin 2 → ℝ) → Fin 1 → ℝ := fun t => flatTime fun _ => t 1
  have hσ : ContDiff ℝ ∞ σ := contDiff_flatTime.comp (contDiff_pi.2 fun _ => contDiff_apply ℝ ℝ 0)
  have hυ : ContDiff ℝ ∞ υ := contDiff_flatTime.comp (contDiff_pi.2 fun _ => contDiff_apply ℝ ℝ 1)
  let r := rl + rt + rq + rr
  have h₁ : rl ≤ r := by omega
  have h₂ : rt ≤ r := by omega
  have h₃ : rq ≤ r := by omega
  have h₄ : rr ≤ r := by omega
  let I₄ : Fin 4 → ∀ i : Fin 3, IntSimplex (surfaceSteps i) 2 :=
    ![comapIntervals Il υ hυ, comapIntervals It σ hσ, comapIntervals Iq σ hσ,
      comapIntervals Ir υ hυ]
  let J₄ : Fin 4 → (Fin 2 → ℝ) → S × ℝ → (Fin r → ℝ) × (Fin 3 → ℝ) :=
    ![fun t p => padProd rl r 3 (Jl (υ t) p), fun t p => padProd rt r 3 (Jt (σ t) p),
      fun t p => padProd rq r 3 (Jq (σ t) p), fun t p => padProd rr r 3 (Jr (υ t) p)]
  let F : Fin 4 → (Fin 2 → ℝ) × (S × ℝ) → Σ y : X, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E y :=
    ![fun q => ⟨_, Al (υ q.1, q.2)⟩, fun q => ⟨_, At (σ q.1, q.2)⟩,
      fun q => ⟨_, Aq (σ q.1, q.2)⟩, fun q => ⟨_, Ar (υ q.1, q.2)⟩]
  have hband : ∀ j, IsBand φ o (I₄ j) (J₄ j) (fun q => (F j q).1) fun q => (F j q).2 := by
    intro j
    fin_cases j
    · exact (hl.pad h₁).comap hυ
    · exact (ht.pad h₂).comap hσ
    · exact (hq.pad h₃).comap hσ
    · exact (hr.pad h₄).comap hυ
  -- the sides agree near the corners
  let U : Set ℝ := Ioo (-1 / 2) (3 / 2)
  let Eqv : (Fin 2 → ℝ) → Fin 4 → Fin 4 → Prop := fun t j i =>
    (∀ k e, (I₄ j k).a e (timePoint t) = (I₄ i k).a e (timePoint t) ∧
        (I₄ j k).b e (timePoint t) = (I₄ i k).b e (timePoint t)) ∧
      (∀ p : S × ℝ, p.2 ∈ U → J₄ j t p = J₄ i t p) ∧
      ∀ p : S × ℝ, p.2 ∈ U → ∀ v, (⟨(F j (t, p)).1, (F j (t, p)).2 v⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin 3)) E) = ⟨(F i (t, p)).1, (F i (t, p)).2 v⟩
  have hpad : ∀ {a b : ℕ} {u : (Fin a → ℝ) × (Fin 3 → ℝ)} {u' : (Fin b → ℝ) × (Fin 3 → ℝ)},
      a ≤ r → b ≤ r → extendZeroProd a 3 u = extendZeroProd b 3 u' →
        padProd a r 3 u = padProd b r 3 u' := fun {a b u u'} ha' hb' e =>
    extendZeroProd_injective r 3 (((extendZeroProd_padProd ha' 3 u).trans e).trans
      (extendZeroProd_padProd hb' 3 u').symm)
  have hint : ∀ {I I' : ∀ i : Fin 3, IntSimplex (surfaceSteps i) 1} {x y : ℝ},
      comapIntervals I (fun _ : Fin 0 → ℝ => fun _ => x) contDiff_const =
        comapIntervals I' (fun _ : Fin 0 → ℝ => fun _ => y) contDiff_const →
      ∀ k e, (I k).a e (timePoint fun _ => x) = (I' k).a e (timePoint fun _ => y) ∧
        (I k).b e (timePoint fun _ => x) = (I' k).b e (timePoint fun _ => y) :=
    fun e k j => ⟨congrArg (fun K : ∀ i : Fin 3, IntSimplex (surfaceSteps i) 0 =>
        (K k).a j (timePoint 0)) e,
      congrArg (fun K : ∀ i : Fin 3, IntSimplex (surfaceSteps i) 0 => (K k).b j (timePoint 0)) e⟩
  have hσυ : ∀ {t : Fin 2 → ℝ}, (t 0 ≤ 1 / 3 → σ t = fun _ => 0) ∧
      (2 / 3 ≤ t 0 → σ t = fun _ => 1) ∧ (t 1 ≤ 1 / 3 → υ t = fun _ => 0) ∧
      (2 / 3 ≤ t 1 → υ t = fun _ => 1) :=
    fun {t} => ⟨fun h => flatTime_eq_zero h, fun h => flatTime_eq_one h,
      fun h => flatTime_eq_zero h, fun h => flatTime_eq_one h⟩
  have htp : ∀ t : Fin 2 → ℝ, (fun a : Fin 2 => (timePoint t).1 a.succ) = t := fun t => by
    funext a
    simp [timePoint]
  have hfr : ∀ {a b : ℕ} {Ja : (Fin 1 → ℝ) → S × ℝ → (Fin a → ℝ) × (Fin 3 → ℝ)}
      {ga : (Fin 1 → ℝ) × (S × ℝ) → X}
      {Aa : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (ga q)}
      {Jb : (Fin 1 → ℝ) → S × ℝ → (Fin b → ℝ) × (Fin 3 → ℝ)}
      {gb : (Fin 1 → ℝ) × (S × ℝ) → X}
      {Ab : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (gb q)} {x y : ℝ} {s s' : Fin 1 → ℝ},
      a ≤ r → b ≤ r → BandsAgreeAt Ja ga Aa Jb gb Ab (fun _ => x) (fun _ => y) U →
      s = (fun _ => x) → s' = (fun _ => y) → ∀ p : S × ℝ, p.2 ∈ U →
        padProd a r 3 (Ja s p) = padProd b r 3 (Jb s' p) ∧
        ∀ v, (⟨ga (s, p), Aa (s, p) v⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E) =
          ⟨gb (s', p), Ab (s', p) v⟩ := by
    rintro a b Ja ga Aa Jb gb Ab x y s s' ha' hb' H rfl rfl p hp
    exact ⟨hpad ha' hb' (H p hp).1, (H p hp).2⟩
  have e02 : ∀ t, t 0 ≤ 1 / 3 → t 1 ≤ 1 / 3 → Eqv t 0 2 := fun t ht0 ht1 =>
    ⟨fun k e => by
      simpa [I₄, comapIntervals, htp, hσυ.2.2.1 ht1, hσυ.1 ht0] using hint haI k e,
    fun p hp => (hfr h₁ h₃ ha (hσυ.2.2.1 ht1) (hσυ.1 ht0) p hp).1,
    fun p hp => (hfr h₁ h₃ ha (hσυ.2.2.1 ht1) (hσυ.1 ht0) p hp).2⟩
  have e01 : ∀ t, t 0 ≤ 1 / 3 → 2 / 3 ≤ t 1 → Eqv t 0 1 := fun t ht0 ht1 =>
    ⟨fun k e => by
      simpa [I₄, comapIntervals, htp, hσυ.2.2.2 ht1, hσυ.1 ht0] using hint hcI k e,
    fun p hp => (hfr h₁ h₂ hc (hσυ.2.2.2 ht1) (hσυ.1 ht0) p hp).1,
    fun p hp => (hfr h₁ h₂ hc (hσυ.2.2.2 ht1) (hσυ.1 ht0) p hp).2⟩
  have e23 : ∀ t, 2 / 3 ≤ t 0 → t 1 ≤ 1 / 3 → Eqv t 2 3 := fun t ht0 ht1 =>
    ⟨fun k e => by
      simpa [I₄, comapIntervals, htp, hσυ.2.1 ht0, hσυ.2.2.1 ht1] using hint hbI k e,
    fun p hp => (hfr h₃ h₄ hb (hσυ.2.1 ht0) (hσυ.2.2.1 ht1) p hp).1,
    fun p hp => (hfr h₃ h₄ hb (hσυ.2.1 ht0) (hσυ.2.2.1 ht1) p hp).2⟩
  have e31 : ∀ t, 2 / 3 ≤ t 0 → 2 / 3 ≤ t 1 → Eqv t 3 1 := fun t ht0 ht1 =>
    ⟨fun k e => by
      simpa [I₄, comapIntervals, htp, hσυ.2.2.2 ht1, hσυ.2.1 ht0] using hint hdI k e,
    fun p hp => (hfr h₄ h₂ hd (hσυ.2.2.2 ht1) (hσυ.2.1 ht0) p hp).1,
    fun p hp => (hfr h₄ h₂ hd (hσυ.2.2.2 ht1) (hσυ.2.1 ht0) p hp).2⟩
  have hrefl : ∀ t j, Eqv t j j := fun t j =>
    ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl, fun _ _ _ => rfl⟩
  have hsymm : ∀ {t j i}, Eqv t j i → Eqv t i j := fun h =>
    ⟨fun k e => ⟨(h.1 k e).1.symm, (h.1 k e).2.symm⟩, fun p hp => (h.2.1 p hp).symm,
      fun p hp v => (h.2.2 p hp v).symm⟩
  -- the weights
  let st := Real.smoothTransition
  let wL : (Fin 2 → ℝ) → ℝ := fun t => st (1 - 3 * t 0)
  let wR : (Fin 2 → ℝ) → ℝ := fun t => st (3 * t 0 - 2)
  let w : Fin 4 → (Fin 2 → ℝ) → ℝ :=
    ![wL, fun t => (1 - wL t - wR t) * st (t 1), fun t => (1 - wL t - wR t) * (1 - st (t 1)), wR]
  have hwL : ∀ t, 1 / 3 ≤ t 0 → wL t = 0 := fun t h =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hwR : ∀ t, t 0 ≤ 2 / 3 → wR t = 0 := fun t h =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hw : ∀ j, ContDiff ℝ ∞ (w j) := by
    have h0' : ContDiff ℝ ∞ wL := Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul (contDiff_apply ℝ ℝ 0)))
    have h3' : ContDiff ℝ ∞ wR := Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul (contDiff_apply ℝ ℝ 0)).sub contDiff_const)
    have hm : ContDiff ℝ ∞ fun t : Fin 2 → ℝ => st (t 1) :=
      Real.smoothTransition.contDiff.comp (contDiff_apply ℝ ℝ 1)
    intro j
    fin_cases j
    exacts [h0', ((contDiff_const.sub h0').sub h3').mul hm,
      ((contDiff_const.sub h0').sub h3').mul (contDiff_const.sub hm), h3']
  have h0 : ∀ j t, 0 ≤ w j t := by
    intro j t
    have h : 0 ≤ 1 - wL t - wR t := by
      rcases le_total (t 0) (2 / 3) with h | h
      · rw [hwR t h, sub_zero]
        exact sub_nonneg.2 (Real.smoothTransition.le_one _)
      · rw [hwL t (by linarith), sub_zero]
        exact sub_nonneg.2 (Real.smoothTransition.le_one _)
    fin_cases j
    exacts [Real.smoothTransition.nonneg _, mul_nonneg h (Real.smoothTransition.nonneg _),
      mul_nonneg h (sub_nonneg.2 (Real.smoothTransition.le_one _)),
      Real.smoothTransition.nonneg _]
  have h1 : ∀ t, ∑ j, w j t = 1 := fun t => by
    simp only [Fin.sum_univ_four, w, Matrix.cons_val]
    ring
  -- on the rim the weights only see one side
  have rimL : ∀ t, t 0 ≤ 0 → ∀ j, w j t = 0 ∨ Eqv t j 0 := by
    intro t h j
    have h' : 1 - wL t - wR t = 0 := by
      rw [hwR t (by linarith), sub_zero, sub_eq_zero]
      exact (Real.smoothTransition.one_of_one_le (by linarith)).symm
    fin_cases j
    exacts [Or.inr (hrefl t 0), Or.inl (mul_eq_zero_of_left h' _),
      Or.inl (mul_eq_zero_of_left h' _), Or.inl (hwR t (by linarith))]
  have rimR : ∀ t, 1 ≤ t 0 → ∀ j, w j t = 0 ∨ Eqv t j 3 := by
    intro t h j
    have h' : 1 - wL t - wR t = 0 := by
      rw [hwL t (by linarith), sub_zero, sub_eq_zero]
      exact (Real.smoothTransition.one_of_one_le (by linarith)).symm
    fin_cases j
    exacts [Or.inl (hwL t (by linarith)), Or.inl (mul_eq_zero_of_left h' _),
      Or.inl (mul_eq_zero_of_left h' _), Or.inr (hrefl t 3)]
  have rimQ : ∀ t, t 1 ≤ 0 → ∀ j, w j t = 0 ∨ Eqv t j 2 := by
    intro t h j
    fin_cases j
    · exact (le_total (1 / 3) (t 0)).imp (hwL t) fun h' => e02 t h' (by linarith)
    · exact Or.inl (mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos h))
    · exact Or.inr (hrefl t 2)
    · exact (le_total (t 0) (2 / 3)).imp (hwR t) fun h' => hsymm (e23 t h' (by linarith))
  have rimT : ∀ t, 1 ≤ t 1 → ∀ j, w j t = 0 ∨ Eqv t j 1 := by
    intro t h j
    fin_cases j
    · exact (le_total (1 / 3) (t 0)).imp (hwL t) fun h' => e01 t h' (by linarith)
    · exact Or.inr (hrefl t 1)
    · exact Or.inl (mul_eq_zero_of_right _
        (sub_eq_zero.2 (Real.smoothTransition.one_of_one_le h).symm))
    · exact (le_total (t 0) (2 / 3)).imp (hwR t) fun h' => e31 t h' (by linarith)
  -- the extra block
  let β : (Fin 2 → ℝ) → ℝ := fun t => st (t 0) * st (1 - t 0) * (st (t 1) * st (1 - t 1))
  let c : (Fin 2 → ℝ) × ℝ → ℝ := fun z => β z.1 + (st (-z.2) + st (z.2 - 1))
  have hβ : ContDiff ℝ ∞ β :=
    ((Real.smoothTransition.contDiff.comp (contDiff_apply ℝ ℝ 0)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_apply ℝ ℝ 0)))).mul
    ((Real.smoothTransition.contDiff.comp (contDiff_apply ℝ ℝ 1)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_apply ℝ ℝ 1))))
  have hcd : ContDiff ℝ ∞ c := (hβ.comp contDiff_fst).add
    ((Real.smoothTransition.contDiff.comp contDiff_snd.neg).add
      (Real.smoothTransition.contDiff.comp (contDiff_snd.sub contDiff_const)))
  have hst : ∀ x, 0 ≤ st x ∧ st x ≤ 1 := fun x =>
    ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
  have hβ1 : ∀ t, 0 ≤ β t ∧ β t ≤ 1 := fun t =>
    ⟨mul_nonneg (mul_nonneg (hst _).1 (hst _).1) (mul_nonneg (hst _).1 (hst _).1),
      mul_le_one₀ (mul_le_one₀ (hst _).2 (hst _).1 (hst _).2)
        (mul_nonneg (hst _).1 (hst _).1) (mul_le_one₀ (hst _).2 (hst _).1 (hst _).2)⟩
  have hcC : ∀ z, |c z| ≤ 3 := fun z => abs_le.2
    ⟨by linarith [(hβ1 z.1).1, (hst (-z.2)).1, (hst (z.2 - 1)).1],
      by linarith [(hβ1 z.1).2, (hst (-z.2)).2, (hst (z.2 - 1)).2]⟩
  have hc0 : ∀ (t : Fin 2 → ℝ) u, c (t, u) = 0 ↔
      (t 0 ≤ 0 ∨ 1 ≤ t 0 ∨ t 1 ≤ 0 ∨ 1 ≤ t 1) ∧ u ∈ Icc (0 : ℝ) 1 := fun t u => by
    have h := hst (-u)
    have h' := hst (u - 1)
    rw [show c (t, u) = β t + (st (-u) + st (u - 1)) from rfl,
      add_eq_zero_iff_of_nonneg (hβ1 t).1 (add_nonneg h.1 h'.1),
      add_eq_zero_iff_of_nonneg h.1 h'.1]
    simp [β, st, Real.smoothTransition.zero_iff_nonpos, or_assoc]
  have hU : ∀ {u : ℝ}, u ∈ Icc (0 : ℝ) 1 → u ∈ U := fun h =>
    ⟨by linarith [h.1], by linarith [h.2]⟩
  have hrim : ∀ t u, c (t, u) = 0 →
      ∃ i, ∀ᶠ u' in 𝓝 u, ∀ x : S, ∑ j, w j t • J₄ j t (x, u') = J₄ i t (x, u') := by
    intro t u hcu
    obtain ⟨ht', hu⟩ := (hc0 t u).1 hcu
    obtain ⟨i, hi⟩ : ∃ i, ∀ j, w j t = 0 ∨ Eqv t j i := by
      rcases ht' with h | h | h | h
      exacts [⟨0, rimL t h⟩, ⟨3, rimR t h⟩, ⟨2, rimQ t h⟩, ⟨1, rimT t h⟩]
    refine ⟨i, ?_⟩
    filter_upwards [isOpen_Ioo.mem_nhds (hU hu)] with u' hu' x
    exact sum_smul_eq_of_forall_eq (h1 t) fun j => (hi j).imp_right fun e => e.2.1 (x, u') hu'
  -- the frames near the rim, read over the unit interval
  let V := ℝ × ℝ
  let cu : S × ℝ → S × ℝ := fun p => (p.1, projIcc (0 : ℝ) 1 zero_le_one p.2)
  have hcu : ∀ p, (cu p).2 ∈ U := fun p => hU (projIcc (0 : ℝ) 1 zero_le_one p.2).2
  let idx : V → Fin 4 := fun v =>
    if v.1 < 1 / 3 then 0 else if 2 / 3 < v.1 then 3 else if v.2 < 1 / 3 then 2 else 1
  let F₀ : Fin 4 → V × (S × ℝ) → Σ y : X, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E y :=
    fun j q => F j (![q.1.1, q.1.2], cu q.2)
  let g₀ : V × (S × ℝ) → X := fun q => (F₀ (idx q.1) q).1
  let A₀ : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g₀ q) := fun q => (F₀ (idx q.1) q).2
  let O : Fin 4 → Set V :=
    ![{v | v.1 < 1 / 3}, {v | 2 / 3 < v.2}, {v | v.2 < 1 / 3}, {v | 2 / 3 < v.1}]
  have hidx₀ : ∀ v : V, v.1 < 1 / 3 → Eqv ![v.1, v.2] (idx v) 0 := fun v h => by
    simp only [idx, if_pos h]
    exact hrefl _ _
  have hidx₃ : ∀ v : V, 2 / 3 < v.1 → Eqv ![v.1, v.2] (idx v) 3 := fun v h => by
    simp only [idx, if_pos h, if_neg (show ¬v.1 < 1 / 3 by linarith)]
    exact hrefl _ _
  have hidx₂ : ∀ v : V, v.2 < 1 / 3 → Eqv ![v.1, v.2] (idx v) 2 := fun v h => by
    simp only [idx]
    split_ifs with h₀ h₃'
    exacts [e02 _ h₀.le h.le, hsymm (e23 _ h₃'.le h.le), hrefl _ _]
  have hidx₁ : ∀ v : V, 2 / 3 < v.2 → Eqv ![v.1, v.2] (idx v) 1 := fun v h => by
    simp only [idx]
    split_ifs with h₀ h₃' h₂'
    exacts [e01 _ h₀.le h.le, e31 _ h₃'.le h.le, absurd h₂' (by linarith), hrefl _ _]
  have hidx : ∀ j v, v ∈ O j → Eqv ![v.1, v.2] (idx v) j := by
    intro j v hv
    fin_cases j
    exacts [hidx₀ v hv, hidx₁ v hv, hidx₂ v hv, hidx₃ v hv]
  have hcont : ∀ j, Continuous fun z : V × TangentBundle ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) =>
      (⟨(F₀ j (z.1, z.2.1)).1, (F₀ j (z.1, z.2.1)).2 z.2.2⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin 3)) E) := by
    intro j
    have hpar : Continuous fun v : V => ![v.1, v.2] := continuous_pi fun i => by
      fin_cases i
      exacts [continuous_fst, continuous_snd]
    exact (hband j).continuous_frame.comp ((hpar.comp continuous_fst).prodMk
      (continuous_bandVector (continuous_surfaceVector.comp continuous_snd)
        ((continuous_subtype_val.comp continuous_projIcc).comp
          (continuous_snd.comp ((FiberBundle.continuous_proj _ _).comp continuous_snd)))
        (continuous_lineVector.comp continuous_snd)))
  obtain ⟨g₁, A₁, hA₁, hpos, hedge⟩ := exists_bandFrame_square hφ o g₀ A₀ (fun z hz => by
      obtain ⟨j, hj⟩ : ∃ j, z.1 ∈ O j := by
        rcases hz with (h | h) | h | h
        exacts [⟨0, h⟩, ⟨3, h⟩, ⟨2, h⟩, ⟨1, h⟩]
      have hO : IsOpen (O j) := by
        fin_cases j
        exacts [isOpen_lt continuous_fst continuous_const,
          isOpen_lt continuous_const continuous_snd, isOpen_lt continuous_snd continuous_const,
          isOpen_lt continuous_const continuous_fst]
      refine (((hcont j).continuousAt).congr ?_).continuousWithinAt
      filter_upwards [(hO.preimage continuous_fst).mem_nhds hj] with z' hz'
      exact ((hidx j _ hz').2.2 _ (hcu z'.2.1) z'.2.2).symm)
    fun q _ => (hband (idx q.1)).isBandFrame (![q.1.1, q.1.2], cu q.2)
  -- the band, with the frames of the square read at the clamped parameters
  let θ : (Fin 2 → ℝ) → V := fun t =>
    ((projIcc (0 : ℝ) 1 zero_le_one (t 0) : ℝ), (projIcc (0 : ℝ) 1 zero_le_one (t 1) : ℝ))
  let g : (Fin 2 → ℝ) × (S × ℝ) → X := fun q => g₁ (θ q.1, q.2)
  let A : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g q) := fun q => A₁ (θ q.1, q.2)
  have hA : Continuous fun z : (Fin 2 → ℝ) × TangentBundle ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (g (z.1, z.2.1)) (A (z.1, z.2.1) z.2.2) :=
    hA₁.comp ((((continuous_subtype_val.comp (continuous_projIcc.comp (continuous_apply 0))
      ).prodMk (continuous_subtype_val.comp (continuous_projIcc.comp (continuous_apply 1))) :
      Continuous θ).comp continuous_fst).prodMk continuous_snd)
  obtain ⟨R, J, hJ, hJ₀⟩ :=
    IsBand.exists_mix hband w hw h0 h1 c hcd hcC hrim hA fun q => hpos (θ q.1, q.2)
  -- the lines of the square
  have hline : ∀ (t : Fin 2 → ℝ) (i : Fin 4), (t 0 = 0 ∨ t 0 = 1 ∨ t 1 = 0 ∨ t 1 = 1) →
      (∀ j, w j t = 0 ∨ Eqv t j i) → ![(θ t).1, (θ t).2] ∈ (fun v => ![v.1, v.2]) '' O i →
      ∀ p : S × ℝ, p.2 ∈ Ioo (0 : ℝ) 1 →
        extendZeroProd R 3 (J t p) = extendZeroProd r 3 (J₄ i t p) ∧
        ∀ v, (⟨g (t, p), A (t, p) v⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E) =
          ⟨(F i (![(θ t).1, (θ t).2], p)).1, (F i (![(θ t).1, (θ t).2], p)).2 v⟩ := by
    rintro t i hti hw' ⟨v', hv', ev⟩ ⟨x, u⟩ hu
    obtain rfl : v' = θ t := Prod.ext (congrFun ev 0) (congrFun ev 1)
    have hu' : u ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hu
    refine ⟨(hJ₀ t (x, u) ((hc0 t u).2 ⟨?_, hu'⟩)).trans (congrArg _
      (sum_smul_eq_of_forall_eq (h1 t) fun j => (hw' j).imp_right fun e => e.2.1 _ (hU hu'))),
      fun v => ?_⟩
    · rcases hti with h | h | h | h
      exacts [Or.inl h.le, Or.inr (Or.inl h.ge), Or.inr (Or.inr (Or.inl h.le)),
        Or.inr (Or.inr (Or.inr h.ge))]
    refine (hedge (θ t, (x, u)) (projIcc (0 : ℝ) 1 zero_le_one (t 0)).2
      (projIcc (0 : ℝ) 1 zero_le_one (t 1)).2 hu' ?_ v).trans ?_
    · rcases hti with h | h | h | h
      · exact Or.inl (Or.inl (by simp [θ, h]))
      · exact Or.inl (Or.inr (by simp [θ, h]))
      · exact Or.inr (Or.inl (by simp [θ, h]))
      · exact Or.inr (Or.inr (by simp [θ, h]))
    refine ((hidx i _ hv').2.2 _ (hcu (x, u)) v).trans ?_
    exact congrArg (fun u' : ℝ => (⟨(F i (![(θ t).1, (θ t).2], (x, u'))).1,
      (F i (![(θ t).1, (θ t).2], (x, u'))).2 v⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E))
      (congrArg Subtype.val (projIcc_of_mem zero_le_one hu'))
  have hproj : ∀ v : ℝ, flatTime (fun _ => (projIcc (0 : ℝ) 1 zero_le_one v : ℝ)) =
      flatTime fun _ => v := flatTime_projIcc
  have hv : ∀ v : Fin 1 → ℝ, (fun _ => v 0) = v := fun v => funext fun a =>
    congrArg v (Subsingleton.elim 0 a)
  have hmix : ∀ (i : Fin 4) (I' : ∀ k : Fin 3, IntSimplex (surfaceSteps k) 1)
      (c : (Fin 1 → ℝ) → Fin 2 → ℝ) (hc : ContDiff ℝ ∞ c),
      (∀ v j, w j (c v) = 0 ∨ Eqv (c v) j i) →
      comapIntervals (I₄ i) c hc = comapIntervals I' flatTime contDiff_flatTime →
      comapIntervals (combineIntervals w hw h0 h1 I₄) c hc =
        comapIntervals I' flatTime contDiff_flatTime := by
    intro i I' c hc he hI
    rw [← hI]
    funext k
    refine IntSimplex.ext (funext fun e => funext fun s => ?_) (funext fun e => funext fun s => ?_)
    all_goals simp only [comapIntervals, combineIntervals, htp, ← smul_eq_mul]
    · exact sum_smul_eq_of_forall_eq (h1 _) fun j => (he _ j).imp_right fun h => (h.1 k e).1
    · exact sum_smul_eq_of_forall_eq (h1 _) fun j => (he _ j).imp_right fun h => (h.1 k e).2
  have hflat : ∀ (I : ∀ k : Fin 3, IntSimplex (surfaceSteps k) 1) (c : (Fin 1 → ℝ) → Fin 1 → ℝ)
      (hc : ContDiff ℝ ∞ c), c = flatTime →
        comapIntervals I c hc = comapIntervals I flatTime contDiff_flatTime := by
    intro I c hc e
    subst e
    rfl
  refine ⟨R, _, J, g, A, hJ, fun c hc => ⟨?_, ?_, ?_, ?_⟩⟩ <;> rintro rfl
  · refine ⟨hmix 0 Il _ hc (fun v => rimL _ (by simp)) ?_, fun v p hp => ?_⟩
    · exact (comapIntervals_comapIntervals _ _ hυ _ hc).trans (hflat _ _ (hυ.comp hc)
        (funext fun v => by simp only [υ, Function.comp_def, Matrix.cons_val, hv]))
    obtain ⟨h, h'⟩ := hline ![0, v 0] 0 (by simp) (rimL _ (by simp))
      ⟨_, show (θ _).1 < 1 / 3 by simp [θ], rfl⟩ p hp
    simp only [J₄, F, υ, θ, Matrix.cons_val, hv, extendZeroProd_padProd h₁] at h h'
    refine ⟨h, fun w => (h' w).trans (congrArg (fun s =>
      (⟨gl (s, p), Al (s, p) w⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E)) ?_)⟩
    rw [hproj, hv]
  · refine ⟨hmix 1 It _ hc (fun v => rimT _ (by simp)) ?_, fun v p hp => ?_⟩
    · exact (comapIntervals_comapIntervals _ _ hσ _ hc).trans (hflat _ _ (hσ.comp hc)
        (funext fun v => by simp only [σ, Function.comp_def, Matrix.cons_val, hv]))
    obtain ⟨h, h'⟩ := hline ![v 0, 1] 1 (by simp) (rimT _ (by simp))
      ⟨_, show 2 / 3 < (θ _).2 by simp [θ]; norm_num, rfl⟩ p hp
    simp only [J₄, F, σ, θ, Matrix.cons_val, hv, extendZeroProd_padProd h₂] at h h'
    refine ⟨h, fun w => (h' w).trans (congrArg (fun s =>
      (⟨gt (s, p), At (s, p) w⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E)) ?_)⟩
    rw [hproj, hv]
  · refine ⟨hmix 2 Iq _ hc (fun v => rimQ _ (by simp)) ?_, fun v p hp => ?_⟩
    · exact (comapIntervals_comapIntervals _ _ hσ _ hc).trans (hflat _ _ (hσ.comp hc)
        (funext fun v => by simp only [σ, Function.comp_def, Matrix.cons_val, hv]))
    obtain ⟨h, h'⟩ := hline ![v 0, 0] 2 (by simp) (rimQ _ (by simp))
      ⟨_, show (θ _).2 < 1 / 3 by simp [θ], rfl⟩ p hp
    simp only [J₄, F, σ, θ, Matrix.cons_val, hv, extendZeroProd_padProd h₃] at h h'
    refine ⟨h, fun w => (h' w).trans (congrArg (fun s =>
      (⟨gq (s, p), Aq (s, p) w⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E)) ?_)⟩
    rw [hproj, hv]
  · refine ⟨hmix 3 Ir _ hc (fun v => rimR _ (by simp)) ?_, fun v p hp => ?_⟩
    · exact (comapIntervals_comapIntervals _ _ hυ _ hc).trans (hflat _ _ (hυ.comp hc)
        (funext fun v => by simp only [υ, Function.comp_def, Matrix.cons_val, hv]))
    obtain ⟨h, h'⟩ := hline ![1, v 0] 3 (by simp) (rimR _ (by simp))
      ⟨_, show 2 / 3 < (θ _).1 by simp [θ]; norm_num, rfl⟩ p hp
    simp only [J₄, F, υ, θ, Matrix.cons_val, hv, extendZeroProd_padProd h₄] at h h'
    refine ⟨h, fun w => (h' w).trans (congrArg (fun s =>
      (⟨gr (s, p), Ar (s, p) w⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E)) ?_)⟩
    rw [hproj, hv]

end FusionFieldTheory
