/-
The pair on a good decomposing surface and the zones on which it is blended.
-/
import Canon.Bridge.Proofs.Sutured.AdaptedDiagram.BoundarySlices
import Canon.Bridge.Proofs.Sutured.AdaptedDiagram.SaddleHeight
import Canon.Lemmas.Manifold.CodimensionZero
import Mathlib.Geometry.Manifold.VectorField.Pullback

/-!
# Blending data on a decomposing surface

The boundary pair restricts to the surface and extends there with saddles only.  A weight `lam` is
one near the boundary and lives where the two pairs agree; a factor `a` is zero there and one
near the saddles, where the field is linear in charts that hold boxes.

## Main definitions

* `Sutured.DecomposingSurface.pullField`
* `Sutured.DecomposingSurface.IsBoundaryPair`, `Sutured.DecomposingSurface.IsBlend`

## Main results

* `Sutured.DecomposingSurface.exists_isBlend`
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Sutured

/-- On the axis through the centre of a chart with a linear saddle, a height that increases along
the field has the sign of the eigenvalue at distance `r`. -/
theorem height_pos_of_axis {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
    [IsManifold (𝓡∂ 2) ∞ F] {e : OpenPartialHomeomorph F (EuclideanHalfSpace 2)}
    (he : e ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ F) (hint : e.source ⊆ (𝓡∂ 2).interior F)
    {z : F} (hz : z ∈ e.source) {h : F → ℝ} (hh : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ h)
    {X : ∀ x : F, TangentSpace (𝓡∂ 2) x} (hz0 : h z = 0)
    (hlin : ∀ x ∈ e.source, (show EuclideanSpace ℝ (Fin 2) from
        mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun y => (e y).1) x (X x)) =
      WithLp.toLp 2 fun i : Fin 2 => (if (i : ℕ) < 1 then -1 else 1) * ((e x).1 i - (e z).1 i))
    (hinc : ∀ x ∈ e.source, x ≠ z → 0 < (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) h x (X x)))
    {r : ℝ} (hr : 0 < r)
    (hbox : ∀ u : EuclideanHalfSpace 2, (∀ i, |u.1 i - (e z).1 i| ≤ r) → u ∈ e.target)
    {x : F} (hx : x ∈ e.source) (j : Fin 2) (hj : |(e x).1 j - (e z).1 j| = r)
    (hoff : ∀ i, i ≠ j → (e x).1 i = (e z).1 i) :
    0 < (if (j : ℕ) < 1 then -1 else 1) * h x := by
  set ε : ℝ := if (j : ℕ) < 1 then -1 else 1 with hε
  set b : EuclideanSpace ℝ (Fin 2) := (e z).1
  set u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single j 1
  have hu : ∀ i, u i = if i = j then 1 else 0 := fun i => by simp [u]
  set T : Set (EuclideanSpace ℝ (Fin 2)) := (e.extend (𝓡∂ 2)).target
  -- the target lies off the boundary
  have hint' : ∀ v ∈ e.target, T ∈ 𝓝 v.1 ∧ 0 < v.1 0 := by
    intro v hv
    have hys := e.map_target hv
    set y := e.symm v
    have h1 : e.extend (𝓡∂ 2) y ∈ interior T :=
      Manifold.mem_interior_extend_target_of_mem_maximalAtlas (by simp)
        (IsManifold.chart_mem_maximalAtlas y) he (mem_chart_source _ y) hys
        ((chartAt _ y).mem_interior_extend_target (mem_chart_target _ y) (hint hys))
    rw [show e.extend (𝓡∂ 2) y = v.1 from congrArg Subtype.val (e.right_inv hv)] at h1
    refine ⟨mem_interior_iff_mem_nhds.1 h1, ?_⟩
    have h2 := interior_mono (show T ⊆ range (𝓡∂ 2) from fun a ha => by
      simp only [T, OpenPartialHomeomorph.extend_target] at ha
      exact ha.2) h1
    rwa [interior_range_modelWithCornersEuclideanHalfSpace] at h2
  -- the line stays in the target
  have hline : ∀ τ : ℝ, |τ| ≤ r →
      ∃ v : EuclideanHalfSpace 2, v ∈ e.target ∧ v.1 = b + τ • u := by
    intro τ hτ
    have hv : ∀ σ : ℝ, |σ| ≤ r → ∀ hσ : 0 ≤ (b + σ • u) 0,
        (⟨b + σ • u, hσ⟩ : EuclideanHalfSpace 2) ∈ e.target := fun σ hσr hσ =>
      hbox _ fun i => by
        simp only [PiLp.add_apply, PiLp.smul_apply, hu, smul_eq_mul]
        split_ifs <;> simp [b, hσr, hr.le]
    refine ⟨⟨b + τ • u, ?_⟩, hv τ hτ _, rfl⟩
    by_contra hneg
    by_cases h0 : j = 0
    · subst h0
      simp only [PiLp.add_apply, PiLp.smul_apply, hu, if_true, smul_eq_mul, mul_one,
        not_le] at hneg
      have hb : 0 ≤ b 0 := (e z).2
      have hb' : 0 ≤ (b + (-b 0) • u) 0 := by simp [hu]
      have := (hint' _ (hv (-b 0) (by rw [abs_neg, abs_of_nonneg hb]; linarith [neg_abs_le τ])
        hb')).2
      simp [hu] at this
    · simp [hu, Ne.symm h0] at hneg
      exact absurd (e z).2 (not_le.2 hneg)
  let H : EuclideanSpace ℝ (Fin 2) → ℝ := h ∘ (e.extend (𝓡∂ 2)).symm
  have hHs : ∀ v ∈ e.target, DifferentiableAt ℝ H v.1 := fun v hv => by
    have hsub : T ⊆ (𝓡∂ 2) '' e.target := fun a ha => by
      simp only [T, OpenPartialHomeomorph.extend_target] at ha
      exact ⟨(𝓡∂ 2).symm a, ha.1, (𝓡∂ 2).right_inv ha.2⟩
    have hH : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ) ∞ H T :=
      hh.comp_contMDiffOn ((contMDiffOn_extend_symm he).mono hsub)
    exact ((contMDiffOn_iff_contDiffOn.1 hH).contDiffAt (hint' v hv).1).differentiableAt (by simp)
  let φ : ℝ → ℝ := fun τ => ε * H (b + τ • u)
  have hφd : ∀ τ, |τ| ≤ r → HasDerivAt φ (ε * fderiv ℝ H (b + τ • u) u) τ := fun τ hτ => by
    obtain ⟨v, hv, hve⟩ := hline τ hτ
    have h2 : HasDerivAt (fun σ : ℝ => b + σ • u) u τ := by
      simpa using ((hasDerivAt_id τ).smul_const u).const_add b
    have h1 := (hHs v hv).hasFDerivAt
    rw [hve] at h1
    exact (h1.comp_hasDerivAt τ h2).const_mul ε
  have hval : ∀ τ, |τ| ≤ r → ∀ y ∈ e.source, (e y).1 = b + τ • u → φ τ = ε * h y := by
    intro τ hτ y hy hey
    show ε * h ((e.extend (𝓡∂ 2)).symm (b + τ • u)) = _
    rw [← hey, show (e y).1 = e.extend (𝓡∂ 2) y from rfl,
      (e.extend (𝓡∂ 2)).left_inv (by simpa using hy)]
  have hφpos : ∀ τ, |τ| ≤ r → τ ≠ 0 → 0 < τ * (ε * fderiv ℝ H (b + τ • u) u) := by
    intro τ hτ hτ0
    obtain ⟨v, hv, hve⟩ := hline τ hτ
    set y := e.symm v
    have hys : y ∈ e.source := e.map_target hv
    have hey : (e y).1 = b + τ • u := by rw [e.right_inv hv, hve]
    have hyz : y ≠ z := fun h' => by
      have := congrArg (fun a : EuclideanSpace ℝ (Fin 2) => a j) (h' ▸ hey : (e z).1 = b + τ • u)
      simp [b, hu, hτ0] at this
    refine lt_of_lt_of_eq (hinc y hys hyz) ?_
    have hev : h =ᶠ[𝓝 y] H ∘ fun q => (e q).1 := by
      filter_upwards [e.open_source.mem_nhds hys] with q hq
      simp only [H, comp_apply]
      rw [show (e q).1 = e.extend (𝓡∂ 2) q from rfl,
        (e.extend (𝓡∂ 2)).left_inv (by simpa using hq)]
    have hd1 : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun q => (e q).1) y :=
      (((𝓡∂ 2).contMDiff (n := ∞)).mdifferentiableAt (by simp)).comp y
        ((contMDiffAt_of_mem_maximalAtlas he hys).mdifferentiableAt (by simp))
    have hd2 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ) H ((e y).1) := by
      rw [hey, ← hve]
      exact (hHs v hv).mdifferentiableAt
    rw [hev.mfderiv_eq]
    refine (mfderiv_comp_apply y hd2 hd1 (X y)).trans ?_
    rw [mfderiv_eq_fderiv, hey]
    show fderiv ℝ H (b + τ • u) (show EuclideanSpace ℝ (Fin 2) from
      mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun q => (e q).1) y (X y)) = _
    rw [hlin y hys, show (WithLp.toLp 2 fun i : Fin 2 => (if (i : ℕ) < 1 then -1 else 1) *
        ((e y).1 i - (e z).1 i)) = (τ * ε) • u from PiLp.ext fun i => by
      simp only [hey, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hu, hε]
      by_cases hi : i = j
      · subst hi; simp [b]
      · simp [b, hi], map_smul, smul_eq_mul, mul_assoc]
  have hr0 : |(0 : ℝ)| ≤ r := by simpa using hr.le
  set τ := (e x).1 j - (e z).1 j
  have hτr : |τ| = r := hj
  have hxe : (e x).1 = b + τ • u := PiLp.ext fun i => by
    simp only [PiLp.add_apply, PiLp.smul_apply, hu, smul_eq_mul]
    by_cases hi : i = j
    · subst hi; simp [b, τ]
    · simp [b, hi, hoff i hi]
  rw [← hval τ hτr.le x hx hxe, show (0 : ℝ) = φ 0 from
    ((hval 0 hr0 z hz (by simp [b])).trans (by rw [hz0, mul_zero])).symm]
  have hcont : ContinuousOn φ (Icc (-r) r) := fun σ hσ =>
    (hφd σ (abs_le.2 hσ)).continuousAt.continuousWithinAt
  rcases (abs_eq hr.le).1 hτr with h1 | h1 <;> rw [h1]
  · refine (strictMonoOn_of_deriv_pos (convex_Icc 0 r) (hcont.mono (Icc_subset_Icc_left (by
      linarith))) fun σ hσ => ?_) (left_mem_Icc.2 hr.le) (right_mem_Icc.2 hr.le) hr
    rw [interior_Icc] at hσ
    have hσr : |σ| ≤ r := by rw [abs_of_pos hσ.1]; exact hσ.2.le
    rw [(hφd σ hσr).deriv]
    exact (mul_pos_iff_of_pos_left hσ.1).1 (hφpos σ hσr hσ.1.ne')
  · refine (strictAntiOn_of_deriv_neg (convex_Icc (-r) 0) (hcont.mono (Icc_subset_Icc_right
      hr.le)) fun σ hσ => ?_) (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
      (by linarith)
    rw [interior_Icc] at hσ
    have hσr : |σ| ≤ r := by rw [abs_of_neg hσ.2]; linarith [hσ.1]
    rw [(hφd σ hσr).deriv]
    exact neg_of_mul_pos_right (hφpos σ hσr hσ.2.ne) hσ.2.le

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

namespace DecomposingSurface

variable (S : DecomposingSurface γ)

/-- The surface is Hausdorff. -/
theorem t2Space_surface : T2Space S.Surface :=
  T2Space.of_injective_continuous (f := fun x : S.Surface => S.tube (x, 0))
    (fun _ _ e => congrArg Prod.fst (S.isDecomposingTube.2.1.injective e))
    (S.isDecomposingTube.1.continuous.comp (continuous_id.prodMk continuous_const))

/-- A field of the manifold read on the product neighbourhood. -/
def pullField (w : ∀ q : M, TangentSpace (𝓡∂ 3) q) :
    ∀ p : S.Surface × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) p :=
  VectorField.mpullback ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube w

/-- The differential carries it back to the field. -/
theorem mfderiv_pullField (w : ∀ q : M, TangentSpace (𝓡∂ 3) q) (p : S.Surface × ℝ) :
    mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube p (S.pullField w p) = w (S.tube p) :=
  ((ContinuousLinearMap.IsInvertible.inverse_apply_eq
    (f := mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube p)
    ⟨(S.isLocalDiffeomorph_tube p).mfderivToContinuousLinearEquiv (by simp), rfl⟩).1 rfl).symm

/-- It is smooth. -/
theorem contMDiff_pullField {w : ∀ q : M, TangentSpace (𝓡∂ 3) q}
    (hw : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ fun q => (⟨q, w q⟩ : TangentBundle (𝓡∂ 3) M)) :
    ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).tangent ∞ fun p =>
      (⟨p, S.pullField w p⟩ : TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S.Surface × ℝ)) :=
  hw.mpullback_vectorField S.isDecomposingTube.1
    (fun p => ⟨(S.isLocalDiffeomorph_tube p).mfderivToContinuousLinearEquiv (by simp), rfl⟩) le_rfl

/-- A height and a field with the boundary behaviour of a balanced diagram, the field along the
slices of a thin slab. -/
structure IsBoundaryPair (f : M → ℝ) (w : ∀ q : M, TangentSpace (𝓡∂ 3) q) (U : Set M) (c₁ : ℝ) :
    Prop where
  /-- The slab has a width. -/
  pos : 0 < c₁
  /-- The set is open. -/
  isOpen : IsOpen U
  /-- It contains the boundary. -/
  boundary_subset : (𝓡∂ 3).boundary M ⊆ U
  /-- The height is smooth. -/
  contMDiff_height : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f
  /-- The field is smooth. -/
  contMDiff_field :
    ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ fun q => (⟨q, w q⟩ : TangentBundle (𝓡∂ 3) M)
  /-- The height is low on `R₋`. -/
  eq_rMinus : ∀ q ∈ γ.rMinus, f q = -1
  /-- The height is high on `R₊`. -/
  eq_rPlus : ∀ q ∈ γ.rPlus, f q = 1
  /-- The height vanishes on the sutures. -/
  eq_suture : ∀ i z, f (γ.suture i z) = 0
  /-- The height is between the ends. -/
  mem_Icc : ∀ q, f q ∈ Icc (-1 : ℝ) 1
  /-- The height is strictly between them inside. -/
  mem_Ioo : ∀ q ∈ (𝓡∂ 3).interior M, f q ∈ Ioo (-1 : ℝ) 1
  /-- The field has the boundary behaviour. -/
  isBoundaryVector : ∀ q, γ.IsBoundaryVector q (w q)
  /-- Field and differential have no zero. -/
  ne_zero : ∀ q ∈ U, w q ≠ 0 ∧ mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q ≠ 0
  /-- The height increases along the field off the edges. -/
  increases : ∀ q ∈ U, q ∉ γ.edges → 0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q (w q))
  /-- The field is along the slices of the slab. -/
  pullField_snd : ∀ p : S.Surface × ℝ, |p.2| < c₁ →
    (show EuclideanSpace ℝ (Fin 2) × ℝ from S.pullField w p).2 = 0

/-- A boundary pair on a thin slab with vertical slices. -/
theorem exists_isBoundaryPair (hT : γ.tori = ∅) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hv : S.HasVerticalSlices c₀) :
    ∃ f w U c₁, c₁ ≤ c₀ ∧ S.IsBoundaryPair f w U c₁ := by
  obtain ⟨f, w, U, c₁, hU, hUb, hf, hw, ⟨h1, h2, h3⟩, hle, hlt, hbv, hne, hinc, hc₁, hc₁₀, hsl⟩ :=
    S.exists_boundaryHeight_slices hT hc₀ hv
  exact ⟨f, w, U, c₁, hc₁₀, hc₁, hU, hUb, hf, hw, h1, h2, h3, hle, hlt, hbv, hne, hinc,
    fun p hp => hsl p hp _ (S.mfderiv_pullField w p)⟩

/-- Over the boundary a vector along the surface that leaves it leaves the manifold. -/
theorem mfderiv_tube_apply_zero_ne {x : S.Surface} (hx : x ∈ (𝓡∂ 2).boundary S.Surface) (s : ℝ)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v 0 ≠ 0) :
    (show EuclideanSpace ℝ (Fin 3) from mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube (x, s)
      ((v, 0) : EuclideanSpace ℝ (Fin 2) × ℝ)) 0 ≠ 0 := by
  obtain ⟨hts, -, htd, htb, -, -, -⟩ := S.isDecomposingTube
  let D : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube (x, s)
  have key : ∀ u : EuclideanSpace ℝ (Fin 2), u 0 < 0 → (D (u, 0)) 0 < 0 := by
    intro u hu
    obtain ⟨-, ε, hε, h1⟩ := (Manifold.isOutwardPointing_iff_apply_zero_neg x u).2 ⟨hx, hu⟩
    have hout : Manifold.IsOutwardPointing ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (x, s)
        ((u, 0) : EuclideanSpace ℝ (Fin 2) × ℝ) := by
      refine ⟨?_, ε, hε, fun t h0 h2 => ?_⟩
      · show (x, s) ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S.Surface × ℝ)
        rw [ModelWithCorners.boundary_of_boundaryless_right]
        exact ⟨hx, mem_univ _⟩
      · rw [extChartAt_prod, modelWithCorners_prod_coe, range_prodMap, interior_prod_eq]
        exact ⟨h1 t h0 h2, by simp⟩
    exact ((Manifold.isOutwardPointing_iff_apply_zero_neg (S.tube (x, s)) _).1
      (hout.map_mfderiv ((hts _).mdifferentiableAt (by simp)) (htd _) ((htb (x, s)).2 hx))).2
  show (D (v, 0)) 0 ≠ 0
  rcases lt_or_gt_of_ne hv with h | h
  · exact (key v h).ne
  · have h' := key (-v) (by simpa using h)
    rw [show ((-v, 0) : EuclideanSpace ℝ (Fin 2) × ℝ) = -(v, 0) by simp, map_neg] at h'
    simp only [PiLp.neg_apply, neg_lt_zero] at h'
    exact h'.ne'

/-- The boundary pair restricted to the surface extends with saddles only, at height zero. -/
theorem exists_saddlePair (hT : γ.tori = ∅) (hS : S.IsGood) {f : M → ℝ}
    {w : ∀ q : M, TangentSpace (𝓡∂ 3) q} {U : Set M} {c₁ : ℝ} (hp : S.IsBoundaryPair f w U c₁) :
    ∃ (g : S.Surface → ℝ) (X : ∀ x : S.Surface, TangentSpace (𝓡∂ 2) x) (W : Set S.Surface),
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ g ∧
      ContMDiff (𝓡∂ 2) (𝓡∂ 2).tangent ∞
        (fun x => (⟨x, X x⟩ : TangentBundle (𝓡∂ 2) S.Surface)) ∧
      IsOpen W ∧ (𝓡∂ 2).boundary S.Surface ⊆ W ∧
      (∀ x ∈ W, S.tube (x, 0) ∈ U ∧ X x ≠ 0 ∧ g x = f (S.tube (x, 0)) ∧
        (show EuclideanSpace ℝ (Fin 2) × ℝ from S.pullField w (x, 0)) = (X x, 0)) ∧
      (∀ x ∈ (𝓡∂ 2).interior S.Surface, |g x| < 1) ∧ {x | X x = 0}.Finite ∧
      (∀ z, X z = 0 → g z = 0 ∧ z ∈ (𝓡∂ 2).interior S.Surface ∧
        ∃ e ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ S.Surface, z ∈ e.source ∧
          e.source ⊆ (𝓡∂ 2).interior S.Surface ∧ ∀ q ∈ e.source,
            (show EuclideanSpace ℝ (Fin 2) from
                mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun r => (e r).1) q (X q)) =
              WithLp.toLp 2 fun i : Fin 2 =>
                (if (i : ℕ) < 1 then -1 else 1) * ((e q).1 i - (e z).1 i)) ∧
      ∀ x ∈ (𝓡∂ 2).interior S.Surface, X x ≠ 0 →
        0 < (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) g x (X x)) := by
  obtain ⟨hts, hte, htd, htb, -, htf, -⟩ := S.isDecomposingTube
  have := S.t2Space_surface
  let J := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)
  let G : S.Surface × ℝ → ℝ := f ∘ S.tube
  have hG : ContMDiff J 𝓘(ℝ, ℝ) ∞ G := hp.contMDiff_height.comp hts
  let g₀ : S.Surface → ℝ := fun x => G (x, 0)
  let X₀ : ∀ x : S.Surface, TangentSpace (𝓡∂ 2) x := fun x =>
    (show EuclideanSpace ℝ (Fin 2) × ℝ from S.pullField w (x, 0)).1
  have hι : ContMDiff (𝓡∂ 2) J ∞ fun x : S.Surface => ((x, 0) : S.Surface × ℝ) :=
    contMDiff_id.prodMk contMDiff_const
  have hX₀ : ContMDiff (𝓡∂ 2) (𝓡∂ 2).tangent ∞
      fun x => (⟨x, X₀ x⟩ : TangentBundle (𝓡∂ 2) S.Surface) :=
    (contMDiff_fst.comp ((contMDiff_equivTangentBundleProd (I := 𝓡∂ 2) (I' := 𝓘(ℝ, ℝ))
      (M := S.Surface) (M' := ℝ) (n := ∞)).comp
        ((S.contMDiff_pullField hp.contMDiff_field).comp hι))).congr fun x => rfl
  have hAX : ∀ x, (show EuclideanSpace ℝ (Fin 2) × ℝ from S.pullField w (x, 0)) = (X₀ x, 0) :=
    fun x => Prod.ext rfl (hp.pullField_snd (x, 0) (by simpa using hp.pos))
  have hX₀ne : ∀ x, S.tube (x, 0) ∈ U → X₀ x ≠ 0 := fun x hx h0 => (hp.ne_zero _ hx).1 (by
    rw [← S.mfderiv_pullField w (x, 0),
      show S.pullField w (x, 0) = 0 from (hAX x).trans (Prod.ext h0 rfl), map_zero])
  have hdg₀ : ∀ x (v : EuclideanSpace ℝ (Fin 2)),
      mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) g₀ x v =
        mfderiv J 𝓘(ℝ, ℝ) G (x, 0) ((v, 0) : EuclideanSpace ℝ (Fin 2) × ℝ) := fun x v => by
    have h := mfderiv_comp_apply x ((hG (x, 0)).mdifferentiableAt (by simp))
      ((hι x).mdifferentiableAt (by simp)) v
    rw [mfderiv_prod_left] at h
    exact h
  set U₀ : Set S.Surface := (fun x => S.tube (x, 0)) ⁻¹' U
  set E : Set S.Surface := (fun x => S.tube (x, 0)) ⁻¹' γ.edges
  have hU₀o : IsOpen U₀ := hp.isOpen.preimage (hts.continuous.comp hι.continuous)
  have hEb : ∀ x ∈ E, x ∈ (𝓡∂ 2).boundary S.Surface ∧
      S.tube (x, 0) ∈ γ.rPlus ∪ γ.rMinus := by
    rintro x ⟨i, z, h | h⟩ <;> change S.tube (x, 0) = _ at h
    · exact ⟨(htb (x, 0)).1 (h ▸ γ.collar_subset i (mem_range_self _)),
        Or.inr (h ▸ (γ.mem_rMinus_iff i (z, -1)).2 le_rfl)⟩
    · exact ⟨(htb (x, 0)).1 (h ▸ γ.collar_subset i (mem_range_self _)),
        Or.inl (h ▸ (γ.mem_rPlus_iff i (z, 1)).2 le_rfl)⟩
  have hg1 : ∀ x, S.tube (x, 0) ∈ γ.rPlus ∪ γ.rMinus → |g₀ x| = 1 := fun x hx => by
    rcases hx with h | h
    · simp [g₀, G, hp.eq_rPlus _ h]
    · simp [g₀, G, hp.eq_rMinus _ h]
  have hint : ∀ x ∈ (𝓡∂ 2).interior S.Surface, S.tube (x, 0) ∈ (𝓡∂ 3).interior M := fun x hx => by
    rw [← (𝓡∂ 3).compl_boundary]
    exact fun hb => ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint x).1 hx ((htb (x, 0)).1 hb)
  have hreach : ∀ x : S.Surface, ∀ r : ℝ, |r| = 1 → ∃ b ∈ connectedComponent x, g₀ b = r := by
    intro x r hr
    obtain ⟨b, hbx, hb⟩ := hS.nonempty_boundary x
    have hsub : connectedComponentIn ((𝓡∂ 2).boundary S.Surface) b ⊆ connectedComponent x := by
      rw [connectedComponent_eq hbx]
      exact isPreconnected_connectedComponentIn.subset_connectedComponent
        (mem_connectedComponentIn hb)
    rcases (abs_eq zero_le_one).1 hr with rfl | rfl
    · obtain ⟨y, hy, hy'⟩ := hS.meets_rPlus b hb
      exact ⟨y, hsub hy, hp.eq_rPlus _ hy'⟩
    · obtain ⟨y, hy, hy'⟩ := hS.meets_rMinus b hb
      exact ⟨y, hsub hy, hp.eq_rMinus _ hy'⟩
  obtain ⟨g, X, hg, hX, hgb, -, hglt, hXfin, hXlin, hXinc⟩ := exists_saddleHeight (hG.comp hι) hX₀
    (U := U₀) (E := E) hU₀o (fun x hx => hp.boundary_subset ((htb (x, 0)).2 hx))
    (fun x hx => ⟨(hEb x hx).1, hg1 x (hEb x hx).2⟩) (fun x => abs_le.2 (hp.mem_Icc _))
    (fun x hx => abs_lt.2 (hp.mem_Ioo _ (hint x hx)))
    hX₀ne
    (fun x hx h0 => by
      obtain ⟨hxb, hxR⟩ := hEb x hx
      obtain ⟨ξ, -, hξ⟩ := Manifold.exists_inwardSection (n := 2) S.Surface
      refine (hp.ne_zero _ (hp.boundary_subset ((htb (x, 0)).2 hxb))).2
        (mfderiv_eq_zero_of_inward (e := ξ x) hxb (hp.contMDiff_height _) ?_
          ((hdg₀ x _).symm.trans ?_) ?_ (hξ x hxb).ne')
      · rcases hxR with h | h
        · exact Or.inl (.of_forall fun r => (hp.mem_Icc _).2.trans (hp.eq_rPlus _ h).ge)
        · exact Or.inr (.of_forall fun r => (hp.eq_rMinus _ h).le.trans (hp.mem_Icc _).1)
      · show mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) g₀ x (ξ x) = 0
        rw [show mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) g₀ x = 0 from h0]
        rfl
      · have hc : (fun r : ℝ => G (x, r)) =ᶠ[𝓝 0] fun _ => G (x, 0) := by
          filter_upwards [Icc_mem_nhds (neg_one_lt_zero (R := ℝ)) one_pos] with r hr
          rcases hxR with h | h
          · exact (hp.eq_rPlus _ ((htf x hxb r hr).1.2 h)).trans (hp.eq_rPlus _ h).symm
          · exact (hp.eq_rMinus _ ((htf x hxb r hr).2.1.2 h)).trans (hp.eq_rMinus _ h).symm
        have h := mfderiv_comp_apply 0 ((hG (x, 0)).mdifferentiableAt (by simp))
          ((mdifferentiableAt_const (c := x)).prodMk
            (mdifferentiableAt_id (I := 𝓘(ℝ, ℝ)) (x := (0 : ℝ)))) (1 : ℝ)
        rw [mfderiv_prod_right] at h
        refine h.symm.trans ?_
        show mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r => G (x, r)) 0 (1 : ℝ) = 0
        rw [hc.mfderiv_eq, mfderiv_const]
        rfl)
    (fun x hx hxE => by
      refine lt_of_lt_of_eq (hp.increases _ hx hxE) ?_
      have h1 := mfderiv_comp_apply (x, (0 : ℝ))
        ((hp.contMDiff_height _).mdifferentiableAt (by simp))
        ((hts (x, 0)).mdifferentiableAt (by simp)) (S.pullField w (x, 0))
      rw [S.mfderiv_pullField] at h1
      exact h1.symm.trans ((congrArg (mfderiv J 𝓘(ℝ, ℝ) G (x, 0)) (hAX x)).trans
        (hdg₀ x _).symm))
    (fun x hx hx1 => by
      have hA' : S.tube (x, 0) ∈ γ.annuli := by
        rcases SuturedManifold.mem_rPlus_or_rMinus_or_annuli hT ((htb (x, 0)).2 hx) with
          (h | h) | h
        exacts [absurd (hg1 x (Or.inl h)) hx1.ne, absurd (hg1 x (Or.inr h)) hx1.ne, h]
      obtain ⟨i, ⟨z, t⟩, ht, hq⟩ := mem_iUnion.1 hA'
      obtain ⟨r, -, hr⟩ := (hp.isBoundaryVector _).2.2 i z t ht hq
      have h0 : (show EuclideanSpace ℝ (Fin 3) from w (S.tube (x, 0))) 0 = 0 := by
        rw [hr, PiLp.smul_apply, smul_eq_mul]
        refine mul_eq_zero_of_right r ?_
        exact Manifold.mfderiv_apply_zero_eq_zero
          (((γ.collar i).contMDiff (z, t)).mdifferentiableAt (by simp) |>.comp t
            ((mdifferentiableAt_const (c := z)).prodMk mdifferentiableAt_id))
          BoundarylessManifold.isInteriorPoint (γ.collar_subset i (mem_range_self _)) (1 : ℝ)
      have hX00 : (show EuclideanSpace ℝ (Fin 2) from X₀ x) 0 = 0 := by
        by_contra hn
        refine S.mfderiv_tube_apply_zero_ne hx 0 hn ?_
        exact (congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 0)
          ((congrArg (mfderiv J (𝓡∂ 3) S.tube (x, 0)) (hAX x).symm).trans
            (S.mfderiv_pullField w (x, 0)))).trans h0
      refine ⟨fun hout => ?_, fun hout => ?_⟩ <;>
        have h2 := ((Manifold.isOutwardPointing_iff_apply_zero_neg x _).1 hout).2
      · exact h2.ne hX00
      · exact h2.ne ((congrArg Neg.neg hX00).trans neg_zero))
    hreach
  refine ⟨g, X, interior {x | g x = g₀ x ∧ X x = X₀ x} ∩ U₀, hg, hX, isOpen_interior.inter hU₀o,
    fun x hx => ⟨mem_interior_iff_mem_nhds.2 ((hgb x hx).1.and (hgb x hx).2),
      hp.boundary_subset ((htb (x, 0)).2 hx)⟩, fun x hx => ?_, hglt, hXfin, hXlin,
    fun x hx h0 => hXinc x (fun hE => ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint x).1 hx
      (hEb x hE).1) h0⟩
  obtain ⟨h1, h2⟩ := (interior_subset hx.1 : x ∈ {x | g x = g₀ x ∧ X x = X₀ x})
  exact ⟨hx.2, h2 ▸ hX₀ne x hx.2, h1, (hAX x).trans (by rw [h2])⟩

/-- A height and a field on the surface with saddles only, a weight `lam` that is one on the zone
`u` about the boundary and lives where they agree with the boundary pair, a factor `a` that is
one on the zone `N` about the saddles and zero on `u`, and boxes about the saddles. -/
structure IsBlend (f : M → ℝ) (w : ∀ q : M, TangentSpace (𝓡∂ 3) q) (U : Set M)
    (g : S.Surface → ℝ) (X : ∀ x : S.Surface, TangentSpace (𝓡∂ 2) x) (lam a : S.Surface → ℝ)
    (u N : Set S.Surface) : Prop where
  /-- The height is smooth. -/
  contMDiff_height : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ g
  /-- The field is smooth. -/
  contMDiff_field :
    ContMDiff (𝓡∂ 2) (𝓡∂ 2).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡∂ 2) S.Surface)
  /-- The weight is smooth. -/
  contMDiff_weight : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ lam
  /-- The factor is smooth. -/
  contMDiff_factor : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ a
  /-- The zone about the boundary is open. -/
  isOpen_boundaryZone : IsOpen u
  /-- The zone about the saddles is open. -/
  isOpen_saddleZone : IsOpen N
  /-- The boundary is in its zone. -/
  boundary_subset : (𝓡∂ 2).boundary S.Surface ⊆ u
  /-- The closed zone is in the set of the boundary pair. -/
  closure_subset : ∀ x ∈ closure u, S.tube (x, 0) ∈ U
  /-- The values in the zone about the boundary. -/
  eq_boundaryZone : ∀ x ∈ u, lam x = 1 ∧ a x = 0
  /-- The values in the zone about the saddles. -/
  eq_saddleZone : ∀ x ∈ N, lam x = 0 ∧ a x = 1
  /-- The factor is between zero and one. -/
  factor_mem_Icc : ∀ x, a x ∈ Icc (0 : ℝ) 1
  /-- The pairs agree where the weight lives. -/
  agree : ∀ x, lam x ≠ 0 → g x = f (S.tube (x, 0)) ∧
    (show EuclideanSpace ℝ (Fin 2) × ℝ from S.pullField w (x, 0)) = (X x, 0)
  /-- The height is strictly between the ends inside. -/
  abs_lt : ∀ x ∈ (𝓡∂ 2).interior S.Surface, |g x| < 1
  /-- There are finitely many zeros. -/
  finite : {x | X x = 0}.Finite
  /-- They lie in their zone. -/
  zero_mem : ∀ x, X x = 0 → x ∈ N
  /-- The height increases elsewhere off the zone about the boundary. -/
  increases : ∀ x ∉ u, X x ≠ 0 → 0 < (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) g x (X x))
  /-- Each zero has a box. -/
  exists_box : ∀ z, X z = 0 → g z = 0 ∧
    ∃ (e : OpenPartialHomeomorph S.Surface (EuclideanHalfSpace 2)) (r η : ℝ),
      e ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ S.Surface ∧ z ∈ e.source ∧
      e.source ⊆ (𝓡∂ 2).interior S.Surface ∩ N ∧ 0 < r ∧ 0 < η ∧
      (∀ v : EuclideanHalfSpace 2, (∀ i, |v.1 i - (e z).1 i| ≤ r) → v ∈ e.target) ∧
      (∀ x ∈ e.source, (show EuclideanSpace ℝ (Fin 2) from
        mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun y => (e y).1) x (X x)) =
          WithLp.toLp 2 fun i : Fin 2 =>
            (if (i : ℕ) < 1 then -1 else 1) * ((e x).1 i - (e z).1 i)) ∧
      (∀ x ∈ e.source, x ≠ z → 0 < (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) g x (X x))) ∧
      ∀ x ∈ e.source, ∀ j : Fin 2, |(e x).1 j - (e z).1 j| = r →
        (∀ i, i ≠ j → (e x).1 i = (e z).1 i) → η < (if (j : ℕ) < 1 then -1 else 1) * g x

/-- A linear saddle has a box with the height away from zero at the ends of its axes. -/
theorem exists_box_of_chart {g : S.Surface → ℝ} {X : ∀ x : S.Surface, TangentSpace (𝓡∂ 2) x}
    (hg : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ g) {z : S.Surface} (hgz : g z = 0)
    {N : Set S.Surface} (hNo : IsOpen N) (hzN : z ∈ N)
    {e₀ : OpenPartialHomeomorph S.Surface (EuclideanHalfSpace 2)}
    (he₀ : e₀ ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ S.Surface) (hze : z ∈ e₀.source)
    (heint : e₀.source ⊆ (𝓡∂ 2).interior S.Surface)
    (hlin : ∀ q ∈ e₀.source, (show EuclideanSpace ℝ (Fin 2) from
        mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun r => (e₀ r).1) q (X q)) =
      WithLp.toLp 2 fun i : Fin 2 => (if (i : ℕ) < 1 then -1 else 1) * ((e₀ q).1 i - (e₀ z).1 i))
    (hinc : ∀ x ∈ e₀.source, X x ≠ 0 → 0 < (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) g x (X x))) :
    ∃ (e : OpenPartialHomeomorph S.Surface (EuclideanHalfSpace 2)) (r η : ℝ),
      e ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ S.Surface ∧ z ∈ e.source ∧
      e.source ⊆ (𝓡∂ 2).interior S.Surface ∩ N ∧ 0 < r ∧ 0 < η ∧
      (∀ v : EuclideanHalfSpace 2, (∀ i, |v.1 i - (e z).1 i| ≤ r) → v ∈ e.target) ∧
      (∀ x ∈ e.source, (show EuclideanSpace ℝ (Fin 2) from
        mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun y => (e y).1) x (X x)) =
          WithLp.toLp 2 fun i : Fin 2 =>
            (if (i : ℕ) < 1 then -1 else 1) * ((e x).1 i - (e z).1 i)) ∧
      (∀ x ∈ e.source, x ≠ z → 0 < (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) g x (X x))) ∧
      ∀ x ∈ e.source, ∀ j : Fin 2, |(e x).1 j - (e z).1 j| = r →
        (∀ i, i ≠ j → (e x).1 i = (e z).1 i) → η < (if (j : ℕ) < 1 then -1 else 1) * g x := by
  set e := e₀.restr N
  have hes : e.source = e₀.source ∩ N := by rw [e₀.restr_source' _ hNo]
  have he : e ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ S.Surface :=
    restr_mem_maximalAtlas (contDiffGroupoid ∞ (𝓡∂ 2)) he₀ hNo
  have hes' : ∀ {x}, x ∈ e.source → x ∈ e₀.source ∧ x ∈ N := fun {x} hx => by rwa [hes] at hx
  have hzs : z ∈ e.source := hes ▸ ⟨hze, hzN⟩
  obtain ⟨V₀, hV₀o, hV₀⟩ := isOpen_induced_iff.1 e.open_target
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 (hV₀o.mem_nhds
    (show (e z).1 ∈ V₀ from (Set.ext_iff.1 hV₀ (e z)).2 (e.map_source hzs)))
  have hbox : ∀ v : EuclideanHalfSpace 2, (∀ i, |v.1 i - (e z).1 i| ≤ r / 2) → v ∈ e.target := by
    refine fun v hv => (Set.ext_iff.1 hV₀ v).1 (hrV ?_)
    rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq]
    have h2 : ∀ i, ‖(v.1 - (e z).1) i‖ ^ 2 ≤ (r / 2) ^ 2 := fun i => by
      rw [Real.norm_eq_abs, PiLp.sub_apply]
      exact pow_le_pow_left₀ (abs_nonneg _) (hv i) 2
    rw [Real.sqrt_lt' hr, Fin.sum_univ_two]
    nlinarith [h2 0, h2 1]
  have hlin' : ∀ x ∈ e.source, (show EuclideanSpace ℝ (Fin 2) from
      mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun y => (e y).1) x (X x)) =
      WithLp.toLp 2 fun i : Fin 2 => (if (i : ℕ) < 1 then -1 else 1) * ((e x).1 i - (e z).1 i) :=
    fun x hx => hlin x (hes' hx).1
  have hinc' : ∀ x ∈ e.source, x ≠ z → 0 < (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) g x (X x)) := by
    refine fun x hx hxz => hinc x (hes' hx).1 fun h0 => hxz ?_
    have h : (WithLp.toLp 2 fun i : Fin 2 =>
        (if (i : ℕ) < 1 then -1 else 1) * ((e₀ x).1 i - (e₀ z).1 i)) =
          (0 : EuclideanSpace ℝ (Fin 2)) := by
      rw [← hlin x (hes' hx).1, h0, map_zero]
      rfl
    refine e₀.injOn (hes' hx).1 hze (Subtype.ext (PiLp.ext fun i => ?_))
    refine sub_eq_zero.1 ((mul_eq_zero.1 (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v i) h)
      ).resolve_left ?_)
    split_ifs <;> norm_num
  set A : Set S.Surface := {x | x ∈ e.source ∧ ∃ j : Fin 2, |(e x).1 j - (e z).1 j| = r / 2 ∧
    ∀ i, i ≠ j → (e x).1 i = (e z).1 i}
  have hA : A.Finite := by
    refine Set.Finite.of_finite_image (f := fun x => (e x).1) (Set.Finite.subset
      (finite_range fun q : Fin 2 × Bool =>
        (e z).1 + (if q.2 then r / 2 else -(r / 2)) • EuclideanSpace.single q.1 1) ?_)
      fun x hx y hy hxy => e.injOn hx.1 hy.1 (Subtype.ext hxy)
    rintro _ ⟨x, ⟨-, j, hj, hoff⟩, rfl⟩
    rcases (abs_eq (half_pos hr).le).1 hj with h | h
    · refine ⟨(j, true), PiLp.ext fun i => ?_⟩
      by_cases hi : i = j
      · subst hi; simp; linarith
      · simp [hi, hoff i hi]
    · refine ⟨(j, false), PiLp.ext fun i => ?_⟩
      by_cases hi : i = j
      · subst hi; simp; linarith
      · simp [hi, hoff i hi]
  have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ x ∈ A, ∀ j : Fin 2, |(e x).1 j - (e z).1 j| = r / 2 →
      (∀ i, i ≠ j → (e x).1 i = (e z).1 i) → η < (if (j : ℕ) < 1 then -1 else 1) * g x := by
    refine hA.eventually_all.2 fun x hx => eventually_all.2 fun j => ?_
    by_cases hj : |(e x).1 j - (e z).1 j| = r / 2 ∧ ∀ i, i ≠ j → (e x).1 i = (e z).1 i
    · have hpos := height_pos_of_axis he (fun y hy => heint (hes' hy).1) hzs hg hgz hlin' hinc'
        (half_pos hr) hbox hx.1 j hj.1 hj.2
      filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hpos)] with η hη _ _
      exact hη
    · exact .of_forall fun η h1 h2 => absurd ⟨h1, h2⟩ hj
  obtain ⟨η, hη, hη0⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨e, r / 2, η, he, hzs, fun x hx => ⟨heint (hes' hx).1, (hes' hx).2⟩, half_pos hr, hη0,
    hbox, hlin', hinc', fun x hx j h1 h2 => hη x ⟨hx, j, h1, h2⟩ j h1 h2⟩

/-- Blending data for a boundary pair on a good surface. -/
theorem exists_isBlend (hT : γ.tori = ∅) (hS : S.IsGood) {f : M → ℝ}
    {w : ∀ q : M, TangentSpace (𝓡∂ 3) q} {U : Set M} {c₁ : ℝ} (hp : S.IsBoundaryPair f w U c₁) :
    ∃ g X lam a u N, S.IsBlend f w U g X lam a u N := by
  obtain ⟨g, X, W, hg, hX, hWo, hWb, hW, hglt, hfin, hlin, hinc⟩ := S.exists_saddlePair hT hS hp
  have := S.t2Space_surface
  have hbc : IsClosed ((𝓡∂ 2).boundary S.Surface) :=
    ModelWithCorners.isClosed_boundary (I := 𝓡∂ 2) (n := ∞) (by simp)
  obtain ⟨u', hu'o, hbu', hu'W⟩ := normal_exists_closure_subset hbc hWo hWb
  obtain ⟨u, huo, hbu, huu'⟩ := normal_exists_closure_subset hbc hu'o hbu'
  obtain ⟨lam, hlam1, hlam0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡∂ 2)
    (n := ⊤) (s := closure u) (t := closure u') isClosed_closure
    (huu'.trans (interior_maximal subset_closure hu'o))
  have hZN : {x | X x = 0} ⊆ interior (closure u')ᶜ := fun z hz => by
    rw [isClosed_closure.isOpen_compl.interior_eq]
    exact fun hzu => (hW z (hu'W hzu)).2.1 hz
  obtain ⟨a, ha1, ha0, haI⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡∂ 2)
    (n := ⊤) (t := (closure u')ᶜ) hfin.isClosed hZN
  set N : Set S.Surface := interior {x | a x = 1} ∩ (closure u')ᶜ
  have hNo : IsOpen N := isOpen_interior.inter isClosed_closure.isOpen_compl
  have hzN : ∀ z, X z = 0 → z ∈ N := fun z hz => ⟨mem_interior_iff_mem_nhds.2
    (ha1.filter_mono (nhds_le_nhdsSet (show z ∈ {x | X x = 0} from hz))), interior_subset (hZN hz)⟩
  refine ⟨g, X, lam, a, u, N, hg, hX, lam.contMDiff, a.contMDiff, huo, hNo, hbu,
    fun x hx => (hW x (hu'W (subset_closure (huu' hx)))).1,
    fun x hx => ⟨hlam1.self_of_nhdsSet x (subset_closure hx),
      ha0 x fun h => h (subset_closure (huu' (subset_closure hx)))⟩,
    fun x hx => ⟨hlam0 x hx.2, (interior_subset hx.1 : x ∈ {x | a x = 1})⟩, haI,
    fun x hx => (hW x (hu'W (of_not_not fun h => hx (hlam0 x h)))).2.2, hglt, hfin, hzN,
    fun x hx h0 => hinc x ?_ h0, fun z hz => ?_⟩
  · rw [← (𝓡∂ 2).compl_boundary]
    exact fun hb => hx (hbu hb)
  · obtain ⟨hgz, -, e₀, he₀, hze, heint, hl⟩ := hlin z hz
    exact ⟨hgz, S.exists_box_of_chart hg hgz hNo (hzN z hz) he₀ hze heint hl
      fun x hx h0 => hinc x (heint hx) h0⟩

end DecomposingSurface

end Sutured
