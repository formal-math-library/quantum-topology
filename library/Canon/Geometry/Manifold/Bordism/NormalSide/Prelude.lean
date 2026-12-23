import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Orientation

open Set Topology Filter Module
open scoped Manifold ContDiff

noncomputable section

namespace NormalSide

/-- The model space of the half-space model in dimension `n + 1`. -/
abbrev ModelE (n : ℕ) : Type := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)

/-- The last coordinate of the model space, as a continuous linear form. -/
def lastCoord (n : ℕ) : ModelE n →L[ℝ] ℝ :=
  (EuclideanSpace.proj (0 : Fin 1)).comp (ContinuousLinearMap.snd ℝ _ _)

/-- The last coordinate reads the single entry of the second factor. -/
theorem lastCoord_apply {n : ℕ} (v : ModelE n) : lastCoord n v = v.2 0 := rfl

/-- The last coordinate is not the zero form. -/
theorem lastCoord_ne_zero (n : ℕ) : lastCoord n ≠ 0 := by
  intro h
  have := congrArg (fun f : ModelE n →L[ℝ] ℝ => f (0, EuclideanSpace.single 0 1)) h
  simp [lastCoord_apply] at this

/-- A point of the model space lies in the range of the half-space model iff its last coordinate
is nonnegative. -/
theorem mem_range_iff {n : ℕ} (v : ModelE n) :
    v ∈ range ((𝓡 n).prod (𝓡∂ 1)) ↔ 0 ≤ lastCoord n v := by
  rw [ModelWithCorners.range_prod, ModelWithCorners.Boundaryless.range_eq_univ,
    range_modelWithCornersEuclideanHalfSpace]
  simp [lastCoord_apply]

/-- From a point of the range, moving along `w` leaves the range for all small positive times iff
the point has last coordinate `0` and `w` has negative last coordinate. -/
theorem eventually_not_mem_range_iff {n : ℕ} {p w : ModelE n}
    (hp : p ∈ range ((𝓡 n).prod (𝓡∂ 1))) :
    (∀ᶠ t in 𝓝[>] (0 : ℝ), p + t • w ∉ range ((𝓡 n).prod (𝓡∂ 1))) ↔
      lastCoord n p = 0 ∧ lastCoord n w < 0 := by
  rw [mem_range_iff] at hp
  have hlin : ∀ t : ℝ, lastCoord n (p + t • w) = lastCoord n p + t * lastCoord n w := fun t => by
    rw [map_add, map_smul, smul_eq_mul]
  simp only [mem_range_iff, hlin, not_le]
  constructor
  · intro h
    have hp0 : lastCoord n p = 0 := by
      by_contra hne
      have hpos : 0 < lastCoord n p := lt_of_le_of_ne hp (Ne.symm hne)
      have hc : Tendsto (fun t : ℝ => lastCoord n p + t * lastCoord n w) (𝓝[>] 0)
          (𝓝 (lastCoord n p)) := by
        have : Continuous fun t : ℝ => lastCoord n p + t * lastCoord n w := by fun_prop
        have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa using this
      obtain ⟨t, h1, h2⟩ := (h.and (hc.eventually (lt_mem_nhds hpos))).exists
      linarith
    obtain ⟨t, h1, h2⟩ := (h.and self_mem_nhdsWithin).exists
    refine ⟨hp0, ?_⟩
    rw [hp0, zero_add] at h1
    by_contra hw
    have : 0 ≤ t * lastCoord n w := mul_nonneg (le_of_lt h2) (not_lt.1 hw)
    linarith
  · rintro ⟨hp0, hw⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hp0, zero_add]
    exact mul_neg_of_pos_of_neg ht hw

/-- Fermat's step along a map from a boundaryless model: where the chart image of `ι y` has last
coordinate `0`, the last coordinate kills the derivative of `ι` at `y`. -/
theorem lastCoord_mfderiv {n k : ℕ} {M Y : Type*} [TopologicalSpace M]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) M]
    [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin k)) Y] (ι : Y → M) (y : Y)
    (h : lastCoord n (extChartAt ((𝓡 n).prod (𝓡∂ 1)) (ι y) (ι y)) = 0)
    (v : EuclideanSpace ℝ (Fin k)) :
    lastCoord n (mfderiv (𝓡 k) ((𝓡 n).prod (𝓡∂ 1)) ι y v) = 0 := by
  by_cases hd : MDifferentiableAt (𝓡 k) ((𝓡 n).prod (𝓡∂ 1)) ι y
  · rw [hd.mfderiv, ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ]
    set F := writtenInExtChartAt (𝓡 k) ((𝓡 n).prod (𝓡∂ 1)) y ι
    set u₀ := extChartAt (𝓡 k) y y
    have hF : DifferentiableAt ℝ F u₀ := by
      have := ((mdifferentiableAt_iff _ _).1 hd).2
      rwa [ModelWithCorners.Boundaryless.range_eq_univ, differentiableWithinAt_univ] at this
    have hmin : IsLocalMin (fun u => lastCoord n (F u)) u₀ := by
      refine Filter.Eventually.of_forall fun u => ?_
      have hu : F u ∈ range ((𝓡 n).prod (𝓡∂ 1)) := by
        simp only [F, writtenInExtChartAt, Function.comp_apply, extChartAt_coe]
        exact mem_range_self _
      have h0 : lastCoord n (F u₀) = 0 := by
        simp only [F, u₀, writtenInExtChartAt, Function.comp_apply, extChartAt_to_inv]
        exact h
      show lastCoord n (F u₀) ≤ lastCoord n (F u)
      rw [h0]
      exact (mem_range_iff _).1 hu
    have hd' := ((lastCoord n).hasFDerivAt.comp u₀ hF.hasFDerivAt).fderiv
    have h0 := hmin.fderiv_eq_zero
    have : (lastCoord n).comp (fderiv ℝ F u₀) = 0 := by
      rw [← hd']
      exact h0
    exact congrArg (fun f : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ => f v) this
  · rw [mfderiv_zero_of_not_mdifferentiableAt hd]
    show lastCoord n 0 = 0
    exact map_zero _

section Linear

variable {U V : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V] {n : ℕ}

/-- In a space of dimension the size of `ι`, two orientations agree iff they agree in being
equal to a third. -/
theorem orientation_eq_iff_iff {ι : Type*} [Fintype ι] [FiniteDimensional ℝ V]
    (h : Fintype.card ι = finrank ℝ V) (x y o : Orientation ℝ V ι) :
    x = y ↔ (x = o ↔ y = o) := by
  have h1 : o ≠ -o := Module.Ray.ne_neg_self o
  have h2 : -o ≠ o := h1.symm
  rcases x.eq_or_eq_neg o h with hx | hx <;> rcases y.eq_or_eq_neg o h with hy | hy <;>
    rw [hx, hy] <;> simp [h1, h2]

/-- Coordinates, in `c`, of the image of `u` under `T`, when `c` begins with the image of `e`:
nothing on the last vector, and the coordinates of `u` in `e` on the others. -/
theorem repr_map (T : U →ₗ[ℝ] V) (e : Basis (Fin n) ℝ U) (c : Basis (Fin (n + 1)) ℝ V)
    (hc : ∀ i, c i.castSucc = T (e i)) (u : U) :
    c.repr (T u) (Fin.last n) = 0 ∧ ∀ k, c.repr (T u) k.castSucc = e.repr u k := by
  have hsum : c.repr (T u) = ∑ j, Finsupp.single j.castSucc (e.repr u j) := by
    conv_lhs => rw [← e.sum_repr u]
    simp only [map_sum, map_smul, ← hc, Basis.repr_self, Finsupp.smul_single, smul_eq_mul,
      mul_one]
  refine ⟨?_, fun k => ?_⟩
  · rw [hsum, Finsupp.finsetSum_apply]
    simp [Fin.castSucc_ne_last]
  · rw [hsum, Finsupp.finsetSum_apply]
    simp [Finsupp.single_apply, Fin.castSucc_inj]

/-- When two bases of `V` begin with the images of two bases of `U`, the determinant of one in the
other is that of the two bases of `U` times the last coordinate of the last vector. -/
theorem det_eq (T : U →ₗ[ℝ] V) (e e' : Basis (Fin n) ℝ U) (c c' : Basis (Fin (n + 1)) ℝ V)
    (hc : ∀ i, c i.castSucc = T (e i)) (hc' : ∀ i, c' i.castSucc = T (e' i)) :
    c.det c' = c.repr (c' (Fin.last n)) (Fin.last n) * e.det e' := by
  rw [Basis.det_apply, Basis.det_apply, Matrix.det_succ_row _ (Fin.last n),
    Fin.sum_univ_castSucc]
  have h0 : ∀ j : Fin n, c.toMatrix c' (Fin.last n) j.castSucc = 0 := fun j => by
    rw [Basis.toMatrix_apply, hc' j]
    exact (repr_map T e c hc (e' j)).1
  have hsub : (c.toMatrix c').submatrix Fin.castSucc Fin.castSucc = e.toMatrix e' := by
    ext i j
    rw [Matrix.submatrix_apply, Basis.toMatrix_apply, Basis.toMatrix_apply, hc' j]
    exact (repr_map T e c hc (e' j)).2 i
  simp only [h0, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, Fin.succAbove_last, hsub,
    Basis.toMatrix_apply, Fin.val_last]
  rw [(Even.neg_one_pow ⟨n, rfl⟩ : (-1 : ℝ) ^ (n + n) = 1), one_mul]

/-- Two bases of `V` that begin with the images of bases of `U` inside the kernel of a nonzero
form `l`, each positive for `o` iff its first part is positive for `σ`, have last vectors on
which `l` takes values of one sign. -/
theorem mul_pos_of_orientation (l : V →ₗ[ℝ] ℝ) (hl : l ≠ 0) (T : U →ₗ[ℝ] V)
    (hT : ∀ u, l (T u) = 0) (o : Orientation ℝ V (Fin (n + 1))) (σ : Orientation ℝ U (Fin n))
    (e e' : Basis (Fin n) ℝ U) (c c' : Basis (Fin (n + 1)) ℝ V)
    (hc : ∀ i, c i.castSucc = T (e i)) (hc' : ∀ i, c' i.castSucc = T (e' i))
    (ho : c.orientation = o ↔ e.orientation = σ) (ho' : c'.orientation = o ↔ e'.orientation = σ) :
    0 < l (c (Fin.last n)) * l (c' (Fin.last n)) := by
  set a := c.repr (c' (Fin.last n)) (Fin.last n)
  have hlc : l (c' (Fin.last n)) = a * l (c (Fin.last n)) := by
    conv_lhs => rw [← c.sum_repr (c' (Fin.last n))]
    rw [map_sum, Fin.sum_univ_castSucc]
    simp [hc, hT, a]
  have hne : l (c (Fin.last n)) ≠ 0 := by
    intro h
    apply hl
    refine c.ext fun i => ?_
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using h
    · simp [hc, hT]
  have ha : 0 < a := by
    have := Module.Finite.of_basis c
    have := Module.Finite.of_basis e
    have hV : Fintype.card (Fin (n + 1)) = finrank ℝ V := (Module.finrank_eq_card_basis c).symm
    have hU : Fintype.card (Fin n) = finrank ℝ U := (Module.finrank_eq_card_basis e).symm
    have hcc := c.orientation_eq_iff_det_pos c'
    have hdet := det_eq T e e' c c' hc hc'
    rw [orientation_eq_iff_iff hV _ _ o, ho, ho', ← orientation_eq_iff_iff hU _ _ σ,
      e.orientation_eq_iff_det_pos e', hdet] at hcc
    have hd : e.det e' ≠ 0 := (e.isUnit_det e').ne_zero
    have hcd : c.det c' ≠ 0 := (c.isUnit_det c').ne_zero
    rw [hdet] at hcd
    have ha0 : a ≠ 0 := left_ne_zero_of_mul hcd
    rcases lt_or_gt_of_ne hd with hd | hd
    · by_contra hna
      have ha' : a < 0 := lt_of_le_of_ne (not_lt.1 hna) ha0
      have := hcc.2 (mul_pos_of_neg_of_neg ha' hd)
      linarith
    · have := hcc.1 hd
      by_contra hna
      have : a * e.det e' ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hna) hd.le
      linarith
  rw [hlc]
  have h2 : 0 < l (c (Fin.last n)) ^ 2 := by positivity
  nlinarith

/-- An injective linear map from a space with a basis of size `n` into a space of dimension
`n + 1` carries that basis into a basis of the target, completed by one last vector, positive for
`o` iff the first basis is positive for `σ`. -/
theorem exists_basis_completion [FiniteDimensional ℝ V] (hV : finrank ℝ V = n + 1)
    (T : U →ₗ[ℝ] V) (hT : Function.Injective T) (e : Basis (Fin n) ℝ U)
    (o : Orientation ℝ V (Fin (n + 1))) (σ : Orientation ℝ U (Fin n)) :
    ∃ c : Basis (Fin (n + 1)) ℝ V, (∀ i, c i.castSucc = T (e i)) ∧
      (c.orientation = o ↔ e.orientation = σ) := by
  have hli : LinearIndependent ℝ (T ∘ e) := e.linearIndependent.map' T (LinearMap.ker_eq_bot.2 hT)
  have hspan : Submodule.span ℝ (range (T ∘ e)) ≠ ⊤ := by
    intro h
    have := finrank_span_eq_card hli
    rw [h, finrank_top, hV, Fintype.card_fin] at this
    omega
  obtain ⟨w, hw⟩ : ∃ w, w ∉ Submodule.span ℝ (range (T ∘ e)) := by
    by_contra hall
    exact hspan (Submodule.eq_top_iff'.2 fun x => not_not.1 fun hx => hall ⟨x, hx⟩)
  have hcard : Fintype.card (Fin (n + 1)) = finrank ℝ V := by rw [hV, Fintype.card_fin]
  have hneg : -w ∉ Submodule.span ℝ (range (T ∘ e)) := fun h => hw (by simpa using h)
  let c := basisOfLinearIndependentOfCardEqFinrank
    (linearIndependent_finSnoc.2 ⟨hli, hw⟩) hcard
  let c' := basisOfLinearIndependentOfCardEqFinrank
    (linearIndependent_finSnoc.2 ⟨hli, hneg⟩) hcard
  have hc : ∀ i, c i.castSucc = T (e i) := fun i => by
    simp [c, Fin.snoc_castSucc]
  have hc' : ∀ i, c' i.castSucc = T (e i) := fun i => by
    simp [c', Fin.snoc_castSucc]
  by_cases h : c.orientation = o ↔ e.orientation = σ
  · exact ⟨c, hc, h⟩
  · refine ⟨c', hc', ?_⟩
    have hlast : c' (Fin.last n) = -c (Fin.last n) := by
      simp [c, c', Fin.snoc_last]
    have hdet : c.det c' = -1 := by
      rw [det_eq T e e c c' hc hc', e.det_self, mul_one, hlast, map_neg, c.repr_self]
      simp
    have hne : c.orientation ≠ c'.orientation := by
      rw [Ne, c.orientation_eq_iff_det_pos c', hdet]
      norm_num
    have hne' := mt (orientation_eq_iff_iff hcard c.orientation c'.orientation o).2 hne
    by_cases hP : c.orientation = o
    · have hQ : ¬ e.orientation = σ := fun hq => h ⟨fun _ => hq, fun _ => hP⟩
      have hP' : ¬ c'.orientation = o := fun hp => hne' ⟨fun _ => hp, fun _ => hP⟩
      exact ⟨fun hp => absurd hp hP', fun hq => absurd hq hQ⟩
    · have hQ : e.orientation = σ :=
        Classical.byContradiction fun hq => h ⟨fun hp => absurd hp hP, fun q => absurd q hq⟩
      have hP' : c'.orientation = o :=
        Classical.byContradiction fun hp' => hne' ⟨fun hp => absurd hp hP, fun p => absurd p hp'⟩
      exact ⟨fun _ => hQ, fun _ => hP'⟩

end Linear

/-- A property that, near each point of a preconnected set, agrees on the set with its value at
that point, holds on the whole set once it holds at one point. -/
theorem const_of_locally {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsPreconnected s)
    (P : X → Prop) (h : ∀ x ∈ s, ∀ᶠ z in 𝓝 x, z ∈ s → (P z ↔ P x)) {x y : X} (hx : x ∈ s)
    (hy : y ∈ s) (hPx : P x) : P y :=
  (hs.induction₂ (fun a b => P a ↔ P b)
    (fun a ha => by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (h a ha), self_mem_nhdsWithin] with z hz hzs
      exact (hz hzs).symm)
    (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ h₁ => h₁.symm) hx hy).1 hPx

/-- Under an embedding, the preimage of a preconnected set inside the range is preconnected. -/
theorem preimage_preconnected {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    {f : X → Z} (hf : IsEmbedding f) {C : Set Z} (hC : IsPreconnected C) (hCf : C ⊆ range f) :
    IsPreconnected (f ⁻¹' C) := by
  rw [← hf.isInducing.isPreconnected_image, image_preimage_eq_of_subset hCf]
  exact hC

end NormalSide
