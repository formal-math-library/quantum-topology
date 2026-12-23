/-
Inverses of piecewise affine maps that increase along lines.
-/
import Canon.Lemmas.DefectTQFT.Gray.PiecewiseAffine
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Separation.Basic

/-!
# Fibrewise inverses

A piecewise affine function on `ℝ × E` that is strictly increasing and onto along every line
`ℝ × {e}` has a piecewise affine inverse in the first variable: at every point one of its affine
pieces has a nonzero slope along the line.

## Main definitions and results

* `DefectTQFT.fibreInverse`: the inverse in the first variable.
* `DefectTQFT.isPiecewiseAffine_fibreInverse`.
* `DefectTQFT.exists_fibreHomeomorph`: the homeomorphism keeping the second coordinate.
-/

open Set Filter Topology

namespace DefectTQFT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a line along which it is strictly increasing, a piecewise affine function has at every
point a piece of nonzero slope. -/
theorem exists_piece_slope_ne_zero {A : Finset ((ℝ × E) →ᵃ[ℝ] ℝ)} {f : ℝ × E → ℝ}
    (hf : Continuous f) (hA : ∀ p, ∃ a ∈ A, f p = a p) {e : E}
    (hmono : StrictMono fun s => f (s, e)) (x : ℝ) :
    ∃ a ∈ A, a.linear ((1 : ℝ), (0 : E)) ≠ 0 ∧ f (x, e) = a (x, e) := by
  classical
  have line : ∀ (a : (ℝ × E) →ᵃ[ℝ] ℝ) (s : ℝ),
      a (s, e) = a.linear ((1 : ℝ), (0 : E)) * s + a ((0 : ℝ), e) := fun a s => by
    have h := a.map_vadd ((0 : ℝ), e) (s • ((1 : ℝ), (0 : E)))
    simp only [map_smul, smul_eq_mul, vadd_eq_add] at h
    simpa [mul_comm] using h
  let S : ((ℝ × E) →ᵃ[ℝ] ℝ) → Set ℝ := fun a => {s | f (s, e) = a (s, e)}
  let A' := A.filter fun a => a.linear ((1 : ℝ), (0 : E)) ≠ 0
  have hclosed : IsClosed (⋃ a ∈ A', S a) := by
    refine A'.finite_toSet.isClosed_biUnion fun a _ => ?_
    refine isClosed_eq (hf.comp (continuous_id.prodMk continuous_const)) ?_
    have h : (fun s : ℝ => a (s, e)) =
        fun s => a.linear ((1 : ℝ), (0 : E)) * s + a ((0 : ℝ), e) := funext (line a)
    rw [h]
    fun_prop
  have hfin :
      (⋃ a ∈ (A.filter fun a => a.linear ((1 : ℝ), (0 : E)) = 0 : Finset _), S a).Finite := by
    refine (Finset.finite_toSet _).biUnion fun a ha => Set.Subsingleton.finite fun s hs u hu => ?_
    have ha := (Finset.mem_filter.1 ha).2
    simp only [S, mem_ofPred_eq] at hs hu
    rw [line, ha, zero_mul] at hs hu
    exact hmono.injective (hs.trans hu.symm)
  have hdense : Dense (⋃ a ∈ A', S a) := by
    refine ((Set.Finite.countable hfin).dense_compl ℝ).mono fun s hs => ?_
    obtain ⟨a, ha, hfa⟩ := hA (s, e)
    refine mem_iUnion₂.2 ⟨a, Finset.mem_filter.2 ⟨ha, fun h0 => hs ?_⟩, hfa⟩
    exact mem_iUnion₂.2 ⟨a, Finset.mem_filter.2 ⟨ha, h0⟩, hfa⟩
  have hx : x ∈ ⋃ a ∈ A', S a := by rw [← hclosed.closure_eq]; exact hdense x
  obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 hx
  exact ⟨a, (Finset.mem_filter.1 ha).1, (Finset.mem_filter.1 ha).2, hxa⟩

/-- The inverse in the first variable. -/
noncomputable def fibreInverse (f : ℝ × E → ℝ) (p : ℝ × E) : ℝ :=
  Function.invFun (fun s => f (s, p.2)) p.1

variable {f : ℝ × E → ℝ}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The inverse is a right inverse where the function is onto. -/
theorem apply_fibreInverse (hsurj : ∀ e, Function.Surjective fun s => f (s, e)) (y : ℝ) (e : E) :
    f (fibreInverse f (y, e), e) = y :=
  Function.invFun_eq (f := fun s => f (s, e)) (hsurj e y)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The inverse is a left inverse of an increasing function. -/
theorem fibreInverse_apply (hmono : ∀ e, StrictMono fun s => f (s, e)) (x : ℝ) (e : E) :
    fibreInverse f (f (x, e), e) = x :=
  Function.leftInverse_invFun (hmono e).injective x

omit [NormedSpace ℝ E] in
/-- The inverse in the first variable of a continuous function is continuous. -/
theorem continuous_fibreInverse (hf : Continuous f) (hmono : ∀ e, StrictMono fun s => f (s, e))
    (hsurj : ∀ e, Function.Surjective fun s => f (s, e)) : Continuous (fibreInverse f) := by
  have hlt : ∀ (c : ℝ) (p : ℝ × E), fibreInverse f p < c ↔ p.1 < f (c, p.2) := fun c p => by
    simp [← (hmono p.2).lt_iff_lt (a := fibreInverse f p) (b := c), apply_fibreInverse hsurj]
  have hgt : ∀ (c : ℝ) (p : ℝ × E), c < fibreInverse f p ↔ f (c, p.2) < p.1 := fun c p => by
    simp [← (hmono p.2).lt_iff_lt (a := c) (b := fibreInverse f p), apply_fibreInverse hsurj]
  refine continuous_iff_continuousAt.2 fun p => tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · have ho : IsOpen {q : ℝ × E | f (c, q.2) < q.1} :=
      isOpen_lt (hf.comp (continuous_const.prodMk continuous_snd)) continuous_fst
    filter_upwards [ho.mem_nhds ((hgt c p).1 hc)] with q hq
    exact (hgt c q).2 hq
  · have ho : IsOpen {q : ℝ × E | q.1 < f (c, q.2)} :=
      isOpen_lt continuous_fst (hf.comp (continuous_const.prodMk continuous_snd))
    filter_upwards [ho.mem_nhds ((hlt c p).1 hc)] with q hq
    exact (hlt c q).2 hq

/-- The inverse in the first variable of a piecewise affine function is piecewise affine. -/
theorem isPiecewiseAffine_fibreInverse (hf : IsPiecewiseAffine f)
    (hmono : ∀ e, StrictMono fun s => f (s, e))
    (hsurj : ∀ e, Function.Surjective fun s => f (s, e)) :
    IsPiecewiseAffine (fibreInverse f) := by
  classical
  obtain ⟨A, hA⟩ := hf.exists_finset
  let snd₀ : (ℝ × E) →ᵃ[ℝ] (ℝ × E) := (AffineMap.const ℝ (ℝ × E) (0 : ℝ)).prod AffineMap.snd
  refine ⟨continuous_fibreInverse hf.continuous hmono hsurj,
    A.image fun a => (a.linear ((1 : ℝ), (0 : E)))⁻¹ • (AffineMap.fst - a.comp snd₀),
    fun p => ?_⟩
  obtain ⟨y, e⟩ := p
  obtain ⟨a, ha, ha0, hxa⟩ :=
    exists_piece_slope_ne_zero hf.continuous hA (hmono e) (fibreInverse f (y, e))
  refine ⟨_, Finset.mem_image_of_mem _ ha, ?_⟩
  rw [apply_fibreInverse hsurj] at hxa
  have h := a.map_vadd ((0 : ℝ), e) (fibreInverse f (y, e) • ((1 : ℝ), (0 : E)))
  rw [map_smul, smul_eq_mul, vadd_eq_add, vadd_eq_add] at h
  have hp : fibreInverse f (y, e) • ((1 : ℝ), (0 : E)) + ((0 : ℝ), e) =
      (fibreInverse f (y, e), e) := by simp
  rw [hp, ← hxa] at h
  simp only [snd₀, AffineMap.coe_smul, Pi.smul_apply, AffineMap.coe_sub, Pi.sub_apply,
    AffineMap.coe_comp, Function.comp_apply, AffineMap.prod_apply, AffineMap.coe_const,
    Function.const_apply, AffineMap.coe_snd, AffineMap.coe_fst, smul_eq_mul]
  field_simp
  linarith

/-- A piecewise affine function that increases along every line onto the line is the first
coordinate of a homeomorphism keeping the second. -/
theorem exists_fibreHomeomorph (hf : IsPiecewiseAffine f)
    (hmono : ∀ e, StrictMono fun s => f (s, e))
    (hsurj : ∀ e, Function.Surjective fun s => f (s, e)) :
    ∃ T : (ℝ × E) ≃ₜ (ℝ × E), IsPiecewiseAffine T ∧ IsPiecewiseAffine T.symm ∧
      (∀ z, T z = (f z, z.2)) ∧ ∀ z, (T.symm z).2 = z.2 := by
  have hI := isPiecewiseAffine_fibreInverse hf hmono hsurj
  exact ⟨{ toFun := fun z => (f z, z.2)
           invFun := fun z => (fibreInverse f z, z.2)
           left_inv := fun z => Prod.ext (fibreInverse_apply hmono z.1 z.2) rfl
           right_inv := fun z => Prod.ext (apply_fibreInverse hsurj z.1 z.2) rfl
           continuous_toFun := hf.continuous.prodMk continuous_snd
           continuous_invFun := hI.continuous.prodMk continuous_snd },
    hf.prodMk IsPiecewiseAffine.snd, hI.prodMk IsPiecewiseAffine.snd, fun _ => rfl, fun _ => rfl⟩

end DefectTQFT
