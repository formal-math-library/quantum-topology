/-
The Laplacian of an odd symplectic space in dual bases.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Laplacian
import Canon.Lemmas.FieldTheory.BVBFV.OddSymplectic

/-!
# The Laplacian in dual bases

The definition of the BV Laplacian chooses a basis of each part of the odd symplectic space and the
dual vectors.  On formal functions all dual bases give the same operator.

## Main results

* `BVBFV.laplacian_apply_dualBases`: the BV Laplacian in any pair of dual bases.
-/

open Module

universe u w

namespace BVBFV

variable {V : ℤ → Type u} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {B : GradedSpace.{u}} {R : Type w} [CommRing R] [Algebra ℝ R]

/-- The contraction of a bilinear form with dual bases is the same for all bases. -/
theorem IsOddSymplectic.sum_dualVector_eq (hb : IsOddSymplectic b) {g : ℤ} {ι ι' : Type*}
    [Fintype ι] [Fintype ι'] (e : Basis ι ℝ (V g)) (e' : Basis ι' ℝ (V g))
    (F : V (-1 - g) →ₗ[ℝ] V g →ₗ[ℝ] R) :
    ∑ i, F (dualVector b g (e.coord i)) (e i) = ∑ j, F (dualVector b g (e'.coord j)) (e' j) := by
  calc ∑ i, F (dualVector b g (e.coord i)) (e i)
    _ = ∑ i, ∑ j, e'.coord j (e i) • F (dualVector b g (e.coord i)) (e' j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_lhs => rw [← e'.sum_repr (e i), map_sum]
        simp only [map_smul, Basis.coord_apply]
    _ = ∑ j, F (dualVector b g (e'.coord j)) (e' j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← hb.sum_coord_smul_dualVector e (e'.coord j), map_sum, LinearMap.sum_apply]
        simp only [map_smul, LinearMap.smul_apply]

/-- **The BV Laplacian in dual bases**: for any bases `v` of the parts of an odd symplectic space
and vectors `w` with `b (vᵢ, wⱼ) = δᵢⱼ` it is half the sum of the derivatives along `vᵢ` and `wᵢ`,
on every formal function. -/
theorem laplacian_apply_dualBases (hb : IsOddSymplectic b) {ι : ℤ → Type*} [∀ g, Fintype (ι g)]
    [∀ g, DecidableEq (ι g)] (v : ∀ g, Basis (ι g) ℝ (V g)) (w : ∀ g, ι g → V (-1 - g))
    (hw : ∀ g i j, b g (-1 - g) (v g i) (w g j) = if i = j then 1 else 0)
    {f : List ((GradedSpace.ofDegrees V).prod B).Point → R}
    (hf : f ∈ formalFunctions ((GradedSpace.ofDegrees V).prod B) R)
    (l : List ((GradedSpace.ofDegrees V).prod B).Point) :
    laplacian b f l =
      (2⁻¹ : ℝ) • ∑ᶠ g : ℤ, ∑ i, f (leftPoint B (w g i) :: leftPoint B (v g i) :: l) := by
  have hw' (g j) : w g j = dualVector b g ((v g).coord j) := by
    have h : (b g (-1 - g)).flip (w g j) = (v g).coord j :=
      (v g).ext fun i => by simp [hw, Finsupp.single_apply]
    exact (hb.dualVector_spec g _).2 _ (LinearMap.congr_fun h)
  refine congrArg _ (finsum_congr fun g => ?_)
  have := hb.1 g
  rw [finsum_eq_sum_of_fintype]
  simp only [hw']
  exact hb.sum_dualVector_eq (Basis.ofVectorSpace ℝ (V g)) (v g) <|
    .mk₂ ℝ (fun w v => f (leftPoint B w :: leftPoint B v :: l))
      (fun w w' v => hf.1 [] (leftPoint B v :: l) (.inl ⟨-1 - g⟩) w w')
      (fun c w v => hf.2.1 [] (leftPoint B v :: l) (.inl ⟨-1 - g⟩) c w)
      (fun w v v' => hf.1 [leftPoint B w] l (.inl ⟨g⟩) v v')
      fun c w v => hf.2.1 [leftPoint B w] l (.inl ⟨g⟩) c v

end BVBFV
