/-
Constant nets of commutative von Neumann algebras.
-/
import Canon.ConformalNet.Axioms
import Canon.Lemmas.Checks.ConstantNet
import Canon.Lemmas.VonNeumann.Separability
import Canon.Lemmas.VonNeumann.StandardForm.Existence

/-!
# Constant conformal nets

A commutative von Neumann algebra `M` on a separable space is a net when every interval gets `M` and
every embedding the identity. This constant net has all the properties of a conformal net but
perhaps the split property, which says that the multiplication of `M` extends to a normal
homomorphism from the tensor square of `M`. For the functions on a countable set it does; for the
functions on the circle it does not, so the split property does not follow from the other axioms.

## Main results

* `Checks.ConstantConformalNet.satisfiesAxioms_iff`: the axioms for a constant net.
* `Checks.ConstantConformalNet.not_satisfiesAxioms_circle`: functions on the circle.
-/

open ConformalNet VonNeumannAlgebra GroupVonNeumann Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace Checks.ConstantConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

variable (M : VonNeumannAlgCat.{0}) (hM : ∀ x y : M.Elements, x * y = y * x)

/-- The two actions of a commutative algebra on its standard form agree. -/
theorem extendsToDouble [TopologicalSpace.SeparableSpace M.space] {J D : Interval}
    (σ τ : Interval.Emb J D) : (net M hM).ExtendsToDouble M (fun x => x) σ τ := by
  obtain ⟨S⟩ := nonempty_standardForm M.alg
  exact ⟨S, S.rep, S.rep_normal, fun _ => rfl, fun x => (S.right_of_mem_center x
    (mem_commutant_iff.2 fun g hg => congrArg Subtype.val (hM ⟨g, hg⟩ x))).symm⟩

/-- **The axioms for a constant net**: the multiplication of the algebra extends to a normal
homomorphism from its tensor square. -/
theorem satisfiesAxioms_iff [TopologicalSpace.SeparableSpace M.space] :
    (net M hM).SatisfiesAxioms ↔ ∃ Φ : NormalStarAlgHom (spatialTensor M.alg M.alg) M.alg,
      (∀ x, Φ (leftFactor _ x) = x) ∧ ∀ y, Φ (rightFactor _ y) = y := by
  constructor
  · intro h
    let I : Interval := ⟨0, 1, one_pos⟩
    let J : Interval := ⟨2, 3, by norm_num⟩
    let K : Interval := ⟨0, 3, three_pos⟩
    refine h.split (I := I) (J := J) (K := K) (Interval.Emb.incl le_rfl (by norm_num [I, K]))
      (Interval.Emb.incl (by norm_num [J, K]) le_rfl) (fun _ _ e => e) (fun _ _ e => e) ?_
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    have h1 : (x : ℝ) ≤ 1 := x.2.2
    have h2 : (2 : ℝ) ≤ y := y.2.1
    have h3 : (y : ℝ) = x := hy
    linarith
  · intro h
    exact
      { continuous := fun _ _ _ _ _ _ hε => Eventually.of_forall fun _ _ _ =>
          (norm_eq_zero.2 (sub_eq_zero.2 rfl)).le.trans hε.le
        locality := fun _ _ _ x y => hM x y
        strongAdditivity := fun _ _ _ =>
          ⟨Set.union_subset (Set.range_subset_iff.2 fun x => x.2)
            (Set.range_subset_iff.2 fun x => x.2), fun _ hQ x hx => hQ (Or.inl ⟨⟨x, hx⟩, rfl⟩)⟩
        split := fun _ _ _ _ _ => h
        innerCovariance := fun _ _ _ => ⟨1, one_mem _, fun x => by
          show x = 1 * x * star 1
          rw [star_one, one_mul, mul_one]⟩
        vacuumSectorLo := fun _ _ _ _ => extendsToDouble M hM _ _
        vacuumSectorHi := fun _ _ _ _ => extendsToDouble M hM _ _ }

/-- **The constant net of the functions on the circle is not conformal**: it lacks the split
property alone. -/
theorem not_satisfiesAxioms_circle :
    ¬ (net ⟨GroupL2 ℤ, circle⟩ circle_comm).SatisfiesAxioms := fun h =>
  have : TopologicalSpace.SeparableSpace (GroupL2 ℤ) := inferInstance
  not_exists_multiplication ((satisfiesAxioms_iff ⟨GroupL2 ℤ, circle⟩ circle_comm).1 h)

end Checks.ConstantConformalNet
