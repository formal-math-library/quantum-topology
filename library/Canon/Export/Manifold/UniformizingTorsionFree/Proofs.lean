import Canon.Bridge.Proofs.Export.Manifold.HyperbolicIsometry
import Canon.Export.Manifold.UniformizingTorsionFree.Statements

/-!
# Uniformizing groups have no torsion: proof

The deck group of the universal covering of a complete structure is the group of the structure,
which acts freely, and a free group of isometries of hyperbolic space has no torsion.
-/

universe u

namespace Export.Manifold

/-- A uniformizing group of an orientable three-manifold has no torsion.

Route: the group of the covering transformations is the group of the structure, a group of
isometries acting freely, and `Export.eq_one_of_isOfFinOrder_of_free` applies. That lemma uses
that the square of an isometry is a Poincaré extension
(`Canon.UpperHalfSpace3.mul_mem_range_of_notMem`), that a Poincaré extension of finite order
fixes a point (`Hyperbolic.eq_one_of_isOfFinOrder_of_forall_fixed_eq_one`) and that an involution
fixes a point (`Hyperbolic.exists_apply_eq_self_of_mul_self_eq_one`). Departure: orientability is
not used, so the older lifting of the group to matrices is not needed. -/
theorem eq_one_of_pow_eq_one_proved {X : Type u} [TopologicalSpace X]
    (hX : Nonempty (TopManifold.Orientation 3 X)) (S : Hyperbolic.CompleteStructure X)
    {C : Hyperbolic.UniversalCovering X} (hC : C = S.universalCovering) {n : ℕ} (hn : 0 < n)
    (γ : C.Γ) (hpow : γ ^ n = 1) : γ = 1 := by
  subst hC
  refine Subtype.ext (Export.eq_one_of_isOfFinOrder_of_free S.free γ.2
    (isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, ?_⟩))
  exact congrArg Subtype.val hpow

end Export.Manifold
