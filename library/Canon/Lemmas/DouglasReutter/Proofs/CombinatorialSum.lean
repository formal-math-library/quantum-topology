import Canon.Bridge.Proofs.CraneYetter.DouglasReutter.Invariant
import Canon.Bridge.Proofs.CraneYetter.Invariant
import Canon.Lemmas.Links2.Proofs.PiecewiseLinear.CombinatorialManifold
import Canon.Lemmas.Links2.Proofs.Triangulation.CombinatorialFour
import Canon.Topology.PiecewiseLinear.Triangulated

/-!
# The state sums of Douglas and Reutter and of Crane and Yetter on combinatorial manifolds

The two state sums are compared on every oriented combinatorial 4-manifold, with no smooth
structure: the state sum of Douglas and Reutter of a delooping of a pre-modular category is the sum
of Crane, Kauffman and Yetter over the colourings of the complex.

## Main result

* `DouglasReutter.isStateSum_iff_eq_craneYetterSum`
-/

universe w' w v u v₁ u₁ u₂

namespace DouglasReutter

open CategoryTheory Bicategory SemistrictMonoidal MonoidalCategory

/-- **The two state sums of a combinatorial 4-manifold.**  Let `M` with the pivotal structure `S` be
a delooping of the pre-modular category `C` with the twist `θ`, and let `T` be an oriented
triangulation whose complex is a combinatorial 4-manifold.  Then the state sum of Douglas and
Reutter has one value, the state sum of Crane, Kauffman and Yetter of `T`, formed with any simple
objects of `C`, one in each class, and any bases of the spaces of morphisms. -/
theorem isStateSum_iff_eq_craneYetterSum (k : Type w') [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsPremodular k θ)
    {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] [∀ a b : B, Preadditive (a ⟶ b)]
    [∀ a b : B, Linear k (a ⟶ b)] {M : SemistrictMonoidal B} {P : M.PlanarPivotal} {S : Pivotal P}
    (h : M.IsPrefusion k) (hS : S.IsSpherical) (hd : IsRibbonDelooping k θ S) (Ω : Skeleton M)
    {X : Type u₂} [TopologicalSpace X] {T : TriangulationB X}
    (hT : T.complex.toPreAbstractSimplicialComplex.realization.IsCombinatorialManifold 4)
    (oT : T.Orientation 4) {J : TensorCat.SimpleClass C → C}
    (hJ : ∀ a, ∃ _ : Simple (J a), TensorCat.SimpleClass.mk (J a) = a)
    (b : ∀ x y z, Module.Basis (Fin (Module.finrank k (J x ⊗ J y ⟶ J z))) k (J x ⊗ J y ⟶ J z))
    (z : k) :
    IsStateSum h S Ω oT z ↔ z = CraneYetter.IsStateSum.stateSum k θ J b oT := by
  classical
  have hM := (Published2.Links.PiecewiseLinear.isCombinatorialFourManifold_iff T.complex).2 hT
  have : TensorCat.IsFusion k C := hθ.1
  obtain ⟨a, rfl⟩ := TensorCat.IsLocallyFinite.abelian (k := k) (C := C)
  have := TensorCat.IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := TensorCat.IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨R, rfl⟩ := CraneYetter.Bridge.exists_rigidCategory
    (TensorCat.IsMultitensor.rigid (k := k) (C := C))
  have : Canon.IsFusionCategory k C := TensorCat.IsFusion.toOtherFusionCategory k C
  have : Finite (Canon.SimpleClass C) :=
    Canon.IsMultifusionCategory.finite_simpleClass (k := k) (C := C)
  have : ∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o k s.rep := fun s =>
    TensorCat.hasScalarEnd_other k (TensorCat.IsLocallyFinite.bijective_algebraMap_end k s.rep)
  let _ := TensorCat.toOtherRibbonCategory θ hθ.2
  have : NeZero (Canon.sphericalDim k C) := ⟨Canon.sphericalDim_ne_zero⟩
  rw [Delooping.isStateSum_iff hθ.2 h hd hM hS
    (Published2.Links.Triangulation.natCard_cofaces_le_two hM) Ω oT z,
    CraneYetter.Bridge.stateSum_eq_craneYetterInvariant hθ.2 hM oT hJ b]

end DouglasReutter
