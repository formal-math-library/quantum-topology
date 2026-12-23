/-
Every symmetric monoidal functor from bordisms to affine Hamiltonian schemes is a field theory.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Category.FieldTheory

/-!
# Symmetric monoidal functors are field theories

A symmetric monoidal functor from the bordism category of closed one-manifolds to affine Hamiltonian
schemes that sends the circle to `G` is isomorphic to one that sends every closed one-manifold to
the power of `G` indexed by its components and every diffeomorphism to a relabelling of the factors.
Its values are Hamiltonian algebras of the components of the ends, and they are a field theory.

## Main results

* `HamiltonianAlgebra.exists_isFieldTheory`, `HamiltonianAlgebra.exists_isReducedFieldTheory`: the
  functor is given by a field theory.
-/

noncomputable section

open CategoryTheory MonoidalCategory BordismB BordismB.ClosedOrientedManifold HopfAlgebra
open HamiltonianCat
open Functor.LaxMonoidal

attribute [local instance] finite_connectedComponents isEmpty_components_empty

/-- The circle goes to `G`. -/
def HamiltonianCat.powCircle {reduced : Prop} (G : HamiltonianCat reduced) :
    G ≅ G.powers.diffeoFunctor.obj circle :=
  G.powUnique (circleComponent ()) fun _ ↦ circleComponent.symm.injective rfl

namespace HamiltonianAlgebra

/-- **Symmetric monoidal functors are field theories.**  A symmetric monoidal functor from bordisms
to affine Hamiltonian schemes with value `G` on the circle is isomorphic, as a symmetric monoidal
functor, to the one given by an assignment of Hamiltonian algebras to bordisms. -/
theorem exists_isFunctorial_gatherHom {reduced : Prop} (G : HamiltonianCat reduced)
    (F : ClosedOrientedManifold 1 ⥤ HamiltonianCat reduced) [F.Braided] (i : F.obj circle ≅ G) :
    ∃ (Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) → HamiltonianAlgebra
        fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G.group)
      (h : ∀ {M N : ClosedOrientedManifold 1} (f : M ⟶ N), (Z f).gather.IsMorphism reduced)
      (hZ : G.powers.diffeoFunctor.IsFunctorial fun f ↦ (Z f).gatherHom (h f)) (φ : F ≅ hZ.functor),
      φ.app circle = i ≪≫ G.powCircle ∧
        ε F ≫ φ.hom.app (empty 1) = G.powers.diffeoFunctor.empty.hom ∧
        ∀ M N, μ F M N ≫ φ.hom.app (M.sum N) =
          (φ.hom.app M ⊗ₘ φ.hom.app N) ≫ (G.powers.diffeoFunctor.sum M N).hom := by
  obtain ⟨v, hv, φ, hφ⟩ :=
    DiffeoFunctor.exists_isFunctorial G.powers.diffeoFunctor F (i ≪≫ G.powCircle)
  choose Z h hZ using fun {M N : ClosedOrientedManifold 1} (f : M ⟶ N) ↦ exists_gatherHom_eq (v f)
  obtain rfl : (fun {M N} (f : M ⟶ N) ↦ (Z f).gatherHom (h f)) = @v := funext₃ fun _ _ f ↦ hZ f
  exact ⟨Z, h, hv, φ, hφ⟩

variable {H : ComplexAlgebraicGroup} (hH : IsReductive ℂ H.functions)

/-- **Symmetric monoidal functors are field theories**, for affine Hamiltonian schemes. -/
theorem exists_isFieldTheory (F : ClosedOrientedManifold 1 ⥤ HamiltonianCat False) [F.Braided]
    (i : F.obj circle ≅ ⟨H, hH⟩) :
    ∃ (Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) → HamiltonianAlgebra
        fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ H)
      (_ : ∀ {M N : ClosedOrientedManifold 1} (f : M ⟶ N), Algebra.FiniteType ℂ (Z f).carrier)
      (hZ : IsFieldTheory Z False) (φ : F ≅ ((isFieldTheory_iff_isFunctorial hH).1 hZ).functor),
      φ.app circle = i ≪≫ powCircle _ ∧
        ε F ≫ φ.hom.app (empty 1) = (powers _).diffeoFunctor.empty.hom ∧
        ∀ M N, μ F M N ≫ φ.hom.app (M.sum N) =
          (φ.hom.app M ⊗ₘ φ.hom.app N) ≫ ((powers _).diffeoFunctor.sum M N).hom := by
  obtain ⟨Z, h, hZ, φ, hφ⟩ := exists_isFunctorial_gatherHom ⟨H, hH⟩ F i
  have : ∀ {M N : ClosedOrientedManifold 1} (f : M ⟶ N), Algebra.FiniteType ℂ (Z f).carrier :=
    fun f ↦ (h f).1
  exact ⟨Z, this, (isFieldTheory_iff_isFunctorial hH).2 hZ, φ, hφ⟩

/-- **Symmetric monoidal functors are field theories**, for reduced affine Hamiltonian schemes. -/
theorem exists_isReducedFieldTheory (F : ClosedOrientedManifold 1 ⥤ HamiltonianCat True) [F.Braided]
    (i : F.obj circle ≅ ⟨H, hH⟩) :
    ∃ (Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) → HamiltonianAlgebra
        fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ H)
      (_ : ∀ {M N : ClosedOrientedManifold 1} (f : M ⟶ N), Algebra.FiniteType ℂ (Z f).carrier)
      (_ : ∀ {M N : ClosedOrientedManifold 1} (f : M ⟶ N), IsReduced (Z f).carrier)
      (hZ : IsReducedFieldTheory Z False)
      (φ : F ≅ ((isReducedFieldTheory_iff_isFunctorial hH).1 hZ).functor),
      φ.app circle = i ≪≫ powCircle _ ∧
        ε F ≫ φ.hom.app (empty 1) = (powers _).diffeoFunctor.empty.hom ∧
        ∀ M N, μ F M N ≫ φ.hom.app (M.sum N) =
          (φ.hom.app M ⊗ₘ φ.hom.app N) ≫ ((powers _).diffeoFunctor.sum M N).hom := by
  obtain ⟨Z, h, hZ, φ, hφ⟩ := exists_isFunctorial_gatherHom ⟨H, hH⟩ F i
  have : ∀ {M N : ClosedOrientedManifold 1} (f : M ⟶ N), Algebra.FiniteType ℂ (Z f).carrier :=
    fun f ↦ (h f).1
  have h' : ∀ {M N : ClosedOrientedManifold 1} (f : M ⟶ N), IsReduced (Z f).carrier :=
    fun f ↦ (h f).2 trivial
  exact ⟨Z, this, h', (isReducedFieldTheory_iff_isFunctorial hH).2 hZ, φ, hφ⟩

end HamiltonianAlgebra
