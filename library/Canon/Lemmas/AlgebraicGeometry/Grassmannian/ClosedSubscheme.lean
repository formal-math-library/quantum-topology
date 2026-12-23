import Canon.Lemmas.AlgebraicGeometry.ClosedCondition
import Canon.Lemmas.AlgebraicGeometry.Grassmannian.Incidence
import Canon.Lemmas.AlgebraicGeometry.Grassmannian.Representable

/-!
# Closed subschemes of the Grassmannian

The points of the Grassmannian over `k` whose submodule contains given vectors of `k^ι` and is
stable under given matrices over `k` are the points of a closed subscheme.

## Main result

* `Grassmannian.exists_isClosedImmersion_stable`
-/

open CategoryTheory AlgebraicGeometry
open scoped Matrix

universe u

namespace Grassmannian

variable {k : Type u} [CommRing k] {ι : Type u} [Fintype ι] {d : ℕ}

/-- The submodule `N` of `A^ι` contains the vectors in `S` and is stable under the matrices in
`Φ`. -/
def IsIncident (S : Set (ι → k)) (Φ : Set (Matrix ι ι k)) (A : Type u) [CommRing A]
    [Algebra k A] (N : Submodule A (ι → A)) : Prop :=
  (∀ v ∈ S, vectorMap A v ∈ N) ∧ ∀ φ ∈ Φ, ∀ x ∈ N, φ.map (algebraMap k A) *ᵥ x ∈ N

/-- **An ideal decides when a point becomes incident to given vectors and matrices.** -/
theorem exists_ideal_isIncident (S : Set (ι → k)) (Φ : Set (Matrix ι ι k)) {A : Type u}
    [CommRing A] [Algebra k A] (N : Submodule A (ι → A))
    [Module.Projective A ((ι → A) ⧸ N)] :
    ∃ I : Ideal A, ∀ (B : Type u) [CommRing B] [Algebra k B] [Algebra A B] [IsScalarTower k A B],
      IsIncident S Φ B (extendSubmodule B N) ↔ I ≤ RingHom.ker (algebraMap A B) := by
  obtain ⟨I, hI⟩ := exists_ideal_mem_extendSubmodule.{u, u} N (vectorMap A '' S)
  obtain ⟨J, hJ⟩ := exists_ideal_stable_extendSubmodule.{u, u} N
    ((fun φ : Matrix ι ι k => φ.map (algebraMap k A)) '' Φ)
  refine ⟨I ⊔ J, fun B _ _ _ _ => ?_⟩
  rw [sup_le_iff, ← hI B, ← hJ B]
  have hv : ∀ v : ι → k, vectorMap B (vectorMap A v) = vectorMap B v := fun v =>
    funext fun i => (IsScalarTower.algebraMap_apply k A B (v i)).symm
  have hφ : ∀ φ : Matrix ι ι k,
      (φ.map (algebraMap k A)).map (algebraMap A B) = φ.map (algebraMap k B) := fun φ => by
    rw [Matrix.map_map, ← RingHom.coe_comp, ← IsScalarTower.algebraMap_eq]
  simp only [IsIncident, Set.forall_mem_image, hv, hφ]

variable (k ι d)

/-- **Incidence is a closed subscheme of the Grassmannian.** -/
theorem exists_isClosedImmersion_stable (S : Set (ι → k)) (Φ : Set (Matrix ι ι k)) :
    ∃ (Z : Scheme.{u}) (i : Z ⟶ scheme k ι d), IsClosedImmersion i ∧
      ∀ (A : Type u) [CommRing A] [Algebra k A]
        (φ : {φ : Spec (.of A) ⟶ scheme k ι d //
          φ ≫ toBase k ι d = Spec.map (CommRingCat.ofHom (algebraMap k A))}),
        (∃ h, h ≫ i = φ.1) ↔ IsIncident S Φ A (pointsEquiv k ι d A φ).1 := by
  let C : ∀ A : CommRingCat.{u}, (Spec A ⟶ scheme k ι d) → Prop := fun A g =>
    letI : Algebra k A := (Spec.preimage (g ≫ toBase k ι d)).hom.toAlgebra
    ∀ h, IsIncident S Φ A (pointsEquiv k ι d A ⟨g, h⟩).1
  have hC : ∀ (A : CommRingCat.{u}) (g : Spec A ⟶ scheme k ι d), ∃ I : Ideal A,
      ∀ (B : CommRingCat.{u}) (f : A ⟶ B), C B (Spec.map f ≫ g) ↔ I ≤ RingHom.ker f.hom := by
    intro A g
    let : Algebra k A := (Spec.preimage (g ≫ toBase k ι d)).hom.toAlgebra
    have hg : g ≫ toBase k ι d = Spec.map (CommRingCat.ofHom (algebraMap k A)) := by
      rw [show CommRingCat.ofHom (algebraMap k A) = Spec.preimage (g ≫ toBase k ι d) from rfl,
        Spec.map_preimage]
    have := (pointsEquiv k ι d A ⟨g, hg⟩).2.quotient_properties.2.1
    obtain ⟨I, hI⟩ := exists_ideal_isIncident S Φ (pointsEquiv k ι d A ⟨g, hg⟩).1
    refine ⟨I, fun B f => ?_⟩
    let aB : Algebra k B := (Spec.preimage ((Spec.map f ≫ g) ≫ toBase k ι d)).hom.toAlgebra
    let aAB : Algebra A B := f.hom.toAlgebra
    have hcomm : algebraMap k B = (algebraMap A B).comp (algebraMap k A) := by
      refine congrArg CommRingCat.Hom.hom (a₁ := Spec.preimage ((Spec.map f ≫ g) ≫ toBase k ι d))
        (a₂ := Spec.preimage (g ≫ toBase k ι d) ≫ f) (Spec.map_injective ?_)
      rw [Spec.map_preimage, Spec.map_comp, Spec.map_preimage, Category.assoc]
    have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq' hcomm
    have hB : (Spec.map f ≫ g) ≫ toBase k ι d = Spec.map (CommRingCat.ofHom (algebraMap k B)) := by
      rw [show CommRingCat.ofHom (algebraMap k B) =
        Spec.preimage ((Spec.map f ≫ g) ≫ toBase k ι d) from rfl, Spec.map_preimage]
    have hmap := pointsEquiv_map (IsScalarTower.toAlgHom k A B) ⟨g, hg⟩ hB
    refine Iff.trans ?_ (hI B)
    refine ⟨fun h => ?_, fun h _ => ?_⟩
    · exact hmap ▸ h hB
    · exact hmap.symm ▸ h
  obtain ⟨Z, i, hi, hZ⟩ := exists_isClosedImmersion_forall_factors_iff C hC
  refine ⟨Z, i, hi, fun A inst alg φ => (hZ (.of A) φ.1).trans ?_⟩
  have halg : (Spec.preimage (φ.1 ≫ toBase k ι d)).hom.toAlgebra = alg := by
    refine Algebra.algebra_ext _ _ fun r => ?_
    show (Spec.preimage (φ.1 ≫ toBase k ι d)).hom r = algebraMap k A r
    rw [show Spec.preimage (φ.1 ≫ toBase k ι d) = CommRingCat.ofHom (algebraMap k A) from
      Spec.map_injective ((Spec.map_preimage _).trans φ.2)]
    rfl
  show (letI : Algebra k A := (Spec.preimage (φ.1 ≫ toBase k ι d)).hom.toAlgebra
    ∀ h, IsIncident S Φ A (pointsEquiv k ι d A ⟨φ.1, h⟩).1) ↔ _
  rw [halg]
  exact ⟨fun h => h φ.2, fun h _ => h⟩

end Grassmannian
