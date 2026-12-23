/-
Cones of active morphisms and their images in the truth values.
-/
import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.Examples.SliceVertices
import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.Examples.TruthValuesSum

/-!
# Cones of active morphisms in the truth values

A map `M` to the truth values sends the cone of the active morphisms from the objects of a
simplicial subset `A` to an object `b` to a cone whose values are those of `M` at the objects of `A`
with an active morphism to `b`, and at `b`.

## Main results

* `ComparisonTheorems.CompositeAlgebra.exists_coneOver`: the cone of active morphisms.
* `ComparisonTheorems.CompositeAlgebra.app_coneVertex`,
  `ComparisonTheorems.CompositeAlgebra.exists_disjunction_coneBase_iff`: its values.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat

namespace ComparisonTheorems.CompositeAlgebra

variable {n : ℕ} {B C : SSet.{u}} {t : C ⟶ nerve PropFam.{u}} {p : C ⟶ NDelta.{u} n}
  {π : B ⟶ NDelta.{u} n} {M : B ⟶ C} {A : B.Subcomplex} {b : (activeMorphisms π : SSet.{u}) _⦋0⦌}

/-- The simplices of the slice of the active morphisms over `b` that start in `A`. -/
noncomputable def objectsOver (π : B ⟶ NDelta.{u} n) (A : B.Subcomplex)
    (b : (activeMorphisms π : SSet.{u}) _⦋0⦌) : (altSliceOver (yonedaEquiv.symm b)).Subcomplex :=
  A.preimage (altSliceOver.forget _ ≫ (activeMorphisms π).ι)

/-- There is an object of `A` with an active morphism to `b` if and only if the slice is not empty.
-/
theorem nonempty_objectsOver_iff : Nonempty ((objectsOver π A b : SSet.{u}) _⦋0⦌) ↔
    ∃ e : (activeMorphisms π : SSet.{u}) _⦋1⦌, (activeMorphisms π : SSet.{u}).δ 0 e = b ∧
      ((activeMorphisms π : SSet.{u}).δ 1 e).1 ∈ A.obj _ := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨e, h₁, h₀⟩ := exists_edge_of_vertex s
    exact ⟨e, h₀, (congrArg (fun x : (activeMorphisms π : SSet.{u}) _⦋0⦌ => x.1 ∈ A.obj (op ⦋0⦌))
      h₁).mpr hs⟩
  · rintro ⟨e, h₀, hA⟩
    obtain ⟨s, hs⟩ := exists_vertex_of_edge h₀
    exact ⟨⟨s, (congrArg (fun x => x.1 ∈ A.obj (op ⦋0⦌)) hs).mpr hA⟩⟩

variable {hb : ι₁ ≫ (objectsOver π A b).ι ▷ Δ[1] ≫ altSliceOver.cocone b = const b}

/-- The image of the cone of active morphisms under a map over the base is a cone of active
morphisms. -/
theorem exists_coneOver (hM : M ≫ p = π) :
    ∃ G : cone (objectsOver π A b : SSet.{u}) ⟶ (activeMorphisms p : SSet.{u}),
      G ≫ (activeMorphisms p).ι = coneDesc _ b hb ≫ (activeMorphisms π).ι ≫ M := by
  subst hM
  have h : ∀ e, NDelta.IsActiveEdge (p.app _ ((coneDesc _ b hb ≫ (activeMorphisms (M ≫ p)).ι ≫
      M).app _ e)) := fun e => isActiveEdge_of_mem ((coneDesc _ b hb).app _ e)
  exact ⟨toActivePart _ h, toActivePart_ι _ h⟩

variable {G : cone (objectsOver π A b : SSet.{u}) ⟶ (activeMorphisms p : SSet.{u})}
  (hG : G ≫ (activeMorphisms p).ι = coneDesc _ b hb ≫ (activeMorphisms π).ι ≫ M)

include hG

/-- The image of the cone of active morphisms to `b` has the cone point `M b`. -/
theorem app_coneVertex : (G.app _ (coneVertex _)).1 = M.app _ b.1 :=
  (ConcreteCategory.congr_hom (congr_app hG (op ⦋0⦌)) _).trans
    (congrArg (fun x : (activeMorphisms π : SSet.{u}) _⦋0⦌ => M.app (op ⦋0⦌) x.1)
      (coneDesc_coneVertex _ b hb))

/-- The values of the image of the cone of active morphisms at the base. -/
theorem exists_disjunction_coneBase_iff :
    (∃ s, disjunction t (G.app _ ((coneBase _).app _ s)).1) ↔
      ∃ e : (activeMorphisms π : SSet.{u}) _⦋1⦌, (activeMorphisms π : SSet.{u}).δ 0 e = b ∧
        ((activeMorphisms π : SSet.{u}).δ 1 e).1 ∈ A.obj _ ∧
          disjunction t (M.app _ ((activeMorphisms π : SSet.{u}).δ 1 e).1) := by
  have hval : ∀ s : (objectsOver π A b : SSet.{u}) _⦋0⦌,
      (G.app _ ((coneBase _).app _ s)).1 = M.app _ ((altSliceOver.forget _).app _ s.1).1 := by
    intro s
    have h := coneBase_coneDesc _ b hb
    rw [ι₀_comp_assoc, altSliceOver.ι₀_cocone] at h
    have h₁ := ConcreteCategory.congr_hom (congr_app hG (op ⦋0⦌)) ((coneBase _).app _ s)
    exact h₁.trans (congrArg (fun φ => M.app (op ⦋0⦌) (φ.app (op ⦋0⦌) s).1) h)
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨e, h₁, h₀⟩ := exists_edge_of_vertex s.1
    rw [hval, ← h₁] at hs
    exact ⟨e, h₀, (congrArg (fun x : (activeMorphisms π : SSet.{u}) _⦋0⦌ => x.1 ∈ A.obj (op ⦋0⦌))
      h₁).mpr s.2, hs⟩
  · rintro ⟨e, h₀, hA, h⟩
    obtain ⟨s, hs⟩ := exists_vertex_of_edge h₀
    have hmem : s ∈ (objectsOver π A b).obj (op ⦋0⦌) :=
      (congrArg (fun x => x.1 ∈ A.obj (op ⦋0⦌)) hs).mpr hA
    exact ⟨⟨s, hmem⟩, (congrArg (disjunction t) ((hval ⟨s, hmem⟩).trans (congrArg
      (fun x : (activeMorphisms π : SSet.{u}) _⦋0⦌ => M.app (op ⦋0⦌) x.1) hs))).mpr h⟩

end ComparisonTheorems.CompositeAlgebra
