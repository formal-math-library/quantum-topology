import Canon.Lemmas.DerivedGeometry.HomotopyGroups.VanishingValues

/-!
# Commutative algebras as animated algebras without higher homotopy groups

## Main results

* `DerivedGeometry.animatedAlgebras.exists_isEquivalence_vanishing`: the equivalence.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry.animatedAlgebras

variable (k : Type u) [CommRing k]

/-- The higher homotopy groups of an animated algebra vanish exactly when its values are homotopy
discrete. -/
theorem forall_subsingleton_iff_mem_discreteVertices (w : (animatedAlgebras k) _⦋0⦌) :
    (∀ m, 0 < m → Subsingleton (homotopyGroup m w (0 : Fin 1))) ↔
      (animatedAlgebras.ι k).app _ w ∈ discreteVertices k := by
  rw [forall_subsingleton_homotopyGroup_iff w]
  have hw := w.2 (𝟙 _)
  rw [op_id, Functor.map_id_apply] at hw
  exact ⟨fun h => ⟨hw, h⟩, fun h => h.2⟩

/-- **Commutative algebras are the animated algebras without higher homotopy groups.** -/
theorem exists_isEquivalence_vanishing :
    ∃ E : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) ⟶
        (InfinityCat.fullSubcomplex (animatedAlgebras k)
          {A | ∀ m, 0 < m → Subsingleton (homotopyGroup m A (0 : Fin 1))} : SSet.{u + 1}),
      InfinityCat.IsEquivalence E ∧
        E ≫ (InfinityCat.fullSubcomplex (animatedAlgebras k) _).ι = ofAlgebraFunctor k := by
  obtain ⟨J, hJ, hJe⟩ := exists_isEquivalence_toDiscrete k
  let D := InfinityCat.fullSubcomplex (presheafQCat k).obj (discreteVertices k)
  let T := InfinityCat.fullSubcomplex (animatedAlgebras k)
    {A | ∀ m, 0 < m → Subsingleton (homotopyGroup m A (0 : Fin 1))}
  have vertex : ∀ {d : SimplexCategoryᵒᵖ} (σ : (animatedAlgebras k).obj d) (i : ⦋0⦌ ⟶ d.unop),
      (animatedAlgebras.ι k).app _ ((animatedAlgebras k).map i.op σ) =
        (presheafQCat k).obj.map i.op ((animatedAlgebras.ι k).app d σ) := fun σ i =>
    NatTrans.naturality_apply (animatedAlgebras.ι k) i.op σ
  let a : (D : SSet.{u + 1}) ⟶ animatedAlgebras k :=
    Subfunctor.lift D.ι (by rintro d _ ⟨σ, rfl⟩ i; exact (σ.2 i).1)
  have ha : a ≫ animatedAlgebras.ι k = D.ι := Subfunctor.lift_ι _ _
  let θ : (D : SSet.{u + 1}) ⟶ T :=
    Subfunctor.lift a (by
      rintro d _ ⟨σ, rfl⟩ i
      refine (forall_subsingleton_iff_mem_discreteVertices k _).2 ?_
      rw [vertex, ← NatTrans.comp_app_apply, ha]
      exact σ.2 i)
  let η : (T : SSet.{u + 1}) ⟶ D :=
    Subfunctor.lift (T.ι ≫ animatedAlgebras.ι k) (by
      rintro d _ ⟨σ, rfl⟩ i
      rw [NatTrans.comp_app_apply, ← vertex]
      exact (forall_subsingleton_iff_mem_discreteVertices k _).1 (σ.2 i))
  have : IsIso θ := ⟨η, SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun σ => rfl,
    SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun σ => rfl⟩
  have := hJe.2.1
  refine ⟨J ≫ θ, hJe.comp (InfinityCat.isEquivalence_of_isIso θ), ?_⟩
  have : Mono (animatedAlgebras.ι k) := inferInstanceAs (Mono (Subfunctor.ι _))
  have hθ : θ ≫ T.ι = a := Subfunctor.lift_ι _ _
  rw [Category.assoc, hθ, ← cancel_mono (animatedAlgebras.ι k), Category.assoc, ha]
  exact hJ

end DerivedGeometry.animatedAlgebras

end
