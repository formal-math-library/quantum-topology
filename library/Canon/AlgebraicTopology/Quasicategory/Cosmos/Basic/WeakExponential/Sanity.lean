import Canon.AlgebraicTopology.Quasicategory.Cosmos.Basic.WeakExponential
import Canon.Lemmas.AdditionalLemmas.Cosmos.Order
import Canon.Lemmas.AdditionalLemmas.Cosmos.TensorLeft

namespace CosmosWeakExponentialSanity

universe v u

open CategoryTheory Limits SimplicialCategory HomotopicalAlgebra MonoidalCategory
  CartesianMonoidalCategory MonoidalClosed InfinityCosmos Simplicial Opposite AdditionalLemmas.Cosmos
  CoherentNerve

/-- In a cartesian closed ∞-cosmos the exponential is a weak exponential. -/
theorem isWeakExponential_ihom {C : Type u} [Category.{v} C] [SimplicialCategory C]
    [CategoryWithFibrations C] [CartesianMonoidalCategory C] [MonoidalClosed C]
    [IsCartesianClosed C] (A B : C) : IsWeakExponential A B ((ihom A).obj B) :=
  ⟨IsCartesianClosed.isEnrichedLimit_prod A, (ihom.ev A).app B, fun X h ↦
    have := IsCartesianClosed.isIso_uncurry A X B h
    isHoEquivalence_of_iso (asIso _)⟩

/-- For simplicial sets, the simplicial set of maps is a weak exponential. -/
theorem isWeakExponential_sSet (A B : SSet.{u}) : IsWeakExponential A B ((ihom A).obj B) := by
  refine ⟨fun X ↦ isEnrichedLimit_sSet_prod A X, (ihom.ev A).app B, fun X h ↦ ?_⟩
  rw [tensorLeftSHom_sSet]
  have h' := tensorLeftIhom_comp_uncurry A X (𝟙 ((ihom A).obj B))
  rw [uncurry_id_eq_ev, CategoryTheory.Functor.map_id, Category.id_comp] at h'
  exact h' ▸ isHoEquivalence_of_iso (ihomCurryIso A X B).symm

section Order

attribute [local instance] orderCartesian

/-- In an order with implication, seen as a simplicial category, the weak exponential is the
implication. -/
theorem isWeakExponential_order_iff {H : Type u} [HeytingAlgebra H] (a b e : DiscreteHoms H) :
    IsWeakExponential a b e ↔ e.obj = a.obj ⇨ b.obj := by
  constructor
  · rintro ⟨h, ev, hev⟩
    refine le_antisymm (le_himp_iff'.2 (leOfHom (show a.obj ⊓ e.obj ⟶ b.obj from ev))) ?_
    obtain ⟨g, -, -⟩ := hev ⟨a.obj ⇨ b.obj⟩ ((h e).isLimit_eCoyoneda _).some
    exact leOfHom (show (a.obj ⇨ b.obj) ⟶ e.obj from g.app (op ⦋0⦌)
      (homOfLE inf_himp_le : a.obj ⊓ (a.obj ⇨ b.obj) ⟶ b.obj))
  · intro h
    refine ⟨isEnrichedLimit_order a, (homOfLE (h ▸ inf_himp_le) : a.obj ⊓ e.obj ⟶ b.obj),
      fun x _ ↦ ⟨{ app n := ↾fun t ↦ homOfLE (h ▸ le_himp_iff'.2
        (leOfHom (show a.obj ⊓ x.obj ⟶ b.obj from t))) }, ?_, ?_⟩⟩
    · exact Homotopic.of_eq (sHom_order_ext _ _)
    · exact Homotopic.of_eq (sHom_order_ext _ _)

/-- In the chain `0 < 1 < 2`, the exponential `0 ^ 1` is `0`, and `2` is not one, although none of
`0`, `1` has a point: the underlying sets do not tell. -/
theorem isWeakExponential_chain :
    IsWeakExponential (C := DiscreteHoms (Fin 3)) ⟨1⟩ ⟨0⟩ ⟨0⟩ ∧
      ¬ IsWeakExponential (C := DiscreteHoms (Fin 3)) ⟨1⟩ ⟨0⟩ ⟨2⟩ := by
  rw [isWeakExponential_order_iff, isWeakExponential_order_iff]
  decide

end Order

section Underlying

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] [CartesianMonoidalCategory C]

/-- **The weak exponential by underlying quasi-categories.**  Let the chosen products be
simplicially enriched, and let the underlying quasi-category functor `(−)₀ = Fun(1, −)` be an
equivalence on functor spaces, as it is for an ∞-cosmos of (∞, 1)-categories.  Then `E` is a weak
exponential `B^A` exactly when its underlying quasi-category is equivalent to that of the maps from
`A₀` to `B₀`. -/
theorem isWeakExponential_iff_underlying
    (hprod : ∀ A X : C, IsEnrichedLimit (BinaryFan.mk (fst A X) (snd A X)))
    (hloc : ∀ A B : C, IsHoEquivalence (repMap (𝟙_ C) A B))
    (A B E : C) :
    IsWeakExponential A B E ↔
      ∃ e : sHom (𝟙_ C) E ⟶ sHom (sHom (𝟙_ C) A) (sHom (𝟙_ C) B),
        IsHoEquivalence (C := SSet.{v}) e := by
  constructor
  · rintro ⟨-, ev, hev⟩
    have h₁ := hev (𝟙_ C) ((hprod A E).isLimit_eCoyoneda _).some
    let i : sHom (A ⊗ 𝟙_ C) B ≅ sHom A B :=
      { hom := eHomWhiskerRight SSet (ρ_ A).inv B
        inv := eHomWhiskerRight SSet (ρ_ A).hom B
        hom_inv_id := by rw [← eHomWhiskerRight_comp, Iso.hom_inv_id, eHomWhiskerRight_id]
        inv_hom_id := by rw [← eHomWhiskerRight_comp, Iso.inv_hom_id, eHomWhiskerRight_id] }
    exact ⟨_, isHoEquivalence_comp h₁ (isHoEquivalence_comp (isHoEquivalence_of_iso i) (hloc A B))⟩
  · rintro ⟨e, he⟩
    let S : C := 𝟙_ C
    let m : sHom S A ⊗ sHom S E ⟶ sHom S B := uncurry e
    obtain ⟨ev, hev⟩ : ∃ ev : A ⊗ E ⟶ B,
        Homotopic (eHomWhiskerLeft SSet S ev) (toProd S A E ≫ m) := by
      obtain ⟨g, -, hg⟩ := hloc (A ⊗ E) B
      let t : ((ihom (sHom S (A ⊗ E))).obj (sHom S B)) _⦋0⦌ :=
        homEquiv' (C := SSet.{v}) _ _ (toProd S A E ≫ m)
      obtain ⟨ev, hev⟩ := (homEquiv' (A ⊗ E) B).surjective (g.app _ t)
      have h₁ : ((ihom (sHom S (A ⊗ E))).obj (sHom S B)).VertexIso
          ((repMap S (A ⊗ E) B).app _ (g.app _ t)) t := vertexIso_of_homotopic hg t
      have h₂ : (repMap S (A ⊗ E) B).app _ (homEquiv' (A ⊗ E) B ev) =
          homEquiv' (C := SSet.{v}) _ _ (eHomWhiskerLeft SSet S ev) :=
        app_homEquiv' (D := SSet.{v}) (x := sHom S (A ⊗ E)) (y := sHom S B)
          (φ := repMap S (A ⊗ E) B) (eHomEquiv_comp_repMap S ev)
      rw [← hev, h₂] at h₁
      exact ⟨ev, h₁⟩
    refine ⟨hprod A, ev, fun X h ↦
      isHoEquivalence_of_comp_right (g := repMap S (A ⊗ X) B) ?_ (hloc _ _)⟩
    have := isIso_toProd (S := S) ((hprod A X).isLimit_eCoyoneda S).some
    have : IsIso (pre (toProd S A X)) := ⟨pre (inv (toProd S A X)),
      by rw [← pre_map, IsIso.inv_hom_id, pre_id], by rw [← pre_map, IsIso.hom_inv_id, pre_id]⟩
    have key : Homotopic (C := SSet.{v})
        ((tensorLeftSHom A h ≫ eHomWhiskerLeft SSet (A ⊗ X) ev) ≫ repMap S (A ⊗ X) B)
        (repMap S X E ≫ (ihom (sHom S X)).map e ≫
          ihomUncurry (sHom S A) (sHom S X) (sHom S B) ≫ (pre (toProd S A X)).app _) := by
      have h₁ := (Homotopic.refl (C := SSet.{v})
        (tensorLeftSHom A h ≫ repMap S (A ⊗ X) (A ⊗ E))).comp
          (homotopic_ihom_map (sHom S (A ⊗ X)) hev)
      rw [Category.assoc, repMap_natural_right, CategoryTheory.Functor.map_comp] at h₁
      refine (Homotopic.of_eq (Category.assoc _ _ _)).trans (h₁.trans (Homotopic.of_eq ?_))
      have h₂ : (pre (toProd S A X)).app _ ≫ (ihom (sHom S (A ⊗ X))).map m =
        (ihom _).map m ≫ (pre (toProd S A X)).app _ := by simp
      rw [Category.assoc, reassoc_of% (tensorLeftSHom_comp_repMap S A h), h₂,
        reassoc_of% (tensorLeftIhom_comp_uncurry (sHom S A) (sHom S X) e)]
      rfl
    exact isHoEquivalence_of_homotopic key.symm (isHoEquivalence_comp (hloc X E)
      (isHoEquivalence_comp (isHoEquivalence_ihom_map _ he)
        (isHoEquivalence_comp (isHoEquivalence_of_iso (ihomCurryIso _ _ _).symm)
          (isHoEquivalence_of_iso (asIso ((pre (toProd S A X)).app (sHom S B)))))))

end Underlying

end CosmosWeakExponentialSanity
