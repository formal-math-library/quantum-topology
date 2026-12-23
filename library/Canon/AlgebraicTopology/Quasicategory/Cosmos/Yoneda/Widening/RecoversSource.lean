import Canon.AlgebraicTopology.Quasicategory.Cosmos.Yoneda.Sanity

universe w v u
open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial
  SimplicialCategory Opposite HomotopicalAlgebra InfinityCosmos
namespace YonedaSanity
section Cosmos
variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- Beyond the usual case (the element case is recovered by `isMappingSpace_fiber` below): for
a generalized element `b : X ⟶ B`, the fibre of the domain projection `p₀ : Hom_B(B, b) ↠ B` over
`x : 1 → B` (a representable pullback) is the comma `Hom_B(x, b)` over `X × 1`, with its 2-cell
`ℓ ≫ R.φ`. No discreteness is claimed here (this concerns `p₀` in the case of a
generalized element).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 133.
See more: Riehl–Verity, The comprehension construction, arXiv:1706.10023, Definition 7.1.1.
Catalogue: ht-con-category-of-elements-of-a-represented-functor. -/
theorem RepresentedComma.isComma_fiber {X B one H : C} {b : X ⟶ B} (R : RepresentedComma b)
    (hone : IsTerminal one) (x : one ⟶ B) (ℓ : H ⟶ R.obj)
    (hℓ : ∀ Y : C, IsPullback (eHomWhiskerLeft SSet Y ℓ) (eHomWhiskerLeft SSet Y (hone.from H))
      (eHomWhiskerLeft SSet Y R.proj) (eHomWhiskerLeft SSet Y x)) :
    IsComma R.arr x b (ℓ ≫ R.φ) (ℓ ≫ R.leg) (hone.from H) := by
  intro Y
  have key {D : Type _} [Category D] [CartesianMonoidalCategory D] {H' O W V B' : D}
      {l : H' ⟶ O} {g : H' ⟶ V} {u : O ⟶ W} {p : O ⟶ B'} {y : V ⟶ B'}
      (hf : IsPullback l g p y) : IsPullback l (lift (l ≫ u) g) (lift u p) (𝟙 W ⊗ₘ y) := by
    refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s => hf.lift s.fst (s.snd ≫ snd _ _) ?_) (fun s => hf.lift_fst _ _ _) ?_ ?_⟩⟩
    · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [Category.assoc, lift_fst, tensorHom_fst, Category.comp_id]
      · simp only [Category.assoc, lift_snd, tensorHom_snd, lift_snd_assoc, hf.w]
    · have := congrArg (· ≫ snd _ _) s.condition
      simpa only [Category.assoc, lift_snd, tensorHom_snd] using this
    · intro s
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · have := congrArg (· ≫ fst _ _) s.condition
        simp only [Category.assoc, lift_fst, tensorHom_fst, Category.comp_id] at this ⊢
        rw [hf.lift_fst_assoc, this]
      · simp only [Category.assoc, lift_snd, hf.lift_snd]
    · intro s m h₁ h₂
      refine hf.hom_ext ?_ ?_
      · rw [h₁, hf.lift_fst]
      · rw [hf.lift_snd, ← h₂, Category.assoc, lift_snd]
  have h := (key (u := eHomWhiskerLeft SSet Y R.leg) (hℓ Y)).paste_horiz
    (R.isRightRepresentation Y)
  rw [tensorHom_comp_tensorHom, eHomWhiskerLeft_id, Category.id_comp, Category.comp_id,
    ← eHomWhiskerLeft_comp, ← eHomWhiskerLeft_comp] at h
  exact h

/-- The usual case, at an element `b : 1 → B`: the fibre of
the domain projection `p₀ : Hom_B(B, b) ↠ B` over `x : 1 → B` (a representable pullback) recovers
the mapping space `Hom_B(x, b)`, with its 2-cell `ℓ ≫ R.φ`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 133.
See more: Riehl–Verity, The comprehension construction, arXiv:1706.10023, Definition 7.1.1.
Catalogue: ht-con-category-of-elements-of-a-represented-functor. -/
theorem RepresentedComma.isMappingSpace_fiber {B one H : C} (hone : IsTerminal one)
    {b : one ⟶ B} (R : RepresentedComma b) (x : one ⟶ B) (ℓ : H ⟶ R.obj)
    (hℓ : ∀ Y : C, IsPullback (eHomWhiskerLeft SSet Y ℓ) (eHomWhiskerLeft SSet Y (hone.from H))
      (eHomWhiskerLeft SSet Y R.proj) (eHomWhiskerLeft SSet Y x)) :
    IsMappingSpace R.arr hone x b (ℓ ≫ R.φ) := by
  have h := RepresentedComma.isComma_fiber R hone x ℓ hℓ
  rwa [hone.hom_ext (ℓ ≫ R.leg) (hone.from H)] at h

end Cosmos
end YonedaSanity

namespace YonedaSanity
section LaxSlice
open Bicategory
variable {B : Type u} [Bicategory.{w, v} B]

/-- The standard definition is stated over a strict 2-category: over a
strict 2-category `B`, the lax slice bicategory `LaxSlice.bicategory` is strict.
The homotopy 2-category of an ∞-cosmos is such a `B`; where `B` is strict the cells agree with
the standard ones; where `B` is not strict the Lean construction still gives a bicategory, with the
associator and unitors of `B`, a case the standard definition does not treat.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 5.7.4.
See more: Johnson–Yau, 2-Dimensional Categories, arXiv:2002.06055, Proposition 7.5.1.
Catalogue: ht-def-lax-slice-2-category. -/
theorem LaxSlice.strict [Bicategory.Strict B] (a : B) :
    @Bicategory.Strict (LaxSlice a) LaxSlice.bicategory := by
  have hcell {x y : LaxSlice a} {f g : x ⟶ y} (h : f = g) :
      LaxSlice.Hom₂.cell (eqToHom h) = eqToHom (congrArg LaxSlice.Hom.map h) := by
    subst h; rfl
  have hheq {u v : B} {X Y Y' Y'' : u ⟶ v} (c : X ⟶ Y) (p : Y = Y') (q : Y = Y'') :
      HEq (c ≫ eqToHom p) (c ≫ eqToHom q) := by
    subst p q; rfl
  have id_comp {x y : LaxSlice a} (f : x ⟶ y) : 𝟙 x ≫ f = f := by
    refine LaxSlice.Hom.ext (Strict.id_comp f.map) ?_
    show HEq ((Bicategory.leftUnitor x.hom).inv ≫ Bicategory.whiskerLeft (𝟙 x.dom) f.cell ≫
      (Bicategory.associator (𝟙 x.dom) f.map y.hom).inv) f.cell
    rw [Bicategory.id_whiskerLeft]
    simp only [Strict.leftUnitor_eqToIso, Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
      eqToHom_trans, eqToHom_trans_assoc, Category.assoc, eqToHom_refl, Category.id_comp]
    exact comp_eqToHom_heq _ _
  have comp_id {x y : LaxSlice a} (f : x ⟶ y) : f ≫ 𝟙 y = f := by
    refine LaxSlice.Hom.ext (Strict.comp_id f.map) ?_
    show HEq (f.cell ≫ Bicategory.whiskerLeft f.map (Bicategory.leftUnitor y.hom).inv ≫
      (Bicategory.associator f.map (𝟙 y.dom) y.hom).inv) f.cell
    simp only [Strict.leftUnitor_eqToIso, Strict.associator_eqToIso, eqToIso.inv,
      Bicategory.whiskerLeft_eqToHom, eqToHom_trans]
    exact comp_eqToHom_heq _ _
  have assoc {w x y z : LaxSlice a} (f : w ⟶ x) (g : x ⟶ y) (h : y ⟶ z) :
      (f ≫ g) ≫ h = f ≫ g ≫ h := by
    refine LaxSlice.Hom.ext (Strict.assoc f.map g.map h.map) ?_
    show HEq ((f.cell ≫ Bicategory.whiskerLeft f.map g.cell ≫
        (Bicategory.associator f.map g.map y.hom).inv) ≫
        Bicategory.whiskerLeft (f.map ≫ g.map) h.cell ≫
        (Bicategory.associator (f.map ≫ g.map) h.map z.hom).inv)
      (f.cell ≫ Bicategory.whiskerLeft f.map (g.cell ≫ Bicategory.whiskerLeft g.map h.cell ≫
        (Bicategory.associator g.map h.map z.hom).inv) ≫
        (Bicategory.associator f.map (g.map ≫ h.map) z.hom).inv)
    rw [Bicategory.comp_whiskerLeft]
    simp only [Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, Bicategory.whiskerLeft_comp,
      Bicategory.whiskerLeft_eqToHom, Category.assoc, eqToHom_trans, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp]
    simp only [← Category.assoc]
    exact hheq _ _ _
  exact
    { id_comp := id_comp
      comp_id := comp_id
      assoc := assoc
      leftUnitor_eqToIso := fun f => Iso.ext (LaxSlice.Hom₂.ext (by
        rw [eqToIso.hom, hcell]
        show (Bicategory.leftUnitor f.map).hom = _
        rw [Strict.leftUnitor_eqToIso, eqToIso.hom]))
      rightUnitor_eqToIso := fun f => Iso.ext (LaxSlice.Hom₂.ext (by
        rw [eqToIso.hom, hcell]
        show (Bicategory.rightUnitor f.map).hom = _
        rw [Strict.rightUnitor_eqToIso, eqToIso.hom]))
      associator_eqToIso := fun f g h => Iso.ext (LaxSlice.Hom₂.ext (by
        rw [eqToIso.hom, hcell]
        show (Bicategory.associator f.map g.map h.map).hom = _
        rw [Strict.associator_eqToIso, eqToIso.hom])) }

end LaxSlice
end YonedaSanity
