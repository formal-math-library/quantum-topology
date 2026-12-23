/-
2-cells under given ones along a homomorphism.
-/
import Canon.Lemmas.Bicategory.OverCell

/-!
# Cells under cells

If the second end is an equivalence there is exactly one 2-cell under a given one, so structure
and laws of the source of a homomorphism pass to its target (`Pseudofunctor.under₂Iso`,
`Pseudofunctor.OverCell.unique_under`).  A square can be divided on the left by one over an
equivalence (`Pseudofunctor.exists_compOver_left`).
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory

noncomputable section

namespace CategoryTheory.Pseudofunctor

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {F : A ⥤ᵖ D} {z w : D} {X Y : A} {e : z ⟶ F.obj X} {e' : w ⟶ F.obj Y}
  (he' : Bicategory.IsEquivalence e') {u u' : z ⟶ w} {p p' : X ⟶ Y}

/-- The 2-cell under a given one. -/
def under₂ (n : u ≫ e' ≅ e ≫ F.map p) (n' : u' ≫ e' ≅ e ≫ F.map p') (s : p ⟶ p') : u ⟶ u' :=
  (F.existsUnique_underCell he' n n' s).choose

/-- The chosen 2-cell lies under the given one. -/
theorem overCell_under₂ (n : u ≫ e' ≅ e ≫ F.map p) (n' : u' ≫ e' ≅ e ≫ F.map p') (s : p ⟶ p') :
    F.OverCell n n' (under₂ he' n n' s) s :=
  (F.existsUnique_underCell he' n n' s).choose_spec.1

include he' in
/-- Two 2-cells under the same one are equal. -/
theorem OverCell.unique_under {n : u ≫ e' ≅ e ≫ F.map p} {n' : u' ≫ e' ≅ e ≫ F.map p'}
    {t t' : u ⟶ u'} {s s' : p ⟶ p'} (h : F.OverCell n n' t s) (h' : F.OverCell n n' t' s')
    (hs : s = s') : t = t' := by
  subst hs
  exact (F.existsUnique_underCell he' n n' s).unique h h'

/-- The invertible 2-cell under a given one. -/
@[simps]
def under₂Iso (n : u ≫ e' ≅ e ≫ F.map p) (n' : u' ≫ e' ≅ e ≫ F.map p') (s : p ≅ p') :
    u ≅ u' where
  hom := under₂ he' n n' s.hom
  inv := under₂ he' n' n s.inv
  hom_inv_id := OverCell.unique_under he'
    ((overCell_under₂ he' n n' s.hom).comp (overCell_under₂ he' n' n s.inv)) (OverCell.refl n)
    s.hom_inv_id
  inv_hom_id := OverCell.unique_under he'
    ((overCell_under₂ he' n' n s.inv).comp (overCell_under₂ he' n n' s.hom)) (OverCell.refl n')
    s.inv_hom_id

omit he' in
/-- A square divides on the left by a square over an equivalence: there is a second factor whose
composite with it corresponds to the square under given invertible cells. -/
theorem exists_compOver_left {x : D} {Z : A} {e'' : x ⟶ F.obj Z} {f : z ⟶ w} {g : X ⟶ Y}
    (hf : Bicategory.IsEquivalence f) (n : f ≫ e' ≅ e ≫ F.map g) {v : w ⟶ x} {q : Y ⟶ Z}
    {r : z ⟶ x} {o : X ⟶ Z} (l : r ≫ e'' ≅ e ≫ F.map o) (t : f ≫ v ≅ r) (s : g ≫ q ≅ o) :
    ∃ m : v ≫ e'' ≅ e' ≫ F.map q, F.OverCell (F.compOver n m) l t.hom s.hom := by
  obtain ⟨f', ⟨η⟩, ⟨ε⟩⟩ := hf
  have : (precomp (F.obj Z) f).IsEquivalence :=
    ((Bicategory.Equivalence.mkOfAdjointifyCounit η ε).precompEquivalence
      (F.obj Z)).isEquivalence_functor
  let W : f ≫ v ≫ e'' ≅ f ≫ e' ≫ F.map q :=
    (α_ _ _ _).symm ≪≫ whiskerRightIso t e'' ≪≫ l ≪≫
      whiskerLeftIso e ((F.map₂Iso s).symm ≪≫ F.mapComp g q) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso n.symm _ ≪≫ α_ _ _ _
  refine ⟨(precomp (F.obj Z) f).preimageIso W, ?_⟩
  have hm : f ◁ ((precomp (F.obj Z) f).preimageIso W).hom = W.hom :=
    (precomp (F.obj Z) f).map_preimage W.hom
  simp only [OverCell, LegsComm, compOver, Bicategory.sqVPaste, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, hm, W]
  simp [← whiskerLeft_comp, ← PrelaxFunctor.map₂_comp]

end CategoryTheory.Pseudofunctor

end
