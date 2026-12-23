/-
Interchange read in the homotopy bicategory of cells.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.HomBridge
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Interchange

/-!
# Interchange of 1-morphisms of cells

The arrows of a complete 2-fold Segal space are the 1-morphisms of its homotopy bicategory of
cells, and composition of arrows is that of 1-morphisms. So in a complete 3-fold Segal space
composition along the first direction is a functor on pairs of 1-morphisms between the short sides
of two witnesses that commutes with their composition, naturally.

* `FusionFieldTheory.Handles.nonempty_arrFunctor_composition`: composition of arrows.
* `FusionFieldTheory.Handles.compBifunctor`: composition as a functor of two 1-morphisms.
* `FusionFieldTheory.Handles.horizontalArr`: composition along the first direction.
* `FusionFieldTheory.Handles.exists_horizontalArr_comp`: **interchange.**
-/

universe u

open CategoryTheory Simplicial Opposite Bicategory

noncomputable section

namespace FusionFieldTheory.Handles

open HigherCat NUpleSimplicialSpace Core Dualizable CobordismLow.DimensionTwo.DualPart

section Composition

open HigherCat.Bridge

/-- Composition of 1-morphisms as a functor of two. -/
@[simps]
def compBifunctor {B : Type*} [Bicategory B] (a b c : B) : (a ⟶ b) × (b ⟶ c) ⥤ (a ⟶ c) where
  obj x := x.1 ≫ x.2
  map {x y} f := f.1 ▷ x.2 ≫ y.1 ◁ f.2
  map_id x := by simp
  map_comp f g := by simp [whisker_exchange_assoc]

variable {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
  {σ : W _⦋0⦌ ⟶ Bridge.discreteSpace S} {hW : IsMarked σ}

/-- Composition of cells along an object is the two whiskerings. -/
theorem whisker_eq_horCell {a b c : MarkedBicat hW} {f f' : a ⟶ b} {g g' : b ⟶ c}
    (φ : f ⟶ f') (ψ : g ⟶ g') : φ ▷ g ≫ f' ◁ ψ = horCell φ ψ :=
  (horCell_comp _ _ _ _).trans
    (congrArg₂ horCell (Category.comp_id φ) (Category.id_comp ψ))

/-- Pairs of equivalences cancel against their inverses. -/
theorem nonempty_prod_inv_iso {C C' D D' E : Type*} [Category* C] [Category* C'] [Category* D]
    [Category* D'] [Category* E] (A : C ⥤ C') (B : D ⥤ D') [A.IsEquivalence] [B.IsEquivalence]
    (F : C × D ⥤ E) : Nonempty (A.prod B ⋙ A.inv.prod B.inv ⋙ F ≅ F) :=
  ⟨NatIso.ofComponents (fun x => F.mapIso (Iso.prod (A.asEquivalence.unitIso.app x.1).symm
      (B.asEquivalence.unitIso.app x.2).symm)) fun f =>
    (F.map_comp _ _).symm.trans ((congrArg F.map (Prod.ext
      (A.asEquivalence.unitIso.inv.naturality f.1)
      (B.asEquivalence.unitIso.inv.naturality f.2))).trans (F.map_comp _ _))⟩

/-- A commuting square of functors of two variables, moved along equivalences of its corners. -/
theorem nonempty_square_transfer {X Y Z X' Y' Z' U V T U' V' T' : Type*} [Category* X]
    [Category* Y] [Category* Z] [Category* X'] [Category* Y'] [Category* Z'] [Category* U]
    [Category* V] [Category* T] [Category* U'] [Category* V'] [Category* T'] {EX : X ⥤ X'}
    {EY : Y ⥤ Y'} {EZ : Z ⥤ Z'} {A : U ⥤ U'} {B : V ⥤ V'} {C : T ⥤ T'} [EX.IsEquivalence]
    [EY.IsEquivalence] {P : X × Y ⥤ Z} {P' : X' × Y' ⥤ Z'} {Q : U × V ⥤ T}
    {Q' : U' × V' ⥤ T'} {F : X ⥤ U} {G : Y ⥤ V} {H : Z ⥤ T} {F' : X' ⥤ U'} {G' : Y' ⥤ V'}
    {H' : Z' ⥤ T'} (hP : EX.prod EY ⋙ P' ≅ P ⋙ EZ) (hQ : A.prod B ⋙ Q' ≅ Q ⋙ C)
    (hF : EX ⋙ F' ≅ F ⋙ A) (hG : EY ⋙ G' ≅ G ⋙ B) (hH : EZ ⋙ H' ≅ H ⋙ C)
    (i : F.prod G ⋙ Q ≅ P ⋙ H) : Nonempty (F'.prod G' ⋙ Q' ≅ P' ⋙ H') := by
  have : (EX.prod EY).IsEquivalence :=
    (EX.asEquivalence.prod EY.asEquivalence).isEquivalence_functor
  let e : EX.prod EY ⋙ F'.prod G' ≅ F.prod G ⋙ A.prod B :=
    NatIso.ofComponents (fun x => Iso.prod (hF.app x.1) (hG.app x.2))
      fun f => Prod.ext (hF.hom.naturality f.1) (hG.hom.naturality f.2)
  let κ : EX.prod EY ⋙ (F'.prod G' ⋙ Q') ≅ EX.prod EY ⋙ (P' ⋙ H') :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e Q' ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (F.prod G) hQ ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight i C ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft P hH.symm ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight hP.symm H' ≪≫
      Functor.associator _ _ _
  exact ⟨((Functor.whiskeringLeft _ _ _).obj (EX.prod EY)).preimageIso κ⟩

/-- Two squares of functors of two variables, on pairs. -/
theorem nonempty_pair_square {A A' A'' B B' B'' C C' C'' D D' D'' : Type*} [Category* A]
    [Category* A'] [Category* A''] [Category* B] [Category* B'] [Category* B''] [Category* C]
    [Category* C'] [Category* C''] [Category* D] [Category* D'] [Category* D''] {a : A ⥤ C}
    {a' : A' ⥤ C'} {a'' : A'' ⥤ C''} {b : B ⥤ D} {b' : B' ⥤ D'} {b'' : B'' ⥤ D''}
    {M : C × C' ⥤ C''} {K : A × A' ⥤ A''} {N : D × D' ⥤ D''} {L : B × B' ⥤ B''}
    (c : a.prod a' ⋙ M ≅ K ⋙ a'') (d : b.prod b' ⋙ N ≅ L ⋙ b'') :
    Nonempty ((a.prod b).prod (a'.prod b') ⋙
        ((CategoryTheory.Prod.fst _ _).prod (CategoryTheory.Prod.fst _ _) ⋙ M).prod'
          ((CategoryTheory.Prod.snd _ _).prod (CategoryTheory.Prod.snd _ _) ⋙ N) ≅
      ((CategoryTheory.Prod.fst _ _).prod (CategoryTheory.Prod.fst _ _) ⋙ K).prod'
          ((CategoryTheory.Prod.snd _ _).prod (CategoryTheory.Prod.snd _ _) ⋙ L) ⋙
        a''.prod b'') :=
  ⟨NatIso.ofComponents (fun x => Iso.prod (c.app (x.1.1, x.2.1)) (d.app (x.1.2, x.2.2)))
    fun f => Prod.ext (c.hom.naturality (Prod.mkHom f.1.1 f.2.1))
      (d.hom.naturality (Prod.mkHom f.1.2 f.2.2))⟩

/-- A square of composition functors, at 1-morphisms. -/
theorem exists_comp_components {B B' T : Type*} [Bicategory B] [Bicategory B'] [Bicategory T]
    {a b c : B} {a' b' c' : B'} {x y z : T} {F : (a ⟶ b) × (a' ⟶ b') ⥤ (x ⟶ y)}
    {G : (b ⟶ c) × (b' ⟶ c') ⥤ (y ⟶ z)} {H : (a ⟶ c) × (a' ⟶ c') ⥤ (x ⟶ z)}
    (τ : F.prod G ⋙ compBifunctor x y z ≅
      ((CategoryTheory.Prod.fst _ _).prod (CategoryTheory.Prod.fst _ _) ⋙
          compBifunctor a b c).prod'
        ((CategoryTheory.Prod.snd _ _).prod (CategoryTheory.Prod.snd _ _) ⋙
          compBifunctor a' b' c') ⋙ H) :
    ∃ ι : ∀ f g, F.obj f ≫ G.obj g ≅ H.obj (f.1 ≫ g.1, f.2 ≫ g.2),
      ∀ {f f' g g'} (φ : f ⟶ f') (ψ : g ⟶ g'),
        (F.map φ ▷ G.obj g ≫ F.obj f' ◁ G.map ψ) ≫ (ι f' g').hom =
          (ι f g).hom ≫ H.map
            (Prod.mkHom (φ.1 ▷ g.1 ≫ f'.1 ◁ ψ.1) (φ.2 ▷ g.2 ≫ f'.2 ◁ ψ.2)) :=
  ⟨fun f g => τ.app (f, g), fun φ ψ => τ.hom.naturality (Prod.mkHom φ ψ)⟩

/-- Interchange, moved along equivalences to categories of 1-morphisms. -/
theorem exists_interchange_transfer {B B' T A₁ A₁' A₁'' A₂ A₂' A₂'' A₃ A₃' A₃'' : Type u}
    [Bicategory.{u, u} B] [Bicategory.{u, u} B'] [Bicategory.{u, u} T] [Category.{u} A₁]
    [Category.{u} A₁'] [Category.{u} A₁'']
    [Category.{u} A₂] [Category.{u} A₂'] [Category.{u} A₂''] [Category.{u} A₃] [Category.{u} A₃']
    [Category.{u} A₃''] {a b c : B} {a' b' c' : B'} {x y z : T} {f : A₁ ⥤ (a ⟶ b)}
    {f' : A₁' ⥤ (b ⟶ c)} {f'' : A₁'' ⥤ (a ⟶ c)} {g : A₂ ⥤ (a' ⟶ b')} {g' : A₂' ⥤ (b' ⟶ c')}
    {g'' : A₂'' ⥤ (a' ⟶ c')} {k : A₃ ⥤ (x ⟶ y)} {k' : A₃' ⥤ (y ⟶ z)} {k'' : A₃'' ⥤ (x ⟶ z)}
    [f.IsEquivalence] [f'.IsEquivalence] [f''.IsEquivalence] [g.IsEquivalence]
    [g'.IsEquivalence] [g''.IsEquivalence] {K₁ : A₁ × A₁' ⥤ A₁''} {K₂ : A₂ × A₂' ⥤ A₂''}
    {K₃ : A₃ × A₃' ⥤ A₃''} {H : A₁ × A₂ ⥤ A₃} {H' : A₁' × A₂' ⥤ A₃'}
    {H'' : A₁'' × A₂'' ⥤ A₃''} (e₁ : f.prod f' ⋙ compBifunctor a b c ≅ K₁ ⋙ f'')
    (e₂ : g.prod g' ⋙ compBifunctor a' b' c' ≅ K₂ ⋙ g'')
    (e₃ : k.prod k' ⋙ compBifunctor x y z ≅ K₃ ⋙ k'')
    (i : H.prod H' ⋙ K₃ ≅
      ((CategoryTheory.Prod.fst _ _).prod (CategoryTheory.Prod.fst _ _) ⋙ K₁).prod'
          ((CategoryTheory.Prod.snd _ _).prod (CategoryTheory.Prod.snd _ _) ⋙ K₂) ⋙ H'') :
    ∃ ι : ∀ φ ψ, (f.inv.prod g.inv ⋙ H ⋙ k).obj φ ≫ (f'.inv.prod g'.inv ⋙ H' ⋙ k').obj ψ ≅
        (f''.inv.prod g''.inv ⋙ H'' ⋙ k'').obj (φ.1 ≫ ψ.1, φ.2 ≫ ψ.2),
      ∀ {φ φ₁ ψ ψ₁} (u : φ ⟶ φ₁) (v : ψ ⟶ ψ₁),
        ((f.inv.prod g.inv ⋙ H ⋙ k).map u ▷ (f'.inv.prod g'.inv ⋙ H' ⋙ k').obj ψ ≫
            (f.inv.prod g.inv ⋙ H ⋙ k).obj φ₁ ◁ (f'.inv.prod g'.inv ⋙ H' ⋙ k').map v) ≫
            (ι φ₁ ψ₁).hom =
          (ι φ ψ).hom ≫ (f''.inv.prod g''.inv ⋙ H'' ⋙ k'').map
            (Prod.mkHom (u.1 ▷ ψ.1 ≫ φ₁.1 ◁ v.1) (u.2 ▷ ψ.2 ≫ φ₁.2 ◁ v.2)) := by
  obtain ⟨hP⟩ := nonempty_pair_square e₁ e₂
  have : (f.prod g).IsEquivalence :=
    (f.asEquivalence.prod g.asEquivalence).isEquivalence_functor
  have : (f'.prod g').IsEquivalence :=
    (f'.asEquivalence.prod g'.asEquivalence).isEquivalence_functor
  obtain ⟨h⟩ := nonempty_prod_inv_iso f g (H ⋙ k)
  obtain ⟨h'⟩ := nonempty_prod_inv_iso f' g' (H' ⋙ k')
  obtain ⟨h''⟩ := nonempty_prod_inv_iso f'' g'' (H'' ⋙ k'')
  obtain ⟨τ⟩ := nonempty_square_transfer hP e₃ h h' h'' i
  exact exists_comp_components τ

/-- An equivalence in front of an isomorphism of functors cancels. -/
theorem nonempty_iso_of_precomp {D C E A : Type*} [Category* D] [Category* C] [Category* E]
    [Category* A] {W : D ⥤ C} [W.IsEquivalence] {L : C ⥤ A} {K : C ⥤ E} {M : D ⥤ E} {G : E ⥤ A}
    (κ : W ⋙ L ≅ M ⋙ G) (e : W ⋙ K ≅ M) : Nonempty (L ≅ K ⋙ G) :=
  ⟨((Functor.whiskeringLeft _ _ _).obj W).preimageIso
    (κ ≪≫ Functor.isoWhiskerRight e.symm _ ≪≫ Functor.associator _ _ _)⟩

end Composition

section Arrows

variable {n : ℕ} {Y : NUpleSimplicialSpace.{u} (n + 2)} (hY : IsCompleteNFoldSegal Y)
  (f g h : Y.Obj)

/-- The comparisons of witnesses are natural, as isomorphisms of composites of 1-morphisms. -/
theorem nonempty_witness_comp :
    Nonempty ((hoCat.map (Y.compFirst f g h)).prod' (hoCat.map (Y.compSecond f g h)) ⋙
        (arrFunctor hY f g).prod (arrFunctor hY g h) ⋙
          compBifunctor (pt hY f) (pt hY g) (pt hY h) ≅
      hoCat.map (Y.compComposite f g h) ⋙ arrFunctor hY f h) :=
  ⟨NatIso.ofComponents (fun t => compIso hY t.as) fun {_ t'} u =>
    (congrArg (· ≫ (compIso hY t'.as).hom) (whisker_eq_horCell
      ((arrFunctor hY f g).map ((hoCat.map (Y.compFirst f g h)).map u))
      ((arrFunctor hY g h).map ((hoCat.map (Y.compSecond f g h)).map u)))).trans
      (compIso_natural hY u)⟩

end Arrows

/-- Composition of arrows is composition of 1-morphisms. -/
theorem nonempty_arrFunctor_composition {Y : NUpleSimplicialSpace.{u} 2}
    (hY : IsCompleteNFoldSegal Y) (f g h : Y.Obj) :
    Nonempty ((arrFunctor hY f g).prod (arrFunctor hY g h) ⋙
        compBifunctor (pt hY f) (pt hY g) (pt hY h) ≅
      compositionFunctor f g h hY ⋙ arrFunctor hY f h) := by
  have := isEquivalence_witnessPair f g h hY
  obtain ⟨κ⟩ := nonempty_witness_comp hY f g h
  exact nonempty_iso_of_precomp (W := witnessPair f g h) κ (compositionFunctorIso f g h hY)

section Move

variable {V A B C : NUpleSimplicialSpace.{u} 2} (hA : IsCompleteNFoldSegal A)
  (hB : IsCompleteNFoldSegal B) (hC : IsCompleteNFoldSegal C) (α : V ⟶ A) (β : V ⟶ B)
  (γ : V ⟶ C)
  (H : ∀ v v', hoCat (A.homSpace (objMap α v) (objMap α v')) ×
    hoCat (B.homSpace (objMap β v) (objMap β v')) ⥤
      hoCat (C.homSpace (objMap γ v) (objMap γ v')))

/-- A functor of two arrows, moved to 1-morphisms. -/
def arrBifunctor (v v' : V.Obj) :
    (pt hA (objMap α v) ⟶ pt hA (objMap α v')) × (pt hB (objMap β v) ⟶ pt hB (objMap β v')) ⥤
      (pt hC (objMap γ v) ⟶ pt hC (objMap γ v')) :=
  (arrFunctor hA (objMap α v) (objMap α v')).inv.prod
      (arrFunctor hB (objMap β v) (objMap β v')).inv ⋙ H v v' ⋙
    arrFunctor hC (objMap γ v) (objMap γ v')

/-- Moved to 1-morphisms, it still takes the pairs it takes to arrows to their arrows. -/
theorem nonempty_arrBifunctor_iso {v v' : V.Obj} {D : Type*} [Category* D]
    (W : D ⥤ hoCat (A.homSpace (objMap α v) (objMap α v')) ×
      hoCat (B.homSpace (objMap β v) (objMap β v')))
    (M : D ⥤ hoCat (C.homSpace (objMap γ v) (objMap γ v'))) (e : W ⋙ H v v' ≅ M) :
    Nonempty (W ⋙ (arrFunctor hA (objMap α v) (objMap α v')).prod
        (arrFunctor hB (objMap β v) (objMap β v')) ⋙ arrBifunctor hA hB hC α β γ H v v' ≅
      M ⋙ arrFunctor hC (objMap γ v) (objMap γ v')) := by
  obtain ⟨i⟩ := nonempty_prod_inv_iso (arrFunctor hA (objMap α v) (objMap α v'))
    (arrFunctor hB (objMap β v) (objMap β v'))
    (H v v' ⋙ arrFunctor hC (objMap γ v) (objMap γ v'))
  exact ⟨Functor.isoWhiskerLeft W i ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight e _⟩

/-- Interchange in spaces of arrows, moved to 1-morphisms. -/
theorem exists_arrBifunctor_comp (w w' w'' : V.Obj)
    (i : (H w w').prod (H w' w'') ⋙ compositionFunctor _ (objMap γ w') _ hC ≅
      ((CategoryTheory.Prod.fst _ _).prod (CategoryTheory.Prod.fst _ _) ⋙
          compositionFunctor _ (objMap α w') _ hA).prod'
        ((CategoryTheory.Prod.snd _ _).prod (CategoryTheory.Prod.snd _ _) ⋙
          compositionFunctor _ (objMap β w') _ hB) ⋙ H w w'') :
    let F := arrBifunctor hA hB hC α β γ H
    ∃ ι : ∀ a a', (F w w').obj a ≫ (F w' w'').obj a' ≅ (F w w'').obj (a.1 ≫ a'.1, a.2 ≫ a'.2),
      ∀ {a b a' b'} (φ : a ⟶ b) (φ' : a' ⟶ b'),
        ((F w w').map φ ▷ (F w' w'').obj a' ≫ (F w w').obj b ◁ (F w' w'').map φ') ≫
            (ι b b').hom =
          (ι a a').hom ≫ (F w w'').map
            (Prod.mkHom (φ.1 ▷ a'.1 ≫ b.1 ◁ φ'.1) (φ.2 ▷ a'.2 ≫ b.2 ◁ φ'.2)) := by
  obtain ⟨c₁⟩ := nonempty_arrFunctor_composition hA (objMap α w) (objMap α w') (objMap α w'')
  obtain ⟨c₂⟩ := nonempty_arrFunctor_composition hB (objMap β w) (objMap β w') (objMap β w'')
  obtain ⟨c₃⟩ := nonempty_arrFunctor_composition hC (objMap γ w) (objMap γ w') (objMap γ w'')
  have hE {Y : NUpleSimplicialSpace.{u} 2} (hY : IsCompleteNFoldSegal Y) (y y' : Y.Obj) :
      Functor.IsEquivalence (D := pt hY y ⟶ pt hY y') (arrFunctor hY y y') :=
    inferInstanceAs (arrFunctor hY y y').IsEquivalence
  exact exists_interchange_transfer c₁ c₂ c₃ i

end Move

variable {X : NUpleSimplicialSpace.{u} 3} (hX : IsCompleteNFoldSegal X) {p q r : X.Obj}
  (w w' w'' : (X.compSpace p q r).Obj)

/-- Composition along the first direction of 1-morphisms between short sides of witnesses. -/
def horizontalArr :
    (pt (isCompleteNFoldSegal_homSpace hX p q) (objMap (X.compFirst p q r) w) ⟶
        pt (isCompleteNFoldSegal_homSpace hX p q) (objMap (X.compFirst p q r) w')) ×
      (pt (isCompleteNFoldSegal_homSpace hX q r) (objMap (X.compSecond p q r) w) ⟶
        pt (isCompleteNFoldSegal_homSpace hX q r) (objMap (X.compSecond p q r) w')) ⥤
      (pt (isCompleteNFoldSegal_homSpace hX p r) (objMap (X.compComposite p q r) w) ⟶
        pt (isCompleteNFoldSegal_homSpace hX p r) (objMap (X.compComposite p q r) w')) :=
  arrBifunctor (isCompleteNFoldSegal_homSpace hX p q) (isCompleteNFoldSegal_homSpace hX q r)
    (isCompleteNFoldSegal_homSpace hX p r) (X.compFirst p q r) (X.compSecond p q r)
    (X.compComposite p q r) (horizontalFunctor hX) w w'

/-- At arrows of witnesses it is the long side, naturally. -/
theorem nonempty_horizontalArr_iso :
    Nonempty (Colour.witnessHomPair (X := X) p q r w w' ⋙
        (arrFunctor (isCompleteNFoldSegal_homSpace hX p q) _ _).prod
          (arrFunctor (isCompleteNFoldSegal_homSpace hX q r) _ _) ⋙ horizontalArr hX w w' ≅
      hoCat.map (homSpaceMap (X.compComposite p q r) w w') ⋙
        arrFunctor (isCompleteNFoldSegal_homSpace hX p r) _ _) :=
  nonempty_arrBifunctor_iso _ _ _ (X.compFirst p q r) (X.compSecond p q r)
    (X.compComposite p q r) (horizontalFunctor hX) _ _ (horizontalIso hX w w')

/-- **Interchange.** Composition along the first direction commutes with composition of
1-morphisms, naturally in all four. -/
theorem exists_horizontalArr_comp :
    ∃ ι : ∀ a a',
        (horizontalArr hX w w').obj a ≫ (horizontalArr hX w' w'').obj a' ≅
          (horizontalArr hX w w'').obj (a.1 ≫ a'.1, a.2 ≫ a'.2),
      ∀ {a b a' b'} (φ : a ⟶ b) (φ' : a' ⟶ b'),
        ((horizontalArr hX w w').map φ ▷ (horizontalArr hX w' w'').obj a' ≫
            (horizontalArr hX w w').obj b ◁ (horizontalArr hX w' w'').map φ') ≫ (ι b b').hom =
          (ι a a').hom ≫ (horizontalArr hX w w'').map
            (Prod.mkHom (φ.1 ▷ a'.1 ≫ b.1 ◁ φ'.1) (φ.2 ▷ a'.2 ≫ b.2 ◁ φ'.2)) := by
  obtain ⟨i⟩ := nonempty_interchange hX w w' w''
  exact exists_arrBifunctor_comp _ _ _ (X.compFirst p q r) (X.compSecond p q r)
    (X.compComposite p q r) (horizontalFunctor hX) w w' w'' i

end FusionFieldTheory.Handles
