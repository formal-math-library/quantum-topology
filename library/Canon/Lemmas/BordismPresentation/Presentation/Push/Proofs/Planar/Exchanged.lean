/-
Planar loops past exchanges of neighbouring pairs of a merged state.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Merged.Exchanges
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.PairExchange
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.Bridge

/-!
# Twists of segments past exchanged pairs

An automorphism given by the ends of two newest pairs is a cell in front of their two layers
scanned in one order.  The exchange of the pairs carries it to the same cell scanned in the other
order, and scans keep the twists of segments.  A further pair in front is one more scan.  So
exchanges of neighbouring pairs carry twists of segments of the ends and letters to such twists.

## Main results

* `Push.exists_segments_reorder`: past the exchange of two newest pairs.
* `Push.PairSwap.exists_segments`, `Push.PairSwap.exists_segments_pairsCell`: past exchanges.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon.SymmetricMonoidalBicategoryData (Layer)

noncomputable section

namespace BordismPresentation.Push

open MappingClass

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} {q : ℕ}

/-- **The exchange of two newest pairs carries twists of segments to twists of segments.** -/
theorem exists_segments_reorder (h : HasLayerLaws.{w, v, u₁, u} D)
    (he : HasEndsLaws.{w, v, u₁, u} D) (a b c d : Fin q) (ps : List (Fin q × Fin q))
    {L : List PUnit.{u + 1}} (cs : NestColouring q L)
    {x : Aut (Forest.openForest D.mul D.unit q (endsColouring ((a, b) :: (c, d) :: ps) cs))}
    (hx : x ∈ segments D (endsColouring ((a, b) :: (c, d) :: ps) cs)) :
    ∃ x' ∈ segments D (endsColouring ((c, d) :: (a, b) :: ps) cs),
      (endsHom D ((a, b) :: (c, d) :: ps) cs x).hom ≫ tailCell cs (reorderCell D a b c d ps) =
        tailCell cs (reorderCell D a b c d ps) ≫
          (endsHom D ((c, d) :: (a, b) :: ps) cs x').hom := by
  let f : Layer RibbonLayer (PUnit.unit :: PUnit.unit :: L)
      (PUnit.unit :: PUnit.unit :: PUnit.unit :: PUnit.unit :: L) :=
    .cons PUnit.unit (.cons PUnit.unit (.of (.pair L)))
  let t : State (PUnit.unit :: PUnit.unit :: PUnit.unit :: PUnit.unit :: L) :=
    ⟨q, (c, d, a, b, cs), ps⟩
  refine ⟨scanEnds D f t x, scanEnds_mem h f t hx, ?_⟩
  have e₁ := (endsHom_pair D (a, b) ((c, d) :: ps) cs x).trans
    (congrArg (scanCell D (.of (.pair L)) ⟨q, (a, b, cs), (c, d) :: ps⟩)
      (endsHom_pair D (c, d) ps (L := PUnit.unit :: PUnit.unit :: L) (a, b, cs) x))
  have e₂ := (congrArg (scanCell D (.of (.pair L)) ⟨q, (c, d, cs), (a, b) :: ps⟩)
    (he.scan f t x)).symm.trans (endsHom_pair D (c, d) ((a, b) :: ps) cs (scanEnds D f t x)).symm
  exact ((congrArg (· ≫ tailCell cs (reorderCell D a b c d ps)) e₁).trans
    (reorder_pairLayers D a b c d cs ps _)).trans
      (congrArg (tailCell cs (reorderCell D a b c d ps) ≫ ·) e₂)

/-- A cell behind a pair passes its layer. -/
theorem stateCell_pair_natural {L : List PUnit.{u + 1}} (p : Fin q × Fin q)
    (cs : NestColouring q L) {ps ps' : List (Fin q × Fin q)} (κ : pairsRun D ps ≅ pairsRun D ps') :
    (stateCell D (.of (.pair L)) ⟨q, (p.1, p.2, cs), ps⟩).hom ≫
        tailCell cs (ps := p :: ps) (ps' := p :: ps')
          ((whiskerLeftIso (Forest.pairAct D.mul (D.unit ≫ D.comul) p.1 p.2) κ).hom ▷
            Forest.dropAll D.counit q) =
      layerValue D (.pair L) ◁ tailCell (L := PUnit.unit :: PUnit.unit :: L) (p.1, p.2, cs)
          (κ.hom ▷ Forest.dropAll D.counit q) ≫
        (stateCell D (.of (.pair L)) ⟨q, (p.1, p.2, cs), ps'⟩).hom := by
  have key : ∀ {B : Type u₁} [Bicategory.{w, v} B] {W W' Q U : B} {ℓ : W ⟶ W'} {O : W' ⟶ Q}
      {O' : W ⟶ Q} {P R R' : Q ⟶ Q} (E : Q ⟶ U) (c : ℓ ≫ O ≅ O' ≫ P) (k : R ⟶ R'),
      ((α_ ℓ O (R ≫ E)).symm ≪≫ whiskerRightIso c (R ≫ E) ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso O' (α_ P R E).symm).hom ≫ O' ◁ (P ◁ k) ▷ E =
        ℓ ◁ O ◁ k ▷ E ≫ ((α_ ℓ O (R' ≫ E)).symm ≪≫ whiskerRightIso c (R' ≫ E) ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso O' (α_ P R' E).symm).hom := by
    intro B _ W W' Q U ℓ O O' P R R' E c k
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      Category.assoc]
    calc _ = 𝟙 _ ⊗≫ (c.hom ▷ (R ≫ E) ≫ (O' ≫ P) ◁ k ▷ E) ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ ((ℓ ≫ O) ◁ k ▷ E ≫ c.hom ▷ (R' ≫ E)) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
      _ = _ := by bicategory
  exact key _ _ κ.hom

/-- **Exchanges of neighbouring pairs carry twists of segments to twists of segments.** -/
theorem PairSwap.exists_segments (h : HasLayerLaws.{w, v, u₁, u} D)
    (he : HasEndsLaws.{w, v, u₁, u} D) {l l' : List (Fin q)}
    {κ : pairsRun D (loopsOf l) ≅ pairsRun D (loopsOf l')} (hκ : PairSwap D l l' κ) :
    ∀ {L : List PUnit.{u + 1}} (cs : NestColouring q L)
      {x : Aut (Forest.openForest D.mul D.unit q (endsColouring (loopsOf l) cs))},
      x ∈ segments D (endsColouring (loopsOf l) cs) →
      ∃ x' ∈ segments D (endsColouring (loopsOf l') cs),
        (endsHom D (loopsOf l) cs x).hom ≫ tailCell cs (κ.hom ▷ Forest.dropAll D.counit q) =
          tailCell cs (κ.hom ▷ Forest.dropAll D.counit q) ≫
            (endsHom D (loopsOf l') cs x').hom := by
  induction hκ with
  | head c d l =>
    intro L cs x hx
    obtain ⟨x', hx', e⟩ := exists_segments_reorder h he c c d d (loopsOf l) cs hx
    exact ⟨x', hx', e⟩
  | @cons y l l' κ hκ ih =>
    intro L cs x hx
    obtain ⟨x', hx', e⟩ := ih (L := PUnit.unit :: PUnit.unit :: L) (y, y, cs) hx
    refine ⟨x', hx', ?_⟩
    change (endsHom D ((y, y) :: loopsOf l) cs x).hom ≫
        tailCell cs (ps := (y, y) :: loopsOf l) (ps' := (y, y) :: loopsOf l')
          ((whiskerLeftIso (Forest.pairAct D.mul (D.unit ≫ D.comul) y y) κ).hom ▷
            Forest.dropAll D.counit q) =
      tailCell cs (ps := (y, y) :: loopsOf l) (ps' := (y, y) :: loopsOf l')
          ((whiskerLeftIso (Forest.pairAct D.mul (D.unit ≫ D.comul) y y) κ).hom ▷
            Forest.dropAll D.counit q) ≫ (endsHom D ((y, y) :: loopsOf l') cs x').hom
    have hn := stateCell_pair_natural (y, y) cs κ
    rw [endsHom_pair, endsHom_pair]
    have key : ∀ {C : Type v} [Category.{w} C] {A A' B B' : C} (S : A ≅ B) (S' : A' ≅ B')
        {k : A ⟶ A'} {t : B ⟶ B'} {u : A ⟶ A} {u' : A' ⟶ A'},
        S.hom ≫ t = k ≫ S'.hom → u ≫ k = k ≫ u' →
        (S.inv ≫ u ≫ S.hom) ≫ t = t ≫ S'.inv ≫ u' ≫ S'.hom := by
      intro C _ A A' B B' S S' k t u u' h₁ h₂
      have ht : t = S.inv ≫ k ≫ S'.hom := by rw [← h₁, Iso.inv_hom_id_assoc]
      simp [ht, reassoc_of% h₂]
    exact key _ _ hn ((Bicategory.whiskerLeft_comp _ _ _).symm.trans
      ((congrArg (layerValue D (.pair L) ◁ ·) e).trans (Bicategory.whiskerLeft_comp _ _ _)))

/-- Exchanges of neighbouring pairs of a state without letters carry twists of segments of its
ends to such twists. -/
theorem PairSwap.exists_segments_pairsCell (h : HasLayerLaws.{w, v, u₁, u} D)
    (he : HasEndsLaws.{w, v, u₁, u} D) {l l' : List (Fin q)}
    {κ : pairsRun D (loopsOf l) ≅ pairsRun D (loopsOf l')} (hκ : PairSwap D l l' κ)
    {x : Aut (Forest.openForest D.mul D.unit q
      (endsColouring (loopsOf l) (L := ([] : List PUnit.{u + 1})) PUnit.unit))}
    (hx : x ∈ segments D (endsColouring (loopsOf l) (L := ([] : List PUnit.{u + 1})) PUnit.unit)) :
    ∃ x' ∈ segments D (endsColouring (loopsOf l') (L := ([] : List PUnit.{u + 1})) PUnit.unit),
      (endsHom D (loopsOf l) PUnit.unit x).hom ≫ (pairsCell.{w, v, u₁, u} κ).hom =
        (pairsCell.{w, v, u₁, u} κ).hom ≫ (endsHom D (loopsOf l') PUnit.unit x').hom := by
  obtain ⟨x', hx', e⟩ := hκ.exists_segments h he (L := []) PUnit.unit hx
  exact ⟨x', hx', e⟩

end BordismPresentation.Push
