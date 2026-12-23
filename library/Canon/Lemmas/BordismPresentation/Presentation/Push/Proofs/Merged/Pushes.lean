/-
Pushes of merged states along moves of colours, under exchanges of the pairs.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Merged.Carried
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Steps.Pairless

/-!
# Pushes of merged states under exchanges

A move of colours without pairs carries those of a merged state by a comparison of dropped
colours.  Its push commutes with the exchanges of pairs which it carries, so whether it is a
merged cell depends only on the numbers of pairs of the colours.

## Main definitions

* `Push.ColourMap.pushAlong`: a push along a passage of pairs.
* `Push.IsMergedPush`: a move whose push of pairs of single colours is a merged cell.

## Main results

* `Push.TailMove.eq_ofDrop`, `Push.IsMergedPush.iff_of_perm`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

section Cells

variable {B : Type*} [Bicategory B] {Z x y I : B}

/-- Pushes along passages of pairs commute with the cells which these carry. -/
theorem pushAlong_natural_aux {O : Z ⟶ x} {O' : Z ⟶ y} {F : x ⟶ y} {P P' : x ⟶ x} {Q Q' : y ⟶ y}
    {e : x ⟶ I} {e' : y ⟶ I} (h : O ≫ F ≅ O') (δ : e ⟶ F ≫ e') (n : F ≫ Q ≅ P ≫ F)
    (n' : F ≫ Q' ≅ P' ≫ F) (κ : P ≅ P') (κ' : Q ≅ Q')
    (hn : BicatSquare.IsCompatible (n : BicatSquare P Q F F) (n' : BicatSquare P' Q' F F) κ κ') :
    (O ◁ (P ◁ δ ≫ (α_ _ _ _).inv ≫ n.inv ▷ e' ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫
        h.hom ▷ (Q ≫ e')) ≫ O' ◁ κ'.hom ▷ e' =
      O ◁ κ.hom ▷ e ≫ O ◁ (P' ◁ δ ≫ (α_ _ _ _).inv ≫ n'.inv ▷ e' ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ h.hom ▷ (Q' ≫ e') := by
  have hn' : n.inv ≫ F ◁ κ'.hom = κ.hom ▷ F ≫ n'.inv := by
    simp only [BicatSquare.IsCompatible] at hn
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, hn]
  calc
    _ = 𝟙 _ ⊗≫ O ◁ P ◁ δ ⊗≫ O ◁ n.inv ▷ e' ⊗≫
          (h.hom ▷ (Q ≫ e') ≫ O' ◁ κ'.hom ▷ e') ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ O ◁ P ◁ δ ⊗≫ O ◁ (n.inv ≫ F ◁ κ'.hom) ▷ e' ⊗≫ h.hom ▷ (Q' ≫ e') ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ O ◁ (P ◁ δ ≫ κ.hom ▷ (F ≫ e')) ⊗≫ O ◁ n'.inv ▷ e' ⊗≫ h.hom ▷ (Q' ≫ e') ⊗≫
          𝟙 _ := by
      rw [hn']; bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- A cell between units in front of two cells, forward. -/
theorem unit_passage_hom {F : x ⟶ y} {e : x ⟶ I} {e' : y ⟶ I}
    (d : 𝟙 x ≫ e ⟶ F ≫ 𝟙 y ≫ e') :
    d = 𝟙 x ◁ ((λ_ e).inv ≫ d ≫ F ◁ (λ_ e').hom) ≫ (α_ (𝟙 x) F e').inv ≫
      (ρ_ F ≪≫ (λ_ F).symm).inv ▷ e' ≫ (α_ F (𝟙 y) e').hom := by
  dsimp
  bicategory

/-- A cell between units in front of two cells, backward. -/
theorem unit_passage_inv {F : x ⟶ y} {e : x ⟶ I} {e' : y ⟶ I}
    (d : F ≫ 𝟙 y ≫ e' ⟶ 𝟙 x ≫ e) :
    d = (α_ F (𝟙 y) e').inv ≫ (ρ_ F ≪≫ (λ_ F).symm).hom ▷ e' ≫ (α_ (𝟙 x) F e').hom ≫
      𝟙 x ◁ (F ◁ (λ_ e').inv ≫ d ≫ (λ_ e).hom) := by
  dsimp
  bicategory

end Cells

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} {q r : ℕ}

/-- A state without letters pushed along a map of colours and a passage of pairs. -/
def ColourMap.pushAlong (F : ColourMap D q r)
    (h : Forest.addAll D.unit q ≫ F.hom ≅ Forest.addAll D.unit r)
    (δ : Forest.dropAll D.counit q ⟶ F.hom ≫ Forest.dropAll D.counit r)
    {ps : List (Fin q × Fin q)} {ps' : List (Fin r × Fin r)}
    (n : F.hom ≫ pairsRun D ps' ≅ pairsRun D ps ≫ F.hom) :
    (⟨q, PUnit.unit, ps⟩ : State.{u} []).value D ⟶ (⟨r, PUnit.unit, ps'⟩ : State.{u} []).value D :=
  Forest.addAll D.unit q ◁
      (pairsRun D ps ◁ δ ≫ (α_ _ _ _).inv ≫ n.inv ▷ _ ≫ (α_ _ _ _).hom) ≫
    (α_ _ _ _).inv ≫ h.hom ▷ tail D ps'

/-- Pushes along passages of pairs commute with the cells which these carry. -/
theorem ColourMap.pushAlong_natural (F : ColourMap D q r)
    (h : Forest.addAll D.unit q ≫ F.hom ≅ Forest.addAll D.unit r)
    (δ : Forest.dropAll D.counit q ⟶ F.hom ≫ Forest.dropAll D.counit r)
    {ps xs : List (Fin q × Fin q)} {ps' xs' : List (Fin r × Fin r)}
    (n : F.hom ≫ pairsRun D ps' ≅ pairsRun D ps ≫ F.hom)
    (n' : F.hom ≫ pairsRun D xs' ≅ pairsRun D xs ≫ F.hom)
    (κ : pairsRun D ps ≅ pairsRun D xs) (κ' : pairsRun D ps' ≅ pairsRun D xs')
    (hn : BicatSquare.IsCompatible (n : BicatSquare (pairsRun D ps) (pairsRun D ps') F.hom F.hom)
      (n' : BicatSquare (pairsRun D xs) (pairsRun D xs') F.hom F.hom) κ κ') :
    F.pushAlong h δ n ≫ (pairsCell.{w, v, u₁, u} κ').hom =
      (pairsCell.{w, v, u₁, u} κ).hom ≫ F.pushAlong h δ n' :=
  pushAlong_natural_aux h δ n n' κ κ' hn

/-- A move without pairs is given by a comparison of dropped colours. -/
theorem TailMove.eq_ofDrop (T : TailMove D q r) (hs : T.source = []) (ht : T.target = []) :
    ∃ δ δ', T = TailMove.ofDrop D T.map T.cups δ δ' [] := by
  obtain ⟨F, c, ps, ps', d, e⟩ := T
  obtain rfl : ps = [] := hs
  obtain rfl : ps' = [] := ht
  refine ⟨(λ_ _).inv ≫ d ≫ F.hom ◁ (λ_ _).hom, F.hom ◁ (λ_ _).inv ≫ e ≫ (λ_ _).hom, ?_⟩
  unfold TailMove.ofDrop
  congr 1
  exacts [unit_passage_hom d, unit_passage_inv e]

/-- An exchange of different colours is an exchange. -/
theorem Swaps.pairSwap {l l' : List (Fin q)}
    {κ : pairsRun D (loopsOf l) ≅ pairsRun D (loopsOf l')} (hκ : Swaps D l l' κ) :
    PairSwap D l l' κ := by
  induction hκ with
  | head _ l => exact .head _ _ l
  | cons x _ ih => exact ih.cons x

variable (D) in
/-- A move of colours without pairs pushes the pairs of single colours to a merged cell. -/
def IsMergedPush (h : D.RigidityLaw)
    (S₀ : ∀ hs hs' : List ℕ, (StandardHandle.closed D hs ⟶ StandardHandle.closed D hs') → Prop)
    (T : TailMove D q r) (l : List (Fin q)) : Prop :=
  IsMergedCell D h S₀ (⟨q, PUnit.unit, (T.withPairs (loopsOf l)).source⟩ : State.{u} [])
    ⟨r, PUnit.unit, (T.withPairs (loopsOf l)).target⟩
    ((T.withPairs (loopsOf l)).push (L := ([] : List PUnit.{u + 1})) PUnit.unit)

variable {h : D.RigidityLaw}
  {S₀ : ∀ hs hs' : List ℕ, (StandardHandle.closed D hs ⟶ StandardHandle.closed D hs') → Prop}
  {T : TailMove D q r}

/-- The push of a move without pairs is along the passage of pairs of single colours. -/
theorem isMergedPush_iff {δ : Forest.dropAll D.counit q ⟶ T.map.hom ≫ Forest.dropAll D.counit r}
    {δ' : T.map.hom ≫ Forest.dropAll D.counit r ⟶ Forest.dropAll D.counit q}
    (e : T = TailMove.ofDrop D T.map T.cups δ δ' []) (l : List (Fin q)) :
    IsMergedPush.{w, v, u₁, u} D h S₀ T l ↔
      IsMergedCell D h S₀ (⟨q, PUnit.unit, loopsOf l⟩ : State.{u} [])
        ⟨r, PUnit.unit, loopsOf (l.map T.map.toFun)⟩
        (T.map.pushAlong T.cups δ (T.map.loopsNat l)) := by
  let P : (Σ ps : List (Fin r × Fin r),
      T.map.hom ≫ pairsRun D ps ≅ pairsRun D (loopsOf l) ≫ T.map.hom) → Prop := fun z =>
    IsMergedCell D h S₀ (⟨q, PUnit.unit, loopsOf l⟩ : State.{u} []) ⟨r, PUnit.unit, z.1⟩
      (T.map.pushAlong T.cups δ z.2)
  refine Iff.trans ?_ (iff_of_eq (congrArg P (T.map.loopsNat_eq l)))
  unfold IsMergedPush
  conv_lhs => rw [e, TailMove.ofDrop_withPairs]
  rfl

/-- A cell carried into another by exchanges which are merged cells is merged with it. -/
theorem IsMergedCell.iff_of_conj {m m' n n' : State.{u} []} {k : m.value D ≅ n.value D}
    {i : m'.value D ≅ n'.value D} (hk : IsMergedCell D h S₀ m n k.hom)
    (hk' : IsMergedCell D h S₀ n m k.inv) (hi : IsMergedCell D h S₀ m' n' i.hom)
    (hi' : IsMergedCell D h S₀ n' m' i.inv) {z : m.value D ⟶ m'.value D}
    {z' : n.value D ⟶ n'.value D} (e : z ≫ i.hom = k.hom ≫ z') :
    IsMergedCell D h S₀ m m' z ↔ IsMergedCell D h S₀ n n' z' := by
  constructor
  · intro hz
    have hh := hk'.comp (hz.comp hi)
    rwa [e, Iso.inv_hom_id_assoc] at hh
  · intro hz
    have hh := hk.comp (hz.comp hi')
    rwa [← Category.assoc, ← e, Category.assoc, Iso.hom_inv_id, Category.comp_id] at hh

/-- An exchange of different colours is carried by a natural map of colours, merged both ways on
either side. -/
theorem Swaps.exists_merged {hR : D.IsRibbon} {F : ColourMap D q r}
    (hF : F.IsBraidNatural D.unit D.braid D.assoc D.leftUnit)
    (hnat : ∀ {k : ℕ} (x : Fin k), (ColourMap.pair D x x).IsNatural D.assoc D.leftUnit)
    (hinv : ∀ {k : ℕ} (c d : Fin k), c ≠ d →
      (ColourMap.pair D c c).pairNat d d ≪≫ (ColourMap.pair D d d).pairNat c c = Iso.refl _)
    (hsame : HasLoopSwapCells.{w, v, u₁, u} D hR h)
    {l l' : List (Fin q)} {κ : pairsRun D (loopsOf l) ≅ pairsRun D (loopsOf l')}
    (hκ : Swaps D l l' κ) :
    ∃ κ' : pairsRun D (loopsOf (l.map F.toFun)) ≅ pairsRun D (loopsOf (l'.map F.toFun)),
      BicatSquare.IsCompatible (F.loopsNat l : BicatSquare (pairsRun D (loopsOf l))
          (pairsRun D (loopsOf (l.map F.toFun))) F.hom F.hom)
        (F.loopsNat l' : BicatSquare (pairsRun D (loopsOf l'))
          (pairsRun D (loopsOf (l'.map F.toFun))) F.hom F.hom) κ κ' ∧
      (IsMergedCell D h (IsStandardCell D hR) _ _ (pairsCell.{w, v, u₁, u} κ).hom ∧
        IsMergedCell D h (IsStandardCell D hR) _ _ (pairsCell.{w, v, u₁, u} κ).inv) ∧
      IsMergedCell D h (IsStandardCell D hR) _ _ (pairsCell.{w, v, u₁, u} κ').hom ∧
        IsMergedCell D h (IsStandardCell D hR) _ _ (pairsCell.{w, v, u₁, u} κ').inv := by
  obtain ⟨κ', hc, hx⟩ := hκ.exists_carried hF hinv
  refine ⟨κ', hc, hκ.pairSwap.isMergedCell hR h hnat hinv hsame, ?_⟩
  rcases hx with hx | hx
  · exact hx.isMergedCell hR h hnat hinv hsame
  · exact (hx.isMergedCell hR h hnat hinv hsame).symm

/-- **Whether the push of a merged state is a merged cell depends only on how often each colour
occurs**, once exchanges of different colours cancel and those within a component are
composites of standard cells. -/
theorem IsMergedPush.iff_of_perm {hR : D.IsRibbon}
    (hnat : ∀ {k : ℕ} (x : Fin k), (ColourMap.pair D x x).IsNatural D.assoc D.leftUnit)
    (hinv : ∀ {k : ℕ} (c d : Fin k), c ≠ d →
      (ColourMap.pair D c c).pairNat d d ≪≫ (ColourMap.pair D d d).pairNat c c = Iso.refl _)
    (hsame : HasLoopSwapCells.{w, v, u₁, u} D hR h)
    (hs : T.source = []) (ht : T.target = [])
    (hT : T.map.IsBraidNatural D.unit D.braid D.assoc D.leftUnit)
    {l l' : List (Fin q)} (hl : l.Perm l') :
    IsMergedPush.{w, v, u₁, u} D h (IsStandardCell D hR) T l ↔
      IsMergedPush.{w, v, u₁, u} D h (IsStandardCell D hR) T l' := by
  obtain ⟨δ, δ', e⟩ := T.eq_ofDrop hs ht
  have hp := exists_swaps_of_perm (D := D) hl
  clear hl
  induction hp with
  | refl => exact Iff.rfl
  | tail _ hm ih =>
    obtain ⟨κ, hκ⟩ := hm
    obtain ⟨κ', hc, ⟨hk, hk'⟩, hi, hi'⟩ := hκ.exists_merged hT hnat hinv hsame
    refine ih.trans ?_
    rw [isMergedPush_iff e, isMergedPush_iff e]
    exact IsMergedCell.iff_of_conj hk hk' hi hi' (T.map.pushAlong_natural T.cups δ _ _ κ κ' hc)

end BordismPresentation.Push
