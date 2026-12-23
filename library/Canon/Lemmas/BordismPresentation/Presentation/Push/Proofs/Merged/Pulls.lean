/-
Pulls of merged states along moves of colours, under exchanges of the pairs.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Merged.Forward

/-!
# Pulls of merged states under exchanges

As for pushes, the pull of a move without pairs commutes with the exchanges of pairs which it
carries, so whether the pull to a merged state is a merged cell depends only on the numbers of
pairs of the colours.  For a join it is thus enough to look at bouquets.

## Main definitions

* `Push.ColourMap.pullAlong`: a pull along a passage of pairs.
* `Push.IsMergedPull`: a move whose pull of pairs of single colours is a merged cell.

## Main results

* `Push.IsMergedPull.iff_of_perm`, `Push.isMergedCell_pullAt_join`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

/-- Pulls along passages of pairs commute with the cells which these carry. -/
theorem pullAlong_natural_aux {B : Type*} [Bicategory B] {Z x y I : B} {O : Z ⟶ x} {O' : Z ⟶ y}
    {F : x ⟶ y} {P P' : x ⟶ x} {Q Q' : y ⟶ y} {e : x ⟶ I} {e' : y ⟶ I} (h : O ≫ F ≅ O')
    (δ : F ≫ e' ⟶ e) (n : F ≫ Q ≅ P ≫ F) (n' : F ≫ Q' ≅ P' ≫ F) (κ : P ≅ P') (κ' : Q ≅ Q')
    (hn : BicatSquare.IsCompatible (n : BicatSquare P Q F F) (n' : BicatSquare P' Q' F F) κ κ') :
    (h.inv ▷ (Q ≫ e') ≫ (α_ _ _ _).hom ≫ O ◁ ((α_ _ _ _).inv ≫ n.hom ▷ e' ≫ (α_ _ _ _).hom ≫
        P ◁ δ)) ≫ O ◁ κ.hom ▷ e =
      O' ◁ κ'.hom ▷ e' ≫ h.inv ▷ (Q' ≫ e') ≫ (α_ _ _ _).hom ≫
        O ◁ ((α_ _ _ _).inv ≫ n'.hom ▷ e' ≫ (α_ _ _ _).hom ≫ P' ◁ δ) := by
  simp only [BicatSquare.IsCompatible] at hn
  calc
    _ = 𝟙 _ ⊗≫ h.inv ▷ (Q ≫ e') ⊗≫ O ◁ n.hom ▷ e' ⊗≫ O ◁ (P ◁ δ ≫ κ.hom ▷ e) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ h.inv ▷ (Q ≫ e') ⊗≫ O ◁ (n.hom ≫ κ.hom ▷ F) ▷ e' ⊗≫ O ◁ P' ◁ δ ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (h.inv ▷ (Q ≫ e') ≫ (O ≫ F) ◁ κ'.hom ▷ e') ⊗≫ O ◁ n'.hom ▷ e' ⊗≫ O ◁ P' ◁ δ ⊗≫
          𝟙 _ := by
      rw [← hn]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} {q r : ℕ}

/-- A state without letters pulled along a map of colours and a passage of pairs. -/
def ColourMap.pullAlong (F : ColourMap D q r)
    (h : Forest.addAll D.unit q ≫ F.hom ≅ Forest.addAll D.unit r)
    (δ : F.hom ≫ Forest.dropAll D.counit r ⟶ Forest.dropAll D.counit q)
    {ps : List (Fin q × Fin q)} {ps' : List (Fin r × Fin r)}
    (n : F.hom ≫ pairsRun D ps' ≅ pairsRun D ps ≫ F.hom) :
    (⟨r, PUnit.unit, ps'⟩ : State.{u} []).value D ⟶ (⟨q, PUnit.unit, ps⟩ : State.{u} []).value D :=
  h.inv ▷ tail D ps' ≫ (α_ _ _ _).hom ≫ Forest.addAll D.unit q ◁
    ((α_ _ _ _).inv ≫ n.hom ▷ _ ≫ (α_ _ _ _).hom ≫ pairsRun D ps ◁ δ)

/-- Pulls along passages of pairs commute with the cells which these carry. -/
theorem ColourMap.pullAlong_natural (F : ColourMap D q r)
    (h : Forest.addAll D.unit q ≫ F.hom ≅ Forest.addAll D.unit r)
    (δ : F.hom ≫ Forest.dropAll D.counit r ⟶ Forest.dropAll D.counit q)
    {ps xs : List (Fin q × Fin q)} {ps' xs' : List (Fin r × Fin r)}
    (n : F.hom ≫ pairsRun D ps' ≅ pairsRun D ps ≫ F.hom)
    (n' : F.hom ≫ pairsRun D xs' ≅ pairsRun D xs ≫ F.hom)
    (κ : pairsRun D ps ≅ pairsRun D xs) (κ' : pairsRun D ps' ≅ pairsRun D xs')
    (hn : BicatSquare.IsCompatible (n : BicatSquare (pairsRun D ps) (pairsRun D ps') F.hom F.hom)
      (n' : BicatSquare (pairsRun D xs) (pairsRun D xs') F.hom F.hom) κ κ') :
    F.pullAlong h δ n ≫ (pairsCell.{w, v, u₁, u} κ).hom =
      (pairsCell.{w, v, u₁, u} κ').hom ≫ F.pullAlong h δ n' :=
  pullAlong_natural_aux h δ n n' κ κ' hn

variable (D) in
/-- A move of colours without pairs pulls the pairs of single colours by a merged cell. -/
def IsMergedPull (h : D.RigidityLaw)
    (S₀ : ∀ hs hs' : List ℕ, (StandardHandle.closed D hs ⟶ StandardHandle.closed D hs') → Prop)
    (T : TailMove D q r) (l : List (Fin q)) : Prop :=
  IsMergedCell D h S₀ (⟨r, PUnit.unit, (T.withPairs (loopsOf l)).target⟩ : State.{u} [])
    ⟨q, PUnit.unit, (T.withPairs (loopsOf l)).source⟩
    ((T.withPairs (loopsOf l)).pull (L := ([] : List PUnit.{u + 1})) PUnit.unit)

variable {h : D.RigidityLaw}
  {S₀ : ∀ hs hs' : List ℕ, (StandardHandle.closed D hs ⟶ StandardHandle.closed D hs') → Prop}
  {T : TailMove D q r}

/-- The pull of a move without pairs is along the passage of pairs of single colours. -/
theorem isMergedPull_iff {δ : Forest.dropAll D.counit q ⟶ T.map.hom ≫ Forest.dropAll D.counit r}
    {δ' : T.map.hom ≫ Forest.dropAll D.counit r ⟶ Forest.dropAll D.counit q}
    (e : T = TailMove.ofDrop D T.map T.cups δ δ' []) (l : List (Fin q)) :
    IsMergedPull.{w, v, u₁, u} D h S₀ T l ↔
      IsMergedCell D h S₀ (⟨r, PUnit.unit, loopsOf (l.map T.map.toFun)⟩ : State.{u} [])
        ⟨q, PUnit.unit, loopsOf l⟩
        (T.map.pullAlong T.cups δ' (T.map.loopsNat l)) := by
  let P : (Σ ps : List (Fin r × Fin r),
      T.map.hom ≫ pairsRun D ps ≅ pairsRun D (loopsOf l) ≫ T.map.hom) → Prop := fun z =>
    IsMergedCell D h S₀ (⟨r, PUnit.unit, z.1⟩ : State.{u} []) ⟨q, PUnit.unit, loopsOf l⟩
      (T.map.pullAlong T.cups δ' z.2)
  refine Iff.trans ?_ (iff_of_eq (congrArg P (T.map.loopsNat_eq l)))
  unfold IsMergedPull
  conv_lhs => rw [e, TailMove.ofDrop_withPairs]
  rfl

variable {hR : D.IsRibbon}

/-- **Whether the pull to a merged state is a merged cell depends only on how often each colour
occurs**, once exchanges of different colours cancel and those within a component are
composites of standard cells. -/
theorem IsMergedPull.iff_of_perm
    (hnat : ∀ {k : ℕ} (x : Fin k), (ColourMap.pair D x x).IsNatural D.assoc D.leftUnit)
    (hinv : ∀ {k : ℕ} (c d : Fin k), c ≠ d →
      (ColourMap.pair D c c).pairNat d d ≪≫ (ColourMap.pair D d d).pairNat c c = Iso.refl _)
    (hsame : HasLoopSwapCells.{w, v, u₁, u} D hR h)
    (hs : T.source = []) (ht : T.target = [])
    (hT : T.map.IsBraidNatural D.unit D.braid D.assoc D.leftUnit)
    {l l' : List (Fin q)} (hl : l.Perm l') :
    IsMergedPull.{w, v, u₁, u} D h (IsStandardCell D hR) T l ↔
      IsMergedPull.{w, v, u₁, u} D h (IsStandardCell D hR) T l' := by
  obtain ⟨δ, δ', e⟩ := T.eq_ofDrop hs ht
  have hp := exists_swaps_of_perm (D := D) hl
  clear hl
  induction hp with
  | refl => exact Iff.rfl
  | tail _ hm ih =>
    obtain ⟨κ, hκ⟩ := hm
    obtain ⟨κ', hc, ⟨hk, hk'⟩, hi, hi'⟩ := hκ.exists_merged hT hnat hinv hsame
    refine ih.trans ?_
    rw [isMergedPull_iff e, isMergedPull_iff e]
    exact IsMergedCell.iff_of_conj hi hi' hk hk' (T.map.pullAlong_natural T.cups δ' _ _ κ κ' hc)

/-- **A join pulls to each merged state by a merged cell**, once it does to bouquets. -/
theorem isMergedCell_pullAt_join
    (hnat : ∀ {k : ℕ} (x : Fin k), (ColourMap.pair D x x).IsNatural D.assoc D.leftUnit)
    (hinv : ∀ {k : ℕ} (c d : Fin k), c ≠ d →
      (ColourMap.pair D c c).pairNat d d ≪≫ (ColourMap.pair D d d).pairNat c c = Iso.refl _)
    (hsame : HasLoopSwapCells.{w, v, u₁, u} D hR h)
    (hj : ∀ q, (Forest.ColourMap.join D.assoc D.braid q).IsBraidNatural D.unit D.braid D.assoc
      D.leftUnit)
    (hjl : ∀ (a b : ℕ) (hs : List ℕ), IsMergedPull.{w, v, u₁, u} D h (IsStandardCell D hR)
      (.join D hs.length []) (bouquetColours (a :: b :: hs)))
    (q : ℕ) (ps : List (Fin (q + 2) × Fin (q + 2)))
    (hps : (⟨q + 2, PUnit.unit, ps⟩ : State.{u} []).IsMerged) :
    IsMergedCell D h (IsStandardCell D hR)
      (⟨q + 1, PUnit.unit, ps.map fun p => (Forest.joinFun q p.1, Forest.joinFun q p.2)⟩ :
        State.{u} [])
      ⟨q + 2, PUnit.unit, ps⟩ ((TailMove.join D q ps).pullAt rfl rfl) := by
  obtain ⟨l, hl⟩ := hps.exists_colours
  change List (Fin (q + 2)) at l
  obtain rfl : ps = loopsOf l := hl
  obtain ⟨hs, e, hp⟩ := exists_bouquet_perm _ l
  match hs, e with
  | a :: b :: hs, e =>
    obtain rfl : hs.length = q := Nat.succ.inj (Nat.succ.inj e)
    rw [Fin.cast_refl, List.map_id] at hp
    have hm := (IsMergedPull.iff_of_perm (T := TailMove.join D hs.length []) hnat hinv hsame rfl rfl
      (hj _) hp).2 (hjl a b hs)
    have ej : (TailMove.join D hs.length []).withPairs (loopsOf l) =
        TailMove.join D hs.length (loopsOf l) := TailMove.ofDrop_withPairs D _ _ _ _ _
    unfold IsMergedPull at hm
    rw [ej, ← TailMove.pullAt_rfl] at hm
    exact hm

end BordismPresentation.Push
