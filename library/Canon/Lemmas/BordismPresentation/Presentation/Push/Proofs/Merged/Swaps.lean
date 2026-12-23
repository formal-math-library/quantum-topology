/-
Neighbouring pairs of different colours exchanged in a merged state.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CapPass
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Merged
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Merged.PairCubes
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.PairExchange

/-!
# Exchanged pairs of a merged state

Neighbouring pairs of single colours change places by the passage of one by the other.  Past the
pairs of the newest colour the passage of two older pairs is natural, and the cap of the newest
colour carries it to their passage.  So such exchanges do nothing to the value of a merged state,
given that pairs are natural maps of colours and that two passages of distinct colours cancel.

## Main definitions

* `Push.swapRun`: two neighbouring pairs change places.
* `Push.Swaps`: the exchanges of neighbouring pairs of different colours.

## Main results

* `Push.isCompatible_capPairs_swapRun`, `Push.passLoops_natural`, `Push.componentState_natural`.
* `Push.Swaps.mergedIso_eq`: exchanges do nothing to the value of a merged state.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N) {q : ℕ}

/-- Two neighbouring pairs of single colours change places. -/
def swapRun (c d : Fin q) (ps : List (Fin q × Fin q)) :
    pairsRun D ((c, c) :: (d, d) :: ps) ≅ pairsRun D ((d, d) :: (c, c) :: ps) :=
  reorderRun D c c d d ps

/-- The exchanges of two neighbouring pairs of different colours in a list of colours. -/
inductive Swaps : ∀ l l' : List (Fin q), (pairsRun D (loopsOf l) ≅ pairsRun D (loopsOf l')) → Prop
  /-- The two newest change places. -/
  | head {c d : Fin q} (h : c ≠ d) (l : List (Fin q)) :
      Swaps (c :: d :: l) (d :: c :: l) (swapRun D c d (loopsOf l))
  /-- A further pair in front. -/
  | cons (x : Fin q) {l l' : List (Fin q)} {κ : pairsRun D (loopsOf l) ≅ pairsRun D (loopsOf l')} :
      Swaps l l' κ → Swaps (x :: l) (x :: l') (whiskerLeftIso _ κ)

/-- The pairs of older colours in a list. -/
abbrev olderLoops (l : List (Fin q)) : List (Fin (q + 1) × Fin (q + 1)) :=
  (loopsOf l).map fun x => (x.1.succ, x.2.succ)

variable {D}

/-- The cap of a newest colour carries the passage of two older pairs to their passage. -/
theorem isCompatible_capPair_pass (a b c d : Fin q) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (pairPass D (Effect.colour.carries D a) (Effect.colour.carries D b))
        (pairPass D (Effect.colour.carries D c) (Effect.colour.carries D d)))
      (BicatSquare.paste (pairPass D (Effect.colour.carries D c) (Effect.colour.carries D d))
        (pairPass D (Effect.colour.carries D a) (Effect.colour.carries D b)))
      ((ColourMap.pair D a.succ b.succ).pairNat c.succ d.succ)
      ((ColourMap.pair D a b).pairNat c d) := by
  have hp : ∀ x y : Fin q, BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 D.obj))
        (Effect.colour.carries D y)) (Effect.colour.carries D x))
      (BicatSquare.paste (Effect.colour.carries D x).shift (Effect.colour.carries D y))
      (Forest.pass D.mul D.assoc D.braid (q + 1) x.succ y.succ)
      (Forest.pass D.mul D.assoc D.braid q x y) := by
    intro x y
    have h := Forest.isCompatible_capPass D.counit (Forest.pass D.mul D.assoc D.braid q x y)
    rwa [← Forest.pass_succ_succ D.mul D.braid D.assoc q x y] at h
  have hx : ∀ x : Fin q, _ := fun x => Forest.isCompatible_pairCarriesOf (m := D.mul) (q := q + 1)
    (q' := q) (x := x.succ) (c := a.succ) (d := b.succ) (x' := x) (c' := a) (d' := b)
    (D.unit ≫ D.comul) (H := Forest.capHead D.counit (Forest.slots D.obj q))
    (ex := Effect.colour.carries D x) (ec := Effect.colour.carries D a)
    (ed := Effect.colour.carries D b) (hp x a) (hp x b)
  exact isCompatible_pairPass (by rw [pairPass_eq]; exact hx c) (by rw [pairPass_eq]; exact hx d)

/-- **The cap of a newest colour carries exchanged pairs of older colours to exchanged pairs.** -/
theorem isCompatible_capPairs_swapRun (c d : Fin q) (l : List (Fin q)) :
    BicatSquare.IsCompatible (capPairs D (loopsOf (c :: d :: l)))
      (capPairs D (loopsOf (d :: c :: l)))
      (swapRun D c.succ d.succ (olderLoops l)) (swapRun D c d (loopsOf l)) :=
  (BicatSquare.isCompatible_paste_assoc _ _ _).symm.trans
    (((isCompatible_capPair_pass c c d d).pasteRight _).trans
      (BicatSquare.isCompatible_paste_assoc _ _ _))

section Cells

variable {B : Type*} [Bicategory B] {a : B}

/-- A regrouping, behind a further pair of the newest colour. -/
theorem newest_cons_eq {P L L' Z Z' S S' : a ⟶ a} {σ : L ≅ Z ≫ S} {σ' : L' ≅ Z' ≫ S'}
    {κ : L ≅ L'} {κ' : S ≅ S'} {z : Z ≅ Z'}
    (h : κ ≪≫ σ' = σ ≪≫ whiskerLeftIso _ κ' ≪≫ whiskerRightIso z _) :
    whiskerLeftIso P κ ≪≫ (whiskerLeftIso P σ' ≪≫ (α_ P Z' S').symm) =
      (whiskerLeftIso P σ ≪≫ (α_ P Z S).symm) ≪≫ whiskerLeftIso _ κ' ≪≫
        whiskerRightIso (whiskerLeftIso P z) _ := by
  have h' := congrArg (fun i => P ◁ Iso.hom i) h
  ext
  simp at h' ⊢
  simp [reassoc_of% h']

/-- A regrouping, behind a further pair which passes. -/
theorem older_cons_eq {P Q L L' Z S S' : a ⟶ a} {σ : L ≅ Z ≫ S} {σ' : L' ≅ Z ≫ S'}
    {κ : L ≅ L'} {κ' : S ≅ S'} (pl : P ≫ Z ≅ Z ≫ Q)
    (h : κ ≪≫ σ' = σ ≪≫ whiskerLeftIso _ κ') :
    whiskerLeftIso P κ ≪≫
        (whiskerLeftIso P σ' ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso pl _ ≪≫ α_ Z Q S') =
      (whiskerLeftIso P σ ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso pl _ ≪≫ α_ Z Q S) ≪≫
        whiskerLeftIso _ (whiskerLeftIso Q κ') := by
  have h' := congrArg (fun i => P ◁ Iso.hom i) h
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeft_comp] at h' ⊢
  rw [reassoc_of% h']
  calc
    _ = 𝟙 _ ⊗≫ P ◁ σ.hom ⊗≫ ((P ≫ Z) ◁ κ'.hom ≫ pl.hom ▷ S') ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- A pair which passes a newest one in front of a regrouping. -/
theorem older_newest_eq {P P₀ L Z S : a ⟶ a} (R : P ≫ P₀ ≅ P₀ ≫ P) (pl : P ≫ Z ≅ Z ≫ P)
    (σ : L ≅ Z ≫ S) :
    ((α_ P P₀ L).symm ≪≫ whiskerRightIso R L ≪≫ α_ _ _ _) ≪≫
        (whiskerLeftIso P₀ (whiskerLeftIso P σ ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso pl _ ≪≫
          α_ _ _ _) ≪≫ (α_ P₀ Z (P ≫ S)).symm) =
      whiskerLeftIso P (whiskerLeftIso P₀ σ ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso ((α_ _ _ _).symm ≪≫ whiskerRightIso R Z ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso P₀ pl ≪≫ (α_ _ _ _).symm) _ ≪≫ α_ (P₀ ≫ Z) P S := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ (R.hom ▷ L ≫ (P₀ ≫ P) ◁ σ.hom) ⊗≫ P₀ ◁ pl.hom ▷ S ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- Two pairs which pass in front of a regrouping. -/
theorem older_older_eq {P Q L Z S : a ⟶ a} (R : P ≫ Q ≅ Q ≫ P) (pl : P ≫ Z ≅ Z ≫ P)
    (ql : Q ≫ Z ≅ Z ≫ Q) (σ : L ≅ Z ≫ S)
    (h : BicatSquare.IsCompatible
      (BicatSquare.paste (R : BicatSquare Q Q P P) (pl : BicatSquare Z Z P P))
      (BicatSquare.paste (pl : BicatSquare Z Z P P) (R : BicatSquare Q Q P P)) ql ql) :
    ((α_ P Q L).symm ≪≫ whiskerRightIso R L ≪≫ α_ _ _ _) ≪≫
        (whiskerLeftIso Q (whiskerLeftIso P σ ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso pl _ ≪≫
          α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso ql _ ≪≫ α_ Z Q (P ≫ S)) =
      (whiskerLeftIso P (whiskerLeftIso Q σ ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso ql _ ≪≫
          α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso pl _ ≪≫ α_ Z P (Q ≫ S)) ≪≫
        whiskerLeftIso Z ((α_ P Q S).symm ≪≫ whiskerRightIso R S ≪≫ α_ _ _ _) := by
  simp only [BicatSquare.IsCompatible] at h
  ext
  dsimp [whiskerLeftIso, whiskerRightIso] at h ⊢
  calc
    _ = 𝟙 _ ⊗≫ (R.hom ▷ L ≫ (Q ≫ P) ◁ σ.hom) ⊗≫ Q ◁ pl.hom ▷ S ⊗≫ ql.hom ▷ P ▷ S ⊗≫
          𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (P ≫ Q) ◁ σ.hom ⊗≫
          (((α_ P Q Z).inv ≫ R.hom ▷ Z ≫ (α_ Q P Z).hom ≫ Q ◁ pl.hom ≫ (α_ Q Z P).inv) ≫
            ql.hom ▷ P) ▷ S ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by rw [← h]; bicategory

end Cells

variable (hnat : ∀ {k : ℕ} (x : Fin k), (ColourMap.pair D x x).IsNatural D.assoc D.leftUnit)
include hnat

/-- **Two older pairs pass the pairs of the newest colour in either order.** -/
theorem passLoops_natural (c d : Fin q) : ∀ g : ℕ,
    BicatSquare.IsCompatible
      (BicatSquare.paste ((ColourMap.pair D c.succ c.succ).pairNat d.succ d.succ :
          BicatSquare (Forest.pairAct D.mul (D.unit ≫ D.comul) d.succ d.succ)
            (Forest.pairAct D.mul (D.unit ≫ D.comul) d.succ d.succ) _ _)
        (passLoops D c.succ g : BicatSquare (pairsRun D (loops q g)) (pairsRun D (loops q g)) _ _))
      (BicatSquare.paste
        (passLoops D c.succ g : BicatSquare (pairsRun D (loops q g)) (pairsRun D (loops q g)) _ _)
        ((ColourMap.pair D c.succ c.succ).pairNat d.succ d.succ :
          BicatSquare (Forest.pairAct D.mul (D.unit ≫ D.comul) d.succ d.succ)
            (Forest.pairAct D.mul (D.unit ≫ D.comul) d.succ d.succ) _ _))
      (passLoops D d.succ g) (passLoops D d.succ g)
  | 0 => by
    simp only [BicatSquare.IsCompatible]
    generalize (ColourMap.pair D c.succ c.succ).pairNat d.succ d.succ = R
    dsimp [passLoops, loops, pairsRun, ColourMap.pair, whiskerLeftIso, whiskerRightIso]
    bicategory
  | g + 1 => by
    have cube := ColourMap.isCompatible_pairNat (ColourMap.pair D c.succ c.succ) (hnat c.succ)
      d.succ d.succ 0 0 (fun e => e) (fun e => e) (fun e => e) (fun e => e)
    exact (BicatSquare.isCompatible_paste_assoc _ _ _).symm.trans
      ((cube.pasteRight _).trans ((BicatSquare.isCompatible_paste_assoc _ _ _).trans
        (((passLoops_natural c d g).pasteLeft _).trans
          (BicatSquare.isCompatible_paste_assoc _ _ _).symm)))

variable (hinv : ∀ {k : ℕ} (c d : Fin k), c ≠ d →
  (ColourMap.pair D c c).pairNat d d ≪≫ (ColourMap.pair D d d).pairNat c c = Iso.refl _)
include hinv

/-- **An exchange of pairs, regrouped by the newest colour, is nothing or an exchange of older
pairs**, which the cap of the newest colour carries to an exchange. -/
theorem Swaps.split {l l' : List (Fin (q + 1))}
    {κ : pairsRun D (loopsOf l) ≅ pairsRun D (loopsOf l')} (hκ : Swaps D l l' κ) :
    ∃ (hn : newestCount l = newestCount l')
      (κ₀ : pairsRun D (loopsOf (olders l)) ≅ pairsRun D (loopsOf (olders l')))
      (κ' : pairsRun D (olderLoops (olders l)) ≅ pairsRun D (olderLoops (olders l'))),
      ((∃ e : olders l = olders l',
          κ₀ = eqToIso (congrArg (fun o => pairsRun D (loopsOf o)) e)) ∨
        Swaps D (olders l) (olders l') κ₀) ∧
      BicatSquare.IsCompatible (capPairs D (loopsOf (olders l)))
        (capPairs D (loopsOf (olders l'))) κ' κ₀ ∧
      κ ≪≫ splitLoops D l' = splitLoops D l ≪≫ whiskerLeftIso _ κ' ≪≫
        whiskerRightIso (eqToIso (congrArg (fun n => pairsRun D (loops q n)) hn)) _ := by
  have trivial_rest : ∀ {B : Type u₁} [Bicategory.{w, v} B] {a : B} {X Z S : a ⟶ a}
      (y : X ≅ Z ≫ S) (κ' : S ≅ S) (e : Z = Z), κ' = Iso.refl S →
        y ≪≫ whiskerLeftIso Z κ' ≪≫ whiskerRightIso (eqToIso e) S = y := by
    rintro B _ a X Z S y κ' e rfl
    ext
    simp
  have older_rest : ∀ {B : Type u₁} [Bicategory.{w, v} B] {a : B} {X Z S S' : a ⟶ a}
      (y : X ≅ Z ≫ S) (κ' : S ≅ S') (e : Z = Z),
        y ≪≫ whiskerLeftIso Z κ' ≪≫ whiskerRightIso (eqToIso e) S' = y ≪≫ whiskerLeftIso Z κ' := by
    intro B _ a X Z S S' y κ' e
    ext
    simp
  induction hκ with
  | @head c d h l =>
    induction c using Fin.cases with
    | zero =>
      induction d using Fin.cases with
      | zero => exact absurd rfl h
      | succ d =>
        refine ⟨rfl, Iso.refl _, Iso.refl _, .inl ⟨rfl, rfl⟩, BicatSquare.isCompatible_refl _, ?_⟩
        have e := older_newest_eq ((ColourMap.pair D d.succ d.succ).pairNat 0 0)
          (passLoops D d.succ (newestCount l)) (splitLoops D l)
        have key : ∀ {B : Type u₁} [Bicategory.{w, v} B] {a : B} {P Q L Z S : a ⟶ a}
            {R : P ≫ Q ≅ Q ≫ P} {R' : Q ≫ P ≅ P ≫ Q} {x : Q ≫ P ≫ L ≅ Z ≫ S}
            {y : P ≫ Q ≫ L ≅ Z ≫ S},
            R ≪≫ R' = Iso.refl _ →
            ((α_ Q P L).symm ≪≫ whiskerRightIso R' L ≪≫ α_ _ _ _) ≪≫ y = x →
            ((α_ P Q L).symm ≪≫ whiskerRightIso R L ≪≫ α_ _ _ _) ≪≫ x =
              y ≪≫ whiskerLeftIso Z (Iso.refl S) ≪≫ whiskerRightIso (Iso.refl Z) S := by
          intro B _ a P Q L Z S R R' x y hR hx
          subst hx
          ext
          have h' := congrArg (fun i => Iso.hom i ▷ L) hR
          simp at h' ⊢
          simp [reassoc_of% h']
        exact key (hinv 0 d.succ h) e
    | succ c =>
      induction d using Fin.cases with
      | zero =>
        refine ⟨rfl, Iso.refl _, Iso.refl _, .inl ⟨rfl, rfl⟩, BicatSquare.isCompatible_refl _, ?_⟩
        refine (older_newest_eq ((ColourMap.pair D c.succ c.succ).pairNat 0 0)
          (passLoops D c.succ (newestCount l)) (splitLoops D l)).trans ?_
        exact (trivial_rest _ _ _ rfl).symm
      | succ d =>
        have hcd : c ≠ d := fun e => h (congrArg Fin.succ e)
        refine ⟨rfl, swapRun D c d _, swapRun D c.succ d.succ _, .inr (.head hcd (olders l)),
          isCompatible_capPairs_swapRun c d (olders l), ?_⟩
        refine (older_older_eq _ (passLoops D c.succ (newestCount l))
          (passLoops D d.succ (newestCount l)) (splitLoops D l)
          (passLoops_natural hnat c d _)).trans ?_
        exact (older_rest _ _ _).symm
  | @cons x l l' κ hκ ih =>
    obtain ⟨hn, κ₀, κ', hκ₀, hcap, e⟩ := ih
    induction x using Fin.cases with
    | zero =>
      refine ⟨congrArg (· + 1) hn, κ₀, κ', hκ₀, hcap, ?_⟩
      refine (newest_cons_eq e).trans ?_
      have w : ∀ {n n' : ℕ} (hn : n = n'),
          whiskerLeftIso (Forest.pairAct D.mul (D.unit ≫ D.comul) 0 0)
              (eqToIso (congrArg (fun n => pairsRun D (loops q n)) hn)) =
            eqToIso (congrArg (fun n => Forest.pairAct D.mul (D.unit ≫ D.comul) 0 0 ≫
              pairsRun D (loops q n)) hn) := by
        rintro n n' rfl
        ext
        simp
      rw [w hn]
      rfl
    | succ x =>
      refine ⟨hn, whiskerLeftIso _ κ₀, whiskerLeftIso _ κ', ?_, hcap.pasteLeft _, ?_⟩
      · rcases hκ₀ with ⟨e', rfl⟩ | hs
        · refine .inl ⟨congrArg (x :: ·) e', ?_⟩
          have w : ∀ {o o' : List (Fin q)} (e' : o = o'),
              whiskerLeftIso (Forest.pairAct D.mul (D.unit ≫ D.comul) x x)
                  (eqToIso (congrArg (fun o => pairsRun D (loopsOf o)) e')) =
                eqToIso (congrArg (fun o => pairsRun D (loopsOf o))
                  (congrArg (x :: ·) e')) := by
            rintro o o' rfl
            ext
            exact Bicategory.whiskerLeft_id _ _
          exact w e'
        · exact .inr (hs.cons x)
      · have w : ∀ {n n' : ℕ} (hn : n = n')
            {L L' S S' : Forest.slots D.obj (q + 1) ⟶ Forest.slots D.obj (q + 1)}
            {σ : L ≅ pairsRun D (loops q n) ≫ S} {σ' : L' ≅ pairsRun D (loops q n') ≫ S'}
            {κ : L ≅ L'} {κ' : S ≅ S'},
            κ ≪≫ σ' = σ ≪≫ whiskerLeftIso _ κ' ≪≫
              whiskerRightIso (eqToIso (congrArg (fun n => pairsRun D (loops q n)) hn)) _ →
            whiskerLeftIso (Forest.pairAct D.mul (D.unit ≫ D.comul) x.succ x.succ) κ ≪≫
              (whiskerLeftIso _ σ' ≪≫ (α_ _ _ _).symm ≪≫
                whiskerRightIso (passLoops D x.succ n') _ ≪≫ α_ _ _ _) =
            (whiskerLeftIso _ σ ≪≫ (α_ _ _ _).symm ≪≫
                whiskerRightIso (passLoops D x.succ n) _ ≪≫ α_ _ _ _) ≪≫
              whiskerLeftIso _ (whiskerLeftIso _ κ') ≪≫
                whiskerRightIso (eqToIso (congrArg (fun n => pairsRun D (loops q n)) hn)) _ := by
          rintro n n' rfl L L' S S' σ σ' κ κ' he
          have t : ∀ {X Y : Forest.slots D.obj (q + 1) ⟶ Forest.slots D.obj (q + 1)}
              (i : X ≅ pairsRun D (loops q n) ≫ Y),
              i ≪≫ whiskerRightIso (eqToIso (congrArg (fun n => pairsRun D (loops q n))
                (rfl : n = n))) _ = i := fun i => by
            ext
            simp
          simp only [eqToIso_refl] at he t ⊢
          rw [older_cons_eq _ (he.trans (congrArg (σ ≪≫ ·) (t _)))]
          ext
          simp
        exact w hn e

omit hnat hinv in
/-- A cell between the pairs of two states with the same colours, on their values. -/
abbrev pairsCell {q : ℕ} {ps ps' : List (Fin q × Fin q)} (κ : pairsRun D ps ≅ pairsRun D ps') :
    (⟨q, PUnit.unit, ps⟩ : State.{u} []).value D ≅ (⟨q, PUnit.unit, ps'⟩ : State.{u} []).value D :=
  whiskerLeftIso _ (whiskerRightIso κ _)

variable (h : D.RigidityLaw)

omit hnat hinv in
/-- A component in front of the rest is natural in the pairs of the rest. -/
theorem componentState_natural {g g' : ℕ} (hg : g = g') {ps ps' : List (Fin q × Fin q)}
    {xs xs' : List (Fin (q + 1) × Fin (q + 1))}
    (σ : pairsRun D xs ≅ pairsRun D (loops q g) ≫ pairsRun D (ps.map fun x => (x.1.succ, x.2.succ)))
    (σ' : pairsRun D xs' ≅ pairsRun D (loops q g') ≫
      pairsRun D (ps'.map fun x => (x.1.succ, x.2.succ)))
    (κ : pairsRun D xs ≅ pairsRun D xs') (κ₀ : pairsRun D ps ≅ pairsRun D ps')
    (κ' : pairsRun D (ps.map fun x => (x.1.succ, x.2.succ)) ≅
      pairsRun D (ps'.map fun x => (x.1.succ, x.2.succ)))
    (hcap : BicatSquare.IsCompatible (capPairs D ps) (capPairs D ps') κ' κ₀)
    (e : κ ≪≫ σ' = σ ≪≫ whiskerLeftIso _ κ' ≪≫
      whiskerRightIso (eqToIso (congrArg (fun n => pairsRun D (loops q n)) hg)) _) :
    pairsCell.{w, v, u₁, u} κ ≪≫
      pairsCell (σ' ≪≫ (pairsRunAppend D _ _).symm) ≪≫
        componentState D h g' ⟨q, PUnit.unit, ps'⟩ =
    (pairsCell (σ ≪≫ (pairsRunAppend D _ _).symm) ≪≫
        componentState D h g ⟨q, PUnit.unit, ps⟩) ≪≫
      whiskerLeftIso _ (pairsCell κ₀) ≪≫
        whiskerRightIso (eqToIso (congrArg (MappingClass.surface D) hg)) _ := by
  subst hg
  have key : ∀ {B : Type u₁} [Bicategory.{w, v} B] {Q Q₁ U : B} {O₀ : U ⟶ Q} {Y : Q ⟶ Q₁}
      {S : U ⟶ U} {Z L L' P₁ P₁' : Q₁ ⟶ Q₁} {X : Q₁ ⟶ Q} {P P' : Q ⟶ Q}
      {d : Q ⟶ U} {M M' : Q₁ ⟶ Q₁} (σ : L ≅ Z ≫ P₁) (σ' : L' ≅ Z ≫ P₁') (κ : L ≅ L')
      (κ' : P₁ ≅ P₁') (κ₀ : P ≅ P') (c : X ≫ P ≅ P₁ ≫ X) (c' : X ≫ P' ≅ P₁' ≫ X)
      (ap : M ≅ Z ≫ P₁) (ap' : M' ≅ Z ≫ P₁') (scan : O₀ ≫ Y ≫ Z ≫ X ≅ S ≫ O₀),
      X ◁ κ₀.hom ≫ c'.hom = c.hom ≫ κ'.hom ▷ X → κ.hom ≫ σ'.hom = σ.hom ≫ Z ◁ κ'.hom →
      (O₀ ≫ Y) ◁ κ.hom ▷ (X ≫ d) ≫ (O₀ ≫ Y) ◁ (σ'.hom ≫ ap'.inv) ▷ (X ≫ d) ≫
        (α_ O₀ Y _).hom ≫ O₀ ◁ (Y ◁ (ap'.hom ▷ (X ≫ d) ≫ (α_ Z P₁' _).hom ≫
          Z ◁ ((α_ P₁' X d).inv ≫ c'.inv ▷ d ≫ (α_ X P' d).hom) ≫ (α_ Z X _).inv) ≫
          (α_ Y (Z ≫ X) _).inv) ≫ (α_ O₀ _ _).inv ≫ scan.hom ▷ (P' ≫ d) ≫ (α_ S O₀ _).hom =
      ((O₀ ≫ Y) ◁ (σ.hom ≫ ap.inv) ▷ (X ≫ d) ≫
        (α_ O₀ Y _).hom ≫ O₀ ◁ (Y ◁ (ap.hom ▷ (X ≫ d) ≫ (α_ Z P₁ _).hom ≫
          Z ◁ ((α_ P₁ X d).inv ≫ c.inv ▷ d ≫ (α_ X P d).hom) ≫ (α_ Z X _).inv) ≫
          (α_ Y (Z ≫ X) _).inv) ≫ (α_ O₀ _ _).inv ≫ scan.hom ▷ (P ≫ d) ≫ (α_ S O₀ _).hom) ≫
        S ◁ O₀ ◁ κ₀.hom ▷ d := by
    intro B _ Q Q₁ U O₀ Y S Z L L' P₁ P₁' X P P' d M M' σ σ' κ κ' κ₀ c c' ap ap' scan hc he
    have hc' : κ'.hom ▷ X ≫ c'.inv = c.inv ≫ X ◁ κ₀.hom := by
      rw [Iso.comp_inv_eq, Category.assoc, hc, Iso.inv_hom_id_assoc]
    calc
      _ = 𝟙 _ ⊗≫ O₀ ◁ Y ◁ (κ.hom ≫ σ'.hom) ▷ (X ≫ d) ⊗≫
            O₀ ◁ Y ◁ (ap'.inv ≫ ap'.hom) ▷ (X ≫ d) ⊗≫ O₀ ◁ Y ◁ Z ◁ c'.inv ▷ d ⊗≫
            scan.hom ▷ (P' ≫ d) ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ O₀ ◁ Y ◁ σ.hom ▷ (X ≫ d) ⊗≫
            O₀ ◁ Y ◁ Z ◁ (κ'.hom ▷ X ≫ c'.inv) ▷ d ⊗≫
            scan.hom ▷ (P' ≫ d) ⊗≫ 𝟙 _ := by
        rw [he, Iso.inv_hom_id]; bicategory
      _ = 𝟙 _ ⊗≫ O₀ ◁ Y ◁ σ.hom ▷ (X ≫ d) ⊗≫ O₀ ◁ Y ◁ Z ◁ c.inv ▷ d ⊗≫
            ((O₀ ≫ Y ≫ Z ≫ X) ◁ κ₀.hom ▷ d ≫ scan.hom ▷ (P' ≫ d)) ⊗≫ 𝟙 _ := by
        rw [hc']; bicategory
      _ = 𝟙 _ ⊗≫ O₀ ◁ Y ◁ σ.hom ▷ (X ≫ d) ⊗≫
            O₀ ◁ Y ◁ (ap.inv ≫ ap.hom) ▷ (X ≫ d) ⊗≫ O₀ ◁ Y ◁ Z ◁ c.inv ▷ d ⊗≫
            scan.hom ▷ (P ≫ d) ⊗≫ (S ≫ O₀) ◁ κ₀.hom ▷ d ⊗≫ 𝟙 _ := by
        rw [whisker_exchange, Iso.inv_hom_id]; bicategory
      _ = _ := by bicategory
  have he : κ.hom ≫ σ'.hom = σ.hom ≫ _ ◁ κ'.hom := by
    have e' := congrArg Iso.hom e
    simpa using e'
  ext
  simp only [componentState, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
    eqToIso_refl, Iso.refl_hom, id_whiskerRight, Category.comp_id]
  exact key σ σ' κ κ' κ₀ (capPairs D ps) (capPairs D ps') (pairsRunAppend D _ _)
    (pairsRunAppend D _ _) (componentScan D h q g) hcap he

/-- **An exchange of pairs does nothing to the value of a merged state.** -/
theorem Swaps.mergedIso_eq : ∀ {k : ℕ} {l l' : List (Fin k)}
    {κ : pairsRun D (loopsOf l) ≅ pairsRun D (loopsOf l')}, Swaps D l l' κ →
    ∃ e : handleCounts k l = handleCounts k l',
      (pairsCell.{w, v, u₁, u} κ).hom ≫ (mergedIso D h k l').hom =
        (mergedIso D h k l).hom ≫ eqToHom (congrArg (StandardHandle.closed D) e)
  | 0, l, _, _, hκ => by
    cases hκ with
    | @head c => exact c.elim0
    | cons x => exact x.elim0
  | k + 1, l, l', κ, hκ => by
    obtain ⟨hn, κ₀, κ', hκ₀, hcap, e⟩ := hκ.split hnat hinv
    have ih : ∃ e : handleCounts k (olders l) = handleCounts k (olders l'),
        (pairsCell.{w, v, u₁, u} κ₀).hom ≫ (mergedIso D h k (olders l')).hom =
          (mergedIso D h k (olders l)).hom ≫ eqToHom (congrArg (StandardHandle.closed D) e) := by
      rcases hκ₀ with ⟨e', rfl⟩ | hs
      · refine ⟨congrArg _ e', ?_⟩
        clear hcap
        generalize olders l = o, olders l' = o' at e'
        subst e'
        simp [pairsCell]
        exact Category.id_comp _
      · exact Swaps.mergedIso_eq hs
    obtain ⟨he, ih⟩ := ih
    refine ⟨congrArg₂ List.cons hn he, ?_⟩
    have key := componentState_natural h hn (splitLoops D l) (splitLoops D l') κ κ₀ κ' hcap e
    have glue : ∀ {n n' : ℕ} (hn : n = n') {cs cs' : List ℕ} (he : cs = cs')
        {A A' B B' : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit}
        {X X' : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit}
        (ρ : A ⟶ A') (S : A ≅ B) (S' : A' ≅ B') (C : B ≅ MappingClass.surface D n ≫ X)
        (C' : B' ≅ MappingClass.surface D n' ≫ X') (κ₀ : X ≅ X')
        (M : X ≅ StandardHandle.closed D cs) (M' : X' ≅ StandardHandle.closed D cs'),
        ρ ≫ (S' ≪≫ C').hom = (S ≪≫ C).hom ≫ MappingClass.surface D n ◁ κ₀.hom ≫
          (eqToIso (congrArg (MappingClass.surface D) hn)).hom ▷ X' →
        κ₀.hom ≫ M'.hom = M.hom ≫ eqToHom (congrArg (StandardHandle.closed D) he) →
        ρ ≫ (S' ≪≫ C' ≪≫ whiskerLeftIso (MappingClass.surface D n') M').hom =
          (S ≪≫ C ≪≫ whiskerLeftIso (MappingClass.surface D n) M).hom ≫
            eqToHom (congrArg (StandardHandle.closed D) (congrArg₂ List.cons hn he)) := by
      rintro n n' rfl cs cs' rfl A A' B B' X X' ρ S S' C C' κ₀ M M' e₁ e₂
      simp only [eqToIso_refl, Iso.refl_hom, id_whiskerRight, Category.comp_id,
        eqToHom_refl] at e₁ e₂ ⊢
      simp only [Iso.trans_hom, whiskerLeftIso_hom, Category.assoc] at e₁ ⊢
      rw [reassoc_of% e₁, ← Bicategory.whiskerLeft_comp, e₂]
      exact congrArg (S.hom ≫ C.hom ≫ ·) (Category.comp_id _).symm
    exact glue hn he _ (splitState D l) (splitState D l') _ _ (pairsCell κ₀) _ _
      (congrArg Iso.hom key) ih

end BordismPresentation.Push
