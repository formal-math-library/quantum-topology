/-
Lists of colours in which the two newest stand in front.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CapColour
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Merged.Carried
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.PairPasses
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Rows.Transpose.Loops

/-!
# Pairs of the two newest colours in front of the rest

The pairs of the second colour in front of those of the newest are split by passing the latter,
and transposed they are sorted.  The transposition keeps the older pairs, as two caps carry them
in either order.

## Main definitions

* `Push.runs`: pairs regrouped along an equality of lists.
* `Push.twoColours`: the second colour, the newest, then the older ones.
* `Push.splitTo`: the pairs of the newest colour put first, at given lists.
* `Push.olderSwap`: the transposition past older pairs.

## Main results

* `Push.splitTo_twoColours`, `Push.mergedIso_split`.
* `Push.isCompatible_loopsNat_twoColours`, `Push.isNatural_olderSwap`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)
open Canon.BicatSquare

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

section Cells

variable {B : Type*} [Bicategory B] {x : B} {P M M' L Z L₀ Z₀ Z' W W' : x ⟶ x}

/-- A further pair passing, behind pairs which have passed. -/
theorem splitBlock_cons (pl : P ≫ L ≅ L ≫ P) (σ : M ≫ L ≅ L ≫ M) {S : W ≅ L ≫ Z}
    (s : L₀ ≅ L ≫ Z₀) (u : W ≅ M ≫ L₀) (v : Z ≅ M ≫ Z₀)
    (hS : S = u ≪≫ (whiskerLeftIso M s ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso σ Z₀ ≪≫
      α_ _ _ _) ≪≫ whiskerLeftIso L v.symm) :
    whiskerLeftIso P S ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso pl Z ≪≫ α_ _ _ _ =
      (whiskerLeftIso P u ≪≫ (α_ _ _ _).symm) ≪≫
        (whiskerLeftIso (P ≫ M) s ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso
            (BicatSquare.comp (f := P) (f' := M) (g := P) (g' := M)
              (pl : BicatSquare L L P P) (σ : BicatSquare L L M M)) Z₀ ≪≫ α_ _ _ _) ≪≫
          whiskerLeftIso L (whiskerLeftIso P v ≪≫ (α_ _ _ _).symm).symm := by
  subst hS
  ext
  dsimp [BicatSquare.comp, whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ P ◁ u.hom ⊗≫ P ◁ M ◁ s.hom ⊗≫ P ◁ σ.hom ▷ Z₀ ⊗≫
          ((P ≫ L) ◁ v.inv ≫ pl.hom ▷ Z) ⊗≫ 𝟙 _ := by
      bicategory
    _ = _ := by
      rw [whisker_exchange]
      bicategory

/-- Nothing passed. -/
theorem splitBlock_nil (s : L₀ ≅ L ≫ Z₀) :
    s = (λ_ L₀).symm ≪≫ (whiskerLeftIso (𝟙 x) s ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (BicatSquare.idSides L) Z₀ ≪≫ α_ _ _ _) ≪≫
        whiskerLeftIso L (λ_ Z₀).symm.symm := by
  ext
  dsimp [BicatSquare.idSides, whiskerLeftIso, whiskerRightIso]
  bicategory

/-- The passage of pairs read before those which passed are regrouped. -/
theorem splitBlock_assoc (s : L₀ ≅ L ≫ Z₀) (u : W ≅ M ≫ L₀) (σ : M ≫ L ≅ L ≫ M)
    (v : Z ≅ M ≫ Z₀) :
    (u ≪≫ (whiskerLeftIso M s ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso σ Z₀ ≪≫ α_ _ _ _) ≪≫
        whiskerLeftIso L v.symm) ≪≫ whiskerLeftIso L v ≪≫ (α_ _ _ _).symm =
      (u ≪≫ whiskerLeftIso M s ≪≫ (α_ _ _ _).symm) ≪≫ whiskerRightIso σ Z₀ := by
  ext
  simp

end Cells

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} {q : ℕ}

/-- Pairs regrouped along an equality of lists. -/
def runs {ps xs ys : List (Fin q × Fin q)} (e : ps = xs ++ ys) :
    pairsRun D ps ≅ pairsRun D xs ≫ pairsRun D ys :=
  eqToIso (congrArg (pairsRun D) e) ≪≫ pairsRunAppend D xs ys

/-- A pair in front of pairs regrouped. -/
theorem runs_cons (x : Fin q × Fin q) {ps xs ys : List (Fin q × Fin q)} (e : ps = xs ++ ys)
    (e' : x :: ps = (x :: xs) ++ ys) :
    runs (D := D) e' = whiskerLeftIso _ (runs (D := D) e) ≪≫ (α_ _ _ _).symm := by
  subst e
  simp only [runs, eqToIso_refl, Iso.refl_trans]
  rfl

/-- A pair in front of equal lists. -/
theorem whiskerLeftIso_run (x : Fin q × Fin q) {ps ps' : List (Fin q × Fin q)} (e : ps = ps')
    (e' : x :: ps = x :: ps') :
    whiskerLeftIso (Forest.pairAct D.mul (D.unit ≫ D.comul) x.1 x.2)
        (eqToIso (congrArg (pairsRun D) e)) = eqToIso (congrArg (pairsRun D) e') := by
  subst e
  ext
  exact Bicategory.whiskerLeft_id _ _

/-- Regrouped pairs followed by an equality. -/
theorem runs_congr {ps xs ys ys' : List (Fin q × Fin q)} (e : ps = xs ++ ys) (h : ys = ys')
    (e' : ps = xs ++ ys') :
    runs (D := D) e ≪≫ whiskerLeftIso _ (eqToIso (congrArg (pairsRun D) h)) = runs e' := by
  subst h
  ext
  simp

/-- The colours of the two newest, the second first, in front of older ones. -/
abbrev twoColours (a b : ℕ) (l : List (Fin q)) : List (Fin (q + 2)) :=
  List.replicate b (Fin.succ 0) ++ (List.replicate a 0 ++ (l.map Fin.succ).map Fin.succ)

/-- Their counts. -/
theorem counts_twoColours (a : ℕ) (l : List (Fin q)) : ∀ b : ℕ,
    newestCount (twoColours a b l) = a ∧
      olders (twoColours a b l) = List.replicate b 0 ++ l.map Fin.succ
  | 0 => counts_sorted a _
  | b + 1 => ⟨(counts_twoColours a l b).1, congrArg (0 :: ·) (counts_twoColours a l b).2⟩

/-- Transposed they are sorted. -/
theorem map_twoColours (a b : ℕ) (l : List (Fin q)) :
    (twoColours a b l).map (Forest.ColourMap.transpose D.mul q).toFun =
      List.replicate b 0 ++ (List.replicate a 0 ++ l.map Fin.succ).map Fin.succ := by
  simp only [twoColours, List.map_append, List.map_replicate, List.map_map]
  rfl

variable (D) in
/-- The pairs of the newest colour put first, at given lists. -/
def splitTo (l : List (Fin (q + 1))) {g : ℕ} {ps : List (Fin q × Fin q)}
    (hn : newestCount l = g) (hp : loopsOf (olders l) = ps) :
    pairsRun D (loopsOf l) ≅
      pairsRun D (loops q g) ≫ pairsRun D (ps.map fun x => (x.1.succ, x.2.succ)) :=
  splitLoops D l ≪≫ eqToIso (by rw [hn, hp])

/-- An older pair in front. -/
theorem splitTo_older (c : Fin q) (l : List (Fin (q + 1))) {g : ℕ} {ps : List (Fin q × Fin q)}
    (hn : newestCount l = g) (hp : loopsOf (olders l) = ps)
    (hn' : newestCount (c.succ :: l) = g) (hp' : loopsOf (olders (c.succ :: l)) = (c, c) :: ps) :
    splitTo D (c.succ :: l) hn' hp' = whiskerLeftIso _ (splitTo D l hn hp) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (passLoops D c.succ g) _ ≪≫ α_ _ _ _ := by
  subst hn hp
  simp only [splitTo, eqToIso_refl, Iso.trans_refl]
  exact Iso.trans_refl _

/-- Sorted pairs are only regrouped. -/
theorem splitTo_sorted {l : List (Fin (q + 1))} {g : ℕ} {o : List (Fin q)}
    (hl : l = List.replicate g 0 ++ o.map Fin.succ) {ps : List (Fin q × Fin q)}
    (hn : newestCount l = g) (hp : loopsOf (olders l) = ps)
    (e : loopsOf l = loops q g ++ ps.map fun x => (x.1.succ, x.2.succ)) :
    splitTo D l hn hp = runs e := by
  subst hl
  have key : ∀ {n : ℕ} {zs : List (Fin q × Fin q)} (hn : n = g) (hp : zs = ps)
      {ks : List (Fin (q + 1) × Fin (q + 1))} (σ : pairsRun D ks ≅ pairsRun D (loops q n) ≫
        pairsRun D (zs.map fun x => (x.1.succ, x.2.succ)))
      (E : ks = loops q n ++ zs.map fun x => (x.1.succ, x.2.succ))
      (e : ks = loops q g ++ ps.map fun x => (x.1.succ, x.2.succ)),
      σ ≪≫ (pairsRunAppend D _ _).symm = eqToIso (congrArg (pairsRun D) E) →
        σ ≪≫ eqToIso (by rw [hn, hp]) = runs e := by
    rintro n zs rfl rfl ks σ E e h
    rw [runs, ← h]
    simp
  refine key hn hp _ ?_ e (splitLoops_sorted D g o ?_)
  all_goals (rw [(counts_sorted g o).1, (counts_sorted g o).2]; exact (loopsOf_sorted g o).symm)

variable (D) in
/-- The pairs of older colours, twice shifted. -/
abbrev thirds (l : List (Fin q)) : List (Fin (q + 2) × Fin (q + 2)) :=
  ((loopsOf l).map fun x => (x.1.succ, x.2.succ)).map fun x => (x.1.succ, x.2.succ)

/-- The pairs of the second colour in front are split by passing those of the newest. -/
theorem splitTo_seconds (a : ℕ) (l₀ : List (Fin (q + 2))) {ps : List (Fin (q + 1) × Fin (q + 1))}
    (hn : newestCount l₀ = a) (hp : loopsOf (olders l₀) = ps) : ∀ (b : ℕ)
    (hn' : newestCount (List.replicate b (Fin.succ 0) ++ l₀) = a)
    (hp' : loopsOf (olders (List.replicate b (Fin.succ 0) ++ l₀)) = loops q b ++ ps)
    (e : loopsOf (List.replicate b (Fin.succ 0) ++ l₀) = seconds q b ++ loopsOf l₀)
    (e' : (loops q b ++ ps).map (fun x => (x.1.succ, x.2.succ)) =
      seconds q b ++ ps.map fun x => (x.1.succ, x.2.succ)),
    splitTo D _ hn' hp' = runs e ≪≫
      (whiskerLeftIso _ (splitTo D l₀ hn hp) ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (secondsPass D q a b) _ ≪≫ α_ _ _ _) ≪≫
        whiskerLeftIso _ (runs (D := D) e').symm
  | 0, hn', hp', e, e' => by
    have h₁ : runs (D := D) e = (λ_ _).symm := Iso.ext (Category.id_comp _)
    have h₂ : runs (D := D) e' = (λ_ _).symm := Iso.ext (Category.id_comp _)
    rw [h₁, h₂]
    exact splitBlock_nil _
  | b + 1, hn', hp', e, e' => by
    have hpb : loopsOf (olders (List.replicate b (Fin.succ 0) ++ l₀)) = loops q b ++ ps :=
      (List.cons.inj hp').2
    have eb : loopsOf (List.replicate b (Fin.succ 0) ++ l₀) = seconds q b ++ loopsOf l₀ :=
      (List.cons.inj e).2
    have eb' : (loops q b ++ ps).map (fun x => (x.1.succ, x.2.succ)) =
        seconds q b ++ ps.map fun x => (x.1.succ, x.2.succ) := (List.cons.inj e').2
    have ih := splitTo_seconds a l₀ hn hp b hn' hpb eb eb'
    have hr := runs_cons (D := D) ((0 : Fin (q + 1)).succ, (0 : Fin (q + 1)).succ) eb e
    have hr' := runs_cons (D := D) ((0 : Fin (q + 1)).succ, (0 : Fin (q + 1)).succ) eb' e'
    refine (splitTo_older (0 : Fin (q + 1)) (List.replicate b (Fin.succ 0) ++ l₀) hn' hpb hn'
      hp').trans ?_
    refine (splitBlock_cons _ _ _ _ _ ih).trans ?_
    exact congrArg₂ (fun u v => u ≪≫ _ ≪≫ whiskerLeftIso _ (Iso.symm v)) hr.symm hr'.symm

/-- **Two colours in front are split by passing the pairs of one past those of the other.** -/
theorem splitTo_twoColours (a b : ℕ) (l : List (Fin q))
    (hn : newestCount (twoColours a b l) = a)
    (hp : loopsOf (olders (twoColours a b l)) =
      loops q b ++ (loopsOf l).map fun x => (x.1.succ, x.2.succ))
    (e₁ : loopsOf (twoColours a b l) =
      seconds q b ++ loopsOf (List.replicate a 0 ++ (l.map Fin.succ).map Fin.succ))
    (e₀ : loopsOf (List.replicate a 0 ++ (l.map Fin.succ).map Fin.succ) =
      loops (q + 1) a ++ thirds l)
    (e₂ : (loops q b ++ (loopsOf l).map fun x => (x.1.succ, x.2.succ)).map
      (fun x => (x.1.succ, x.2.succ)) = seconds q b ++ thirds l) :
    splitTo D (twoColours a b l) hn hp ≪≫ whiskerLeftIso _ (runs (D := D) e₂) ≪≫
        (α_ _ _ _).symm =
      (runs (D := D) e₁ ≪≫ whiskerLeftIso _ (runs (D := D) e₀) ≪≫ (α_ _ _ _).symm) ≪≫
        whiskerRightIso (secondsPass D q a b) _ := by
  have hc := counts_sorted a (l.map Fin.succ)
  have hp₀ : loopsOf (olders (List.replicate a 0 ++ (l.map Fin.succ).map Fin.succ)) =
      (loopsOf l).map fun x => (x.1.succ, x.2.succ) := by
    rw [hc.2]; simp [Function.comp_def]
  rw [splitTo_seconds a _ hc.1 hp₀ b hn hp e₁ e₂, splitTo_sorted rfl hc.1 hp₀ e₀]
  exact splitBlock_assoc _ _ _ _

variable (D) in
/-- The transposition carries older pairs to themselves. -/
def olderSwap : (l : List (Fin q)) →
    BicatSquare (pairsRun D (thirds l)) (pairsRun D (thirds l))
      (Forest.ColourMap.transpose D.mul q).hom (Forest.ColourMap.transpose D.mul q).hom
  | [] => BicatSquare.id _
  | c :: l => BicatSquare.paste
      (ColourMap.pairNat (Forest.ColourMap.transpose D.mul q) c.succ.succ c.succ.succ)
      (olderSwap l)

/-- Older colours are carried as their pairs. -/
theorem isCompatible_loopsNat_older : ∀ (l : List (Fin q))
    (e : loopsOf ((l.map Fin.succ).map Fin.succ) = thirds l)
    (e' : loopsOf (((l.map Fin.succ).map Fin.succ).map
      (Forest.ColourMap.transpose D.mul q).toFun) = thirds l),
    IsCompatible
      (ColourMap.loopsNat (Forest.ColourMap.transpose D.mul q) ((l.map Fin.succ).map Fin.succ))
      (olderSwap D l) (eqToIso (congrArg (pairsRun D) e)) (eqToIso (congrArg (pairsRun D) e'))
  | [], _, _ => BicatSquare.isCompatible_refl _
  | c :: l, e, e' => by
    have k := (isCompatible_loopsNat_older l (List.cons.inj e).2 (List.cons.inj e').2).pasteLeft
      (ColourMap.pairNat (Forest.ColourMap.transpose D.mul q) c.succ.succ c.succ.succ)
    have h₁ := whiskerLeftIso_run (D := D) (c.succ.succ, c.succ.succ) (List.cons.inj e).2 e
    have h₂ := whiskerLeftIso_run (D := D) (c.succ.succ, c.succ.succ) (List.cons.inj e').2 e'
    erw [h₁, h₂] at k
    exact k

/-- Pairs of the second colour in front are carried as those pairs. -/
theorem isCompatible_loopsNat_seconds (l : List (Fin (q + 2))) : ∀ (b : ℕ)
    (e : loopsOf (List.replicate b (Fin.succ 0) ++ l) = seconds q b ++ loopsOf l)
    (e' : loopsOf ((List.replicate b (Fin.succ 0) ++ l).map
        (Forest.ColourMap.transpose D.mul q).toFun) =
      loops (q + 1) b ++ loopsOf (l.map (Forest.ColourMap.transpose D.mul q).toFun)),
    IsCompatible
      (ColourMap.loopsNat (Forest.ColourMap.transpose D.mul q)
        (List.replicate b (Fin.succ 0) ++ l))
      (BicatSquare.paste (secondsSwap D q b)
        (ColourMap.loopsNat (Forest.ColourMap.transpose D.mul q) l))
      (runs e) (runs e')
  | 0, e, e' => by
    have h₁ : runs (D := D) e = (λ_ _).symm := Iso.ext (Category.id_comp _)
    have h₂ : runs (D := D) e' = (λ_ _).symm := Iso.ext (Category.id_comp _)
    rw [h₁, h₂]
    exact (BicatSquare.isCompatible_id_paste _).symm
  | b + 1, e, e' => by
    have k := ((isCompatible_loopsNat_seconds l b (List.cons.inj e).2
      (List.cons.inj e').2).pasteLeft
      (ColourMap.pairNat (Forest.ColourMap.transpose D.mul q) (Fin.succ 0) (Fin.succ 0))).trans
      (BicatSquare.isCompatible_paste_assoc _ _ _).symm
    have h₁ := runs_cons (D := D) ((0 : Fin (q + 1)).succ, (0 : Fin (q + 1)).succ)
      (List.cons.inj e).2 e
    have h₂ := runs_cons (D := D) ((0 : Fin (q + 2)), (0 : Fin (q + 2))) (List.cons.inj e').2 e'
    erw [← h₁, ← h₂] at k
    exact k

/-- Pairs of the newest colour in front are carried as those pairs. -/
theorem isCompatible_loopsNat_loops (l : List (Fin (q + 2))) : ∀ (a : ℕ)
    (e : loopsOf (List.replicate a 0 ++ l) = loops (q + 1) a ++ loopsOf l)
    (e' : loopsOf ((List.replicate a 0 ++ l).map (Forest.ColourMap.transpose D.mul q).toFun) =
      seconds q a ++ loopsOf (l.map (Forest.ColourMap.transpose D.mul q).toFun)),
    IsCompatible
      (ColourMap.loopsNat (Forest.ColourMap.transpose D.mul q) (List.replicate a 0 ++ l))
      (BicatSquare.paste (loopsSwap D q a)
        (ColourMap.loopsNat (Forest.ColourMap.transpose D.mul q) l))
      (runs e) (runs e')
  | 0, e, e' => by
    have h₁ : runs (D := D) e = (λ_ _).symm := Iso.ext (Category.id_comp _)
    have h₂ : runs (D := D) e' = (λ_ _).symm := Iso.ext (Category.id_comp _)
    rw [h₁, h₂]
    exact (BicatSquare.isCompatible_id_paste _).symm
  | a + 1, e, e' => by
    have k := ((isCompatible_loopsNat_loops l a (List.cons.inj e).2
      (List.cons.inj e').2).pasteLeft
      (ColourMap.pairNat (Forest.ColourMap.transpose D.mul q) 0 0)).trans
      (BicatSquare.isCompatible_paste_assoc _ _ _).symm
    have h₁ := runs_cons (D := D) ((0 : Fin (q + 2)), (0 : Fin (q + 2))) (List.cons.inj e).2 e
    have h₂ := runs_cons (D := D) ((0 : Fin (q + 1)).succ, (0 : Fin (q + 1)).succ)
      (List.cons.inj e').2 e'
    erw [← h₁, ← h₂] at k
    exact k

/-- **Two colours in front are carried to each other, the older pairs kept.** -/
theorem isCompatible_loopsNat_twoColours (a b : ℕ) (l : List (Fin q))
    (e₁ : loopsOf (twoColours a b l) =
      seconds q b ++ loopsOf (List.replicate a 0 ++ (l.map Fin.succ).map Fin.succ))
    (e₀ : loopsOf (List.replicate a 0 ++ (l.map Fin.succ).map Fin.succ) =
      loops (q + 1) a ++ thirds l)
    (e₃ : loopsOf ((twoColours a b l).map (Forest.ColourMap.transpose D.mul q).toFun) =
      loops (q + 1) b ++
        (loops q a ++ (loopsOf l).map fun x => (x.1.succ, x.2.succ)).map
          fun x => (x.1.succ, x.2.succ))
    (e₄ : (loops q a ++ (loopsOf l).map fun x => (x.1.succ, x.2.succ)).map
      (fun x => (x.1.succ, x.2.succ)) = seconds q a ++ thirds l) :
    IsCompatible (ColourMap.loopsNat (Forest.ColourMap.transpose D.mul q) (twoColours a b l))
      (BicatSquare.paste (BicatSquare.paste (secondsSwap D q b) (loopsSwap D q a))
        (olderSwap D l))
      (runs (D := D) e₁ ≪≫ whiskerLeftIso _ (runs (D := D) e₀) ≪≫ (α_ _ _ _).symm)
      (runs (D := D) e₃ ≪≫ whiskerLeftIso _ (runs (D := D) e₄) ≪≫ (α_ _ _ _).symm) := by
  let T := Forest.ColourMap.transpose D.mul q
  let l₂ := (l.map Fin.succ).map Fin.succ
  have h₂ : loopsOf l₂ = thirds l := by simp [l₂, Function.comp_def]
  have h₂' : loopsOf (l₂.map T.toFun) = thirds l := by
    simp only [l₂, List.map_map, loopsOf]; rfl
  have e₀' : loopsOf ((List.replicate a 0 ++ l₂).map T.toFun) =
      seconds q a ++ loopsOf (l₂.map T.toFun) := by
    simp only [List.map_append, List.map_replicate]
    rfl
  have e₃' : loopsOf ((twoColours a b l).map T.toFun) =
      loops (q + 1) b ++ loopsOf ((List.replicate a 0 ++ l₂).map T.toFun) := by
    simp only [twoColours, List.map_append, List.map_replicate]
    rfl
  have e₀'' : loopsOf (List.replicate a 0 ++ l₂) = loops (q + 1) a ++ loopsOf l₂ := by
    rw [h₂]; exact e₀
  have k₀ := (isCompatible_loopsNat_loops (D := D) l₂ a e₀'' e₀').trans
    ((isCompatible_loopsNat_older (D := D) l h₂ h₂').pasteLeft _)
  have k := ((isCompatible_loopsNat_seconds (D := D) _ b e₁ e₃').trans (k₀.pasteLeft _)).trans
    (BicatSquare.isCompatible_paste_assoc _ _ _).symm
  rw [runs_congr e₀'' h₂ e₀] at k
  rw [runs_congr e₀' h₂' (e₀'.trans (congrArg (seconds q a ++ ·) h₂'))] at k
  convert k using 1
  · rw [Iso.trans_assoc]
  · have key : ∀ {n : ℕ} {ps xs ys ys' zs ws : List (Fin n × Fin n)} (e : ps = xs ++ ys)
        (e' : ps = xs ++ ys') (f : ys = zs ++ ws) (f' : ys' = zs ++ ws) (_ : ys = ys'),
        runs (D := D) e ≪≫ whiskerLeftIso _ (runs (D := D) f) =
          runs (D := D) e' ≪≫ whiskerLeftIso _ (runs (D := D) f') := by
      rintro n ps xs ys ys' zs ws e e' f f' rfl; rfl
    rw [← Iso.trans_assoc, key e₃ e₃' e₄ (e₀'.trans (congrArg (seconds q a ++ ·) h₂'))
      (e₄.trans (e₀'.trans (congrArg (seconds q a ++ ·) h₂')).symm)]

/-- A further pair passes two composites as it passes one. -/
theorem isNatural_pair_both {n m r t : ℕ} {T : Forest.slots D.obj n ⟶ Forest.slots D.obj m}
    {G : Forest.slots D.obj m ⟶ Forest.slots D.obj r}
    {H : Forest.slots D.obj r ⟶ Forest.slots D.obj t}
    {G' : Forest.slots D.obj n ⟶ Forest.slots D.obj r}
    {φ : G' ≫ H ≅ T ≫ G ≫ H} (x : Fin n) (x' : Fin m) (y : Fin r) (z : Fin t)
    {e₁ : Forest.Carries (Forest.act D.mul n x) (Forest.act D.mul r y) G'}
    {et : Forest.Carries (Forest.act D.mul n x) (Forest.act D.mul m x') T}
    {e₂ : Forest.Carries (Forest.act D.mul m x') (Forest.act D.mul r y) G}
    {eh : Forest.Carries (Forest.act D.mul r y) (Forest.act D.mul t z) H}
    (hr : Forest.Respects φ (e₁.comp eh) (et.comp (e₂.comp eh)))
    {L : Forest.slots D.obj n ⟶ Forest.slots D.obj n}
    {L₁ : Forest.slots D.obj m ⟶ Forest.slots D.obj m}
    {L₂ : Forest.slots D.obj r ⟶ Forest.slots D.obj r}
    {L₃ : Forest.slots D.obj t ⟶ Forest.slots D.obj t}
    {s₁ : BicatSquare L L₂ G' G'} {st : BicatSquare L L₁ T T} {s₂ : BicatSquare L₁ L₂ G G}
    {sh : BicatSquare L₂ L₃ H H}
    (ih : IsNatural (BicatSquare.comp s₁ sh) (BicatSquare.comp st (BicatSquare.comp s₂ sh))
      φ.hom φ.hom) :
    IsNatural
      (BicatSquare.comp (BicatSquare.paste (pairPass D e₁ e₁) s₁)
        (BicatSquare.paste (pairPass D eh eh) sh))
      (BicatSquare.comp (BicatSquare.paste (pairPass D et et) st)
        (BicatSquare.comp (BicatSquare.paste (pairPass D e₂ e₂) s₂)
          (BicatSquare.paste (pairPass D eh eh) sh))) φ.hom φ.hom := by
  have h := pairPass_congr D hr hr
  rw [pairPass_comp, pairPass_comp, pairPass_comp] at h
  have k := h.paste ih
  rw [BicatSquare.comp_paste, BicatSquare.comp_paste, BicatSquare.comp_paste] at k
  exact k

/-- **Two caps carry older pairs in either order.** -/
theorem isNatural_olderSwap : ∀ l : List (Fin q),
    IsNatural
      (BicatSquare.comp (capPairs D ((loopsOf l).map fun x => (x.1.succ, x.2.succ)))
        (capPairs D (loopsOf l)))
      (BicatSquare.comp (olderSwap D l)
        (BicatSquare.comp (capPairs D ((loopsOf l).map fun x => (x.1.succ, x.2.succ)))
          (capPairs D (loopsOf l))))
      ((Forest.capHeadNat D.counit (Forest.capHead D.counit (Forest.slots D.obj q))).symm ≪≫
        whiskerRightIso ((ρ_ _).symm ≪≫ (Forest.capSlide D.counit (Forest.slots D.obj q)).symm)
          _ ≪≫ α_ _ _ _).hom
      ((Forest.capHeadNat D.counit (Forest.capHead D.counit (Forest.slots D.obj q))).symm ≪≫
        whiskerRightIso ((ρ_ _).symm ≪≫ (Forest.capSlide D.counit (Forest.slots D.obj q)).symm)
          _ ≪≫ α_ _ _ _).hom
  | [] => by
    change IsNatural (BicatSquare.comp (BicatSquare.id _) (BicatSquare.id _))
      (BicatSquare.comp (BicatSquare.id _)
        (BicatSquare.comp (BicatSquare.id _) (BicatSquare.id _))) _ _
    rw [BicatSquare.id_comp, BicatSquare.id_comp]
    exact BicatSquare.isNatural_id _
  | c :: l => by
    have hr := (Forest.respects_capHeadNat (e := D.counit)
        (Forest.capCarries D.counit (Forest.act D.mul q c))).symm.trans
      (((Forest.respects_capSlide_older D.counit (Forest.act D.mul q c)).whiskerRight
        (Forest.capCarries D.counit (Forest.act D.mul q c))).trans
          (Forest.respects_assoc _ _ _))
    exact isNatural_pair_both c.succ.succ c.succ.succ c.succ c hr (isNatural_olderSwap l)

/-- The caps carry a concatenation of pairs as they carry its parts. -/
theorem isCompatible_capPairs_append : ∀ (xs ys : List (Fin q × Fin q))
    (e : (xs ++ ys).map (fun x => (x.1.succ, x.2.succ)) =
      xs.map (fun x => (x.1.succ, x.2.succ)) ++ ys.map fun x => (x.1.succ, x.2.succ)),
    IsCompatible (capPairs D (xs ++ ys)) (BicatSquare.paste (capPairs D xs) (capPairs D ys))
      (runs e) (pairsRunAppend D xs ys)
  | [], ys, e => by
    have h : runs (D := D) e = (λ_ _).symm := Iso.ext (Category.id_comp _)
    rw [h]
    exact (BicatSquare.isCompatible_id_paste _).symm
  | x :: xs, ys, e => by
    have k := ((isCompatible_capPairs_append xs ys (List.cons.inj e).2).pasteLeft
      (pairPass D (Effect.colour.carries D x.1) (Effect.colour.carries D x.2))).trans
      (BicatSquare.isCompatible_paste_assoc _ _ _).symm
    have h := runs_cons (D := D) (x.1.succ, x.2.succ) (List.cons.inj e).2 e
    erw [← h] at k
    exact k

variable (h : D.RigidityLaw)

/-- **A merged state is its newest component in front of the others read merged.** -/
theorem mergedIso_split (l : List (Fin (q + 1))) {g : ℕ} {o : List (Fin q)}
    {ps : List (Fin q × Fin q)} {cs : List ℕ} (hn : newestCount l = g) (ho : olders l = o)
    (hp : loopsOf o = ps) (hc : handleCounts q o = cs)
    {M : (⟨q, PUnit.unit, ps⟩ : State.{u} []).value D ⟶ StandardHandle.closed D cs}
    (hM : eqToHom (congrArg (fun ps => (⟨q, PUnit.unit, ps⟩ : State.{u} []).value D) hp) ≫ M =
      (mergedIso.{w, v, u₁, u} D h q o).hom ≫
        eqToHom (congrArg (StandardHandle.closed D) hc)) :
    (mergedIso.{w, v, u₁, u} D h (q + 1) l).hom ≫
        eqToHom (congrArg (StandardHandle.closed D)
          ((congrArg₂ List.cons hn ((congrArg (handleCounts q) ho).trans hc)) :
            handleCounts (q + 1) l = g :: cs)) =
      Forest.addAll D.unit (q + 1) ◁
          (splitTo D l hn ((congrArg loopsOf ho).trans hp) ≪≫ (pairsRunAppend D _ _).symm).hom ▷
            Forest.dropAll D.counit (q + 1) ≫
        (componentState D h g (⟨q, PUnit.unit, ps⟩ : State.{u} [])).hom ≫
          MappingClass.surface D g ◁ M := by
  subst hn ho hp hc
  obtain rfl : M = (mergedIso.{w, v, u₁, u} D h q (olders l)).hom :=
    ((Category.id_comp M).symm.trans hM).trans (Category.comp_id _)
  simp only [splitTo, eqToIso_refl, Iso.trans_refl]
  exact Category.comp_id _

end BordismPresentation.Push
