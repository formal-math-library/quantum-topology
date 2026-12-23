import Canon.Other.Proofs.HigherCategory.SegalSpace.IteratedDelooping
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Prod.Lex

/-!
# Curves in a simplex and the lines they lift to

A curve in `[a]` is a finite list of visits of vertices, each going up or down and carrying a map
of finite pointed sets. Over a map `ξ : [l] ⟶ [a]` it lifts to a line: the vertices of `[l]` over
each visited vertex, in the direction of the visit, between two further end points. A cell of this
line lies over the cell of `[l]` by which the curve leaves the vertex before it, or over the base
point. When consecutive visits continue, turn, or restart at the ends of `[a]`, this is natural in
`ξ`, and along an inert map every cell that does not go to the base point is kept whole.

Tensor products of an algebra with its opposite, the evaluation and coevaluation bimodules and
their zigzags are obtained by restricting algebras along these lines.

## Main definitions and results

* `Canon.Planar.Curve`, `Canon.Planar.Curve.IsValid`
* `Canon.Planar.Curve.lineMap`, `Canon.Planar.Curve.cellFold`
* `Canon.Planar.Curve.cellFold_naturality`
* `Canon.Planar.Curve.lineMap_inert`
-/

open CategoryTheory Opposite Simplicial

namespace Canon.Planar

/-- A visit of a vertex of `[a]`, going up or down, with a map of finite pointed sets. -/
structure Visit (p p' : SegalGamma) (A : SimplexCategory) where
  /-- The visited vertex. -/
  vertex : Fin (A.len + 1)
  /-- Whether the visit goes up. -/
  up : Bool
  /-- The map of finite pointed sets. -/
  tag : p ⟶ p'

namespace Visit

variable {p p' : SegalGamma} {A : SimplexCategory} (v : Visit p p' A)

/-- The gap by which a visit is entered, numbered from `0` below `0` to `a + 1` above `a`. -/
def inGap : ℕ := if v.up then v.vertex else v.vertex + 1

/-- The gap by which a visit is left. -/
def outGap : ℕ := if v.up then v.vertex + 1 else v.vertex

end Visit

/-- A curve in `[a]`: a list of visits. -/
structure Curve (p p' : SegalGamma) (A : SimplexCategory) where
  /-- The number of visits. -/
  length : ℕ
  /-- The visits, in their order. -/
  visit : Fin length → Visit p p' A

/-- The end gaps of `[a]`. -/
def IsEndGap (A : SimplexCategory) (γ : ℕ) : Prop := γ = 0 ∨ γ = A.len + 1

/-- The cell of `[l]` ending at the vertex `z`, if there is one. -/
def cellBelow (l : SimplexCategory) (z : ℕ) : Option (Fin l.len) :=
  if h : 1 ≤ z ∧ z ≤ l.len then some ⟨z - 1, by omega⟩ else none

/-- The number of vertices sent below `z`. -/
def countBelow {l' l : SimplexCategory} (f : l' ⟶ l) (z : ℕ) : ℕ :=
  (Finset.univ.filter fun j : Fin (l'.len + 1) => (f.toOrderHom j : ℕ) < z).card

theorem countBelow_le {l' l : SimplexCategory} (f : l' ⟶ l) (z : ℕ) :
    countBelow f z ≤ l'.len + 1 :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

theorem lt_countBelow_iff {l' l : SimplexCategory} (f : l' ⟶ l) (z : ℕ) (j : Fin (l'.len + 1)) :
    (j : ℕ) < countBelow f z ↔ (f.toOrderHom j : ℕ) < z :=
  Fin.lt_card_filter_univ_iff_apply_of_imp _
    (fun _ _ h hj => (Fin.le_def.1 (f.toOrderHom.monotone h)).trans_lt hj)

theorem countBelow_eq {l' l : SimplexCategory} (f : l' ⟶ l) (z c : ℕ) (hc : c ≤ l'.len + 1)
    (h : ∀ j : Fin (l'.len + 1), (j : ℕ) < c ↔ (f.toOrderHom j : ℕ) < z) :
    countBelow f z = c := by
  have hle := countBelow_le f z
  rcases lt_trichotomy (countBelow f z) c with hlt | heq | hgt
  · exact absurd ((lt_countBelow_iff f z ⟨countBelow f z, by omega⟩).2
      ((h ⟨_, by omega⟩).1 hlt)) (lt_irrefl _)
  · exact heq
  · exact absurd ((h ⟨c, by omega⟩).2 ((lt_countBelow_iff f z ⟨c, by omega⟩).1 hgt))
      (lt_irrefl _)

/-- The cell covering a cell below `z` is the cell below the number of vertices sent below `z`. -/
theorem cellBelow_bind_ofSimplexHom {l' l : SimplexCategory} (f : l' ⟶ l) (z : ℕ)
    (hz : z ≤ l.len + 1) :
    (cellBelow l z).bind (SegalGamma.ofSimplexHom f).toFun =
      cellBelow l' (countBelow f z) := by
  refine Option.ext fun i => ?_
  have hi : cellBelow l' (countBelow f z) = some i ↔ countBelow f z = i + 1 := by
    unfold cellBelow
    split_ifs with h
    · rw [Option.some.injEq, Fin.ext_iff]
      simp only
      omega
    · simp only [false_iff]
      intro e
      exact h ⟨by omega, by omega⟩
  rw [hi]
  have hil : (i : ℕ) < l'.len := i.isLt
  unfold cellBelow
  constructor
  · intro h
    split_ifs at h with hz'
    · rw [Option.bind_some, SegalGamma.ofSimplexHom_eq_some_iff] at h
      obtain ⟨h₁, h₂⟩ := h
      refine countBelow_eq f z (i + 1) (by omega) fun j => ⟨fun hj => ?_, fun hj => ?_⟩
      · have := Fin.le_def.1 (f.toOrderHom.monotone
          (show j ≤ i.castSucc from Fin.le_def.2 (by simpa using Nat.lt_succ_iff.1 hj)))
        simp only at h₁
        omega
      · by_contra hji
        have := Fin.le_def.1 (f.toOrderHom.monotone
          (show i.succ ≤ j from Fin.le_def.2 (by simpa using not_lt.1 hji)))
        simp only at h₂
        omega
    · simp at h
  · intro h
    have h₁ := (lt_countBelow_iff f z i.castSucc).1 (by simp only [Fin.val_castSucc]; omega)
    have h₂ : ¬(f.toOrderHom i.succ : ℕ) < z := fun e => by
      have := (lt_countBelow_iff f z i.succ).2 e
      simp only [Fin.val_succ] at this
      omega
    have hl := (f.toOrderHom i.succ).isLt
    rw [dif_pos ⟨by omega, by omega⟩, Option.bind_some, SegalGamma.ofSimplexHom_eq_some_iff]
    exact ⟨by simp only; omega, by simp only; omega⟩

namespace Curve

variable {p p' : SegalGamma} {A : SimplexCategory} (C : Curve p p' A)

/-- A curve is valid when it starts at an end and two consecutive visits either share the gap
between them and the tag, or restart at ends. -/
structure IsValid : Prop where
  /-- The first visit is entered from an end. -/
  start : ∀ t : Fin C.length, (t : ℕ) = 0 → IsEndGap A (C.visit t).inGap
  /-- Consecutive visits continue, turn, or restart at ends. -/
  step : ∀ s t : Fin C.length, (t : ℕ) = s + 1 →
    (C.visit s).outGap = (C.visit t).inGap ∧ (C.visit s).tag = (C.visit t).tag ∨
      IsEndGap A (C.visit s).outGap ∧ IsEndGap A (C.visit t).inGap

variable {l l' l'' : SimplexCategory}

/-- The lifts of the visits along `ξ`: a visit and a vertex over the visited one. -/
@[ext]
structure Point (ξ : l ⟶ A) : Type where
  /-- The visit. -/
  idx : Fin C.length
  /-- The vertex. -/
  vtx : Fin (l.len + 1)
  /-- The vertex lies over the visited one. -/
  over : ξ.toOrderHom vtx = (C.visit idx).vertex

noncomputable instance (ξ : l ⟶ A) : Fintype (C.Point ξ) :=
  Fintype.ofInjective (fun x => (x.idx, x.vtx)) fun _ _ h =>
    Point.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

variable {C}

/-- The place of a lift: first the visit, then the vertex in the direction of the visit. -/
def Point.key {ξ : l ⟶ A} (x : C.Point ξ) : Lex (ℕ × ℕ) :=
  toLex ((x.idx : ℕ), if (C.visit x.idx).up then (x.vtx : ℕ) else l.len - (x.vtx : ℕ))

theorem Point.key_injective {ξ : l ⟶ A} : Function.Injective (Point.key (C := C) (ξ := ξ)) := by
  rintro ⟨t, i, hx⟩ ⟨t', i', hy⟩ h
  have h' := Prod.ext_iff.1 (congrArg ofLex h)
  obtain rfl : t = t' := Fin.ext h'.1
  have h₂ := h'.2
  simp only [Point.key, ofLex_toLex] at h₂
  refine Point.ext rfl (Fin.ext ?_)
  have := i.isLt
  have := i'.isLt
  split_ifs at h₂ <;> simp only <;> omega

instance (ξ : l ⟶ A) : LinearOrder (C.Point ξ) :=
  LinearOrder.lift' Point.key Point.key_injective

theorem Point.le_iff {ξ : l ⟶ A} (x y : C.Point ξ) :
    x ≤ y ↔ (x.idx : ℕ) < y.idx ∨ x.idx = y.idx ∧
      if (C.visit x.idx).up then x.vtx ≤ y.vtx else y.vtx ≤ x.vtx := by
  change Point.key x ≤ Point.key y ↔ _
  rw [Prod.Lex.le_iff]
  simp only [Point.key, ofLex_toLex]
  refine or_congr Iff.rfl ?_
  rw [Fin.ext_iff]
  refine and_congr_right fun h => ?_
  rw [show y.idx = x.idx from (Fin.ext h).symm]
  have := x.vtx.isLt
  have := y.vtx.isLt
  simp only [Fin.le_def]
  split_ifs <;> omega

variable (C)

/-- The number of lifts. -/
noncomputable def card (ξ : l ⟶ A) : ℕ := Fintype.card (C.Point ξ)

/-- The lifts, in their order. -/
noncomputable def enum (ξ : l ⟶ A) : Fin (C.card ξ) ≃o C.Point ξ := monoEquivOfFin _ rfl

/-- The line over `ξ`: the lifts between two end points. -/
noncomputable def lineObj (ξ : l ⟶ A) : SimplexCategory := ⦋C.card ξ + 1⦌

variable {C}

/-- A map over `[a]` on lifts. -/
def Point.map {ξ' : l' ⟶ A} {ξ : l ⟶ A} (f : l' ⟶ l) (hf : f ≫ ξ = ξ') (x : C.Point ξ') :
    C.Point ξ :=
  ⟨x.idx, f.toOrderHom x.vtx, by
    subst hf
    exact x.over⟩

theorem Point.map_monotone {ξ' : l' ⟶ A} {ξ : l ⟶ A} (f : l' ⟶ l) (hf : f ≫ ξ = ξ') :
    Monotone (Point.map (C := C) f hf) := by
  intro x y h
  rw [Point.le_iff] at h ⊢
  refine h.imp id fun ⟨e, h⟩ => ⟨e, ?_⟩
  change if (C.visit x.idx).up then f.toOrderHom x.vtx ≤ f.toOrderHom y.vtx
    else f.toOrderHom y.vtx ≤ f.toOrderHom x.vtx
  split_ifs with hu
  · exact f.toOrderHom.monotone (by simpa [hu] using h)
  · exact f.toOrderHom.monotone (by simpa [hu] using h)

variable (C)

/-- The position on the line of a map on lifts, extended by the end points. -/
noncomputable def linePos {ξ' : l' ⟶ A} {ξ : l ⟶ A} (f : l' ⟶ l) (hf : f ≫ ξ = ξ')
    (j : ℕ) : ℕ :=
  if h : 1 ≤ j ∧ j ≤ C.card ξ' then
    ((C.enum ξ).symm (Point.map f hf (C.enum ξ' ⟨j - 1, by omega⟩)) : ℕ) + 1
  else if j = 0 then 0 else C.card ξ + 1

/-- The map of lines over a map over `[a]`. -/
noncomputable def lineMap {ξ' : l' ⟶ A} {ξ : l ⟶ A} (f : l' ⟶ l) (hf : f ≫ ξ = ξ') :
    C.lineObj ξ' ⟶ C.lineObj ξ :=
  SimplexCategory.Hom.mk
    { toFun := fun j => ⟨C.linePos f hf j, by
        show C.linePos f hf j < C.card ξ + 1 + 1
        unfold linePos
        split_ifs
        · exact Nat.succ_lt_succ ((Fin.isLt _).trans (Nat.lt_succ_self _))
        · omega
        · omega⟩
      monotone' := by
        intro i j hij
        have hj : (j : ℕ) < C.card ξ' + 1 + 1 := j.isLt
        have hij' : (i : ℕ) ≤ j := hij
        refine Fin.le_def.2 ?_
        show C.linePos f hf i ≤ C.linePos f hf j
        unfold linePos
        split_ifs <;> try omega
        · refine Nat.add_le_add_right (Fin.le_def.1 ((C.enum ξ).symm.monotone
            (Point.map_monotone f hf ((C.enum ξ').monotone (Fin.le_def.2 ?_))))) 1
          show (i : ℕ) - 1 ≤ (j : ℕ) - 1
          omega }

theorem lineMap_apply {ξ' : l' ⟶ A} {ξ : l ⟶ A} (f : l' ⟶ l) (hf : f ≫ ξ = ξ')
    (j : Fin ((C.lineObj ξ').len + 1)) :
    ((C.lineMap f hf).toOrderHom j : ℕ) = C.linePos f hf j :=
  rfl

theorem lineMap_id (ξ : l ⟶ A) : C.lineMap (𝟙 l) (Category.id_comp ξ) = 𝟙 (C.lineObj ξ) := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => Fin.ext ?_))
  have hj : (j : ℕ) < C.card ξ + 1 + 1 := j.isLt
  show C.linePos (𝟙 l) _ j = (j : ℕ)
  unfold linePos
  split_ifs with h h'
  · rw [show Point.map (𝟙 l) (Category.id_comp ξ) (C.enum ξ ⟨(j : ℕ) - 1, by omega⟩) =
      C.enum ξ ⟨(j : ℕ) - 1, by omega⟩ from Point.ext rfl rfl, OrderIso.symm_apply_apply]
    show (j : ℕ) - 1 + 1 = j
    omega
  · exact h'.symm
  · omega

theorem lineMap_comp {ξ'' : l'' ⟶ A} {ξ' : l' ⟶ A} {ξ : l ⟶ A} (g : l'' ⟶ l')
    (hg : g ≫ ξ' = ξ'') (f : l' ⟶ l) (hf : f ≫ ξ = ξ') :
    C.lineMap (g ≫ f) (by rw [Category.assoc, hf, hg]) = C.lineMap g hg ≫ C.lineMap f hf := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => Fin.ext ?_))
  show C.linePos (g ≫ f) _ j = C.linePos f hf (C.linePos g hg j)
  unfold linePos
  by_cases h : 1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ C.card ξ''
  · rw [dif_pos h, dif_pos h,
      dif_pos ⟨Nat.le_add_left _ _, Nat.succ_le_of_lt (Fin.isLt _)⟩]
    refine congrArg (fun x : C.Point ξ => ((C.enum ξ).symm x : ℕ) + 1) ?_
    simp only [Nat.add_sub_cancel, Fin.eta, OrderIso.apply_symm_apply]
    rfl
  · rw [dif_neg h, dif_neg h]
    by_cases h0 : (j : ℕ) = 0
    · rw [if_pos h0, if_pos h0, dif_neg (by omega), if_pos rfl]
    · rw [if_neg h0, if_neg h0, dif_neg (by omega), if_neg (by omega)]

/-- The value of the cell after the `j`-th lift, as a vertex of `[l]` and the tag. -/
noncomputable def afterValue (ξ : l ⟶ A) (j : ℕ) (c : Fin p.card) :
    Option (Fin p'.card × Fin l.len) :=
  if h : 1 ≤ j ∧ j ≤ C.card ξ then
    let x := C.enum ξ ⟨j - 1, by omega⟩
    (cellBelow l (if (C.visit x.idx).up then (x.vtx : ℕ) + 1 else x.vtx)).bind fun i =>
      ((C.visit x.idx).tag.toFun c).map fun d => (d, i)
  else none

/-- The fold of the cells of the line: a copy of a cell after a lift goes to the cell by which the
visit leaves, pushed along the tag; the first cell goes to the base point. -/
noncomputable def cellFold (ξ : l ⟶ A) (c : Fin p.card) (j : Fin (C.lineObj ξ).len) :
    Option (Fin p'.card × Fin l.len) :=
  C.afterValue ξ j c

/-- The value at a gap: the cell below the vertices under the gap, pushed along a tag. -/
def gapValue (ξ : l ⟶ A) (γ : ℕ) (φ : p ⟶ p') (c : Fin p.card) :
    Option (Fin p'.card × Fin l.len) :=
  (cellBelow l (countBelow ξ γ)).bind fun i => (φ.toFun c).map fun d => (d, i)

theorem gapValue_endGap (ξ : l ⟶ A) {γ : ℕ} (hγ : IsEndGap A γ) (φ : p ⟶ p') (c : Fin p.card) :
    gapValue ξ γ φ c = none := by
  have h : cellBelow l (countBelow ξ γ) = none := by
    unfold cellBelow
    rw [dif_neg]
    rcases hγ with rfl | rfl
    · rw [show countBelow ξ 0 = 0 from countBelow_eq ξ 0 0 (Nat.zero_le _) (by simp)]
      omega
    · rw [show countBelow ξ (A.len + 1) = l.len + 1 from countBelow_eq ξ _ _ le_rfl
        fun j => iff_of_true j.isLt (ξ.toOrderHom j).isLt]
      omega
  rw [gapValue, h, Option.bind_none]

/-- The number of lifts of earlier visits. -/
noncomputable def before (ξ : l ⟶ A) (t : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin (C.card ξ) => ((C.enum ξ i).idx : ℕ) < t).card

theorem before_le (ξ : l ⟶ A) (t : ℕ) : C.before ξ t ≤ C.card ξ :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

theorem lt_before_iff (ξ : l ⟶ A) (t : ℕ) (i : Fin (C.card ξ)) :
    (i : ℕ) < C.before ξ t ↔ ((C.enum ξ i).idx : ℕ) < t := by
  refine Fin.lt_card_filter_univ_iff_apply_of_imp _ (fun b a h hb => ?_)
  rcases (Point.le_iff _ _).1 ((C.enum ξ).monotone h) with h' | ⟨h', -⟩
  · exact h'.trans hb
  · rwa [h']

variable {C}

/-- The vertices below the leaving vertex of the greatest lift of a visit are those below its
gap. -/
theorem countBelow_outGap {ξ : l ⟶ A} (y : C.Point ξ)
    (hmax : ∀ z : C.Point ξ, z.idx = y.idx → z ≤ y) :
    countBelow ξ (C.visit y.idx).outGap =
      if (C.visit y.idx).up then (y.vtx : ℕ) + 1 else y.vtx := by
  have hy : (ξ.toOrderHom y.vtx : ℕ) = ((C.visit y.idx).vertex : ℕ) := congrArg Fin.val y.over
  have hlt := y.vtx.isLt
  refine countBelow_eq _ _ _ (by split_ifs <;> omega) fun j => ?_
  have hmono : ∀ {i i' : Fin (l.len + 1)}, (i : ℕ) ≤ i' →
      (ξ.toOrderHom i : ℕ) ≤ ξ.toOrderHom i' :=
    fun h => ξ.toOrderHom.monotone (Fin.le_def.2 h)
  have hfib : (ξ.toOrderHom j : ℕ) = ((C.visit y.idx).vertex : ℕ) →
      if (C.visit y.idx).up then (j : ℕ) ≤ y.vtx else (y.vtx : ℕ) ≤ j := by
    intro e
    rcases (Point.le_iff _ _).1 (hmax ⟨y.idx, j, Fin.ext e⟩ rfl) with h | ⟨-, h⟩
    · exact absurd h (lt_irrefl _)
    · split_ifs at h ⊢ <;> exact Fin.le_def.1 h
  unfold Visit.outGap
  split_ifs with hu
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · have := hmono (Nat.lt_succ_iff.1 h); omega
    · by_contra hj
      have h₁ := hmono (show (y.vtx : ℕ) ≤ j by omega)
      have h₂ := hfib (by omega)
      rw [if_pos hu] at h₂
      omega
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · by_contra hj
      have h₁ := hmono (show (j : ℕ) ≤ y.vtx by omega)
      have h₂ := hfib (by omega)
      rw [if_neg hu] at h₂
      omega
    · by_contra hj
      have := hmono (show (y.vtx : ℕ) ≤ j by omega)
      omega

/-- The cell after the lifts of earlier visits is the cell at the gap by which the visit is
entered. -/
theorem afterValue_before (hC : C.IsValid) (ξ : l ⟶ A) (c : Fin p.card) :
    ∀ t : Fin C.length, C.afterValue ξ (C.before ξ t) c =
      gapValue ξ (C.visit t).inGap (C.visit t).tag c := by
  rintro ⟨t, ht⟩
  induction t with
  | zero =>
    rw [gapValue_endGap ξ (hC.start _ rfl)]
    have h : C.before ξ 0 = 0 := by simp [before]
    show C.afterValue ξ (C.before ξ 0) c = none
    rw [h, afterValue, dif_neg (by omega)]
  | succ t ih =>
    have ih := ih (by omega)
    have key : C.afterValue ξ (C.before ξ (t + 1)) c =
        gapValue ξ (C.visit ⟨t, by omega⟩).outGap (C.visit ⟨t, by omega⟩).tag c := by
      by_cases hne : ∃ i : Fin (C.card ξ), ((C.enum ξ i).idx : ℕ) = t
      · obtain ⟨i, hi⟩ := hne
        have hpos : (i : ℕ) < C.before ξ (t + 1) := (C.lt_before_iff ξ _ i).2 (by omega)
        have hle := C.before_le ξ (t + 1)
        let M : Fin (C.card ξ) := ⟨C.before ξ (t + 1) - 1, by omega⟩
        have hM : ((C.enum ξ M).idx : ℕ) = t := by
          have h₁ := (C.lt_before_iff ξ (t + 1) M).1 (by show _ - 1 < _; omega)
          rcases (Point.le_iff _ _).1 ((C.enum ξ).monotone
            (show i ≤ M from Fin.le_def.2 (by show (i : ℕ) ≤ _ - 1; omega))) with h₂ | ⟨h₂, -⟩
          · omega
          · rw [← h₂]; exact hi
        have hmax : ∀ z : C.Point ξ, z.idx = (C.enum ξ M).idx → z ≤ C.enum ξ M := by
          intro z hz
          have hz' : ((C.enum ξ ((C.enum ξ).symm z)).idx : ℕ) < t + 1 := by
            rw [OrderIso.apply_symm_apply, hz, hM]; omega
          have := (C.lt_before_iff ξ (t + 1) _).2 hz'
          exact ((C.enum ξ).symm_apply_le).1 (Fin.le_def.2
            (show _ ≤ C.before ξ (t + 1) - 1 by omega))
        have he : (C.enum ξ M).idx = ⟨t, by omega⟩ := Fin.ext hM
        rw [afterValue, dif_pos ⟨by omega, hle⟩]
        show (cellBelow l _).bind _ = _
        rw [← countBelow_outGap _ hmax]
        show gapValue ξ (C.visit (C.enum ξ M).idx).outGap (C.visit (C.enum ξ M).idx).tag c = _
        rw [he]
      · push Not at hne
        have hb : C.before ξ (t + 1) = C.before ξ t := by
          unfold before
          refine congrArg Finset.card (Finset.filter_congr fun i _ => ?_)
          have := hne i
          omega
        rw [hb]
        refine ih.trans ?_
        have hg : countBelow ξ (C.visit ⟨t, by omega⟩).inGap =
            countBelow ξ (C.visit ⟨t, by omega⟩).outGap := by
          refine countBelow_eq _ _ _ (countBelow_le _ _) fun j => ?_
          rw [lt_countBelow_iff]
          have hv : (ξ.toOrderHom j : ℕ) ≠ ((C.visit ⟨t, by omega⟩).vertex : ℕ) := fun e =>
            hne ((C.enum ξ).symm ⟨⟨t, by omega⟩, j, Fin.ext e⟩)
              (by rw [OrderIso.apply_symm_apply])
          unfold Visit.inGap Visit.outGap
          split_ifs <;> omega
        rw [gapValue, gapValue, hg]
    refine key.trans ?_
    rcases hC.step ⟨t, by omega⟩ ⟨t + 1, ht⟩ rfl with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [h₁, h₂]
    · rw [gapValue_endGap ξ h₁, gapValue_endGap ξ h₂]

/-- The vertices sent below the leaving vertex of a lift. -/
theorem countBelow_inGap {ξ' : l' ⟶ A} {ξ : l ⟶ A} (f : l' ⟶ l) (hf : f ≫ ξ = ξ') (x : C.Point ξ)
    (hnone : ∀ y : C.Point ξ', y.idx = x.idx → x < Point.map f hf y) :
    countBelow f (if (C.visit x.idx).up then (x.vtx : ℕ) + 1 else x.vtx) =
      countBelow ξ' (C.visit x.idx).inGap := by
  have hx : (ξ.toOrderHom x.vtx : ℕ) = ((C.visit x.idx).vertex : ℕ) := congrArg Fin.val x.over
  refine countBelow_eq _ _ _ (countBelow_le _ _) fun j => ?_
  rw [lt_countBelow_iff]
  have hj : (ξ'.toOrderHom j : ℕ) = ξ.toOrderHom (f.toOrderHom j) := by rw [← hf]; rfl
  have hmono : ∀ {i i' : Fin (l.len + 1)}, (i : ℕ) ≤ i' →
      (ξ.toOrderHom i : ℕ) ≤ ξ.toOrderHom i' :=
    fun h => ξ.toOrderHom.monotone (Fin.le_def.2 h)
  have hfib : (ξ'.toOrderHom j : ℕ) = ((C.visit x.idx).vertex : ℕ) →
      if (C.visit x.idx).up then (x.vtx : ℕ) < f.toOrderHom j
      else (f.toOrderHom j : ℕ) < x.vtx := by
    intro e
    have h := not_le.2 (hnone ⟨x.idx, j, Fin.ext e⟩ rfl)
    rw [Point.le_iff] at h
    by_cases hu : (C.visit x.idx).up = true
    · rw [if_pos hu]
      refine not_le.1 fun hh => h (Or.inr ⟨rfl, ?_⟩)
      rw [if_pos (show (C.visit (Point.map f hf ⟨x.idx, j, Fin.ext e⟩).idx).up = true from hu)]
      exact Fin.le_def.2 hh
    · rw [if_neg hu]
      refine not_le.1 fun hh => h (Or.inr ⟨rfl, ?_⟩)
      rw [if_neg (show ¬(C.visit (Point.map f hf ⟨x.idx, j, Fin.ext e⟩).idx).up = true from hu)]
      exact Fin.le_def.2 hh
  unfold Visit.inGap
  split_ifs with hu
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · by_contra hh
      have h₁ := hmono (show (x.vtx : ℕ) ≤ f.toOrderHom j by omega)
      omega
    · by_contra hh
      have h₁ := hmono (show (f.toOrderHom j : ℕ) ≤ x.vtx by omega)
      have h₂ := hfib (by omega)
      rw [if_pos hu] at h₂
      omega
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · by_contra hh
      have h₁ := hmono (show (x.vtx : ℕ) ≤ f.toOrderHom j by omega)
      have h₂ := hfib (by omega)
      rw [if_neg hu] at h₂
      omega
    · have h₁ := hmono (show (f.toOrderHom j : ℕ) ≤ x.vtx by omega)
      omega

theorem countBelow_max {ξ' : l' ⟶ A} {ξ : l ⟶ A} (f : l' ⟶ l) (hf : f ≫ ξ = ξ') (x : C.Point ξ)
    (y : C.Point ξ') (hy : y.idx = x.idx) (hle : Point.map f hf y ≤ x)
    (hmax : ∀ z : C.Point ξ', Point.map f hf z ≤ x → z ≤ y) :
    countBelow f (if (C.visit x.idx).up then (x.vtx : ℕ) + 1 else x.vtx) =
      if (C.visit y.idx).up then (y.vtx : ℕ) + 1 else y.vtx := by
  have hx : (ξ.toOrderHom x.vtx : ℕ) = ((C.visit x.idx).vertex : ℕ) := congrArg Fin.val x.over
  have hy' : (ξ'.toOrderHom y.vtx : ℕ) = ((C.visit x.idx).vertex : ℕ) := by
    rw [← hy]; exact congrArg Fin.val y.over
  rw [hy]
  rw [Point.le_iff] at hle
  simp only [Point.map, hy, lt_irrefl, false_or, true_and] at hle
  have hlt := y.vtx.isLt
  refine countBelow_eq _ _ _ (by split_ifs <;> omega) fun j => ?_
  have hj : (ξ'.toOrderHom j : ℕ) = ξ.toOrderHom (f.toOrderHom j) := by rw [← hf]; rfl
  have hmono : ∀ {i i' : Fin (l.len + 1)}, (i : ℕ) ≤ i' →
      (ξ.toOrderHom i : ℕ) ≤ ξ.toOrderHom i' :=
    fun h => ξ.toOrderHom.monotone (Fin.le_def.2 h)
  have hmono' : ∀ {i i' : Fin (l'.len + 1)}, (i : ℕ) ≤ i' →
      (ξ'.toOrderHom i : ℕ) ≤ ξ'.toOrderHom i' :=
    fun h => ξ'.toOrderHom.monotone (Fin.le_def.2 h)
  have hf' : ∀ {i i' : Fin (l'.len + 1)}, (i : ℕ) ≤ i' →
      (f.toOrderHom i : ℕ) ≤ f.toOrderHom i' :=
    fun h => f.toOrderHom.monotone (Fin.le_def.2 h)
  have hfib : (ξ'.toOrderHom j : ℕ) = ((C.visit x.idx).vertex : ℕ) →
      if (C.visit x.idx).up then (f.toOrderHom j : ℕ) ≤ x.vtx → (j : ℕ) ≤ y.vtx
      else (x.vtx : ℕ) ≤ f.toOrderHom j → (y.vtx : ℕ) ≤ j := by
    intro e
    have h := hmax ⟨x.idx, j, Fin.ext e⟩
    by_cases hu : (C.visit x.idx).up = true
    · rw [if_pos hu]
      intro hh
      have h₁ := h ((Point.le_iff _ _).2 (Or.inr ⟨rfl, by
        rw [if_pos (show (C.visit (Point.map f hf ⟨x.idx, j, Fin.ext e⟩).idx).up = true from hu)]
        exact Fin.le_def.2 hh⟩))
      rcases (Point.le_iff _ _).1 h₁ with h₂ | ⟨-, h₂⟩
      · exact absurd h₂ (by rw [hy]; exact lt_irrefl _)
      · rw [if_pos hu] at h₂
        exact Fin.le_def.1 h₂
    · rw [if_neg hu]
      intro hh
      have h₁ := h ((Point.le_iff _ _).2 (Or.inr ⟨rfl, by
        rw [if_neg (show ¬(C.visit (Point.map f hf ⟨x.idx, j, Fin.ext e⟩).idx).up = true from hu)]
        exact Fin.le_def.2 hh⟩))
      rcases (Point.le_iff _ _).1 h₁ with h₂ | ⟨-, h₂⟩
      · exact absurd h₂ (by rw [hy]; exact lt_irrefl _)
      · rw [if_neg hu] at h₂
        exact Fin.le_def.1 h₂
  split_ifs with hu
  · simp only [hu, if_true, Fin.le_def] at hle
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := hf' (Nat.lt_succ_iff.1 h); omega
    · by_contra hh
      have h₁ := hmono' (show (y.vtx : ℕ) ≤ j by omega)
      have h₂ := hmono (show (f.toOrderHom j : ℕ) ≤ x.vtx by omega)
      have h₃ := hfib (by omega)
      rw [if_pos hu] at h₃
      have := h₃ (by omega)
      omega
  · simp only [hu, Fin.le_def, Bool.false_eq_true, if_false] at hle
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_contra hh
      have h₁ := hmono' (show (j : ℕ) ≤ y.vtx by omega)
      have h₂ := hmono (show (x.vtx : ℕ) ≤ f.toOrderHom j by omega)
      have h₃ := hfib (by omega)
      rw [if_neg hu] at h₃
      have := h₃ (by omega)
      omega
    · by_contra hh
      have := hf' (show (y.vtx : ℕ) ≤ j by omega)
      omega

variable (C)

/-- The number of lifts sent no further than the `j`-th one. -/
noncomputable def sourceCell {ξ' : l' ⟶ A} {ξ : l ⟶ A} (f : l' ⟶ l) (hf : f ≫ ξ = ξ')
    (j : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin (C.card ξ') =>
    ((C.enum ξ).symm (Point.map f hf (C.enum ξ' i)) : ℕ) < j).card

theorem sourceCell_le {ξ' : l' ⟶ A} {ξ : l ⟶ A} (f : l' ⟶ l) (hf : f ≫ ξ = ξ') (j : ℕ) :
    C.sourceCell f hf j ≤ C.card ξ' :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

theorem lt_sourceCell_iff {ξ' : l' ⟶ A} {ξ : l ⟶ A} (f : l' ⟶ l) (hf : f ≫ ξ = ξ') (j : ℕ)
    (i : Fin (C.card ξ')) : (i : ℕ) < C.sourceCell f hf j ↔
      ((C.enum ξ).symm (Point.map f hf (C.enum ξ' i)) : ℕ) < j :=
  Fin.lt_card_filter_univ_iff_apply_of_imp _
    (fun _ _ h hb => (Fin.le_def.1 ((C.enum ξ).symm.monotone
      (Point.map_monotone f hf ((C.enum ξ').monotone h)))).trans_lt hb)

variable {C}

/-- The cell after the `j`-th lift, carried back along `f`. -/
theorem afterValue_bind (hC : C.IsValid) {ξ' : l' ⟶ A} {ξ : l ⟶ A} (f : l' ⟶ l)
    (hf : f ≫ ξ = ξ') (j : ℕ) (hj : j ≤ C.card ξ) (c : Fin p.card) :
    C.afterValue ξ' (C.sourceCell f hf j) c = (C.afterValue ξ j c).bind fun d =>
      ((SegalGamma.ofSimplexHom f).toFun d.2).map fun i => (d.1, i) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · have : C.sourceCell f hf 0 = 0 := by simp [sourceCell]
    rw [this, afterValue, dif_neg (by omega), afterValue, dif_neg (by omega), Option.bind_none]
  rw [afterValue, afterValue, dif_pos (⟨hj0, hj⟩ : 1 ≤ j ∧ j ≤ C.card ξ)]
  dsimp only
  set x := C.enum ξ ⟨j - 1, by omega⟩ with hxdef
  have hxle : ∀ i : Fin (C.card ξ'),
      (i : ℕ) < C.sourceCell f hf j ↔ Point.map f hf (C.enum ξ' i) ≤ x := fun i => by
    rw [lt_sourceCell_iff, hxdef, ← OrderIso.symm_apply_le, Fin.le_def]
    show _ ↔ _ ≤ j - 1
    omega
  have rhs : ∀ z, z ≤ l.len + 1 →
      (((cellBelow l z).bind fun i => ((C.visit x.idx).tag.toFun c).map fun d => (d, i)).bind
        fun d => ((SegalGamma.ofSimplexHom f).toFun d.2).map fun i => (d.1, i)) =
      (cellBelow l' (countBelow f z)).bind fun i =>
        ((C.visit x.idx).tag.toFun c).map fun d => (d, i) := by
    intro z hz
    rw [← cellBelow_bind_ofSimplexHom f z hz]
    cases cellBelow l z with
    | none => rfl
    | some i =>
      cases h : (C.visit x.idx).tag.toFun c <;>
        cases h' : (SegalGamma.ofSimplexHom f).toFun i <;> simp [h']
  have hlt := x.vtx.isLt
  rw [rhs _ (by split_ifs <;> omega)]
  by_cases hy : ∃ i : Fin (C.card ξ'), (C.enum ξ' i).idx = x.idx ∧
      Point.map f hf (C.enum ξ' i) ≤ x
  · obtain ⟨i, hi, hle⟩ := hy
    have hpos := (hxle i).2 hle
    have hcard := C.sourceCell_le f hf j
    rw [dif_pos ⟨by omega, hcard⟩]
    set y := C.enum ξ' ⟨C.sourceCell f hf j - 1, by omega⟩ with hydef
    have hyle : Point.map f hf y ≤ x := (hxle _).1 (by show _ - 1 < _; omega)
    have hiy : C.enum ξ' i ≤ y :=
      (C.enum ξ').monotone (Fin.le_def.2 (show (i : ℕ) ≤ C.sourceCell f hf j - 1 by omega))
    have hyt : y.idx = x.idx := by
      have h₁ : (x.idx : ℕ) ≤ y.idx := by
        rw [← hi]
        rcases (Point.le_iff _ _).1 hiy with h | ⟨h, -⟩
        · omega
        · rw [h]
      have h₂ : (y.idx : ℕ) ≤ x.idx := by
        rcases (Point.le_iff _ _).1 hyle with h | ⟨h, -⟩
        · exact h.le
        · exact le_of_eq (congrArg Fin.val h)
      exact Fin.ext (by omega)
    have hmax : ∀ z : C.Point ξ', Point.map f hf z ≤ x → z ≤ y := fun z hz => by
      have := (hxle ((C.enum ξ').symm z)).2 (by rwa [OrderIso.apply_symm_apply])
      exact ((C.enum ξ').symm_apply_le).1 (Fin.le_def.2
        (show _ ≤ C.sourceCell f hf j - 1 by omega))
    rw [← countBelow_max f hf x y hyt hyle hmax, ← hyt]
  · push Not at hy
    have hb : C.sourceCell f hf j = C.before ξ' x.idx := by
      refine congrArg Finset.card (Finset.filter_congr fun i _ => ?_)
      rw [← lt_sourceCell_iff, hxle]
      constructor
      · intro h
        rcases (Point.le_iff _ _).1 h with h' | ⟨h', -⟩
        · exact h'
        · exact absurd h (not_le.2 (hy i h'))
      · intro h
        exact (Point.le_iff _ _).2 (Or.inl h)
    rw [countBelow_inGap f hf x fun y hyx => by
      have := hy ((C.enum ξ').symm y) (by rwa [OrderIso.apply_symm_apply])
      rwa [OrderIso.apply_symm_apply] at this]
    have h := afterValue_before hC ξ' c x.idx
    rw [← hb, afterValue] at h
    exact h

theorem covers_sourceCell {ξ' : l' ⟶ A} {ξ : l ⟶ A} (f : l' ⟶ l) (hf : f ≫ ξ = ξ')
    (j : Fin (C.lineObj ξ).len) :
    SegalGamma.Covers (C.lineMap f hf)
      (⟨C.sourceCell f hf j, Nat.lt_succ_of_le (C.sourceCell_le f hf j)⟩ :
        Fin (C.lineObj ξ').len) j := by
  have hcard := C.sourceCell_le f hf j
  refine ⟨?_, ?_⟩ <;> rw [lineMap_apply] <;> unfold linePos <;>
    simp only [Fin.val_castSucc, Fin.val_succ]
  · split_ifs with h h0
    · exact (lt_sourceCell_iff (C := C) f hf j ⟨C.sourceCell f hf j - 1, by omega⟩).1
        (show _ - 1 < _ by omega)
    · omega
    · omega
  · have hj : (j : ℕ) < C.card ξ + 1 := j.isLt
    split_ifs with h h0
    · have h' : ¬((C.sourceCell f hf j : ℕ) < C.sourceCell f hf j) := lt_irrefl _
      rw [lt_sourceCell_iff (C := C) f hf j ⟨C.sourceCell f hf j, by omega⟩] at h'
      simp only [Nat.add_sub_cancel]
      omega
    · exact h0.elim
    · exact hj

/-- **Naturality of the fold** in the map to `[a]`. -/
theorem cellFold_naturality (hC : C.IsValid) {ξ' : l' ⟶ A} {ξ : l ⟶ A} (f : l' ⟶ l)
    (hf : f ≫ ξ = ξ') (c : Fin p.card) (j : Fin (C.lineObj ξ).len) :
    ((SegalGamma.ofSimplexHom (C.lineMap f hf)).toFun j).bind (C.cellFold ξ' c) =
      (C.cellFold ξ c j).bind fun d =>
        ((SegalGamma.ofSimplexHom f).toFun d.2).map fun i => (d.1, i) := by
  rw [(SegalGamma.ofSimplexHom_eq_some_iff _ _ _).2 (covers_sourceCell f hf j), Option.bind_some]
  exact afterValue_bind hC f hf j (Nat.lt_succ_iff.1 j.isLt) c

/-- A cell after a lift names the visit it leaves. -/
theorem cellFold_eq_some {ξ : l ⟶ A} {c : Fin p.card} {j : Fin (C.lineObj ξ).len}
    {d : Fin p'.card × Fin l.len} (h : C.cellFold ξ c j = some d) :
    ∃ hj : 1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ C.card ξ,
      (d.2 : ℕ) + 1 = if (C.visit (C.enum ξ ⟨j - 1, by omega⟩).idx).up then
        ((C.enum ξ ⟨j - 1, by omega⟩).vtx : ℕ) + 1
      else (C.enum ξ ⟨j - 1, by omega⟩).vtx := by
  rw [cellFold, afterValue] at h
  split_ifs at h with hj
  obtain ⟨i, hi, hd⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨e, -, rfl⟩ := Option.map_eq_some_iff.1 hd
  refine ⟨hj, ?_⟩
  have key : ∀ z, cellBelow l z = some i → (i : ℕ) + 1 = z := by
    intro z hz
    unfold cellBelow at hz
    split_ifs at hz with h'
    rw [← Option.some.inj hz]
    exact Nat.sub_add_cancel h'.1
  exact key _ hi

/-- **Kept cells stay whole**: along an inert map a cell of the line which does not go to the base
point is mapped onto one cell. -/
theorem lineMap_inert (hC : C.IsValid) {ξ' : l' ⟶ A} {ξ : l ⟶ A} (f : l' ⟶ l)
    (hf : f ≫ ξ = ξ')
    (hinert : ∀ i : Fin (l'.len + 1), (f.toOrderHom i : ℕ) = (f.toOrderHom 0 : ℕ) + i)
    {c : Fin p.card} {j' : Fin (C.lineObj ξ').len} {d : Fin p'.card × Fin l'.len}
    (hj' : C.cellFold ξ' c j' = some d) :
    ((C.lineMap f hf).toOrderHom j'.succ : ℕ) =
      (C.lineMap f hf).toOrderHom j'.castSucc + 1 := by
  by_contra hne
  obtain ⟨hjb, -⟩ := cellFold_eq_some hj'
  have hmono := Fin.le_def.1 ((C.lineMap f hf).toOrderHom.monotone (Fin.castSucc_le_succ j'))
  set P := ((C.lineMap f hf).toOrderHom j'.castSucc : ℕ) with hP
  set Q := ((C.lineMap f hf).toOrderHom j'.succ : ℕ) with hQ
  have hQle : Q < C.card ξ + 1 + 1 := ((C.lineMap f hf).toOrderHom j'.succ).isLt
  have hlen : (C.lineObj ξ').len = C.card ξ' + 1 := rfl
  by_cases hPQ : P = Q
  · -- the two ends of the cell have the same image
    have hnext : (j' : ℕ) + 1 ≤ C.card ξ' := by
      by_contra hh
      rw [hP, hQ, lineMap_apply, lineMap_apply] at hPQ
      unfold linePos at hPQ
      simp only [Fin.val_castSucc, Fin.val_succ] at hPQ
      rw [dif_pos hjb, dif_neg (by omega), if_neg (by omega)] at hPQ
      have := ((C.enum ξ).symm
        (Point.map f hf (C.enum ξ' ⟨(j' : ℕ) - 1, by omega⟩))).isLt
      omega
    rw [hP, hQ, lineMap_apply, lineMap_apply] at hPQ
    unfold linePos at hPQ
    simp only [Fin.val_castSucc, Fin.val_succ] at hPQ
    rw [dif_pos hjb, dif_pos ⟨by omega, hnext⟩] at hPQ
    have h₁ := (C.enum ξ).symm.injective (Fin.ext (Nat.succ_injective hPQ))
    have h₂ : C.enum ξ' ⟨(j' : ℕ) - 1, by omega⟩ = C.enum ξ' ⟨(j' : ℕ) + 1 - 1, by omega⟩ := by
      refine Point.ext (congrArg Point.idx h₁ :) (Fin.ext ?_)
      have h₄ : (f.toOrderHom _ : ℕ) = f.toOrderHom _ := congrArg (fun z => (z.vtx : ℕ)) h₁
      rw [hinert, hinert (C.enum ξ' ⟨(j' : ℕ) + 1 - 1, by omega⟩).vtx] at h₄
      omega
    have := congrArg Fin.val ((C.enum ξ').injective h₂)
    simp only at this
    omega
  · -- some lift is skipped
    have hP1 : P + 1 < C.card ξ + 1 := by omega
    let J : Fin (C.lineObj ξ).len := ⟨P + 1, hP1⟩
    have hcov : SegalGamma.Covers (C.lineMap f hf) j' J :=
      ⟨Nat.le_succ P, show P + 1 < Q by omega⟩
    have hnat := cellFold_naturality hC f hf c J
    rw [(SegalGamma.ofSimplexHom_eq_some_iff _ _ _).2 hcov, Option.bind_some, hj'] at hnat
    obtain ⟨e, he, hi⟩ := Option.bind_eq_some_iff.1 hnat.symm
    obtain ⟨i, hi, hid⟩ := Option.map_eq_some_iff.1 hi
    obtain ⟨hJb, hJ⟩ := cellFold_eq_some he
    rw [SegalGamma.ofSimplexHom_eq_some_iff] at hi
    obtain ⟨hi₁, hi₂⟩ := hi
    rw [hinert, Fin.val_castSucc] at hi₁
    rw [hinert, Fin.val_succ] at hi₂
    set x := C.enum ξ ⟨(J : ℕ) - 1, by omega⟩ with hx
    obtain ⟨jj, hjj⟩ : ∃ jj : Fin (l'.len + 1), f.toOrderHom jj = x.vtx := by
      have hil := i.isLt
      by_cases hu : (C.visit x.idx).up = true
      · rw [if_pos hu] at hJ
        exact ⟨i.castSucc, Fin.ext (by rw [hinert, Fin.val_castSucc]; omega)⟩
      · rw [if_neg hu] at hJ
        exact ⟨i.succ, Fin.ext (by rw [hinert, Fin.val_succ]; omega)⟩
    have hfib : ξ'.toOrderHom jj = (C.visit x.idx).vertex := by
      rw [← hf]
      show ξ.toOrderHom (f.toOrderHom jj) = _
      rw [hjj]
      exact x.over
    let y : C.Point ξ' := ⟨x.idx, jj, hfib⟩
    have hyx : Point.map f hf y = x := Point.ext rfl hjj
    set m := (C.enum ξ').symm y with hm
    have hpos : C.linePos f hf ((m : ℕ) + 1) = P + 1 := by
      unfold linePos
      rw [dif_pos ⟨Nat.le_add_left _ _, Nat.succ_le_of_lt m.isLt⟩]
      simp only [Nat.add_sub_cancel, Fin.eta, hm, OrderIso.apply_symm_apply, hyx, hx,
        OrderIso.symm_apply_apply]
      show P + 1 - 1 + 1 = P + 1
      omega
    have hmlt : (m : ℕ) + 1 < C.card ξ' + 1 + 1 := by omega
    rcases Nat.lt_or_ge (m : ℕ) j' with hlt | hge
    · have := Fin.le_def.1 ((C.lineMap f hf).toOrderHom.monotone
        (show (⟨(m : ℕ) + 1, hmlt⟩ : Fin ((C.lineObj ξ').len + 1)) ≤ j'.castSucc from
          Fin.le_def.2 (show (m : ℕ) + 1 ≤ (j' : ℕ) from hlt)))
      rw [lineMap_apply, hpos, ← hP] at this
      omega
    · have := Fin.le_def.1 ((C.lineMap f hf).toOrderHom.monotone
        (show j'.succ ≤ (⟨(m : ℕ) + 1, hmlt⟩ : Fin ((C.lineObj ξ').len + 1)) from
          Fin.le_def.2 (by simpa using hge)))
      rw [lineMap_apply (f := f) (hf := hf) (j := ⟨(m : ℕ) + 1, hmlt⟩), hpos, ← hQ] at this
      omega

end Curve

end Canon.Planar
