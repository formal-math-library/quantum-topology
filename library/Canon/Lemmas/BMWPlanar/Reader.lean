/-
The reading of a closed network labelled by `R` and `Q` has the arcs of its strand state.
-/
import Canon.PlanarAlgebra.BMW.LinkReading
import Canon.Lemmas.BMWPlanar.Model
import Canon.Lemmas.Diagram.StraightenedPath

/-!
# The reader of link diagrams and the strand states

The code of the link diagram of a closed network is read off a list of slices by a reader
(`PlanarAlgebraB.BMW.readSlice`) that keeps the ends of the strings hanging on a horizontal line,
the pairs of end points of boxes that are already joined, and the flags of the boxes.  The strand
states of `Canon/Lemmas/BMWPlanar/Model.lean` follow the same strings by a pairing of points.
This file compares the two: while a list of slices is read, the reader and the strand state are
in the relation `PlanarAlgebraB.BMW.Model.Refines`, and at the end the pairs of the reading are
the pairing of the strand state on the end points of the boxes
(`PlanarAlgebraB.BMW.Model.Reads`).  No diagram code occurs: the statements are about the reading
itself, and so they are available when the code is built.

## Main results

* `PlanarAlgebraB.BMW.Model.Refines.join`: joining two hanging ends in the reader is cutting the
  two hanging points out of the pairing.
* `PlanarAlgebraB.BMW.Model.reads_foldl_readSlice`: the reading of a closed network has the arcs
  of the strand state of the network, for every admissible choice of names; in particular its
  pairs form an involution without fixed points of the end points of the boxes.
-/

namespace PlanarAlgebraB

namespace BMW

namespace Model

open Diagram

/-- The dart at the end point `d.2` of the box number `d.1`, the boxes being named by the list
`bn`. -/
def cornerPt (bn : List ℕ) (d : ℕ × ℕ) : Pt :=
  Pt.dart (bn.getD d.1 0) (d.2 : ZMod 4)

/-- A row of hanging ends with their hanging points, the end `old` replaced by `new`. -/
def relabel (old new : StringEnd) (Z : List (StringEnd × Pt)) : List (StringEnd × Pt) :=
  Z.map fun a => (if a.1 = old then new else a.1, a.2)

/-- Replacing an end in a row of hanging ends with their points replaces it on the line of the
reader. -/
theorem map_fst_relabel (old new : StringEnd) (Z : List (StringEnd × Pt)) :
    (relabel old new Z).map Prod.fst = replaceEnd old new (Z.map Prod.fst) := by
  simp [relabel, replaceEnd, List.map_map, Function.comp_def]

/-- Replacing an end in a row of hanging ends with their points does not change the points. -/
theorem map_snd_relabel (old new : StringEnd) (Z : List (StringEnd × Pt)) :
    (relabel old new Z).map Prod.snd = Z.map Prod.snd := by
  simp [relabel, List.map_map, Function.comp_def]

/-- The ends of a row after an end has been replaced. -/
theorem mem_relabel {old new : StringEnd} {Z : List (StringEnd × Pt)} {t : StringEnd} {x : Pt} :
    (t, x) ∈ relabel old new Z ↔ ∃ t₀, (t₀, x) ∈ Z ∧ t = if t₀ = old then new else t₀ := by
  simp only [relabel, List.mem_map, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨t₀, x₀, h, h1, rfl⟩
    exact ⟨t₀, h, h1.symm⟩
  · rintro ⟨t₀, h, h1⟩
    exact ⟨t₀, x, h, h1.symm, rfl⟩

/-! ### The reader on a line given as a list -/

/-- Erasing the entry of a list after which the list is cut. -/
theorem eraseIdx_append_cons {α : Type*} (l : List α) (t : α) (r : List α) :
    (l ++ t :: r).eraseIdx l.length = l ++ r := by
  rw [List.eraseIdx_append_of_length_le (le_refl _), Nat.sub_self]
  rfl

/-- Attaching an end at the place of the end `t'` joins the two, and `t'` is taken off the
line. -/
theorem attach_of_row {t t' : StringEnd} {i : ℕ} {rd : Reading} {l r : List StringEnd}
    (h : rd.1 = l ++ t' :: r) (hl : l.length = i) :
    attach t i rd = joinEnds t t' (l ++ r, rd.2) := by
  subst hl
  unfold attach
  rw [h, List.drop_left, eraseIdx_append_cons]

/-- A cup at the place of the ends `t` and `t'` joins them, and they are taken off the line. -/
theorem readSlice_cup_of_row {t t' : StringEnd} {i : ℕ} {rd : Reading} {l r : List StringEnd}
    (h : rd.1 = l ++ t :: t' :: r) (hl : l.length = i) :
    readSlice rd (i, Sum.inl false) = joinEnds t t' (l ++ r, rd.2) := by
  subst hl
  simp only [readSlice]
  rw [h, List.drop_left, eraseIdx_append_cons, eraseIdx_append_cons]

/-- A cap lets the two ends of a new string hang at its place. -/
theorem readSlice_cap_of_row {i : ℕ} {rd : Reading} {l r : List StringEnd}
    (h : rd.1 = l ++ r) (hl : l.length = i) :
    readSlice rd (i, Sum.inl true) =
      (l ++ Sum.inr rd.2.2.2.2 :: Sum.inr rd.2.2.2.2 :: r, rd.2.1, rd.2.2.1, rd.2.2.2.1,
        rd.2.2.2.2 + 1) := by
  subst hl
  simp only [readSlice]
  rw [h, List.take_left, List.drop_left]

/-- Joining two ends does not change the flags of the boxes or the number of caps. -/
theorem joinEnds_snd (t t' : StringEnd) (rd : Reading) :
    (joinEnds t t' rd).2.2.2 = rd.2.2.2 := by
  rcases t with d | m <;> rcases t' with d' | m'
  · rfl
  · rfl
  · rfl
  · by_cases h : m = m' <;> simp [joinEnds, h]

/-- Two lists of pairs with the same second entries, one of them cut at an entry. -/
theorem exists_of_map_snd_eq_append_cons {α β : Type*} {Z : List (α × β)} {l r : List β} {q : β}
    (h : Z.map Prod.snd = l ++ q :: r) :
    ∃ Zl t Zr, Z = Zl ++ (t, q) :: Zr ∧ Zl.map Prod.snd = l ∧ Zr.map Prod.snd = r := by
  obtain ⟨Zl, Z', rfl, h1, h2⟩ := List.map_eq_append_iff.1 h
  obtain ⟨a, Zr, rfl, h3, h4⟩ := List.map_eq_cons_iff.1 h2
  refine ⟨Zl, a.1, Zr, ?_, h1, h4⟩
  rw [← h3]

/-! ### The relation between the reader and the strand state -/

/-- The reader and the strand state have read the same slices.  The list `Z` holds the ends of
strings that hang on the line of the reader, each with the point that hangs at the same place
in the strand state.  An end that is the end point `d` of a box hangs at a point whose partner
is the dart of `d`; the two ends of a string without end points on boxes hang at two points
that are partners; the pairs of the reader are pairs of the pairing; and every end point of a
box for which `H` holds is in a pair or hangs. -/
structure Refines (bn : List ℕ) (H : ℕ × ℕ → Prop) (rd : Reading) (S : St)
    (Z : List (StringEnd × Pt)) : Prop where
  row : rd.1 = Z.map Prod.fst
  row' : S.row = Z.map Prod.snd
  loops : rd.2.2.1 = S.loops
  inl : ∀ d x, (Sum.inl d, x) ∈ Z → d.1 < bn.length ∧ d.2 < 4 ∧ S.e x = cornerPt bn d
  inr : ∀ m x, (Sum.inr m, x) ∈ Z → m < rd.2.2.2.2 ∧ (∃ x', (Sum.inr m, x') ∈ Z ∧ x' ≠ x) ∧
    ∀ x', (Sum.inr m, x') ∈ Z → x' ≠ x → S.e x = x'
  pairs : ∀ p ∈ rd.2.1, p.1.1 < bn.length ∧ p.1.2 < 4 ∧ p.2.1 < bn.length ∧ p.2.2 < 4 ∧
    S.e (cornerPt bn p.1) = cornerPt bn p.2
  held : ∀ d, H d → (∃ p ∈ rd.2.1, p.1 = d ∨ p.2 = d) ∨ ∃ x, (Sum.inl d, x) ∈ Z

/-- **Joining two hanging ends.**  When the reader joins the ends `t` and `t'` that hang at the
points `p` and `q`, and the strand state cuts `p` and `q` out of its pairing, the two stay in
relation; `W` holds the other ends that hang. -/
theorem Refines.join {bn : List ℕ} {H : ℕ × ℕ → Prop} {rd : Reading} {S : St}
    {Z : List (StringEnd × Pt)} (h : Refines bn H rd S Z) (hS : WF S) {t t' : StringEnd}
    {p q : Pt} {W : List (StringEnd × Pt)} (hperm : Z.Perm ((t, p) :: (t', q) :: W)) :
    ∃ Z', Z'.map Prod.snd = W.map Prod.snd ∧
      Refines bn H (joinEnds t t' (W.map Prod.fst, rd.2))
        ⟨detach S.e p q, W.map Prod.snd, S.loops + if S.e p = q then 1 else 0⟩ Z' := by
  have hnd : (((t, p) :: (t', q) :: W).map Prod.snd).Nodup :=
    (hperm.map Prod.snd).nodup_iff.mp (h.row' ▸ hS.nodup)
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or, List.mem_map, Prod.exists,
    exists_eq_right] at hnd
  obtain ⟨⟨hpq, hpW⟩, hqW, -⟩ := hnd
  have hpq : p ≠ q := hpq
  have hmem : ∀ a, a ∈ Z ↔ a = (t, p) ∨ a = (t', q) ∨ a ∈ W := fun a => by
    rw [hperm.mem_iff]
    simp
  have hpZ : (t, p) ∈ Z := (hmem _).2 (Or.inl rfl)
  have hqZ : (t', q) ∈ Z := (hmem _).2 (Or.inr (Or.inl rfl))
  have hWZ : ∀ {a : StringEnd × Pt}, a ∈ W → a ∈ Z := fun ha => (hmem _).2 (Or.inr (Or.inr ha))
  have hndart : ∀ {a : StringEnd} {x : Pt}, (a, x) ∈ Z → ∀ c k, x ≠ Pt.dart c k := fun ha =>
    hS.marker _ (by rw [h.row']; exact List.mem_map_of_mem (f := Prod.snd) ha)
  have hWp : ∀ {a : StringEnd} {x : Pt}, (a, x) ∈ W → x ≠ p := fun ha hx => hpW ⟨_, hx ▸ ha⟩
  have hWq : ∀ {a : StringEnd} {x : Pt}, (a, x) ∈ W → x ≠ q := fun ha hx => hqW ⟨_, hx ▸ ha⟩
  have hinv := hS.pairing.1
  have hdet : ∀ x, x ≠ p → x ≠ q → detach S.e p q x =
      if S.e x = p then S.e q else if S.e x = q then S.e p else S.e x := fun x h1 h2 => by
    rw [detach_apply_eq_ite hS.pairing.1 hS.pairing.2 hpq, if_neg h1, if_neg h2]
  -- a dart whose partner is a dart keeps its partner
  have hdd : ∀ d d' : ℕ × ℕ, S.e (cornerPt bn d) = cornerPt bn d' →
      detach S.e p q (cornerPt bn d) = cornerPt bn d' := fun d d' hdd' => by
    rw [hdet (cornerPt bn d) (fun hx => hndart hpZ _ _ hx.symm)
      (fun hx => hndart hqZ _ _ hx.symm), hdd', if_neg (fun hx => hndart hpZ _ _ hx.symm),
      if_neg (fun hx => hndart hqZ _ _ hx.symm)]
  -- a hanging point other than `p` and `q` whose partner is a dart keeps its partner
  have hxd : ∀ {a : StringEnd} {x : Pt} (d : ℕ × ℕ), (a, x) ∈ W → S.e x = cornerPt bn d →
      detach S.e p q x = cornerPt bn d := fun d ha hx => by
    rw [hdet _ (hWp ha) (hWq ha), hx, if_neg (fun hx => hndart hpZ _ _ hx.symm),
      if_neg (fun hx => hndart hqZ _ _ hx.symm)]
  -- a hanging point other than `p` and `q` whose partner is neither keeps its partner
  have hxx : ∀ {a : StringEnd} {x : Pt}, (a, x) ∈ W → S.e x ≠ p → S.e x ≠ q →
      detach S.e p q x = S.e x := fun ha h1 h2 => by
    rw [hdet _ (hWp ha) (hWq ha), if_neg h1, if_neg h2]
  rcases t with d | m <;> rcases t' with d' | m'
  · -- two end points of boxes: a new pair
    obtain ⟨hd1, hd2, hd3⟩ := h.inl d p hpZ
    obtain ⟨hd1', hd2', hd3'⟩ := h.inl d' q hqZ
    have hne : S.e p ≠ q := fun hx => hndart hqZ _ _ (hx.symm.trans hd3)
    refine ⟨W, rfl, ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩⟩
    · show rd.2.2.1 = S.loops + if S.e p = q then 1 else 0
      rw [if_neg hne, h.loops, Nat.add_zero]
    · intro d₁ x hx
      obtain ⟨h1, h2, h3⟩ := h.inl d₁ x (hWZ hx)
      exact ⟨h1, h2, hxd d₁ hx h3⟩
    · intro m₁ x hx
      obtain ⟨h1, ⟨x', hx', hne'⟩, h3⟩ := h.inr m₁ x (hWZ hx)
      have hx'W : (Sum.inr m₁, x') ∈ W := by
        rcases (hmem _).1 hx' with e | e | e
        · exact absurd (congrArg Prod.fst e) (by simp)
        · exact absurd (congrArg Prod.fst e) (by simp)
        · exact e
      have hex : S.e x = x' := h3 x' hx' hne'
      refine ⟨h1, ⟨x', hx'W, hne'⟩, fun x'' hx'' hne'' => ?_⟩
      show detach S.e p q x = x''
      rw [hxx hx (hex ▸ hWp hx'W) (hex ▸ hWq hx'W)]
      exact h3 x'' (hWZ hx'') hne''
    · intro pr hpr
      rcases List.mem_cons.1 hpr with rfl | hpr
      · refine ⟨hd1, hd2, hd1', hd2', ?_⟩
        show detach S.e p q (cornerPt bn d) = cornerPt bn d'
        have e1 : S.e (cornerPt bn d) = p := by rw [← hd3, hinv]
        rw [hdet (cornerPt bn d) (fun hx => hndart hpZ _ _ hx.symm)
          (fun hx => hndart hqZ _ _ hx.symm), if_pos e1, hd3']
      · obtain ⟨h1, h2, h3, h4, h5⟩ := h.pairs pr hpr
        exact ⟨h1, h2, h3, h4, hdd _ _ h5⟩
    · intro d₁ hd₁
      rcases h.held d₁ hd₁ with ⟨pr, hpr, hpr'⟩ | ⟨x, hx⟩
      · exact Or.inl ⟨pr, List.mem_cons_of_mem _ hpr, hpr'⟩
      · rcases (hmem _).1 hx with e | e | e
        · exact Or.inl ⟨(d, d'), List.mem_cons_self,
            Or.inl (Sum.inl.inj (congrArg Prod.fst e)).symm⟩
        · exact Or.inl ⟨(d, d'), List.mem_cons_self,
            Or.inr (Sum.inl.inj (congrArg Prod.fst e)).symm⟩
        · exact Or.inr ⟨x, e⟩
  · -- an end point of a box and an end of a string: the other end of the string takes over
    obtain ⟨hd1, hd2, hd3⟩ := h.inl d p hpZ
    obtain ⟨-, ⟨x₀, hx₀, hx₀q⟩, hm3⟩ := h.inr m' q hqZ
    have hex₀ : S.e q = x₀ := hm3 x₀ hx₀ hx₀q
    have hx₀W : (Sum.inr m', x₀) ∈ W := by
      rcases (hmem _).1 hx₀ with e | e | e
      · exact absurd (congrArg Prod.fst e) (by simp)
      · exact absurd (congrArg Prod.snd e) hx₀q
      · exact e
    have hne : S.e p ≠ q := fun hx => hndart hqZ _ _ (hx.symm.trans hd3)
    have honly : ∀ x, (Sum.inr m', x) ∈ W → x = x₀ := fun x hx =>
      (hm3 x (hWZ hx) (hWq hx)).symm.trans hex₀
    have hrel : ∀ t₀ : StringEnd, t₀ ≠ Sum.inr m' →
        (if t₀ = Sum.inr m' then (Sum.inl d : StringEnd) else t₀) = t₀ := fun t₀ h0 => if_neg h0
    refine ⟨relabel (Sum.inr m') (Sum.inl d) W, map_snd_relabel _ _ _,
      ⟨(map_fst_relabel _ _ _).symm, (map_snd_relabel _ _ _).symm, ?_, ?_, ?_, ?_, ?_⟩⟩
    · show rd.2.2.1 = S.loops + if S.e p = q then 1 else 0
      rw [if_neg hne, h.loops, Nat.add_zero]
    · intro d₁ x hx
      obtain ⟨t₀, ht₀, e⟩ := mem_relabel.1 hx
      by_cases h0 : t₀ = Sum.inr m'
      · subst h0
        rw [if_pos rfl] at e
        obtain rfl : d₁ = d := Sum.inl.inj e
        obtain rfl : x = x₀ := honly x ht₀
        refine ⟨hd1, hd2, ?_⟩
        show detach S.e p q x = cornerPt bn d₁
        have e1 : S.e x = q := by rw [← hex₀, hinv]
        rw [hdet _ (hWp ht₀) (hWq ht₀), if_neg (by rw [e1]; exact hpq.symm), if_pos e1, hd3]
      · rw [if_neg h0] at e
        subst e
        obtain ⟨h1, h2, h3⟩ := h.inl d₁ x (hWZ ht₀)
        exact ⟨h1, h2, hxd d₁ ht₀ h3⟩
    · intro m₁ x hx
      obtain ⟨t₀, ht₀, e⟩ := mem_relabel.1 hx
      have h0 : t₀ ≠ Sum.inr m' := by
        rintro rfl
        rw [if_pos rfl] at e
        exact absurd e (by simp)
      rw [if_neg h0] at e
      subst e
      have hmm : m₁ ≠ m' := fun hh => h0 (by rw [hh])
      obtain ⟨h1, ⟨x', hx', hne'⟩, h3⟩ := h.inr m₁ x (hWZ ht₀)
      have hx'W : (Sum.inr m₁, x') ∈ W := by
        rcases (hmem _).1 hx' with e | e | e
        · exact absurd (congrArg Prod.fst e) (by simp)
        · exact absurd (Sum.inr.inj (congrArg Prod.fst e)) hmm
        · exact e
      have hex : S.e x = x' := h3 x' hx' hne'
      refine ⟨h1, ⟨x', mem_relabel.2 ⟨_, hx'W, (hrel _ h0).symm⟩, hne'⟩, fun x'' hx'' hne'' => ?_⟩
      obtain ⟨t₁, ht₁, e₁⟩ := mem_relabel.1 hx''
      have h1' : t₁ ≠ Sum.inr m' := by
        rintro rfl
        rw [if_pos rfl] at e₁
        exact absurd e₁ (by simp)
      rw [if_neg h1'] at e₁
      subst e₁
      show detach S.e p q x = x''
      rw [hxx ht₀ (hex ▸ hWp hx'W) (hex ▸ hWq hx'W)]
      exact h3 x'' (hWZ ht₁) hne''
    · intro pr hpr
      obtain ⟨h1, h2, h3, h4, h5⟩ := h.pairs pr hpr
      exact ⟨h1, h2, h3, h4, hdd _ _ h5⟩
    · intro d₁ hd₁
      rcases h.held d₁ hd₁ with ⟨pr, hpr, hpr'⟩ | ⟨x, hx⟩
      · exact Or.inl ⟨pr, hpr, hpr'⟩
      · rcases (hmem _).1 hx with e | e | e
        · obtain rfl : d₁ = d := Sum.inl.inj (congrArg Prod.fst e)
          exact Or.inr ⟨x₀, mem_relabel.2 ⟨_, hx₀W, (if_pos rfl).symm⟩⟩
        · exact absurd (congrArg Prod.fst e) (by simp)
        · exact Or.inr ⟨x, mem_relabel.2 ⟨_, e, (hrel _ (by simp)).symm⟩⟩
  · -- an end of a string and an end point of a box: the other end of the string takes over
    obtain ⟨hd1, hd2, hd3⟩ := h.inl d' q hqZ
    obtain ⟨-, ⟨x₀, hx₀, hx₀p⟩, hm3⟩ := h.inr m p hpZ
    have hex₀ : S.e p = x₀ := hm3 x₀ hx₀ hx₀p
    have hx₀W : (Sum.inr m, x₀) ∈ W := by
      rcases (hmem _).1 hx₀ with e | e | e
      · exact absurd (congrArg Prod.snd e) hx₀p
      · exact absurd (congrArg Prod.fst e) (by simp)
      · exact e
    have hne : S.e p ≠ q := fun hx => hWq hx₀W (hex₀.symm.trans hx)
    have honly : ∀ x, (Sum.inr m, x) ∈ W → x = x₀ := fun x hx =>
      (hm3 x (hWZ hx) (hWp hx)).symm.trans hex₀
    have hrel : ∀ t₀ : StringEnd, t₀ ≠ Sum.inr m →
        (if t₀ = Sum.inr m then (Sum.inl d' : StringEnd) else t₀) = t₀ := fun t₀ h0 => if_neg h0
    refine ⟨relabel (Sum.inr m) (Sum.inl d') W, map_snd_relabel _ _ _,
      ⟨(map_fst_relabel _ _ _).symm, (map_snd_relabel _ _ _).symm, ?_, ?_, ?_, ?_, ?_⟩⟩
    · show rd.2.2.1 = S.loops + if S.e p = q then 1 else 0
      rw [if_neg hne, h.loops, Nat.add_zero]
    · intro d₁ x hx
      obtain ⟨t₀, ht₀, e⟩ := mem_relabel.1 hx
      by_cases h0 : t₀ = Sum.inr m
      · subst h0
        rw [if_pos rfl] at e
        obtain rfl : d₁ = d' := Sum.inl.inj e
        obtain rfl : x = x₀ := honly x ht₀
        refine ⟨hd1, hd2, ?_⟩
        show detach S.e p q x = cornerPt bn d₁
        have e1 : S.e x = p := by rw [← hex₀, hinv]
        rw [hdet _ (hWp ht₀) (hWq ht₀), if_pos e1, hd3]
      · rw [if_neg h0] at e
        subst e
        obtain ⟨h1, h2, h3⟩ := h.inl d₁ x (hWZ ht₀)
        exact ⟨h1, h2, hxd d₁ ht₀ h3⟩
    · intro m₁ x hx
      obtain ⟨t₀, ht₀, e⟩ := mem_relabel.1 hx
      have h0 : t₀ ≠ Sum.inr m := by
        rintro rfl
        rw [if_pos rfl] at e
        exact absurd e (by simp)
      rw [if_neg h0] at e
      subst e
      have hmm : m₁ ≠ m := fun hh => h0 (by rw [hh])
      obtain ⟨h1, ⟨x', hx', hne'⟩, h3⟩ := h.inr m₁ x (hWZ ht₀)
      have hx'W : (Sum.inr m₁, x') ∈ W := by
        rcases (hmem _).1 hx' with e | e | e
        · exact absurd (Sum.inr.inj (congrArg Prod.fst e)) hmm
        · exact absurd (congrArg Prod.fst e) (by simp)
        · exact e
      have hex : S.e x = x' := h3 x' hx' hne'
      refine ⟨h1, ⟨x', mem_relabel.2 ⟨_, hx'W, (hrel _ h0).symm⟩, hne'⟩, fun x'' hx'' hne'' => ?_⟩
      obtain ⟨t₁, ht₁, e₁⟩ := mem_relabel.1 hx''
      have h1' : t₁ ≠ Sum.inr m := by
        rintro rfl
        rw [if_pos rfl] at e₁
        exact absurd e₁ (by simp)
      rw [if_neg h1'] at e₁
      subst e₁
      show detach S.e p q x = x''
      rw [hxx ht₀ (hex ▸ hWp hx'W) (hex ▸ hWq hx'W)]
      exact h3 x'' (hWZ ht₁) hne''
    · intro pr hpr
      obtain ⟨h1, h2, h3, h4, h5⟩ := h.pairs pr hpr
      exact ⟨h1, h2, h3, h4, hdd _ _ h5⟩
    · intro d₁ hd₁
      rcases h.held d₁ hd₁ with ⟨pr, hpr, hpr'⟩ | ⟨x, hx⟩
      · exact Or.inl ⟨pr, hpr, hpr'⟩
      · rcases (hmem _).1 hx with e | e | e
        · exact absurd (congrArg Prod.fst e) (by simp)
        · obtain rfl : d₁ = d' := Sum.inl.inj (congrArg Prod.fst e)
          exact Or.inr ⟨x₀, mem_relabel.2 ⟨_, hx₀W, (if_pos rfl).symm⟩⟩
        · exact Or.inr ⟨x, mem_relabel.2 ⟨_, e, (hrel _ (by simp)).symm⟩⟩
  · -- two ends of strings
    obtain ⟨hm1, ⟨xp, hxp, hxpp⟩, hm3⟩ := h.inr m p hpZ
    obtain ⟨-, ⟨xq, hxq, hxqq⟩, hm3'⟩ := h.inr m' q hqZ
    have hexp : S.e p = xp := hm3 xp hxp hxpp
    have hexq : S.e q = xq := hm3' xq hxq hxqq
    by_cases hmm : m = m'
    · -- the two ends of one string: it closes up
      subst hmm
      have hepq : S.e p = q := hm3 q hqZ hpq.symm
      have heqp : S.e q = p := by rw [← hepq, hinv]
      have hWe : ∀ {a : StringEnd} {x : Pt}, (a, x) ∈ W → S.e x ≠ p ∧ S.e x ≠ q := fun ha =>
        ⟨fun hx => hWq ha ((hinv _).symm.trans ((congrArg S.e hx).trans hepq)),
          fun hx => hWp ha ((hinv _).symm.trans ((congrArg S.e hx).trans heqp))⟩
      have hj : joinEnds (Sum.inr m) (Sum.inr m) (W.map Prod.fst, rd.2) =
          (W.map Prod.fst, rd.2.1, rd.2.2.1 + 1, rd.2.2.2) := by
        simp [joinEnds]
      rw [hj]
      refine ⟨W, rfl, ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩⟩
      · show rd.2.2.1 + 1 = S.loops + if S.e p = q then 1 else 0
        rw [if_pos hepq, h.loops]
      · intro d₁ x hx
        obtain ⟨h1, h2, h3⟩ := h.inl d₁ x (hWZ hx)
        exact ⟨h1, h2, hxd d₁ hx h3⟩
      · intro m₁ x hx
        obtain ⟨h1, ⟨x', hx', hne'⟩, h3⟩ := h.inr m₁ x (hWZ hx)
        have hex : S.e x = x' := h3 x' hx' hne'
        have hx'W : (Sum.inr m₁, x') ∈ W := by
          rcases (hmem _).1 hx' with e | e | e
          · exact absurd (hex.trans (congrArg Prod.snd e)) (hWe hx).1
          · exact absurd (hex.trans (congrArg Prod.snd e)) (hWe hx).2
          · exact e
        refine ⟨h1, ⟨x', hx'W, hne'⟩, fun x'' hx'' hne'' => ?_⟩
        show detach S.e p q x = x''
        rw [hxx hx (hWe hx).1 (hWe hx).2]
        exact h3 x'' (hWZ hx'') hne''
      · intro pr hpr
        obtain ⟨h1, h2, h3, h4, h5⟩ := h.pairs pr hpr
        exact ⟨h1, h2, h3, h4, hdd _ _ h5⟩
      · intro d₁ hd₁
        rcases h.held d₁ hd₁ with ⟨pr, hpr, hpr'⟩ | ⟨x, hx⟩
        · exact Or.inl ⟨pr, hpr, hpr'⟩
        · rcases (hmem _).1 hx with e | e | e
          · exact absurd (congrArg Prod.fst e) (by simp)
          · exact absurd (congrArg Prod.fst e) (by simp)
          · exact Or.inr ⟨x, e⟩
    · -- ends of two strings: they become one string
      have hxpW : (Sum.inr m, xp) ∈ W := by
        rcases (hmem _).1 hxp with e | e | e
        · exact absurd (congrArg Prod.snd e) hxpp
        · exact absurd (Sum.inr.inj (congrArg Prod.fst e)) hmm
        · exact e
      have hxqW : (Sum.inr m', xq) ∈ W := by
        rcases (hmem _).1 hxq with e | e | e
        · exact absurd (Sum.inr.inj (congrArg Prod.fst e)).symm hmm
        · exact absurd (congrArg Prod.snd e) hxqq
        · exact e
      have hne : S.e p ≠ q := fun hx => hWq hxpW (hexp.symm.trans hx)
      have honlyp : ∀ x, (Sum.inr m, x) ∈ W → x = xp := fun x hx =>
        (hm3 x (hWZ hx) (hWp hx)).symm.trans hexp
      have honlyq : ∀ x, (Sum.inr m', x) ∈ W → x = xq := fun x hx =>
        (hm3' x (hWZ hx) (hWq hx)).symm.trans hexq
      have hxpq : xp ≠ xq := fun hx => hpq (by rw [← hinv p, ← hinv q, hexp, hexq, hx])
      have e1 : S.e xp = p := by rw [← hexp, hinv]
      have e2 : S.e xq = q := by rw [← hexq, hinv]
      have hdp : detach S.e p q xp = xq := by
        rw [hdet _ (hWp hxpW) (hWq hxpW), if_pos e1, hexq]
      have hdq : detach S.e p q xq = xp := by
        rw [hdet _ (hWp hxqW) (hWq hxqW), if_neg (by rw [e2]; exact hpq.symm), if_pos e2, hexp]
      have hj : joinEnds (Sum.inr m) (Sum.inr m') (W.map Prod.fst, rd.2) =
          (replaceEnd (Sum.inr m') (Sum.inr m) (W.map Prod.fst), rd.2) := by
        simp [joinEnds, hmm]
      rw [hj]
      have hrel : ∀ t₀ : StringEnd, t₀ ≠ Sum.inr m' →
          (if t₀ = Sum.inr m' then (Sum.inr m : StringEnd) else t₀) = t₀ := fun t₀ h0 => if_neg h0
      have hmm' : (Sum.inr m : StringEnd) ≠ Sum.inr m' := fun hh => hmm (Sum.inr.inj hh)
      refine ⟨relabel (Sum.inr m') (Sum.inr m) W, map_snd_relabel _ _ _,
        ⟨(map_fst_relabel _ _ _).symm, (map_snd_relabel _ _ _).symm, ?_, ?_, ?_, ?_, ?_⟩⟩
      · show rd.2.2.1 = S.loops + if S.e p = q then 1 else 0
        rw [if_neg hne, h.loops, Nat.add_zero]
      · intro d₁ x hx
        obtain ⟨t₀, ht₀, e⟩ := mem_relabel.1 hx
        have h0 : t₀ ≠ Sum.inr m' := by
          rintro rfl
          rw [if_pos rfl] at e
          exact absurd e (by simp)
        rw [if_neg h0] at e
        subst e
        obtain ⟨h1, h2, h3⟩ := h.inl d₁ x (hWZ ht₀)
        exact ⟨h1, h2, hxd d₁ ht₀ h3⟩
      · intro m₁ x hx
        obtain ⟨t₀, ht₀, e⟩ := mem_relabel.1 hx
        -- the ends with the label `m` after the join are `xp` and `xq`
        have hlabm : ∀ x'', (Sum.inr m, x'') ∈ relabel (Sum.inr m') (Sum.inr m) W →
            x'' = xp ∨ x'' = xq := fun x'' hx'' => by
          obtain ⟨t₁, ht₁, e₁⟩ := mem_relabel.1 hx''
          by_cases h1 : t₁ = Sum.inr m'
          · subst h1
            exact Or.inr (honlyq x'' ht₁)
          · rw [if_neg h1] at e₁
            subst e₁
            exact Or.inl (honlyp x'' ht₁)
        have hxpZ' : (Sum.inr m, xp) ∈ relabel (Sum.inr m') (Sum.inr m) W :=
          mem_relabel.2 ⟨_, hxpW, (hrel _ hmm').symm⟩
        have hxqZ' : (Sum.inr m, xq) ∈ relabel (Sum.inr m') (Sum.inr m) W :=
          mem_relabel.2 ⟨_, hxqW, (if_pos rfl).symm⟩
        by_cases h0 : t₀ = Sum.inr m'
        · subst h0
          rw [if_pos rfl] at e
          obtain rfl : m₁ = m := Sum.inr.inj e
          obtain rfl : x = xq := honlyq x ht₀
          refine ⟨hm1, ⟨xp, hxpZ', hxpq⟩, fun x'' hx'' hne'' => ?_⟩
          show detach S.e p q x = x''
          rcases hlabm x'' hx'' with rfl | rfl
          · exact hdq
          · exact absurd rfl hne''
        · rw [if_neg h0] at e
          subst e
          have hm₁ : m₁ ≠ m' := fun hh => h0 (by rw [hh])
          by_cases hm₁m : m₁ = m
          · subst hm₁m
            obtain rfl : x = xp := honlyp x ht₀
            refine ⟨hm1, ⟨xq, hxqZ', hxpq.symm⟩, fun x'' hx'' hne'' => ?_⟩
            show detach S.e p q x = x''
            rcases hlabm x'' hx'' with rfl | rfl
            · exact absurd rfl hne''
            · exact hdp
          · obtain ⟨h1, ⟨x', hx', hne'⟩, h3⟩ := h.inr m₁ x (hWZ ht₀)
            have hx'W : (Sum.inr m₁, x') ∈ W := by
              rcases (hmem _).1 hx' with e | e | e
              · exact absurd (Sum.inr.inj (congrArg Prod.fst e)) hm₁m
              · exact absurd (Sum.inr.inj (congrArg Prod.fst e)) hm₁
              · exact e
            have hex : S.e x = x' := h3 x' hx' hne'
            refine ⟨h1, ⟨x', mem_relabel.2 ⟨_, hx'W, (hrel _ h0).symm⟩, hne'⟩,
              fun x'' hx'' hne'' => ?_⟩
            obtain ⟨t₁, ht₁, e₁⟩ := mem_relabel.1 hx''
            have h1' : t₁ ≠ Sum.inr m' := by
              rintro rfl
              rw [if_pos rfl] at e₁
              exact hm₁m (Sum.inr.inj e₁)
            rw [if_neg h1'] at e₁
            subst e₁
            show detach S.e p q x = x''
            rw [hxx ht₀ (hex ▸ hWp hx'W) (hex ▸ hWq hx'W)]
            exact h3 x'' (hWZ ht₁) hne''
      · intro pr hpr
        obtain ⟨h1, h2, h3, h4, h5⟩ := h.pairs pr hpr
        exact ⟨h1, h2, h3, h4, hdd _ _ h5⟩
      · intro d₁ hd₁
        rcases h.held d₁ hd₁ with ⟨pr, hpr, hpr'⟩ | ⟨x, hx⟩
        · exact Or.inl ⟨pr, hpr, hpr'⟩
        · rcases (hmem _).1 hx with e | e | e
          · exact absurd (congrArg Prod.fst e) (by simp)
          · exact absurd (congrArg Prod.fst e) (by simp)
          · exact Or.inr ⟨x, mem_relabel.2 ⟨_, e, (hrel _ (by simp)).symm⟩⟩

/-- The state after two hanging points have been cut out is well formed. -/
theorem wf_join {S : St} (hS : WF S) {Z W : List (StringEnd × Pt)} (hrow : S.row = Z.map Prod.snd)
    {t t' : StringEnd} {p q : Pt} (hperm : Z.Perm ((t, p) :: (t', q) :: W)) (n : ℕ) :
    WF ⟨detach S.e p q, W.map Prod.snd, n⟩ := by
  have hnd : (((t, p) :: (t', q) :: W).map Prod.snd).Nodup :=
    (hperm.map Prod.snd).nodup_iff.mp (hrow ▸ hS.nodup)
  simp only [List.map_cons, List.nodup_cons] at hnd
  refine ⟨hS.pairing.detach p q, hnd.2.2, fun x hx => hS.marker x ?_⟩
  rw [hrow]
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  exact List.mem_map_of_mem (f := Prod.snd)
    (hperm.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha)))

/-- An end point of a box whose mark hangs nowhere is let hang at a place of the line. -/
theorem Refines.insert {bn : List ℕ} {H : ℕ × ℕ → Prop} {rd : Reading} {S : St}
    {Zl Zr : List (StringEnd × Pt)} (h : Refines bn H rd S (Zl ++ Zr)) {d : ℕ × ℕ} {μ : Pt}
    (hd1 : d.1 < bn.length) (hd2 : d.2 < 4) (hμ : S.e μ = cornerPt bn d) :
    Refines bn (fun d' => H d' ∨ d' = d)
      (Zl.map Prod.fst ++ Sum.inl d :: Zr.map Prod.fst, rd.2)
      ⟨S.e, Zl.map Prod.snd ++ μ :: Zr.map Prod.snd, S.loops⟩ (Zl ++ (Sum.inl d, μ) :: Zr) := by
  have hmem : ∀ a, a ∈ Zl ++ (Sum.inl d, μ) :: Zr ↔ a = (Sum.inl d, μ) ∨ a ∈ Zl ++ Zr := fun a => by
    simp only [List.mem_append, List.mem_cons]
    tauto
  refine ⟨by simp, by simp, h.loops, ?_, ?_, h.pairs, ?_⟩
  · intro d₁ x hx
    rcases (hmem _).1 hx with e | hx
    · obtain rfl : d₁ = d := Sum.inl.inj (congrArg Prod.fst e)
      obtain rfl : x = μ := congrArg Prod.snd e
      exact ⟨hd1, hd2, hμ⟩
    · exact h.inl d₁ x hx
  · intro m x hx
    rcases (hmem _).1 hx with e | hx
    · exact absurd (congrArg Prod.fst e) (by simp)
    · obtain ⟨h1, ⟨x', hx', hne'⟩, h3⟩ := h.inr m x hx
      refine ⟨h1, ⟨x', (hmem _).2 (Or.inr hx'), hne'⟩, fun x'' hx'' hne'' => ?_⟩
      rcases (hmem _).1 hx'' with e | hx''
      · exact absurd (congrArg Prod.fst e) (by simp)
      · exact h3 x'' hx'' hne''
  · intro d₁ hd₁
    rcases hd₁ with hd₁ | rfl
    · rcases h.held d₁ hd₁ with hp | ⟨x, hx⟩
      · exact Or.inl hp
      · exact Or.inr ⟨x, (hmem _).2 (Or.inr hx)⟩
    · exact Or.inr ⟨μ, (hmem _).2 (Or.inl rfl)⟩

/-- A cap: the two ends of a new string hang at a place of the line, at the two legs of the
cap. -/
theorem Refines.cap {bn : List ℕ} {H : ℕ × ℕ → Prop} {rd : Reading} {S : St}
    {Zl Zr : List (StringEnd × Pt)} (h : Refines bn H rd S (Zl ++ Zr)) (hS : WF S) {m : ℕ}
    (hm : S.e (Pt.leg m false) = Pt.leg m true) :
    Refines bn H
      (Zl.map Prod.fst ++ Sum.inr rd.2.2.2.2 :: Sum.inr rd.2.2.2.2 :: Zr.map Prod.fst, rd.2.1,
        rd.2.2.1, rd.2.2.2.1, rd.2.2.2.2 + 1)
      ⟨S.e, Zl.map Prod.snd ++ Pt.leg m false :: Pt.leg m true :: Zr.map Prod.snd, S.loops⟩
      (Zl ++ (Sum.inr rd.2.2.2.2, Pt.leg m false) ::
        (Sum.inr rd.2.2.2.2, Pt.leg m true) :: Zr) := by
  have hmem : ∀ a, a ∈ Zl ++ (Sum.inr rd.2.2.2.2, Pt.leg m false) ::
      (Sum.inr rd.2.2.2.2, Pt.leg m true) :: Zr ↔ a = (Sum.inr rd.2.2.2.2, Pt.leg m false) ∨
        a = (Sum.inr rd.2.2.2.2, Pt.leg m true) ∨ a ∈ Zl ++ Zr := fun a => by
    simp only [List.mem_append, List.mem_cons]
    tauto
  have hm' : S.e (Pt.leg m true) = Pt.leg m false := by rw [← hm, hS.pairing.1]
  refine ⟨by simp, by simp, h.loops, ?_, ?_, h.pairs, ?_⟩
  · intro d₁ x hx
    rcases (hmem _).1 hx with e | e | hx
    · exact absurd (congrArg Prod.fst e) (by simp)
    · exact absurd (congrArg Prod.fst e) (by simp)
    · exact h.inl d₁ x hx
  · intro m₁ x hx
    show m₁ < rd.2.2.2.2 + 1 ∧ _
    rcases (hmem _).1 hx with e | e | hx
    · obtain rfl : m₁ = rd.2.2.2.2 := Sum.inr.inj (congrArg Prod.fst e)
      obtain rfl : x = Pt.leg m false := congrArg Prod.snd e
      refine ⟨Nat.lt_succ_self _, ⟨Pt.leg m true, (hmem _).2 (Or.inr (Or.inl rfl)), by simp⟩,
        fun x'' hx'' hne'' => ?_⟩
      rcases (hmem _).1 hx'' with e | e | hx''
      · exact absurd (congrArg Prod.snd e) hne''
      · rw [hm]
        exact (congrArg Prod.snd e).symm
      · exact absurd (h.inr _ x'' hx'').1 (lt_irrefl _)
    · obtain rfl : m₁ = rd.2.2.2.2 := Sum.inr.inj (congrArg Prod.fst e)
      obtain rfl : x = Pt.leg m true := congrArg Prod.snd e
      refine ⟨Nat.lt_succ_self _, ⟨Pt.leg m false, (hmem _).2 (Or.inl rfl), by simp⟩,
        fun x'' hx'' hne'' => ?_⟩
      rcases (hmem _).1 hx'' with e | e | hx''
      · rw [hm']
        exact (congrArg Prod.snd e).symm
      · exact absurd (congrArg Prod.snd e) hne''
      · exact absurd (h.inr _ x'' hx'').1 (lt_irrefl _)
    · obtain ⟨h1, ⟨x', hx', hne'⟩, h3⟩ := h.inr m₁ x hx
      refine ⟨Nat.lt_succ_of_lt h1, ⟨x', (hmem _).2 (Or.inr (Or.inr hx')), hne'⟩,
        fun x'' hx'' hne'' => ?_⟩
      rcases (hmem _).1 hx'' with e | e | hx''
      · exact absurd (Sum.inr.inj (congrArg Prod.fst e)) (Nat.ne_of_lt h1)
      · exact absurd (Sum.inr.inj (congrArg Prod.fst e)) (Nat.ne_of_lt h1)
      · exact h3 x'' hx'' hne''
  · intro d₁ hd₁
    rcases h.held d₁ hd₁ with hp | ⟨x, hx⟩
    · exact Or.inl hp
    · exact Or.inr ⟨x, (hmem _).2 (Or.inr (Or.inr hx))⟩

/-- The relation does not see the flags of the boxes. -/
theorem Refines.flags {bn : List ℕ} {H : ℕ × ℕ → Prop} {r : List StringEnd}
    {pr : List ((ℕ × ℕ) × (ℕ × ℕ))} {lo cp : ℕ} {fl : List Bool} {S : St}
    {Z : List (StringEnd × Pt)} (h : Refines bn H (r, pr, lo, fl, cp) S Z) (fl' : List Bool) :
    Refines bn H (r, pr, lo, fl', cp) S Z :=
  ⟨h.row, h.row', h.loops, h.inl, h.inr, h.pairs, h.held⟩

/-- The relation asks less when fewer end points of boxes have to be in a pair or to hang. -/
theorem Refines.mono {bn : List ℕ} {H H' : ℕ × ℕ → Prop} {rd : Reading} {S : St}
    {Z : List (StringEnd × Pt)} (h : Refines bn H rd S Z) (hH : ∀ d, H' d → H d) :
    Refines bn H' rd S Z :=
  ⟨h.row, h.row', h.loops, h.inl, h.inr, h.pairs, fun d hd => h.held d (hH d hd)⟩

/-- The dart at an end point of a box does not change when one more box is named. -/
theorem cornerPt_append {bn : List ℕ} (ν : ℕ) {d : ℕ × ℕ} (hd : d.1 < bn.length) :
    cornerPt (bn ++ [ν]) d = cornerPt bn d := by
  unfold cornerPt
  rw [List.getD_append _ _ _ _ hd]

/-- The darts of the box named last. -/
theorem cornerPt_length (bn : List ℕ) (ν k : ℕ) :
    cornerPt (bn ++ [ν]) (bn.length, k) = Pt.dart ν (k : ZMod 4) := by
  unfold cornerPt
  rw [List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self]
  rfl

/-- The relation persists when a name for one more box is given. -/
theorem Refines.extend {bn : List ℕ} {H : ℕ × ℕ → Prop} {rd : Reading} {S : St}
    {Z : List (StringEnd × Pt)} (h : Refines bn H rd S Z) (ν : ℕ) :
    Refines (bn ++ [ν]) H rd S Z := by
  have hlen : bn.length < (bn ++ [ν]).length := by simp
  refine ⟨h.row, h.row', h.loops, ?_, h.inr, ?_, h.held⟩
  · intro d x hx
    obtain ⟨h1, h2, h3⟩ := h.inl d x hx
    exact ⟨h1.trans hlen, h2, by rw [cornerPt_append ν h1]; exact h3⟩
  · intro p hp
    obtain ⟨h1, h2, h3, h4, h5⟩ := h.pairs p hp
    exact ⟨h1.trans hlen, h2, h3.trans hlen, h4, by
      rw [cornerPt_append ν h1, cornerPt_append ν h3]; exact h5⟩

/-- **A cup.**  When the reader and the strand state read a cup below a line with at least two
more ends than there are strings on the left of the cup, they stay in relation. -/
theorem Refines.cupStep {bn : List ℕ} {H : ℕ × ℕ → Prop} {rd : Reading} {S : St}
    {Z : List (StringEnd × Pt)} (h : Refines bn H rd S Z) (hS : WF S) {i : ℕ}
    (hi : i + 2 ≤ Z.length) :
    ∃ Z', Refines bn H (readSlice rd (i, Sum.inl false)) (Model.cupStep i S) Z' := by
  have hlen : i + 2 ≤ S.row.length := by rw [h.row', List.length_map]; exact hi
  obtain ⟨l, r, p, q, hrow, hl⟩ := exists_row_eq hlen
  obtain ⟨Zl, t, Z₁, rfl, hZl, hZ₁⟩ := exists_of_map_snd_eq_append_cons (h.row'.symm.trans hrow)
  obtain ⟨Z₀, t', Zr, rfl, hZ₀, hZr⟩ :=
    exists_of_map_snd_eq_append_cons (l := []) (by simpa using hZ₁)
  obtain rfl : Z₀ = [] := List.map_eq_nil_iff.1 hZ₀
  have hl' : (Zl.map Prod.fst).length = i := by
    rw [List.length_map, ← hl, ← hZl, List.length_map]
  have hperm : (Zl ++ (t, p) :: ([] ++ (t', q) :: Zr)).Perm ((t, p) :: (t', q) :: (Zl ++ Zr)) :=
    List.perm_middle.trans (List.Perm.cons _ List.perm_middle)
  obtain ⟨Z', -, hZ'⟩ := h.join hS hperm
  refine ⟨Z', ?_⟩
  have e1 : readSlice rd (i, Sum.inl false) = joinEnds t t' ((Zl ++ Zr).map Prod.fst, rd.2) := by
    rw [readSlice_cup_of_row (l := Zl.map Prod.fst) (r := Zr.map Prod.fst) (t := t) (t' := t')
      (by rw [h.row]; simp) hl', List.map_append]
  have e2 : Model.cupStep i S =
      ⟨detach S.e p q, (Zl ++ Zr).map Prod.snd, S.loops + if S.e p = q then 1 else 0⟩ := by
    rw [cupStep_of_row hrow hl, List.map_append, hZl, hZr]
  rw [e1, e2]
  exact hZ'

/-- **A cap.**  When the reader and the strand state read a cap with a fresh name, they stay in
relation. -/
theorem Refines.capStep {bn : List ℕ} {H : ℕ × ℕ → Prop} {rd : Reading} {S : St}
    {Z : List (StringEnd × Pt)} (h : Refines bn H rd S Z) (hS : WF S) {m i : ℕ}
    (hi : i ≤ Z.length) (hf : Fresh S (m, i, Sum.inl true)) :
    ∃ Z', Refines bn H (readSlice rd (i, Sum.inl true)) (Model.capStep m i S) Z' := by
  have hZ : Z = Z.take i ++ Z.drop i := (List.take_append_drop i Z).symm
  have hl : (Z.take i).length = i := by rw [List.length_take]; omega
  have hm : S.e (Pt.leg m false) = Pt.leg m true := (hf _ ⟨false, rfl⟩).1
  rw [hZ] at h
  refine ⟨Z.take i ++ (Sum.inr rd.2.2.2.2, Pt.leg m false) ::
    (Sum.inr rd.2.2.2.2, Pt.leg m true) :: Z.drop i, ?_⟩
  have e1 := readSlice_cap_of_row (rd := rd) (i := i) (l := (Z.take i).map Prod.fst)
    (r := (Z.drop i).map Prod.fst) (by rw [h.row, List.map_append])
    (by rw [List.length_map]; exact hl)
  have e2 := capStep_of_row (S := S) (i := i) (l := (Z.take i).map Prod.snd)
    (r := (Z.drop i).map Prod.snd) m (by rw [h.row', List.map_append])
    (by rw [List.length_map]; exact hl)
  rw [e1, e2]
  exact h.cap hS hm

/-- Cutting a row point out with the mark of an end point of a box does not change the partner
of another mark of the box whose partner is its dart. -/
theorem detach_mark {e : Pt → Pt} (he : IsPairing e) {c : ℕ} {k j : ZMod 4} {p : Pt}
    (hkj : k ≠ j) (hk : e (Pt.mark c k) = Pt.dart c k) (hpk : p ≠ Pt.mark c k)
    (hpd : ∀ c' k', p ≠ Pt.dart c' k') :
    detach e (Pt.mark c j) p (Pt.mark c k) = Pt.dart c k := by
  rw [detach_apply_of_ne_of_ne he.1 (fun h => hkj (Pt.mark.inj h).2) (fun h => hpk h.symm)
    (by rw [hk]; exact fun h => nomatch h) (by rw [hk]; exact fun h => hpd _ _ h.symm), hk]

/-- **Attaching an end point of a box.**  When the reader joins the end point `d` of a box to
the end `t` that hangs at the point `p`, and the strand state cuts `p` out with the mark `μ` of
the dart of `d`, the two stay in relation. -/
theorem Refines.attach {bn : List ℕ} {H : ℕ × ℕ → Prop} {rd : Reading} {S : St}
    {Zl Zr : List (StringEnd × Pt)} {t : StringEnd} {p : Pt}
    (h : Refines bn H rd S (Zl ++ (t, p) :: Zr)) (hS : WF S) {d : ℕ × ℕ} {μ : Pt}
    (hd1 : d.1 < bn.length) (hd2 : d.2 < 4) (hμ : S.e μ = cornerPt bn d) (hμrow : μ ∉ S.row)
    (hμd : ∀ c k, μ ≠ Pt.dart c k) :
    ∃ Z', Z'.map Prod.snd = (Zl ++ Zr).map Prod.snd ∧
      WF ⟨detach S.e μ p, (Zl ++ Zr).map Prod.snd, S.loops⟩ ∧
      Refines bn (fun d' => H d' ∨ d' = d)
        (joinEnds (Sum.inl d) t ((Zl ++ Zr).map Prod.fst, rd.2))
        ⟨detach S.e μ p, (Zl ++ Zr).map Prod.snd, S.loops⟩ Z' := by
  have h1 := Refines.insert (Zl := []) (Zr := Zl ++ (t, p) :: Zr) h hd1 hd2 hμ
  have hrow : S.row = (Zl ++ (t, p) :: Zr).map Prod.snd := h.row'
  have hS1 : WF ⟨S.e, ([] : List (StringEnd × Pt)).map Prod.snd ++
      μ :: (Zl ++ (t, p) :: Zr).map Prod.snd, S.loops⟩ :=
    ⟨hS.pairing, List.nodup_cons.2 ⟨hrow ▸ hμrow, hrow ▸ hS.nodup⟩, fun x hx c k => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hμd c k
      · exact hS.marker x (hrow ▸ hx) c k⟩
  have hperm : ([] ++ (Sum.inl d, μ) :: (Zl ++ (t, p) :: Zr)).Perm
      ((Sum.inl d, μ) :: (t, p) :: (Zl ++ Zr)) := List.Perm.cons _ List.perm_middle
  obtain ⟨Z', hZ', hR⟩ := h1.join hS1 hperm
  have hp : p ∈ S.row := by rw [hrow]; simp
  have hne : S.e μ ≠ p := fun hx => hS.marker p hp _ _ (hx.symm.trans hμ)
  have hw := wf_join hS1 rfl hperm S.loops
  refine ⟨Z', hZ', hw, ?_⟩
  have e : (⟨detach S.e μ p, (Zl ++ Zr).map Prod.snd, S.loops + if S.e μ = p then 1 else 0⟩ : St) =
      ⟨detach S.e μ p, (Zl ++ Zr).map Prod.snd, S.loops⟩ := by rw [if_neg hne, Nat.add_zero]
  rw [← e]
  exact hR

/-- The reader at a box: the two upper end points are attached, the two lower end points hang, and
the flag of the box is added. -/
theorem readBox_eq (b : Bool) (i : ℕ) (rd : Reading) :
    readBox b i rd =
      ((attach (Sum.inl (rd.2.2.2.1.length, 3)) i
          (attach (Sum.inl (rd.2.2.2.1.length, 0)) i rd)).1.take i ++
        Sum.inl (rd.2.2.2.1.length, 1) :: Sum.inl (rd.2.2.2.1.length, 2) ::
          (attach (Sum.inl (rd.2.2.2.1.length, 3)) i
            (attach (Sum.inl (rd.2.2.2.1.length, 0)) i rd)).1.drop i,
        (attach (Sum.inl (rd.2.2.2.1.length, 3)) i
          (attach (Sum.inl (rd.2.2.2.1.length, 0)) i rd)).2.1,
        (attach (Sum.inl (rd.2.2.2.1.length, 3)) i
          (attach (Sum.inl (rd.2.2.2.1.length, 0)) i rd)).2.2.1,
        (attach (Sum.inl (rd.2.2.2.1.length, 3)) i
          (attach (Sum.inl (rd.2.2.2.1.length, 0)) i rd)).2.2.2.1 ++ [b],
        (attach (Sum.inl (rd.2.2.2.1.length, 3)) i
          (attach (Sum.inl (rd.2.2.2.1.length, 0)) i rd)).2.2.2.2) :=
  rfl

/-- **A box.**  When the reader and the strand state read a box with a fresh name below a line
with at least two more ends than there are strings on the left of the box, they stay in
relation, the box being the last of the boxes read. -/
theorem Refines.boxStep {bn : List ℕ} {rd : Reading} {S : St} {Z : List (StringEnd × Pt)}
    (h : Refines bn (fun d => d.1 < bn.length ∧ d.2 < 4) rd S Z) (hS : WF S) {c i : ℕ}
    (hi : i + 2 ≤ Z.length) (hn : rd.2.2.2.1.length = bn.length)
    (hf : ∀ k : ZMod 4, S.e (Pt.mark c k) = Pt.dart c k ∧ Pt.mark c k ∉ S.row) (b : Bool) :
    ∃ Z', Refines (bn ++ [c]) (fun d => d.1 < (bn ++ [c]).length ∧ d.2 < 4) (readBox b i rd)
      (Model.boxStep c i S) Z' := by
  have hlen : i + 2 ≤ S.row.length := by rw [h.row', List.length_map]; exact hi
  obtain ⟨l, r, p, q, hrow, hl⟩ := exists_row_eq hlen
  obtain ⟨Zl, t, Z₁, rfl, hZl, hZ₁⟩ := exists_of_map_snd_eq_append_cons (h.row'.symm.trans hrow)
  obtain ⟨Z₀, t', Zr, rfl, hZ₀, hZr⟩ :=
    exists_of_map_snd_eq_append_cons (l := []) (by simpa using hZ₁)
  obtain rfl : Z₀ = [] := List.map_eq_nil_iff.1 hZ₀
  have hpS : p ∈ S.row := by rw [hrow]; simp
  have hqS : q ∈ S.row := by rw [hrow]; simp
  have hpq : p ≠ q := by
    have := hS.nodup
    rw [hrow] at this
    have h2 := (List.nodup_append.1 this).2.1
    exact (List.nodup_cons.1 h2).1 ∘ fun e => by rw [e]; exact List.mem_cons_self
  have hpm : ∀ k : ZMod 4, p ≠ Pt.mark c k := fun k e => (hf k).2 (e ▸ hpS)
  have hqm : ∀ k : ZMod 4, q ≠ Pt.mark c k := fun k e => (hf k).2 (e ▸ hqS)
  have hpd : ∀ c' k', p ≠ Pt.dart c' k' := hS.marker p hpS
  have hqd : ∀ c' k', q ≠ Pt.dart c' k' := hS.marker q hqS
  have hlenbn : bn.length < (bn ++ [c]).length := by simp
  -- one more name
  have h0 := h.extend c
  -- the upper left end point
  obtain ⟨Z1, hZ1, hS2, hR1⟩ := Refines.attach (Zl := Zl) (Zr := [] ++ (t', q) :: Zr) (t := t)
    (p := p) (d := (bn.length, 0)) (μ := Pt.mark c 0) h0 hS hlenbn (by norm_num)
    (by rw [cornerPt_length]; exact_mod_cast (hf 0).1) (hf 0).2 (fun _ _ e => nomatch e)
  obtain ⟨Zl₁, t'', Zr₁, rfl, hZl₁, hZr₁⟩ := exists_of_map_snd_eq_append_cons
    (l := Zl.map Prod.snd) (q := q) (r := Zr.map Prod.snd) (by rw [hZ1]; simp)
  -- the upper right end point
  have hm3 : detach S.e (Pt.mark c 0) p (Pt.mark c 3) = cornerPt (bn ++ [c]) (bn.length, 3) := by
    rw [cornerPt_length, detach_mark hS.pairing (by decide) (hf 3).1 (hpm 3) hpd]
    norm_cast
  have hm3row : Pt.mark c 3 ∉ (Zl ++ ([] ++ (t', q) :: Zr)).map Prod.snd := fun hx => (hf 3).2 (by
    rw [h.row']
    simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons,
      List.nil_append] at hx ⊢
    tauto)
  obtain ⟨Z2, hZ2, -, hR2⟩ := Refines.attach (Zl := Zl₁) (Zr := Zr₁) (t := t'') (p := q)
    (d := (bn.length, 3)) (μ := Pt.mark c 3) hR1 hS2 hlenbn (by norm_num) hm3 hm3row
    (fun _ _ e => nomatch e)
  obtain ⟨A, B, rfl, hA, hB⟩ := List.map_eq_append_iff.1
    (hZ2.trans (List.map_append (f := Prod.snd) (l₁ := Zl₁) (l₂ := Zr₁)))
  -- the two lower end points
  have hE2 := hS2.pairing
  have hmk : ∀ k : ZMod 4, k ≠ 0 → k ≠ 3 →
      detach (detach S.e (Pt.mark c 0) p) (Pt.mark c 3) q (Pt.mark c k) = Pt.dart c k :=
    fun k hk0 hk3 => detach_mark hE2 hk3
      (detach_mark hS.pairing hk0 (hf k).1 (hpm k) hpd) (hqm k) hqd
  have hI1 := Refines.insert (Zl := A) (Zr := B) (d := (bn.length, 2)) (μ := Pt.mark c 2) hR2
    hlenbn (by norm_num) (by
      rw [cornerPt_length]
      exact_mod_cast hmk 2 (by decide) (by decide))
  have hI2 := Refines.insert (Zl := A) (Zr := (Sum.inl (bn.length, 2), Pt.mark c 2) :: B)
    (d := (bn.length, 1)) (μ := Pt.mark c 1) hI1 hlenbn (by norm_num) (by
      rw [cornerPt_length]
      exact_mod_cast hmk 1 (by decide) (by decide))
  -- the reader
  have hli : (Zl.map Prod.fst).length = i := by
    rw [List.length_map, ← hl, ← hZl, List.length_map]
  have ha1 : BMW.attach (Sum.inl (bn.length, 0)) i rd =
      joinEnds (Sum.inl (bn.length, 0)) t ((Zl ++ ([] ++ (t', q) :: Zr)).map Prod.fst, rd.2) := by
    rw [attach_of_row (l := Zl.map Prod.fst) (r := (([] ++ (t', q) :: Zr)).map Prod.fst) (t' := t)
      (by rw [h.row]; simp) hli, ← List.map_append]
  have hli₁ : (Zl₁.map Prod.fst).length = i := by
    rw [List.length_map, ← hl, ← hZl, ← hZl₁, List.length_map]
  have ha2 : BMW.attach (Sum.inl (bn.length, 3)) i
      (joinEnds (Sum.inl (bn.length, 0)) t ((Zl ++ ([] ++ (t', q) :: Zr)).map Prod.fst, rd.2)) =
      joinEnds (Sum.inl (bn.length, 3)) t'' ((Zl₁ ++ Zr₁).map Prod.fst,
        (joinEnds (Sum.inl (bn.length, 0)) t
          ((Zl ++ ([] ++ (t', q) :: Zr)).map Prod.fst, rd.2)).2) := by
    rw [attach_of_row (l := Zl₁.map Prod.fst) (r := Zr₁.map Prod.fst) (t' := t'')
      (by rw [hR1.row]; simp) hli₁, ← List.map_append]
  have hlA : (A.map Prod.fst).length = i := by
    rw [List.length_map, ← hl, ← hZl, ← hZl₁, ← hA, List.length_map]
  have e1 : readBox b i rd = (A.map Prod.fst ++ Sum.inl (bn.length, 1) ::
      Sum.inl (bn.length, 2) :: B.map Prod.fst,
      (joinEnds (Sum.inl (bn.length, 3)) t'' ((Zl₁ ++ Zr₁).map Prod.fst,
        (joinEnds (Sum.inl (bn.length, 0)) t
          ((Zl ++ ([] ++ (t', q) :: Zr)).map Prod.fst, rd.2)).2)).2.1,
      (joinEnds (Sum.inl (bn.length, 3)) t'' ((Zl₁ ++ Zr₁).map Prod.fst,
        (joinEnds (Sum.inl (bn.length, 0)) t
          ((Zl ++ ([] ++ (t', q) :: Zr)).map Prod.fst, rd.2)).2)).2.2.1,
      (joinEnds (Sum.inl (bn.length, 3)) t'' ((Zl₁ ++ Zr₁).map Prod.fst,
        (joinEnds (Sum.inl (bn.length, 0)) t
          ((Zl ++ ([] ++ (t', q) :: Zr)).map Prod.fst, rd.2)).2)).2.2.2.1 ++ [b],
      (joinEnds (Sum.inl (bn.length, 3)) t'' ((Zl₁ ++ Zr₁).map Prod.fst,
        (joinEnds (Sum.inl (bn.length, 0)) t
          ((Zl ++ ([] ++ (t', q) :: Zr)).map Prod.fst, rd.2)).2)).2.2.2.2) := by
    rw [readBox_eq, hn, ha1, ha2, hR2.row, List.map_append, List.take_left' hlA,
      List.drop_left' hlA]
  -- the strand state
  have e2 : Model.boxStep c i S = ⟨detach (detach S.e (Pt.mark c 0) p) (Pt.mark c 3) q,
      A.map Prod.snd ++ Pt.mark c 1 :: Pt.mark c 2 :: B.map Prod.snd, S.loops⟩ := by
    rw [boxStep_of_row c hrow hl, detach_comm hS.pairing.1 hS.pairing.2 (hpm 0),
      detach_comm hE2.1 hE2.2 (hqm 3), hA, hB, hZl₁, hZr₁, hZl, hZr]
  rw [e1, e2]
  refine ⟨A ++ (Sum.inl (bn.length, 1), Pt.mark c 1) :: (Sum.inl (bn.length, 2), Pt.mark c 2) :: B,
    Refines.flags (hI2.mono ?_) _⟩
  rintro ⟨d1, d2⟩ ⟨h1, h2⟩
  simp only [List.length_append, List.length_singleton] at h1
  by_cases hd : d1 < bn.length
  · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hd, h2⟩)))
  · obtain rfl : d1 = bn.length := by omega
    interval_cases d2 <;> simp


/-! ### Reading a list of slices -/

/-- Attaching an end does not change the flags of the boxes or the number of caps. -/
theorem attach_snd (t : StringEnd) (i : ℕ) (rd : Reading) :
    (attach t i rd).2.2.2 = rd.2.2.2 := by
  unfold attach
  split
  · rfl
  · exact joinEnds_snd _ _ _

/-- Reading a slice adds the flag of the slice, if it is a box, to the flags of the boxes. -/
theorem flags_readSlice (rd : Reading) (g : Slice Label) :
    (readSlice rd g).2.2.2.1 = rd.2.2.2.1 ++ boxFlags [g] := by
  obtain ⟨i, (_ | _) | ⟨k, lab⟩⟩ := g
  · have e : boxFlags [((i, Sum.inl false) : Slice Label)] = [] := rfl
    rw [e, List.append_nil]
    simp only [readSlice]
    split
    · exact congrArg Prod.fst (joinEnds_snd _ _ _)
    · rfl
  · exact (List.append_nil _).symm
  · cases lab
    · show (readBox true i rd).2.2.2.1 = rd.2.2.2.1 ++ [true]
      rw [readBox_eq]
      show (attach _ i (attach _ i rd)).2.2.2.1 ++ [true] = _
      rw [attach_snd, attach_snd]
    · show (readBox false i rd).2.2.2.1 = rd.2.2.2.1 ++ [false]
      rw [readBox_eq]
      show (attach _ i (attach _ i rd)).2.2.2.1 ++ [false] = _
      rw [attach_snd, attach_snd]

/-- The flags of the boxes of a list of slices, one slice at a time. -/
theorem boxFlags_cons (g : Slice Label) (w : List (Slice Label)) :
    boxFlags (g :: w) = boxFlags [g] ++ boxFlags w := by
  obtain ⟨i, (_ | _) | ⟨k, lab⟩⟩ := g
  · rfl
  · rfl
  · cases lab <;> rfl

/-- Reading a list of slices adds the flags of its boxes to the flags of the boxes. -/
theorem flags_foldl (w : List (Slice Label)) (rd : Reading) :
    (w.foldl readSlice rd).2.2.2.1 = rd.2.2.2.1 ++ boxFlags w := by
  induction w generalizing rd with
  | nil => exact (List.append_nil _).symm
  | cons g w ih =>
    rw [List.foldl_cons, ih, flags_readSlice, List.append_assoc, ← boxFlags_cons]

/-- **The reader and the strand state read the same network.**  When the reader and the strand
state are in relation above a line, and a list of slices with fresh and admissible names that
fits below the line is read by both, they are in relation below it; the boxes of the list are
named after the boxes above the line. -/
theorem Refines.runWord {s : Bool} {nw : List (ℕ × Slice Label)} :
    ∀ {a b : ℕ} {bn : List ℕ} {rd : Reading} {S : St} {Z : List (StringEnd × Pt)},
      Refines bn (fun d => d.1 < bn.length ∧ d.2 < 4) rd S Z → WF S →
      rd.2.2.2.1.length = bn.length → Z.length = a → (∀ ng ∈ nw, Fresh S ng) → Admissible nw →
      Valid s a (nw.map Prod.snd) b →
      ∃ Z', Refines (bn ++ boxNames nw) (fun d => d.1 < (bn ++ boxNames nw).length ∧ d.2 < 4)
        ((nw.map Prod.snd).foldl readSlice rd) (Model.runWord nw S) Z' ∧
        ((nw.map Prod.snd).foldl readSlice rd).2.2.2.1.length = (bn ++ boxNames nw).length := by
  induction nw with
  | nil =>
    intro a b bn rd S Z h _ hn _ _ _ _
    refine ⟨Z, ?_, ?_⟩
    · rw [show boxNames [] = [] from rfl, List.append_nil]
      exact h
    · rw [show boxNames [] = [] from rfl, List.append_nil]
      exact hn
  | cons ng nw ih =>
    intro a b bn rd S Z h hS hn hZ hf hadm hv
    rw [Admissible, List.pairwise_cons] at hadm
    obtain ⟨hfit, hv'⟩ := hv
    have hrow : S.row.length = a := by rw [h.row', List.length_map, hZ]
    have hS' : WF (Model.step S ng) := hS.step fun x hx => (hf ng List.mem_cons_self x hx).2
    have hf' : ∀ ng' ∈ nw, Fresh (Model.step S ng) ng' := fun ng' h' =>
      Fresh.step hS (hf ng' (List.mem_cons_of_mem _ h')) (hadm.1 ng' h')
    have hlen : ∀ {Z' : List (StringEnd × Pt)}, (Model.step S ng).row = Z'.map Prod.snd →
        Z'.length = a - ng.2.top + ng.2.bot := fun hZ' => by
      rw [← length_row_step ng hfit hrow, hZ', List.length_map]
    have hfl := flags_readSlice rd ng.2
    have hfng := hf ng List.mem_cons_self
    obtain ⟨ν, i, (_ | _) | ⟨k, lab⟩⟩ := ng
    · -- a cup
      have hi : i + 2 ≤ Z.length := by rw [hZ]; exact hfit
      obtain ⟨Z', hZ'⟩ := h.cupStep hS hi
      exact ih hZ' hS' (by rw [hfl]; simpa [boxFlags] using hn) (hlen hZ'.row') hf' hadm.2 hv'
    · -- a cap
      have hi : i ≤ Z.length := by rw [hZ]; exact hfit
      obtain ⟨Z', hZ'⟩ := h.capStep hS hi hfng
      exact ih hZ' hS' (by rw [hfl]; simpa [boxFlags] using hn) (hlen hZ'.row') hf' hadm.2 hv'
    · -- a box
      have hi : i + 2 ≤ Z.length := by
        rw [hZ]
        cases lab <;> exact hfit.1
      have hmk : ∀ j : ZMod 4, S.e (Pt.mark ν j) = Pt.dart ν j ∧ Pt.mark ν j ∉ S.row :=
        fun j => hfng (Pt.mark ν j) ⟨j, rfl⟩
      have key : ∀ b' : Bool, readSlice rd (i, Sum.inr ⟨k, lab⟩) = readBox b' i rd →
          ∃ Z', Refines (bn ++ boxNames ((ν, i, Sum.inr ⟨k, lab⟩) :: nw))
            (fun d => d.1 < (bn ++ boxNames ((ν, i, Sum.inr ⟨k, lab⟩) :: nw)).length ∧ d.2 < 4)
            ((((ν, i, Sum.inr ⟨k, lab⟩) :: nw).map Prod.snd).foldl readSlice rd)
            (Model.runWord ((ν, i, Sum.inr ⟨k, lab⟩) :: nw) S) Z' ∧
            ((((ν, i, Sum.inr ⟨k, lab⟩) :: nw).map Prod.snd).foldl readSlice rd).2.2.2.1.length =
              (bn ++ boxNames ((ν, i, Sum.inr ⟨k, lab⟩) :: nw)).length := fun b' hb' => by
        obtain ⟨Z', hZ'⟩ := h.boxStep hS hi hn hmk b'
        have hn' : (readBox b' i rd).2.2.2.1.length = (bn ++ [ν]).length := by
          rw [← hb', hfl]
          cases lab <;> simp [boxFlags, hn]
        have := ih (rd := readBox b' i rd) hZ' hS' hn' (hlen hZ'.row') hf' hadm.2 hv'
        rw [show boxNames ((ν, i, Sum.inr ⟨k, lab⟩) :: nw) = ν :: boxNames nw from rfl,
          List.append_cons, List.map_cons, List.foldl_cons, hb']
        exact this
      cases lab
      · exact key true rfl
      · exact key false rfl

/-! ### A reading without hanging ends -/

/-- The point of a dart of a code is the dart at the end point of its box. -/
theorem cornerPt_val (bn : List ℕ) {n : ℕ} (d : Fin n × ZMod 4) :
    cornerPt bn (d.1.1, d.2.val) = pt bn d := by
  unfold cornerPt pt
  rw [ZMod.natCast_zmod_val]

/-- The partner of a dart in a list of pairs, in terms of the first pair in which it is. -/
theorem partner_eq (n : ℕ) (P : List ((ℕ × ℕ) × (ℕ × ℕ))) (d : Fin n × ZMod 4) :
    partner n P d =
      (P.find? fun p => p.1 = (d.1.1, d.2.val) ∨ p.2 = (d.1.1, d.2.val)).elim d fun p =>
        if p.1 = (d.1.1, d.2.val) then
          if h : p.2.1 < n then (⟨p.2.1, h⟩, (p.2.2 : ZMod 4)) else d
        else
          if h : p.1.1 < n then (⟨p.1.1, h⟩, (p.1.2 : ZMod 4)) else d := by
  delta partner
  change _ = Option.elim (List.find? (fun p => decide (p.1 = (d.1.1, Fin.val (n := 4) d.2) ∨
    p.2 = (d.1.1, Fin.val (n := 4) d.2))) P) d _
  generalize List.find? _ P = o
  cases o <;> rfl

/-- When the pairs of a reading are pairs of a pairing and every end point of a box is in a
pair, the partner of a dart in the list of pairs is its partner in the pairing. -/
theorem e_dart_eq_partner {bn : List ℕ} {e : Pt → Pt} (he : IsPairing e) {n : ℕ}
    {P : List ((ℕ × ℕ) × (ℕ × ℕ))}
    (hP : ∀ p ∈ P, p.1.1 < n ∧ p.1.2 < 4 ∧ p.2.1 < n ∧ p.2.2 < 4 ∧
      e (cornerPt bn p.1) = cornerPt bn p.2)
    (hheld : ∀ d : ℕ × ℕ, d.1 < n ∧ d.2 < 4 → ∃ p ∈ P, p.1 = d ∨ p.2 = d) (d : Fin n × ZMod 4) :
    e (pt bn d) = pt bn (partner n P d) := by
  obtain ⟨p₀, hp₀, hp₀'⟩ := hheld (d.1.1, d.2.val) ⟨d.1.2, ZMod.val_lt d.2⟩
  rcases hfind : P.find? (fun p => p.1 = (d.1.1, d.2.val) ∨ p.2 = (d.1.1, d.2.val)) with _ | p
  · have h0 := List.find?_eq_none.1 hfind p₀ hp₀
    exact absurd (decide_eq_true hp₀') h0
  · have hpP : p ∈ P := List.mem_of_find?_eq_some hfind
    have hpd : p.1 = (d.1.1, d.2.val) ∨ p.2 = (d.1.1, d.2.val) := by
      have := List.find?_some hfind
      exact of_decide_eq_true this
    obtain ⟨h1, h2, h3, h4, h5⟩ := hP p hpP
    by_cases hp1 : p.1 = (d.1.1, d.2.val)
    · have hpart : partner n P d = (⟨p.2.1, h3⟩, (p.2.2 : ZMod 4)) := by
        rw [partner_eq, hfind]
        simp only [Option.elim, if_pos hp1, dif_pos h3]
      rw [hpart, ← cornerPt_val, ← hp1, h5]
      rfl
    · have hp2 : p.2 = (d.1.1, d.2.val) := hpd.resolve_left hp1
      have hpart : partner n P d = (⟨p.1.1, h1⟩, (p.1.2 : ZMod 4)) := by
        rw [partner_eq, hfind]
        simp only [Option.elim, if_neg hp1, dif_pos h1]
      rw [hpart, ← cornerPt_val, ← hp2, ← h5, he.1]
      rfl

/-- The reading `rd` has the arcs of the strand state `S`, its boxes being named by the list
`bn`: the partners of the darts in the pairs of the reading form a pairing of the darts, the
partner of the point of a dart in `S` is the point of the partner of the dart in the reading, and
the closed strings without boxes are counted alike. -/
structure Reads (bn : List ℕ) (rd : Reading) (S : St) : Prop where
  num : rd.2.2.2.1.length = bn.length
  edge : ∀ d : Fin rd.2.2.2.1.length × ZMod 4,
    S.e (pt bn d) = pt bn (partner rd.2.2.2.1.length rd.2.1 d)
  loops : rd.2.2.1 = S.loops
  partner_partner : ∀ d, partner rd.2.2.2.1.length rd.2.1 (partner rd.2.2.2.1.length rd.2.1 d) = d
  partner_ne : ∀ d, partner rd.2.2.2.1.length rd.2.1 d ≠ d

/-- **The pairs of a reading without hanging ends.**  When the reader and the strand state are
in relation and no end hangs, the reading has the arcs of the strand state. -/
theorem Refines.reads {bn : List ℕ} {rd : Reading} {S : St}
    (h : Refines bn (fun d => d.1 < bn.length ∧ d.2 < 4) rd S []) (hS : WF S) (hnd : bn.Nodup)
    (hn : rd.2.2.2.1.length = bn.length) : Reads bn rd S := by
  have hP : ∀ p ∈ rd.2.1, p.1.1 < rd.2.2.2.1.length ∧ p.1.2 < 4 ∧ p.2.1 < rd.2.2.2.1.length ∧
      p.2.2 < 4 ∧ S.e (cornerPt bn p.1) = cornerPt bn p.2 := by
    rw [hn]
    exact h.pairs
  have hheld : ∀ d : ℕ × ℕ, d.1 < rd.2.2.2.1.length ∧ d.2 < 4 →
      ∃ p ∈ rd.2.1, p.1 = d ∨ p.2 = d := fun d hd => by
    rw [hn] at hd
    rcases h.held d hd with hp | ⟨x, hx⟩
    · exact hp
    · exact absurd hx List.not_mem_nil
  have hedge := e_dart_eq_partner hS.pairing hP hheld
  refine ⟨hn, hedge, h.loops, fun d => pt_injective hnd hn.le ?_, fun d hd => ?_⟩
  · rw [← hedge, ← hedge, hS.pairing.1]
  · have := hedge d
    rw [hd] at this
    exact hS.pairing.2 _ this

/-- **The reading of a closed network has the arcs of its strand state**, for every admissible
choice of names: its boxes are the boxes of the network, in the order in which they are read,
the partner of an end point of a box is where the string of the network at this end point ends,
and its closed strings without boxes are those of the network. -/
theorem reads_foldl_readSlice {s : Bool} {nw : List (ℕ × Slice Label)}
    (hadm : Admissible nw) (hv : Valid s 0 (nw.map Prod.snd) 0) :
    Reads (boxNames nw) ((nw.map Prod.snd).foldl readSlice ([], [], 0, [], 0))
      (runWord nw init) := by
  have h0 : Refines [] (fun d => d.1 < ([] : List ℕ).length ∧ d.2 < 4) ([], [], 0, [], 0)
      init [] :=
    ⟨rfl, rfl, rfl, fun _ _ h => absurd h List.not_mem_nil, fun _ _ h => absurd h List.not_mem_nil,
      fun _ h => absurd h List.not_mem_nil, fun d hd => absurd hd.1 (Nat.not_lt_zero _)⟩
  obtain ⟨Z, hZ, hn⟩ := Refines.runWord h0 wf_init rfl rfl (fun ng _ => fresh_init ng) hadm hv
  rw [List.nil_append] at hZ hn
  have hlen : (runWord nw init).row.length = 0 := length_row_run hv rfl
  obtain rfl : Z = [] := by
    rw [hZ.row', List.length_map] at hlen
    exact List.eq_nil_of_length_eq_zero hlen
  exact hZ.reads (wf_runWord_init hadm) (nodup_boxNames hadm) hn

end Model

end BMW

end PlanarAlgebraB
