/-
Words of planar diagrams with one hole, read as annular Temperley–Lieb tangles.
-/
import Canon.Lemmas.Autonomous.Sweep.Basic
import Canon.Lemmas.PlanarAlgebra.AnnularTL.GluingIsotopy

/-!
# Words with a hole and marks

The sweep of a polygonal diagram is a word of cups, caps and boxes.  Here the boxes are a hole with
`j` strings above and below it, and marks: boxes on a single string which stand for nothing.  When
the marks and the labels of the strings are forgotten, the word is a list of slices, and words with
the same class give isotopic annular Temperley–Lieb tangles.

## Main definitions

* `ComparisonTheorems.AnnularIsotopy.holeSig j`: the signature of one string, the holes and the marks.
* `ComparisonTheorems.AnnularIsotopy.plain`: the list of slices of a word.

## Main results

* `ComparisonTheorems.AnnularIsotopy.exists_isIsotopic_of_eqv`: words with the same class give isotopic
  tangles.
-/

namespace ComparisonTheorems.AnnularIsotopy

open Autonomous Autonomous.WordCat PlanarAlgebraB AnnularTL

/-- A slice of an annular Temperley–Lieb tangle: a cup, a cap or the hole. -/
abbrev HSlice : Type := Slice (Holed fun _ => Empty)

/-! ### The signature -/

/-- The object term of one wire with the winding number `n`. -/
def wireTerm : ℤ → ObjTerm Unit
  | .ofNat n => ObjTerm.rightDual^[n] (.var ())
  | .negSucc n => ObjTerm.leftDual^[n + 1] (.var ())

/-- The wires of the object term of one wire. -/
theorem wires_wireTerm (n : ℤ) : (wireTerm n).wires = [((), n)] := by
  have hr : ∀ k : ℕ, (ObjTerm.rightDual^[k] (.var () : ObjTerm Unit)).wires = [((), (k : ℤ))] := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ObjTerm.wires, ih]
      simp
  have hl : ∀ k : ℕ, (ObjTerm.leftDual^[k] (.var () : ObjTerm Unit)).wires = [((), -(k : ℤ))] := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ObjTerm.wires, ih]
      simp
      omega
  cases n with
  | ofNat n => exact hr n
  | negSucc n =>
    refine (hl (n + 1)).trans ?_
    simp [Int.negSucc_eq]

/-- The object term of a row of wires with the winding numbers `l`. -/
def rowTerm : List ℤ → ObjTerm Unit
  | [] => .unit
  | n :: l => .tensor (wireTerm n) (rowTerm l)

/-- The wires of the object term of a row of wires. -/
theorem wires_rowTerm (l : List ℤ) : (rowTerm l).wires = l.map fun n => ((), n) := by
  induction l with
  | nil => rfl
  | cons n l ih => rw [rowTerm, ObjTerm.wires, wires_wireTerm, ih]; rfl

/-- The signature with one object variable whose morphism variables are the holes with `j` wires on
both sides and the marks, with one wire on both sides, for all winding numbers of these wires. -/
abbrev holeSig (j : ℕ) : Signature.{0} where
  Obj := Unit
  Mor := {p : List ℤ × List ℤ // p.1.length = j ∧ p.2.length = j} ⊕ ℤ × ℤ
  dom := Sum.elim (fun p => rowTerm p.1.1) fun p => wireTerm p.1
  cod := Sum.elim (fun p => rowTerm p.1.2) fun p => wireTerm p.2

variable {j : ℕ}

/-- What a generator looks like: a cup, a cap, the hole, or nothing for a mark. The coevaluation has
both its wires after it, so that it is a cap of the tangle. -/
def kind (j : ℕ) : Gen (holeSig j).wordSig → Option (Bool ⊕ Sigma (Holed fun _ => Empty))
  | .box (.inl _) => some (.inr ⟨j, none⟩)
  | .box (.inr _) => none
  | .cup _ => some (.inl true)
  | .cap _ => some (.inl false)

/-- The list of slices of a word: the labels of the strands and the marks are forgotten. -/
def plain (w : List (Slab (holeSig j).wordSig)) : List HSlice :=
  w.filterMap fun s => (kind j s.gen).map (Prod.mk s.left.length)

/-- The list of slices of a concatenation. -/
theorem plain_append (w w' : List (Slab (holeSig j).wordSig)) :
    plain (w ++ w') = plain w ++ plain w' :=
  List.filterMap_append

/-- The list of slices of a word with a first slab. -/
theorem plain_cons (s : Slab (holeSig j).wordSig) (w : List (Slab (holeSig j).wordSig)) :
    plain (s :: w) = ((kind j s.gen).map (Prod.mk s.left.length)).toList ++ plain w := by
  rw [plain, List.filterMap_cons]
  cases kind j s.gen <;> rfl

/-- The numbers of end points of a generator are those of its slice, and one for a mark. -/
theorem length_dom_cod (g : Gen (holeSig j).wordSig) (i : ℕ) :
    match kind j g with
    | none => g.dom.length = 1 ∧ g.cod.length = 1
    | some t => g.dom.length = Slice.top ((i, t) : HSlice) ∧
        g.cod.length = Slice.bot ((i, t) : HSlice) := by
  rcases g with (p | p) | x | x
  · refine ⟨?_, ?_⟩
    · show (rowTerm p.1.1).wires.length = j
      rw [wires_rowTerm, List.length_map, p.2.1]
    · show (rowTerm p.1.2).wires.length = j
      rw [wires_rowTerm, List.length_map, p.2.2]
  · refine ⟨?_, ?_⟩
    · show (wireTerm p.1).wires.length = 1
      rw [wires_wireTerm]; rfl
    · show (wireTerm p.2).wires.length = 1
      rw [wires_wireTerm]; rfl
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-! ### Rewriting steps -/

/-- A basic relation between words is a zigzag or an exchange of heights of the slices, or it only
moves marks. -/
theorem plain_basic {u v : List (Slab (holeSig j).wordSig)} (h : Basic u v) :
    plain u = plain v ∨ Snake (plain u) ∧ plain v = [] ∨ Exchange (plain u) (plain v) := by
  cases h with
  | interchange l m r g g' =>
    have hg := length_dom_cod g l.length
    simp only [plain_cons, List.length_append]
    cases hk : kind j g with
    | none =>
      rw [hk] at hg
      left
      rw [hg.1, hg.2]
      simp [plain]
    | some t =>
      rw [hk] at hg
      cases hk' : kind j g' with
      | none => left; simp [plain]
      | some t' =>
        right; right
        refine ⟨(l.length, t), t', m.length, ?_, ?_⟩
        · rw [hg.2]
          simp [plain, Slice.pos, Nat.add_assoc]
        · rw [hg.1]
          simp [plain, Slice.pos, Nat.add_assoc]
  | zig l r x =>
    right; left
    refine ⟨⟨l.length, Or.inl ?_⟩, rfl⟩
    simp [plain, kind, Slice.cap, Slice.cup]
  | zag l r x =>
    right; left
    refine ⟨⟨l.length, Or.inr ?_⟩, rfl⟩
    simp [plain, kind, Slice.cap, Slice.cup]

/-- A rewriting step of words is one isotopy move of the lists of slices, or it only moves marks. -/
theorem plain_step {w w' : List (Slab (holeSig j).wordSig)} (h : WordCat.Step w w') :
    plain w = plain w' ∨ PlanarAlgebraB.Step (fun x => x.2.isSome) (plain w) (plain w') := by
  obtain ⟨p, q, h⟩ := h
  simp only [plain_append, ← List.append_assoc]
  rcases plain_basic h with h | h | h
  · exact Or.inl (by rw [h])
  · exact Or.inr ⟨_, _, _, _, rfl, rfl, Or.inl h⟩
  · exact Or.inr ⟨_, _, _, _, rfl, rfl, Or.inr (Or.inl h)⟩

/-! ### Holes and shadings -/

/-- The far left region being shaded iff `s`, every hole of the list has an unshaded region on its
left. -/
def HolesUnshaded (s : Bool) (w : List HSlice) : Prop :=
  ∀ g ∈ w, ∀ x, g.2 = Sum.inr x → shade s g.1 = false

/-- A slice does not change the shading on its right. -/
theorem shade_add_top (s : Bool) (g : HSlice) (i d : ℕ) :
    shade s (i + g.top + d) = shade s (i + g.bot + d) := by
  rcases g with ⟨p, (_ | _) | x⟩
  · show shade s (i + 2 + d) = shade s (i + 0 + d)
    rw [show i + 2 + d = i + 0 + d + 1 + 1 by omega]
    simp [shade]
  · show shade s (i + 0 + d) = shade s (i + 2 + d)
    rw [show i + 2 + d = i + 0 + d + 1 + 1 by omega]
    simp [shade]
  · rfl

/-- Isotopy moves keep the shadings on the left of the holes. -/
theorem holesUnshaded_congr {s : Bool} {u v l l' : List HSlice}
    (h : l = l' ∨ Snake l ∧ l' = [] ∨ Exchange l l') :
    HolesUnshaded s (u ++ (l ++ v)) ↔ HolesUnshaded s (u ++ (l' ++ v)) := by
  have key : HolesUnshaded s l ↔ HolesUnshaded s l' := by
    rcases h with rfl | ⟨⟨i, rfl | rfl⟩, rfl⟩ | ⟨g, t, d, rfl, rfl⟩
    · rfl
    · simp [HolesUnshaded, Slice.cap, Slice.cup]
    · simp [HolesUnshaded, Slice.cap, Slice.cup]
    · simp only [HolesUnshaded, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
        implies_true, and_true, shade_add_top]
      exact and_comm
  unfold HolesUnshaded at *
  simp only [List.forall_mem_append, key]

/-- Isotopy moves keep the holes, up to their order. -/
theorem holes_perm {u v l l' : List HSlice} (h : l = l' ∨ Snake l ∧ l' = [] ∨ Exchange l l') :
    (holes (u ++ (l ++ v))).Perm (holes (u ++ (l' ++ v))) := by
  simp only [holes, List.flatMap_append]
  refine List.Perm.append_left _ (List.Perm.append_right _ ?_)
  rcases h with rfl | ⟨⟨i, rfl | rfl⟩, rfl⟩ | ⟨g, t, d, rfl, rfl⟩
  · rfl
  · rfl
  · rfl
  · have e : ∀ i i' : ℕ, Slice.hole ((i, t) : HSlice) = Slice.hole ((i', t) : HSlice) := by
      intro i i'
      rcases t with c | ⟨k, _ | x⟩ <;> rfl
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [e (g.pos + g.bot + d) (g.pos + g.top + d)]
    exact List.perm_append_comm

/-- The slices of a path fit below each other. -/
theorem valid_plain {s : Bool} {X Y : List (holeSig j).wordSig.Label}
    {w : List (Slab (holeSig j).wordSig)} (hw : IsPath X w Y) (hs : HolesUnshaded s (plain w)) :
    Valid s X.length (plain w) Y.length := by
  induction w generalizing X with
  | nil => exact congrArg List.length hw
  | cons a w ih =>
    obtain ⟨rfl, hw⟩ := hw
    have hl := length_dom_cod a.gen a.left.length
    rw [plain_cons] at hs ⊢
    have ih' := ih hw fun g hg => hs g (List.mem_append_right _ hg)
    cases hk : kind j a.gen with
    | none =>
      rw [hk] at hl
      have e : a.tgt.length = a.src.length := by
        simp only [Slab.tgt, Slab.src, List.length_append, hl.1, hl.2]
      rw [e] at ih'
      exact ih'
    | some t =>
      rw [hk] at hl hs
      have h₁ : a.src.length = a.left.length + (Slice.top ((a.left.length, t) : HSlice) +
          a.right.length) := by
        simp only [Slab.src, List.length_append, hl.1]
      have h₂ : a.tgt.length = a.src.length - Slice.top ((a.left.length, t) : HSlice) +
          Slice.bot ((a.left.length, t) : HSlice) := by
        rw [h₁]
        simp only [Slab.tgt, List.length_append, hl.2]
        omega
      rw [h₂] at ih'
      refine ⟨?_, ih'⟩
      rw [h₁]
      rcases t with (_ | _) | x
      · show a.left.length + 2 ≤ a.left.length + (2 + a.right.length)
        omega
      · show a.left.length ≤ a.left.length + (0 + a.right.length)
        omega
      · refine ⟨?_, hs (a.left.length, Sum.inr x) (by simp) x rfl⟩
        show a.left.length + x.1 ≤ a.left.length + (x.1 + a.right.length)
        omega

/-- A rewriting step keeps the holes and the shadings on their left. -/
theorem holes_step {s : Bool} {w w' : List (Slab (holeSig j).wordSig)} (h : WordCat.Step w w')
    (i : ℕ) : (HolesUnshaded s (plain w) ∧ holes (plain w) = [i]) ↔
      (HolesUnshaded s (plain w') ∧ holes (plain w') = [i]) := by
  obtain ⟨p, q, h⟩ := h
  have h' := plain_basic h
  simp only [plain_append]
  rw [holesUnshaded_congr h', ← List.perm_singleton, ← List.perm_singleton,
    List.Perm.congr_left (holes_perm h')]

/-! ### Classes of words and isotopy -/

variable {a b : ShadedObj}

/-- The slices of a tangle have one hole, and the region on its left is shaded as prescribed. -/
theorem holes_word (T : AnnularTLTangle a b) : holes T.word = [a.weight] := by
  have h : ∀ p : List (ℕ × Bool), holes (plainWord p : List HSlice) = [] := by
    intro p
    induction p with
    | nil => rfl
    | cons g p ih => exact ih
  simp only [holes] at h ⊢
  rw [AnnularTLTangle.word, List.flatMap_append, List.flatMap_cons, h, h]
  rfl

/-- The region on the left of the hole of a tangle is unshaded. -/
theorem holesUnshaded_word (T : AnnularTLTangle a b) :
    HolesUnshaded (bif markShade a then !markShade b else markShade b) T.word := by
  intro g hg x hx
  have hp : ∀ p : List (ℕ × Bool), g ∉ (plainWord p : List HSlice) := by
    intro p hgp
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hgp
    simp [plainSlice] at hx
  rw [AnnularTLTangle.word, List.mem_append, List.mem_cons] at hg
  rcases hg with hg | rfl | hg
  · exact (hp _ hg).elim
  · have h := T.shade_left
    show shade _ T.left = false
    cases ha : markShade a <;> rw [ha] at h
    · exact h
    · rw [cond_true, shade_not, h]
      rfl
  · exact (hp _ hg).elim

/-- When two words between rows of the outer size have the same class and one of them is the list of
slices of an annular Temperley–Lieb tangle, then so is the other one, and the two tangles are
isotopic. -/
theorem exists_isIsotopic_of_eqv {X Y : List (holeSig a.weight).wordSig.Label}
    {w w' : List (Slab (holeSig a.weight).wordSig)} (hX : X.length = b.weight)
    (hY : Y.length = b.weight) (h : Eqv X Y w w') {T : AnnularTLTangle a b}
    (hT : T.word = plain w) : ∃ T' : AnnularTLTangle a b, T'.word = plain w' ∧ T.IsIsotopic T' := by
  obtain ⟨hw, hw', h⟩ := h
  set s := bif markShade a then !markShade b else markShade b with hs
  have ex : ∀ g : WordCat.Word (Obj.mk X) (Obj.mk Y), HolesUnshaded s (plain g.slabs) →
      holes (plain g.slabs) = [a.weight] → ∃ U : AnnularTLTangle a b, U.word = plain g.slabs := by
    intro g h₁ h₂
    refine AnnularTLTangle.exists_word_eq ?_ h₂
    have := valid_plain g.isPath h₁
    rwa [Obj.as_mk, Obj.as_mk, hX, hY] at this
  have key : ∀ f g : WordCat.Word (Obj.mk X) (Obj.mk Y), Relation.EqvGen WordCat.Word.Rel f g →
      (∀ T : AnnularTLTangle a b, T.word = plain f.slabs →
        ∃ T' : AnnularTLTangle a b, T'.word = plain g.slabs ∧ T.IsIsotopic T') ∧
      ∀ T : AnnularTLTangle a b, T.word = plain g.slabs →
        ∃ T' : AnnularTLTangle a b, T'.word = plain f.slabs ∧ T.IsIsotopic T' := by
    intro f g hfg
    induction hfg with
    | rel f g h =>
      have hst : ∀ T T' : AnnularTLTangle a b, T.word = plain f.slabs → T'.word = plain g.slabs →
          T.IsIsotopic T' := by
        intro T T' hT hT'
        rcases plain_step h with h | h
        · rw [AnnularTLTangle.word_injective (hT.trans (h.trans hT'.symm))]
          exact Relation.EqvGen.refl _
        · exact Relation.EqvGen.rel _ _ (by
            show PlanarAlgebraB.Step _ T.word T'.word
            rw [hT, hT']
            exact h)
      refine ⟨fun T hT => ?_, fun T hT => ?_⟩
      · obtain ⟨h₁, h₂⟩ := (holes_step h _).1 ⟨hT ▸ holesUnshaded_word T, hT ▸ holes_word T⟩
        obtain ⟨U, hU⟩ := ex g h₁ h₂
        exact ⟨U, hU, hst T U hT hU⟩
      · obtain ⟨h₁, h₂⟩ := (holes_step h _).2 ⟨hT ▸ holesUnshaded_word T, hT ▸ holes_word T⟩
        obtain ⟨U, hU⟩ := ex f h₁ h₂
        exact ⟨U, hU, Relation.EqvGen.symm _ _ (hst U T hU hT)⟩
    | refl f => exact ⟨fun T hT => ⟨T, hT, Relation.EqvGen.refl _⟩,
        fun T hT => ⟨T, hT, Relation.EqvGen.refl _⟩⟩
    | symm f g _ ih => exact ih.symm
    | trans f g k _ _ ih₁ ih₂ =>
      refine ⟨fun T hT => ?_, fun T hT => ?_⟩
      · obtain ⟨U, hU, h₁⟩ := ih₁.1 T hT
        obtain ⟨U', hU', h₂⟩ := ih₂.1 U hU
        exact ⟨U', hU', Relation.EqvGen.trans _ _ _ h₁ h₂⟩
      · obtain ⟨U, hU, h₁⟩ := ih₂.2 T hT
        obtain ⟨U', hU', h₂⟩ := ih₁.2 U hU
        exact ⟨U', hU', Relation.EqvGen.trans _ _ _ h₁ h₂⟩
  exact (key _ _ (Quot.eqvGen_exact h)).1 T hT

end ComparisonTheorems.AnnularIsotopy
