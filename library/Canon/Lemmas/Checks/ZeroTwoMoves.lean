/-
Performing 0–2 moves on ideal triangulations.
-/
import Canon.Lemmas.SpineCalculus.Moves.EdgeRing
import Canon.Lemmas.SpineCalculus.QuasiRegular.OuterSides
import Canon.Lemmas.ThreeDIndex.Moves.ZeroTwo.Edges

/-!
# Where 0–2 moves can be performed

Let two different faces of an oriented ideal triangulation have a common edge.  Then there is a 0–2
move that opens the triangulation along them.  The tetrahedra around the edge form a book, in which
one goes from the first face to the second through tetrahedra between them.  The two faces are cut
open there, the first new tetrahedron is glued to their sides towards these tetrahedra and the
second to their other sides.

## Main results

* `Checks.ZeroTwo.exists_zeroTwoMove`: the move on two faces with a common edge.
-/

noncomputable section

open Equiv Function TuraevViro TuraevViro.GluedTetrahedra SpineCalculus.EdgeStar

namespace Checks.ZeroTwo

variable {M : Type*} [TopologicalSpace M]

/-- Sides of two different faces, each given by an order of the vertices of its tetrahedron in
which the opposite vertex comes last for the first side and third for the second. -/
structure Cut (T : GluedTetrahedra M) where
  /-- The tetrahedra with the orders of their vertices. -/
  flag : Fin 2 → T.Tet × Perm (Fin 4)
  face_ne : (T.side.symm ((flag 0).1, (flag 0).2 (cavityApex 0))).1 ≠
    (T.side.symm ((flag 1).1, (flag 1).2 (cavityApex 1))).1

namespace Cut

variable {T : GluedTetrahedra M} (C : Cut T)

/-- The two sides. -/
def outer (i : Fin 2) : T.Tet × Fin 4 :=
  ((C.flag i).1, (C.flag i).2 (cavityApex i))

/-- The two faces. -/
def face (i : Fin 2) : T.Face :=
  (T.side.symm (C.outer i)).1

/-- The two faces are different. -/
theorem face_injective : Injective C.face := by
  intro i j h
  fin_cases i <;> fin_cases j
  exacts [rfl, absurd h C.face_ne, absurd h.symm C.face_ne, rfl]

/-- The two sides of each face. -/
def cutSide (p i : Fin 2) : T.Tet × Fin 4 :=
  if p = 0 then C.outer i else T.neighbourSide (C.outer i).1 (C.outer i).2

/-- The orders of the vertices at these sides. -/
def cutMap (p i : Fin 2) : Perm (Fin 4) :=
  if p = 0 then (C.flag i).2 else T.gluingPerm (C.outer i).1 (C.outer i).2 * (C.flag i).2

/-- The vertex off the face is named alike at all sides. -/
theorem cutMap_apex (p i : Fin 2) : C.cutMap p i (cavityApex i) = (C.cutSide p i).2 := by
  unfold cutMap cutSide
  split_ifs
  · rfl
  · exact T.gluingPerm_apply_self _ _

/-- Every side of one of the two faces is one of the four sides. -/
theorem exists_cutSide {x : T.Tet × Fin 4} {i : Fin 2} (h : (T.side.symm x).1 = C.face i) :
    ∃ p, C.cutSide p i = x := by
  obtain hb | hb := Bool.eq_or_eq_not (T.side.symm x).2 (T.side.symm (C.outer i)).2
  · exact ⟨0, T.side.symm.injective (Prod.ext h.symm hb.symm)⟩
  · refine ⟨1, T.side.symm.injective ?_⟩
    simp only [cutSide, Fin.isValue, one_ne_zero, if_false, neighbourSide, symm_apply_apply]
    exact Prod.ext h.symm hb.symm

/-- The orders of the vertices of the two new tetrahedra. -/
def label : Fin 2 → Perm (Fin 4) :=
  ![1, swap 0 1]

/-- The tetrahedra after the move. -/
abbrev NewTet (_ : Cut T) : Type :=
  T.Tet ⊕ Fin 2

/-- The faces after the move: the old ones apart from the two, the four sides of these and the two
faces between the new tetrahedra. -/
abbrev NewFace : Type :=
  {f : T.Face // ∀ i, f ≠ C.face i} ⊕ (Fin 2 × Fin 2) ⊕ Fin 2

/-- The sides of the faces after the move. -/
def sideFun : C.NewFace × Bool → C.NewTet × Fin 4
  | (.inl f, b) => (.inl (T.side (f.1, b)).1, (T.side (f.1, b)).2)
  | (.inr (.inl (p, i)), false) => (.inl (C.cutSide p i).1, (C.cutSide p i).2)
  | (.inr (.inl (p, i)), true) => (.inr p, label p (cavityApex i))
  | (.inr (.inr o), false) => (.inr 0, label 0 (Fin.castLE (by decide) o))
  | (.inr (.inr o), true) => (.inr 1, label 1 (Fin.castLE (by decide) o))

/-- Every side after the move lies on a face. -/
theorem sideFun_surjective : Surjective C.sideFun := by
  rintro ⟨t | p, a⟩
  · by_cases h : ∃ i, (T.side.symm (t, a)).1 = C.face i
    · obtain ⟨i, hi⟩ := h
      obtain ⟨p, hp⟩ := C.exists_cutSide hi
      exact ⟨(.inr (.inl (p, i)), false), by simp [sideFun, hp]⟩
    · exact ⟨(.inl ⟨_, fun i hi => h ⟨i, hi⟩⟩, (T.side.symm (t, a)).2), by simp [sideFun]⟩
  · obtain ⟨v, rfl⟩ := (label p).surjective a
    have key : ∀ v : Fin 4, (∃ i, v = cavityApex i) ∨
        ∃ o : Fin 2, v = Fin.castLE (by decide) o := by decide
    obtain ⟨i, rfl⟩ | ⟨o, rfl⟩ := key v
    · exact ⟨(.inr (.inl (p, i)), true), rfl⟩
    · fin_cases p
      · exact ⟨(.inr (.inr o), false), rfl⟩
      · exact ⟨(.inr (.inr o), true), rfl⟩

/-- The sides after the move, each once. -/
def newSide : C.NewFace × Bool ≃ C.NewTet × Fin 4 :=
  Equiv.ofBijective C.sideFun <| by
    classical
    refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨C.sideFun_surjective, ?_⟩
    have h : Nat.card T.Face * 2 = Nat.card T.Tet * 4 := by
      simpa using Nat.card_congr T.side
    have h2 : Nat.card {f : T.Face // f ∈ Set.range C.face} = 2 :=
      (Nat.card_congr (Equiv.ofInjective _ C.face_injective)).symm.trans (Nat.card_fin 2)
    have h3 : Nat.card {f : T.Face // f ∈ Set.range C.face} +
        Nat.card {f : T.Face // f ∉ Set.range C.face} = Nat.card T.Face := by
      rw [← Nat.card_sum]
      exact Nat.card_congr (Equiv.sumCompl _)
    have h4 : Nat.card {f : T.Face // ∀ i, f ≠ C.face i} =
        Nat.card {f : T.Face // f ∉ Set.range C.face} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun f => by simp [eq_comm])
    simp only [← Nat.card_eq_fintype_card, Nat.card_prod, Nat.card_sum, Nat.card_fin, h4]
    rw [Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
    omega

/-- The gluing maps after the move. -/
def newPerm : C.NewFace → Perm (Fin 4)
  | .inl f => T.perm f.1
  | .inr (.inl (p, i)) => label p * (C.cutMap p i)⁻¹
  | .inr (.inr _) => label 1 * (label 0)⁻¹

/-- The gluing after the move, on the space that it glues. -/
def pattern : GluedTetrahedra (GluedSpace C.newSide C.newPerm fun _ _ => True) where
  Tet := C.NewTet
  Face := C.NewFace
  fintypeTet := by classical infer_instance
  fintypeFace := by classical infer_instance
  side := C.newSide
  perm := C.newPerm
  perm_apex := by
    rintro (f | ⟨p, i⟩ | o)
    · exact T.perm_apex f.1
    · simp [newSide, sideFun, newPerm, ← C.cutMap_apex]
    · simp [newSide, sideFun, newPerm]
  ideal _ _ := True
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

/-- The gluing after the move, at each side of a face. -/
theorem pattern_glue (F : C.NewFace) (b : Bool) :
    C.pattern.neighbourSide (C.sideFun (F, b)).1 (C.sideFun (F, b)).2 = C.sideFun (F, !b) ∧
      C.pattern.gluingPerm (C.sideFun (F, b)).1 (C.sideFun (F, b)).2 =
        if b then (C.newPerm F)⁻¹ else C.newPerm F := by
  have h : C.pattern.side (F, b) = C.sideFun (F, b) := rfl
  rw [← h]
  cases b
  · exact ⟨neighbourSide_side_false C.pattern F,
      (gluingPerm_side_false C.pattern F).trans (if_neg Bool.false_ne_true).symm⟩
  · exact ⟨neighbourSide_side_true C.pattern F, (gluingPerm_side_true C.pattern F).trans
      (if_pos rfl).symm⟩

/-- The sides of the two faces are glued to the new tetrahedra. -/
theorem pattern_cutSide (p i : Fin 2) :
    C.pattern.neighbourSide (.inl (C.cutSide p i).1) (C.cutSide p i).2 =
        (.inr p, label p (cavityApex i)) ∧
      C.pattern.gluingPerm (.inl (C.cutSide p i).1) (C.cutSide p i).2 =
        label p * (C.cutMap p i)⁻¹ :=
  C.pattern_glue (.inr (.inl (p, i))) false

/-- The outer sides of the new tetrahedra are glued to the sides of the two faces. -/
theorem pattern_pillow (p i : Fin 2) :
    C.pattern.neighbourSide (.inr p) (label p (cavityApex i)) =
        (.inl (C.cutSide p i).1, (C.cutSide p i).2) ∧
      C.pattern.gluingPerm (.inr p) (label p (cavityApex i)) = C.cutMap p i * (label p)⁻¹ := by
  obtain ⟨h1, h2⟩ := C.pattern_glue (.inr (.inl (p, i))) true
  exact ⟨h1, h2.trans (by simp [newPerm])⟩

/-- The other sides are glued as before. -/
theorem pattern_keep {t : T.Tet} {a : Fin 4} (h : ∀ i, (T.side.symm (t, a)).1 ≠ C.face i) :
    C.pattern.neighbourSide (.inl t) a =
        (.inl (T.neighbourSide t a).1, (T.neighbourSide t a).2) ∧
      C.pattern.gluingPerm (.inl t) a = T.gluingPerm t a := by
  obtain ⟨⟨f, b⟩, hf⟩ := T.side.surjective (t, a)
  have hf' : T.side.symm (t, a) = (f, b) := by rw [← hf, symm_apply_apply]
  obtain ⟨h1, h2⟩ := C.pattern_glue (.inl ⟨f, by simpa [hf'] using h⟩) b
  simp only [sideFun, hf] at h1 h2
  refine ⟨h1.trans ?_, h2.trans ?_⟩
  · simp only [neighbourSide, hf']
    rfl
  · simp only [newPerm, gluingPerm, hf', Perm.inv_def]

end Cut

/-! ### The book of an edge -/

variable {T : GluedTetrahedra M}

/-- A property of the edges of the tetrahedra that is carried across sides is a property of the
edges of the triangulation. -/
theorem of_joinEdge_eq {P : T.Tet → Fin 4 → Fin 4 → Prop} (hsymm : ∀ t a c, P t a c → P t c a)
    (hcross : ∀ t a c b, a ≠ b → c ≠ b → P t a c →
      P (T.neighbourSide t b).1 (T.gluingPerm t b a) (T.gluingPerm t b c))
    {t u : T.Tet} {a c a' c' : Fin 4} (hac : a ≠ c) (hac' : a' ≠ c')
    (h : T.joinEdge t a c = T.joinEdge u a' c') (hP : P t a c) : P u a' c' := by
  obtain ⟨F, hF⟩ := T.exists_edgeLift P (fun t a c _ => propext ⟨hsymm t a c, hsymm t c a⟩) <| by
    refine fun f a c _ ha hc => propext ⟨fun hP => ?_, fun hP => ?_⟩
    · have hne : ∀ {x}, x ≠ (T.side (f, false)).2 → T.perm f x ≠ (T.side (f, true)).2 := fun hx e =>
        hx ((T.perm f).injective (e.trans (T.perm_apex f).symm))
      have := hcross _ _ _ _ (hne ha) (hne hc) hP
      rw [neighbourSide_side_true, gluingPerm_side_true] at this
      simpa using this
    · have := hcross _ _ _ _ ha hc hP
      rwa [neighbourSide_side_false, gluingPerm_side_false] at this
  rw [← hF u a' c' hac', ← h, hF t a c hac]
  exact hP

/-- Turning a flag, with the neighbour of a side. -/
theorem flagNext_eq (φ : T.Tet × Perm (Fin 4)) : flagNext T φ =
    ((T.neighbourSide φ.1 (φ.2 2)).1, T.gluingPerm φ.1 (φ.2 2) * φ.2 * swap 2 3) := by
  rw [SpineCalculus.gluingPerm_eq_sideGluing]
  rfl

/-- The side through which the next flag is entered is the neighbour of the side through which a
flag is left. -/
theorem entry_flagNext (φ : T.Tet × Perm (Fin 4)) :
    ((flagNext T φ).1, (flagNext T φ).2 3) = T.neighbourSide φ.1 (φ.2 2) := by
  rw [flagNext_eq]
  refine Prod.ext rfl ?_
  simpa using T.gluingPerm_apply_self φ.1 (φ.2 2)

/-- The ends of the edge of the next flag. -/
theorem ends_flagNext (φ : T.Tet × Perm (Fin 4)) :
    (flagNext T φ).2 0 = T.gluingPerm φ.1 (φ.2 2) (φ.2 0) ∧
      (flagNext T φ).2 1 = T.gluingPerm φ.1 (φ.2 2) (φ.2 1) := by
  rw [flagNext_eq]
  simp [swap_apply_of_ne_of_ne]

/-- The two vertices `a`, `c` of `t` are the ends of the edge of a flag. -/
def IsEdgeAt (φ : T.Tet × Perm (Fin 4)) (t : T.Tet) (a c : Fin 4) : Prop :=
  φ.1 = t ∧ (φ.2 0 = a ∧ φ.2 1 = c ∨ φ.2 0 = c ∧ φ.2 1 = a)

/-- The order of the two vertices does not matter. -/
theorem IsEdgeAt.symm {φ : T.Tet × Perm (Fin 4)} {t : T.Tet} {a c : Fin 4} (h : IsEdgeAt φ t a c) :
    IsEdgeAt φ t c a :=
  ⟨h.1, h.2.symm⟩

/-- A side with the edge of a flag is the side through which it is left or entered. -/
theorem IsEdgeAt.side_cases {φ : T.Tet × Perm (Fin 4)} {t : T.Tet} {a c b : Fin 4}
    (h : IsEdgeAt φ t a c) (ha : a ≠ b) (hc : c ≠ b) : b = φ.2 2 ∨ b = φ.2 3 := by
  obtain ⟨v, rfl⟩ := φ.2.surjective b
  have key : ∀ v : Fin 4, v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by decide
  obtain rfl | rfl | rfl | rfl := key v
  · obtain ⟨-, ⟨e, -⟩ | ⟨e, -⟩⟩ := h
    exacts [absurd e.symm ha, absurd e.symm hc]
  · obtain ⟨-, ⟨-, e⟩ | ⟨-, e⟩⟩ := h
    exacts [absurd e.symm hc, absurd e.symm ha]
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The edge of a flag across the side through which it is left. -/
theorem IsEdgeAt.exit {φ : T.Tet × Perm (Fin 4)} {t : T.Tet} {a c : Fin 4} (h : IsEdgeAt φ t a c) :
    IsEdgeAt (flagNext T φ) (T.neighbourSide t (φ.2 2)).1 (T.gluingPerm t (φ.2 2) a)
      (T.gluingPerm t (φ.2 2) c) := by
  obtain ⟨rfl, h⟩ := h
  obtain ⟨h0, h1⟩ := ends_flagNext φ
  refine ⟨by rw [flagNext_eq], ?_⟩
  rw [h0, h1]
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h
  exacts [Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩]

/-- The edge of a flag across the side through which it is entered. -/
theorem IsEdgeAt.entry {φ : T.Tet × Perm (Fin 4)} {t : T.Tet} {a c : Fin 4}
    (h : IsEdgeAt (flagNext T φ) t a c) :
    IsEdgeAt φ (T.neighbourSide t ((flagNext T φ).2 3)).1
      (T.gluingPerm t ((flagNext T φ).2 3) a) (T.gluingPerm t ((flagNext T φ).2 3) c) := by
  obtain ⟨rfl, h⟩ := h
  obtain ⟨h0, h1⟩ := ends_flagNext φ
  have hs := entry_flagNext φ
  have hn : T.neighbourSide (flagNext T φ).1 ((flagNext T φ).2 3) = (φ.1, φ.2 2) := by
    rw [show T.neighbourSide (flagNext T φ).1 ((flagNext T φ).2 3) =
      T.neighbourSide ((flagNext T φ).1, (flagNext T φ).2 3).1
        ((flagNext T φ).1, (flagNext T φ).2 3).2 from rfl, hs, neighbourSide_neighbourSide]
  have hg : T.gluingPerm (flagNext T φ).1 ((flagNext T φ).2 3) =
      (T.gluingPerm φ.1 (φ.2 2)).symm := by
    rw [show T.gluingPerm (flagNext T φ).1 ((flagNext T φ).2 3) =
      T.gluingPerm ((flagNext T φ).1, (flagNext T φ).2 3).1
        ((flagNext T φ).1, (flagNext T φ).2 3).2 from rfl, hs, gluingPerm_neighbourSide]
  refine ⟨by rw [hn], ?_⟩
  rw [hg]
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h
  · exact Or.inl (by rw [h0, h1]; simp)
  · exact Or.inr (by rw [h0, h1]; simp)

/-- Every tetrahedron at the edge of a flag is met in its ring. -/
theorem exists_flagAt (φ : T.Tet × Perm (Fin 4)) {t : T.Tet} {a c : Fin 4} (hac : a ≠ c)
    (h : T.joinEdge φ.1 (φ.2 0) (φ.2 1) = T.joinEdge t a c) : ∃ i, IsEdgeAt (flagAt φ i) t a c := by
  refine of_joinEdge_eq (P := fun t a c => ∃ i, IsEdgeAt (flagAt φ i) t a c)
    (fun t a c ⟨i, hi⟩ => ⟨i, hi.symm⟩) ?_ (φ.2.injective.ne (by decide)) hac h
    ⟨0, rfl, Or.inl ⟨rfl, rfl⟩⟩
  rintro t a c b ha hc ⟨i, hi⟩
  obtain rfl | rfl := hi.side_cases ha hc
  · exact ⟨i + 1, by rw [flagAt_succ]; exact hi.exit⟩
  · obtain ⟨j, hj⟩ := exists_flagAt_succ φ i
    rw [← hj, flagAt_succ] at hi ⊢
    exact ⟨j, hi.entry⟩

/-- The ends of the edge of a flag are the same in its whole ring. -/
theorem vertexAt_flagAt (φ : T.Tet × Perm (Fin 4)) (i : ℕ) :
    T.vertexAt ⟨((flagAt φ i).1, (flagAt φ i).2 0, (flagAt φ i).2 1),
        (flagAt φ i).2.injective.ne (by decide)⟩ =
      T.vertexAt ⟨(φ.1, φ.2 0, φ.2 1), φ.2.injective.ne (by decide)⟩ := by
  induction i with
  | zero => rfl
  | succ i ih =>
    refine Eq.trans (congrArg T.vertexAt (Subtype.ext ?_)) ((vertexAt_gluingPerm (flagAt φ i).1
      ((flagAt φ i).2 2) ((flagAt φ i).2 0) ((flagAt φ i).2 1)
      ((flagAt φ i).2.injective.ne (by decide)) ((flagAt φ i).2.injective.ne (by decide))
      ((flagAt φ i).2.injective.ne (by decide))).symm.trans ih)
    obtain ⟨h0, h1⟩ := ends_flagNext (flagAt φ i)
    simp only [flagAt_succ, h0, h1]
    rw [flagNext_eq]

/-- In an oriented triangulation turning keeps the orientation of a flag. -/
theorem sign_flagAt (hT : T.IsOrientedIdeal) (φ : T.Tet × Perm (Fin 4)) (i : ℕ) :
    Perm.sign (flagAt φ i).2 = Perm.sign φ.2 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [flagAt_succ, flagNext_eq, Perm.sign_mul, Perm.sign_mul, hT.sign_gluingPerm, ih,
      Perm.sign_swap (by decide)]
    simp

/-! ### The move -/

namespace Cut

variable (C : Cut T)

/-- The second flag is in the ring of the first, `n` turnings on, and none of the faces between is
one of the two. -/
def IsBook (n : ℕ) : Prop :=
  C.flag 1 = flagAt (C.flag 0) n ∧
    ∀ i < n, ∀ j, (T.side.symm ((flagAt (C.flag 0) i).1, (flagAt (C.flag 0) i).2 2)).1 ≠ C.face j

/-- The edges of the first half of the book, after the move. -/
def IsHalf (n : ℕ) : C.NewTet → Fin 4 → Fin 4 → Prop
  | .inl t, a, c => ∃ i ≤ n, IsEdgeAt (flagAt (C.flag 0) i) t a c
  | .inr p, a, c => p = 0 ∧ (a = 0 ∧ c = 1 ∨ a = 1 ∧ c = 0)

/-- An end of the first half of the book is glued to the first new tetrahedron. -/
theorem isHalf_cutSide (n : ℕ) (i : Fin 2) {t : T.Tet} {a c : Fin 4}
    (h : IsEdgeAt (C.flag i) t a c) :
    C.IsHalf n (C.pattern.neighbourSide (.inl t) ((C.flag i).2 (cavityApex i))).1
      (C.pattern.gluingPerm (.inl t) ((C.flag i).2 (cavityApex i)) a)
      (C.pattern.gluingPerm (.inl t) ((C.flag i).2 (cavityApex i)) c) := by
  obtain ⟨rfl, h⟩ := h
  have h1 : C.pattern.neighbourSide (.inl (C.flag i).1) ((C.flag i).2 (cavityApex i)) =
    (.inr 0, label 0 (cavityApex i)) := (C.pattern_cutSide 0 i).1
  have h2 : C.pattern.gluingPerm (.inl (C.flag i).1) ((C.flag i).2 (cavityApex i)) =
    1 * ((C.flag i).2)⁻¹ := (C.pattern_cutSide 0 i).2
  rw [h1, h2]
  refine ⟨rfl, ?_⟩
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h <;> simp

variable {C} {n : ℕ}

/-- The first half of the book is closed up by the first new tetrahedron. -/
theorem IsBook.isHalf_cross (h : C.IsBook n) (t : C.NewTet) (a c b : Fin 4) (ha : a ≠ b)
    (hc : c ≠ b) (hP : C.IsHalf n t a c) :
    C.IsHalf n (C.pattern.neighbourSide t b).1 (C.pattern.gluingPerm t b a)
      (C.pattern.gluingPerm t b c) := by
  obtain t | p := t
  · obtain ⟨k, hk, hP⟩ := hP
    obtain rfl | rfl := hP.side_cases ha hc
    · obtain hk | rfl := hk.lt_or_eq
      · obtain rfl : (flagAt (C.flag 0) k).1 = t := hP.1
        obtain ⟨h1, h2⟩ := C.pattern_keep (h.2 k hk)
        rw [h1, h2]
        exact ⟨k + 1, hk, by rw [flagAt_succ]; exact hP.exit⟩
      · rw [← h.1] at hP ⊢
        exact C.isHalf_cutSide k 1 hP
    · obtain _ | j := k
      · exact C.isHalf_cutSide n 0 hP
      · rw [flagAt_succ] at hP ⊢
        obtain ⟨h1, h2⟩ := C.pattern_keep (t := t) (a := (flagNext T (flagAt (C.flag 0) j)).2 3)
          fun i => by
            have := h.2 j hk i
            rw [← hP.1, entry_flagNext]
            simpa [neighbourSide] using this
        rw [h1, h2]
        exact ⟨j, by omega, hP.entry⟩
  · obtain ⟨rfl, hP⟩ := hP
    have key : ∀ a c b : Fin 4, a ≠ b → c ≠ b → (a = 0 ∧ c = 1 ∨ a = 1 ∧ c = 0) →
      ∃ i, b = label 0 (cavityApex i) := by decide +kernel
    obtain ⟨i, rfl⟩ := key a c b ha hc hP
    obtain ⟨k, hk, hi⟩ : ∃ k ≤ n, C.flag i = flagAt (C.flag 0) k := by
      fin_cases i
      exacts [⟨0, n.zero_le, rfl⟩, ⟨n, le_rfl, h.1⟩]
    have h2 : C.pattern.gluingPerm (.inr 0) (label 0 (cavityApex i)) = (C.flag i).2 * 1⁻¹ :=
      (C.pattern_pillow 0 i).2
    rw [(C.pattern_pillow 0 i).1, h2]
    refine ⟨k, hk, hi ▸ ⟨rfl, ?_⟩⟩
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hP
    exacts [Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩]

/-- The common edge is split. -/
theorem IsBook.edge_ne (h : C.IsBook n) :
    C.pattern.joinEdge (.inr 0) (label 0 0) (label 0 1) ≠
      C.pattern.joinEdge (.inr 1) (label 1 0) (label 1 1) := by
  intro e
  have := of_joinEdge_eq (T := C.pattern) (P := C.IsHalf n)
    (by
      rintro (t | p) a c hP
      · exact hP.imp fun k hk => ⟨hk.1, hk.2.symm⟩
      · exact ⟨hP.1, hP.2.symm.imp And.symm And.symm⟩)
    h.isHalf_cross ((label 0).injective.ne (by decide)) ((label 1).injective.ne (by decide)) e
    ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  exact absurd this.1 (by decide)

/-- The old tetrahedra are those that are not new. -/
def keepEquiv (C : Cut T) : T.Tet ≃ {t : C.NewTet // t ∉ Set.range Sum.inr} where
  toFun t := ⟨.inl t, fun ⟨_, h⟩ => Sum.inr_ne_inl h⟩
  invFun
    | ⟨.inl t, _⟩ => t
    | ⟨.inr p, h⟩ => absurd ⟨p, rfl⟩ h
  left_inv _ := rfl
  right_inv := by
    rintro ⟨t | p, h⟩
    · rfl
    · exact absurd ⟨p, rfl⟩ h

/-- The move on two faces in a book. -/
def IsBook.move (h : C.IsBook n) (hT : ∀ t a, T.ideal t a) : ZeroTwoMove T C.pattern where
  pillow := Sum.inr
  pillow_injective := Sum.inr_injective
  keep := C.keepEquiv
  label := label
  outerSide := C.outer
  outerMap i := (C.flag i).2
  outerMap_apex _ := rfl
  faces_ne := by
    refine ⟨fun e => C.face_ne ?_, fun e => C.face_ne ?_⟩
    · exact (congrArg (fun x => (T.side.symm x).1) e).symm
    · refine Eq.trans ?_ (congrArg (fun x => (T.side.symm x).1) e).symm
      simp [neighbourSide, outer]
  common_ends := by
    have := vertexAt_flagAt (C.flag 0) n
    simp only [← h.1] at this
    exact this.symm
  split e := h.edge_ne ((edge_leadingEdge C.pattern _ _).symm.trans
    (e.trans (edge_leadingEdge C.pattern _ _)))
  glue_inner := by
    rintro o (rfl | rfl)
    · exact C.pattern_glue (.inr (.inr 0)) false
    · exact C.pattern_glue (.inr (.inr 1)) false
  glue_first i := C.pattern_cutSide 0 i
  glue_second i := by
    obtain ⟨h1, h2⟩ := C.pattern_cutSide 1 i
    exact ⟨h1, h2.trans (by simp [cutMap, mul_assoc])⟩
  glue_keep t a h := C.pattern_keep fun i e => by
    obtain ⟨p, hp⟩ := C.exists_cutSide e
    unfold cutSide at hp
    split_ifs at hp
    · exact (h i).1 hp.symm
    · exact (h i).2 hp.symm
  ideal_keep t a := iff_of_true trivial (hT t a)

/-- The triangulation after the move is oriented when the order of the vertices of the two flags
is odd. -/
theorem isOrientedIdeal_pattern (C : Cut T) (hT : T.IsOrientedIdeal)
    (hC : ∀ i, Perm.sign (C.flag i).2 = -1) : C.pattern.IsOrientedIdeal := by
  refine ⟨fun _ _ => trivial, ?_⟩
  rintro (f | ⟨p, i⟩ | o)
  · exact hT.2 f.1
  · show Perm.sign (label p * (C.cutMap p i)⁻¹) = -1
    fin_cases p
    · simp [label, cutMap, hC]
    · simp [label, cutMap, hC, hT.sign_gluingPerm]
  · show Perm.sign (label 1 * (label 0)⁻¹) = -1
    decide +kernel

end Cut

/-- All flags of a ring are at one edge. -/
theorem joinEdge_flagAt (φ : T.Tet × Perm (Fin 4)) (i : ℕ) :
    T.joinEdge (flagAt φ i).1 ((flagAt φ i).2 0) ((flagAt φ i).2 1) =
      T.joinEdge φ.1 (φ.2 0) (φ.2 1) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    obtain ⟨h0, h1⟩ := ends_flagNext (flagAt φ i)
    rw [flagAt_succ, h0, h1, ← ih, ← T.joinEdge_neighbourSide (b := (flagAt φ i).2 2)
      ((flagAt φ i).2.injective.ne (by decide)) ((flagAt φ i).2.injective.ne (by decide))
      ((flagAt φ i).2.injective.ne (by decide)), flagNext_eq]

/-- The face through which the next flag is entered is the one through which a flag is left. -/
theorem face_flagNext (φ : T.Tet × Perm (Fin 4)) :
    (T.side.symm ((flagNext T φ).1, (flagNext T φ).2 3)).1 = (T.side.symm (φ.1, φ.2 2)).1 := by
  rw [entry_flagNext]
  simp [neighbourSide]

/-- **The 0–2 move at two different faces with a common edge**: it exists and is made at that edge,
and the result is an oriented ideal triangulation. -/
theorem exists_zeroTwoMove (hT : T.IsOrientedIdeal) {f g : T.Face} (hfg : f ≠ g) {s s' : TetEdge}
    (hs : (T.side (f, false)).2 ∉ s.1) (hs' : (T.side (g, false)).2 ∉ s'.1)
    (he : T.edge (T.side (f, false)).1 s = T.edge (T.side (g, false)).1 s') :
    ∃ (M' : Type) (_ : TopologicalSpace M') (T' : GluedTetrahedra M') (m : ZeroTwoMove T T'),
      T'.IsOrientedIdeal ∧ (T.side.symm (m.outerSide 0)).1 = f ∧
        (T.side.symm (m.outerSide 1)).1 = g ∧ m.splitEdge = T.edge (T.side (f, false)).1 s := by
  classical
  obtain ⟨a, c, hac, rfl⟩ := TetEdge.exists_join s
  obtain ⟨a', c', hac', rfl⟩ := TetEdge.exists_join s'
  have hmem : ∀ a c b : Fin 4, a ≠ c → b ∉ (TetEdge.join a c).1 → a ≠ b ∧ c ≠ b := by decide
  obtain ⟨ha, hc⟩ := hmem _ _ _ hac hs
  obtain ⟨ha', hc'⟩ := hmem _ _ _ hac' hs'
  set e := T.edge (T.side (f, false)).1 (TetEdge.join a c) with hedef
  let Q (k : ℕ) (φ : T.Tet × Perm (Fin 4)) : Prop :=
    (T.side.symm (φ.1, φ.2 3)).1 = f ∧ T.joinEdge φ.1 (φ.2 0) (φ.2 1) = e ∧
      Perm.sign φ.2 = -1 ∧ (T.side.symm ((flagAt φ k).1, (flagAt φ k).2 2)).1 = g
  have hex : ∃ k φ, Q k φ := by
    have key : ∀ a c b : Fin 4, a ≠ c → a ≠ b → c ≠ b → ∃ π : Perm (Fin 4), π 3 = b ∧
        Perm.sign π = -1 ∧ TetEdge.join (π 0) (π 1) = TetEdge.join a c := by decide +kernel
    obtain ⟨π, hπ, hsign, hj⟩ := key _ _ _ hac ha hc
    have hφ : (T.side.symm ((T.side (f, false)).1, π 3)).1 = f := by simp [hπ]
    have hφe : T.joinEdge (T.side (f, false)).1 (π 0) (π 1) = e := by rw [joinEdge, hj]
    obtain ⟨i, hi⟩ := exists_flagAt ((T.side (f, false)).1, π) hac' (hφe.trans he)
    obtain h | h := hi.side_cases ha' hc'
    · exact ⟨i, ((T.side (f, false)).1, π), hφ, hφe, hsign, by rw [hi.1, ← h]; simp⟩
    · obtain ⟨j, hj⟩ := exists_flagAt_succ ((T.side (f, false)).1, π) i
      refine ⟨j, ((T.side (f, false)).1, π), hφ, hφe, hsign, ?_⟩
      rw [← face_flagNext, ← flagAt_succ, hj, hi.1, ← h]
      simp
  obtain ⟨φ, hf, hφe, hsign, hg⟩ := Nat.find_spec hex
  set k := Nat.find hex with hk
  have hmin : ∀ j < k, ∀ ψ, ¬Q j ψ := fun j hj ψ hψ => Nat.find_min hex hj ⟨ψ, hψ⟩
  let C : Cut T := ⟨![φ, flagAt φ k], by
    show (T.side.symm (φ.1, φ.2 3)).1 ≠ (T.side.symm ((flagAt φ k).1, (flagAt φ k).2 2)).1
    rwa [hf, hg]⟩
  have hface : C.face 0 = f ∧ C.face 1 = g := ⟨hf, hg⟩
  have hC : C.IsBook k := by
    refine ⟨rfl, fun i hi j hj => ?_⟩
    change (T.side.symm ((flagAt φ i).1, (flagAt φ i).2 2)).1 = _ at hj
    fin_cases j
    · refine hmin (k - (i + 1)) (by omega) (flagAt φ (i + 1)) ⟨?_, ?_, ?_, ?_⟩
      · rw [flagAt_succ, face_flagNext, hj]
        exact hface.1
      · rw [joinEdge_flagAt, hφe]
      · rw [sign_flagAt hT, hsign]
      · rw [show flagAt (flagAt φ (i + 1)) (k - (i + 1)) = flagAt φ k by
          rw [flagAt, flagAt, ← iterate_add_apply, Nat.sub_add_cancel hi, flagAt]]
        exact hg
    · exact hmin i hi φ ⟨hf, hφe, hsign, hj.trans hface.2⟩
  refine ⟨_, inferInstance, C.pattern, hC.move hT.1, C.isOrientedIdeal_pattern hT fun i => ?_,
    hf, hg, hφe⟩
  fin_cases i
  exacts [hsign, (sign_flagAt hT φ k).trans hsign]

end Checks.ZeroTwo
