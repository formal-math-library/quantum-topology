/-
Labelled graphs: examples and values.
-/
import Canon.Knot.LabelledGraph
import Canon.Lemmas.LabelledGraph.Pairing
import Canon.Lemmas.LabelledGraph.SphereCycles
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Tactic.FinCases

/-!
# Examples of labelled graphs

* The loop: one vertex with one edge from the label 0 to the label 1.  On the sphere it has two
  faces, and on the torus it may have one.
* The digon: two positive vertices joined by four edges in two pairs, from `1` to `0` and from
  `3` to `2`.  On the sphere it has four faces, two of which are bounded by Scharlemann cycles.
* The theta graph: a positive and a negative vertex joined by three edges between equal labels.
-/

namespace Knot.LabelledGraph.Examples

open Knot Knot.LabelledGraph

/-- There is a labelled loop at one positive vertex. -/
theorem exists_loop : ∃ Γ : LabelledGraph Unit 2,
    (∀ d, Γ.partner d = (d.1, d.2 + 1)) ∧ ∀ v, Γ.vertexSign v = 1 :=
  ⟨{ partner :=
      { toFun := fun d => (d.1, d.2 + 1)
        invFun := fun d => (d.1, d.2 + 1)
        left_inv := by decide
        right_inv := by decide }
     partner_partner := by decide
     vertexSign := fun _ => 1
     labelSign := fun i => if i = 0 then 1 else -1
     parity_rule := by decide }, fun _ => rfl, fun _ => rfl⟩

/-- There is a digon: two positive vertices, the labels `0, 1` and `2, 3` joined crosswise. -/
theorem exists_digon : ∃ Γ : LabelledGraph Bool 4,
    (∀ v i, Γ.partner (v, i) = (!v, if i = 0 ∨ i = 2 then i + 1 else i - 1)) ∧
      ∀ v, Γ.vertexSign v = 1 :=
  ⟨{ partner :=
      { toFun := fun d => (!d.1, if d.2 = 0 ∨ d.2 = 2 then d.2 + 1 else d.2 - 1)
        invFun := fun d => (!d.1, if d.2 = 0 ∨ d.2 = 2 then d.2 + 1 else d.2 - 1)
        left_inv := by decide
        right_inv := by decide }
     partner_partner := by decide
     vertexSign := fun _ => 1
     labelSign := fun i => if i = 0 ∨ i = 2 then 1 else -1
     parity_rule := by decide }, fun _ _ => rfl, fun _ => rfl⟩

/-- There is a triangle of three positive vertices with two labels. -/
theorem exists_triangle : ∃ Γ : LabelledGraph (ZMod 3) 2,
    (∀ v, Γ.partner (v, 1) = (v + 1, 0)) ∧ ∀ v, Γ.vertexSign v = 1 :=
  ⟨{ partner :=
      { toFun := fun d => if d.2 = 1 then (d.1 + 1, 0) else (d.1 - 1, 1)
        invFun := fun d => if d.2 = 1 then (d.1 + 1, 0) else (d.1 - 1, 1)
        left_inv := by decide
        right_inv := by decide }
     partner_partner := by decide
     vertexSign := fun _ => 1
     labelSign := fun i => if i = 0 then 1 else -1
     parity_rule := by decide }, fun _ => rfl, fun _ => rfl⟩

/-- There is a theta graph with a positive and a negative vertex and equal labels on each edge. -/
theorem exists_theta : ∃ Γ : LabelledGraph Bool 3,
    (∀ v i, Γ.partner (v, i) = (!v, i)) ∧ ∀ v, Γ.vertexSign v = if v then 1 else -1 :=
  ⟨{ partner :=
      { toFun := fun d => (!d.1, d.2)
        invFun := fun d => (!d.1, d.2)
        left_inv := by decide
        right_inv := by decide }
     partner_partner := by decide
     vertexSign := fun v => if v then 1 else -1
     labelSign := fun _ => 1
     parity_rule := by decide }, fun _ _ => rfl, fun _ => rfl⟩

/-- The parity rule forbids equal labels at the ends of an edge between vertices of one sign. -/
theorem label_ne_of_sign_eq {V : Type} {m : ℕ} (Γ : LabelledGraph V m) (d : V × ZMod m)
    (h : Γ.vertexSign (Γ.partner d).1 = Γ.vertexSign d.1) : (Γ.partner d).2 ≠ d.2 := by
  intro e
  have h' := Γ.parity_rule d
  rw [h, e] at h'
  rcases Int.units_eq_one_or (Γ.vertexSign d.1 * Γ.labelSign d.2) with u | u <;> rw [u] at h' <;>
    exact absurd h' (by decide)

/-- No edge starts and ends at one endpoint. -/
theorem partner_ne {V : Type} {m : ℕ} (Γ : LabelledGraph V m) (d : V × ZMod m) :
    Γ.partner d ≠ d :=
  fun e => label_ne_of_sign_eq Γ d (by rw [e]) (congrArg Prod.snd e)

/-- An edge leads back from its far end: the pairing is its own inverse. -/
theorem partner_symm {V : Type} {m : ℕ} (Γ : LabelledGraph V m) (d : V × ZMod m) :
    Γ.partner.symm d = Γ.partner d :=
  Γ.partner.symm_apply_eq.2 (Γ.partner_partner d).symm

/-- One vertex with one label carries no labelled graph: its endpoint has no partner. -/
theorem isEmpty_one_endpoint : IsEmpty (LabelledGraph Unit 1) :=
  ⟨fun Γ => partner_ne Γ ((), 0) (Subsingleton.elim _ _)⟩

/-- An edge between vertices of opposite signs keeps the sign of the label. -/
theorem labelSign_eq_of_sign_ne {V : Type} {m : ℕ} (Γ : LabelledGraph V m) (d : V × ZMod m)
    (h : Γ.vertexSign (Γ.partner d).1 = -Γ.vertexSign d.1) :
    Γ.labelSign (Γ.partner d).2 = Γ.labelSign d.2 := by
  have h' := Γ.parity_rule d
  rw [h] at h'
  simpa using h'

/-- The endpoints of a labelled graph are the two ends of each of its edges; with finitely many
vertices and at least one label there are half as many edges as endpoints. -/
theorem exists_ends {V : Type} {m : ℕ} (Γ : LabelledGraph V m) :
    ∃ (E : Type) (ends : E × Bool ≃ V × ZMod m), (∀ e b, Γ.partner (ends (e, b)) = ends (e, !b)) ∧
      (Finite V → m ≠ 0 → Finite E ∧ 2 * Nat.card E = Nat.card V * m) := by
  classical
  let r : V × ZMod m → V × ZMod m → Prop := WellOrderingRel
  have hr : ∀ d, r d (Γ.partner d) ↔ ¬ r (Γ.partner d) d := fun d =>
    ⟨fun h h' => asymm_of r h h', fun h => (trichotomous_of r d (Γ.partner d)).resolve_right
      fun h' => h'.elim (fun e => partner_ne Γ d e.symm) h⟩
  let ends : {d // r d (Γ.partner d)} × Bool ≃ V × ZMod m :=
    { toFun := fun e => if e.2 then e.1 else Γ.partner e.1
      invFun := fun d => if h : r d (Γ.partner d) then (⟨d, h⟩, true) else
        (⟨Γ.partner d, by rw [Γ.partner_partner]; exact not_not.1 (mt (hr d).2 h)⟩, false)
      left_inv := by
        rintro ⟨⟨d, hd⟩, _ | _⟩
        · have h : ¬ r (Γ.partner d) d := (hr d).1 hd
          simp [Γ.partner_partner, h]
        · simp [hd]
      right_inv := fun d => by
        by_cases h : r d (Γ.partner d) <;> simp [h, Γ.partner_partner] }
  refine ⟨_, ends, ?_, fun hV hm => ?_⟩
  · rintro ⟨d, hd⟩ (_ | _) <;> simp [ends, Γ.partner_partner]
  · have : NeZero m := ⟨hm⟩
    refine ⟨inferInstance, ?_⟩
    have := Nat.card_congr ends
    simp only [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
      Nat.card_eq_fintype_card (α := ZMod m), ZMod.card] at this
    omega

/-- When the signs of the labels alternate, as for a surface that separates, edges with given ends
form a labelled graph exactly when they obey the parity rule in its usual form: an edge joins
vertices of one sign if and only if its labels have different parities. -/
theorem exists_alternating_iff {V E : Type} {m : ℕ} (ends : E × Bool ≃ V × ZMod m)
    (sign : V → ℤˣ) :
    (∃ Γ : LabelledGraph V m, (∀ e b, Γ.partner (ends (e, b)) = ends (e, !b)) ∧
      Γ.vertexSign = sign ∧ ∀ i, Γ.labelSign i = (-1) ^ i.val) ↔
    ∀ e, sign (ends (e, true)).1 = sign (ends (e, false)).1 ↔
      Odd ((ends (e, true)).2.val + (ends (e, false)).2.val) := by
  have key : ∀ (a b : ℤˣ) (i j : ℕ), a * (-1) ^ i = -(b * (-1) ^ j) ↔ (a = b ↔ Odd (i + j)) := by
    intro a b i j
    rcases Int.units_eq_one_or a with rfl | rfl <;>
      rcases Int.units_eq_one_or b with rfl | rfl <;>
      by_cases hi : Even i <;> by_cases hj : Even j <;>
      simp [← Nat.not_even_iff_odd, Nat.even_add, hi, hj]
  constructor
  · rintro ⟨Γ, hp, rfl, hl⟩ e
    have h := Γ.parity_rule (ends (e, false))
    rw [hp, hl, hl] at h
    exact (key _ _ _ _).1 h
  · intro h
    refine ⟨{ partner :=
                { toFun := fun d => ends ((ends.symm d).1, !(ends.symm d).2)
                  invFun := fun d => ends ((ends.symm d).1, !(ends.symm d).2)
                  left_inv := fun d => by simp
                  right_inv := fun d => by simp }
              partner_partner := fun d => by simp
              vertexSign := sign
              labelSign := fun i => (-1) ^ i.val
              parity_rule := fun d => ?_ }, fun e b => by simp, rfl, fun _ => rfl⟩
    obtain ⟨⟨e, b⟩, rfl⟩ := ends.surjective d
    have h' := (key _ _ _ _).2 (h e)
    cases b
    · simpa using h'
    · simpa using congrArg Neg.neg h'.symm

/-- A labelled graph with finitely many vertices is one of two graphs with the same edges: its labels
are the vertices of the other graph, with their signs, and its vertices are the labels there. -/
theorem exists_pairing {V : Type} {m : ℕ} [Finite V] [Nonempty V] (Γ : LabelledGraph V m) :
    ∃ (Γ' : LabelledGraph (ZMod m) (Nat.card V)) (P : Pairing Γ Γ'),
      P.label = id ∧ Function.Bijective P.label' :=
  Knot.LabelledGraph.exists_pairing Γ

/-- Around a positive vertex the corner after the endpoint `i` is `i` and the one before is
`i - 1`; around a negative vertex it is the other way round. -/
theorem corners_eq {V : Type} {m : ℕ} (Γ : LabelledGraph V m) (v : V) (i : ZMod m) :
    (Γ.vertexSign v = 1 → Γ.ccwCorner (v, i) = (v, i) ∧ Γ.cwCorner (v, i) = (v, i - 1)) ∧
      (Γ.vertexSign v = -1 → Γ.ccwCorner (v, i) = (v, i - 1) ∧ Γ.cwCorner (v, i) = (v, i)) := by
  constructor <;> intro h <;> constructor <;> simp [ccwCorner, cwCorner, h]

/-- The four faces of the digon on the sphere. -/
theorem isFaceMap_digon (Γ : LabelledGraph Bool 4)
    (hp : ∀ v i, Γ.partner (v, i) = (!v, if i = 0 ∨ i = 2 then i + 1 else i - 1))
    (hs : ∀ v, Γ.vertexSign v = 1) :
    Γ.IsFaceMap fun c => if c.2 = 0 ∨ c.2 = 2 ∨ c.1 then c.2 else c.2 + 2 := by
  rintro ⟨v, i⟩
  simp only [ccwCorner, cwCorner, hp, hs, if_true]
  revert v i
  decide

/-- The three faces of the theta graph on the sphere: one for each pair of adjacent labels. -/
theorem isFaceMap_theta (Γ : LabelledGraph Bool 3) (hp : ∀ v i, Γ.partner (v, i) = (!v, i))
    (hs : ∀ v, Γ.vertexSign v = if v then 1 else -1) : Γ.IsFaceMap fun c => c.2 := by
  rintro ⟨v, i⟩
  simp only [ccwCorner, cwCorner, hp, hs]
  revert v i
  decide

/-- The two corners of the loop that lie on one side of it share a face: keeping the vertex and
the label as the face breaks this for the digon. -/
theorem not_isFaceMap_id (Γ : LabelledGraph Bool 4)
    (hp : ∀ v i, Γ.partner (v, i) = (!v, if i = 0 ∨ i = 2 then i + 1 else i - 1))
    (hs : ∀ v, Γ.vertexSign v = 1) : ¬ Γ.IsFaceMap id := by
  intro h
  have h' := h (true, 0)
  simp only [ccwCorner, cwCorner, hp, hs, if_true, id_eq] at h'
  exact absurd (congrArg Prod.fst h') (by decide)

/-- Cutting along no edge, the two sides of the loop are one region. -/
theorem sameRegion_empty (Γ : LabelledGraph Unit 2) (hs : ∀ v, Γ.vertexSign v = 1) :
    Γ.SameRegion (fun c => c.2) ∅ 1 0 :=
  Relation.EqvGen.rel _ _ ⟨((), 1), by simp, by simp [ccwCorner, hs], by simp [cwCorner, hs]⟩

/-- A region is reached in either direction across an edge. -/
theorem sameRegion_back (Γ : LabelledGraph Bool 3)
    (hs : ∀ v, Γ.vertexSign v = if v then 1 else -1) :
    Γ.SameRegion (fun c => c.2) {d | d ≠ (true, 1)} 0 1 :=
  Relation.EqvGen.symm _ _
    (Relation.EqvGen.rel _ _ ⟨(true, 1), by simp, by simp [ccwCorner, hs], by simp [cwCorner, hs]⟩)

/-- Cutting along every edge leaves each face alone. -/
theorem not_sameRegion_univ {V F : Type} {m : ℕ} (Γ : LabelledGraph V m) (face : V × ZMod m → F)
    (a b : F) (hab : a ≠ b) : ¬ Γ.SameRegion face Set.univ a b := by
  intro h
  apply hab
  clear hab
  induction h with
  | rel _ _ h =>
    obtain ⟨d, hd, -⟩ := h
    exact absurd (Set.mem_univ d) hd
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Cutting along fewer edges leaves larger regions. -/
theorem sameRegion_of_subset {V F : Type} {m : ℕ} (Γ : LabelledGraph V m)
    (face : V × ZMod m → F) {A B : Set (V × ZMod m)} (hAB : A ⊆ B) {a b : F}
    (h : Γ.SameRegion face B a b) : Γ.SameRegion face A a b := by
  induction h with
  | rel x y h =>
    obtain ⟨d, hd, h'⟩ := h
    exact .rel _ _ ⟨d, fun hA => hd (hAB hA), h'⟩
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- Regions form an equivalence relation. -/
theorem equivalence_sameRegion {V F : Type} {m : ℕ} (Γ : LabelledGraph V m)
    (face : V × ZMod m → F) (A : Set (V × ZMod m)) : Equivalence (Γ.SameRegion face A) :=
  Relation.EqvGen.is_equivalence _

/-- Going out and back along one edge is no simple cycle. -/
theorem not_isSimpleCycle_backtrack (Γ : LabelledGraph Bool 4)
    (hp : ∀ v i, Γ.partner (v, i) = (!v, if i = 0 ∨ i = 2 then i + 1 else i - 1)) :
    ¬ Γ.IsSimpleCycle (fun k : ZMod 2 => if k = 0 then (true, 1) else (false, 0)) := by
  rintro ⟨-, -, h⟩
  refine h 0 ?_
  simp only [if_true, hp]
  decide

/-- A triangle of edges, run forwards, is a simple cycle. -/
theorem isSimpleCycle_triangle (Γ : LabelledGraph (ZMod 3) 2)
    (hp : ∀ v, Γ.partner (v, 1) = (v + 1, 0)) :
    Γ.IsSimpleCycle (fun k : ZMod 3 => (k, (1 : ZMod 2))) := by
  refine ⟨fun a b h => h, fun k => by simp [hp], fun k => ?_⟩
  rw [hp]
  simp

/-- A loop alone is a simple cycle, and on a surface with one face it does not separate. -/
theorem not_cyclesSeparate_loop (Γ : LabelledGraph Unit 2)
    (hp : ∀ d, Γ.partner d = (d.1, d.2 + 1)) : ¬ Γ.CyclesSeparate (fun _ => ()) := by
  intro h
  have hc : Γ.IsSimpleCycle (fun _ : ZMod 1 => ((), (0 : ZMod 2))) :=
    ⟨fun a b _ => Subsingleton.elim a b, fun _ => rfl, fun _ => by simp [hp]⟩
  obtain ⟨side, hside⟩ := h.2 1 _ hc
  exact (hside ((), 0)).2 ⟨0, Or.inl rfl⟩ rfl

/-- On the sphere the loop separates its two faces. -/
theorem cyclesSeparate_loop (Γ : LabelledGraph Unit 2)
    (hp : ∀ d, Γ.partner d = (d.1, d.2 + 1)) (hs : ∀ v, Γ.vertexSign v = 1) :
    Γ.CyclesSeparate (fun c => c.2) := by
  refine ⟨fun d => by simp [ccwCorner, cwCorner, hp, hs], fun p _ d _ =>
    ⟨fun i => decide (i = 0), fun e => ⟨fun _ => ?_, fun _ => ?_⟩⟩⟩
  · have key : ∀ a b : Unit × ZMod 2, b = a ∨ b = (a.1, a.2 + 1) := by decide
    exact ⟨0, by simpa [hp] using key (d 0) e⟩
  · obtain ⟨v, i⟩ := e
    simp only [ccwCorner, cwCorner, hs, if_true]
    have key : ∀ j : ZMod 2, decide (j = 0) ≠ decide (j - 1 = 0) := by decide
    exact key i

/-- On the sphere any two edges of the theta graph separate the face between them from the other
two faces. -/
theorem cyclesSeparate_theta (Γ : LabelledGraph Bool 3) (hp : ∀ v i, Γ.partner (v, i) = (!v, i))
    (hs : ∀ v, Γ.vertexSign v = if v then 1 else -1) : Γ.CyclesSeparate fun c => c.2 := by
  refine ⟨isFaceMap_theta Γ hp hs, fun p _ d hd => ?_⟩
  have hp2 : p ≤ 2 := by simpa using Nat.card_le_card_of_injective _ hd.1
  have hp0 := NeZero.ne p
  obtain rfl | rfl : p = 1 ∨ p = 2 := by omega
  · have h := hd.2.1 0
    rw [hp, Subsingleton.elim (0 + 1) (0 : ZMod 1)] at h
    exact absurd h (by simp)
  · have h0 := hd.2.1 0
    have h1 := hd.2.2 0
    obtain ⟨⟨v, i⟩, hi⟩ : ∃ a, d 0 = a := ⟨_, rfl⟩
    obtain ⟨⟨w, j⟩, hj⟩ : ∃ a, d 1 = a := ⟨_, rfl⟩
    rw [zero_add, hi, hj, hp] at h0 h1
    obtain rfl : (!v) = w := h0
    have hij : i ≠ j := fun h => h1 (by rw [h])
    refine ⟨fun f => decide (f = if j = i + 1 then i else j), fun ⟨u, k⟩ => ?_⟩
    have hex : (∃ l, (u, k) = d l ∨ (u, k) = Γ.partner (d l)) ↔ k = i ∨ k = j := by
      constructor
      · rintro ⟨l, h⟩
        obtain rfl | rfl := (by decide : ∀ l : ZMod 2, l = 0 ∨ l = 1) l
        · rw [hi, hp] at h
          exact Or.inl (h.elim (congrArg Prod.snd) (congrArg Prod.snd))
        · rw [hj, hp] at h
          exact Or.inr (h.elim (congrArg Prod.snd) (congrArg Prod.snd))
      · rintro (rfl | rfl)
        · refine ⟨0, ?_⟩
          rw [hi, hp]
          cases u <;> cases v <;> simp
        · refine ⟨1, ?_⟩
          rw [hj, hp]
          cases u <;> cases v <;> simp
    rw [hex]
    simp only [ccwCorner, cwCorner, hs]
    revert hij
    clear * -
    revert u i j k
    decide

/-- The faces of the digon between the labels `0, 1` and between `2, 3` are bounded by
Scharlemann cycles. -/
theorem isScharlemannCycle_digon (Γ : LabelledGraph Bool 4)
    (hp : ∀ v i, Γ.partner (v, i) = (!v, if i = 0 ∨ i = 2 then i + 1 else i - 1))
    (hs : ∀ v, Γ.vertexSign v = 1) (i : ZMod 4) (hi : i = 0 ∨ i = 2) :
    Γ.IsScharlemannCycle (fun c => if c.2 = 0 ∨ c.2 = 2 ∨ c.1 then c.2 else c.2 + 2) Set.univ
      (fun k : ZMod 2 => decide (k = 0)) i := by
  refine ⟨two_ne_zero, isFaceMap_digon Γ hp hs, ?_, fun _ => Set.mem_univ _,
    fun k => (hs _).trans (hs _).symm, ?_, ?_⟩
  · intro a b
    revert a b
    decide
  · intro k
    rw [hp]
    revert k
    rcases hi with rfl | rfl <;> decide
  · rcases hi with rfl | rfl <;> decide

/-- With at least two labels, the edges of a Scharlemann cycle form a simple cycle. -/
theorem isSimpleCycle_of_isScharlemannCycle {V F : Type} {m : ℕ} (hm : 1 < m)
    (Γ : LabelledGraph V m) (face : V × ZMod m → F) (L : Set V) {p : ℕ} (v : ZMod p → V)
    (i : ZMod m) (h : Γ.IsScharlemannCycle face L v i) :
    Γ.IsSimpleCycle fun k => (v k, i + 1) := by
  have : Fact (1 < m) := ⟨hm⟩
  obtain ⟨-, -, hv, -, -, he, -⟩ := h
  refine ⟨fun a b h => hv h, fun k => by simp [he], fun k h => ?_⟩
  rw [he] at h
  simp at h

/-- The Scharlemann cycles in a set are those of the graph whose vertices lie in the set. -/
theorem isScharlemannCycle_iff_univ {V F : Type} {m : ℕ} (Γ : LabelledGraph V m)
    (face : V × ZMod m → F) (L : Set V) {p : ℕ} (v : ZMod p → V) (i : ZMod m) :
    Γ.IsScharlemannCycle face L v i ↔
      (∀ k, v k ∈ L) ∧ Γ.IsScharlemannCycle face Set.univ v i :=
  ⟨fun ⟨h0, h1, h2, h3, h⟩ => ⟨h3, h0, h1, h2, fun _ => Set.mem_univ _, h⟩,
    fun ⟨h3, h0, h1, h2, _, h⟩ => ⟨h0, h1, h2, h3, h⟩⟩

/-- With two labels or more the vertices of a Scharlemann cycle of the graph have one sign by the
other conditions: where the sign changes, both corners of a vertex at an edge would lie in the
face. -/
theorem isScharlemannCycle_univ_iff {V F : Type} {m : ℕ} (hm : 1 < m) (Γ : LabelledGraph V m)
    (face : V × ZMod m → F) {p : ℕ} (v : ZMod p → V) (i : ZMod m) :
    Γ.IsScharlemannCycle face Set.univ v i ↔ p ≠ 0 ∧ Γ.IsFaceMap face ∧ Function.Injective v ∧
      (∀ k, Γ.partner (v k, i + 1) = (v (k + 1), i)) ∧
      ∀ c, face c = face (v 0, i) ↔ ∃ k, c = (v k, i) := by
  have : Fact (1 < m) := ⟨hm⟩
  refine ⟨fun ⟨h0, h1, h2, _, _, h⟩ => ⟨h0, h1, h2, h⟩,
    fun ⟨h0, h1, h2, he, hb⟩ => ⟨h0, h1, h2, fun _ => Set.mem_univ _, ?_, he, hb⟩⟩
  have : NeZero p := ⟨h0⟩
  have hne : ∀ k l, face (v k, i + 1) ≠ face (v l, i) := fun k l h => by
    obtain ⟨j, hj⟩ := (hb (v k, i + 1)).1 (h.trans ((hb _).2 ⟨l, rfl⟩))
    simpa using congrArg Prod.snd hj
  have hstep : ∀ k, Γ.vertexSign (v (k + 1)) = Γ.vertexSign (v k) := fun k => by
    have hp := Γ.partner_partner (v k, i + 1)
    have h := h1 (v k, i + 1)
    have h' := h1 (v (k + 1), i)
    rw [he] at hp h
    rw [hp] at h'
    rcases Int.units_eq_one_or (Γ.vertexSign (v k)) with a | a <;>
      rcases Int.units_eq_one_or (Γ.vertexSign (v (k + 1))) with b | b <;>
      simp [ccwCorner, cwCorner, a, b] at h h' ⊢
    exacts [hne _ _ h, hne _ _ h'.symm]
  intro k
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective k
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, hstep, ih]

/-- A cycle that leaves the set is none in it. -/
theorem not_isScharlemannCycle_outside {F : Type} (Γ : LabelledGraph Bool 4)
    (face : Bool × ZMod 4 → F) (i : ZMod 4) :
    ¬ Γ.IsScharlemannCycle face {true} (fun k : ZMod 2 => decide (k = 0)) i := by
  rintro ⟨-, -, -, h, -⟩
  exact absurd (h 1) (by decide)

/-- The edges must join adjacent labels: the theta graph has no Scharlemann cycle. -/
theorem not_isScharlemannCycle_theta (Γ : LabelledGraph Bool 3)
    (hp : ∀ v i, Γ.partner (v, i) = (!v, i)) (i : ZMod 3) :
    ¬ Γ.IsScharlemannCycle (fun c => c.2) Set.univ (fun k : ZMod 2 => decide (k = 0)) i := by
  rintro ⟨-, -, -, -, -, h, -⟩
  have h0 := congrArg Prod.snd (h 0)
  rw [hp] at h0
  have key : ∀ j : ZMod 3, j + 1 ≠ j := by decide
  exact key i h0

/-- The corners of the cycle must be all the corners of its face. -/
theorem not_isScharlemannCycle_one_face (Γ : LabelledGraph Bool 4) :
    ¬ Γ.IsScharlemannCycle (fun _ => ()) Set.univ (fun k : ZMod 2 => decide (k = 0)) 0 := by
  rintro ⟨-, -, -, -, -, -, h⟩
  exact absurd ((h (true, 1)).1 rfl) (by decide)

/-- The faces must follow the edges: a colouring that singles out the corners of the cycle, but
puts the two corners on one side of another edge in two faces, gives no Scharlemann cycle. -/
theorem not_isScharlemannCycle_of_not_isFaceMap (Γ : LabelledGraph Bool 4)
    (hp : ∀ v i, Γ.partner (v, i) = (!v, if i = 0 ∨ i = 2 then i + 1 else i - 1))
    (hs : ∀ v, Γ.vertexSign v = 1) :
    ¬ Γ.IsScharlemannCycle (fun c => if c.2 = 0 then none else some c) Set.univ
      (fun k : ZMod 2 => decide (k = 0)) 0 := by
  intro h
  have h' := h.2.1 (true, 2)
  simp only [ccwCorner, cwCorner, hp, hs, if_true] at h'
  exact absurd h' (by decide)

/-- An infinite chain of edges is no cycle. -/
theorem not_isScharlemannCycle_chain {V F : Type} {m : ℕ} (Γ : LabelledGraph V m)
    (face : V × ZMod m → F) (v : ZMod 0 → V) (i : ZMod m) :
    ¬ Γ.IsScharlemannCycle face Set.univ v i :=
  fun h => h.1 rfl

/-- An edge between vertices of opposite signs, with one label at both ends, lies on no
Scharlemann cycle. -/
theorem not_isScharlemannCycle_antiparallel (Γ : LabelledGraph Bool 1)
    (hs : ∀ v, Γ.vertexSign v = if v then 1 else -1) (face : Bool × ZMod 1 → Unit) :
    ¬ Γ.IsScharlemannCycle face Set.univ (fun k : ZMod 2 => decide (k = 0)) 0 := by
  intro h
  have h' := h.2.2.2.2.1 1
  rw [hs, hs] at h'
  exact absurd h' (by decide)

/-- The four faces of the digon are its boundary walks: every face map is constant on each of
them, so it comes from them by uniting faces. -/
theorem digon_faces_finest {F : Type} (Γ : LabelledGraph Bool 4)
    (hp : ∀ v i, Γ.partner (v, i) = (!v, if i = 0 ∨ i = 2 then i + 1 else i - 1))
    (hs : ∀ v, Γ.vertexSign v = 1) (g : Bool × ZMod 4 → F) (hg : Γ.IsFaceMap g) :
    g (true, 0) = g (false, 0) ∧ g (true, 2) = g (false, 2) ∧ g (true, 1) = g (false, 3) ∧
      g (true, 3) = g (false, 1) := by
  have h := fun v i => hg (v, i)
  simp only [ccwCorner, cwCorner, hp, hs, if_true] at h
  have e := fun v => And.intro (h v 0) (And.intro (h v 1) (And.intro (h v 2) (h v 3)))
  have et := e true
  have ef := e false
  simp (config := { decide := true }) at et ef
  tauto

/-- A face map stays one when faces are united, as on a surface of higher genus. -/
theorem isFaceMap_comp {V F G : Type} {m : ℕ} (Γ : LabelledGraph V m) {face : V × ZMod m → F}
    (h : Γ.IsFaceMap face) (f : F → G) : Γ.IsFaceMap (f ∘ face) :=
  fun d => congrArg f (h d)

/-- If the cycles separate after faces are united, they separate before. -/
theorem cyclesSeparate_of_comp {V F G : Type} {m : ℕ} (Γ : LabelledGraph V m)
    {face : V × ZMod m → F} (hface : Γ.IsFaceMap face) (f : F → G)
    (h : Γ.CyclesSeparate (f ∘ face)) : Γ.CyclesSeparate face :=
  ⟨hface, fun p _ d hd => by
    obtain ⟨side, hside⟩ := h.2 p d hd
    exact ⟨side ∘ f, hside⟩⟩

/-- On the sphere every simple cycle separates, whether the graph is connected or not. -/
theorem cyclesSeparate_of_isSphereFaceMap {V F : Type} {m : ℕ} [Fintype F] (Γ : LabelledGraph V m)
    {face : V × ZMod m → F} (h : Γ.IsSphereFaceMap face) : Γ.CyclesSeparate face :=
  ⟨h.isFaceMap, fun _ _ _ hd => h.exists_side hd⟩

/-- Across a loop that separates, the two sides are different faces. -/
theorem face_ne_of_cyclesSeparate {V F : Type} {m : ℕ} (Γ : LabelledGraph V m)
    {face : V × ZMod m → F} (h : Γ.CyclesSeparate face) (d : V × ZMod m)
    (hd : (Γ.partner d).1 = d.1) : face (Γ.ccwCorner d) ≠ face (Γ.cwCorner d) := by
  have hne : Γ.partner d ≠ d := partner_ne Γ d
  obtain ⟨side, hside⟩ := h.2 1 (fun _ => d)
    ⟨fun a b _ => Subsingleton.elim a b, fun _ => hd, fun _ => hne⟩
  exact fun e => (hside d).2 ⟨0, Or.inl rfl⟩ (congrArg side e)

/-- Two crossed loops at a vertex have a single boundary walk: a face map gives all their corners
one face, so they lie on a torus. -/
theorem face_eq_of_crossedLoops {F : Type} (Γ : LabelledGraph Unit 4)
    (hp : ∀ d, Γ.partner d = (d.1, d.2 + 2)) (hs : ∀ v, Γ.vertexSign v = 1)
    (face : Unit × ZMod 4 → F) (hf : Γ.IsFaceMap face) (c c' : Unit × ZMod 4) :
    face c = face c' := by
  have h : ∀ i : ZMod 4, face ((), i) = face ((), i + 1) := fun i => by
    have h' := hf ((), i)
    simp only [ccwCorner, cwCorner, hp, hs, if_true] at h'
    rwa [add_sub_assoc, show (2 : ZMod 4) - 1 = 1 by decide] at h'
  have key : ∀ c, face c = face ((), 0) := by
    rintro ⟨v, i⟩
    fin_cases i
    exacts [rfl, (h 0).symm, (h 1).symm.trans (h 0).symm,
      ((h 2).symm.trans (h 1).symm).trans (h 0).symm]
  exact (key c).trans (key c').symm

/-- Neither of two crossed loops separates, however the corners are given faces: on the torus there
is one face, and with a face for each corner the map is no face map. -/
theorem not_cyclesSeparate_crossedLoops {F : Type} (Γ : LabelledGraph Unit 4)
    (hp : ∀ d, Γ.partner d = (d.1, d.2 + 2)) (hs : ∀ v, Γ.vertexSign v = 1)
    (face : Unit × ZMod 4 → F) : ¬ Γ.CyclesSeparate face := fun h =>
  face_ne_of_cyclesSeparate Γ h ((), 0) (by simp [hp])
    (face_eq_of_crossedLoops Γ hp hs face h.1 _ _)

end Knot.LabelledGraph.Examples
