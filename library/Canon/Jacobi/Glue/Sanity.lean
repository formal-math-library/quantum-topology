import Canon.Jacobi.Glue
import Canon.Jacobi.WheelDiagram
import Canon.Lemmas.Jacobi.TangleIso
import Canon.Lemmas.Jacobi.VertexFree
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.BigOperators

/-!
# Tests for the gluing of legs and the diagrammatic differential operators

Small diagrams are glued into each other and the results are compared with the values that the
definition of `∂_C` asks for: the wheel with two spokes glued into two struts gives eight times
the wheel; glued into the wheel with four spokes it gives eight times the diagram in which it
sits on two neighbouring spokes plus four times the diagram in which it sits on two opposite
spokes; a strut glued onto a strut closes a circle and is not counted; only legs of the chosen
colour are used; the wheel with two spokes glued at one colour into two struts that each have
one leg of that colour gives twice the wheel with both legs of the other colour; and glued at
one colour into a strut of that colour together with a strut with one leg of each colour it
gives four times the wheel with one leg of each colour.
-/

namespace Jacobi

namespace GlueSanity

/-- The kinds of the sites of an open diagram: one free colour. -/
def open1 : Unit → SiteKind := fun _ => SiteKind.asterisk

/-- Two free colours, named `true` and `false`. -/
def open2 : Bool → SiteKind := fun _ => SiteKind.asterisk

/-- The graph without trivalent vertices on the legs `0, …, n - 1` in which an edge joins the
leg `i` to the leg `f i`. -/
def chordGraph {n : ℕ} (f : Fin n → Fin n) (hf : ∀ i, f (f i) = i) (hf' : ∀ i, f i ≠ i) :
    Diagram (Fin 0) (Fin n) where
  pair := Function.Involutive.toPerm (Sum.map id f) (by
    rintro (x | i)
    · rfl
    · exact congrArg Sum.inr (hf i))
  pair_pair := by
    rintro (x | i)
    · rfl
    · exact congrArg Sum.inr (hf i)
  pair_ne := by
    rintro (⟨v, _⟩ | i) h
    · exact v.elim0
    · exact hf' i (Sum.inr_injective h)

/-- The strut: one edge that joins the two legs `0` and `1`, both of the one colour. -/
abbrev strut : TangleDiagram Unit where
  V := Fin 0
  L := Fin 2
  graph := chordGraph ![1, 0] (by decide) (by decide)
  legs := fun _ => [0, 1]
  legs_nodup := fun _ => by decide
  legs_disjoint := fun s t h => absurd (Subsingleton.elim s t) h
  legs_cover := fun l => ⟨(), (by decide : ∀ l : Fin 2, l ∈ [0, 1]) l⟩
  linked_leg := fun v => v.elim0

/-- The other end of the strut at a leg, for two struts on the legs `0, 1` and `2, 3`. -/
def partner : Fin 4 → Fin 4 := ![1, 0, 3, 2]

/-- Two struts side by side: an edge joins the legs `0` and `1`, another the legs `2` and `3`;
all legs have the one colour. -/
abbrev twoStruts : TangleDiagram Unit where
  V := Fin 0
  L := Fin 4
  graph := chordGraph partner (by decide) (by decide)
  legs := fun _ => [0, 1, 2, 3]
  legs_nodup := fun _ => by decide
  legs_disjoint := fun s t h => absurd (Subsingleton.elim s t) h
  legs_cover := fun l => ⟨(), (by decide : ∀ l : Fin 4, l ∈ [0, 1, 2, 3]) l⟩
  linked_leg := fun v => v.elim0

/-- Two struts with legs of two colours, one colour for each strut: the strut on the legs `0`
and `1` has the colour `true`, the strut on the legs `2` and `3` the colour `false`. -/
abbrev sortedStruts : TangleDiagram Bool where
  V := Fin 0
  L := Fin 4
  graph := chordGraph partner (by decide) (by decide)
  legs := fun s => if s then [0, 1] else [2, 3]
  legs_nodup := by decide
  legs_disjoint := by
    rintro (_ | _) (_ | _) h <;> simp at h ⊢
  legs_cover := by decide
  linked_leg := fun v => v.elim0

/-- Two struts with legs of two colours, both colours on each strut: the legs `0` and `2` have
the colour `true`, their partners `1` and `3` the colour `false`. -/
abbrev mixedStruts : TangleDiagram Bool where
  V := Fin 0
  L := Fin 4
  graph := chordGraph partner (by decide) (by decide)
  legs := fun s => if s then [0, 2] else [1, 3]
  legs_nodup := by decide
  legs_disjoint := by
    rintro (_ | _) (_ | _) h <;> simp at h ⊢
  legs_cover := by decide
  linked_leg := fun v => v.elim0

theorem injective_pair {α : Type*} {a b : α} (h : a ≠ b) : Function.Injective ![a, b] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- A way of gluing the legs of `C` to legs of `D`, given by an injective map of the legs. -/
def gluing {S : Type} (C : TangleDiagram Unit) (D : TangleDiagram S) (f : C.L → D.L)
    (hf : Function.Injective f) : C.L ↪ D.L :=
  ⟨f, hf⟩

/-- A sum over the injective maps from a set of two elements is a sum over the ordered pairs of
distinct elements. -/
theorem sum_embedding_two {α M : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid M]
    (F : (Fin 2 ↪ α) → M) :
    ∑ φ, F φ = ∑ a, ∑ b, if h : a ≠ b then F ⟨![a, b], injective_pair h⟩ else 0 := by
  rw [← Fintype.sum_prod_type' (f := fun a b => if h : a ≠ b then F ⟨![a, b], injective_pair h⟩
    else 0)]
  refine Finset.sum_of_injOn (fun φ : Fin 2 ↪ α => (φ 0, φ 1)) ?_ (fun _ _ => Finset.mem_univ _)
    ?_ ?_
  · intro φ _ ψ _ h
    ext i
    fin_cases i
    exacts [congrArg Prod.fst h, congrArg Prod.snd h]
  · rintro ⟨a, b⟩ - hab
    by_cases h : a ≠ b
    · exact absurd ⟨⟨![a, b], injective_pair h⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩ hab
    · exact dif_neg h
  · intro φ _
    rw [dif_pos (φ.injective.ne (by decide))]
    congr 1
    ext i
    fin_cases i <;> rfl

/-- A sum of copies of one element over the ordered pairs with a property counts the pairs. -/
theorem sum_pairs_const {n : ℕ} {M : Type*} [AddCommMonoid M] (P : Fin n → Fin n → Prop)
    [∀ a b, Decidable (P a b)] (x : M) :
    ∑ a, ∑ b, (if P a b then x else 0)
      = (Finset.univ.filter fun p : Fin n × Fin n => P p.1 p.2).card • x := by
  rw [← Fintype.sum_prod_type' (f := fun a b => if P a b then x else 0), Finset.sum_ite,
    Finset.sum_const_zero, add_zero, Finset.sum_const]

/-! ### The matching and the chains of glued edges -/

/-- The matching that glues the two legs of a diagram to the legs `0` and `2` of four legs: the
glued legs are exchanged in pairs and the legs `1` and `3` stay in place. -/
theorem matching_values :
    (Sum.elim ![0, 1] ![2, 3, 4, 5] ∘
      Diagram.matching (⟨![0, 2], by decide⟩ : Fin 2 ↪ Fin 4) : Fin 2 ⊕ Fin 4 → Fin 6)
      = Sum.elim ![2, 4] ![0, 3, 1, 5] := by
  decide

/-- When a strut is glued to legs `a` and `b` of different struts, the chain of edges that starts
at the free leg of the first strut runs through the three struts and ends at the free leg of
the other one. -/
theorem glueEnd_through_strut : ∀ (a b : Fin 4) (h : a ≠ b), partner a ≠ b →
    (strut.graph.sum twoStruts.graph).glueEnd
        (Diagram.matching (gluing strut twoStruts ![a, b] (injective_pair h)))
        (Sum.inr (Sum.inr (partner a)))
      = Sum.inr (Sum.inr (partner b)) := by
  decide

/-- Gluing a strut into two struts closes a circle exactly when its two legs are glued to the
two ends of the same strut. -/
theorem glueProper_strut_twoStruts_iff : ∀ (a b : Fin 4) (h : a ≠ b),
    (strut.graph.sum twoStruts.graph).GlueProper
      (Diagram.matching (gluing strut twoStruts ![a, b] (injective_pair h))) ↔ partner a ≠ b := by
  decide

/-- A strut can be glued into two struts exactly when its legs go to different struts. -/
theorem glueAdmissible_strut_twoStruts_iff : ∀ (a b : Fin 4) (h : a ≠ b),
    strut.GlueAdmissible twoStruts (gluing strut twoStruts ![a, b] (injective_pair h))
      ↔ partner a ≠ b := by
  decide

/-- A strut cannot be glued onto a strut: the result would be a circle. -/
theorem not_glueAdmissible_strut_strut : ∀ (a b : Fin 2) (h : a ≠ b),
    ¬ strut.GlueAdmissible strut (gluing strut strut ![a, b] (injective_pair h)) := by
  decide

/-- The wheel with two spokes can be glued into two struts exactly when its legs go to different
struts: otherwise the wheel and one strut form a component without legs. -/
theorem glueAdmissible_wheel_twoStruts_iff : ∀ (a b : Fin 4) (h : a ≠ b),
    (wheelDiagram 2).GlueAdmissible twoStruts
      (gluing (wheelDiagram 2) twoStruts ![a, b] (injective_pair h)) ↔ partner a ≠ b := by
  decide

/-- The wheel with two spokes cannot be glued onto itself: no leg would remain. -/
theorem not_glueAdmissible_wheel_wheel : ∀ (a b : Fin 2) (h : a ≠ b),
    ¬ (wheelDiagram 2).GlueAdmissible (wheelDiagram 2)
      (gluing (wheelDiagram 2) (wheelDiagram 2) ![a, b] (injective_pair h)) := by
  decide

/-- The legs of a glued diagram are the legs that were not used, in their old order. -/
theorem legs_glueInto_strut_twoStruts : ∀ (a b : Fin 4) (h : a ≠ b)
    (hadm : strut.GlueAdmissible twoStruts (gluing strut twoStruts ![a, b] (injective_pair h))),
    ((strut.glueInto twoStruts _ hadm).legs ()).map Subtype.val
      = (([0, 1, 2, 3] : List (Fin 4)).filter fun x => x ≠ a ∧ x ≠ b).map Sum.inr := by
  decide

/-! ### The wheel with two spokes glued into two struts -/

theorem mem_legs_twoStruts : ∀ l : Fin 4, l ∈ twoStruts.legs () := by
  decide

theorem fixed_partner : ∀ (a b : Fin 4) (h : a ≠ b), partner a ≠ b → ∀ i : Fin 2,
    Diagram.matching (⟨![a, b], injective_pair h⟩ : Fin 2 ↪ Fin 4) (Sum.inr (partner (![a, b] i)))
      = Sum.inr (partner (![a, b] i)) := by
  decide

theorem farLeg_bijective : ∀ (a b : Fin 4) (h : a ≠ b) (hab : partner a ≠ b),
    Function.Bijective (fun i : Fin 2 =>
      (⟨Sum.inr (partner (![a, b] i)), fixed_partner a b h hab i⟩ :
        {x : Fin 2 ⊕ Fin 4 //
          Diagram.matching (⟨![a, b], injective_pair h⟩ : Fin 2 ↪ Fin 4) x = x})) := by
  decide

/-- The wheel with two spokes glued into two struts along legs `a` and `b` of different
struts. -/
def wheelInStruts (a b : Fin 4) (h : a ≠ b) (hab : partner a ≠ b) : TangleDiagram Unit :=
  (wheelDiagram 2).glueInto twoStruts (gluing (wheelDiagram 2) twoStruts ![a, b]
    (injective_pair h)) ((glueAdmissible_wheel_twoStruts_iff a b h).mpr hab)

/-- The vertices of the wheel as vertices of the glued diagram. -/
def rimVertex (a b : Fin 4) (h : a ≠ b) (hab : partner a ≠ b) :
    (wheelDiagram 2).V ≃ (wheelInStruts a b h hab).V :=
  (Equiv.sumEmpty (Fin 2) (Fin 0)).symm

/-- The free leg at the far end of the strut to which a leg of the wheel is glued. -/
noncomputable def farLeg (a b : Fin 4) (h : a ≠ b) (hab : partner a ≠ b) :
    (wheelDiagram 2).L ≃ (wheelInStruts a b h hab).L :=
  Equiv.ofBijective _ (farLeg_bijective a b h hab)

theorem wheelInStruts_pair : ∀ (a b : Fin 4) (h : a ≠ b) (hab : partner a ≠ b)
    (x : HalfEdge (wheelDiagram 2).V (wheelDiagram 2).L),
    (wheelInStruts a b h hab).graph.pair
        (TangleDiagram.halfEdgeEquiv (rimVertex a b h hab) (farLeg a b h hab) x)
      = TangleDiagram.halfEdgeEquiv (rimVertex a b h hab) (farLeg a b h hab)
        ((wheelDiagram 2).graph.pair x) := by
  decide

theorem wheelInStruts_legs : ∀ (a b : Fin 4) (h : a ≠ b) (hab : partner a ≠ b),
    ((wheelInStruts a b h hab).legs ()).Perm
      (((wheelDiagram 2).legs ()).map (farLeg a b h hab)) := by
  decide

/-- Gluing the wheel with two spokes into two struts, along legs of different struts, gives the
wheel with two spokes again: the struts only lengthen its spokes. -/
theorem glueInto_wheel_twoStruts_iso (a b : Fin 4) (h : a ≠ b)
    (hadm : (wheelDiagram 2).GlueAdmissible twoStruts
      (gluing (wheelDiagram 2) twoStruts ![a, b] (injective_pair h))) :
    TangleDiagram.Iso open1 (wheelDiagram 2) ((wheelDiagram 2).glueInto twoStruts _ hadm) :=
  have hab := (glueAdmissible_wheel_twoStruts_iff a b h).mp hadm
  TangleDiagram.Iso.of_pair (rimVertex a b h hab) (farLeg a b h hab)
    (wheelInStruts_pair a b h hab) (fun _ => wheelInStruts_legs a b h hab)

/-- The value `∂_{w₂}` on two struts: of the twelve ways of gluing the two legs of the wheel
`w₂` to two of the four legs, exactly the eight that use both struts are admissible, the other
four leaving a component without legs; each of the eight gives `w₂`, so the value is `8 w₂`. -/
theorem diffOp_wheel_twoStruts :
    (∀ (a b : Fin 4) (h : a ≠ b),
      (wheelDiagram 2).GlueAdmissible twoStruts
        (gluing (wheelDiagram 2) twoStruts ![a, b] (injective_pair h)) ↔ partner a ≠ b) ∧
    (wheelDiagram 2).diffOp ℚ open1 () twoStruts
      = 8 • TangleSpace.of ℚ open1 (wheelDiagram 2) := by
  refine ⟨glueAdmissible_wheel_twoStruts_iff, ?_⟩
  unfold TangleDiagram.diffOp
  refine (sum_embedding_two (α := Fin 4) _).trans ?_
  refine (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    (?_ : _ = if a ≠ b ∧ partner a ≠ b then TangleSpace.of ℚ open1 (wheelDiagram 2) else 0)).trans
      ?_
  · by_cases h : a ≠ b
    · rw [dif_pos h]
      by_cases hab : partner a ≠ b
      · have hadm := (glueAdmissible_wheel_twoStruts_iff a b h).mpr hab
        rw [if_pos ⟨h, hab⟩, dif_pos ⟨fun l => mem_legs_twoStruts _, hadm⟩]
        exact TangleSpace.of_iso (glueInto_wheel_twoStruts_iso a b h hadm)
      · rw [if_neg (fun h' => hab h'.2),
          dif_neg (fun h' => hab ((glueAdmissible_wheel_twoStruts_iff a b h).mp h'.2))]
    · rw [dif_neg h, if_neg (fun h' => h h'.1)]
  · rw [sum_pairs_const]
    rfl

/-! ### The wheel with two spokes glued into the wheel with four spokes -/

/-- Every trivalent vertex of a graph is joined to a leg if the search from the legs finds it. -/
theorem linked_leg_of_decide {V L : Type} [Fintype V] [Fintype L] [DecidableEq V] [DecidableEq L]
    (G : Diagram V L)
    (h : ∀ v : V, @decide _ (Diagram.decidableLinkedLeg G (Sum.inl v)) = true) (v : V) :
    ∃ l : L, G.Linked (Sum.inl v) (Sum.inr l) :=
  @of_decide_eq_true _ (Diagram.decidableLinkedLeg G (Sum.inl v)) (h v)

/-- The other end of the edge at a half-edge, for a graph given by the list of its edges; a
half-edge at which no listed edge ends is returned unchanged. -/
def partnerIn {V L : Type} [DecidableEq V] [DecidableEq L]
    (E : List (HalfEdge V L × HalfEdge V L)) (x : HalfEdge V L) : HalfEdge V L :=
  match E.find? fun e => e.1 = x ∨ e.2 = x with
  | some e => if e.1 = x then e.2 else e.1
  | none => x

/-- The graph whose edges are listed, each edge by its two half-edges. -/
def edgeGraph {V L : Type} [DecidableEq V] [DecidableEq L] [Finite V] [Finite L]
    (E : List (HalfEdge V L × HalfEdge V L))
    (h : ∀ x, partnerIn E (partnerIn E x) = x) (h' : ∀ x, partnerIn E x ≠ x) : Diagram V L where
  pair := Function.Involutive.toPerm (partnerIn E) h
  pair_pair := h
  pair_ne := h'

/-- The edges of the wheel with two spokes glued into the wheel with four spokes. The vertices
`Sum.inl 0`, `Sum.inl 1` of the small wheel are joined by two edges, the vertices `Sum.inr 0`,
…, `Sum.inr 3` of the large wheel form its rim; the spokes of the small wheel end at the
vertices `c 0` and `c 1` of the rim, and the spokes at the vertices `u 0` and `u 1` of the rim
end at the two legs. -/
def wheelInWheelEdges (c u : Fin 2 → Fin 4) :
    List (HalfEdge (Fin 2 ⊕ Fin 4) (Fin 2) × HalfEdge (Fin 2 ⊕ Fin 4) (Fin 2)) :=
  [(Sum.inl (Sum.inl 0, 1), Sum.inl (Sum.inl 1, 2)),
    (Sum.inl (Sum.inl 1, 1), Sum.inl (Sum.inl 0, 2)),
    (Sum.inl (Sum.inr 0, 1), Sum.inl (Sum.inr 1, 2)),
    (Sum.inl (Sum.inr 1, 1), Sum.inl (Sum.inr 2, 2)),
    (Sum.inl (Sum.inr 2, 1), Sum.inl (Sum.inr 3, 2)),
    (Sum.inl (Sum.inr 3, 1), Sum.inl (Sum.inr 0, 2)),
    (Sum.inl (Sum.inl 0, 0), Sum.inl (Sum.inr (c 0), 0)),
    (Sum.inl (Sum.inl 1, 0), Sum.inl (Sum.inr (c 1), 0)),
    (Sum.inl (Sum.inr (u 0), 0), Sum.inr 0),
    (Sum.inl (Sum.inr (u 1), 0), Sum.inr 1)]

/-- The wheel with two spokes glued to two neighbouring spokes of the wheel with four spokes:
to the spokes at the vertices `0` and `1` of the rim; the spokes at `2` and `3` keep their
legs. -/
abbrev wheelOnSide : TangleDiagram Unit where
  V := Fin 2 ⊕ Fin 4
  L := Fin 2
  graph := edgeGraph (wheelInWheelEdges ![0, 1] ![2, 3]) (by decide) (by decide)
  legs := fun _ => [0, 1]
  legs_nodup := fun _ => by decide
  legs_disjoint := fun s t h => absurd (Subsingleton.elim s t) h
  legs_cover := fun l => ⟨(), (by decide : ∀ l : Fin 2, l ∈ [0, 1]) l⟩
  linked_leg := linked_leg_of_decide _ (by decide)

/-- The wheel with two spokes glued to two opposite spokes of the wheel with four spokes: to the
spokes at the vertices `0` and `2` of the rim; the spokes at `1` and `3` keep their legs. -/
abbrev wheelAcross : TangleDiagram Unit where
  V := Fin 2 ⊕ Fin 4
  L := Fin 2
  graph := edgeGraph (wheelInWheelEdges ![0, 2] ![1, 3]) (by decide) (by decide)
  legs := fun _ => [0, 1]
  legs_nodup := fun _ => by decide
  legs_disjoint := fun s t h => absurd (Subsingleton.elim s t) h
  legs_cover := fun l => ⟨(), (by decide : ∀ l : Fin 2, l ∈ [0, 1]) l⟩
  linked_leg := linked_leg_of_decide _ (by decide)

/-- The wheel with two spokes can be glued to any two legs of the wheel with four spokes. -/
theorem glueAdmissible_wheel_wheel_four : ∀ (a b : Fin 4) (h : a ≠ b),
    (wheelDiagram 2).GlueAdmissible (wheelDiagram 4)
      (gluing (wheelDiagram 2) (wheelDiagram 4) ![a, b] (injective_pair h)) := by
  decide

/-- The wheel with two spokes glued into the wheel with four spokes along the legs `a`, `b`. -/
def wheelInWheel (a b : Fin 4) (h : a ≠ b) : TangleDiagram Unit :=
  (wheelDiagram 2).glueInto (wheelDiagram 4)
    (gluing (wheelDiagram 2) (wheelDiagram 4) ![a, b] (injective_pair h))
    (glueAdmissible_wheel_wheel_four a b h)

/-- The turn of the rim of the large wheel that brings the vertices `0` and `1`, or `0` and `2`,
to the two vertices at which the small wheel is glued. -/
def rimTurn (a b : Fin 4) : Fin 4 := if b = a + 3 then b else a

/-- Whether the two vertices of the small wheel have to be exchanged. -/
def hubTurn (a b : Fin 4) : Fin 2 := if b = a + 3 then 1 else 0

/-- The vertices of the two wheels, turned, as vertices of the glued diagram. -/
def turnVertex (a b : Fin 4) (h : a ≠ b) : Fin 2 ⊕ Fin 4 ≃ (wheelInWheel a b h).V :=
  Equiv.sumCongr (Equiv.addRight (hubTurn a b)) (Equiv.addRight (rimTurn a b))

theorem fixed_turn : ∀ (a b : Fin 4) (h : a ≠ b) (u : Fin 4), u + rimTurn a b ≠ a →
    u + rimTurn a b ≠ b →
    Diagram.matching (⟨![a, b], injective_pair h⟩ : Fin 2 ↪ Fin 4) (Sum.inr (u + rimTurn a b))
      = Sum.inr (u + rimTurn a b) := by
  decide

theorem freeLeg_ne : ∀ (a b : Fin 4) (_ : a ≠ b) (i : Fin 2),
    (if b = a + 2 then ![1, 3] else ![2, 3] : Fin 2 → Fin 4) i + rimTurn a b ≠ a ∧
    (if b = a + 2 then ![1, 3] else ![2, 3] : Fin 2 → Fin 4) i + rimTurn a b ≠ b := by
  decide

theorem freeLeg_bijective : ∀ (a b : Fin 4) (h : a ≠ b),
    Function.Bijective (fun i : Fin 2 =>
      (⟨Sum.inr ((if b = a + 2 then ![1, 3] else ![2, 3] : Fin 2 → Fin 4) i + rimTurn a b),
        fixed_turn a b h _ (freeLeg_ne a b h i).1 (freeLeg_ne a b h i).2⟩ :
        {x : Fin 2 ⊕ Fin 4 //
          Diagram.matching (⟨![a, b], injective_pair h⟩ : Fin 2 ↪ Fin 4) x = x})) := by
  decide

/-- The two legs that are left, as legs of the glued diagram. -/
noncomputable def freeLeg (a b : Fin 4) (h : a ≠ b) : Fin 2 ≃ (wheelInWheel a b h).L :=
  Equiv.ofBijective _ (freeLeg_bijective a b h)

theorem wheelInWheel_pair_onSide : ∀ (a b : Fin 4) (h : a ≠ b), b ≠ a + 2 →
    ∀ x : HalfEdge wheelOnSide.V wheelOnSide.L,
    (wheelInWheel a b h).graph.pair
        (TangleDiagram.halfEdgeEquiv (turnVertex a b h) (freeLeg a b h) x)
      = TangleDiagram.halfEdgeEquiv (turnVertex a b h) (freeLeg a b h)
        (wheelOnSide.graph.pair x) := by
  decide

theorem wheelInWheel_pair_across : ∀ (a b : Fin 4) (h : a ≠ b), b = a + 2 →
    ∀ x : HalfEdge wheelAcross.V wheelAcross.L,
    (wheelInWheel a b h).graph.pair
        (TangleDiagram.halfEdgeEquiv (turnVertex a b h) (freeLeg a b h) x)
      = TangleDiagram.halfEdgeEquiv (turnVertex a b h) (freeLeg a b h)
        (wheelAcross.graph.pair x) := by
  decide

theorem wheelInWheel_legs : ∀ (a b : Fin 4) (h : a ≠ b),
    ((wheelInWheel a b h).legs ()).Perm (([0, 1] : List (Fin 2)).map (freeLeg a b h)) := by
  decide

theorem mem_legs_wheel_four (l : Fin 4) : l ∈ (wheelDiagram 4).legs () :=
  List.mem_finRange l

/-- The value `∂_{w₂} (w₄)`: each of the twelve ways of gluing the two legs of the wheel `w₂`
to two of the four legs of the wheel `w₄` is admissible; the eight ways that use neighbouring
spokes give the same class, and so do the four ways that use opposite spokes. -/
theorem diffOp_wheel_two_wheel_four :
    (∀ (a b : Fin 4) (h : a ≠ b),
      (wheelDiagram 2).GlueAdmissible (wheelDiagram 4)
        (gluing (wheelDiagram 2) (wheelDiagram 4) ![a, b] (injective_pair h))) ∧
    (wheelDiagram 2).diffOp ℚ open1 () (wheelDiagram 4)
      = 8 • TangleSpace.of ℚ open1 wheelOnSide + 4 • TangleSpace.of ℚ open1 wheelAcross := by
  refine ⟨glueAdmissible_wheel_wheel_four, ?_⟩
  unfold TangleDiagram.diffOp
  refine (sum_embedding_two (α := Fin 4) _).trans ?_
  refine (Finset.sum_congr rfl fun (a : Fin 4) _ => Finset.sum_congr rfl fun (b : Fin 4) _ =>
    (?_ : _ = (if a ≠ b ∧ b ≠ a + 2 then TangleSpace.of ℚ open1 wheelOnSide else 0)
      + (if a ≠ b ∧ b = a + 2 then TangleSpace.of ℚ open1 wheelAcross else 0))).trans ?_
  · by_cases h : a ≠ b
    · rw [dif_pos h,
        dif_pos ⟨fun l => mem_legs_wheel_four _, glueAdmissible_wheel_wheel_four a b h⟩]
      by_cases hab : b = a + 2
      · rw [if_neg (fun h' => h'.2 hab), if_pos ⟨h, hab⟩, zero_add]
        exact TangleSpace.of_iso (TangleDiagram.Iso.of_pair (turnVertex a b h) (freeLeg a b h)
          (wheelInWheel_pair_across a b h hab) (fun _ => wheelInWheel_legs a b h))
      · rw [if_pos ⟨h, hab⟩, if_neg (fun h' => hab h'.2), add_zero]
        exact TangleSpace.of_iso (TangleDiagram.Iso.of_pair (turnVertex a b h) (freeLeg a b h)
          (wheelInWheel_pair_onSide a b h hab) (fun _ => wheelInWheel_legs a b h))
    · rw [dif_neg h, if_neg (fun h' => h h'.1), if_neg (fun h' => h h'.1), add_zero]
  · simp only [Finset.sum_add_distrib]
    rw [sum_pairs_const, sum_pairs_const]
    rfl

/-! ### Vanishing -/

/-- The operator of a diagram `C` with legs vanishes on every diagram that has no more legs
than `C`: if all legs were glued, a circle would close or no leg would remain. -/
theorem diffOp_eq_zero_of_card_le {S : Type} (k : Type*) [CommRing k] (κ : S → SiteKind) (s : S)
    (C : TangleDiagram Unit) (D : TangleDiagram S) (hC : Nonempty C.L)
    (h : Fintype.card D.L ≤ Fintype.card C.L) : C.diffOp k κ s D = 0 := by
  unfold TangleDiagram.diffOp
  refine Finset.sum_eq_zero fun φ _ => dif_neg ?_
  rintro ⟨-, hv, hp, hl⟩
  have hsurj : Function.Surjective φ :=
    ((Fintype.bijective_iff_injective_and_card φ).mpr
      ⟨φ.injective, le_antisymm (Fintype.card_le_of_injective φ φ.injective) h⟩).2
  have hmoved : ∀ x : C.L ⊕ D.L, Diagram.matching φ x ≠ x := by
    rintro (l | y) hx
    · exact Sum.inr_ne_inl hx
    · obtain ⟨l, rfl⟩ := hsurj y
      rw [Diagram.matching, dif_pos ⟨l, rfl⟩] at hx
      exact Sum.inl_ne_inr hx
  obtain ⟨l⟩ := hC
  have hpl := hp (Sum.inl l)
  generalize (C.graph.sum D.graph).chase (Diagram.matching φ) _ (Sum.inr (Sum.inl l)) = y at hpl
  rcases y with ⟨v, i⟩ | x
  · obtain ⟨l', -⟩ := hl v
    exact hmoved l'.1 l'.2
  · exact hmoved x (Sum.inr_injective hpl)

/-- A strut glued onto a strut closes a circle: neither of the two ways of gluing is admissible,
and `∂` of the strut vanishes on the strut. -/
theorem diffOp_strut_strut :
    (∀ (a b : Fin 2) (h : a ≠ b),
      ¬ strut.GlueAdmissible strut (gluing strut strut ![a, b] (injective_pair h))) ∧
    strut.diffOp ℚ open1 () strut = 0 :=
  ⟨not_glueAdmissible_strut_strut,
    diffOp_eq_zero_of_card_le ℚ open1 () strut strut ⟨(0 : Fin 2)⟩ le_rfl⟩

/-- The wheel `w₂` glued onto itself leaves no leg: neither of the two ways of gluing is
admissible, and the operator `∂_{w₂}` vanishes on the wheel `w₂`, which has as many legs. -/
theorem diffOp_wheel_wheel :
    (∀ (a b : Fin 2) (h : a ≠ b),
      ¬ (wheelDiagram 2).GlueAdmissible (wheelDiagram 2)
        (gluing (wheelDiagram 2) (wheelDiagram 2) ![a, b] (injective_pair h))) ∧
    (wheelDiagram 2).diffOp ℚ open1 () (wheelDiagram 2) = 0 :=
  ⟨not_glueAdmissible_wheel_wheel,
    diffOp_eq_zero_of_card_le ℚ open1 () (wheelDiagram 2) (wheelDiagram 2) ⟨(0 : Fin 2)⟩ le_rfl⟩

/-! ### Legs of two colours -/

theorem not_gluing_strut_sortedStruts : ∀ (a b : Fin 4) (h : a ≠ b),
    ¬ ((∀ l, (⟨![a, b], injective_pair h⟩ : Fin 2 ↪ Fin 4) l ∈ sortedStruts.legs true) ∧
      strut.GlueAdmissible sortedStruts
        (gluing strut sortedStruts ![a, b] (injective_pair h))) := by
  decide

/-- Only legs of the chosen colour are used: when the two legs of that colour are the ends of
one strut, the strut cannot be glued to them, although legs of the other colour are there. -/
theorem diffOp_strut_sortedStruts : strut.diffOp ℚ open2 true sortedStruts = 0 := by
  unfold TangleDiagram.diffOp
  refine (sum_embedding_two (α := Fin 4) _).trans ?_
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  by_cases h : a ≠ b
  · rw [dif_pos h]
    exact dif_neg (not_gluing_strut_sortedStruts a b h)
  · rw [dif_neg h]

/-- The strut both of whose legs have the colour `false`. -/
abbrev falseStrut : TangleDiagram Bool where
  V := Fin 0
  L := Fin 2
  graph := chordGraph ![1, 0] (by decide) (by decide)
  legs := fun s => if s then [] else [0, 1]
  legs_nodup := by decide
  legs_disjoint := by
    rintro (_ | _) (_ | _) h <;> simp at h ⊢
  legs_cover := by decide
  linked_leg := fun v => v.elim0

/-- In the two struts with both colours on each strut, a strut can be glued to legs of the
colour `true` in two ways: to the legs `0` and `2`, in either order. -/
theorem gluing_strut_mixedStruts_iff : ∀ (a b : Fin 4) (h : a ≠ b),
    ((∀ l, (⟨![a, b], injective_pair h⟩ : Fin 2 ↪ Fin 4) l ∈ mixedStruts.legs true) ∧
      strut.GlueAdmissible mixedStruts (gluing strut mixedStruts ![a, b] (injective_pair h)))
      ↔ (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) := by
  decide

/-- The strut glued into the two struts with mixed colours along the legs `a` and `b`. -/
def strutInMixed (a b : Fin 4) (h : a ≠ b)
    (hadm : strut.GlueAdmissible mixedStruts (gluing strut mixedStruts ![a, b]
      (injective_pair h))) : TangleDiagram Bool :=
  strut.glueInto mixedStruts (gluing strut mixedStruts ![a, b] (injective_pair h)) hadm

/-- The glued diagram has no trivalent vertices, like the strut. -/
def noVertexMixed (a b : Fin 4) (h : a ≠ b)
    (hadm : strut.GlueAdmissible mixedStruts (gluing strut mixedStruts ![a, b]
      (injective_pair h))) : falseStrut.V ≃ (strutInMixed a b h hadm).V :=
  (Equiv.sumEmpty (Fin 0) (Fin 0)).symm

/-- The free leg at the far end of the strut to which a leg of the glued strut goes. -/
noncomputable def farLegMixed (a b : Fin 4) (h : a ≠ b) (hab : partner a ≠ b)
    (hadm : strut.GlueAdmissible mixedStruts (gluing strut mixedStruts ![a, b]
      (injective_pair h))) : falseStrut.L ≃ (strutInMixed a b h hadm).L :=
  Equiv.ofBijective _ (farLeg_bijective a b h hab)

theorem strutInMixed_pair : ∀ (a b : Fin 4) (h : a ≠ b) (hab : partner a ≠ b)
    (hadm : strut.GlueAdmissible mixedStruts (gluing strut mixedStruts ![a, b]
      (injective_pair h))) (x : HalfEdge falseStrut.V falseStrut.L),
    (strutInMixed a b h hadm).graph.pair
        (TangleDiagram.halfEdgeEquiv (noVertexMixed a b h hadm) (farLegMixed a b h hab hadm) x)
      = TangleDiagram.halfEdgeEquiv (noVertexMixed a b h hadm) (farLegMixed a b h hab hadm)
        (falseStrut.graph.pair x) := by
  decide

theorem strutInMixed_legs : ∀ (a b : Fin 4) (h : a ≠ b) (hab : partner a ≠ b)
    (hadm : strut.GlueAdmissible mixedStruts (gluing strut mixedStruts ![a, b]
      (injective_pair h))),
    (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) → ∀ s : Bool,
    ((strutInMixed a b h hadm).legs s).Perm
      ((falseStrut.legs s).map (farLegMixed a b h hab hadm)) := by
  decide

theorem partner_ne_of_mixed : ∀ a b : Fin 4, (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) → partner a ≠ b := by
  decide

/-- The operator of the strut at the colour `true`, on two struts that each have one leg of
that colour: the strut can be glued to these two legs only, in two ways, the chain of edges then
running through the three struts, and a strut with two legs of the other colour is left. -/
theorem diffOp_strut_mixedStruts :
    (∀ (a b : Fin 4) (h : a ≠ b),
      ((∀ l, (⟨![a, b], injective_pair h⟩ : Fin 2 ↪ Fin 4) l ∈ mixedStruts.legs true) ∧
        strut.GlueAdmissible mixedStruts (gluing strut mixedStruts ![a, b] (injective_pair h)))
        ↔ (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)) ∧
    strut.diffOp ℚ open2 true mixedStruts = 2 • TangleSpace.of ℚ open2 falseStrut := by
  refine ⟨gluing_strut_mixedStruts_iff, ?_⟩
  unfold TangleDiagram.diffOp
  refine (sum_embedding_two (α := Fin 4) _).trans ?_
  refine (Finset.sum_congr rfl fun (a : Fin 4) _ => Finset.sum_congr rfl fun (b : Fin 4) _ =>
    (?_ : _ = if a ≠ b ∧ ((a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)) then
      TangleSpace.of ℚ open2 falseStrut else 0)).trans ?_
  · by_cases h : a ≠ b
    · rw [dif_pos h]
      by_cases hc : (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)
      · have hadm := (gluing_strut_mixedStruts_iff a b h).mpr hc
        have hab := partner_ne_of_mixed a b hc
        rw [if_pos ⟨h, hc⟩]
        refine (dif_pos hadm).trans ?_
        exact TangleSpace.of_iso (TangleDiagram.Iso.of_pair (noVertexMixed a b h hadm.2)
          (farLegMixed a b h hab hadm.2) (strutInMixed_pair a b h hab hadm.2)
          (strutInMixed_legs a b h hab hadm.2 hc))
      · rw [if_neg (fun h' => hc h'.2)]
        exact dif_neg (fun h' => hc ((gluing_strut_mixedStruts_iff a b h).mp h'))
    · rw [dif_neg h, if_neg (fun h' => h h'.1)]
  · rw [sum_pairs_const]
    rfl

/-- The wheel with two spokes both of whose legs have the colour `false`. -/
abbrev falseWheel : TangleDiagram Bool where
  V := Fin 2
  L := Fin 2
  graph := wheelGraph 2
  legs := fun s => if s then [] else [0, 1]
  legs_nodup := by decide
  legs_disjoint := by
    rintro (_ | _) (_ | _) h <;> simp at h ⊢
  legs_cover := by decide
  linked_leg := fun v => ⟨v, Relation.ReflTransGen.single ⟨Sum.inl (v, 0), rfl, rfl⟩⟩

/-- In the two struts with both colours on each strut, the wheel with two spokes can be glued to
legs of the colour `true` in two ways: to the legs `0` and `2`, in either order. -/
theorem gluing_wheel_mixedStruts_iff : ∀ (a b : Fin 4) (h : a ≠ b),
    ((∀ l, (⟨![a, b], injective_pair h⟩ : Fin 2 ↪ Fin 4) l ∈ mixedStruts.legs true) ∧
      (wheelDiagram 2).GlueAdmissible mixedStruts
        (gluing (wheelDiagram 2) mixedStruts ![a, b] (injective_pair h)))
      ↔ (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) := by
  decide

/-- The wheel with two spokes glued into the two struts with mixed colours along the legs `a`
and `b`. -/
def wheelInMixed (a b : Fin 4) (h : a ≠ b)
    (hadm : (wheelDiagram 2).GlueAdmissible mixedStruts
      (gluing (wheelDiagram 2) mixedStruts ![a, b] (injective_pair h))) : TangleDiagram Bool :=
  (wheelDiagram 2).glueInto mixedStruts (gluing (wheelDiagram 2) mixedStruts ![a, b]
    (injective_pair h)) hadm

/-- The vertices of the wheel as vertices of the glued diagram. -/
def rimVertexMixed (a b : Fin 4) (h : a ≠ b)
    (hadm : (wheelDiagram 2).GlueAdmissible mixedStruts
      (gluing (wheelDiagram 2) mixedStruts ![a, b] (injective_pair h))) :
    falseWheel.V ≃ (wheelInMixed a b h hadm).V :=
  (Equiv.sumEmpty (Fin 2) (Fin 0)).symm

/-- The free leg at the far end of the strut to which a leg of the wheel is glued. -/
noncomputable def farLegWheelMixed (a b : Fin 4) (h : a ≠ b) (hab : partner a ≠ b)
    (hadm : (wheelDiagram 2).GlueAdmissible mixedStruts
      (gluing (wheelDiagram 2) mixedStruts ![a, b] (injective_pair h))) :
    falseWheel.L ≃ (wheelInMixed a b h hadm).L :=
  Equiv.ofBijective _ (farLeg_bijective a b h hab)

theorem wheelInMixed_pair : ∀ (a b : Fin 4) (h : a ≠ b) (hab : partner a ≠ b)
    (hadm : (wheelDiagram 2).GlueAdmissible mixedStruts
      (gluing (wheelDiagram 2) mixedStruts ![a, b] (injective_pair h)))
    (x : HalfEdge falseWheel.V falseWheel.L),
    (wheelInMixed a b h hadm).graph.pair
        (TangleDiagram.halfEdgeEquiv (rimVertexMixed a b h hadm)
          (farLegWheelMixed a b h hab hadm) x)
      = TangleDiagram.halfEdgeEquiv (rimVertexMixed a b h hadm)
        (farLegWheelMixed a b h hab hadm) (falseWheel.graph.pair x) := by
  decide

theorem wheelInMixed_legs : ∀ (a b : Fin 4) (h : a ≠ b) (hab : partner a ≠ b)
    (hadm : (wheelDiagram 2).GlueAdmissible mixedStruts
      (gluing (wheelDiagram 2) mixedStruts ![a, b] (injective_pair h))),
    (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) → ∀ s : Bool,
    ((wheelInMixed a b h hadm).legs s).Perm
      ((falseWheel.legs s).map (farLegWheelMixed a b h hab hadm)) := by
  decide

/-- The operator of the wheel with two spokes at the colour `true`, on two struts that each have
one leg of that colour: the wheel can be glued to these two legs only, in two ways, the struts
then lengthening its spokes, and the wheel with two legs of the other colour is left. All the
legs of the chosen colour are used, and legs of the other colour remain. -/
theorem diffOp_wheel_mixedStruts :
    (∀ (a b : Fin 4) (h : a ≠ b),
      ((∀ l, (⟨![a, b], injective_pair h⟩ : Fin 2 ↪ Fin 4) l ∈ mixedStruts.legs true) ∧
        (wheelDiagram 2).GlueAdmissible mixedStruts
          (gluing (wheelDiagram 2) mixedStruts ![a, b] (injective_pair h)))
        ↔ (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)) ∧
    (wheelDiagram 2).diffOp ℚ open2 true mixedStruts = 2 • TangleSpace.of ℚ open2 falseWheel := by
  refine ⟨gluing_wheel_mixedStruts_iff, ?_⟩
  unfold TangleDiagram.diffOp
  refine (sum_embedding_two (α := Fin 4) _).trans ?_
  refine (Finset.sum_congr rfl fun (a : Fin 4) _ => Finset.sum_congr rfl fun (b : Fin 4) _ =>
    (?_ : _ = if a ≠ b ∧ ((a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)) then
      TangleSpace.of ℚ open2 falseWheel else 0)).trans ?_
  · by_cases h : a ≠ b
    · rw [dif_pos h]
      by_cases hc : (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)
      · have hadm := (gluing_wheel_mixedStruts_iff a b h).mpr hc
        have hab := partner_ne_of_mixed a b hc
        rw [if_pos ⟨h, hc⟩]
        refine (dif_pos hadm).trans ?_
        exact TangleSpace.of_iso (TangleDiagram.Iso.of_pair (rimVertexMixed a b h hadm.2)
          (farLegWheelMixed a b h hab hadm.2) (wheelInMixed_pair a b h hab hadm.2)
          (wheelInMixed_legs a b h hab hadm.2 hc))
      · rw [if_neg (fun h' => hc h'.2)]
        exact dif_neg (fun h' => hc ((gluing_wheel_mixedStruts_iff a b h).mp h'))
    · rw [dif_neg h, if_neg (fun h' => h h'.1)]
  · rw [sum_pairs_const]
    rfl

/-! ### Three legs of one colour and one leg of another -/

/-- A strut with both legs of the colour `0` and a strut with one leg of each colour: an edge
joins the legs `0` and `1`, another the legs `2` and `3`; the legs `0`, `1`, `2` have the colour
`0`, in this order, and the leg `3` has the colour `1`. -/
abbrev strutMixed : TangleDiagram (Fin 2) where
  V := Fin 0
  L := Fin 4
  graph := chordGraph partner (by decide) (by decide)
  legs := ![[0, 1, 2], [3]]
  legs_nodup := by decide
  legs_disjoint := by
    have h : ∀ (s t : Fin 2), s ≠ t → ∀ a : Fin 4,
        a ∈ (![[0, 1, 2], [3]] : Fin 2 → List (Fin 4)) s →
          a ∈ (![[0, 1, 2], [3]] : Fin 2 → List (Fin 4)) t → False := by decide
    exact fun s t hst a ha hb => h s t hst a ha hb
  legs_cover := by decide
  linked_leg := fun v => v.elim0

/-- The wheel with two spokes whose legs have the colours `0` and `1`. -/
abbrev mixedWheel : TangleDiagram (Fin 2) where
  V := Fin 2
  L := Fin 2
  graph := wheelGraph 2
  legs := fun s => [s]
  legs_nodup := fun _ => List.nodup_singleton _
  legs_disjoint := fun s t h => by simpa using Ne.symm h
  legs_cover := fun l => ⟨l, by simp⟩
  linked_leg := fun v => ⟨v, Relation.ReflTransGen.single ⟨Sum.inl (v, 0), rfl, rfl⟩⟩

/-- The wheel with two spokes can be glued to legs of the colour `0` of the two struts, the
second of which has one leg of each colour, exactly when its legs go to different struts. -/
theorem gluing_wheel_strutMixed_iff : ∀ (a b : Fin 4) (h : a ≠ b),
    ((∀ l, (⟨![a, b], injective_pair h⟩ : Fin 2 ↪ Fin 4) l ∈ strutMixed.legs 0) ∧
      (wheelDiagram 2).GlueAdmissible strutMixed
        (gluing (wheelDiagram 2) strutMixed ![a, b] (injective_pair h)))
      ↔ a ≠ 3 ∧ b ≠ 3 ∧ partner a ≠ b := by
  decide

/-- The wheel with two spokes glued into these two struts along the legs `a` and `b`. -/
def wheelInStrutMixed (a b : Fin 4) (h : a ≠ b)
    (hadm : (wheelDiagram 2).GlueAdmissible strutMixed
      (gluing (wheelDiagram 2) strutMixed ![a, b] (injective_pair h))) : TangleDiagram (Fin 2) :=
  (wheelDiagram 2).glueInto strutMixed (gluing (wheelDiagram 2) strutMixed ![a, b]
    (injective_pair h)) hadm

/-- The half turn of the wheel that brings its second spoke to the strut with a leg of the
colour `1`. -/
def spokeTurn (a : Fin 4) : Fin 2 := if a = 2 then 1 else 0

/-- The vertices of the wheel, turned, as vertices of the glued diagram. -/
def rimVertexStrutMixed (a b : Fin 4) (h : a ≠ b)
    (hadm : (wheelDiagram 2).GlueAdmissible strutMixed
      (gluing (wheelDiagram 2) strutMixed ![a, b] (injective_pair h))) :
    mixedWheel.V ≃ (wheelInStrutMixed a b h hadm).V :=
  (Equiv.addRight (spokeTurn a)).trans (Equiv.sumEmpty (Fin 2) (Fin 0)).symm

/-- The free leg at the far end of the strut to which a leg of the turned wheel is glued. -/
noncomputable def farLegStrutMixed (a b : Fin 4) (h : a ≠ b) (hab : partner a ≠ b)
    (hadm : (wheelDiagram 2).GlueAdmissible strutMixed
      (gluing (wheelDiagram 2) strutMixed ![a, b] (injective_pair h))) :
    mixedWheel.L ≃ (wheelInStrutMixed a b h hadm).L :=
  (Equiv.addRight (spokeTurn a)).trans (Equiv.ofBijective _ (farLeg_bijective a b h hab))

/-- The turned wheel and the glued diagram have the same edges. -/
theorem wheelInStrutMixed_pair : ∀ (a b : Fin 4) (h : a ≠ b) (hab : partner a ≠ b)
    (hadm : (wheelDiagram 2).GlueAdmissible strutMixed
      (gluing (wheelDiagram 2) strutMixed ![a, b] (injective_pair h)))
    (x : HalfEdge mixedWheel.V mixedWheel.L),
    (wheelInStrutMixed a b h hadm).graph.pair
        (TangleDiagram.halfEdgeEquiv (rimVertexStrutMixed a b h hadm)
          (farLegStrutMixed a b h hab hadm) x)
      = TangleDiagram.halfEdgeEquiv (rimVertexStrutMixed a b h hadm)
        (farLegStrutMixed a b h hab hadm) (mixedWheel.graph.pair x) := by
  decide

/-- The turned wheel and the glued diagram have the same leg of each colour. -/
theorem wheelInStrutMixed_legs : ∀ (a b : Fin 4) (h : a ≠ b) (hab : partner a ≠ b)
    (hadm : (wheelDiagram 2).GlueAdmissible strutMixed
      (gluing (wheelDiagram 2) strutMixed ![a, b] (injective_pair h))),
    a ≠ 3 → b ≠ 3 → ∀ s : Fin 2,
    (wheelInStrutMixed a b h hadm).legs s
      = (mixedWheel.legs s).map (farLegStrutMixed a b h hab hadm) := by
  decide

/-- The operator of the wheel with two spokes at the colour `0`, on a strut of that colour
together with a strut that has one leg of each colour: of the six ways of gluing the two legs
of the wheel to two of the three legs of the colour `0`, the four that use both struts count,
and each gives the wheel with one leg of each colour. -/
theorem diffOp_wheel_strutMixed (κ : Fin 2 → SiteKind) :
    (∀ (a b : Fin 4) (h : a ≠ b),
      ((∀ l, (⟨![a, b], injective_pair h⟩ : Fin 2 ↪ Fin 4) l ∈ strutMixed.legs 0) ∧
        (wheelDiagram 2).GlueAdmissible strutMixed
          (gluing (wheelDiagram 2) strutMixed ![a, b] (injective_pair h)))
        ↔ a ≠ 3 ∧ b ≠ 3 ∧ partner a ≠ b) ∧
    (wheelDiagram 2).diffOp ℚ κ (0 : Fin 2) strutMixed = 4 • TangleSpace.of ℚ κ mixedWheel := by
  refine ⟨gluing_wheel_strutMixed_iff, ?_⟩
  unfold TangleDiagram.diffOp
  refine (sum_embedding_two (α := Fin 4) _).trans ?_
  refine (Finset.sum_congr rfl fun (a : Fin 4) _ => Finset.sum_congr rfl fun (b : Fin 4) _ =>
    (?_ : _ = if a ≠ b ∧ a ≠ 3 ∧ b ≠ 3 ∧ partner a ≠ b then
      TangleSpace.of ℚ κ mixedWheel else 0)).trans ?_
  · by_cases h : a ≠ b
    · rw [dif_pos h]
      by_cases hc : a ≠ 3 ∧ b ≠ 3 ∧ partner a ≠ b
      · have hadm := (gluing_wheel_strutMixed_iff a b h).mpr hc
        rw [if_pos ⟨h, hc⟩]
        refine (dif_pos hadm).trans ?_
        exact TangleSpace.of_iso (TangleDiagram.Iso.of_pair (rimVertexStrutMixed a b h hadm.2)
          (farLegStrutMixed a b h hc.2.2 hadm.2) (wheelInStrutMixed_pair a b h hc.2.2 hadm.2)
          fun s => SiteKind.SameLegs.of_eq _
            (wheelInStrutMixed_legs a b h hc.2.2 hadm.2 hc.1 hc.2.1 s))
      · rw [if_neg (fun h' => hc h'.2)]
        exact dif_neg (fun h' => hc ((gluing_wheel_strutMixed_iff a b h).mp h'))
    · rw [dif_neg h, if_neg (fun h' => h h'.1)]
  · rw [sum_pairs_const]
    rfl

/-! ### The empty diagram -/

/-- The only way of gluing the empty diagram into a diagram. -/
def emptyGluing {S : Type} (D : TangleDiagram S) : (wheelDiagram 0).L ↪ D.L :=
  ⟨fun l => Fin.elim0 l, fun l => Fin.elim0 l⟩

theorem glueAdmissible_empty_twoStruts :
    (wheelDiagram 0).GlueAdmissible twoStruts (emptyGluing twoStruts) := by
  decide

theorem fixed_emptyGluing : ∀ l : Fin 4,
    Diagram.matching (⟨fun l => Fin.elim0 l, fun l => Fin.elim0 l⟩ : Fin 0 ↪ Fin 4) (Sum.inr l)
      = Sum.inr l := by
  decide

theorem keptLeg_bijective : Function.Bijective (fun l : Fin 4 =>
    (⟨Sum.inr l, fixed_emptyGluing l⟩ : {x : Fin 0 ⊕ Fin 4 //
      Diagram.matching (⟨fun l => Fin.elim0 l, fun l => Fin.elim0 l⟩ : Fin 0 ↪ Fin 4) x = x})) := by
  decide

/-- Two struts with the empty diagram glued in. -/
def emptyInStruts : TangleDiagram Unit :=
  (wheelDiagram 0).glueInto twoStruts (emptyGluing twoStruts) glueAdmissible_empty_twoStruts

/-- The glued diagram has no trivalent vertices, like the two struts. -/
def noVertexEmpty : twoStruts.V ≃ emptyInStruts.V :=
  (Equiv.sumEmpty (Fin 0) (Fin 0)).symm

/-- The legs of two struts as legs of the diagram obtained by gluing the empty diagram in. -/
noncomputable def keptLeg : twoStruts.L ≃ emptyInStruts.L :=
  Equiv.ofBijective _ keptLeg_bijective

theorem emptyInStruts_pair : ∀ x : HalfEdge twoStruts.V twoStruts.L,
    emptyInStruts.graph.pair (TangleDiagram.halfEdgeEquiv noVertexEmpty keptLeg x)
      = TangleDiagram.halfEdgeEquiv noVertexEmpty keptLeg (twoStruts.graph.pair x) := by
  decide

theorem emptyInStruts_legs :
    (emptyInStruts.legs ()).Perm ((twoStruts.legs ()).map keptLeg) := by
  decide

/-- The operator of the empty diagram returns the diagram it is applied to. -/
theorem diffOp_empty_twoStruts :
    (wheelDiagram 0).diffOp ℚ open1 () twoStruts = TangleSpace.of ℚ open1 twoStruts := by
  unfold TangleDiagram.diffOp
  rw [Fintype.sum_eq_single (emptyGluing twoStruts)
    (fun φ hφ => absurd (DFunLike.ext _ _ fun l => Fin.elim0 l) hφ)]
  refine (dif_pos ⟨fun l => Fin.elim0 l, glueAdmissible_empty_twoStruts⟩).trans ?_
  exact TangleSpace.of_iso (TangleDiagram.Iso.of_pair noVertexEmpty keptLeg emptyInStruts_pair
    (fun _ => emptyInStruts_legs))

theorem glueAdmissible_empty_empty :
    (wheelDiagram 0).GlueAdmissible (wheelDiagram 0) (emptyGluing (wheelDiagram 0)) := by
  decide

theorem noLeg_bijective : Function.Bijective (fun l : Fin 0 =>
    (Fin.elim0 l : {x : Fin 0 ⊕ Fin 0 //
      Diagram.matching (⟨fun l => Fin.elim0 l, fun l => Fin.elim0 l⟩ : Fin 0 ↪ Fin 0) x = x})) := by
  decide

/-- The empty diagram with the empty diagram glued in. -/
def emptyInEmpty : TangleDiagram Unit :=
  (wheelDiagram 0).glueInto (wheelDiagram 0) (emptyGluing (wheelDiagram 0))
    glueAdmissible_empty_empty

/-- The glued diagram has no trivalent vertices. -/
def noVertexEmptyEmpty : (wheelDiagram 0).V ≃ emptyInEmpty.V :=
  (Equiv.sumEmpty (Fin 0) (Fin 0)).symm

/-- The glued diagram has no legs. -/
noncomputable def noLeg : (wheelDiagram 0).L ≃ emptyInEmpty.L :=
  Equiv.ofBijective _ noLeg_bijective

theorem emptyInEmpty_pair : ∀ x : HalfEdge (wheelDiagram 0).V (wheelDiagram 0).L,
    emptyInEmpty.graph.pair (TangleDiagram.halfEdgeEquiv noVertexEmptyEmpty noLeg x)
      = TangleDiagram.halfEdgeEquiv noVertexEmptyEmpty noLeg ((wheelDiagram 0).graph.pair x) := by
  decide

theorem emptyInEmpty_legs :
    (emptyInEmpty.legs ()).Perm (((wheelDiagram 0).legs ()).map noLeg) := by
  decide

/-- The operator of the empty diagram returns the empty diagram when applied to it. -/
theorem diffOp_empty_empty :
    (wheelDiagram 0).diffOp ℚ open1 () (wheelDiagram 0)
      = TangleSpace.of ℚ open1 (wheelDiagram 0) := by
  unfold TangleDiagram.diffOp
  rw [Fintype.sum_eq_single (emptyGluing (wheelDiagram 0))
    (fun φ hφ => absurd (DFunLike.ext _ _ fun l => Fin.elim0 l) hφ)]
  refine (dif_pos ⟨fun l => Fin.elim0 l, glueAdmissible_empty_empty⟩).trans ?_
  exact TangleSpace.of_iso (TangleDiagram.Iso.of_pair noVertexEmptyEmpty noLeg emptyInEmpty_pair
    (fun _ => emptyInEmpty_legs))

/-- The class of the empty diagram is not zero, so the operator of the empty diagram does not
vanish on it. -/
theorem diffOp_empty_empty_ne_zero :
    (wheelDiagram 0).diffOp ℚ open1 () (wheelDiagram 0) ≠ 0 := by
  rw [diffOp_empty_empty]
  exact TangleSpace.of_ne_zero_of_card_eq_zero ℚ open1 (wheelDiagram 0) rfl

end GlueSanity





end Jacobi
