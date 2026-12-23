/-
Tests for the evaluation of coloured graphs in a disc.
-/
import Canon.BordismPresentation.StringNet.Value
import Canon.BordismPresentation.StringNet.Witnesses.TriangleValue
import Canon.Lemmas.BordismPresentation.StringNet.Evaluation.Exists
import Canon.Lemmas.BordismPresentation.StringNet.Evaluation.Unique
import Canon.Lemmas.BordismPresentation.StringNet.Forest.Central
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.DiscIsotopy
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Reparam
import Canon.Lemmas.BordismPresentation.StringNet.Planar.Evaluation
import Canon.Lemmas.BordismPresentation.StringNet.Value.Exists
import Canon.Lemmas.BordismPresentation.StringNet.Value.Linear
import Canon.Lemmas.BordismPresentation.StringNet.Words.Slide
import Canon.Lemmas.Supplements.StringNet.EdgeColour
import Canon.Lemmas.Supplements.StringNet.EveryLeg
import Canon.Published3.StringNet.BoundaryValue

/-!
# Tests for `HasValue`

The composition along a cut straightens a zigzag and closes two half circles to the trace, and the
rotation of a coevaluation is the other coevaluation. An isolated vertex has its colour as value.
The legs of a graph with a value lie on the frontier of the piece, so no list with an inner point is
one, and each has the outgoing colour of the edge through it. A strand with two bends has a value,
composed along a cut from the bottom to the top, and two vertices joined by two edges have one,
composed along a cut that both edges cross. A counterclockwise circle in the plane, drawn as a
triangle and cut twice, has as value the right trace of the identity of its colour, the dimension in
a spherical category. A leg is no more than a point with a signed colour, standing for that colour
or its dual. A strand reversed with the dual colour has the same value, read through the pivotal
isomorphism. Where the unit has only scalar endomorphisms a graph has at most one value on given
legs in a disc, so the circle has no other value, and a graph inside the open disc has exactly one
value without legs.

Kirillov's Theorem 2.3 says that there is exactly one way to assign vectors to the coloured graphs
in a disc with its conditions (1)–(3), and `existsUnique_evaluation` proves it with `HasValue` as
this assignment. Of the single properties: every graph transversal to a disc has a value, its legs
are the crossings of the rim in counterclockwise order, the value is linear in the colour of a
vertex and additive in that of an edge, isomorphic colourings have the same value, parallel edges
count as one edge coloured by their product, the value does not change when the graph is replaced in
a smaller disc by one with the same value there, a piecewise-linear change of coordinates of the
disc only moves the legs, and an isotopy inside the disc keeps the value. Every point of the plane
with every signed colour is a leg at the rim of some disc.
-/

namespace BordismPresentation.StringNet.ValueSanity

universe s v u

open CategoryTheory MonoidalCategory Autonomous Set
open scoped ComplexConjugate

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- A counterclockwise circle in the square has as value the right trace of the identity of its
colour: two cuts, a vertex and two bends compose to it. -/
theorem hasValue_circle (X : C) :
    HasValue (Triangle.data X) id unitSquare [] (PivotalCategoryB.rightTrace (𝟙 X)) :=
  Triangle.hasValue_square X

/-- In a spherical category the value of the circle is the dimension of its colour. -/
theorem hasValue_circle_dim [IsSpherical C] (X : C) :
    HasValue (Triangle.data X) id unitSquare [] (PivotalCategoryB.dim X) := by
  have h : PivotalCategoryB.rightTrace (𝟙 X) = PivotalCategoryB.dim X :=
    (IsSpherical.leftTrace_eq_rightTrace (𝟙 X)).symm
  exact h ▸ hasValue_circle X

/-- A boundary value at one point is that point with a signed colour and nothing else. -/
theorem leg_ext {D : Type u} {a b : Leg D} (hp : a.point = b.point) (hc : a.colour = b.colour) :
    a = b := by
  cases a; cases b; cases hp; cases hc; rfl

/-- An edge reversed with the dual colour: its strand keeps its value, read through the pivotal
isomorphism. -/
theorem turnOn_reversed (X : C) :
    turnOn (X, false) = turnOn ((Xᘁ : C), true) ≫
      (Xᘁ : C) ◁ ((ρ_ ((Xᘁ : C)ᘁ : C)).hom ≫ (PivotalCategoryB.pivotalIso X).inv ≫ (ρ_ X).inv) := by
  simp only [turnOn]
  monoidal

omit [PivotalCategoryB C] in
/-- The sign says which way the edge runs: a single leg stands for its colour when the edge runs
outwards, `true`, and for the dual when it runs inwards, `false`, up to the unitor. -/
theorem legsObj_singleton (p : ℂ) (X : C) :
    Nonempty (legsObj [(⟨p, (X, true)⟩ : Leg C)] ≅ X) ∧
      Nonempty (legsObj [(⟨p, (X, false)⟩ : Leg C)] ≅ (Xᘁ : C)) :=
  ⟨⟨ρ_ X⟩, ⟨ρ_ (Xᘁ : C)⟩⟩

/-- A zigzag straightens to the strand. -/
theorem zigzag (X : C) :
    glueLines [(X, true)] [(X, false)] [(X, false)] (turnOn (X, true))
      (turnOn (X, true) ≫ castLine (by simp [oppositeLine, opposite])) ≫
      castLine (by simp [opposite]) = turnOn (X, true) :=
  glueLines_zigzag X

/-- The rotation (1.3) takes one coevaluation to the other. -/
theorem rotate (X : C) :
    rotateLine (X, true) [(X, false)] (turnOn (X, true)) = turnOn (X, false) :=
  rotateLine_turnOn X

/-- An isolated vertex in a piece, coloured by an endomorphism of the unit, has that value. -/
theorem hasValue_isolated {S : Type s} {G : GraphData C S} {h : ℂ → S} {Q : Set ℂ}
    (v : Fin G.numVertices) (m : ℂ) (he : G.ends v = ([] : List (Leg C)).map Leg.colour)
    (hs : G.IsStar h Q v m []) : HasValue G h Q [] (G.vertexColour v ≫ castLine he) :=
  .vertex v m he hs

/-- A strand with two bends has a value on its two legs: it is composed along a cut. -/
theorem hasValue_twoBends : ∀ (C : Type) [Category.{0} C] [MonoidalCategory C]
    [RightRigidCategory C] [PivotalCategoryB C] (X : C),
    ∃ c : 𝟙_ C ⟶ legsObj [⟨⟨0, 1 / 4⟩, (X, false)⟩, ⟨⟨1, 3 / 4⟩, (X, true)⟩],
      HasValue
        { numVertices := 2
          numEdges := 1
          vertex := fun v => if v = 0 then ⟨-1, 1 / 4⟩ else ⟨2, 3 / 4⟩
          edge := fun _ t => ⟨3 * t - 1, max (1 / 4) (min (3 / 4) (3 / 2 * (3 * t - 1) - 1 / 4))⟩
          source := fun _ => 0
          target := fun _ => 1
          colour := fun _ => X
          halfEdges := fun _ => []
          vertexColour := fun _ => 𝟙 (𝟙_ C) } id unitSquare
        [⟨⟨0, 1 / 4⟩, (X, false)⟩, ⟨⟨1, 3 / 4⟩, (X, true)⟩] c := by
  intro C _ _ _ _ X
  have eL : unitSquare ∩ {z : ℂ | (conj (1 : ℂ) * z).re ≤ 1 / 2} =
      Icc (0 : ℝ) (1 / 2) ×ℂ Icc (0 : ℝ) 1 := by
    ext z
    simp only [unitSquare, mem_inter_iff, Complex.mem_reProdIm, mem_Icc, map_one, one_mul,
      mem_ofPred_eq]
    constructor <;> intro h
    · exact ⟨⟨h.1.1.1, h.2⟩, h.1.2⟩
    · exact ⟨⟨⟨h.1.1, h.1.2.trans (by norm_num)⟩, h.2⟩, h.1.2⟩
  have eR : unitSquare ∩ {z : ℂ | 1 / 2 ≤ (conj (1 : ℂ) * z).re} =
      Icc (1 / 2 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1 := by
    ext z
    simp only [unitSquare, mem_inter_iff, Complex.mem_reProdIm, mem_Icc, map_one, one_mul,
      mem_ofPred_eq]
    constructor <;> intro h
    · exact ⟨⟨h.2, h.1.1.2⟩, h.1.2⟩
    · exact ⟨⟨⟨le_trans (by norm_num) h.1.1, h.1.2⟩, h.2⟩, h.1.1⟩
  refine ⟨_, HasValue.cut 1 (1 / 2) (U := [⟨⟨0, 1 / 4⟩, (X, false)⟩])
    (X := [⟨⟨1 / 2, 1 / 2⟩, (X, true)⟩]) (W := [⟨⟨1, 3 / 4⟩, (X, true)⟩]) rfl rfl one_ne_zero
    ?_ ?_ (List.pairwise_singleton _ _) ?_
    (.rotate (.strand (0 : Fin 1) ⟨0, 1 / 4⟩ ⟨1 / 3, 1 / 4⟩ ⟨1 / 2, 1 / 2⟩
      (fun t => 1 / 3 + t / 9) (fun t => 4 / 9 + t / 18) ?_ ?_ ?_ (by norm_num)
      (fun a _ b _ h => by simp only; linarith) (by fun_prop)
      (fun a h => ⟨by linarith [h.1], by linarith [h.2]⟩)
      (fun a _ b _ h => by simp only; linarith) (by fun_prop)
      (fun a h => ⟨by linarith [h.1], by linarith [h.2]⟩) ?_ ?_ ?_))
    (.rotate (.strand (0 : Fin 1) ⟨1 / 2, 1 / 2⟩ ⟨2 / 3, 3 / 4⟩ ⟨1, 3 / 4⟩
      (fun t => 1 / 2 + t / 18) (fun t => 5 / 9 + t / 9) ?_ ?_ ?_ (by norm_num)
      (fun a _ b _ h => by simp only; linarith) (by fun_prop)
      (fun a h => ⟨by linarith [h.1], by linarith [h.2]⟩)
      (fun a _ b _ h => by simp only; linarith) (by fun_prop)
      (fun a h => ⟨by linarith [h.1], by linarith [h.2]⟩) ?_ ?_ ?_))⟩
  · intro x hx
    obtain rfl := List.mem_singleton.1 hx
    rw [unitSquare, Complex.interior_reProdIm, interior_Icc]
    exact ⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, by simp⟩
  · intro x hx
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> norm_num
  · refine ⟨⟨1 / 2, 1 / 2⟩, ?_, ⟨1 / 2, 1⟩, ?_, ⟨1 / 2, 0⟩, ?_, by norm_num, by norm_num,
      by norm_num, ?_⟩
    · rw [unitSquare, Complex.interior_reProdIm, interior_Icc]
      exact ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
    · rw [unitSquare, Complex.frontier_reProdIm, closure_Icc, frontier_Icc zero_le_one]
      exact Or.inl ⟨⟨by norm_num, by norm_num⟩, Or.inr rfl⟩
    · rw [unitSquare, Complex.frontier_reProdIm, closure_Icc, frontier_Icc zero_le_one]
      exact Or.inl ⟨⟨by norm_num, by norm_num⟩, Or.inl rfl⟩
    · have e : ∀ z : ℂ, -((z - ⟨1 / 2, 1 / 2⟩) / ((⟨1 / 2, 1⟩ : ℂ) - ⟨1 / 2, 1 / 2⟩)) =
          ⟨-(2 * z.im - 1), 2 * z.re - 1⟩ := fun z => by
        apply Complex.ext <;> simp [Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> ring
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, e]
      have h1 : Complex.arg ⟨-(2 * (1 / 4) - 1), 2 * 0 - 1⟩ < 0 :=
        Complex.arg_neg_iff.2 (by norm_num)
      have h2 : Complex.arg ⟨-(2 * 0 - 1), 2 * (1 / 2) - 1⟩ = 0 := by
        rw [Complex.arg_eq_zero_iff]; norm_num
      have h3 : 0 < Complex.arg ⟨-(2 * (3 / 4) - 1), 2 * 1 - 1⟩ := by
        refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 (by norm_num)) fun h => ?_
        have := Complex.arg_eq_zero_iff.1 h.symm
        norm_num at this
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true]
      rw [h2]
      exact ⟨⟨h1, h1.trans h3⟩, h3, fun _ h => h.elim⟩
  all_goals try rw [eL]
  all_goals try rw [eR]
  all_goals try
    (rw [Complex.interior_reProdIm, interior_Icc, interior_Icc]
     exact ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩)
  all_goals try
    (rw [Complex.frontier_reProdIm, closure_Icc, closure_Icc,
       frontier_Icc (by norm_num : (0 : ℝ) ≤ 1), frontier_Icc (by norm_num)]
     exact Or.inr ⟨by norm_num, by norm_num, by norm_num⟩)
  · rintro t ⟨t0, t1⟩
    simp only [id_eq]
    constructor <;> apply Complex.ext
    · simp; ring
    · simp only
      rw [max_eq_left (le_trans (min_le_right _ _) (by linarith))]
      simp; ring
    · simp; ring
    · simp only
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      simp; ring
  · rintro _ ⟨hz, w, hw, rfl⟩
    rw [image_id]
    rcases hz with ⟨v, hv⟩ | hz
    · exfalso
      change (if v = (0 : Fin 2) then (⟨-1, 1 / 4⟩ : ℂ) else ⟨2, 3 / 4⟩) = w at hv
      subst hv
      obtain ⟨⟨h1, h2⟩, -⟩ := hw
      split_ifs at h1 h2 <;> linarith
    · obtain ⟨e, t, -, rfl⟩ := mem_iUnion.1 hz
      obtain ⟨⟨h1, h2⟩, -⟩ := hw
      dsimp only [id_eq] at h1 h2 ⊢
      by_cases h : 3 * t - 1 ≤ 1 / 3
      · left
        refine ⟨1 - 3 * (3 * t - 1), 3 * (3 * t - 1),
          by linarith, by linarith, by ring, ?_⟩
        rw [max_eq_left (le_trans (min_le_right _ _) (by linarith))]
        apply Complex.ext <;> simp <;> ring
      · right
        refine ⟨1 - (6 * (3 * t - 1) - 2), 6 * (3 * t - 1) - 2,
          by linarith, by linarith, by ring, ?_⟩
        rw [min_eq_right (by linarith), max_eq_right (by linarith)]
        apply Complex.ext <;> simp <;> ring
  · rw [image_id, Set.disjoint_left]
    rintro _ ⟨v, rfl⟩ ⟨⟨h1, h2⟩, -⟩
    change (0 : ℝ) ≤ (if v = (0 : Fin 2) then (⟨-1, 1 / 4⟩ : ℂ) else ⟨2, 3 / 4⟩).re at h1
    change (if v = (0 : Fin 2) then (⟨-1, 1 / 4⟩ : ℂ) else ⟨2, 3 / 4⟩).re ≤ 1 / 2 at h2
    split_ifs at h1 h2 <;> linarith
  · rintro t ⟨t0, t1⟩
    simp only [id_eq]
    constructor <;> apply Complex.ext
    · simp; ring
    · simp only
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      simp; ring
    · simp; ring
    · simp only
      rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
      simp; ring
  · rintro _ ⟨hz, w, hw, rfl⟩
    rw [image_id]
    rcases hz with ⟨v, hv⟩ | hz
    · exfalso
      change (if v = (0 : Fin 2) then (⟨-1, 1 / 4⟩ : ℂ) else ⟨2, 3 / 4⟩) = w at hv
      subst hv
      obtain ⟨⟨h1, h2⟩, -⟩ := hw
      split_ifs at h1 h2 <;> linarith
    · obtain ⟨e, t, -, rfl⟩ := mem_iUnion.1 hz
      obtain ⟨⟨h1, h2⟩, -⟩ := hw
      dsimp only [id_eq] at h1 h2 ⊢
      by_cases h : 3 * t - 1 ≤ 2 / 3
      · left
        refine ⟨1 - (6 * (3 * t - 1) - 3), 6 * (3 * t - 1) - 3,
          by linarith, by linarith, by ring, ?_⟩
        rw [min_eq_right (by linarith), max_eq_right (by linarith)]
        apply Complex.ext <;> simp <;> ring
      · right
        refine ⟨1 - (3 * (3 * t - 1) - 2), 3 * (3 * t - 1) - 2,
          by linarith, by linarith, by ring, ?_⟩
        rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
        apply Complex.ext <;> simp <;> ring
  · rw [image_id, Set.disjoint_left]
    rintro _ ⟨v, rfl⟩ ⟨⟨h1, h2⟩, -⟩
    change (1 / 2 : ℝ) ≤ (if v = (0 : Fin 2) then (⟨-1, 1 / 4⟩ : ℂ) else ⟨2, 3 / 4⟩).re at h1
    change (if v = (0 : Fin 2) then (⟨-1, 1 / 4⟩ : ℂ) else ⟨2, 3 / 4⟩).re ≤ 1 at h2
    split_ifs at h1 h2 <;> linarith

/-- Two vertices joined by two bent edges, with a further leg on the first one, have a value: the
cut through the bends is crossed twice. -/
theorem hasValue_diamond : ∀ (C : Type) [Category.{0} C] [MonoidalCategory C]
    [RightRigidCategory C] [PivotalCategoryB C] (X : C)
    (f : 𝟙_ C ⟶ lineObj [(X, true), (X, true), (X, true)])
    (g : 𝟙_ C ⟶ lineObj [(X, false), (X, false)]) (k : 𝟙_ C ⟶ lineObj [(X, false)]),
    ∃ c : 𝟙_ C ⟶ legsObj [⟨⟨0, 1 / 2⟩, (X, true)⟩],
      HasValue
        { numVertices := 3
          numEdges := 3
          vertex := ![⟨1 / 4, 1 / 2⟩, ⟨3 / 4, 1 / 2⟩, ⟨-1 / 2, 1 / 2⟩]
          edge := fun e t => ![⟨1 / 4 - 3 * t / 4, 1 / 2⟩,
            ⟨1 / 4 + t / 2, 1 / 4 + |t - 1 / 2| / 2⟩, ⟨1 / 4 + t / 2, 3 / 4 - |t - 1 / 2| / 2⟩] e
          source := fun _ => 0
          target := ![2, 1, 1]
          colour := fun _ => X
          halfEdges := ![[(0, true), (1, true), (2, true)], [(2, false), (1, false)], [(0, false)]]
          vertexColour := Fin.cases f (Fin.cases g (Fin.cases k fun i => i.elim0)) } id unitSquare
        [⟨⟨0, 1 / 2⟩, (X, true)⟩] c := by
  intro C _ _ _ _ X f g k
  refine ⟨_, HasValue.cut 1 (1 / 2) (U := [⟨⟨0, 1 / 2⟩, (X, true)⟩])
    (X := [⟨⟨1 / 2, 1 / 4⟩, (X, true)⟩, ⟨⟨1 / 2, 3 / 4⟩, (X, true)⟩]) (W := []) rfl rfl one_ne_zero
    ?_ ?_ ?_ ?_
    (.vertex (0 : Fin 3) ⟨1 / 4, 1 / 2⟩ rfl ?_) (.vertex (1 : Fin 3) ⟨3 / 4, 1 / 2⟩ rfl ?_)⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rw [unitSquare, Complex.interior_reProdIm, interior_Icc]
    rcases hx with rfl | rfl <;>
      exact ⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, by simp⟩
  · intro x hx
    obtain rfl := List.mem_singleton.1 hx
    simp
  · simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil, false_imp_iff,
      implies_true, List.Pairwise.nil, and_true]
    norm_num
  · refine ⟨⟨1 / 2, 1 / 2⟩, ?_, ⟨1 / 2, 1⟩, ?_, ⟨1 / 2, 0⟩, ?_, by norm_num, by norm_num,
      by norm_num, ?_⟩
    · rw [unitSquare, Complex.interior_reProdIm, interior_Icc]
      exact ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
    · rw [unitSquare, Complex.frontier_reProdIm, closure_Icc, frontier_Icc zero_le_one]
      exact Or.inl ⟨⟨by norm_num, by norm_num⟩, Or.inr rfl⟩
    · rw [unitSquare, Complex.frontier_reProdIm, closure_Icc, frontier_Icc zero_le_one]
      exact Or.inl ⟨⟨by norm_num, by norm_num⟩, Or.inl rfl⟩
    · have e : ∀ z : ℂ, -((z - ⟨1 / 2, 1 / 2⟩) / ((⟨1 / 2, 1⟩ : ℂ) - ⟨1 / 2, 1 / 2⟩)) =
          ⟨-(2 * z.im - 1), 2 * z.re - 1⟩ := fun z => by
        apply Complex.ext <;> simp [Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> ring
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, e,
        List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil, false_imp_iff,
        implies_true, List.Pairwise.nil, and_true]
      have h2 : Complex.arg ⟨-(2 * 0 - 1), 2 * (1 / 2) - 1⟩ = 0 := by
        rw [Complex.arg_eq_zero_iff]; norm_num
      rw [h2]
      exact Complex.arg_neg_iff.2 (by norm_num)
  · have eL : unitSquare ∩ {z : ℂ | (conj (1 : ℂ) * z).re ≤ 1 / 2} =
        Icc (0 : ℝ) (1 / 2) ×ℂ Icc (0 : ℝ) 1 := by
      ext z
      simp only [unitSquare, mem_inter_iff, Complex.mem_reProdIm, mem_Icc, map_one, one_mul,
        mem_ofPred_eq]
      constructor <;> intro h
      · exact ⟨⟨h.1.1.1, h.2⟩, h.1.2⟩
      · exact ⟨⟨⟨h.1.1, h.1.2.trans (by norm_num)⟩, h.2⟩, h.1.2⟩
    rw [eL]
    refine ⟨?_, ?_, rfl, rfl, ?_, ?_, ?_⟩
    · rw [Complex.interior_reProdIm, interior_Icc, interior_Icc]
      exact ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
    · intro z hz
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hz
      rw [Complex.frontier_reProdIm, closure_Icc, closure_Icc, frontier_Icc zero_le_one,
        frontier_Icc (by norm_num)]
      rcases hz with rfl | rfl | rfl <;> exact Or.inr ⟨by norm_num, by norm_num, by norm_num⟩
    · intro i a z ha hz
      match i with
      | 0 | 1 | 2 =>
        obtain rfl := Option.some.inj ha
        obtain rfl := Option.some.inj hz
        first
          | refine ⟨fun t => t / 3, by norm_num, fun x _ y _ h => by simp only; linarith,
              by fun_prop, fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩,
              fun t ht => ?_⟩
            apply Complex.ext <;> simp [GraphData.germ] <;> ring
            done
          | refine ⟨fun t => t / 2, by norm_num, fun x _ y _ h => by simp only; linarith,
              by fun_prop, fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩,
              fun t ht => ?_⟩
            apply Complex.ext <;> simp [GraphData.germ] <;>
              first
              | ring1
              | (rw [abs_of_nonpos] <;> linarith [ht.2])
      | i + 3 => simp at hz
    · intro w hw
      rw [image_id] at hw
      obtain ⟨⟨h1, h2⟩, -⟩ := hw
      fin_cases w <;> simp at h1 h2 ⊢ <;> linarith
    · intro e t ht he
      rw [image_id] at he
      obtain ⟨⟨h1, h2⟩, -⟩ := he
      simp only [id_eq, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, image_id']
      fin_cases e <;> simp at h1 h2 ⊢
      · left
        refine ⟨1 - 3 * t, 3 * t, by linarith, by linarith [ht.1], by ring, ?_⟩
        apply Complex.ext <;> simp <;> ring
      · right; left
        refine ⟨1 - 2 * t, 2 * t, by linarith, by linarith [ht.1], by ring, ?_⟩
        apply Complex.ext <;> simp <;>
          first
          | ring1
          | (rw [abs_of_nonpos] <;> linarith)
      · right; right
        refine ⟨1 - 2 * t, 2 * t, by linarith, by linarith [ht.1], by ring, ?_⟩
        apply Complex.ext <;> simp <;>
          first
          | ring1
          | (rw [abs_of_nonpos] <;> linarith)
  · have eR : unitSquare ∩ {z : ℂ | 1 / 2 ≤ (conj (1 : ℂ) * z).re} =
        Icc (1 / 2 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1 := by
      ext z
      simp only [unitSquare, mem_inter_iff, Complex.mem_reProdIm, mem_Icc, map_one, one_mul,
        mem_ofPred_eq]
      constructor <;> intro h
      · exact ⟨⟨h.2, h.1.1.2⟩, h.1.2⟩
      · exact ⟨⟨⟨le_trans (by norm_num) h.1.1, h.1.2⟩, h.2⟩, h.1.1⟩
    rw [eR]
    refine ⟨?_, ?_, rfl, rfl, ?_, ?_, ?_⟩
    · rw [Complex.interior_reProdIm, interior_Icc, interior_Icc]
      exact ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
    · intro z hz
      simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.append_nil, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hz
      rw [Complex.frontier_reProdIm, closure_Icc, closure_Icc, frontier_Icc zero_le_one,
        frontier_Icc (by norm_num)]
      rcases hz with rfl | rfl <;> exact Or.inr ⟨by norm_num, by norm_num, by norm_num⟩
    · intro i a z ha hz
      match i with
      | 0 | 1 =>
        obtain rfl := Option.some.inj ha
        obtain rfl := Option.some.inj hz
        refine ⟨fun t => t / 2, by norm_num, fun x _ y _ h => by simp only; linarith, by fun_prop,
          fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩, fun t ht => ?_⟩
        apply Complex.ext <;> simp [GraphData.germ] <;>
          first
          | ring1
          | (rw [abs_of_nonneg] <;> linarith [ht.2])
      | i + 2 => simp at hz
    · intro w hw
      rw [image_id] at hw
      obtain ⟨⟨h1, h2⟩, -⟩ := hw
      fin_cases w <;> simp at h1 h2 ⊢ <;> linarith
    · intro e t ht he
      rw [image_id] at he
      obtain ⟨⟨h1, h2⟩, -⟩ := he
      simp only [id_eq, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.append_nil, List.cons_append, List.mem_cons, List.not_mem_nil,
        or_false, exists_eq_or_imp, exists_eq_left, image_id']
      fin_cases e <;> simp at h1 h2 ⊢
      · linarith [ht.1]
      · right
        refine ⟨2 * t - 1, 2 - 2 * t, by linarith, by linarith [ht.2], by ring, ?_⟩
        apply Complex.ext <;> simp <;>
          first
          | ring1
          | (rw [abs_of_nonneg] <;> linarith)
      · left
        refine ⟨2 * t - 1, 2 - 2 * t, by linarith, by linarith [ht.2], by ring, ?_⟩
        apply Complex.ext <;> simp <;>
          first
          | ring1
          | (rw [abs_of_nonneg] <;> linarith)

/-- The legs of a graph with a value in a piece lie on the frontier of the piece. -/
theorem point_mem_frontier {S : Type s} {G : GraphData C S} {h : ℂ → S} {Q : Set ℂ}
    {L : List (Leg C)} {c : 𝟙_ C ⟶ legsObj L} (hv : HasValue G h Q L c) :
    ∀ x ∈ L, x.point ∈ frontier Q := by
  induction hv with
  | empty => simp
  | vertex v m he hs => exact fun x hx => hs.2.1 _ (List.mem_map_of_mem hx)
  | strand e p m q φ χ _ hp hq => simp [hp, hq]
  | rotate _ ih =>
    intro x hx
    exact ih x (by simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto)
  | @cut Q n b U X W L₁ L₂ c₁ c₂ h₁ h₂ _ _ hb _ _ _ _ ih₁ ih₂ =>
    intro x hx
    have hne := hb x hx
    have hcont : Continuous fun z : ℂ => (conj n * z).re :=
      Complex.continuous_re.comp (continuous_const.mul continuous_id)
    have key : ∀ K : Set ℂ, frontier K ⊆ {z : ℂ | (conj n * z).re = b} →
        x.point ∈ frontier (Q ∩ K) → x.point ∈ frontier Q := by
      intro K hK hf
      rcases frontier_inter_subset Q K hf with h | h
      · exact h.1
      · exact absurd (hK h.2) hne
    rcases List.mem_append.1 hx with hU | hW
    · exact key _ (frontier_le_subset_eq hcont continuous_const)
        (ih₁ x (h₁ ▸ List.mem_append_left _ hU))
    · exact key _ ((frontier_le_subset_eq continuous_const hcont).trans fun _ h => h.symm)
        (ih₂ x (h₂ ▸ List.mem_append_right _ hW))

/-- Every leg of a value is coloured by the edge through it, outgoing: with the sign `true` the
edge runs from an inner point of the piece to the leg, with `false` from the leg to such a
point. -/
theorem exists_edge_of_mem {S : Type s} {G : GraphData C S} {h : ℂ → S} {Q : Set ℂ}
    {L : List (Leg C)} {c : 𝟙_ C ⟶ legsObj L} (hv : HasValue G h Q L c) :
    ∀ x ∈ L, ∃ (e : Fin G.numEdges) (a b : ℝ), G.colour e = x.colour.1 ∧
      a ∈ Icc (0 : ℝ) 1 ∧ b ∈ Icc (0 : ℝ) 1 ∧ a < b ∧
      G.edge e (cond x.colour.2 b a) = h x.point ∧
      G.edge e (cond x.colour.2 a b) ∈ h '' interior Q := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  induction hv with
  | empty => simp
  | @vertex Q L v m he hs =>
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hlen : (G.halfEdges v).length = L.length := by
      simpa [GraphData.ends] using congrArg List.length he
    obtain ⟨hm, -, -, -, hψ, -, -⟩ := hs
    have hi' : i < (G.halfEdges v).length := hlen ▸ hi
    obtain ⟨ψ, hψ0, hψm, -, hψI, hg⟩ := hψ i (G.halfEdges v)[i] L[i].point
      (List.getElem?_eq_getElem hi') (by simp [List.getElem?_eq_getElem hi])
    have hcol : (G.colour (G.halfEdges v)[i].1, (G.halfEdges v)[i].2) = L[i].colour := by
      have hi'' : i < (G.ends v).length := by simpa [GraphData.ends] using hi'
      have := List.getElem_of_eq he hi''
      simpa [GraphData.ends] using this
    have g0 := hg 0 h0
    have g1 := hg 1 h1
    simp [GraphData.germ, hψ0] at g0 g1
    have hlt : 0 < ψ 1 := hψ0 ▸ hψm h0 h1 zero_lt_one
    rw [← hcol]
    generalize (G.halfEdges v)[i] = a at g0 g1
    obtain ⟨e, b⟩ := a
    cases b
    · exact ⟨e, 1 - ψ 1, 1, rfl, ⟨by linarith [(hψI h1).2], by linarith⟩, h1, by linarith,
        by simpa using g1, by simpa using ⟨m, hm, g0.symm⟩⟩
    · exact ⟨e, 0, ψ 1, rfl, h0, hψI h1, hlt, by simpa using g1, by simpa using ⟨m, hm, g0.symm⟩⟩
  | @strand Q e p m q φ χ hm _ _ _ hφ _ hφI hχ _ hχI hon =>
    intro x hx
    obtain ⟨e0, e1⟩ := hon 0 h0
    obtain ⟨f0, f1⟩ := hon 1 h1
    simp at e0 e1 f0 f1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨e, χ 0, χ 1, rfl, hχI h0, hχI h1, hχ h0 h1 zero_lt_one, by simpa using f1,
        by simpa using ⟨m, hm, e1.symm⟩⟩
    · exact ⟨e, φ 0, φ 1, rfl, hφI h0, hφI h1, hφ h0 h1 zero_lt_one, by simpa using e0,
        by simpa using ⟨m, hm, f0.symm⟩⟩
  | rotate _ ih =>
    intro x hx
    exact ih x (by simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto)
  | @cut Q n b U X W L₁ L₂ c₁ c₂ h₁ h₂ _ _ _ _ _ _ _ ih₁ ih₂ =>
    intro x hx
    rcases List.mem_append.1 hx with hU | hW
    · obtain ⟨e, a, b, hc, ha, hb, hab, hp, hi⟩ := ih₁ x (h₁ ▸ List.mem_append_left _ hU)
      exact ⟨e, a, b, hc, ha, hb, hab, hp, image_mono (interior_mono inter_subset_left) hi⟩
    · obtain ⟨e, a, b, hc, ha, hb, hab, hp, hi⟩ := ih₂ x (h₂ ▸ List.mem_append_right _ hW)
      exact ⟨e, a, b, hc, ha, hb, hab, hp, image_mono (interior_mono inter_subset_left) hi⟩

/-- Parallel legs count as one leg with the product of their colours: glued along either, two values
give the same. -/
theorem glueLines_bundle (U X W : List (C × Bool)) (a : 𝟙_ C ⟶ lineObj (U ++ X))
    (b : 𝟙_ C ⟶ lineObj (oppositeLine X ++ W)) :
    glueLines U [(lineObj X, true)] W
      (a ≫ StringNets.inWord (o := StringNets.lineLetter) U [] (X := X) (Y := [(lineObj X, true)])
        (by simp) rfl (StringNets.bundle X).inv)
      (b ≫ StringNets.inWord (o := StringNets.lineLetter) [] W
        (X := oppositeLine X) (Y := [(lineObj X, false)]) rfl rfl
        (StringNets.bundleDual X).inv) =
    glueLines U X W a b := by
  rw [StringNets.glueLines_eq _ _ _ _ _ rfl (by simp) (by simp),
    StringNets.glueLines_eq _ _ _ _ _ rfl (by simp) (by simp)]
  erw [StringNets.linePairing.bend_mate (A := [(lineObj X, true)]) (B := X)
    (StringNets.bundle X).hom]
  rw [Category.assoc, StringNets.inWord_comp]
  erw [Iso.inv_hom_id_assoc]
  rfl


/-- The local relation on parallel edges: graphs that differ by the edges across a cut being
bundled into one, coloured by the product, have one value. -/
theorem hasValue_bundle {S : Type s} {G G' : GraphData C S} {h : ℂ → S} {Q : Set ℂ} (n : ℂ)
    (b : ℝ) {U X W : List (Leg C)} {z : ℂ} (hn : n ≠ 0)
    (hX : ∀ x ∈ X, x.point ∈ interior Q ∧ (conj n * x.point).re = b)
    (hz : z ∈ interior Q ∧ (conj n * z).re = b)
    (hUW : ∀ x ∈ U ++ W, (conj n * x.point).re ≠ b)
    (hs : X.Pairwise fun x y => (conj n * x.point).im < (conj n * y.point).im)
    (hm : ∃ m ∈ interior Q, ∃ s ∈ frontier Q, ∃ t ∈ frontier Q, (conj n * s).re = b ∧
      (conj n * t).re = b ∧ (conj n * t).im < (conj n * s).im ∧
      ((U.map Leg.point ++ t :: W.map Leg.point).map
        fun z => Complex.arg (-((z - m) / (s - m)))).Pairwise (· < ·))
    {f : 𝟙_ C ⟶ legsObj (U ++ X)}
    {g : 𝟙_ C ⟶ legsObj ((X.map fun x => ⟨x.point, opposite x.colour⟩).reverse ++ W)}
    (hf : HasValue G h (Q ∩ {z | (conj n * z).re ≤ b}) (U ++ X) f)
    (hg : HasValue G h (Q ∩ {z | b ≤ (conj n * z).re})
      ((X.map fun x => ⟨x.point, opposite x.colour⟩).reverse ++ W) g)
    (hf' : HasValue G' h (Q ∩ {z | (conj n * z).re ≤ b}) (U ++ [⟨z, (legsObj X, true)⟩])
      ((f ≫ castLine (show (U ++ X).map Leg.colour = U.map Leg.colour ++ X.map Leg.colour by simp) ≫ StringNets.inWord (o := StringNets.lineLetter)
        (U.map Leg.colour) [] (X := X.map Leg.colour) (Y := [(legsObj X, true)])
        (by simp) rfl (StringNets.bundle (X.map Leg.colour)).inv) ≫ castLine (by simp)))
    (hg' : HasValue G' h (Q ∩ {z | b ≤ (conj n * z).re})
      ([(⟨z, (legsObj X, false)⟩ : Leg C)] ++ W)
      ((g ≫ castLine (show ((X.map fun x => (⟨x.point,
          opposite x.colour⟩ : Leg C)).reverse ++ W).map Leg.colour =
        oppositeLine (X.map Leg.colour) ++ W.map Leg.colour by simp [Function.comp_def]) ≫ StringNets.inWord (o := StringNets.lineLetter)
        [] (W.map Leg.colour) (X := oppositeLine (X.map Leg.colour)) (Y := [(legsObj X, false)])
        rfl rfl (StringNets.bundleDual (X.map Leg.colour)).inv) ≫ castLine (by simp))) :
    ∃ c, HasValue G h Q (U ++ W) c ∧ HasValue G' h Q (U ++ W) c := by
  refine ⟨_, HasValue.cut n b rfl rfl hn hX hUW hs hm hf hg, ?_⟩
  have := HasValue.cut n b (X := [⟨z, (legsObj X, true)⟩]) rfl rfl hn (by simpa using hz) hUW
    (List.pairwise_singleton _ _) hm hf' hg'
  convert this using 1
  simp only [castLine, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rw [← glueLines_bundle (U.map Leg.colour) (X.map Leg.colour) (W.map Leg.colour)]
  simp only [Category.assoc]
  exact congrArg (· ≫ _) (congrArg (glueLines _ _ _ _) (Category.comp_id _).symm)

/-- No value has a leg at the centre of the square. -/
theorem not_hasValue_inner {S : Type s} (G : GraphData C S) (h : ℂ → S) (a : C × Bool)
    (c : 𝟙_ C ⟶ legsObj [(⟨⟨1 / 2, 1 / 2⟩, a⟩ : Leg C)]) :
    ¬ HasValue G h unitSquare [⟨⟨1 / 2, 1 / 2⟩, a⟩] c := by
  intro hv
  have hm := point_mem_frontier hv _ List.mem_cons_self
  rw [unitSquare, Complex.frontier_reProdIm, closure_Icc, frontier_Icc zero_le_one] at hm
  rcases hm with ⟨_, h⟩ | ⟨h, _⟩ <;> rcases h with h | h <;> norm_num at h

section Unique

universe w

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- A graph has at most one value on given legs in a disc. -/
theorem hasValue_unique (hk : Function.Surjective (algebraMap k (End (𝟙_ C)))) {S : Type s}
    [TopologicalSpace S] [ChartedSpace ℂ S]
    [HasGroupoid S (PL.plGroupoid (modelWithCornersSelf ℝ ℂ))]
    [T2Space S] {σ : SurfaceOrientation S} {U : Set S} (G : ColouredGraph C σ U) {h : ℂ → S}
    (hd : IsEmbeddedDisc σ U h) {L : List (Leg C)} {c c' : 𝟙_ C ⟶ legsObj L}
    (hv : HasValue G.toGraphData h unitSquare L c)
    (hv' : HasValue G.toGraphData h unitSquare L c') :
    c = c' :=
  StringNets.HasValue.eq (StringNets.isUnitCentral_of_surjective k hk) G hd
    StringNets.isPiece_unitSquare hv hv'

/-- The circle has the trace of its colour as its only value without legs. -/
theorem hasValue_circle_iff (hk : Function.Surjective (algebraMap k (End (𝟙_ C)))) (X : C)
    (c : 𝟙_ C ⟶ legsObj ([] : List (Leg C))) :
    HasValue (Triangle.data X) id unitSquare [] c ↔ c = PivotalCategoryB.rightTrace (𝟙 X) :=
  ⟨fun hv => hasValue_unique k hk (Triangle.graph X (subset_univ _)) (h := id)
    (by simpa using (isEmbeddedDisc_affine (U := univ) (AffineMap.id ℝ ℂ) (by simp)
      (fun _ _ => mem_univ _))) hv (hasValue_circle X), fun e => e ▸ hasValue_circle X⟩

/-- A graph inside the open disc has exactly one value without legs. -/
theorem existsUnique_hasValue (hk : Function.Surjective (algebraMap k (End (𝟙_ C)))) {S : Type s}
    [TopologicalSpace S] [ChartedSpace ℂ S]
    [HasGroupoid S (PL.plGroupoid (modelWithCornersSelf ℝ ℂ))]
    [T2Space S] {σ : SurfaceOrientation S} {h : ℂ → S} (hd : IsEmbeddedDisc σ univ h)
    (G : ColouredGraph C σ (h '' openUnitSquare)) :
    ∃! c, HasValue G.toGraphData h unitSquare [] c := by
  obtain ⟨c, hc⟩ := StringNets.exists_hasValue_of_subset hd subset_rfl G
  exact ⟨c, hc, fun c' hc' => hasValue_unique k hk (G.ofSubset (subset_univ _)) hd hc' hc⟩

/-- Theorem 2.3: a graph that crosses the rim of a disc transversally has legs on which it has
exactly one value, so on coloured graphs in discs the relation is the graph of a function. -/
theorem existsUnique_hasValue_of_isTransverse
    (hk : Function.Surjective (algebraMap k (End (𝟙_ C)))) {S : Type s}
    [TopologicalSpace S] [ChartedSpace ℂ S]
    [HasGroupoid S (PL.plGroupoid (modelWithCornersSelf ℝ ℂ))]
    [T2Space S] {σ : SurfaceOrientation S} {U : Set S} (G : ColouredGraph C σ U) {h : ℂ → S}
    (hd : IsEmbeddedDisc σ U h) (ht : StringNets.IsTransverse G.toGraphData h unitSquare) :
    ∃ L, ∃! c, HasValue G.toGraphData h unitSquare L c := by
  obtain ⟨L, c, hc⟩ := StringNets.exists_hasValue (G.ofSubset (subset_univ U))
    (hd.mono (subset_univ U)) StringNets.isPiece_unitSquare ht
  exact ⟨L, c, hc, fun c' hc' => hasValue_unique k hk G hd hc' hc⟩

end Unique

section Properties

open StringNets

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid (modelWithCornersSelf ℝ ℂ))] {σ : SurfaceOrientation S}
  {U : Set S} {h : ℂ → S}

/-- A graph that crosses the rim of a disc transversally has a value in it. -/
theorem exists_hasValue_of_isTransverse [T2Space S] (G : ColouredGraph C σ U)
    (hd : IsEmbeddedDisc σ univ h) (ht : IsTransverse G.toGraphData h unitSquare) :
    ∃ L c, HasValue G.toGraphData h unitSquare L c :=
  exists_hasValue (G.ofSubset (subset_univ U)) hd isPiece_unitSquare ht

/-- The legs of a value are the crossings of the rim, each once, counterclockwise, and no vertex
lies on the rim. -/
theorem hasLegs [T2Space S] (G : ColouredGraph C σ U) (hd : IsEmbeddedDisc σ univ h)
    {L : List (Leg C)} {c : 𝟙_ C ⟶ legsObj L} (hv : HasValue G.toGraphData h unitSquare L c) :
    HasLegs G.toGraphData h unitSquare L :=
  hasLegs_of_hasValue (G.ofSubset (subset_univ U)) hd hv isPiece_unitSquare

/-- The legs of every value of a coloured graph, at a single vertex as well, follow each other
counterclockwise round every interior point of the disc. -/
theorem hasValue_legs_counterclockwise [T2Space S] (G : ColouredGraph C σ U)
    (hd : IsEmbeddedDisc σ univ h) {L : List (Leg C)} {c : 𝟙_ C ⟶ legsObj L}
    (hv : HasValue G.toGraphData h unitSquare L c) {z : ℂ} (hz : z ∈ interior unitSquare) :
    IsCcwList z Leg.point L :=
  (hasLegs G hd hv).isCcw z hz

/-- A vertex of a coloured graph is no star with its half-edges in clockwise order: whatever star
gives it the value of the vertex rule, the legs are counterclockwise. -/
theorem isStar_counterclockwise [T2Space S] (G : ColouredGraph C σ U)
    (hd : IsEmbeddedDisc σ univ h) {L : List (Leg C)} (v : Fin G.numVertices) (m : ℂ)
    (he : G.ends v = L.map Leg.colour) (hs : G.IsStar h unitSquare v m (L.map Leg.point))
    {z : ℂ} (hz : z ∈ interior unitSquare) : IsCcwList z Leg.point L :=
  hasValue_legs_counterclockwise G hd (.vertex v m he hs) hz

/-- Theorem 2.3: where the part in a smaller disc is replaced by one with the same value there,
the value stays. -/
theorem hasValue_replace [T2Space S] (hC : IsUnitCentral C) (G G' : ColouredGraph C σ U)
    {g : ℂ → S} (hd : IsEmbeddedDisc σ univ h) (hg : IsEmbeddedDisc σ univ g)
    (hsub : g '' unitSquare ⊆ h '' unitSquare)
    (hopen : g '' openUnitSquare ⊆ h '' openUnitSquare)
    (ha : G.toGraphData.AgreeOutside G'.toGraphData (g '' unitSquare)) {L : List (Leg C)}
    {y : 𝟙_ C ⟶ legsObj L} (hy : HasValue G.toGraphData g unitSquare L y)
    (hy' : HasValue G'.toGraphData g unitSquare L y) {L₁ : List (Leg C)}
    {c : 𝟙_ C ⟶ legsObj L₁} (hc : HasValue G.toGraphData h unitSquare L₁ c) :
    HasValue G'.toGraphData h unitSquare L₁ c :=
  hasValue_of_agreeOutside_disc hC G G' hd hg hsub hopen ha hy hy' hc

/-- Theorem 2.3: a piecewise-linear change of coordinates of the disc, bent or not, only moves
the legs. -/
theorem hasValue_change_coordinates [T2Space S] (hC : IsUnitCentral C) (G : ColouredGraph C σ U)
    (hd : IsEmbeddedDisc σ univ h) {κ : ℂ → ℂ} (hκ : IsSquareChange κ) {L : List (Leg C)}
    {c : 𝟙_ C ⟶ legsObj L} (hv : HasValue G.toGraphData (h ∘ κ) unitSquare L c) :
    HasValue G.toGraphData h unitSquare (L.map (moveLeg κ))
      (c ≫ castLine (map_colour_moveLeg κ L).symm) :=
  hasValue_comp_reparam hC (G.ofSubset (subset_univ U)) hd hκ hv

/-- Theorem 2.3 (1): moving the graph inside the disc, by a piecewise-linear change of the square
that fixes its sides, keeps the value. -/
theorem hasValue_isotopy [Preadditive C] [T2Space S] (hC : IsUnitCentral C)
    (G : ColouredGraph C σ U) (hd : IsEmbeddedDisc σ univ h) {κ : ℂ → ℂ} (hκ : IsSquareChange κ)
    (hside : ∀ z ∈ frontier unitSquare, κ z = z) {φ : S → S} (hφi : Function.Injective φ)
    (hφ : ∀ z ∈ unitSquare, φ (h z) = h (κ z)) (G' : ColouredGraph C σ U)
    (hG' : G'.toGraphData = mapData φ G.toGraphData) {L : List (Leg C)}
    {c : 𝟙_ C ⟶ legsObj L} (hv : HasValue G.toGraphData h unitSquare L c) :
    HasValue G'.toGraphData h unitSquare L c :=
  hasValue_mapData_of_squareChange hC G hd hκ hside hφi hφ G' hG' hv

end Properties

end BordismPresentation.StringNet.ValueSanity

namespace Supplements.StringNet.ValueSanity

universe s v u w

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets
open BordismPresentation.StringNet.ValueSanity (point_mem_frontier)
open scoped Manifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- Every leg occurs at the boundary of a disc: its point lies on the rim of a round disc in which a
coloured graph of the plane has a value with this leg. -/
theorem exists_hasValue_leg (a : Leg C) :
    ∃ (G : ColouredGraph C planeOrientation univ) (m : ℂ) (L : List (Leg C)) (c : 𝟙_ C ⟶ legsObj L),
      a.point ∈ Metric.sphere m (1 / 8) ∧ a ∈ L ∧
        HasValue G.toGraphData id (Metric.closedBall m (1 / 8)) L c :=
  StringNet.exists_hasValue_leg (fun w => isEmbeddedDisc_affine (similarity 1 w)
    (det_similarity_linear_pos one_ne_zero w) (mapsTo_univ _ _)) a.point a.colour

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- On a surface without boundary the only boundary value is the empty one. -/
theorem eq_nil_of_isEmpty {B : Type} [IsEmpty B] (L : List (Leg C B)) : L = [] :=
  List.eq_nil_iff_forall_not_mem.2 fun a _ => isEmptyElim a.point

/-- The legs of the part of a graph in a piece end on the boundary of the piece: they are legs whose
points are points of this boundary. -/
theorem exists_frontier_legs {S : Type s} {G : GraphData C S} {h : ℂ → S} {Q : Set ℂ}
    {L : List (Leg C)} {c : 𝟙_ C ⟶ legsObj L} (hv : HasValue G h Q L c) :
    ∃ L' : List (Leg C (frontier Q)), L'.map (fun x => (⟨x.point, x.colour⟩ : Leg C)) = L :=
  ⟨L.attach.map fun x => ⟨⟨x.1.point, point_mem_frontier hv _ x.2⟩, x.1.colour⟩, by
    simp [Function.comp_def]⟩

variable {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {h : ℂ → S}

/-- The legs of a coloured graph in a disc are its boundary value `Γ ∩ ∂D`, a finite set of points of
the boundary of the disc with a colour for each of them. -/
theorem exists_boundaryValue {U : Set S} (G : ColouredGraph C σ U) (hd : IsEmbeddedDisc σ univ h)
    {L : List (Leg C)} {c : 𝟙_ C ⟶ legsObj L} (hv : HasValue G.toGraphData h unitSquare L c) :
    ∃ V : Published3.BoundaryValue (frontier unitSquare) (C × Bool), ∀ b a,
      ⟨b, a⟩ ∈ L ↔ ∃ hb : b ∈ V.points, V.colour ⟨b, hb⟩ = a := by
  classical
  obtain ⟨L', rfl⟩ := exists_frontier_legs hv
  have hn := (hasLegs_of_hasValue (G.ofSubset (subset_univ U)) hd hv isPiece_unitSquare).nodup
  rw [List.map_map] at hn
  choose x hx hb using fun b : (L'.map Leg.point).toFinset =>
    List.mem_map.1 (List.mem_toFinset.1 b.2)
  refine ⟨⟨(L'.map Leg.point).toFinset, fun b => (x b).colour⟩, fun b a => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨y, hy, he⟩ := List.mem_map.1 h
    obtain ⟨e, rfl⟩ := Leg.mk.inj he
    obtain rfl := Subtype.ext e
    have hm : y.point ∈ (L'.map Leg.point).toFinset := List.mem_toFinset.2 (List.mem_map_of_mem hy)
    exact ⟨hm, congrArg Leg.colour
      (List.inj_on_of_nodup_map hn (hx ⟨_, hm⟩) hy (congrArg Subtype.val (hb ⟨_, hm⟩)))⟩
  · rintro ⟨hm, rfl⟩
    exact List.mem_map.2 ⟨_, hx ⟨b, hm⟩, by rw [hb ⟨b, hm⟩]⟩

/-- The vector space `⟨V₁, …, Vₙ⟩` of the colours that a vertex may have, for the outgoing colours of
its edges. -/
abbrev VertexSpace {U : Set S} (G : ColouredGraph C σ U) (v : Fin G.numVertices) :=
  𝟙_ C ⟶ lineObj (G.ends v)

/-- Theorem 2.3: the value is linear in the colour of a vertex. -/
theorem exists_linear {k : Type*} [Semiring k] [Preadditive C] [MonoidalPreadditive C]
    [Linear k C] [MonoidalLinear k C] {U : Set S} (G : ColouredGraph C σ U)
    (hd : IsEmbeddedDisc σ univ h) {L : List (Leg C)} {c : 𝟙_ C ⟶ legsObj L}
    (hv : HasValue G.toGraphData h unitSquare L c) (v : Fin G.numVertices)
    (hm : G.vertex v ∈ h '' unitSquare) :
    ∃ f : VertexSpace G v →ₗ[k] (𝟙_ C ⟶ legsObj L), f (G.vertexColour v) = c ∧
      ∀ a : VertexSpace G v, HasValue (recolour G.toGraphData v a) h unitSquare L (f a) :=
  exists_linear_value (G.ofSubset (subset_univ U)) hd hv v isPiece_unitSquare hm

/-- Theorem 2.3: there is exactly one way to assign to the coloured graphs in a disc vectors of
`⟨V₁, …, Vₙ⟩` that satisfies its conditions (1)–(3), with the three relations of Figure 3, and the
vector assigned to a graph is the value of the graph. -/
theorem existsUnique_evaluation (hC : IsUnitCentral C) (hd : IsEmbeddedDisc σ univ h) :
    ∃ E : ∀ {p : List ℂ} {V : List (C × Bool)}, GraphOn σ h p V → (𝟙_ C ⟶ lineObj V),
      IsEvaluation σ h E ∧
      (∀ E' : ∀ {p : List ℂ} {V : List (C × Bool)}, GraphOn σ h p V → (𝟙_ C ⟶ lineObj V),
        IsEvaluation σ h E' → ∀ {p V} (G : GraphOn σ h p V), E' G = E G) ∧
      ∀ {L : List (Leg C)} (G : GraphOn σ h (L.map Leg.point) (L.map Leg.colour))
        (c : 𝟙_ C ⟶ legsObj L), HasValue G.1.toGraphData h unitSquare L c ↔ c = E G := by
  obtain ⟨E, hE, hv⟩ := exists_isEvaluation hC hd
  exact ⟨E, hE, fun E' hE' p V G => hE'.eq hE hd G,
    fun G c => ⟨fun hc => (hE.eq_of_hasValue hd G hc).symm, fun e => e ▸ hv G⟩⟩

/-- Theorem 2.3 (3), the second relation of Figure 3: `k ≥ 0` parallel edges between two vertices
may be replaced by one edge coloured by the product of their colours, and back. -/
theorem hasValue_parallel (hC : IsUnitCentral C) (hd : IsEmbeddedDisc σ univ h)
    {L : List (Leg C)} (G G' : GraphOn σ h (L.map Leg.point) (L.map Leg.colour)) {g : ℂ → S}
    {Q : Set ℂ} {n : ℂ} {b : ℝ} {y x w : List ℂ} {z : ℂ} {A X B : List (C × Bool)}
    (φ : 𝟙_ C ⟶ lineObj (A ++ X)) (ψ : 𝟙_ C ⟶ lineObj (oppositeLine X ++ B))
    (ha : G.1.AgreeOffSubdisc h g Q G'.1) (hG : G.1.IsPair g Q n b y x w φ ψ)
    (hG' : G'.1.IsPair g Q n b y [z] w (joinLast A X φ) (joinFirst X B ψ)) (c : 𝟙_ C ⟶ legsObj L) :
    HasValue G.1.toGraphData h unitSquare L c ↔ HasValue G'.1.toGraphData h unitSquare L c := by
  obtain ⟨E, hE, -, hv⟩ := existsUnique_evaluation hC hd
  rw [hv, hv, hE.parallel G G' φ ψ ha hG hG']

section EdgeColour

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {U : Set S} {L : List (Leg C)}

/-- The colour of an edge as the direct sum of two others. -/
structure Summands (G : ColouredGraph C σ U) (e : Fin G.numEdges) where
  /-- The two summands. -/
  obj : Bool → C
  /-- The projections. -/
  p : ∀ b, G.colour e ⟶ obj b
  /-- The injections. -/
  j : ∀ b, obj b ⟶ G.colour e
  /-- The colour is the sum. -/
  sum_eq : p true ≫ j true + p false ≫ j false = 𝟙 (G.colour e)

/-- The graph with the edge `e` coloured by a summand of its colour, the projection composed into the
colour of the vertex where `e` starts and the dual of the injection into that where it ends. -/
noncomputable abbrev Summands.graph {G : ColouredGraph C σ U} {e : Fin G.numEdges}
    (s : Summands G e) (b : Bool) : GraphData C S :=
  (recolourEdge G e (s.p b) (s.j b)).toGraphData

/-- Theorem 2.3, Figure 4: the value is additive in the colour of an edge. If the colour is a direct
sum, the value is the sum of those with the two summands. -/
theorem hasValue_add (hk : Function.Surjective (algebraMap k (End (𝟙_ C))))
    (hd : IsEmbeddedDisc σ univ h) (G : ColouredGraph C σ U) {e : Fin G.numEdges}
    (he : MapsTo (G.edge e) (Icc 0 1) (h '' openUnitSquare)) (s : Summands G e)
    {c₁ c₂ : 𝟙_ C ⟶ legsObj L} (h₁ : HasValue (s.graph true) h unitSquare L c₁)
    (h₂ : HasValue (s.graph false) h unitSquare L c₂) :
    HasValue G.toGraphData h unitSquare L (c₁ + c₂) := by
  have hC := isUnitCentral_of_surjective k hk
  have hl : HasLegs G.toGraphData h unitSquare L :=
    hasLegs_recolourAll hd (G := G) G.vertexColour (fun f => ?_)
      (hasLegs_of_hasValue ((recolourEdge G e (s.p true) (s.j true)).ofSubset (subset_univ U)) hd h₁
        isPiece_unitSquare)
  · obtain ⟨c, hc⟩ := exists_value (G.ofSubset (subset_univ U)) hd hl
    obtain ⟨d, rfl, hv⟩ := exists_sum_hasValue_recolourEdge hk hd G he s.p s.j
      (by simpa using s.sum_eq) hc
    rw [HasValue.eq hC _ hd isPiece_unitSquare h₁ (hv true),
      HasValue.eq hC _ hd isPiece_unitSquare h₂ (hv false), ← Fintype.sum_bool]
    exact hc
  · by_cases hf : f = e
    · exact .inl (hf ▸ he)
    · exact .inr (by simp [hf])

/-- Theorem 2.3: isomorphic colourings of a graph have the same value, here with an isomorphism of
the colour of one edge. -/
theorem hasValue_iso_iff (hk : Function.Surjective (algebraMap k (End (𝟙_ C))))
    (hd : IsEmbeddedDisc σ univ h) (G : ColouredGraph C σ U) {e : Fin G.numEdges}
    (he : MapsTo (G.edge e) (Icc 0 1) (h '' openUnitSquare)) {Y : C} (f : G.colour e ≅ Y)
    (c : 𝟙_ C ⟶ legsObj L) :
    HasValue (recolourEdge G e f.hom f.inv).toGraphData h unitSquare L c ↔
      HasValue G.toGraphData h unitSquare L c :=
  hasValue_recolourEdge_iff hk hd G he f.hom_inv_id c

end EdgeColour

end Supplements.StringNet.ValueSanity
