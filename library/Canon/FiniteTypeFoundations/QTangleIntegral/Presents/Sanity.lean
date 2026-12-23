import Canon.FiniteTypeFoundations.QTangleIntegral.Presents
import Canon.Kontsevich.Combinatorial.Diagram.Sanity
import Canon.Lemmas.FiniteTypeFoundations.QTangle.CircleNames
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Examples
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Geometry.Existence
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Stacking.WordDrawing
import Canon.Lemmas.Tangle.EndInvariants
import Canon.Lemmas.Tangle.Examples
import Canon.Lemmas.Tangle.Family
import Canon.Lemmas.Tangle.FramedExamples
import Canon.Lemmas.Tangle.FramedIsotopy
import Canon.Lemmas.Tangle.FramedLinking
import Canon.Lemmas.Tangle.LinkingExamples
import Canon.Lemmas.Tangle.IsElementary
import Canon.Lemmas.Tangle.LevelWords
import Canon.Lemmas.Tangle.MorseWordStandard
import Canon.Tangle.FramedElementary

/-!
# Tests for diagrams that present framed tangles

The pictures of the levels, which for links are those of parenthesised diagrams; two vertical
strands, falling on the left and rising on the right, have the diagram without levels as their
picture and are presented by it, but neither with the names exchanged nor with the directions
exchanged; what is presented keeps its end points, numbers and framing along a change of
parameters.  A crossing is presented by the crossing of its type and is not the picture of the
other.  The framing counts: with a full turn in it the strands are not presented, and
the round circle with blackboard framing is.  The names of two circles count too.  Every framed
tangle is presented, with any brackets on its boundary words, and what one diagram presents is one
class.
-/

noncomputable section

namespace FiniteTypeFoundations.PresentsSanity

open Set

open QTangleExamples

/-- A crossing of positive type (over from bottom left to top right) of a falling strand with a
rising one, a maximum and a minimum run
between `(+-)` and the empty word, and a move, in the signs of tangle diagrams. -/
theorem levelSlab_examples :
    crossingMixed.levels.map levelSlab = [some ⟨[], .box (true, false, true), []⟩] ∧
      capArc.levels.map levelSlab = [some ⟨[], .cap false, []⟩] ∧
      cupArc.levels.map levelSlab = [some ⟨[], .cup true, []⟩] ∧
      moveUp.levels.map levelSlab = [none] ∧
      (moveCrossing.levels.map levelSlab).getD 1 none =
        some ⟨[], .box (true, false, false), [false]⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The picture of a level of a link diagram is the one that parenthesised diagrams give it. -/
theorem levelSlab_eq_slab {k : ℕ} (D : Kontsevich.ParenthesizedDiagram k) (l : Kontsevich.Level)
    (j : ℕ) (hj : j < D.slices.length) (hl : D.slices[j] = l) :
    levelSlab l = D.slab j l.shape := by
  have habove : D.signs j = (Kontsevich.Level.signList l.top).map not := by
    have e : D.dirs.getD j [] = Kontsevich.Level.signList l.top := by
      show (D.slices.map (fun l : Kontsevich.Level => Kontsevich.Level.signList l.top) ++ [[]]).getD j [] = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hj)]
      simp [hj, hl]
    exact congrArg (List.map not) e
  have hjoin : D.dirs.getD (j + 1) [] = Kontsevich.Level.signList l.bottom := by
    have e := congrArg (fun L => (L.map Kontsevich.Level.signList).getD (j + 1) []) D.joins
    simp only [List.map_append, List.map_map, List.map_cons, List.map_nil] at e
    refine e.trans ?_
    simp [List.getD_eq_getElem?_getD, hj, hl]
  have hbelow : D.signs (j + 1) = (Kontsevich.Level.signList l.bottom).map not :=
    congrArg (List.map not) hjoin
  have hget : ∀ (L : List Bool) (i : ℕ), (L.map not).getD i true = !L.getD i false := by
    intro L i
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases L[i]? <;> rfl
  have htop : ∀ i, D.isUp (j, i) = (Kontsevich.Level.signList l.top).getD i false := fun i => by
    have e : D.dirs.getD j [] = Kontsevich.Level.signList l.top := by
      show (D.slices.map (fun l : Kontsevich.Level => Kontsevich.Level.signList l.top) ++ [[]]).getD j [] = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hj)]
      simp [hj, hl]
    exact congrArg (fun L => L.getD i false) e
  have hbot : ∀ i, D.isUp (j + 1, i) = (Kontsevich.Level.signList l.bottom).getD i false :=
    fun i => congrArg (fun L => L.getD i false) hjoin
  obtain ⟨shape, top, bottom, _, _, _⟩ := l
  unfold levelSlab Kontsevich.ParenthesizedDiagram.slab
  dsimp only
  cases shape <;> simp only [habove, hbelow, htop, hbot, hget, Bool.not_not]

/-! ### Two vertical strands -/

/-- The diagram without levels of a falling strand, the component `0`, and a rising one. -/
def fallRise : QTangleDecomposition (Fin 2) where
  levels := []
  top := .of false * .of true
  bottom := .of false * .of true
  joins := rfl
  closed := fun _ => false
  walk := ![[(0, 0)], [(0, 1)]]
  walk_nodup := by decide
  covers := by unfold ExistsUnique; decide
  walk_ne_nil := by decide
  walk_arc := by decide
  walk_circle := fun _ h => absurd h (by decide)
  walk_start := fun _ h => absurd h (by decide)

/-- Their components as those of a tangle with two arcs. -/
def names : Fin 2 ≃ Fin 2 ⊕ Fin 0 := (Equiv.sumEmpty _ _).symm

/-- The strands over `x = 1` and `x = 2` in a box of width `3` and height `1`, directed downwards
where `d` holds, with blackboard framing. -/
def strands (d : Fin 2 → Bool) : FramedTangleB 2 0 :=
  FramedTangleB.blackboard
    (TangleB.signedStrands 3 1 (by norm_num) one_pos ![(1 : ℝ), 2] d
      (by intro i j h; fin_cases i <;> fin_cases j <;> simp_all)
      (fun i => by fin_cases i <;> constructor <;> norm_num))
    (fun i t _ => Or.inr (by
      show (deriv (TangleB.Curve.strand _ 1 (d i)) t).2.2 ≠ 0
      rw [TangleB.Curve.deriv_strand]
      cases d i <;> norm_num))
    (fun j => j.elim0)

/-- The points of the strands with their velocities. -/
theorem jet_strands {d : Fin 2 → Bool} {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hj : j ∈ (strands d).jets) : ∃ i : Fin 2, j.1.1 = ![(1 : ℝ), 2] i ∧ j.1.2.1 = 0 ∧
      j.2 = (0, 0, if d i then -1 else 1) := by
  rcases hj with ⟨i, t, -, rfl⟩ | ⟨k, -⟩
  · exact ⟨i, rfl, rfl, TangleB.Curve.deriv_strand _ 1 (d i) t⟩
  · exact k.elim0

/-- The parameter at which a strand passes a height. -/
def at' (down : Bool) (z : ℝ) : ℝ := if down then 1 - z else z

theorem at'_mem (down : Bool) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) : at' down z ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := hz
  cases down <;> constructor <;> simp [at'] <;> linarith

theorem arc_at' (d : Fin 2 → Bool) (i : Fin 2) (z : ℝ) :
    (strands d).arc i (at' (d i) z) = (![(1 : ℝ), 2] i, 0, z) := by
  show TangleB.Curve.strand _ 1 (d i) _ = _
  cases d i <;> simp [TangleB.Curve.strand, at']

/-- At every height the strands read as their directions, the left one first. -/
theorem level_strands (d : Fin 2 → Bool) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    (strands d).IsLevelWord 0 3 z [d 0, d 1] := by
  let js : List ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
    (List.finRange 2).map fun i => ((![(1 : ℝ), 2] i, 0, z), (0, 0, if d i then -1 else 1))
  refine ⟨(strands d).toTangleB.isClearLevel_zero_width z, js, fun j => ?_, ?_, ?_, ?_⟩
  · constructor
    · intro hj
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hj
      refine ⟨Or.inl ⟨i, at' (d i) z, at'_mem _ hz, ?_⟩, rfl, ?_, ?_⟩
      · rw [arc_at', show deriv ((strands d).arc i) (at' (d i) z) = _ from
          TangleB.Curve.deriv_strand _ 1 (d i) _]
      all_goals fin_cases i <;> norm_num
    · rintro ⟨hj, hjz, -, -⟩
      obtain ⟨i, hx, hy, hv⟩ := jet_strands hj
      exact List.mem_map.2 ⟨i, List.mem_finRange i,
        (Prod.ext (Prod.ext hx (Prod.ext hy hjz)) hv).symm⟩
  · simp [js, List.finRange_succ]
  · intro j hj
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hj
    show (if d i then (-1 : ℝ) else 1) ≠ 0
    cases d i <;> norm_num
  · have key : ∀ b : Bool, decide ((if b then (-1 : ℝ) else 1) < 0) = b := by
      intro b; cases b <;> norm_num
    simp [TangleB.jetSigns, js, List.finRange_succ, key]

/-- **The two strands have the diagram as their picture.** -/
theorem draws_fallRise : fallRise.Draws names (strands ![true, false]).toTangleB := by
  have hwin : ∀ a b : ℝ, 0 ≤ a → b ≤ 1 →
      (strands ![true, false]).IsWordIn 0 3 a b [] [] :=
    fun a b ha hb => ⟨[], [], List.Pairwise.nil, by simp, List.Forall₂.nil, rfl,
      fun z hz _ => ⟨⟨_, level_strands _ ⟨ha.trans hz.1, hz.2.trans hb⟩⟩, by simp⟩⟩
  refine ⟨by decide, fun _ => 1 / 2, fun j hj => absurd hj (Nat.not_lt_zero j),
    show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num,
    hwin _ _ (by norm_num) le_rfl, hwin _ _ le_rfl (by norm_num), fun j => j.elim0, fun j => ?_⟩
  obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) j 0
  refine ⟨level_strands _ ⟨by norm_num, by norm_num⟩, fun x i hi => ?_⟩
  have hwalk : ∀ x : Fin 2, ∀ p ∈ fallRise.walk x, p = (0, x.val) := by decide
  obtain rfl : i = x.val := congrArg Prod.snd (hwalk x _ hi)
  refine ⟨at' (![true, false] x) (1 / 2), ?_, ?_, ?_⟩
  · exact at'_mem _ ⟨by norm_num, by norm_num⟩
  · exact congrArg (fun p => p.2.2) (arc_at' ![true, false] x (1 / 2))
  have hx : ((strands ![true, false]).comp (names x) (at' (![true, false] x) (1 / 2))).1 =
      ![(1 : ℝ), 2] x := congrArg Prod.fst (arc_at' ![true, false] x (1 / 2))
  rw [hx]
  have hpt : ∀ {q}, q ∈ (strands ![true, false]).carrier →
      ∃ k : Fin 2, q.1 = ![(1 : ℝ), 2] k ∧ q.2.1 = 0 := by
    rintro q (hq | hq)
    · obtain ⟨k, t, -, rfl⟩ := mem_iUnion.1 hq
      exact ⟨k, rfl, rfl⟩
    · exact (mem_iUnion.1 hq).elim fun k _ => k.elim0
  fin_cases x
  · refine (congrArg Set.ncard (eq_empty_of_forall_notMem ?_)).trans (Set.ncard_empty _)
    rintro q ⟨hq, -, hlt⟩
    obtain ⟨k, hk, -⟩ := hpt hq
    fin_cases k <;> norm_num [hk] at hlt
  · refine Set.ncard_eq_one.2 ⟨(1, 0, 1 / 2), eq_singleton_iff_unique_mem.2 ⟨⟨?_, rfl, ?_⟩, ?_⟩⟩
    · exact Or.inl (mem_iUnion.2 ⟨0, _, at'_mem _ ⟨by norm_num, by norm_num⟩,
        arc_at' ![true, false] 0 (1 / 2)⟩)
    · norm_num
    · rintro q ⟨hq, hz, hlt⟩
      obtain ⟨k, hk, hy⟩ := hpt hq
      fin_cases k
      · exact Prod.ext hk (Prod.ext hy hz)
      · norm_num [hk] at hlt

/-- **The two strands are presented by the diagram.** -/
theorem presents_fallRise : fallRise.Presents names (strands ![true, false]) := by
  refine ⟨_, _, ⟨fun _ _ _ => rfl, fun j => j.elim0⟩, draws_fallRise,
    FramedTangleB.IsRescaling.refl _, fun _ => strands ![true, false],
    FramedTangleB.isSmoothFamily_const _, ?_, ?_⟩ <;>
  exact ⟨fun _ t => t, fun j => j.elim0,
    ⟨rfl, rfl, fun _ => ⟨TangleB.isIncrDiffeo_id, rfl, rfl, fun _ _ => rfl⟩, fun j => j.elim0⟩,
    fun _ _ _ => rfl, fun j => j.elim0⟩

/-- With the directions exchanged the strands do not have this picture. -/
theorem not_draws_riseFall : ¬ fallRise.Draws names (strands ![false, true]).toTangleB := by
  rintro ⟨-, z, -, hz0, hz1, -, -, -, hlev⟩
  obtain ⟨hw, -⟩ := hlev 0
  obtain ⟨-, js, hjs, hord, -, hsigns'⟩ := hw
  have hsigns : [true, false] = TangleB.jetSigns js := hsigns'
  have hlen : js.length = 2 := by
    have := congrArg List.length hsigns
    simpa [TangleB.jetSigns] using this.symm
  obtain ⟨j₀, j₁, rfl⟩ := List.length_eq_two.1 hlen
  obtain ⟨i₀, hx₀, -, hv₀⟩ := jet_strands ((hjs j₀).1 (by simp)).1
  obtain ⟨i₁, hx₁, -, hv₁⟩ := jet_strands ((hjs j₁).1 (by simp)).1
  have hlt : j₀.1.1 < j₁.1.1 := (List.pairwise_cons.1 hord).1 j₁ (by simp)
  simp only [TangleB.jetSigns, List.map_cons, List.map_nil, hv₀, hv₁] at hsigns
  rw [hx₀, hx₁] at hlt
  fin_cases i₀ <;> fin_cases i₁ <;> norm_num at hlt
  norm_num at hsigns

/-- With the names exchanged the diagram does not have these strands as its picture: the left
strand has to be the component `0`. -/
theorem not_draws_renamed :
    ¬ fallRise.Draws ((Equiv.swap 0 1).trans names) (strands ![true, false]).toTangleB := by
  rintro ⟨-, z, -, -, -, -, -, -, hlev⟩
  obtain ⟨-, hnum⟩ := hlev 0
  obtain ⟨t, ht, hz, hcard⟩ := hnum 0 0 (by decide)
  have hpt : ((strands ![true, false]).comp (((Equiv.swap 0 1).trans names) 0) t).1 = 2 := by
    show (TangleB.Curve.strand _ 1 _ t).1 = 2
    simp
  rw [hpt] at hcard
  have hz' : z 0 ∈ Icc (0 : ℝ) 1 := by
    have ht' : t ∈ Icc (0 : ℝ) 1 := ht
    have hz2 : (TangleB.Curve.strand 2 1 false t).2.2 = z 0 := hz
    rw [← hz2]
    simpa [TangleB.Curve.strand] using ht'
  have hfin : {q ∈ (strands ![true, false]).carrier | q.2.2 = z 0 ∧ q.1 < 2}.Finite := by
    refine (finite_singleton (((1 : ℝ), (0 : ℝ), z 0))).subset fun q hq => ?_
    obtain ⟨hq, hzq, hlt⟩ := hq
    rcases hq with hq | hq
    · obtain ⟨k, s, -, rfl⟩ := mem_iUnion.1 hq
      fin_cases k
      · exact Prod.ext rfl (Prod.ext rfl hzq)
      · exact absurd (show (2 : ℝ) < 2 from hlt) (lt_irrefl 2)
    · exact (mem_iUnion.1 hq).elim fun k _ => k.elim0
  refine ((Set.ncard_pos hfin).2 ⟨(1, 0, z 0), ?_, rfl, by norm_num⟩).ne' hcard
  exact Or.inl (mem_iUnion.2 ⟨0, _, at'_mem _ hz', arc_at' ![true, false] 0 (z 0)⟩)

/-! ### Changes of parameters that keep the numbers -/

/-- A change of parameters that keeps the numbers keeps the end points of every arc and the
framing there. -/
theorem endPoints_of_isNumberedReparam {a c : ℕ} {T T' : FramedTangleB a c}
    (h : IsNumberedReparam T T') (i : Fin a) :
    T'.arc i 0 = T.arc i 0 ∧ T'.arc i 1 = T.arc i 1 := by
  obtain ⟨φ, ψ, ⟨-, -, harc, -⟩, -, -⟩ := h
  obtain ⟨-, h0, h1, he⟩ := harc i
  constructor
  · rw [show T'.arc i 0 = T.arc i (φ i 0) from he 0 (left_mem_Icc.2 zero_le_one), h0]
  · rw [show T'.arc i 1 = T.arc i (φ i 1) from he 1 (right_mem_Icc.2 zero_le_one), h1]

/-- It keeps the points of every closed component. -/
theorem range_circle_of_isNumberedReparam {a c : ℕ} {T T' : FramedTangleB a c}
    (h : IsNumberedReparam T T') (j : Fin c) : range (T'.circle j) = range (T.circle j) := by
  obtain ⟨φ, ψ, ⟨-, -, -, hcircle⟩, -, -⟩ := h
  obtain ⟨⟨-, -, hψ⟩, -, he⟩ := hcircle j
  rw [show T'.circle j = T.circle j ∘ ψ j from funext he, hψ.range_comp]

/-! ### What is presented keeps directions and names -/

/-- In every tangle that has the two strands as its picture the component drawn by the falling
strand starts on the top line and falls strictly. -/
theorem falls_of_draws {e : Fin 2 ≃ Fin 2 ⊕ Fin 0} {T : TangleB 2 0} (hD : fallRise.Draws e T)
    {i : Fin 2} (he : e 0 = Sum.inl i) :
    (T.arc i 0).2.2 = T.height ∧ StrictAntiOn (fun t => (T.arc i t).2.2) (Icc (0 : ℝ) 1) := by
  obtain ⟨-, z, -, hz0, hz1, hup, hdown, -, hlev⟩ := hD
  -- every height is regular
  have hreg : ∀ y ∈ Icc (0 : ℝ) T.height, ∃ l, T.IsLevelWord 0 T.width y l := by
    intro y hy
    rcases le_total y (z 0) with h | h
    · obtain ⟨zs, ws, -, -, hf, hw, hr⟩ := hdown
      cases hf with
      | nil => exact (hr y ⟨hy.1, h⟩ List.not_mem_nil).1
      | cons hi _ =>
        obtain ⟨-, s, -, rfl⟩ := hi.resolve_right fun h' => by simp at h'
        simp at hw
    · obtain ⟨zs, ws, -, -, hf, hw, hr⟩ := hup
      cases hf with
      | nil => exact (hr y ⟨h, hy.2⟩ List.not_mem_nil).1
      | cons hi _ =>
        obtain ⟨-, s, -, rfl⟩ := hi.resolve_right fun h' => by simp at h'
        simp at hw
  -- every point of the arc lies strictly between the sides of the box
  have hbox : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (T.arc i t).1 ∧ (T.arc i t).1 < T.width ∧
      (T.arc i t).2.2 ∈ Icc (0 : ℝ) T.height := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | h0
    · obtain ⟨h1, h2, -, h3⟩ := T.arc_zero_mem i
      exact ⟨h1, h2, by rcases h3 with h | h <;> rw [h] <;> simp [T.height_pos.le]⟩
    rcases eq_or_lt_of_le ht.2 with rfl | h1
    · obtain ⟨h1, h2, -, h3⟩ := T.arc_one_mem i
      exact ⟨h1, h2, by rcases h3 with h | h <;> rw [h] <;> simp [T.height_pos.le]⟩
    obtain ⟨a, b, -, -, d, f⟩ := T.arc_mem_openBox i t ⟨h0, h1⟩
    exact ⟨a, b, d.le, f.le⟩
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, (deriv (T.arc i) t).2.2 ≠ 0 := by
    intro t ht
    obtain ⟨h0, h1, hy⟩ := hbox t ht
    obtain ⟨l, -, js, hjs, -, hnz, -⟩ := hreg _ hy
    exact hnz (T.arc i t, deriv (T.arc i) t) ((hjs _).2 ⟨Or.inl ⟨i, t, ht, rfl⟩, rfl, h0, h1⟩)
  -- at the height of the cut it runs downwards, being the left one of the two points
  obtain ⟨hw0, hnum⟩ := hlev 0
  obtain ⟨-, js, hjs, hord, -, hsigns'⟩ := hw0
  have hsigns : [true, false] = TangleB.jetSigns js := hsigns'
  obtain ⟨t₀, ht₀, hz₀, hcard⟩ := hnum 0 0 (by decide)
  rw [he] at ht₀ hz₀ hcard
  have ht₀' : t₀ ∈ Icc (0 : ℝ) 1 := ht₀
  have hneg : (deriv (T.arc i) t₀).2.2 < 0 := by
    obtain ⟨h0, h1, -⟩ := hbox t₀ ht₀'
    have hmem : (T.arc i t₀, deriv (T.arc i) t₀) ∈ js :=
      (hjs _).2 ⟨Or.inl ⟨i, t₀, ht₀', rfl⟩, hz₀, h0, h1⟩
    obtain ⟨j₀, j₁, rfl⟩ := List.length_eq_two.1 (show js.length = 2 by
      have := congrArg List.length hsigns
      simpa [TangleB.jetSigns] using this.symm)
    simp only [TangleB.jetSigns, List.map_cons, List.map_nil, List.cons.injEq] at hsigns
    rcases List.mem_pair.1 hmem with h | h
    · subst h; simpa using hsigns.1.symm
    · exfalso
      subst h
      obtain ⟨hj, hjz, hx0, hx1⟩ := (hjs j₀).1 (by simp)
      have hlt : j₀.1.1 < (T.arc i t₀).1 :=
        (List.pairwise_cons.1 hord).1 (T.arc i t₀, deriv (T.arc i) t₀) List.mem_cons_self
      have hcar : ∀ q, q ∈ T.carrier → ∃ j ∈ T.jets, j.1 = q := by
        rintro q (hq | hq)
        · obtain ⟨k, t, ht, rfl⟩ := mem_iUnion.1 hq
          exact ⟨_, Or.inl ⟨k, t, ht, rfl⟩, rfl⟩
        · exact (mem_iUnion.1 hq).elim fun k _ => k.elim0
      have hfin : {q ∈ T.carrier | q.2.2 = z 0 ∧ q.1 < (T.arc i t₀).1}.Finite := by
        refine ((finite_singleton (T.arc i t₀)).insert j₀.1).subset fun q hq => ?_
        obtain ⟨hq, hqz, hqx⟩ := hq
        obtain ⟨j, hj', rfl⟩ := hcar q hq
        have hx : 0 < j.1.1 ∧ j.1.1 < T.width := by
          rcases hj' with ⟨k, t, ht, rfl⟩ | ⟨k, -⟩
          · rcases eq_or_lt_of_le ht.1 with rfl | a0
            · exact ⟨(T.arc_zero_mem k).1, (T.arc_zero_mem k).2.1⟩
            rcases eq_or_lt_of_le ht.2 with rfl | a1
            · exact ⟨(T.arc_one_mem k).1, (T.arc_one_mem k).2.1⟩
            exact ⟨(T.arc_mem_openBox k t ⟨a0, a1⟩).1, (T.arc_mem_openBox k t ⟨a0, a1⟩).2.1⟩
          · exact k.elim0
        rcases List.mem_pair.1 ((hjs j).2 ⟨hj', hqz, hx.1, hx.2⟩) with h | h <;> rw [h] <;> simp
      refine ((Set.ncard_pos hfin).2 ⟨j₀.1, ?_, hjz, hlt⟩).ne' hcard
      rcases hj with ⟨k, t, ht, rfl⟩ | ⟨k, -⟩
      · exact Or.inl (mem_iUnion.2 ⟨k, t, ht, rfl⟩)
      · exact k.elim0
  -- hence it runs downwards everywhere
  have hcd := T.arc_contDiff i
  have hderiv : ∀ t, deriv (fun t => (T.arc i t).2.2) t = (deriv (T.arc i) t).2.2 := fun t => by
    refine
    ((hasDerivAt_id' (T.arc i t).2.2).comp t (by
      have h := (hcd.differentiable (by simp)).differentiableAt.hasFDerivAt (x := t)
      exact (h.snd.snd).hasDerivAt)).deriv.trans ?_
    rw [one_mul, ← fderiv_apply_one_eq_deriv]
    rfl
  have hcont : Continuous fun t => (deriv (T.arc i) t).2.2 :=
    continuous_snd.comp (continuous_snd.comp (hcd.continuous_deriv (by simp)))
  have hall : ∀ t ∈ Icc (0 : ℝ) 1, (deriv (T.arc i) t).2.2 < 0 := by
    intro t ht
    by_contra hnot
    obtain ⟨u, hu, hu0⟩ := intermediate_value_uIcc (a := t₀) (b := t) hcont.continuousOn
      (show (0 : ℝ) ∈ uIcc _ _ from Set.mem_uIcc_of_le hneg.le (not_lt.1 hnot))
    exact hne u (uIcc_subset_Icc ht₀' ht hu) hu0
  have hanti : StrictAntiOn (fun t => (T.arc i t).2.2) (Icc (0 : ℝ) 1) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 1)
      (continuous_snd.comp (continuous_snd.comp hcd.continuous)).continuousOn fun t ht => by
        rw [hderiv]
        exact hall t (interior_subset ht)
  have hlt : (T.arc i 1).2.2 < (T.arc i 0).2.2 :=
    hanti (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one
  obtain ⟨-, -, hy⟩ := hbox 1 (right_mem_Icc.2 zero_le_one)
  refine ⟨?_, hanti⟩
  rcases (T.arc_zero_mem i).2.2.2 with h | h
  · linarith [hy.1]
  · exact h

/-- The component drawn by the falling strand starts on the top line, in every tangle that has
the two strands as its picture. -/
theorem top_of_draws {e : Fin 2 ≃ Fin 2 ⊕ Fin 0} {T : TangleB 2 0} (hD : fallRise.Draws e T)
    {i : Fin 2} (he : e 0 = Sum.inl i) : (T.arc i 0).2.2 = T.height :=
  (falls_of_draws hD he).1

/-- **What the two strands present has its component `0` starting on the top line.** -/
theorem top_of_presents {e : Fin 2 ≃ Fin 2 ⊕ Fin 0} {L : FramedTangleB 2 0}
    (h : fallRise.Presents e L) {i : Fin 2} (he : e 0 = Sum.inl i) :
    (L.arc i 0).2.2 = L.height := by
  obtain ⟨T, T₁, -, hD, ⟨f, g, hfg, -, -⟩, F, hF, h0, h1⟩ := h
  have h0' := top_of_draws hD he
  obtain ⟨-, -, -, -, -, hgh, harc, -⟩ := hfg
  have e1 : (T₁.arc i 0).2.2 = T₁.height := by
    rw [harc i 0]
    show g (T.arc i 0).2.2 = T₁.height
    rw [h0']
    exact hgh
  have hf0 : (F 0).toTangleB.IsTopEnd (i, false) := by
    obtain ⟨hp, -⟩ := endPoints_of_isNumberedReparam h0 i
    obtain ⟨φ, ψ, ⟨-, hh, -, -⟩, -, -⟩ := h0
    show ((F 0).arc i 0).2.2 = (F 0).height
    rw [hp, e1, hh]
  have hf1 : ((F 1).arc i 0).2.2 = (F 1).height := (hF.1.isTopEnd_iff (i, false) 1).2 hf0
  obtain ⟨hp, -⟩ := endPoints_of_isNumberedReparam h1 i
  obtain ⟨φ, ψ, ⟨-, hh, -, -⟩, -, -⟩ := h1
  rw [hp, hf1, hh]

/-- **The diagram presents the strands neither with the directions exchanged nor with the names
exchanged.** -/
theorem not_presents :
    ¬ fallRise.Presents names (strands ![false, true]) ∧
      ¬ fallRise.Presents ((Equiv.swap 0 1).trans names) (strands ![true, false]) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := top_of_presents h (i := 0) rfl
    norm_num [strands, FramedTangleB.blackboard, TangleB.signedStrands, TangleB.Curve.strand]
      at this
  · have := top_of_presents h (i := 1) rfl
    norm_num [strands, FramedTangleB.blackboard, TangleB.signedStrands, TangleB.Curve.strand]
      at this

/-! ### The framing -/

/-- Framed tangles related by the isotopies of `Presents` have the same framing numbers. -/
theorem framingNumber_eq_of_presents {X : Type} {a c : ℕ} {D : QTangleDecomposition X}
    {e : X ≃ Fin a ⊕ Fin c} {L : FramedTangleB a c} (h : D.Presents e L) :
    ∃ T : FramedTangleB a c, T.IsBlackboard ∧ D.Draws e T.toTangleB ∧
      ∀ i, L.framingNumber i = T.framingNumber i := by
  obtain ⟨T, T₁, hB, hD, ⟨f, g, hfg, hframe, -⟩, F, hF, ⟨φ₀, ψ₀, h₀, h₀', -⟩,
    ⟨φ₁, ψ₁, h₁, h₁', -⟩⟩ := h
  refine ⟨T, hB, hD, fun i => ?_⟩
  have e0 : (F 0).framingNumber i = T₁.framingNumber i :=
    FramedTangleB.framingNumber_eq_of_isReparamVia h₀ h₀' i
  have e1 : L.framingNumber i = (F 1).framingNumber i :=
    FramedTangleB.framingNumber_eq_of_isReparamVia h₁ h₁' i
  have e2 : (F 1).framingNumber i = (F 0).framingNumber i :=
    FramedTangleB.framingNumber_eq_of_family F i (hF.1.2.2.1 i) (hF.2.1 i) 0 1
  have e3 : T₁.framingNumber i = T.framingNumber i :=
    FramedTangleB.framingNumber_eq_of_rescale hfg.1 hfg.2.1 i
      (fun t _ => hfg.2.2.2.2.2.2.1 i t) fun t _ => hframe i t
  rw [e1, e2, e0, e3]

/-- **A framed tangle presented by the two strands has a falling strand whose framing does not
turn.** -/
theorem framingNumber_eq_zero_of_presents {e : Fin 2 ≃ Fin 2 ⊕ Fin 0} {L : FramedTangleB 2 0}
    (h : fallRise.Presents e L) {i : Fin 2} (he : e 0 = Sum.inl i) :
    L.framingNumber i = 0 := by
  obtain ⟨T, hB, hD, hfr⟩ := framingNumber_eq_of_presents h
  rw [hfr]
  exact T.framingNumber_eq_zero_of_blackboard i (hB.1 i) fun t ht t' ht' _ hz =>
    (falls_of_draws hD he).2.injOn ht ht' hz

/-- The strands over `x = 1` and `x = 2`, falling on the left and rising on the right, the
framing of the left one making `n` full turns. -/
def twistedStrands (n : ℤ) : FramedTangleB 2 0 :=
  { (strands ![true, false]).toTangleB with
    arcFrame := fun i => TangleB.Curve.turningFrame (if i = 0 then n else 0)
    circleFrame := fun j => j.elim0
    arcFrame_not_tangent := fun i t _ r =>
      TangleB.Curve.turningFrame_ne_smul_deriv_strand _ _ _ _ t r
    arcFrame_zero := fun _ => TangleB.Curve.turningFrame_zero _
    arcFrame_one := fun _ => TangleB.Curve.turningFrame_one _
    arcFrame_contDiff := fun _ => TangleB.Curve.turningFrame_contDiff _
    circleFrame_not_tangent := fun j => j.elim0
    circleFrame_periodic := fun j => j.elim0
    circleFrame_contDiff := fun j => j.elim0 }

/-- **The framing counts**: the two strands are not presented by their diagram when the framing of
one of them makes a full turn. -/
theorem not_presents_twisted : ¬ fallRise.Presents names (twistedStrands 1) := fun h => by
  have h0 := framingNumber_eq_zero_of_presents h (i := 0) rfl
  rw [(twistedStrands 1).framingNumber_of_turningFrame 0 one_pos 1 (fun _ _ => rfl)
    (fun _ _ => by show TangleB.Curve.turningFrame _ _ = _; rw [if_pos rfl])] at h0
  norm_num at h0

/-! ### A crossing -/

/-- The names of the two components of `QTangleExamples.crossingDown`: the component `0`, which
starts at the top left, is the arc `1` of `TangleB.crossing`. -/
def crossNames : Fin 2 ≃ Fin 2 ⊕ Fin 0 := (Equiv.swap 0 1).trans names

/-- The abscissa on the bottom part or top part of the crossing: the step is `0` or `1` there. -/
theorem step_quarter : TangleB.Curve.smoothStep (1 / 4) = 0 ∧
    TangleB.Curve.smoothStep (3 / 4) = 1 :=
  ⟨TangleB.Curve.smoothStep_of_le (by norm_num), TangleB.Curve.smoothStep_of_ge (by norm_num)⟩

/-- Away from the middle height a crossing of two falling strands has two points at a height,
over `1/2 + s` and `3/2 - s` for the step `s` of the height, both directed downwards. -/
theorem jets_crossing (pos : Bool) {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hj : j ∈ (TangleB.crossing pos false false).jets) :
    j.2.2.2 = -1 ∧ (j.1.1 = 1 / 2 + TangleB.Curve.smoothStep j.1.2.2 ∨
      j.1.1 = 3 / 2 - TangleB.Curve.smoothStep j.1.2.2) := by
  rcases TangleB.crossing_jets _ _ _ hj with ⟨τ, rfl⟩ | ⟨τ, rfl⟩
  · refine ⟨?_, Or.inl (congrArg (1 / 2 + ·) (one_mul _))⟩
    show ((-1 : ℝ) • deriv (TangleB.Curve.crossArc _ _ _) τ).2.2 = -1
    rw [Prod.smul_snd, Prod.smul_snd, TangleB.Curve.deriv_crossArc_snd_snd]
    norm_num
  · refine ⟨?_, Or.inr (show _ = _ - _ by simp [TangleB.Curve.crossArc]; ring)⟩
    show ((-1 : ℝ) • deriv (TangleB.Curve.crossArc _ _ _) τ).2.2 = -1
    rw [Prod.smul_snd, Prod.smul_snd, TangleB.Curve.deriv_crossArc_snd_snd]
    norm_num

/-- Outside the middle height the diagram of a crossing is regular. -/
theorem regular_crossing (pos : Bool) {z : ℝ} (hz : z ≠ 1 / 2) :
    ∃ l, (TangleB.crossing pos false false).IsLevelWord 0 2 z l := by
  refine (TangleB.crossing pos false false).exists_isLevelWord_of_alone fun j hj hjz =>
    ⟨by rw [(jets_crossing pos hj).1]; norm_num, fun j' hj' hp => ?_⟩
  have hh : j'.1.2.2 = j.1.2.2 := (Prod.ext_iff.1 hp).2
  have hx : j'.1.1 = j.1.1 := (Prod.ext_iff.1 hp).1
  have hne : TangleB.Curve.smoothStep j.1.2.2 ≠ 1 / 2 := fun e =>
    hz (hjz ▸ TangleB.Curve.smoothStep_eq_half_iff.1 e)
  rcases TangleB.crossing_jets _ _ _ hj with ⟨τ, rfl⟩ | ⟨τ, rfl⟩ <;>
    rcases TangleB.crossing_jets _ _ _ hj' with ⟨τ', rfl⟩ | ⟨τ', rfl⟩ <;>
    (obtain rfl : τ' = τ := hh) <;> first | rfl | (exfalso; apply hne)
  all_goals
    simp only [TangleB.Curve.crossArc] at hx ⊢
    linarith

/-- The arc `i` of a crossing of two falling strands passes the height `z` at the parameter
`1 - z`. -/
theorem arc_crossing (pos : Bool) (i : Fin 2) (z : ℝ) :
    (TangleB.crossing pos false false).arc i (1 - z) =
      TangleB.Curve.crossArc (if i = 0 then 1 / 2 else 3 / 2) (if i = 0 then 1 else -1)
        (if i = 0 then TangleB.crossSign pos else -TangleB.crossSign pos) z := by
  fin_cases i <;> simp [TangleB.crossing, TangleB.Curve.directed]

/-- The points of the crossing at a height where the step is `0` or `1`, read from the left. -/
theorem level_crossing (pos top : Bool) :
    (TangleB.crossing pos false false).IsLevelWord 0 2 (if top then 3 / 4 else 1 / 4)
      [true, true] := by
  set z : ℝ := if top then 3 / 4 else 1 / 4 with hz
  have hs : TangleB.Curve.smoothStep z = if top then 1 else 0 := by
    cases top
    · simp only [hz, Bool.false_eq_true, if_false, step_quarter.1]
    · simp only [hz, if_true, step_quarter.2]
  have hz01 : (1 - z) ∈ Icc (0 : ℝ) 1 := by cases top <;> constructor <;> simp [hz] <;> norm_num
  let J : Fin 2 → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) := fun i =>
    ((TangleB.crossing pos false false).arc i (1 - z),
      deriv ((TangleB.crossing pos false false).arc i) (1 - z))
  have hJ : ∀ i, J i ∈ (TangleB.crossing pos false false).jets ∧ (J i).1.2.2 = z :=
    fun i => ⟨Or.inl ⟨i, _, hz01, rfl⟩, congrArg (fun p => p.2.2) (arc_crossing pos i z)⟩
  have hx : ∀ i, (J i).1.1 = if (i = 0) = (top = true) then 3 / 2 else 1 / 2 := by
    intro i
    show ((TangleB.crossing pos false false).arc i (1 - z)).1 = _
    rw [arc_crossing]
    fin_cases i <;> cases top <;> simp [TangleB.Curve.crossArc, hs] <;> norm_num
  refine ⟨(TangleB.crossing pos false false).isClearLevel_zero_width z,
    if top then [J 1, J 0] else [J 0, J 1], fun j => ⟨fun hj => ?_, fun ⟨hj, hjz, _, _⟩ => ?_⟩,
    ?_, fun j hj => ?_, ?_⟩
  · obtain ⟨i, rfl⟩ : ∃ i, j = J i := by cases top <;> simp at hj <;> rcases hj with h | h <;>
      exact ⟨_, h⟩
    refine ⟨(hJ i).1, (hJ i).2, ?_, ?_⟩ <;> rw [hx i] <;> split_ifs <;> norm_num
  · obtain ⟨i, t, ht, rfl⟩ : ∃ i, ∃ t ∈ Icc (0 : ℝ) 1,
        ((TangleB.crossing pos false false).arc i t,
          deriv ((TangleB.crossing pos false false).arc i) t) = j := by
      rcases hj with ⟨i, t, ht, h⟩ | ⟨k, -⟩
      · exact ⟨i, t, ht, h.symm⟩
      · exact k.elim0
    have ht' : t = 1 - z := by
      have := arc_crossing pos i (1 - t)
      rw [sub_sub_cancel] at this
      have h3 : ((TangleB.crossing pos false false).arc i t).2.2 = 1 - t :=
        congrArg (fun p => p.2.2) this
      have : ((TangleB.crossing pos false false).arc i t).2.2 = z := hjz
      linarith
    subst ht'
    fin_cases i <;> cases top <;> simp [J]
  · cases top <;> simp [hx] <;> norm_num
  · have : ∀ i, (J i).2.2.2 ≠ 0 := fun i => by rw [(jets_crossing pos (hJ i).1).1]; norm_num
    cases top <;> simp at hj <;> rcases hj with rfl | rfl <;> exact this _
  · cases top <;>
      simp [TangleB.jetSigns, (jets_crossing pos (hJ 0).1).1, (jets_crossing pos (hJ 1).1).1]

/-- A window of a crossing reads as one box around the middle height and is empty elsewhere. -/
theorem window_crossing (pos : Bool) :
    (TangleB.crossing pos false false).IsWordIn 0 2 0 (1 / 4) [] [] ∧
      (TangleB.crossing pos false false).IsWordIn 0 2 (1 / 4) (3 / 4) []
        [⟨[], .box (pos, true, true), []⟩] ∧
      (TangleB.crossing pos false false).IsWordIn 0 2 (3 / 4) 1 [] [] := by
  have hnil : ∀ a b : ℝ, (b < 1 / 2 ∨ 1 / 2 < a) →
      (TangleB.crossing pos false false).IsWordIn 0 2 a b [] [] := fun a b hab =>
    ⟨[], [], List.Pairwise.nil, by simp, List.Forall₂.nil, rfl, fun z hz _ =>
      ⟨regular_crossing pos (by rintro rfl; rcases hab with h | h <;> linarith [hz.1, hz.2]),
        by simp⟩⟩
  have hwhole : (TangleB.crossing pos false false).IsWordIn 0 2 0 1 []
      [⟨[], .box (pos, true, true), []⟩] := TangleB.isMorseWord_crossing pos true true
  have h1 := hnil 0 (1 / 4) (Or.inl (by norm_num))
  have h3 := hnil (3 / 4) 1 (Or.inr (by norm_num))
  obtain ⟨w, w', hw, hl, hr⟩ := hwhole.exists_split (b' := 1 / 4) (by norm_num) (by norm_num)
    (by simpa using level_crossing pos false) (by simp)
  rw [hl.unique h1, List.nil_append] at hw
  subst hw
  obtain ⟨w, w', hw, hl', hr'⟩ := hr.exists_split (b' := 3 / 4) (by norm_num) (by norm_num)
    (by simpa using level_crossing pos true) (by simp)
  rw [hr'.unique h3, List.append_nil] at hw
  subst hw
  exact ⟨h1, hl', h3⟩

/-- The cuts of the crossing: the heights `3/4` and `1/4`. -/
def crossCut (j : ℕ) : ℝ := if j = 0 then 3 / 4 else 1 / 4

/-- **A crossing of two falling strands has, by its type, the crossing as its picture**: the
strand from the bottom left to the top right is over, with smaller `y`, exactly for the positive
type. -/
theorem draws_crossing (pos : Bool) :
    (crossingDown pos).Draws crossNames (TangleB.crossing pos false false) := by
  have hlen : (crossingDown pos).levels.length = 1 := rfl
  refine ⟨fun x => by fin_cases x <;> rfl, crossCut, fun j hj => ?_, ?_, ?_,
    (window_crossing pos).2.2, (window_crossing pos).1, fun j => ?_, fun j => ⟨?_, fun x i hi => ?_⟩⟩
  · obtain rfl : j = 0 := Nat.lt_one_iff.1 hj
    norm_num [crossCut]
  · rw [hlen]; norm_num [crossCut]
  · show crossCut 0 < (1 : ℝ)
    norm_num [crossCut]
  · obtain rfl : j = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 j.2)
    exact (window_crossing pos).2.1
  · rcases j with ⟨j, hj⟩
    have : j = 0 ∨ j = 1 := by rw [hlen] at hj; omega
    rcases this with rfl | rfl
    · exact level_crossing pos true
    · exact level_crossing pos false
  · have hwalk : ∀ x : Fin 2, ∀ p ∈ (crossingDown pos).walk x,
        p = (0, x.val) ∨ p = (1, 1 - x.val) := by cases pos <;> decide
    have hcomp : ∀ t, (TangleB.crossing pos false false).comp (crossNames x) t =
        (TangleB.crossing pos false false).arc (Equiv.swap 0 1 x) t := fun _ => rfl
    have hj : (j : ℕ) = 0 ∨ (j : ℕ) = 1 := by have := j.2; omega
    obtain ⟨top, hc⟩ : ∃ top : Bool, crossCut j = if top then 3 / 4 else 1 / 4 :=
      ⟨decide ((j : ℕ) = 0), by rcases hj with h | h <;> simp [crossCut, h]⟩
    have hs : TangleB.Curve.smoothStep (crossCut j) = if (j : ℕ) = 0 then 1 else 0 := by
      rcases hj with h | h <;>
        simp only [crossCut, h, if_true, if_false, one_ne_zero, step_quarter.1, step_quarter.2]
    have ht : 1 - crossCut j ∈ Icc (0 : ℝ) 1 := by
      rcases hj with h | h <;> constructor <;> simp [crossCut, h] <;> norm_num
    refine ⟨1 - crossCut j, ?_, ?_, ?_⟩
    · exact ht
    · rw [hcomp, arc_crossing]
      rfl
    rw [hcomp]
    have hxp : ((TangleB.crossing pos false false).arc (Equiv.swap 0 1 x) (1 - crossCut j)).1 =
        if i = 0 then 1 / 2 else 3 / 2 := by
      rw [arc_crossing]
      rcases hwalk x _ hi with h | h <;> obtain ⟨h0, rfl⟩ := Prod.ext_iff.1 h <;>
        simp only at h0 <;> fin_cases x <;>
        simp only [TangleB.Curve.crossArc, hs] <;> simp [h0] <;> norm_num
    rw [hxp]
    have hpts : ∀ q ∈ (TangleB.crossing pos false false).carrier, q.2.2 = crossCut j →
        q.1 = 1 / 2 ∨ q.1 = 3 / 2 := by
      intro q hq hqz
      rw [TangleB.carrier_eq_image_jets] at hq
      obtain ⟨jq, hjq, rfl⟩ := hq
      rcases (jets_crossing pos hjq).2 with h | h <;> rw [hqz, hs] at h <;>
        rcases hj with h' | h' <;> simp [h'] at h <;> rw [h] <;> norm_num
    have hi' : i = 0 ∨ i = 1 := by
      rcases hwalk x _ hi with h | h <;> obtain ⟨-, rfl⟩ := Prod.ext_iff.1 h <;> omega
    rcases hi' with rfl | rfl
    · refine (congrArg Set.ncard (eq_empty_of_forall_notMem ?_)).trans (Set.ncard_empty _)
      rintro q ⟨hq, hqz, hlt⟩
      rcases hpts q hq hqz with h | h <;> rw [h] at hlt <;> norm_num at hlt
    · -- one point on the left
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 2,
          ((TangleB.crossing pos false false).arc i₀ (1 - crossCut j)).1 = 1 / 2 := by
        refine ⟨if (j : ℕ) = 0 then 1 else 0, ?_⟩
        rw [arc_crossing]
        simp only [TangleB.Curve.crossArc, hs]
        rcases hj with h | h <;> simp [h] <;> norm_num
      set p := (TangleB.crossing pos false false).arc i₀ (1 - crossCut j) with hp
      have hpz : p.2.2 = crossCut j := congrArg (fun q => q.2.2) (arc_crossing pos i₀ (crossCut j))
      refine Set.ncard_eq_one.2 ⟨p, eq_singleton_iff_unique_mem.2 ⟨⟨?_, hpz, ?_⟩, ?_⟩⟩
      · exact Or.inl (mem_iUnion.2 ⟨i₀, _, ht, rfl⟩)
      · rw [hi₀]; norm_num
      rintro q ⟨hq, hqz, hlt⟩
      rcases hpts q hq hqz with h | h
      · rcases hq with hq | hq
        · obtain ⟨i', t, -, rfl⟩ := mem_iUnion.1 hq
          have hz3 := arc_crossing pos i' (1 - t)
          rw [sub_sub_cancel] at hz3
          have ht' : t = 1 - crossCut j := by
            have : ((TangleB.crossing pos false false).arc i' t).2.2 = 1 - t :=
              congrArg (fun q => q.2.2) hz3
            linarith
          subst ht'
          suffices i' = i₀ by rw [this]
          rw [hp, arc_crossing] at hi₀
          rw [arc_crossing] at h
          fin_cases i' <;> fin_cases i₀ <;> first | rfl | skip
          all_goals
            simp only [TangleB.Curve.crossArc, hs] at h hi₀
            rcases hj with h' | h' <;> simp [h'] at h hi₀ <;> linarith
        · exact (mem_iUnion.1 hq).elim fun k _ => k.elim0
      · rw [h] at hlt; norm_num at hlt

/-- **A crossing is presented by the crossing of its type**, with blackboard framing. -/
theorem presents_crossing (pos : Bool) :
    (crossingDown pos).Presents crossNames (FramedTangleB.crossing pos false false) := by
  refine ⟨FramedTangleB.crossing pos false false, _, ⟨fun _ _ _ => rfl, fun j => j.elim0⟩,
    draws_crossing pos, FramedTangleB.IsRescaling.refl _, fun _ => FramedTangleB.crossing pos false false,
    FramedTangleB.isSmoothFamily_const _, ?_, ?_⟩ <;>
  exact ⟨fun _ t => t, fun j => j.elim0,
    ⟨rfl, rfl, fun _ => ⟨TangleB.isIncrDiffeo_id, rfl, rfl, fun _ _ => rfl⟩, fun j => j.elim0⟩,
    fun _ _ _ => rfl, fun j => j.elim0⟩

/-- **The crossing of the other type is not its picture.** -/
theorem not_draws_mirror_crossing (pos : Bool) :
    ¬ (crossingDown (!pos)).Draws crossNames (TangleB.crossing pos false false) := by
  rintro ⟨-, z, hz, h0, h1, hup, hdown, hmid, hlev⟩
  have hm := hmid ⟨0, Nat.one_pos⟩
  have hlev0 : 0 ≤ z 1 := h0.le
  have h10 : z 1 ≤ z 0 := (hz 0 (show 0 < 1 from Nat.one_pos)).le
  have hwhole : (TangleB.crossing pos false false).IsWordIn 0 2 0 1 []
      ([] ++ [⟨[], .box (!pos, true, true), []⟩] ++ []) :=
    (TangleB.IsWordIn.append hlev0 h10 hdown hm).append (hlev0.trans h10) h1.le hup
  have e := hwhole.unique (TangleB.isMorseWord_crossing pos true true)
  cases pos <;> simp at e

/-! ### The round circle -/

open Kontsevich.ParenthesizedDiagramSanity in
/-- In the half box around an extremum of the round circle, any smaller window around its height
reads as the same slab. -/
theorem window_sub (top : Bool) {a b : ℝ}
    (ha : (if top then 1 else 0) ≤ a) (ha' : a < (if top then 3 / 2 else 1 / 2 : ℝ))
    (hb' : (if top then 3 / 2 else 1 / 2 : ℝ) < b) (hb : b ≤ (if top then 2 else 1)) :
    ring.IsWordIn 0 ring.width a b [] [⟨[], if top then .cap false else .cup true, []⟩] := by
  obtain ⟨zs, ws, hp, hmem, hf, hw, hreg⟩ := window_ring top
  have hz : ∀ z ∈ zs, z = (if top then 3 / 2 else 1 / 2 : ℝ) := by
    intro z hz
    have hkey : ∀ (g : Autonomous.WordCat.Gen TangleB.RibbonCat.sig) (q : ℝ × ℝ),
        ring.IsNode q g → q.2 = 1 / 2 ∨ q.2 = 3 / 2 := by
      intro g q hq
      have hjet : ∀ j ∈ ring.jets, j.2.2.2 = 0 → j.1.2.2 = 1 / 2 ∨ j.1.2.2 = 3 / 2 := by
        intro j hj h0
        obtain ⟨θ, rfl⟩ := jet_ring hj
        simp only [mul_eq_zero, Real.pi_ne_zero, false_or] at h0
        have hsq : Real.sin θ ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
        rcases sq_eq_one_iff.1 hsq with h | h <;> simp only [h] <;> norm_num
      cases g with
      | box g =>
        obtain ⟨j, hj, j', hj', -, -, hne, -⟩ := hq
        obtain ⟨θ, rfl⟩ := jet_ring hj
        obtain ⟨φ, rfl⟩ := jet_ring hj'
        exact absurd rfl hne
      | cup g | cap g =>
        obtain ⟨κ, t, -, hpt, h0, -⟩ := hq
        rcases κ with i | c
        · exact i.elim0
        rw [← hpt]
        exact hjet (ring.circle c t, deriv (ring.circle c) t) (Or.inr ⟨c, t, rfl⟩) h0
    obtain ⟨n, hn, hget⟩ := List.getElem_of_mem hz
    obtain ⟨hlen, hall⟩ := List.forall₂_iff_get.1 hf
    have hitem := hall n hn (hlen ▸ hn)
    simp only [List.get_eq_getElem, hget] at hitem
    rcases hitem with ⟨-, s, ⟨-, x, -, -, hnode, -⟩, -⟩ | ⟨m, hm, -⟩
    · have h1 := hmem z hz
      rcases hkey _ _ hnode with h | h <;> simp only at h <;> cases top <;>
        simp only [Bool.false_eq_true, if_false, if_true] at h1 ⊢ <;> linarith [h1.1, h1.2]
    · exact absurd hm List.not_mem_nil
  refine ⟨zs, ws, hp, fun z h => ⟨(hz z h).symm ▸ ha', (hz z h).symm ▸ hb'⟩, hf, hw,
    fun z h hn => hreg z ⟨ha.trans h.1, h.2.trans hb⟩ hn⟩

open Kontsevich.ParenthesizedDiagramSanity (ring middle_ring middle_left carrier_ring jet_ring
  regular_ring) in
/-- **The round circle has the circle as its picture**: a maximum above a minimum. -/
theorem draws_circle : QTangleExamples.circle.Draws (Equiv.emptySum (Fin 0) (Fin 1)).symm ring := by
  have hempty : ∀ a b : ℝ, (b < 1 / 2 ∨ 3 / 2 < a) → ring.IsWordIn 0 ring.width a b [] [] := by
    intro a b hab
    refine ⟨[], [], List.Pairwise.nil, by simp, List.Forall₂.nil, rfl, fun z hz _ =>
      ⟨regular_ring ?_ ?_, by simp⟩⟩ <;>
    rcases hab with h | h <;> intro e <;> linarith [hz.1, hz.2]
  have houter : ∀ z : ℝ, (z < 1 / 2 ∨ 3 / 2 < z) → ring.IsLevelWord 0 ring.width z [] := by
    intro z hz
    refine ⟨ring.isClearLevel_zero_width _, [], fun q => ⟨fun h => absurd h List.not_mem_nil,
      fun h => ?_⟩, List.Pairwise.nil, fun _ h => absurd h List.not_mem_nil, rfl⟩
    obtain ⟨θ, rfl⟩ := jet_ring h.1
    have hq := h.2.1
    simp only at hq
    rcases hz with hz | hz <;> linarith [Real.sin_le_one θ, Real.neg_one_le_sin θ]
  refine ⟨by decide, fun j => 7 / 4 - 3 / 4 * j,
    fun j _ => by show (7 / 4 : ℝ) - 3 / 4 * ((j + 1 : ℕ) : ℝ) < _; push_cast; linarith,
    show (0 : ℝ) < 7 / 4 - 3 / 4 * ((2 : ℕ) : ℝ) by norm_num,
    show (7 / 4 : ℝ) - 3 / 4 * ((0 : ℕ) : ℝ) < 2 by norm_num,
    hempty _ _ (Or.inr (by norm_num)), hempty _ _ (Or.inl (show (7 / 4 : ℝ) - 3 / 4 * ((2 : ℕ) : ℝ) < _ by norm_num)), fun j => ?_,
    fun j => ⟨?_, fun x i hi => ?_⟩⟩
  · have h1 := window_sub true (a := 1) (b := 7 / 4) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    have h0 := window_sub false (a := 1 / 4) (b := 1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    fin_cases j
    · norm_num at h1 ⊢
      exact h1
    · norm_num at h0 ⊢
      exact h0
  · fin_cases j
    · norm_num
      exact houter _ (Or.inr (by norm_num))
    · norm_num
      exact middle_ring
    · norm_num
      exact houter _ (Or.inl (by norm_num))
  · have hwalk : ∀ x : Fin 1, ∀ p ∈ QTangleExamples.circle.walk x, p = (1, 0) ∨ p = (1, 1) := by
      decide
    obtain rfl : x = 0 := Subsingleton.elim x 0
    have hcomp : ∀ t, ring.comp ((Equiv.emptySum (Fin 0) (Fin 1)).symm 0) t = ring.circle 0 t :=
      fun _ => rfl
    rcases hwalk 0 _ hi with h | h
    · obtain ⟨hj, rfl⟩ := Prod.ext_iff.1 h
      obtain ⟨t, ht⟩ := middle_left.1
      refine ⟨t, trivial, ?_, ?_⟩
      · rw [hcomp, ht]; simp only at hj; rw [hj]; norm_num
      · rw [hcomp, ht]
        refine (congrArg Set.ncard (eq_empty_of_forall_notMem fun q hq => ?_)).trans
          (Set.ncard_empty _)
        obtain ⟨θ, rfl⟩ := carrier_ring hq.1
        have := Real.neg_one_le_cos θ
        linarith [show 1 + 1 / 2 * Real.cos θ < 1 / 2 from hq.2.2]
    · obtain ⟨hj, rfl⟩ := Prod.ext_iff.1 h
      obtain ⟨t, ht⟩ := middle_left.2
      refine ⟨t, trivial, ?_, ?_⟩
      · rw [hcomp, ht]; simp only at hj; rw [hj]; norm_num
      · rw [hcomp, ht]
        simp only at hj
        rw [hj, Set.ncard_eq_one]
        refine ⟨(1 / 2, 0, 1), Set.eq_singleton_iff_unique_mem.2 ⟨?_, fun q hq => ?_⟩⟩
        · exact ⟨Or.inr (mem_iUnion.2 ⟨0, middle_left.1⟩), by norm_num, by norm_num⟩
        · obtain ⟨θ, rfl⟩ := carrier_ring hq.1
          have hz := hq.2.1
          have hl := hq.2.2
          norm_num at hz hl ⊢
          rcases Real.sin_eq_zero_iff_cos_eq.1 (by linarith) with h | h
          · linarith
          · rw [h]; constructor <;> linarith

/-- Some tangle has the round circle as its picture. -/
theorem exists_draws_circle :
    ∃ T : TangleB 0 1, QTangleExamples.circle.Draws (Equiv.emptySum (Fin 0) (Fin 1)).symm T :=
  ⟨_, draws_circle⟩

/-- The round circle as a q-tangle diagram has the levels and the walk of the round circle as a
parenthesised diagram, and the same tangle has both as its picture. -/
theorem draws_circle_parenthesized :
    QTangleExamples.circle.levels = Kontsevich.ParenthesizedDiagramSanity.circle.slices ∧
      QTangleExamples.circle.walk = Kontsevich.ParenthesizedDiagramSanity.circle.walk ∧
      QTangleExamples.circle.Draws (Equiv.emptySum (Fin 0) (Fin 1)).symm
        Kontsevich.ParenthesizedDiagramSanity.ring ∧
      Kontsevich.ParenthesizedDiagramSanity.circle.Draws Kontsevich.ParenthesizedDiagramSanity.ring :=
  ⟨rfl, rfl, draws_circle, Kontsevich.ParenthesizedDiagramSanity.draws_circle⟩

open Kontsevich.ParenthesizedDiagramSanity (ring) in
/-- **The round circle in the plane, with blackboard framing, is presented by its diagram.** -/
theorem presents_circle :
    QTangleExamples.circle.Presents (Equiv.emptySum (Fin 0) (Fin 1)).symm
      (FramedTangleB.twistedRing 0) := by
  refine ⟨_, _, FramedTangleB.twistedRing_zero_isBlackboard, draws_circle,
    FramedTangleB.IsRescaling.refl _, fun _ => FramedTangleB.twistedRing 0,
    FramedTangleB.isSmoothFamily_const _, ?_, ?_⟩ <;>
  exact ⟨fun i => i.elim0, fun _ t => t,
    ⟨rfl, rfl, fun i => i.elim0, fun _ => ⟨TangleB.isIncrDiffeo_id, fun _ => rfl, fun _ => rfl⟩⟩,
    fun i => i.elim0, fun _ _ => rfl⟩

/-- It is the identity of `FramedTangleB.IsReparam` on the names. -/
theorem isReparam_of_isNumberedReparam {a c : ℕ} {T T' : FramedTangleB a c}
    (h : IsNumberedReparam T T') : T.IsReparam T' := by
  obtain ⟨φ, ψ, h⟩ := h
  exact ⟨1, 1, φ, ψ, h.1, h.2.1, h.2.2⟩

/-- **Every framed tangle is presented by a diagram**, with any bracketings of the signs of its
ends as boundary words and any names of its components. -/
theorem exists_presents_framedTangle {X : Type} {a c : ℕ} (e : X ≃ Fin a ⊕ Fin c)
    (S : FramedTangleB a c) (t b : NonAssocWord Bool) (ht : boundarySigns t = S.topWord)
    (hb : boundarySigns b = S.botWord) :
    ∃ D : QTangleDecomposition X, D.Presents e S ∧ D.top = t ∧ D.bottom = b :=
  QTangleDecomposition.exists_presents e S t b ht hb

/-- What a diagram presents has as many closed curves as the diagram has closed components. -/
theorem card_closed_of_presents {X : Type} {a c : ℕ} {D : QTangleDecomposition X}
    {e : X ≃ Fin a ⊕ Fin c} {L : FramedTangleB a c} (h : D.Presents e L) :
    Nat.card {x // D.closed x = true} = c := by
  obtain ⟨_, _, -, ⟨hc, -⟩, -⟩ := h
  rw [Nat.card_congr ((e.subtypeEquiv fun x => by rw [hc]).trans Equiv.sumIsRight),
    Nat.card_fin]

/-- **A diagram defines one class of isotopic framed tangles:** any two framed tangles that it
presents, whatever the names of their components, are isotopic as framed tangles, and so have one
class. -/
theorem presents_same_class {X : Type} {a c : ℕ} {D : QTangleDecomposition X} {e e' : X ≃ Fin a ⊕ Fin c}
    {L L' : FramedTangleB a c} (h : D.Presents e L) (h' : D.Presents e' L') :
    L.FreeEndIsotopic L' ∧
      ∃ (v w : List Bool) (C : TangleB.FramedHom v w), C.IsClassOf L ∧ C.IsClassOf L' := by
  refine ⟨?_, _, _, _, h.isClassOf_slabWord, h'.isClassOf_slabWord⟩
  obtain ⟨h1, e1⟩ := h.isClassOf_slabWord
  obtain ⟨h2, e2⟩ := h'.isClassOf_slabWord
  exact (TangleB.FramedHom.mk_eq_mk_iff h1 h2).mp (e1.symm.trans e2)

/-- **A crossing is not presented by the crossing of the other type**, under any names: the two
crossings are not isotopic. -/
theorem not_presents_mirror_crossing (pos : Bool) (e : Fin 2 ≃ Fin 2 ⊕ Fin 0) :
    ¬ (crossingDown (!pos)).Presents e (FramedTangleB.crossing pos false false) := fun h => by
  have key := (TangleB.crossing_eq_of_freeEndIsotopic
    (presents_same_class h (presents_crossing (!pos))).1.toTangleB).1
  cases pos <;> cases key

/-- **The names of the closed components count**: a diagram of two circles presents a framed link,
but not with the names of the circles exchanged. -/
theorem not_presents_circles_exchanged {X : Type} (e : X ≃ Fin 0 ⊕ Fin 2) :
    ∃ (D : QTangleDecomposition X) (L : FramedTangleB 0 2), D.Presents e L ∧
      ¬ D.Presents (e.trans (Equiv.sumCongr (Equiv.refl _) (Equiv.swap 0 1))) L :=
  QTangleDecomposition.exists_not_presents_exchanged e

end FiniteTypeFoundations.PresentsSanity

end
