/-
Maps of the torus into spaces with trivial second homotopy.
-/
import Canon.Lemmas.Topology.PathSquare
import Canon.Other.Proofs.Lemmas.Topology.SphereFilling
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Maps of the torus into spaces with trivial second homotopy

Two maps of the torus into a space with trivial second homotopy groups are freely homotopic as
soon as their restrictions to the two axes correspond under one path between the images of the
unit: the squares over the axes and the two maps give a map of the boundary of a cube, which
extends to the cube.  A pair of loops at the unit of a topological group is the pair of axes of
some map of the torus.

## Main results

* `ContinuousMap.homotopic_of_torus`
* `ContinuousMap.exists_torus_of_loops`
-/

open Set Topology
open scoped unitInterval Real Topology.Homotopy

noncomputable section

namespace Circle

/-- The circle as the unit interval with its ends glued: one full turn. -/
def turn : C(I, Circle) :=
  ⟨fun t => exp (2 * π * t), by fun_prop⟩

/-- A full turn starts and ends at one. -/
theorem turn_eq_one {t : I} (h : t = 0 ∨ t = 1) : turn t = 1 := by
  rcases h with rfl | rfl <;> simp [turn]

/-- A full turn passes every point. -/
theorem surjective_turn : Function.Surjective turn := fun z => by
  obtain ⟨r, rfl⟩ := exp_surjective z
  have hπ : (0 : ℝ) < 2 * π := by positivity
  refine ⟨⟨Int.fract (r / (2 * π)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
  refine exp_eq_exp.2 ⟨-⌊r / (2 * π)⌋, ?_⟩
  show 2 * π * Int.fract (r / (2 * π)) = _
  rw [← Int.self_sub_floor]
  push_cast
  field_simp
  ring

/-- A full turn identifies the two ends only. -/
theorem eq_or_of_turn_eq {s t : I} (h : turn s = turn t) :
    s = t ∨ (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1) := by
  obtain ⟨m, hm⟩ := exp_eq_exp.1 h
  have hst : (s : ℝ) = t + m := by
    have hπ : (0 : ℝ) < 2 * π := by positivity
    exact mul_left_cancel₀ hπ.ne' (by linarith)
  have hs := s.2
  have ht := t.2
  simp only [mem_Icc] at hs ht
  have h1 : m ≤ 1 := by exact_mod_cast (show (m : ℝ) ≤ 1 by linarith)
  have h2 : -1 ≤ m := by exact_mod_cast (show ((-1 : ℤ) : ℝ) ≤ m by push_cast; linarith)
  obtain rfl | rfl | rfl : m = -1 ∨ m = 0 ∨ m = 1 := by omega
  · push_cast at hst
    exact .inr ⟨.inl (Subtype.ext (by simp only [Icc.coe_zero]; linarith)),
      .inr (Subtype.ext (by simp only [Icc.coe_one]; linarith))⟩
  · exact .inl (Subtype.ext (by simpa using hst))
  · push_cast at hst
    exact .inr ⟨.inr (Subtype.ext (by simp only [Icc.coe_one]; linarith)),
      .inl (Subtype.ext (by simp only [Icc.coe_zero]; linarith))⟩

/-- A full turn is a quotient map. -/
theorem isQuotientMap_turn : IsQuotientMap turn :=
  turn.continuous.isClosedMap.isQuotientMap turn.continuous surjective_turn

/-- The first axis of the torus as a loop. -/
def firstAxis : Path ((1, 1) : Circle × Circle) (1, 1) where
  toFun t := (turn t, 1)
  continuous_toFun := by fun_prop
  source' := Prod.ext (turn_eq_one (.inl rfl)) rfl
  target' := Prod.ext (turn_eq_one (.inr rfl)) rfl

/-- The second axis of the torus as a loop. -/
def secondAxis : Path ((1, 1) : Circle × Circle) (1, 1) where
  toFun t := (1, turn t)
  continuous_toFun := by fun_prop
  source' := Prod.ext rfl (turn_eq_one (.inl rfl))
  target' := Prod.ext rfl (turn_eq_one (.inr rfl))

end Circle

namespace ContinuousMap

open Circle (turn turn_eq_one eq_or_of_turn_eq)

variable {X : Type*} [TopologicalSpace X]

/-- A loop is read off a map of the circle. -/
theorem exists_circle_of_loop {x : X} (p : Path x x) :
    ∃ c : C(Circle, X), ∀ t, c (turn t) = p t := by
  have hp : Function.FactorsThrough p turn := fun s t h => by
    rcases eq_or_of_turn_eq h with rfl | ⟨hs | hs, ht | ht⟩ <;> first | rfl | simp [hs, ht]
  exact ⟨Circle.isQuotientMap_turn.lift p.toContinuousMap hp, fun t =>
    DFunLike.congr_fun (Circle.isQuotientMap_turn.lift_comp p.toContinuousMap hp) t⟩

/-- Two loops at the unit of a topological group are the axes of a map of the torus. -/
theorem exists_torus_of_loops {G : Type*} [TopologicalSpace G] [MulOneClass G] [ContinuousMul G]
    (p q : Path (1 : G) 1) :
    ∃ g : C(Circle × Circle, G), g (1, 1) = 1 ∧ (∀ t, g (Circle.firstAxis t) = p t) ∧
      ∀ t, g (Circle.secondAxis t) = q t := by
  obtain ⟨c, hc⟩ := exists_circle_of_loop p
  obtain ⟨d, hd⟩ := exists_circle_of_loop q
  have h1 : c 1 = 1 := by rw [← turn_eq_one (Or.inl rfl), hc, p.source]
  have h2 : d 1 = 1 := by rw [← turn_eq_one (Or.inl rfl), hd, q.source]
  refine ⟨⟨fun z => c z.1 * d z.2, by fun_prop⟩, ?_, fun t => ?_, fun t => ?_⟩
  · simp [h1, h2]
  · simp [Circle.firstAxis, hc, h2]
  · simp [Circle.secondAxis, hd, h1]

/-- In a space with trivial second homotopy groups a map of the boundary of the cube extends to
the cube. -/
theorem exists_extend_cube_three (hπ : ∀ x : X, Subsingleton (HomotopyGroup (Fin 2) X x))
    (F : C(Cube.boundary (Fin 3), X)) :
    ∃ G : C(I^(Fin 3), X), ∀ y : Cube.boundary (Fin 3), G y = F y := by
  let K : Set (Fin 3 → ℝ) := univ.pi fun _ => Icc 0 1
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hint : interior K = univ.pi fun _ => Ioo 0 1 := by
    rw [interior_pi_set finite_univ]
    simp only [interior_Icc]
  have hfr : ∀ y : K, (y : Fin 3 → ℝ) ∈ frontier K →
      (fun i => (⟨y.1 i, y.2 i (mem_univ i)⟩ : I)) ∈ Cube.boundary (Fin 3) := fun y hy => by
    rw [hK.isClosed.frontier_eq, hint, mem_sdiff] at hy
    simp only [mem_univ_pi, mem_Ioo, not_forall, not_and_or, not_lt] at hy
    obtain ⟨i, hi | hi⟩ := hy.2
    · exact ⟨i, .inl (Subtype.ext (le_antisymm hi (y.2 i (mem_univ i)).1))⟩
    · exact ⟨i, .inr (Subtype.ext (le_antisymm (y.2 i (mem_univ i)).2 hi))⟩
  have hfr' : ∀ y ∈ Cube.boundary (Fin 3), (fun i => (y i : ℝ)) ∈ frontier K := fun y hy => by
    rw [hK.isClosed.frontier_eq, hint, mem_sdiff]
    refine ⟨fun i _ => (y i).2, fun h => ?_⟩
    obtain ⟨i, hi | hi⟩ := hy <;> simpa [hi] using h i (mem_univ i)
  let f : C(frontier K, X) :=
    F.comp ⟨fun y => ⟨_, hfr ⟨y.1, hK.isClosed.frontier_subset y.2⟩ y.2⟩, by
      refine Continuous.subtype_mk (continuous_pi fun i => Continuous.subtype_mk ?_ _) _
      exact (continuous_apply i).comp continuous_subtype_val⟩
  let c : frontier K := ⟨_, hfr' (fun _ => 0) ⟨0, .inl rfl⟩⟩
  obtain ⟨G, hG⟩ := Canon.exists_extension_of_convex (n := 2) (by simp)
    (convex_pi fun _ _ => convex_Icc 0 1) hK
    (hint ▸ univ_pi_nonempty_iff.2 fun _ => nonempty_Ioo.2 zero_lt_one) (hπ (f c)) f ⟨c, rfl⟩
  refine ⟨G.comp ⟨fun y => ⟨fun i => y i, fun i _ => (y i).2⟩, by fun_prop⟩, fun y => ?_⟩
  exact hG ⟨fun i => ((y : I^(Fin 3)) i : ℝ), fun i _ => (y.1 i).2⟩ (hfr' _ y.2)

/-- In a space with trivial second homotopy groups two maps of the torus are homotopic when both
axes correspond under one path between the images of the unit. -/
theorem homotopic_of_torus (hπ : ∀ x : X, Subsingleton (HomotopyGroup (Fin 2) X x))
    {f g : C(Circle × Circle, X)} (η : Path (f (1, 1)) (g (1, 1)))
    (ha : ((Circle.firstAxis.map f.continuous).trans η).Homotopic
      (η.trans (Circle.firstAxis.map g.continuous)))
    (hb : ((Circle.secondAxis.map f.continuous).trans η).Homotopic
      (η.trans (Circle.secondAxis.map g.continuous))) :
    f.Homotopic g := by
  classical
  obtain ⟨A, hA₀, hA₁, hAl, hAr⟩ := Path.Homotopic.exists_square ha
  obtain ⟨B, hB₀, hB₁, hBl, hBr⟩ := Path.Homotopic.exists_square hb
  -- the faces: two maps at the ends of the time, and the squares over the axes
  let F : (I^(Fin 3)) → X := fun y =>
    if y 2 = 0 then f (turn (y 0), turn (y 1)) else
    if y 2 = 1 then g (turn (y 0), turn (y 1)) else
    if y 1 = 0 ∨ y 1 = 1 then A (y 0, y 2) else B (y 1, y 2)
  have hF₁ : ∀ y : I^(Fin 3), y 1 = 0 ∨ y 1 = 1 → F y = A (y 0, y 2) := fun y hy => by
    by_cases h0 : y 2 = 0
    · simp only [F, if_pos h0]
      rw [h0, hA₀, turn_eq_one hy]
      rfl
    · by_cases h1 : y 2 = 1
      · simp only [F, if_neg h0, if_pos h1]
        rw [h1, hA₁, turn_eq_one hy]
        rfl
      · simp [F, h0, h1, hy]
  have hF₀ : ∀ y : I^(Fin 3), y 0 = 0 ∨ y 0 = 1 → F y = B (y 1, y 2) := fun y hy => by
    by_cases h0 : y 2 = 0
    · simp only [F, if_pos h0]
      rw [h0, hB₀, turn_eq_one hy]
      rfl
    · by_cases h1 : y 2 = 1
      · simp only [F, if_neg h0, if_pos h1]
        rw [h1, hB₁, turn_eq_one hy]
        rfl
      · by_cases h : y 1 = 0 ∨ y 1 = 1
        · rw [hF₁ y h]
          rcases hy with hy | hy <;> rcases h with h | h <;>
            rw [hy, h] <;> simp only [hAl, hAr, hBl, hBr]
        · simp [F, h0, h1, h]
  have hcl : ∀ (i : Fin 3) (c : I), IsClosed {y : I^(Fin 3) | y i = c} := fun i c =>
    isClosed_eq (continuous_apply i) continuous_const
  have hc₁ : ContinuousOn F {y | y 1 = 0 ∨ y 1 = 1} :=
    (Continuous.continuousOn (by fun_prop : Continuous fun y : I^(Fin 3) => A (y 0, y 2))).congr
      hF₁
  have hc₀ : ContinuousOn F {y | y 0 = 0 ∨ y 0 = 1} :=
    (Continuous.continuousOn (by fun_prop : Continuous fun y : I^(Fin 3) => B (y 1, y 2))).congr
      hF₀
  have hc₂ : ContinuousOn F ({y | y 2 = 0} ∪ {y | y 2 = 1}) := by
    refine ContinuousOn.union_of_isClosed ?_ ?_ (hcl 2 0) (hcl 2 1)
    · refine (Continuous.continuousOn (by fun_prop :
        Continuous fun y : I^(Fin 3) => f (turn (y 0), turn (y 1)))).congr fun y hy => ?_
      simp only [F, if_pos (show y 2 = 0 from hy)]
    · refine (Continuous.continuousOn (by fun_prop :
        Continuous fun y : I^(Fin 3) => g (turn (y 0), turn (y 1)))).congr fun y hy => ?_
      simp [F, show y 2 = 1 from hy]
  have hc : ContinuousOn F (Cube.boundary (Fin 3)) := by
    refine ((hc₀.union_of_isClosed hc₁ ?_ ?_).union_of_isClosed hc₂ ?_ ?_).mono ?_
    iterate 2 exact (hcl _ 0).union (hcl _ 1)
    · exact ((hcl 0 0).union (hcl 0 1)).union ((hcl 1 0).union (hcl 1 1))
    · exact (hcl 2 0).union (hcl 2 1)
    · rintro y ⟨i, hi⟩
      fin_cases i
      exacts [.inl (.inl hi), .inl (.inr hi), .inr hi]
  obtain ⟨G, hG⟩ := exists_extend_cube_three hπ ⟨fun y => F y, hc.domRestrict⟩
  have hG' : ∀ y : I^(Fin 3), (∃ i, y i = 0 ∨ y i = 1) → G y = F y := fun y hy => hG ⟨y, hy⟩
  -- the cube covers the time times the torus
  let q : C(I × I × I, I × Circle × Circle) :=
    ⟨fun p => (p.1, turn p.2.1, turn p.2.2), by fun_prop⟩
  have hq : IsQuotientMap q := q.continuous.isClosedMap.isQuotientMap q.continuous fun p => by
    obtain ⟨s, hs⟩ := Circle.surjective_turn p.2.1
    obtain ⟨t, ht⟩ := Circle.surjective_turn p.2.2
    exact ⟨(p.1, s, t), Prod.ext rfl (Prod.ext hs ht)⟩
  let K : C(I × I × I, X) := G.comp ⟨fun p => ![p.2.1, p.2.2, p.1], by fun_prop⟩
  have hK : Function.FactorsThrough K q := by
    rintro ⟨v, u, w⟩ ⟨v', u', w'⟩ h
    simp only [q, ContinuousMap.coe_mk, Prod.mk.injEq] at h
    obtain ⟨rfl, hu, hw⟩ := h
    show G ![u, w, v] = G ![u', w', v]
    have key₁ : ∀ a b : I, b = 0 ∨ b = 1 → G ![a, b, v] = A (a, v) := fun a b hb => by
      rw [hG' _ ⟨1, hb⟩, hF₁ _ hb]
      rfl
    have key₀ : ∀ a b : I, a = 0 ∨ a = 1 → G ![a, b, v] = B (b, v) := fun a b ha' => by
      rw [hG' _ ⟨0, ha'⟩, hF₀ _ ha']
      rfl
    rcases eq_or_of_turn_eq hu with rfl | ⟨hu₁, hu₂⟩
    · rcases eq_or_of_turn_eq hw with rfl | ⟨hw₁, hw₂⟩
      · rfl
      · rw [key₁ _ _ hw₁, key₁ _ _ hw₂]
    · rw [key₀ _ _ hu₁, key₀ _ _ hu₂]
      rcases eq_or_of_turn_eq hw with rfl | ⟨hw₁ | hw₁, hw₂ | hw₂⟩ <;>
        first | rfl | (rw [hw₁, hw₂]) <;> simp only [hBl, hBr]
  have hH : ∀ p, hq.lift K hK (q p) = K p := fun p =>
    DFunLike.congr_fun (hq.lift_comp K hK) p
  refine ⟨⟨hq.lift K hK, fun z => ?_, fun z => ?_⟩⟩
  · obtain ⟨s, hs⟩ := Circle.surjective_turn z.1
    obtain ⟨t, ht⟩ := Circle.surjective_turn z.2
    change hq.lift K hK ((0 : I), z) = _
    rw [show ((0 : I), z) = q (0, s, t) from Prod.ext rfl (Prod.ext hs.symm ht.symm), hH]
    show G ![s, t, 0] = f z
    rw [hG' _ ⟨2, .inl rfl⟩]
    simp [F, hs, ht]
  · obtain ⟨s, hs⟩ := Circle.surjective_turn z.1
    obtain ⟨t, ht⟩ := Circle.surjective_turn z.2
    change hq.lift K hK ((1 : I), z) = _
    rw [show ((1 : I), z) = q (1, s, t) from Prod.ext rfl (Prod.ext hs.symm ht.symm), hH]
    show G ![s, t, 1] = g z
    rw [hG' _ ⟨2, .inr rfl⟩]
    simp [F, hs, ht]

end ContinuousMap

end
