import Canon.AlgebraicGeometry.GromovWitten.ToricThreefold
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Canon.Lemmas.ComplementaryLemmas.SimplicialFan

/-!
# Examples and tests for smooth toric Calabi-Yau threefolds

The triangles of a threefold form a complex: two of them meet in the face spanned by their common
vertices. Where they cover the convex hull of their vertices, as for the affine space, the conifold
and local `ℙ²`, they triangulate it and use every lattice point of it. They need not cover it: the
total space of `O(1) ⊕ O(-3)` over the line is a threefold with two triangles and a reflex corner.
The same rays can carry several threefolds, as the conifold and its flop do.

The cones over the faces of the triangles are those of a fan, and the ray generators of a maximal
cone are a basis of the lattice, so the threefold is smooth. An interior side is determined by its
end points, in their order.

The second homology has rank three less than the number of rays. The classes of the invariant curves
generate the non-negative multiples of the line in local `ℙ²`, and the classes `a A + b B` with
`a, b ≥ 0` in local `ℙ¹ × ℙ¹`.
-/

namespace GromovWitten.ToricThreefoldSanity

open ToricTriangulation

/-- Triangles with distinct vertex sets as finite sets have distinct vertex sets. -/
theorem triangle_injective {n : ℕ} (v : Fin n → Fin 3 → ℤ × ℤ)
    (hv : ∀ σ τ, Finset.univ.image (v σ) = Finset.univ.image (v τ) → σ = τ) :
    ∀ σ τ, Set.range (v σ) = Set.range (v τ) → σ = τ := fun σ τ h =>
  hv σ τ (Finset.coe_injective (by simpa using h))

/-- The resolved conifold: the unit square cut along the diagonal from `(1, 0)` to `(0, 1)`. -/
def conifold : ToricTriangulation where
  numTriangles := 2
  numTriangles_pos := by decide
  vertex := ![![(0, 0), (1, 0), (0, 1)], ![(1, 1), (0, 1), (1, 0)]]
  det_eq_one := by decide
  range_injective σ τ h :=
    triangle_injective _ (by decide) σ τ h
  exists_height := ⟨fun p => if p = (0, 0) ∨ p = (1, 1) then 1 else 0, fun σ => by
    fin_cases σ
    · exact ⟨-1, -1, 1, by decide, by simp [Fin.forall_fin_succ]⟩
    · exact ⟨1, 1, -1, by decide, by simp [Fin.forall_fin_succ]⟩⟩

/-- Local `ℙ²`: three triangles about an interior point. -/
def localPlane : ToricTriangulation where
  numTriangles := 3
  numTriangles_pos := by decide
  vertex := ![![(0, 0), (1, 0), (0, 1)], ![(0, 0), (0, 1), (-1, -1)],
    ![(0, 0), (-1, -1), (1, 0)]]
  det_eq_one := by decide
  range_injective σ τ h :=
    triangle_injective _ (by decide) σ τ h
  exists_height := ⟨fun p => if p = (0, 0) then 0 else 1, fun σ => by
    fin_cases σ
    · exact ⟨1, 1, 0, by decide, by simp [Fin.forall_fin_succ]⟩
    · exact ⟨-2, 1, 0, by decide, by simp [Fin.forall_fin_succ]⟩
    · exact ⟨1, -2, 0, by decide, by simp [Fin.forall_fin_succ]⟩⟩

/-- The flop of the resolved conifold: the unit square cut along the other diagonal. -/
def flop : ToricTriangulation where
  numTriangles := 2
  numTriangles_pos := by decide
  vertex := ![![(0, 0), (1, 0), (1, 1)], ![(0, 0), (1, 1), (0, 1)]]
  det_eq_one := by decide
  range_injective σ τ h :=
    triangle_injective _ (by decide) σ τ h
  exists_height := ⟨fun p => if p = (1, 0) ∨ p = (0, 1) then 1 else 0, fun σ => by
    fin_cases σ
    · exact ⟨1, -1, 0, by decide, by simp [Fin.forall_fin_succ]⟩
    · exact ⟨-1, 1, 0, by decide, by simp [Fin.forall_fin_succ]⟩⟩

/-- The same points can carry several threefolds: the conifold and its flop have the same rays and
no maximal cone in common. -/
theorem conifold_flop :
    (⋃ σ, Set.range (conifold.vertex σ)) = ⋃ σ, Set.range (flop.vertex σ) ∧
      ∀ σ τ, Set.range (conifold.vertex σ) ≠ Set.range (flop.vertex τ) := by
  have h : (Finset.univ.biUnion fun σ => Finset.univ.image (conifold.vertex σ)) =
      Finset.univ.biUnion fun σ => Finset.univ.image (flop.vertex σ) := by decide
  have h' : ∀ σ τ, Finset.univ.image (conifold.vertex σ) ≠ Finset.univ.image (flop.vertex τ) := by
    decide
  exact ⟨by simpa using congrArg (fun s : Finset (ℤ × ℤ) => (s : Set (ℤ × ℤ))) h,
    fun σ τ e => h' σ τ (Finset.coe_injective (by simpa using e))⟩

/-- The curve of the conifold, from the first triangle to the second. -/
def conifoldCurve : conifold.InteriorSide :=
  ⟨((⟨0, by decide⟩, 1), (⟨1, by decide⟩, 1)), by unfold Adjacent; decide⟩

/-- A line in the plane of local `ℙ²`. -/
def planeLine : localPlane.InteriorSide :=
  ⟨((⟨0, by decide⟩, 2), (⟨1, by decide⟩, 0)), by unfold Adjacent; decide⟩

theorem conifold_framing : conifoldCurve.framing = 0 ∧ conifoldCurve.normalDegree = (-1, -1) := by
  decide

theorem localPlane_framing :
    planeLine.framing = 2 ∧ planeLine.normalDegree = (1, -3) ∧ planeLine.swap.framing = -2 := by
  decide

/-- The four divisors meet the curve of the conifold in `1, 1, -1, -1` points. -/
theorem conifold_curveClass :
    curveClass conifoldCurve (0, 0) = 1 ∧ curveClass conifoldCurve (1, 1) = 1 ∧
      curveClass conifoldCurve (1, 0) = -1 ∧ curveClass conifoldCurve (0, 1) = -1 := by
  simp [curveClass, conifoldCurve, conifold, InteriorSide.source, InteriorSide.target,
    InteriorSide.start, InteriorSide.finish, InteriorSide.normalDegree, InteriorSide.framing,
    apex, planeDet]

/-- The plane meets a line in `-3` points: the canonical bundle of `ℙ²`. -/
theorem localPlane_curveClass :
    curveClass planeLine (0, 0) = -3 ∧ curveClass planeLine (0, 1) = 1 ∧
      curveClass planeLine (1, 0) = 1 ∧ curveClass planeLine (-1, -1) = 1 := by
  simp [curveClass, planeLine, localPlane, InteriorSide.source, InteriorSide.target,
    InteriorSide.start, InteriorSide.finish, InteriorSide.normalDegree, InteriorSide.framing,
    apex, planeDet]

/-- The determinant is one at every vertex of a triangle. -/
theorem det_rotate (X : ToricTriangulation) (σ : Fin X.numTriangles) (i : Fin 3) :
    planeDet (X.vertex σ (i + 1) - X.vertex σ i) (X.vertex σ (i + 2) - X.vertex σ i) = 1 := by
  have h := X.det_eq_one σ
  fin_cases i <;> simp only [planeDet, Prod.fst_sub, Prod.snd_sub, Fin.isValue] at h ⊢ <;>
    simp <;> linarith

/-- The three vertices of a triangle differ. -/
theorem vertex_injective (X : ToricTriangulation) (σ : Fin X.numTriangles) :
    Function.Injective (X.vertex σ) := by
  intro m m' h
  by_contra hne
  have hd := det_rotate X σ m
  have key : ∀ a b : Fin 3, ¬a = b → b = a + 1 ∨ b = a + 2 := by decide
  have hm := key m m' hne
  rcases hm with rfl | rfl <;> simp [planeDet, ← h] at hd

/-- The two triangles of an interior side differ. -/
theorem source_ne_target (X : ToricTriangulation) (e : X.InteriorSide) :
    e.source.1 ≠ e.target.1 := by
  obtain ⟨⟨⟨σ, i⟩, ⟨τ, j⟩⟩, h1, h2⟩ := e
  intro h
  simp only [InteriorSide.source, InteriorSide.target] at h h1 h2
  subst h
  have key : ∀ a b : Fin 3, a = b + 1 → a + 1 = b → False := by decide
  exact key i j (vertex_injective X σ h1) (vertex_injective X σ h2)

/-- Exchanging source and target negates the framing. -/
theorem framing_swap (X : ToricTriangulation) (e : X.InteriorSide) :
    e.swap.framing = -e.framing := by
  obtain ⟨⟨⟨σ, i⟩, ⟨τ, j⟩⟩, h1, h2⟩ := e
  have hσ := det_rotate X σ i
  have hτ := det_rotate X τ j
  simp only [InteriorSide.framing, InteriorSide.swap, InteriorSide.finish, InteriorSide.start,
    InteriorSide.source, InteriorSide.target, apex, planeDet, Prod.fst_sub, Prod.snd_sub,
    ← h1, ← h2] at hσ hτ h1 h2 ⊢
  ring

/-- The class does not depend on the orientation of the side. -/
theorem curveClass_swap (X : ToricTriangulation) (e : X.InteriorSide) :
    curveClass e.swap = curveClass e := by
  have hn := framing_swap X e
  have h1 : e.swap.start = e.finish := e.2.2.symm
  have h2 : e.swap.finish = e.start := e.2.1.symm
  simp only [curveClass, h1, h2, InteriorSide.normalDegree, hn]
  rw [show e.swap.source = e.target from rfl, show e.swap.target = e.source from rfl, neg_neg]
  rw [add_comm (Finsupp.single (X.apex e.target) 1), add_right_comm]

/-- A curve class is a relation among the ray generators. -/
theorem curveClass_mem_secondHomology (X : ToricTriangulation) (e : X.InteriorSide) :
    curveClass e ∈ X.secondHomology := by
  obtain ⟨⟨⟨σ, i⟩, ⟨τ, j⟩⟩, h1, h2⟩ := e
  refine ⟨fun p hp => ?_, ?_⟩
  · simp [curveClass, InteriorSide.start, InteriorSide.finish, InteriorSide.source,
      InteriorSide.target, apex, hp]
  · have hσ := det_rotate X σ i
    have hτ := det_rotate X τ j
    simp only [curveClass, map_add, Finsupp.linearCombination_single, InteriorSide.start,
      InteriorSide.finish, InteriorSide.source, InteriorSide.target, InteriorSide.normalDegree,
      InteriorSide.framing, apex, planeDet, Prod.fst_sub, Prod.snd_sub] at *
    simp only [← h1, ← h2] at hτ ⊢
    ext <;> simp
    · linear_combination
        ((X.vertex σ i).1 - (X.vertex σ (i + 2)).1) * hτ +
          ((X.vertex σ (i + 1)).1 - (X.vertex τ (j + 2)).1) * hσ
    · linear_combination
        ((X.vertex σ i).2 - (X.vertex σ (i + 2)).2) * hτ +
          ((X.vertex σ (i + 1)).2 - (X.vertex τ (j + 2)).2) * hσ
    · ring

/-- The second homology of the conifold consists of the multiples of the class of its curve. -/
theorem mem_secondHomology_conifold_iff (c : ℤ × ℤ →₀ ℤ) :
    c ∈ conifold.secondHomology ↔ ∃ d : ℤ, c = d • curveClass conifoldCurve := by
  constructor
  · rintro ⟨hs, hr⟩
    refine ⟨c (0, 0), ?_⟩
    have hsupp : ∀ p ∉ ({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (ℤ × ℤ)), c p = 0 := by
      refine fun p hp => hs p fun σ i h => hp ?_
      fin_cases σ <;> fin_cases i <;> simp [conifold] at h <;> subst h <;> simp
    have hsub : c.support ⊆ ({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (ℤ × ℤ)) := fun p hp =>
      Classical.byContradiction fun h => Finsupp.mem_support_iff.1 hp (hsupp p h)
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ hsub _ (by simp)] at hr
    simp [Prod.ext_iff] at hr
    obtain ⟨⟨h1, h2⟩, h3⟩ := hr
    obtain ⟨e1, e2, e3, e4⟩ := conifold_curveClass
    ext p
    rw [Finsupp.smul_apply, smul_eq_mul]
    by_cases hp : p ∈ ({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (ℤ × ℤ))
    · simp at hp
      rcases hp with rfl | rfl | rfl | rfl
      · rw [e1, mul_one]
      · rw [e3]; linarith
      · rw [e4]; linarith
      · rw [e2]; linarith
    · rw [hsupp p hp, (curveClass_mem_secondHomology conifold conifoldCurve).1 p, mul_zero]
      intro σ i h
      apply hp
      fin_cases σ <;> fin_cases i <;> simp [conifold] at h <;> subst h <;> simp
  · rintro ⟨d, rfl⟩
    exact Submodule.smul_mem _ d (curveClass_mem_secondHomology _ _)

/-- The class of the curve is effective and its negative is not. -/
theorem conifold_invariantCurveMonoid :
    curveClass conifoldCurve ∈ conifold.invariantCurveMonoid ∧
      -curveClass conifoldCurve ∉ conifold.invariantCurveMonoid := by
  refine ⟨AddSubmonoid.subset_closure ⟨_, rfl⟩, fun h => ?_⟩
  suffices ∀ c ∈ conifold.invariantCurveMonoid, 0 ≤ c (0, 0) by
    simpa [conifold_curveClass.1] using this _ h
  intro c hc
  induction hc using AddSubmonoid.closure_induction with
  | mem c hc =>
    obtain ⟨⟨⟨⟨σ, i⟩, ⟨τ, j⟩⟩, h⟩, rfl⟩ := hc
    revert h
    fin_cases σ <;> fin_cases i <;> fin_cases τ <;> fin_cases j <;>
      simp [Adjacent, conifold, curveClass, InteriorSide.source, InteriorSide.target,
        InteriorSide.start, InteriorSide.finish, InteriorSide.normalDegree, InteriorSide.framing,
        apex, planeDet]
  | zero => simp
  | add a b _ _ ha hb => simpa using add_nonneg ha hb

/-- A triangle is determined by its three vertices, in any order. -/
theorem eq_of_mem_range (X : ToricTriangulation) {σ τ : Fin X.numTriangles} (j : Fin 3)
    (h0 : X.vertex τ j ∈ Set.range (X.vertex σ)) (h1 : X.vertex τ (j + 1) ∈ Set.range (X.vertex σ))
    (h2 : X.vertex τ (j + 2) ∈ Set.range (X.vertex σ)) : τ = σ := by
  refine X.range_injective (Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.finite_range _))
  · rintro _ ⟨m, rfl⟩
    have key : ∀ a b : Fin 3, b = a ∨ b = a + 1 ∨ b = a + 2 := by decide
    rcases key j m with rfl | rfl | rfl <;> assumption
  · simp [Set.ncard_range_of_injective, vertex_injective X _]

/-- A side of a triangle is a side of at most one other: a compact invariant curve joins two fixed
points. -/
theorem eq_of_adjacent (X : ToricTriangulation) {a b b' : Fin X.numTriangles × Fin 3}
    (h : X.Adjacent a b) (h' : X.Adjacent a b') : b = b' := by
  obtain ⟨τ, j⟩ := b
  obtain ⟨τ', j'⟩ := b'
  have e0 : X.vertex τ' j' = X.vertex τ j := h'.2.symm.trans h.2
  have e1 : X.vertex τ' (j' + 1) = X.vertex τ (j + 1) := h'.1.symm.trans h.1
  suffices τ = τ' by
    subst this
    rw [vertex_injective X τ e0]
  by_contra hne
  obtain ⟨f, hf⟩ := X.exists_height
  obtain ⟨a, b, c, on, off⟩ := hf τ
  obtain ⟨a', b', c', on', off'⟩ := hf τ'
  have d := det_rotate X τ j
  have d' := det_rotate X τ' j'
  have s := off τ' (j' + 2) fun hk => hne (eq_of_mem_range X j' ⟨_, e0.symm⟩ ⟨_, e1.symm⟩ hk).symm
  have s' := off' τ (j + 2) fun hk => hne (eq_of_mem_range X j ⟨_, e0⟩ ⟨_, e1⟩ hk)
  have u := on j
  have v := on (j + 1)
  have u' := on' j'
  have v' := on' (j' + 1)
  rw [← on (j + 2)] at s'
  rw [← on' (j' + 2)] at s
  simp only [planeDet, Prod.fst_sub, Prod.snd_sub, e0, e1] at d d' u' v'
  generalize X.vertex τ j = p at *
  generalize X.vertex τ (j + 1) = q at *
  generalize X.vertex τ (j + 2) = r at *
  generalize X.vertex τ' (j' + 2) = r' at *
  -- the difference of the two affine functions vanishes on the side, so agrees at both apexes
  have key : (a - a') * (r'.1 - r.1) + (b - b') * (r'.2 - r.2) = 0 := by
    linear_combination -((a - a') * (r'.1 - r.1) + (b - b') * (r'.2 - r.2)) * d +
      ((r'.1 - r.1) * (r.2 - p.2) - (r'.2 - r.2) * (r.1 - p.1)) * (v - u - v' + u') +
      ((a - a') * (r.1 - p.1) + (b - b') * (r.2 - p.2)) * (d' - d)
  linarith

/-- Every interior side has positive degree on the divisor of the height function. -/
theorem exists_degree_pos (X : ToricTriangulation) :
    ∃ h : ℤ × ℤ → ℤ, ∀ e : X.InteriorSide,
      0 < Finsupp.linearCombination ℤ h (curveClass e) := by
  obtain ⟨h, hh⟩ := X.exists_height
  refine ⟨h, fun e => ?_⟩
  have hrel := (curveClass_mem_secondHomology X e).2
  have hne := source_ne_target X e
  have hswap := det_rotate X e.target.1 e.target.2
  obtain ⟨⟨⟨σ, i⟩, ⟨τ, j⟩⟩, h1, h2⟩ := e
  simp only [InteriorSide.source, InteriorSide.target] at hne hswap h1 h2
  obtain ⟨a, b, c, hon, hoff⟩ := hh σ
  have hout : X.vertex τ (j + 2) ∉ Set.range (X.vertex σ) := fun hk =>
    hne (eq_of_mem_range X j ⟨_, h2⟩ ⟨_, h1⟩ hk).symm
  have hlt := hoff τ (j + 2) hout
  have e0 := hon i
  have e1 := hon (i + 1)
  have e2 := hon (i + 2)
  simp only [curveClass, map_add, Finsupp.linearCombination_single, InteriorSide.start,
    InteriorSide.finish, InteriorSide.source, InteriorSide.target, apex, Prod.ext_iff, smul_eq_mul,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_zero, Prod.snd_zero]
    at hrel ⊢
  obtain ⟨⟨r1, r2⟩, r3⟩ := hrel
  rw [← e0, ← e1, ← e2]
  nlinarith [congrArg (a * ·) r1, congrArg (b * ·) r2, congrArg (c * ·) r3]

/-- A threefold has a fixed point: the conifold is one, and every one has a triangle. -/
theorem exists_fixedPoint :
    Nonempty ToricTriangulation ∧ ∀ X : ToricTriangulation, 0 < X.numTriangles :=
  ⟨⟨conifold⟩, fun X => X.numTriangles_pos⟩

/-- A lattice triangle of area one is not one of the triangles. -/
theorem vertex_ne_large (X : ToricTriangulation) (σ : Fin X.numTriangles) :
    X.vertex σ ≠ ![(0, 0), (2, 0), (0, 1)] := fun h => by
  simpa [h, planeDet] using X.det_eq_one σ

/-- Two triangles of one threefold do not overlap. -/
theorem not_overlapping (X : ToricTriangulation) (σ τ : Fin X.numTriangles) :
    ¬(X.vertex σ = ![(0, 0), (1, 0), (0, 1)] ∧ X.vertex τ = ![(0, 0), (1, 0), (1, 1)]) := by
  rintro ⟨hσ, hτ⟩
  obtain ⟨h, hh⟩ := X.exists_height
  obtain ⟨a, b, c, on, off⟩ := hh σ
  obtain ⟨a', b', c', on', off'⟩ := hh τ
  have u := on 0; have v := on 1; have w := on 2
  have u' := on' 0; have v' := on' 1; have w' := on' 2
  have s := off τ 2 (by rw [hσ, hτ]; simp)
  have s' := off' σ 2 (by rw [hσ, hτ]; simp)
  simp [hσ, hτ] at u v w u' v' w' s s'
  linarith

/-- Of the triangles with a given segment as a side, only one lies on the left of it. -/
theorem side_injective (X : ToricTriangulation) {a b : Fin X.numTriangles × Fin 3}
    (h : X.vertex a.1 a.2 = X.vertex b.1 b.2)
    (h' : X.vertex a.1 (a.2 + 1) = X.vertex b.1 (b.2 + 1)) : a = b := by
  obtain ⟨σ, i⟩ := a
  obtain ⟨τ, j⟩ := b
  simp only at h h'
  have dσ := det_rotate X σ i
  have dτ := det_rotate X τ j
  have third : ∀ m k : Fin 3, k = m ∨ k = m + 1 ∨ k = m + 2 := by decide
  simp only [planeDet, Prod.fst_sub, Prod.snd_sub, ← h, ← h'] at dσ dτ
  -- a third vertex that is a vertex of the other triangle is its third vertex
  have key : X.vertex σ (i + 2) = X.vertex τ (j + 2) := by
    by_cases hτ : X.vertex τ (j + 2) ∈ Set.range (X.vertex σ)
    · obtain ⟨k, hk⟩ := hτ
      rw [← hk] at dτ
      rcases third i k with rfl | rfl | rfl
      · simp at dτ
      · exact absurd dτ (by rw [mul_comm, sub_self]; decide)
      · exact hk
    by_cases hσ : X.vertex σ (i + 2) ∈ Set.range (X.vertex τ)
    · obtain ⟨k, hk⟩ := hσ
      rw [← hk] at dσ
      rcases third j k with rfl | rfl | rfl
      · rw [← h] at dσ
        simp at dσ
      · rw [← h'] at dσ
        exact absurd dσ (by rw [mul_comm, sub_self]; decide)
      · exact hk.symm
    -- otherwise the two affine functions would differ on the third vertices in both directions
    obtain ⟨f, hf⟩ := X.exists_height
    obtain ⟨u, v, w, on, off⟩ := hf σ
    obtain ⟨u', v', w', on', off'⟩ := hf τ
    have e0 := on i
    have e1 := on (i + 1)
    have e2 := on (i + 2)
    have e0' := on' j
    have e1' := on' (j + 1)
    have e2' := on' (j + 2)
    have l := off τ (j + 2) hτ
    have l' := off' σ (i + 2) hσ
    rw [← h] at e0'
    rw [← h'] at e1'
    exfalso
    generalize X.vertex σ i = p at *
    generalize X.vertex σ (i + 1) = p' at *
    generalize X.vertex σ (i + 2) = r at *
    generalize X.vertex τ (j + 2) = r' at *
    have z1 : r'.1 - r.1 = ((r'.1 - p.1) * (r.2 - p.2) - (r'.2 - p.2) * (r.1 - p.1)) *
        (p'.1 - p.1) := by linear_combination (r.1 - p.1) * dτ - (r'.1 - p.1) * dσ
    have z2 : r'.2 - r.2 = ((r'.1 - p.1) * (r.2 - p.2) - (r'.2 - p.2) * (r.1 - p.1)) *
        (p'.2 - p.2) := by linear_combination (r.2 - p.2) * dτ - (r'.2 - p.2) * dσ
    have z : (u - u') * (r'.1 - r.1) + (v - v') * (r'.2 - r.2) = 0 := by
      rw [z1, z2]
      linear_combination ((r'.1 - p.1) * (r.2 - p.2) - (r'.2 - p.2) * (r.1 - p.1)) *
        (e1 - e0 - e1' + e0')
    linarith
  have hr : Set.range (X.vertex σ) = Set.range (X.vertex τ) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨k, rfl⟩
      rcases third i k with rfl | rfl | rfl
      exacts [⟨_, h.symm⟩, ⟨_, h'.symm⟩, ⟨_, key.symm⟩]
    · rintro _ ⟨k, rfl⟩
      rcases third j k with rfl | rfl | rfl
      exacts [⟨_, h⟩, ⟨_, h'⟩, ⟨_, key⟩]
  obtain rfl := X.range_injective hr
  rw [vertex_injective X σ h]

/-- A compact invariant curve is counted once for either orientation: an interior side is
determined by its first and its second vertex. -/
theorem eq_of_start_eq_of_finish_eq (X : ToricTriangulation) {e e' : X.InteriorSide}
    (h : e.start = e'.start) (h' : e.finish = e'.finish) : e = e' :=
  Subtype.ext (Prod.ext (side_injective X h h')
    (side_injective X (e.2.2.symm.trans (h'.trans e'.2.2)) (e.2.1.symm.trans (h.trans e'.2.1))))

/-- The conifold has one compact curve, in its two orientations: the four outer sides are no
interior sides, and neither are two diagonals paired in one triangle. -/
theorem conifold_interiorSide :
    (∀ e : conifold.InteriorSide, e = conifoldCurve ∨ e = conifoldCurve.swap) ∧
      conifoldCurve ≠ conifoldCurve.swap ∧
      (∀ b, ¬conifold.Adjacent (⟨0, by decide⟩, 0) b) ∧
      ¬conifold.Adjacent (⟨0, by decide⟩, 1) (⟨0, by decide⟩, 1) := by
  have key : ∀ a b : Fin 2 × Fin 3, conifold.Adjacent a b →
      (a = (0, 1) ∧ b = (1, 1)) ∨ (a = (1, 1) ∧ b = (0, 1)) := by
    unfold Adjacent
    decide
  refine ⟨fun ⟨⟨a, b⟩, hab⟩ => (key a b hab).imp (fun h => Subtype.ext (Prod.ext h.1 h.2))
    (fun h => Subtype.ext (Prod.ext h.1 h.2)), fun h => ?_, fun b hb => ?_, fun hb => ?_⟩
  · exact absurd (congrArg (fun e : conifold.InteriorSide => e.1.1.1.val) h) (by decide)
  · have := key ((0 : Fin 2), 0) b hb
    simp at this
  · have := key ((0 : Fin 2), 1) ((0 : Fin 2), 1) hb
    simp at this

/-- Local `ℙ²` has three compact curves: six pairs of sides are interior sides, out of the 81. -/
theorem localPlane_card_interiorSide : Nat.card localPlane.InteriorSide = 6 := by
  have h : ∀ x : (Fin 3 × Fin 3) × Fin 3 × Fin 3,
      x ∈ ({((0, 2), (1, 0)), ((1, 0), (0, 2)), ((1, 2), (2, 0)), ((2, 0), (1, 2)),
        ((2, 2), (0, 0)), ((0, 0), (2, 2))} : Finset ((Fin 3 × Fin 3) × Fin 3 × Fin 3)) ↔
        localPlane.Adjacent x.1 x.2 := by
    unfold Adjacent
    decide +kernel
  exact (Nat.subtype_card _ h).trans rfl

section Triangulation

/-- A lattice point in the rational plane. -/
def ratPoint (p : ℤ × ℤ) : ℚ × ℚ :=
  ((p.1 : ℚ), (p.2 : ℚ))

/-- The filled triangle of a fixed point. -/
def triangleHull (X : ToricTriangulation) (σ : Fin X.numTriangles) : Set (ℚ × ℚ) :=
  convexHull ℚ (ratPoint '' Set.range (X.vertex σ))

/-- The polygon spanned by all ray generators. -/
def pointHull (X : ToricTriangulation) : Set (ℚ × ℚ) :=
  convexHull ℚ (⋃ σ, ratPoint '' Set.range (X.vertex σ))

/-- The triangles cover the polygon, that is the support of the fan is convex. -/
def Covers (X : ToricTriangulation) : Prop :=
  pointHull X ⊆ ⋃ σ, triangleHull X σ

/-- An affine function commutes with convex combinations. -/
theorem affine_sum {ι : Type} [Fintype ι] (a b c : ℚ) (w : ι → ℚ) (z : ι → ℚ × ℚ)
    (hw : ∑ i, w i = 1) :
    a * (∑ i, w i • z i).1 + b * (∑ i, w i • z i).2 + c =
      ∑ i, w i * (a * (z i).1 + b * (z i).2 + c) := by
  simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_mul, hw, one_mul, mul_left_comm]

/-- An upper bound for an affine function on some points holds on their convex hull. -/
theorem affine_le_of_mem {S : Set (ℚ × ℚ)} (a b c : ℚ) {x : ℚ × ℚ} (hx : x ∈ convexHull ℚ S)
    (hS : ∀ z ∈ S, a * z.1 + b * z.2 + c ≤ 0) : a * x.1 + b * x.2 + c ≤ 0 := by
  obtain ⟨ι, _, w, z, hw0, hw1, hz, rfl⟩ := mem_convexHull_iff_exists_fintype.1 hx
  rw [affine_sum a b c w z hw1]
  exact Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hw0 i) (hS _ (hz i))

/-- Two triangles meet exactly in the face spanned by the vertices that they share. -/
theorem triangleHull_inter (X : ToricTriangulation) (σ τ : Fin X.numTriangles) :
    triangleHull X σ ∩ triangleHull X τ =
      convexHull ℚ (ratPoint '' (Set.range (X.vertex σ) ∩ Set.range (X.vertex τ))) := by
  apply Set.Subset.antisymm
  · rintro x ⟨hxσ, hxτ⟩
    obtain ⟨h, hh⟩ := X.exists_height
    obtain ⟨a, b, c, on, off⟩ := hh σ
    obtain ⟨a', b', c', on', off'⟩ := hh τ
    obtain ⟨ι, _, w, z, hw0, hw1, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.1 hxσ
    obtain ⟨κ, _, u, y, hu0, hu1, hy, husum⟩ := mem_convexHull_iff_exists_fintype.1 hxτ
    choose p hp hpz using hz
    choose r hr hry using hy
    -- the difference of the two affine functions, whose sign differs on the two triangles
    let D : ℚ × ℚ → ℚ := fun q => (a - a' : ℚ) * q.1 + (b - b' : ℚ) * q.2 + (c - c' : ℚ)
    have hpos : ∀ i, 0 ≤ D (z i) ∧ (D (z i) = 0 → p i ∈ Set.range (X.vertex τ)) := by
      intro i
      obtain ⟨m, hm⟩ := hp i
      have e1 := on m
      rw [hm] at e1
      have hD : D (z i) = ((h (p i) - (a' * (p i).1 + b' * (p i).2 + c') : ℤ) : ℚ) := by
        simp only [D, ← hpz i, ratPoint, ← e1]
        push_cast
        ring
      by_cases hc : p i ∈ Set.range (X.vertex τ)
      · refine ⟨?_, fun _ => hc⟩
        obtain ⟨j, hj⟩ := hc
        have e2 := on' j
        rw [hj] at e2
        rw [hD, e2]
        simp
      · have e2 := off' σ m (by rw [hm]; exact hc)
        rw [hm] at e2
        have e3 : (0 : ℚ) < D (z i) := by
          rw [hD]
          exact_mod_cast sub_pos.2 e2
        exact ⟨e3.le, fun h0 => absurd h0 e3.ne'⟩
    have hneg : ∀ k, D (y k) ≤ 0 := by
      intro k
      obtain ⟨m, hm⟩ := hr k
      have e1 := on' m
      rw [hm] at e1
      have hD : D (y k) = ((a * (r k).1 + b * (r k).2 + c - h (r k) : ℤ) : ℚ) := by
        simp only [D, ← hry k, ratPoint, ← e1]
        push_cast
        ring
      rw [hD, Int.cast_nonpos, sub_nonpos]
      by_cases hc : r k ∈ Set.range (X.vertex σ)
      · obtain ⟨j, hj⟩ := hc
        rw [← hj, on j]
      · have e2 := off τ m (by rw [hm]; exact hc)
        rw [hm] at e2
        exact e2.le
    have hz0 : ∑ i, w i * D (z i) = 0 := by
      refine le_antisymm ?_ (Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (hpos i).1)
      rw [← affine_sum _ _ _ w z hw1, hsum, ← husum, affine_sum _ _ _ u y hu1]
      exact Finset.sum_nonpos fun k _ => mul_nonpos_of_nonneg_of_nonpos (hu0 k) (hneg k)
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_nonneg (hw0 i) (hpos i).1)).1 hz0
    rw [← hsum, ← Finset.sum_subset (Finset.subset_univ {i | w i ≠ 0}) (by simp +contextual)]
    refine (convex_convexHull ℚ _).sum_mem (fun i _ => hw0 i) ?_ fun i hi => ?_
    · rw [Finset.sum_filter_ne_zero, hw1]
    · have hwi : w i ≠ 0 := (Finset.mem_filter.1 hi).2
      have hD0 : D (z i) = 0 := (mul_eq_zero.1 (hterm i (Finset.mem_univ i))).resolve_left hwi
      exact subset_convexHull ℚ _ ⟨p i, ⟨hp i, (hpos i).2 hD0⟩, hpz i⟩
  · exact Set.subset_inter
      (convexHull_mono (Set.image_mono Set.inter_subset_left))
      (convexHull_mono (Set.image_mono Set.inter_subset_right))

/-- A triangle holds no lattice points but its vertices. -/
theorem lattice_mem_triangleHull_iff (X : ToricTriangulation) (σ : Fin X.numTriangles)
    (q : ℤ × ℤ) : ratPoint q ∈ triangleHull X σ ↔ q ∈ Set.range (X.vertex σ) := by
  refine ⟨fun hq => ?_, fun hq => subset_convexHull ℚ _ ⟨q, hq, rfl⟩⟩
  have hd := X.det_eq_one σ
  simp only [planeDet, Prod.fst_sub, Prod.snd_sub] at hd
  set o := X.vertex σ 0 with ho
  set v := X.vertex σ 1 with hv
  set w := X.vertex σ 2 with hw
  -- the coordinates of the point in the basis of the two sides at the first vertex
  have key : ∀ a b c : ℤ, (∀ i, a * (X.vertex σ i).1 + b * (X.vertex σ i).2 + c ≤ 0) →
      a * q.1 + b * q.2 + c ≤ 0 := by
    intro a b c hv
    have := affine_le_of_mem (a : ℚ) b c hq ?_
    · simp only [ratPoint] at this
      exact_mod_cast this
    · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      simp only [ratPoint]
      exact_mod_cast hv i
  have k1 := key (-(w.2 - o.2)) (w.1 - o.1) (o.1 * (w.2 - o.2) - o.2 * (w.1 - o.1))
    (by intro i; fin_cases i <;> simp [← ho, ← hv, ← hw] <;> linarith)
  have k2 := key (v.2 - o.2) (-(v.1 - o.1)) (o.2 * (v.1 - o.1) - o.1 * (v.2 - o.2))
    (by intro i; fin_cases i <;> simp [← ho, ← hv, ← hw] <;> linarith)
  have k3 := key (w.2 - o.2 - (v.2 - o.2)) (-(w.1 - o.1) + (v.1 - o.1))
    (-(o.1 * (w.2 - o.2) - o.2 * (w.1 - o.1)) - (o.2 * (v.1 - o.1) - o.1 * (v.2 - o.2)) - 1)
    (by intro i; fin_cases i <;> simp [← ho, ← hv, ← hw] <;> linarith)
  obtain ⟨s, hs⟩ : ∃ s, s = (q.1 - o.1) * (w.2 - o.2) - (q.2 - o.2) * (w.1 - o.1) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = (v.1 - o.1) * (q.2 - o.2) - (v.2 - o.2) * (q.1 - o.1) := ⟨_, rfl⟩
  have hq1 : q.1 = o.1 + s * (v.1 - o.1) + t * (w.1 - o.1) := by
    subst hs ht; linear_combination -(q.1 - o.1) * hd
  have hq2 : q.2 = o.2 + s * (v.2 - o.2) + t * (w.2 - o.2) := by
    subst hs ht; linear_combination -(q.2 - o.2) * hd
  have hs0 : 0 ≤ s := by linarith
  have ht0 : 0 ≤ t := by linarith
  have hst : s + t ≤ 1 := by linarith
  obtain ⟨hs', ht'⟩ | ⟨hs', ht'⟩ | ⟨hs', ht'⟩ :
      (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 0) ∨ (s = 0 ∧ t = 1) := by omega
  · exact ⟨0, Prod.ext (by simp [hq1, hs', ht', ho]) (by simp [hq2, hs', ht', ho])⟩
  · exact ⟨1, Prod.ext (by simp [hq1, hs', ht', hv]) (by simp [hq2, hs', ht', hv])⟩
  · exact ⟨2, Prod.ext (by simp [hq1, hs', ht', hw]) (by simp [hq2, hs', ht', hw])⟩

/-- Covering threefolds give the maximal triangulations of the lattice points of a polygon: the
triangles fill the polygon, meet in common faces, and use each of its lattice points as a vertex. -/
theorem maximal_triangulation_of_covers (X : ToricTriangulation) (hX : Covers X) :
    (⋃ σ, triangleHull X σ) = pointHull X ∧
      (∀ σ τ, triangleHull X σ ∩ triangleHull X τ =
        convexHull ℚ (ratPoint '' (Set.range (X.vertex σ) ∩ Set.range (X.vertex τ)))) ∧
      ∀ q : ℤ × ℤ, ratPoint q ∈ pointHull X → ∃ σ i, X.vertex σ i = q := by
  refine ⟨Set.Subset.antisymm (Set.iUnion_subset fun σ => convexHull_mono
    (Set.subset_iUnion (fun τ => ratPoint '' Set.range (X.vertex τ)) σ)) hX,
    triangleHull_inter X, fun q hq => ?_⟩
  obtain ⟨σ, hσ⟩ := Set.mem_iUnion.1 (hX hq)
  exact ⟨σ, (lattice_mem_triangleHull_iff X σ q).1 hσ⟩

/-- Non-negative weights of sum one on the vertices give a point of the triangle. -/
theorem mem_triangleHull (X : ToricTriangulation) (σ : Fin X.numTriangles) (v : Fin 3 → ℤ × ℤ)
    (hv : X.vertex σ = v) (w : Fin 3 → ℚ) (h0 : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) {x : ℚ × ℚ}
    (hx : ∑ i, w i • ratPoint (v i) = x) : x ∈ triangleHull X σ :=
  mem_convexHull_of_exists_fintype w (fun i => ratPoint (v i)) h0 h1
    (fun i => ⟨_, ⟨i, rfl⟩, congrArg ratPoint (congrFun hv i)⟩) hx

/-- Affine space: one triangle. -/
def affineSpace : ToricTriangulation where
  numTriangles := 1
  numTriangles_pos := Nat.one_pos
  vertex := ![![(0, 0), (1, 0), (0, 1)]]
  det_eq_one := by decide
  range_injective σ τ _ := Subsingleton.elim σ τ
  exists_height := ⟨fun _ => 0, fun σ => ⟨0, 0, 0, fun _ => by simp, fun τ j h =>
    absurd ⟨j, by rw [Subsingleton.elim τ σ]⟩ h⟩⟩

/-- The triangle of affine space covers its polygon. -/
theorem affineSpace_covers : Covers affineSpace := fun x hx => by
  have hx' : x ∈ triangleHull affineSpace ⟨0, Nat.one_pos⟩ :=
    convexHull_mono (Set.iUnion_subset fun σ => by
      rw [Subsingleton.elim (α := Fin 1) σ ⟨0, Nat.one_pos⟩]
      exact subset_rfl) hx
  exact Set.mem_iUnion.2 ⟨_, hx'⟩

/-- The two triangles of the conifold cover the square. -/
theorem conifold_covers : Covers conifold := by
  intro x hx
  have key : ∀ a b c : ℚ, c ≤ 0 → a + c ≤ 0 → b + c ≤ 0 → a + b + c ≤ 0 →
      a * x.1 + b * x.2 + c ≤ 0 := fun a b c h00 h10 h01 h11 => by
    refine affine_le_of_mem a b c hx fun z hz => ?_
    obtain ⟨σ, _, ⟨i, rfl⟩, rfl⟩ := Set.mem_iUnion.1 hz
    fin_cases σ <;> fin_cases i <;> simp [conifold, ratPoint] <;> linarith
  have a1 := key (-1) 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a2 := key 0 (-1) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a3 := key 1 0 (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a4 := key 0 1 (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine Set.mem_iUnion.2 ?_
  rcases le_total (x.1 + x.2) 1 with h | h
  · refine ⟨(0 : Fin 2), mem_triangleHull conifold _ ![(0, 0), (1, 0), (0, 1)] rfl
      ![1 - x.1 - x.2, x.1, x.2] ?_ ?_ ?_⟩
    · intro i; fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_three]; ring
    · apply Prod.ext <;> simp [Fin.sum_univ_three, ratPoint]
  · refine ⟨(1 : Fin 2), mem_triangleHull conifold _ ![(1, 1), (0, 1), (1, 0)] rfl
      ![x.1 + x.2 - 1, 1 - x.1, 1 - x.2] ?_ ?_ ?_⟩
    · intro i; fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_three]
    · apply Prod.ext <;> simp [Fin.sum_univ_three, ratPoint]

/-- The three triangles of local `ℙ²` cover their polygon. -/
theorem localPlane_covers : Covers localPlane := by
  intro x hx
  have key : ∀ a b c : ℚ, c ≤ 0 → a + c ≤ 0 → b + c ≤ 0 → -a - b + c ≤ 0 →
      a * x.1 + b * x.2 + c ≤ 0 := fun a b c h00 h10 h01 h11 => by
    refine affine_le_of_mem a b c hx fun z hz => ?_
    obtain ⟨σ, _, ⟨i, rfl⟩, rfl⟩ := Set.mem_iUnion.1 hz
    have hp : ∀ m i : Fin 3, (![![(0, 0), (1, 0), (0, 1)], ![(0, 0), (0, 1), (-1, -1)],
        ![(0, 0), (-1, -1), (1, 0)]] : Fin 3 → Fin 3 → ℤ × ℤ) m i ∈
        [((0, 0) : ℤ × ℤ), (1, 0), (0, 1), (-1, -1)] := by decide
    have hq : localPlane.vertex σ i ∈ [((0, 0) : ℤ × ℤ), (1, 0), (0, 1), (-1, -1)] := hp σ i
    rcases List.mem_cons.1 hq with e | e
    · simp [e, ratPoint]; linarith
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at e
      rcases e with e | e | e <;> simp [e, ratPoint] <;> linarith
  have a1 := key 1 1 (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a2 := key (-2) 1 (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a3 := key 1 (-2) (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine Set.mem_iUnion.2 ?_
  by_cases h : 0 ≤ x.1 ∧ 0 ≤ x.2
  · obtain ⟨h1, h2⟩ := h
    refine ⟨(0 : Fin 3), mem_triangleHull localPlane _ ![(0, 0), (1, 0), (0, 1)] rfl
      ![1 - x.1 - x.2, x.1, x.2] ?_ ?_ ?_⟩
    · intro i; fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_three]; ring
    · apply Prod.ext <;> simp [Fin.sum_univ_three, ratPoint]
  rcases le_total x.1 x.2 with h' | h'
  · have hx1 : x.1 ≤ 0 := le_of_not_gt fun hp => h ⟨hp.le, hp.le.trans h'⟩
    refine ⟨(1 : Fin 3), mem_triangleHull localPlane _ ![(0, 0), (0, 1), (-1, -1)] rfl
      ![1 + 2 * x.1 - x.2, x.2 - x.1, -x.1] ?_ ?_ ?_⟩
    · intro i; fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_three]; ring
    · apply Prod.ext <;> simp [Fin.sum_univ_three, ratPoint]
  · have hx2 : x.2 ≤ 0 := le_of_not_gt fun hp => h ⟨hp.le.trans h', hp.le⟩
    refine ⟨(2 : Fin 3), mem_triangleHull localPlane _ ![(0, 0), (-1, -1), (1, 0)] rfl
      ![1 - x.1 + 2 * x.2, -x.2, x.1 - x.2] ?_ ?_ ?_⟩
    · intro i; fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_three]; ring
    · apply Prod.ext <;> simp [Fin.sum_univ_three, ratPoint]

/-- The total space of `O(n - 1) ⊕ O(-n - 1)` over the line. -/
def lineBundles (n : ℤ) : ToricTriangulation where
  numTriangles := 2
  numTriangles_pos := by decide
  vertex := ![![(0, 0), (1, 0), (0, 1)], ![(1 - n, 1 + n), (0, 1), (1, 0)]]
  det_eq_one σ := by
    fin_cases σ <;> simp [planeDet]
    ring
  range_injective σ τ h := by
    have h00 : ((0, 0) : ℤ × ℤ) ∉ Set.range ![(1 - n, 1 + n), (0, 1), (1, 0)] := by
      rintro ⟨i, hi⟩
      fin_cases i <;> simp [Prod.ext_iff] at hi
      omega
    fin_cases σ <;> fin_cases τ <;> simp only [Fin.reduceFinMk, Matrix.cons_val] at h ⊢
    · exact absurd (h ▸ ⟨0, rfl⟩) h00
    · exact absurd (h ▸ ⟨0, rfl⟩) h00
  exists_height := ⟨fun p => if p = (0, 0) ∨ p = (1 - n, 1 + n) then 1 else 0, fun σ => by
    fin_cases σ
    · refine ⟨-1, -1, 1, fun i => ?_, ?_⟩
      · fin_cases i <;> simp [Prod.ext_iff] <;> omega
      · simp [Fin.forall_fin_succ, Prod.ext_iff]
        omega
    · refine ⟨1, 1, -1, fun i => ?_, ?_⟩
      · fin_cases i <;> simp [Prod.ext_iff] <;> omega
      · simp [Fin.forall_fin_succ, Prod.ext_iff]⟩

/-- The zero section. -/
def zeroSection (n : ℤ) : (lineBundles n).InteriorSide :=
  ⟨(((0 : Fin 2), 1), ((1 : Fin 2), 1)), ⟨rfl, rfl⟩⟩

/-- The framing of the zero section is `n`, and its normal degrees are `n - 1` and `-n - 1`. -/
theorem lineBundles_framing (n : ℤ) :
    (zeroSection n).framing = n ∧ (zeroSection n).normalDegree = (n - 1, -n - 1) := by
  have h : (zeroSection n).framing = n := by
    change planeDet ((0, 1) - (1 - n, 1 + n)) ((1, 0) - (0, 0)) = n
    simp [planeDet]
  exact ⟨h, by rw [InteriorSide.normalDegree, h]⟩

/-- The support of the fan of `O(1) ⊕ O(-3)` is not convex: the midpoint of the two opposite
vertices lies in no triangle. -/
theorem exists_not_covers : ∃ X : ToricTriangulation, ¬ Covers X := by
  refine ⟨lineBundles 2, fun h => ?_⟩
  have hmid : ((-1 / 2, 3 / 2) : ℚ × ℚ) ∈ pointHull (lineBundles 2) := by
    refine mem_convexHull_of_exists_fintype ![1 / 2, 1 / 2] ![ratPoint (0, 0), ratPoint (-1, 3)]
      ?_ ?_ ?_ ?_
    · intro i; fin_cases i <;> norm_num
    · simp [Fin.sum_univ_two]; norm_num
    · intro i
      fin_cases i
      · exact Set.mem_iUnion.2 ⟨(0 : Fin 2), (0, 0), ⟨0, rfl⟩, rfl⟩
      · exact Set.mem_iUnion.2 ⟨(1 : Fin 2), (-1, 3), ⟨0, rfl⟩, rfl⟩
    · apply Prod.ext <;> simp [Fin.sum_univ_two, ratPoint] <;> norm_num
  obtain ⟨σ, hσ⟩ := Set.mem_iUnion.1 (h hmid)
  have h0 : ∀ m : Fin 2, m = 0 ∨ m = 1 := by decide
  rcases h0 σ with rfl | rfl
  · change ((-1 / 2, 3 / 2) : ℚ × ℚ) ∈
      convexHull ℚ (ratPoint '' Set.range ![(0, 0), (1, 0), (0, 1)]) at hσ
    have := affine_le_of_mem (-1) 0 0 hσ (by
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      fin_cases i <;> norm_num [ratPoint])
    norm_num at this
  · change ((-1 / 2, 3 / 2) : ℚ × ℚ) ∈
      convexHull ℚ (ratPoint '' Set.range ![(-1, 3), (0, 1), (1, 0)]) at hσ
    have := affine_le_of_mem (-2) (-1) 1 hσ (by
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      fin_cases i <;> norm_num [ratPoint])
    norm_num at this

end Triangulation

section Fan

open TensorProduct

/-- The threefold is smooth: the ray generators of a maximal cone are a basis of the lattice. -/
theorem exists_basis_rays (X : ToricTriangulation) (σ : Fin X.numTriangles) :
    ∃ b : Module.Basis (Fin 3) ℤ ((ℤ × ℤ) × ℤ), ∀ i, b i = (X.vertex σ i, 1) := by
  have hd := X.det_eq_one σ
  simp only [planeDet, Prod.fst_sub, Prod.snd_sub] at hd
  have hli : LinearIndependent ℤ fun i => (X.vertex σ i, (1 : ℤ)) := by
    refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    simp only [Fin.sum_univ_three, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul, mul_one, Prod.fst_zero, Prod.snd_zero] at hg
    obtain ⟨⟨h1, h2⟩, h3⟩ := hg
    have g1 : g 1 = 0 := by
      linear_combination -(g 1) * hd +
        ((X.vertex σ 2).2 - (X.vertex σ 0).2) * (h1 - (X.vertex σ 0).1 * h3) -
        ((X.vertex σ 2).1 - (X.vertex σ 0).1) * (h2 - (X.vertex σ 0).2 * h3)
    have g2 : g 2 = 0 := by
      linear_combination -(g 2) * hd +
        ((X.vertex σ 1).1 - (X.vertex σ 0).1) * (h2 - (X.vertex σ 0).2 * h3) -
        ((X.vertex σ 1).2 - (X.vertex σ 0).2) * (h1 - (X.vertex σ 0).1 * h3)
    intro i
    fin_cases i
    exacts [by simpa [g1, g2] using h3, g1, g2]
  have hsp : ⊤ ≤ Submodule.span ℤ (Set.range fun i => (X.vertex σ i, (1 : ℤ))) := by
    rintro ⟨⟨x, y⟩, z⟩ -
    have hmem (i : Fin 3) (c : ℤ) : c • (X.vertex σ i, (1 : ℤ)) ∈
        Submodule.span ℤ (Set.range fun i => (X.vertex σ i, (1 : ℤ))) :=
      Submodule.smul_mem _ c (Submodule.subset_span ⟨i, rfl⟩)
    obtain ⟨u, hu⟩ : ∃ u, u = (x - z * (X.vertex σ 0).1) * ((X.vertex σ 2).2 - (X.vertex σ 0).2) -
      (y - z * (X.vertex σ 0).2) * ((X.vertex σ 2).1 - (X.vertex σ 0).1) := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w, w = ((X.vertex σ 1).1 - (X.vertex σ 0).1) * (y - z * (X.vertex σ 0).2) -
      ((X.vertex σ 1).2 - (X.vertex σ 0).2) * (x - z * (X.vertex σ 0).1) := ⟨_, rfl⟩
    have key : (z - u - w) • (X.vertex σ 0, (1 : ℤ)) + u • (X.vertex σ 1, (1 : ℤ)) +
        w • (X.vertex σ 2, (1 : ℤ)) = ((x, y), z) := by
      simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, mul_one]
      subst hu hw
      refine ⟨⟨?_, ?_⟩, by ring⟩
      · linear_combination (x - z * (X.vertex σ 0).1) * hd
      · linear_combination (y - z * (X.vertex σ 0).2) * hd
    exact key ▸ add_mem (add_mem (hmem 0 _) (hmem 1 _)) (hmem 2 _)
  exact ⟨.mk hli hsp, fun i => Module.Basis.mk_apply hli hsp i⟩

/-- The cones over the faces of the triangles, spanned by the ray generators `(p, 1)` of their
vertices, are the cones of a fan. -/
theorem exists_fan (X : ToricTriangulation) :
    ∃ F : PointedCone.Fan ((ℤ × ℤ) × ℤ), ∀ c, c ∈ F.cones ↔ ∃ σ, ∃ s ⊆ Set.range (X.vertex σ),
      c = PointedCone.hull ℝ ((fun p : ℤ × ℤ => (1 : ℝ) ⊗ₜ[ℤ] (p, (1 : ℤ))) '' s) := by
  classical
  have : Nonempty (Fin X.numTriangles) := ⟨⟨0, X.numTriangles_pos⟩⟩
  let K (σ : Fin X.numTriangles) : Set ((ℤ × ℤ) × ℤ) :=
    (fun p : ℤ × ℤ => (p, (1 : ℤ))) '' Set.range (X.vertex σ)
  have face (σ : Fin X.numTriangles) (t : Set ((ℤ × ℤ) × ℤ)) (_ : t ⊆ K σ) :
      ∃ m : Module.Dual ℤ ((ℤ × ℤ) × ℤ), ∀ x ∈ K σ, 0 ≤ m x ∧ (m x = 0 ↔ x ∈ t) := by
    obtain ⟨b, hb⟩ := exists_basis_rays X σ
    refine ⟨∑ i ∈ {i | b i ∉ t}, b.coord i, ?_⟩
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    simp only [← hb, LinearMap.sum_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : b i ∈ t <;> simp [h]
  have separate (σ τ : Fin X.numTriangles) : ∃ m : Module.Dual ℤ ((ℤ × ℤ) × ℤ),
      (∀ x ∈ K σ, 0 ≤ m x ∧ (m x = 0 → x ∈ K τ)) ∧ ∀ x ∈ K τ, m x ≤ 0 := by
    obtain ⟨h, hh⟩ := X.exists_height
    obtain ⟨u, v, w, on, off⟩ := hh σ
    obtain ⟨u', v', w', on', off'⟩ := hh τ
    let pr₁ : Module.Dual ℤ ((ℤ × ℤ) × ℤ) := LinearMap.fst ℤ ℤ ℤ ∘ₗ LinearMap.fst ℤ (ℤ × ℤ) ℤ
    let pr₂ : Module.Dual ℤ ((ℤ × ℤ) × ℤ) := LinearMap.snd ℤ ℤ ℤ ∘ₗ LinearMap.fst ℤ (ℤ × ℤ) ℤ
    have le {p : ℤ × ℤ} {a b c : ℤ} {ρ : Fin X.numTriangles}
        (on : ∀ i, a * (X.vertex ρ i).1 + b * (X.vertex ρ i).2 + c = h (X.vertex ρ i))
        (off : p ∉ Set.range (X.vertex ρ) → a * p.1 + b * p.2 + c < h p) :
        a * p.1 + b * p.2 + c ≤ h p := by
      by_cases hp : p ∈ Set.range (X.vertex ρ)
      · obtain ⟨i, rfl⟩ := hp
        exact (on i).le
      · exact (off hp).le
    refine ⟨(u - u') • pr₁ + (v - v') • pr₂ + (w - w') • LinearMap.snd ℤ (ℤ × ℤ) ℤ, ?_, ?_⟩
    · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      have e := le on' (off' σ i)
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, pr₁, pr₂,
        LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, mul_one]
      refine ⟨by linarith [on i], fun h0 => ?_⟩
      by_contra hi
      have := off' σ i fun hk => hi ⟨_, hk, rfl⟩
      linarith [on i]
    · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      have e := le on (off τ i)
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, pr₁, pr₂,
        LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, mul_one]
      linarith [on' i]
  obtain ⟨F, hF⟩ := ComplementaryLemmas.SimplicialFan.exists_fan K
    (fun σ => (Set.finite_range _).image _) face separate
  refine ⟨F, fun c => (hF c).trans (exists_congr fun σ => ?_)⟩
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨t, ht, rfl⟩ := Set.subset_image_iff.1 hs
    exact ⟨t, ht, by rw [Set.image_image]⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨_, Set.image_mono ht, by rw [Set.image_image]⟩

end Fan

section Homology

/-- The rank of the second homology group is the number of rays less three. -/
theorem finrank_secondHomology (X : ToricTriangulation) :
    Module.finrank ℤ X.secondHomology + 3 = (⋃ σ, Set.range (X.vertex σ)).ncard := by
  classical
  set V : Set (ℤ × ℤ) := ⋃ σ, Set.range (X.vertex σ) with hV
  have hfin : V.Finite := Set.finite_iUnion fun σ => Set.finite_range _
  have : Fintype V := hfin.fintype
  let L : (V →₀ ℤ) →ₗ[ℤ] (ℤ × ℤ) × ℤ :=
    Finsupp.linearCombination ℤ fun p : V => ((p : ℤ × ℤ), (1 : ℤ))
  have hL : LinearMap.range L = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨⟨x, y⟩, z⟩
    let σ : Fin X.numTriangles := ⟨0, X.numTriangles_pos⟩
    have hv : ∀ i, X.vertex σ i ∈ V := fun i => Set.mem_iUnion.2 ⟨σ, i, rfl⟩
    have hd := X.det_eq_one σ
    obtain ⟨p, hp⟩ : ∃ p, p = X.vertex σ 0 := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r, r = X.vertex σ 1 := ⟨_, rfl⟩
    obtain ⟨s, hs⟩ : ∃ s, s = X.vertex σ 2 := ⟨_, rfl⟩
    have hp' := hv 0
    have hr' := hv 1
    have hs' := hv 2
    rw [← hp] at hp' hd
    rw [← hr] at hr' hd
    rw [← hs] at hs' hd
    let u : ℤ := (x - z * p.1) * (s.2 - p.2) - (y - z * p.2) * (s.1 - p.1)
    let w : ℤ := (r.1 - p.1) * (y - z * p.2) - (r.2 - p.2) * (x - z * p.1)
    refine ⟨Finsupp.single ⟨p, hp'⟩ (z - u - w) + Finsupp.single ⟨r, hr'⟩ u +
      Finsupp.single ⟨s, hs'⟩ w, ?_⟩
    simp only [planeDet, Prod.fst_sub, Prod.snd_sub] at hd
    simp only [L, map_add, Finsupp.linearCombination_single, Prod.smul_mk, smul_eq_mul, mul_one,
      Prod.mk_add_mk, u, w, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd]
    refine ⟨⟨?_, ?_⟩, by ring⟩
    · linear_combination (x - z * p.1) * hd
    · linear_combination (y - z * p.2) * hd
  let f : (V →₀ ℤ) →ₗ[ℤ] (ℤ × ℤ →₀ ℤ) := Finsupp.lmapDomain ℤ ℤ Subtype.val
  have hf : Function.Injective f := Finsupp.mapDomain_injective Subtype.val_injective
  have hmap : (LinearMap.ker L).map f = X.secondHomology := by
    ext c
    constructor
    · rintro ⟨b, hb, rfl⟩
      refine ⟨fun p hp => Finsupp.mapDomain_of_notMem_range _ _ ?_, ?_⟩
      · rintro ⟨⟨q, hq⟩, rfl⟩
        obtain ⟨σ, i, hi⟩ := Set.mem_iUnion.1 hq
        exact hp σ i hi
      · exact (Finsupp.linearCombination_mapDomain ℤ _ _).trans hb
    · rintro ⟨h1, h2⟩
      have hsub : (c.support : Set (ℤ × ℤ)) ⊆ Set.range (Subtype.val : V → ℤ × ℤ) := by
        intro p hp
        rw [Subtype.range_coe, hV]
        by_contra h
        exact Finsupp.mem_support_iff.1 hp (h1 p fun σ i hi => h (Set.mem_iUnion.2 ⟨σ, i, hi⟩))
      have hc := Finsupp.mapDomain_comapDomain _ Subtype.val_injective c hsub
      refine ⟨_, ?_, hc⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, ← h2]
      conv_rhs => rw [← hc, Finsupp.linearCombination_mapDomain]
      rfl
  have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker L)
  rw [(L.quotKerEquivOfSurjective (LinearMap.range_eq_top.1 hL)).finrank_eq,
    Module.finrank_finsupp_self, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_self] at h1
  rw [← hmap, ← (Submodule.equivMapOfInjective f hf (LinearMap.ker L)).finrank_eq,
    Set.ncard_eq_toFinset_card', Set.toFinset_card]
  omega

/-- The invariant curves span a cone without lines: no class other than zero has an effective
negative. -/
theorem eq_zero_of_neg_mem (X : ToricTriangulation) {c : ℤ × ℤ →₀ ℤ}
    (h : c ∈ X.invariantCurveMonoid) (h' : -c ∈ X.invariantCurveMonoid) : c = 0 := by
  obtain ⟨a, ha⟩ := exists_degree_pos X
  have key : ∀ c ∈ X.invariantCurveMonoid, c = 0 ∨ 0 < Finsupp.linearCombination ℤ a c := by
    intro c hc
    induction hc using AddSubmonoid.closure_induction with
    | mem c hc =>
      obtain ⟨e, rfl⟩ := hc
      exact Or.inr (ha e)
    | zero => exact Or.inl rfl
    | add b c _ _ hb hc =>
      rcases hb with rfl | hb
      · simpa using hc
      · rcases hc with rfl | hc
        · simpa using Or.inr hb
        · exact Or.inr (by rw [map_add]; exact add_pos hb hc)
  rcases key c h with h0 | h0
  · exact h0
  · rcases key _ h' with h1 | h1
    · exact neg_eq_zero.1 h1
    · rw [map_neg] at h1
      omega

/-- The class of an invariant curve from the vertices of its two triangles and its degrees. -/
theorem curveClass_eq {X : ToricTriangulation} (e : X.InteriorSide) {a b s t : ℤ × ℤ} {m n : ℤ}
    (h : (X.apex e.source, X.apex e.target, e.start, e.finish, e.normalDegree) =
      (a, b, s, t, (m, n))) :
    curveClass e = Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single s m +
      Finsupp.single t n := by
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, h⟩ := h
  rw [curveClass, h]

/-- In local `ℙ²` the invariant curves generate the multiples `d ≥ 0` of the class of a line. -/
theorem mem_invariantCurveMonoid_localPlane_iff (c : ℤ × ℤ →₀ ℤ) :
    c ∈ localPlane.invariantCurveMonoid ↔ ∃ d : ℕ, d • curveClass planeLine = c := by
  have h : Set.range (curveClass (X := localPlane)) = {curveClass planeLine} := by
    have : Nonempty localPlane.InteriorSide := ⟨planeLine⟩
    rw [Set.range_eq_singleton_iff]
    rintro ⟨x, h⟩
    have key : ∀ x : (Fin 3 × Fin 3) × Fin 3 × Fin 3, localPlane.Adjacent x.1 x.2 →
        x = ((0, 2), (1, 0)) ∨ x = ((1, 0), (0, 2)) ∨ x = ((1, 2), (2, 0)) ∨
        x = ((2, 0), (1, 2)) ∨ x = ((2, 2), (0, 0)) ∨ x = ((0, 0), (2, 2)) := by
      unfold Adjacent
      decide +kernel
    let l : localPlane.InteriorSide := ⟨(((1 : Fin 3), 2), ((2 : Fin 3), 0)), by
      unfold Adjacent; decide⟩
    let l' : localPlane.InteriorSide := ⟨(((2 : Fin 3), 2), ((0 : Fin 3), 0)), by
      unfold Adjacent; decide⟩
    have h0 := curveClass_eq planeLine (a := (1, 0)) (b := (-1, -1)) (s := (0, 1)) (t := (0, 0))
      (m := 1) (n := -3) (by decide)
    have hl : curveClass l = curveClass planeLine := by
      rw [h0, curveClass_eq l (a := (0, 1)) (b := (1, 0)) (s := (-1, -1)) (t := (0, 0)) (m := 1)
        (n := -3) (by decide)]
      abel
    have hl' : curveClass l' = curveClass planeLine := by
      rw [h0, curveClass_eq l' (a := (-1, -1)) (b := (0, 1)) (s := (1, 0)) (t := (0, 0)) (m := 1)
        (n := -3) (by decide)]
      abel
    have hx := key x h
    have e (y : localPlane.InteriorSide) (hy : x = y.1) :
        curveClass (⟨x, h⟩ : localPlane.InteriorSide) = curveClass y :=
      congrArg curveClass (Subtype.ext hy)
    rcases hx with hx | hx | hx | hx | hx | hx
    · exact e planeLine hx
    · exact (e planeLine.swap hx).trans (curveClass_swap _ planeLine)
    · exact (e l hx).trans hl
    · exact (e l.swap hx).trans ((curveClass_swap _ l).trans hl)
    · exact (e l' hx).trans hl'
    · exact (e l'.swap hx).trans ((curveClass_swap _ l').trans hl')
  rw [invariantCurveMonoid, h, AddSubmonoid.mem_closure_singleton]

/-- Local `ℙ¹ × ℙ¹`: four triangles about an interior point. -/
def localQuadric : ToricTriangulation where
  numTriangles := 4
  numTriangles_pos := by decide
  vertex := ![![(0, 0), (1, 0), (0, 1)], ![(0, 0), (0, 1), (-1, 0)],
    ![(0, 0), (-1, 0), (0, -1)], ![(0, 0), (0, -1), (1, 0)]]
  det_eq_one := by decide
  range_injective σ τ h := triangle_injective _ (by decide) σ τ h
  exists_height := ⟨fun p => if p = (0, 0) then 0 else 1, fun σ => by
    fin_cases σ
    · exact ⟨1, 1, 0, by decide, by simp [Fin.forall_fin_succ]⟩
    · exact ⟨-1, 1, 0, by decide, by simp [Fin.forall_fin_succ]⟩
    · exact ⟨-1, -1, 0, by decide, by simp [Fin.forall_fin_succ]⟩
    · exact ⟨1, -1, 0, by decide, by simp [Fin.forall_fin_succ]⟩⟩

/-- The class of a line of the first family of local `ℙ¹ × ℙ¹`, along the ray of `(0, 1)`. -/
def quadricLine : localQuadric.InteriorSide :=
  ⟨((⟨0, by decide⟩, 2), (⟨1, by decide⟩, 0)), by unfold Adjacent; decide⟩

/-- The class of a line of the second family of local `ℙ¹ × ℙ¹`, along the ray of `(1, 0)`. -/
def quadricLine' : localQuadric.InteriorSide :=
  ⟨((⟨0, by decide⟩, 0), (⟨3, by decide⟩, 2)), by unfold Adjacent; decide⟩

/-- In local `ℙ¹ × ℙ¹` the invariant curves generate the classes `a A + b B`, `a, b ≥ 0`, of the
two families of lines. -/
theorem mem_invariantCurveMonoid_localQuadric_iff (c : ℤ × ℤ →₀ ℤ) :
    c ∈ localQuadric.invariantCurveMonoid ↔
      ∃ a b : ℕ, a • curveClass quadricLine + b • curveClass quadricLine' = c := by
  have h : Set.range (curveClass (X := localQuadric)) =
      {curveClass quadricLine, curveClass quadricLine'} := by
    apply Set.Subset.antisymm
    · rintro _ ⟨⟨x, h⟩, rfl⟩
      have key : ∀ x : (Fin 4 × Fin 3) × Fin 4 × Fin 3, localQuadric.Adjacent x.1 x.2 →
          x = ((0, 2), (1, 0)) ∨ x = ((1, 0), (0, 2)) ∨ x = ((1, 2), (2, 0)) ∨
          x = ((2, 0), (1, 2)) ∨ x = ((2, 2), (3, 0)) ∨ x = ((3, 0), (2, 2)) ∨
          x = ((3, 2), (0, 0)) ∨ x = ((0, 0), (3, 2)) := by
        unfold Adjacent
        decide +kernel
      let l : localQuadric.InteriorSide := ⟨(((1 : Fin 4), 2), ((2 : Fin 4), 0)), by
        unfold Adjacent; decide⟩
      let l' : localQuadric.InteriorSide := ⟨(((2 : Fin 4), 2), ((3 : Fin 4), 0)), by
        unfold Adjacent; decide⟩
      have hl : curveClass l = curveClass quadricLine' := by
        rw [curveClass_eq l (a := (0, 1)) (b := (0, -1)) (s := (-1, 0)) (t := (0, 0)) (m := 0)
          (n := -2) (by decide), curveClass_eq quadricLine' (a := (0, 1)) (b := (0, -1))
          (s := (0, 0)) (t := (1, 0)) (m := -2) (n := 0) (by decide)]
        simp
      have hl' : curveClass l' = curveClass quadricLine := by
        rw [curveClass_eq l' (a := (-1, 0)) (b := (1, 0)) (s := (0, -1)) (t := (0, 0)) (m := 0)
          (n := -2) (by decide), curveClass_eq quadricLine (a := (1, 0)) (b := (-1, 0))
          (s := (0, 1)) (t := (0, 0)) (m := 0) (n := -2) (by decide)]
        simp [add_comm]
      have hx := key x h
      have e (y : localQuadric.InteriorSide) (hy : x = y.1) :
          curveClass (⟨x, h⟩ : localQuadric.InteriorSide) = curveClass y :=
        congrArg curveClass (Subtype.ext hy)
      rcases hx with hx | hx | hx | hx | hx | hx | hx | hx
      · exact Or.inl (e quadricLine hx)
      · exact Or.inl ((e quadricLine.swap hx).trans (curveClass_swap _ quadricLine))
      · exact Or.inr ((e l hx).trans hl)
      · exact Or.inr ((e l.swap hx).trans ((curveClass_swap _ l).trans hl))
      · exact Or.inl ((e l' hx).trans hl')
      · exact Or.inl ((e l'.swap hx).trans ((curveClass_swap _ l').trans hl'))
      · exact Or.inr ((e quadricLine'.swap hx).trans (curveClass_swap _ quadricLine'))
      · exact Or.inr (e quadricLine' hx)
    · rintro _ (rfl | rfl) <;> exact ⟨_, rfl⟩
  rw [invariantCurveMonoid, h, AddSubmonoid.mem_closure_pair]

/-- The canonical bundle of a toric surface of degree four: the eight triangles about the centre of
the square with corners `(±1, ±1)`. -/
def localSquare : ToricTriangulation where
  numTriangles := 8
  numTriangles_pos := by decide
  vertex := ![![(0, 0), (1, 0), (1, 1)], ![(0, 0), (1, 1), (0, 1)], ![(0, 0), (0, 1), (-1, 1)],
    ![(0, 0), (-1, 1), (-1, 0)], ![(0, 0), (-1, 0), (-1, -1)], ![(0, 0), (-1, -1), (0, -1)],
    ![(0, 0), (0, -1), (1, -1)], ![(0, 0), (1, -1), (1, 0)]]
  det_eq_one := by decide
  range_injective σ τ h := triangle_injective _ (by decide) σ τ h
  exists_height := ⟨fun p => if p = (0, 0) then 0 else if p.1 * p.2 = 0 then 2 else 3, fun σ => by
    fin_cases σ
    · exact ⟨2, 1, 0, by decide, by simp [Fin.forall_fin_succ]⟩
    · exact ⟨1, 2, 0, by decide, by simp [Fin.forall_fin_succ]⟩
    · exact ⟨-1, 2, 0, by decide, by simp [Fin.forall_fin_succ]⟩
    · exact ⟨-2, 1, 0, by decide, by simp [Fin.forall_fin_succ]⟩
    · exact ⟨-2, -1, 0, by decide, by simp [Fin.forall_fin_succ]⟩
    · exact ⟨-1, -2, 0, by decide, by simp [Fin.forall_fin_succ]⟩
    · exact ⟨1, -2, 0, by decide, by simp [Fin.forall_fin_succ]⟩
    · exact ⟨2, -1, 0, by decide, by simp [Fin.forall_fin_succ]⟩⟩

/-- The intersection number of the divisor of a vertex with an invariant curve. -/
theorem curveClass_apply {X : ToricTriangulation} (e : X.InteriorSide) (p : ℤ × ℤ) :
    curveClass e p = (if X.apex e.source = p then 1 else 0) +
      (if X.apex e.target = p then 1 else 0) + (if e.start = p then e.normalDegree.1 else 0) +
      (if e.finish = p then e.normalDegree.2 else 0) := by
  simp [curveClass, Finsupp.single_apply]

instance (a b : Fin 8 × Fin 3) : Decidable (localSquare.Adjacent a b) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The monoid of the invariant curves can be smaller than the set of lattice points of the cone
that they span: around the square, the sum of the four curves of self-intersection `-2` is twice a
class that is no sum of invariant curves. -/
theorem exists_two_nsmul_mem_notMem :
    ∃ c ∈ localSquare.secondHomology, 2 • c ∈ localSquare.invariantCurveMonoid ∧
      c ∉ localSquare.invariantCurveMonoid := by
  let c : ℤ × ℤ →₀ ℤ := Finsupp.single (1, 1) 1 + Finsupp.single (-1, 1) 1 +
    Finsupp.single (-1, -1) 1 + Finsupp.single (1, -1) 1 - Finsupp.single (1, 0) 1 -
    Finsupp.single (0, 1) 1 - Finsupp.single (-1, 0) 1 - Finsupp.single (0, -1) 1
  have hv (p : ℤ × ℤ) (hp : ∀ σ i, localSquare.vertex σ i ≠ p) : c p = 0 := by
    have h (q : ℤ × ℤ) (hq : ∃ σ i, localSquare.vertex σ i = q) : q ≠ p := by
      rintro rfl
      obtain ⟨σ, i, h⟩ := hq
      exact hp σ i h
    simp only [c, Finsupp.add_apply, Finsupp.sub_apply]
    repeat rw [Finsupp.single_eq_of_ne' (h _ (by decide +kernel))]
    rfl
  have key : ∀ x ∈ localSquare.invariantCurveMonoid,
      x (0, 0) ≤ 0 ∧ (x (0, 0) = 0 → Even (x (1, 0))) := by
    intro x hx
    induction hx using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨e, rfl⟩ := hx
      rw [curveClass_apply, curveClass_apply]
      have h : ∀ (x : (Fin 8 × Fin 3) × Fin 8 × Fin 3) (h : localSquare.Adjacent x.1 x.2),
          let e : localSquare.InteriorSide := ⟨x, h⟩
          let n (p : ℤ × ℤ) : ℤ := (if localSquare.apex e.source = p then 1 else 0) +
            (if localSquare.apex e.target = p then 1 else 0) +
            (if e.start = p then e.normalDegree.1 else 0) +
            (if e.finish = p then e.normalDegree.2 else 0)
          n (0, 0) ≤ 0 ∧ (n (0, 0) = 0 → Even (n (1, 0))) := by
        decide +kernel
      exact h e.1 e.2
    | zero => simp
    | add a b _ _ ha hb =>
      simp only [Finsupp.add_apply]
      exact ⟨by omega, fun h => (ha.2 (by omega)).add (hb.2 (by omega))⟩
  refine ⟨c, ⟨hv, by simp [c]⟩, ?_, fun h => ?_⟩
  · let l (x : (Fin 8 × Fin 3) × Fin 8 × Fin 3) (h : localSquare.Adjacent x.1 x.2) :
      localSquare.InteriorSide := ⟨x, h⟩
    have h : 2 • c = curveClass (l ((0, 0), (7, 2)) (by decide +kernel)) +
        curveClass (l ((2, 0), (1, 2)) (by decide +kernel)) +
        curveClass (l ((4, 0), (3, 2)) (by decide +kernel)) +
        curveClass (l ((6, 0), (5, 2)) (by decide +kernel)) := by
      rw [curveClass_eq (l ((0, 0), (7, 2)) _) (a := (1, 1)) (b := (1, -1)) (s := (0, 0))
          (t := (1, 0)) (m := 0) (n := -2) (by decide),
        curveClass_eq (l ((2, 0), (1, 2)) _) (a := (-1, 1)) (b := (1, 1)) (s := (0, 0))
          (t := (0, 1)) (m := 0) (n := -2) (by decide),
        curveClass_eq (l ((4, 0), (3, 2)) _) (a := (-1, -1)) (b := (-1, 1)) (s := (0, 0))
          (t := (-1, 0)) (m := 0) (n := -2) (by decide),
        curveClass_eq (l ((6, 0), (5, 2)) _) (a := (1, -1)) (b := (-1, -1)) (s := (0, 0))
          (t := (0, -1)) (m := 0) (n := -2) (by decide)]
      simp only [← Finsupp.smul_single_one _ (-2 : ℤ), Finsupp.single_zero, c]
      module
    rw [h]
    exact add_mem (add_mem (add_mem (AddSubmonoid.subset_closure ⟨_, rfl⟩)
      (AddSubmonoid.subset_closure ⟨_, rfl⟩)) (AddSubmonoid.subset_closure ⟨_, rfl⟩))
      (AddSubmonoid.subset_closure ⟨_, rfl⟩)
  · have := (key c h).2
    simp [c] at this

end Homology

end GromovWitten.ToricThreefoldSanity
