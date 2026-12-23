/-
Fans of strands: arcs over the interval in a thickened normed space that are multiples of fixed
vectors by one function of the height.
-/
import Canon.Lemmas.Clasper.StrandCrossing

/-!
# Fans of strands  The `i`-th strand of a fan lies over the path `t ↦ f t • v i` of a
normed space `F`; two strands with different vectors `v i` meet exactly at the heights at which
`f` vanishes.  According to `f` the strands cross there with different tangents, touch, or
start from a common point, which gives systems of arcs with a transverse double point, a point
of tangency, a triple point, or a common end point.

* `Clasper.graphSystem_inl`, `Clasper.exists_eq_inl`, `Clasper.contMDiff_graphSystem_arc`,
  `Clasper.graphSystem_inl_eq_iff`, `Clasper.graphSystem_eq_of_sameParam`: systems of graphs
  over the interval.
* `Clasper.graphPattern`: the places of the end points of a system of graphs.
* `Clasper.fanStrand`: the paths `t ↦ f t • v i`.
* `Clasper.graphSystem_fanStrand_eq_iff`, `Clasper.exists_pair_graphSystem_fanStrand_iff`: the
  coincidences of a fan.
* `Clasper.graphPattern_fanStrand_injective`: the end points of a fan are pairwise distinct when
  the function does not vanish at the heights `0` and `1`.
* `Clasper.velocity_fanStrand`, `Clasper.linearIndependent_velocity_fanStrand`: the velocities
  of a fan, and their independence where `f` has non-zero derivative.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Clasper

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- The point of a system of graphs over the interval at a parameter. -/
theorem graphSystem_inl (q : Fin n → ℝ → F) (i : Fin n) (t : unitInterval) :
    graphSystem q (Sum.inl (i, t)) = (q i t, t) := rfl

/-- Every parameter of a curve system without closed curves is a parameter of an arc. -/
theorem exists_eq_inl (x : CurveParam n 0) : ∃ i t, x = Sum.inl (i, t) := by
  rcases x with ⟨i, t⟩ | p
  · exact ⟨i, t, rfl⟩
  · exact p.1.elim0

/-- The arcs of a system of graphs of smooth paths are smooth. -/
theorem contMDiff_graphSystem_arc (q : Fin n → ℝ → F) (hq : ∀ i, ContDiff ℝ ∞ (q i)) (i : Fin n) :
    ContMDiff (𝓡∂ 1) (𝓘(ℝ, F).prod (𝓡∂ 1)) ∞
      fun t : unitInterval => graphSystem q (Sum.inl (i, t)) :=
  ((hq i).contMDiff.comp contMDiff_subtypeVal_Icc).prodMk contMDiff_id

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- Two points of a system of graphs coincide exactly when they have the same height and the
two paths are at the same place at that time. -/
theorem graphSystem_inl_eq_iff (q : Fin n → ℝ → F) (i i' : Fin n) (t t' : unitInterval) :
    graphSystem q (Sum.inl (i, t)) = graphSystem q (Sum.inl (i', t')) ↔
      t = t' ∧ q i t = q i' t := by
  rw [graphSystem_inl, graphSystem_inl, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, rfl⟩
    exact ⟨rfl, h1⟩
  · rintro ⟨rfl, h1⟩
    exact ⟨h1, rfl⟩

/-- The paths of a fan: the `i`-th point is at the time `t` at `f t • v i`. -/
def fanStrand (f : ℝ → ℝ) (v : Fin n → F) (i : Fin n) (t : ℝ) : F := f t • v i

/-- The paths of a fan are smooth when the function is. -/
theorem contDiff_fanStrand {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (v : Fin n → F) (i : Fin n) :
    ContDiff ℝ ∞ (fanStrand f v i) :=
  hf.smul contDiff_const

/-- The derivative of a path of a fan. -/
theorem hasDerivAt_fanStrand {f : ℝ → ℝ} {f' : ℝ} {t : ℝ} (hf : HasDerivAt f f' t)
    (v : Fin n → F) (i : Fin n) : HasDerivAt (fanStrand f v i) (f' • v i) t :=
  hf.smul_const (v i)

/-- Two paths of a fan with different vectors are at the same place exactly when the function
vanishes. -/
theorem fanStrand_eq_iff (f : ℝ → ℝ) {v : Fin n → F} (hv : Function.Injective v) (i i' : Fin n)
    (t : ℝ) : fanStrand f v i t = fanStrand f v i' t ↔ f t = 0 ∨ i = i' := by
  unfold fanStrand
  constructor
  · intro h
    by_cases h0 : f t = 0
    · exact Or.inl h0
    · exact Or.inr (hv (smul_right_injective F h0 h))
  · rintro (h | rfl)
    · rw [h, zero_smul, zero_smul]
    · rfl

/-- The coincidences of a fan: two parameters have the same image exactly when they stand for
the same point, or for points of two different strands at a height at which the function
vanishes. -/
theorem graphSystem_fanStrand_eq_iff (f : ℝ → ℝ) {v : Fin n → F} (hv : Function.Injective v)
    (x y : CurveParam n 0) :
    graphSystem (fanStrand f v) x = graphSystem (fanStrand f v) y ↔
      SameParam x y ∨ ∃ (i i' : Fin n) (t : unitInterval), i ≠ i' ∧ f t = 0 ∧
        x = Sum.inl (i, t) ∧ y = Sum.inl (i', t) := by
  obtain ⟨i, t, rfl⟩ := exists_eq_inl x
  obtain ⟨i', t', rfl⟩ := exists_eq_inl y
  rw [graphSystem_inl_eq_iff, sameParam_inl_inl, fanStrand_eq_iff f hv]
  constructor
  · rintro ⟨rfl, h | rfl⟩
    · by_cases hii : i = i'
      · subst hii
        exact Or.inl rfl
      · exact Or.inr ⟨i, i', t, hii, h, rfl, rfl⟩
    · exact Or.inl rfl
  · rintro (h | ⟨j, j', s, -, hs, h1, h2⟩)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨rfl, Or.inr rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl_injective h1)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl_injective h2)
      exact ⟨rfl, Or.inl hs⟩

/-- The velocity of a strand of a fan. -/
theorem velocity_fanStrand {f : ℝ → ℝ} {f' : ℝ} {t : unitInterval} (hf : HasDerivAt f f' t)
    (v : Fin n → F) (i : Fin n) :
    velocity (𝓘(ℝ, F).prod (𝓡∂ 1)) (graphSystem (fanStrand f v)) (Sum.inl (i, t)) =
      ((f' • v i, (1 : TangentSpace (𝓡∂ 1) t)) : F × EuclideanSpace ℝ (Fin 1)) := by
  rw [velocity_graphSystem _ i t (hasDerivAt_fanStrand hf v i).differentiableAt,
    (hasDerivAt_fanStrand hf v i).deriv]

/-- The strands of a fan of a differentiable function have nowhere vanishing velocity. -/
theorem velocity_fanStrand_ne_zero {f : ℝ → ℝ} (hf : Differentiable ℝ f) (v : Fin n → F)
    (x : CurveParam n 0) :
    velocity (𝓘(ℝ, F).prod (𝓡∂ 1)) (graphSystem (fanStrand f v)) x ≠ 0 :=
  velocity_graphSystem_ne_zero _
    (fun i t => (hasDerivAt_fanStrand (hf t).hasDerivAt v i).differentiableAt) x

/-- Two vectors of the thickened space with the same vertical part `w ≠ 0` and different
horizontal parts are linearly independent. -/
theorem linearIndependent_pair_of_fst_ne {W : Type*} [AddCommGroup W] [Module ℝ W] {a b : F}
    {w : W} (hw : w ≠ 0) (hab : a ≠ b) : LinearIndependent ℝ ![(a, w), (b, w)] := by
  rw [LinearIndependent.pair_iff]
  intro s r h
  have h1 : s • a + r • b = 0 := congrArg Prod.fst h
  have h2 : s • w + r • w = 0 := congrArg Prod.snd h
  have h3 : s + r = 0 := by
    rw [← add_smul] at h2
    exact (smul_eq_zero.1 h2).resolve_right hw
  have hr : r = -s := by linarith
  rw [hr, neg_smul, ← sub_eq_add_neg, ← smul_sub] at h1
  have hs : s = 0 := (smul_eq_zero.1 h1).resolve_right (sub_ne_zero.2 hab)
  exact ⟨hs, by rw [hr, hs, neg_zero]⟩

/-- Where the function of a fan has non-zero derivative, two strands with different vectors have
linearly independent velocities at the same height. -/
theorem linearIndependent_velocity_fanStrand {f : ℝ → ℝ} {f' : ℝ} {t : unitInterval}
    (hf : HasDerivAt f f' t) (hf' : f' ≠ 0) {v : Fin n → F} (hv : Function.Injective v)
    {i i' : Fin n} (hii : i ≠ i') :
    LinearIndependent ℝ
      ![velocity (𝓘(ℝ, F).prod (𝓡∂ 1)) (graphSystem (fanStrand f v)) (Sum.inl (i, t)),
        velocity (𝓘(ℝ, F).prod (𝓡∂ 1)) (graphSystem (fanStrand f v)) (Sum.inl (i', t))] := by
  rw [velocity_fanStrand hf, velocity_fanStrand hf]
  refine linearIndependent_pair_of_fst_ne (one_tangentSpace_Icc_ne_zero t) fun h => ?_
  exact hii (hv (smul_right_injective F hf' h))

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- Three parameters of a system of two graphs with the same image: two of them stand for the
same point. -/
theorem sameParam_of_graphSystem_eq_of_two (q : Fin 2 → ℝ → F) (x y z : CurveParam 2 0)
    (h : graphSystem q x = graphSystem q y) (h' : graphSystem q y = graphSystem q z) :
    SameParam x y ∨ SameParam y z ∨ SameParam x z := by
  obtain ⟨i, t, rfl⟩ := exists_eq_inl x
  obtain ⟨i', t', rfl⟩ := exists_eq_inl y
  obtain ⟨i'', t'', rfl⟩ := exists_eq_inl z
  obtain ⟨rfl, -⟩ := (graphSystem_inl_eq_iff q _ _ _ _).1 h
  obtain ⟨rfl, -⟩ := (graphSystem_inl_eq_iff q _ _ _ _).1 h'
  simp only [sameParam_inl_inl, Prod.mk.injEq, and_true]
  omega

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- Parameters of a system of graphs that stand for the same point have the same image. -/
theorem graphSystem_eq_of_sameParam (q : Fin n → ℝ → F) (x y : CurveParam n 0)
    (h : SameParam x y) : graphSystem q x = graphSystem q y := by
  obtain ⟨i, t, rfl⟩ := exists_eq_inl x
  obtain ⟨i', t', rfl⟩ := exists_eq_inl y
  rw [sameParam_inl_inl.1 h]

/-- The pattern of a system of graphs: the places of the initial and of the final points of its
arcs. -/
def graphPattern (q : Fin n → ℝ → F) : Fin n × Bool → F × unitInterval :=
  fun e => graphSystem q (Sum.inl (e.1, if e.2 then (1 : unitInterval) else 0))

/-- The pattern of a fan is injective when the vectors are different and the function does not
vanish at the heights `0` and `1`. -/
theorem graphPattern_fanStrand_injective {f : ℝ → ℝ} {v : Fin n → F} (hv : Function.Injective v)
    (h0 : f 0 ≠ 0) (h1 : f 1 ≠ 0) : Function.Injective (graphPattern (fanStrand f v)) := by
  rintro ⟨i, b⟩ ⟨i', b'⟩ h
  obtain ⟨ht, hq⟩ := (graphSystem_inl_eq_iff _ _ _ _ _).1 h
  have hb : b = b' := by
    cases b <;> cases b'
    · rfl
    · exact absurd (congrArg Subtype.val ht) (by norm_num)
    · exact absurd (congrArg Subtype.val ht) (by norm_num)
    · rfl
  subst hb
  rcases (fanStrand_eq_iff f hv i i' _).1 hq with h2 | h2
  · cases b
    · exact absurd h2 (by simpa using h0)
    · exact absurd h2 (by simpa using h1)
  · rw [h2]

/-- The points of a fan of at least two strands that are the image of two different points of
the source: the points over the origin at the heights at which the function vanishes. -/
theorem exists_pair_graphSystem_fanStrand_iff (f : ℝ → ℝ) {v : Fin n → F}
    (hv : Function.Injective v) {i₀ i₁ : Fin n} (h01 : i₀ ≠ i₁) (p : F × unitInterval) :
    (∃ x y, ¬ SameParam x y ∧ graphSystem (fanStrand f v) x = p ∧
        graphSystem (fanStrand f v) y = p) ↔ f p.2 = 0 ∧ p.1 = 0 := by
  constructor
  · rintro ⟨x, y, hs, hx, hy⟩
    rcases (graphSystem_fanStrand_eq_iff f hv x y).1 (hx.trans hy.symm) with h | h
    · exact absurd h hs
    · obtain ⟨i, i', t, -, ht, rfl, rfl⟩ := h
      rw [← hx, graphSystem_inl]
      refine ⟨ht, ?_⟩
      show f t • v i = 0
      rw [ht, zero_smul]
  · rintro ⟨hf, hp⟩
    have key : ∀ i, graphSystem (fanStrand f v) (Sum.inl (i, p.2)) = p := by
      intro i
      rw [graphSystem_inl]
      refine Prod.ext ?_ rfl
      show f p.2 • v i = p.1
      rw [hf, zero_smul, hp]
    refine ⟨Sum.inl (i₀, p.2), Sum.inl (i₁, p.2), fun h => h01 ?_, key i₀, key i₁⟩
    exact (Prod.mk.inj (sameParam_inl_inl.1 h)).1

end Clasper
