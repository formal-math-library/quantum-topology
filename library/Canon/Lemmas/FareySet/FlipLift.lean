/-
Lifts of the faces of a diagonal exchange to a covering space with cusps.
-/
import Canon.Lemmas.Surface.IdealRealization.ExchangeLift
import Canon.Lemmas.Surface.IdealRealization.Connected
import Mathlib.Topology.Covering.Quotient

/-!
# Lifts of the faces of a diagonal exchange

Let `p : E → S` be the quotient covering map of an action of a group `G` on `E`, and let
`cusp c` be a filter on `E` for every point `c` of a set `C` on which `G` acts: the filters of
two different points are disjoint, `g • cusp c = cusp (g • c)`, and an element of `G` which
fixes two different points of `C` is the identity.  A *lift* of a face of an ideal triangulation
of `S` is a continuous map `L` of the ideal triangle to `E` over the characteristic map of the
face; it *tends to the cusp* `c` *at the vertex* `j` when it tends to `cusp c` as the barycentric
coordinate at `j` tends to `1`.

This file shows that such a lift is determined by two of its cusps, that the lifts of two faces
with a common edge agree along that edge as soon as they tend to the same cusps at its two ends,
and that the two faces of the diagonal exchange of a square
(`Surface.IdealTriangulation.diagonalExchange`) then have lifts to the same space `E`, which
tend to the four cusps of the square.  The cutting and gluing of the lifts of the two old faces
is `Surface.IdealTriangulation.exists_lift_diagonalExchange_fst` and `_snd`.

## Main statements

* `FareySet.eq_of_tendsto_cusp`: two maps to `E` over the same map to `S` which tend to the same
  two cusps are equal.
* `FareySet.lift_eq_of_tendsto_cusp`: a lift of a face is determined by the cusps at two of its
  vertices.
* `FareySet.lift_eq_of_glued`, `FareySet.lift_eq_of_side_eq`: two lifts of faces with a common
  edge, which tend to the same cusps at its ends, agree along it.
* `FareySet.exists_lift_diagonalExchange`: the two faces of a diagonal exchange have lifts, which
  tend to the cusps of the square.
-/

open Surface Surface.DiagonalExchange Filter Topology

namespace FareySet

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G : Type*} [Group G]
  [MulAction G E] {C : Type*} [MulAction G C] {p : E → S} {cusp : C → Filter E}

/-- The neighbourhoods of a vertex of the ideal triangle form a proper filter. -/
theorem neBot_comap_coord (j : Fin 3) :
    (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) j) (𝓝 (1 : ℝ))).NeBot := by
  refine comap_neBot_iff.2 fun t ht => ?_
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 ht
  have hδ0 : 0 < min ε 1 / 2 := by positivity
  have hδ1 : min ε 1 / 2 < 1 := by
    have := min_le_right ε 1
    linarith
  refine ⟨⟨tri j (1 - min ε 1 / 2) (min ε 1 / 2) 0, tri_mem j (by linarith) hδ0.le le_rfl
    (by ring) (by linarith) hδ1 one_pos⟩, hball ?_⟩
  change tri j _ _ _ j ∈ _
  rw [tri_self, Metric.mem_ball, Real.dist_eq,
    show 1 - min ε 1 / 2 - 1 = -(min ε 1 / 2) by ring, abs_neg, abs_of_pos hδ0]
  have := min_le_left ε 1
  linarith

section Covering

variable (hp : IsQuotientCoveringMap p G)
  (hdis : ∀ c d : C, c ≠ d → Disjoint (cusp c) (cusp d))
  (hsmul : ∀ (g : G) (c : C), map (fun e : E => g • e) (cusp c) = cusp (g • c))
  (hfix : ∀ (g : G) (a b : C), a ≠ b → g • a = a → g • b = b → g = 1)

include hp hdis hsmul hfix

/-- Two continuous maps of a connected space to the covering space with the same projection,
which both tend to the cusp `b` along a proper filter and to another cusp `d` along a second
one, are equal: they differ by a deck transformation, which fixes `b` and `d`. -/
theorem eq_of_tendsto_cusp {A : Type*} [TopologicalSpace A] [PreconnectedSpace A] {u v : A → E}
    (hu : Continuous u) (hv : Continuous v) (huv : ∀ x, p (u x) = p (v x)) {l₁ l₂ : Filter A}
    [l₁.NeBot] [l₂.NeBot] {b d : C} (hbd : b ≠ d) (hub : Tendsto u l₁ (cusp b))
    (hvb : Tendsto v l₁ (cusp b)) (hud : Tendsto u l₂ (cusp d)) (hvd : Tendsto v l₂ (cusp d)) :
    u = v := by
  obtain ⟨x₀⟩ : Nonempty A := l₁.nonempty_of_neBot
  obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.mp (huv x₀)
  have hcs := hp.toContinuousConstSMul
  have key : u = fun x => g • v x :=
    hp.isCoveringMap.eq_of_comp_eq hu (hv.const_smul g)
      (funext fun x => by simp only [Function.comp_apply, hp.map_smul, huv x]) x₀ hg.symm
  have hfixc : ∀ {l : Filter A} [l.NeBot] {c : C}, Tendsto u l (cusp c) → Tendsto v l (cusp c) →
      g • c = c := by
    intro l _ c h1 h2
    by_contra hne
    have h3 : Tendsto u l (cusp (g • c)) := by
      rw [key, ← hsmul]
      exact tendsto_map.comp h2
    exact h3.not_tendsto (hdis _ _ hne) h1
  have hg1 : g = 1 := hfix g b d hbd (hfixc hub hvb) (hfixc hud hvd)
  rw [key, hg1]
  exact funext fun x => one_smul G (v x)

/-- **A lift of a face is determined by two of its cusps.**  Two continuous maps of the ideal
triangle to the covering space with the same projection, which tend to the same cusp at the
vertex `k` and to the same cusp, another one, at the vertex `k + 1`, are equal. -/
theorem lift_eq_of_tendsto_cusp {L L' : idealTriangle → E} (hL : Continuous L) (hL' : Continuous L')
    (hLL' : ∀ z, p (L z) = p (L' z)) {k : Fin 3} {v x : C} (hvx : v ≠ x)
    (hv : Tendsto L (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) k) (𝓝 (1 : ℝ))) (cusp v))
    (hv' : Tendsto L' (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) k) (𝓝 (1 : ℝ))) (cusp v))
    (hx : Tendsto L (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (k + 1)) (𝓝 (1 : ℝ)))
      (cusp x))
    (hx' : Tendsto L' (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (k + 1)) (𝓝 (1 : ℝ)))
      (cusp x)) : L = L' :=
  haveI := neBot_comap_coord k
  haveI := neBot_comap_coord (k + 1)
  eq_of_tendsto_cusp hp hdis hsmul hfix hL hL' hLL' hvx hv hv' hx hx'

/-- **Two lifts agree along a common edge.**  Let `L₁` and `L₂` be continuous maps of the ideal
triangle to the covering space, such that a point of the side `k₁` of the first triangle and
the point of the side `k₂` of the second triangle with which it is glued (the two sides being
run through in opposite directions) have the same projection.  If `L₁` tends to the cusps `b`
and `d ≠ b` at the start `k₁` and the end `k₁ + 1` of its side, and `L₂` tends to `d` and `b` at
the start `k₂` and the end `k₂ + 1` of its side, then `L₁` and `L₂` take the same value at glued
points. -/
theorem lift_eq_of_glued {k₁ k₂ : Fin 3} {L₁ L₂ : idealTriangle → E} (hL₁ : Continuous L₁)
    (hL₂ : Continuous L₂)
    (hglue : ∀ x y : idealTriangle, (x : Fin 3 → ℝ) (k₁ + 2) = 0 → (y : Fin 3 → ℝ) (k₂ + 2) = 0 →
      (y : Fin 3 → ℝ) k₂ = (x : Fin 3 → ℝ) (k₁ + 1) →
      (y : Fin 3 → ℝ) (k₂ + 1) = (x : Fin 3 → ℝ) k₁ → p (L₁ x) = p (L₂ y))
    {b d : C} (hbd : b ≠ d)
    (h₁b : Tendsto L₁ (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) k₁) (𝓝 (1 : ℝ)))
      (cusp b))
    (h₁d : Tendsto L₁ (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (k₁ + 1)) (𝓝 (1 : ℝ)))
      (cusp d))
    (h₂d : Tendsto L₂ (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) k₂) (𝓝 (1 : ℝ)))
      (cusp d))
    (h₂b : Tendsto L₂ (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (k₂ + 1)) (𝓝 (1 : ℝ)))
      (cusp b)) :
    ∀ x y : idealTriangle, (x : Fin 3 → ℝ) (k₁ + 2) = 0 → (y : Fin 3 → ℝ) (k₂ + 2) = 0 →
      (y : Fin 3 → ℝ) k₂ = (x : Fin 3 → ℝ) (k₁ + 1) →
      (y : Fin 3 → ℝ) (k₂ + 1) = (x : Fin 3 → ℝ) k₁ → L₁ x = L₂ y := by
  intro x y hx hy h1 h2
  -- the two sides, with the parameter `t` in the open unit interval
  have hmem : ∀ (k : Fin 3) (s t : ℝ), 0 < s → 0 < t → s + t = 1 →
      tri k s t 0 ∈ idealTriangle := fun k s t hs ht hst =>
    tri_mem k hs.le ht.le le_rfl (by linarith) (by linarith) (by linarith) one_pos
  let σ₁ : Set.Ioo (0 : ℝ) 1 → idealTriangle := fun t =>
    ⟨tri k₁ (1 - t) t 0, hmem k₁ _ _ (by linarith [t.2.2]) t.2.1 (by ring)⟩
  let σ₂ : Set.Ioo (0 : ℝ) 1 → idealTriangle := fun t =>
    ⟨tri k₂ t (1 - t) 0, hmem k₂ _ _ t.2.1 (by linarith [t.2.2]) (by ring)⟩
  have hσ₁ : Continuous σ₁ := Continuous.subtype_mk (continuous_tri k₁
    (continuous_const.sub continuous_subtype_val) continuous_subtype_val continuous_const) _
  have hσ₂ : Continuous σ₂ := Continuous.subtype_mk (continuous_tri k₂ continuous_subtype_val
    (continuous_const.sub continuous_subtype_val) continuous_const) _
  have : PreconnectedSpace (Set.Ioo (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ioo
  -- the two ends of the interval
  have h0 : (comap ((↑) : Set.Ioo (0 : ℝ) 1 → ℝ) (𝓝 0)).NeBot :=
    mem_closure_iff_comap_neBot.1 (by
      rw [closure_Ioo zero_ne_one]
      exact Set.left_mem_Icc.2 zero_le_one)
  have h1' : (comap ((↑) : Set.Ioo (0 : ℝ) 1 → ℝ) (𝓝 1)).NeBot :=
    mem_closure_iff_comap_neBot.1 (by
      rw [closure_Ioo zero_ne_one]
      exact Set.right_mem_Icc.2 zero_le_one)
  have ht0 : Tendsto (fun t : Set.Ioo (0 : ℝ) 1 => 1 - (t : ℝ))
      (comap ((↑) : Set.Ioo (0 : ℝ) 1 → ℝ) (𝓝 0)) (𝓝 1) :=
    ((continuous_const.sub continuous_id).tendsto' (0 : ℝ) 1 (by norm_num)).comp tendsto_comap
  have ht1 : Tendsto (fun t : Set.Ioo (0 : ℝ) 1 => (t : ℝ))
      (comap ((↑) : Set.Ioo (0 : ℝ) 1 → ℝ) (𝓝 1)) (𝓝 1) :=
    tendsto_comap
  have key : (fun t => L₁ (σ₁ t)) = fun t => L₂ (σ₂ t) := by
    refine eq_of_tendsto_cusp hp hdis hsmul hfix (hL₁.comp hσ₁) (hL₂.comp hσ₂) (fun t => ?_) hbd
      (l₁ := comap ((↑) : Set.Ioo (0 : ℝ) 1 → ℝ) (𝓝 0))
      (l₂ := comap ((↑) : Set.Ioo (0 : ℝ) 1 → ℝ) (𝓝 1)) (h₁b.comp (tendsto_comap_iff.2 ?_))
      (h₂b.comp (tendsto_comap_iff.2 ?_)) (h₁d.comp (tendsto_comap_iff.2 ?_))
      (h₂d.comp (tendsto_comap_iff.2 ?_))
    · exact hglue (σ₁ t) (σ₂ t) (tri_add_two _ _ _ _) (tri_add_two _ _ _ _)
        ((tri_self _ _ _ _).trans (tri_add_one _ _ _ _).symm)
        ((tri_add_one _ _ _ _).trans (tri_self _ _ _ _).symm)
    · exact ht0.congr fun t => (tri_self k₁ _ _ _).symm
    · exact ht0.congr fun t => (tri_add_one k₂ _ _ _).symm
    · exact ht1.congr fun t => (tri_add_one k₁ _ _ _).symm
    · exact ht1.congr fun t => (tri_self k₂ _ _ _).symm
  -- the two glued points are the points of parameter `x (k₁ + 1)`
  obtain ⟨hx0, hx1⟩ := idealTriangle_pos_of_side x.2 hx
  have hsum := idealTriangle_sum x.2 k₁
  have hsum' := idealTriangle_sum y.2 k₂
  have ht : (x : Fin 3 → ℝ) (k₁ + 1) ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx1, idealTriangle_lt_one x.2 _⟩
  have ex : x = σ₁ ⟨_, ht⟩ := ext_at k₁
    ((tri_self _ _ _ _).trans (by linarith)).symm (tri_add_one _ _ _ _).symm
    (hx.trans (tri_add_two _ _ _ _).symm)
  have ey : y = σ₂ ⟨_, ht⟩ := ext_at k₂ (h1.trans (tri_self _ _ _ _).symm)
    (h2.trans ((tri_add_one _ _ _ _).trans (by linarith)).symm)
    (hy.trans (tri_add_two _ _ _ _).symm)
  rw [ex, ey]
  exact congrFun key ⟨_, ht⟩

/-- **Two lifts of faces agree along a common edge.**  Let the side `k₁` of the face `f₁` and the
side `k₂` of another face `f₂` of an ideal triangulation `T₀` of `S` lie on the same edge.  Let
`L₁` be a lift of `f₁` which tends to the cusps `b` and `d ≠ b` at the vertices `k₁`, `k₁ + 1`,
and `L₂` a lift of `f₂` which tends to `d` and `b` at the vertices `k₂`, `k₂ + 1`.  Then `L₁` and
`L₂` take the same value at any two points of these sides which are glued in `S`. -/
theorem lift_eq_of_side_eq {F ι : Type*} (T₀ : Surface.IdealTriangulation S F ι) {f₁ f₂ : F}
    {k₁ k₂ : Fin 3} (hf : f₁ ≠ f₂) (hd : T₀.side f₁ k₁ = T₀.side f₂ k₂) {b d : C} (hbd : b ≠ d)
    {L₁ L₂ : idealTriangle → E} (hL₁ : Continuous L₁) (hL₂ : Continuous L₂)
    (hpL₁ : ∀ z, p (L₁ z) = T₀.faceMap f₁ z) (hpL₂ : ∀ z, p (L₂ z) = T₀.faceMap f₂ z)
    (h₁b : Tendsto L₁ (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) k₁) (𝓝 (1 : ℝ)))
      (cusp b))
    (h₁d : Tendsto L₁ (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (k₁ + 1)) (𝓝 (1 : ℝ)))
      (cusp d))
    (h₂d : Tendsto L₂ (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) k₂) (𝓝 (1 : ℝ)))
      (cusp d))
    (h₂b : Tendsto L₂ (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (k₂ + 1)) (𝓝 (1 : ℝ)))
      (cusp b)) :
    ∀ x y : idealTriangle, (x : Fin 3 → ℝ) (k₁ + 2) = 0 → (y : Fin 3 → ℝ) (k₂ + 2) = 0 →
      (y : Fin 3 → ℝ) k₂ = (x : Fin 3 → ℝ) (k₁ + 1) →
      (y : Fin 3 → ℝ) (k₂ + 1) = (x : Fin 3 → ℝ) k₁ → L₁ x = L₂ y := by
  refine lift_eq_of_glued hp hdis hsmul hfix hL₁ hL₂ (fun x y hx hy h1 h2 => ?_) hbd h₁b h₁d
    h₂d h₂b
  rw [hpL₁, hpL₂]
  exact congrArg T₀.toHomeomorph (mk_diag_eq hf hd hx hy h1 h2)

/-- **Lifts of the faces of a diagonal exchange.**  Let `T₀` be an ideal triangulation of `S`
in which the side `k₁` of the face `f₁` and the side `k₂` of another face `f₂` lie on the same
edge, so that the two faces form a square with that edge as diagonal.  Let `L₁` be a lift of
`f₁` which tends to the cusps `b`, `d`, `a` at the vertices `k₁`, `k₁ + 1`, `k₁ + 2`, and `L₂` a
lift of `f₂` which tends to the cusps `d`, `b`, `c` at the vertices `k₂`, `k₂ + 1`, `k₂ + 2`, with
`b ≠ d`: the lifted square has the vertices `a`, `b`, `c`, `d` and the diagonal `b d`.  Then the
two faces of the diagonal exchange `T₀.diagonalExchange hf hd` have lifts to the same covering
space: one of `f₁` which tends to the cusps `c`, `a`, `b` at the vertices `k₁`, `k₁ + 1`,
`k₁ + 2`, and one of `f₂` which tends to the cusps `a`, `c`, `d` at the vertices `k₂`, `k₂ + 1`,
`k₂ + 2`; their sides `k₁` and `k₂` are the lifted new diagonal `a c`. -/
theorem exists_lift_diagonalExchange {F ι : Type*} [DecidableEq F]
    (T₀ : Surface.IdealTriangulation S F ι) {f₁ f₂ : F} {k₁ k₂ : Fin 3} (hf : f₁ ≠ f₂)
    (hd : T₀.side f₁ k₁ = T₀.side f₂ k₂) {a b c d : C} (hbd : b ≠ d)
    {L₁ L₂ : idealTriangle → E} (hL₁ : Continuous L₁) (hL₂ : Continuous L₂)
    (hpL₁ : ∀ z, p (L₁ z) = T₀.faceMap f₁ z) (hpL₂ : ∀ z, p (L₂ z) = T₀.faceMap f₂ z)
    (h₁b : Tendsto L₁ (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) k₁) (𝓝 (1 : ℝ)))
      (cusp b))
    (h₁d : Tendsto L₁ (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (k₁ + 1)) (𝓝 (1 : ℝ)))
      (cusp d))
    (h₁a : Tendsto L₁ (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (k₁ + 2)) (𝓝 (1 : ℝ)))
      (cusp a))
    (h₂d : Tendsto L₂ (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) k₂) (𝓝 (1 : ℝ)))
      (cusp d))
    (h₂b : Tendsto L₂ (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (k₂ + 1)) (𝓝 (1 : ℝ)))
      (cusp b))
    (h₂c : Tendsto L₂ (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (k₂ + 2)) (𝓝 (1 : ℝ)))
      (cusp c)) :
    (∃ L : idealTriangle → E, Continuous L ∧
      (∀ z, p (L z) = (T₀.diagonalExchange hf hd).faceMap f₁ z) ∧
      Tendsto L (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) k₁) (𝓝 (1 : ℝ))) (cusp c) ∧
      Tendsto L (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (k₁ + 1)) (𝓝 (1 : ℝ)))
        (cusp a) ∧
      Tendsto L (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (k₁ + 2)) (𝓝 (1 : ℝ)))
        (cusp b)) ∧
    ∃ L : idealTriangle → E, Continuous L ∧
      (∀ z, p (L z) = (T₀.diagonalExchange hf hd).faceMap f₂ z) ∧
      Tendsto L (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) k₂) (𝓝 (1 : ℝ))) (cusp a) ∧
      Tendsto L (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (k₂ + 1)) (𝓝 (1 : ℝ)))
        (cusp c) ∧
      Tendsto L (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (k₂ + 2)) (𝓝 (1 : ℝ)))
        (cusp d) := by
  have hglue := lift_eq_of_side_eq hp hdis hsmul hfix T₀ hf hd hbd hL₁ hL₂ hpL₁ hpL₂ h₁b h₁d h₂d
    h₂b
  exact ⟨T₀.exists_lift_diagonalExchange_fst p hf hd hL₁ hL₂ hpL₁ hpL₂ hglue h₁b h₁a h₂b h₂c,
    T₀.exists_lift_diagonalExchange_snd p hf hd hL₁ hL₂ hpL₁ hpL₂ hglue h₁d h₁a h₂d h₂c⟩

end Covering

end FareySet
