/-
The tetrahedron in coordinates and the changes of the order of its vertices.
-/
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.Degree
import Canon.Lemmas.Triangulation.OrderedGluingSpace

/-!
# Changing the order of the vertices

The coordinates of the open tetrahedron extend to a retraction of `ℝ³` onto the closed one. The
affine map sending a vertex to the height and the others, in order, to the vertices of the base
has the degree of the first such map times `(-1)` to the power of this vertex.

## Main definitions and results

* `Hyperbolic.simplexRetract`, `Hyperbolic.sideMap`
* `Hyperbolic.exists_degree_sideMap`
* `OrderedGluing.eq_of_toSpace_eq_of_pos`, `OrderedGluing.eq_or_side_of_toSpace_eq`
-/

noncomputable section

open Set Topology TopManifold AlgebraicTopology FiniteTypeFoundations.LocalDegree Filter

namespace Hyperbolic

/-- The barycentric coordinates of a point of `ℝ³`. -/
def bary (u : E3) : Fin 4 → ℝ := Fin.cons (1 - ∑ k, u k) fun k => u k

/-- The open tetrahedron is where the barycentric coordinates are positive. -/
theorem mem_openSimplex_iff {u : E3} : u ∈ openSimplex ↔ ∀ k, 0 < bary u k := by
  simp only [openSimplex, mem_ofPred_eq, Fin.forall_fin_succ (n := 3), bary, Fin.cons_zero,
    Fin.cons_succ]
  exact ⟨fun h => ⟨by linarith [h.2], h.1⟩, fun h => ⟨h.2, by linarith [h.1]⟩⟩

/-- The point of the given barycentric coordinates. -/
def ofBary (w : Fin 4 → ℝ) : E3 := WithLp.toLp 2 fun k => w k.succ

/-- The coordinates of the point. -/
theorem bary_ofBary {w : Fin 4 → ℝ} (hw : ∑ k, w k = 1) : bary (ofBary w) = w := by
  refine funext (Fin.cases ?_ fun k => ?_)
  · rw [Fin.sum_univ_succ] at hw
    simp [bary, ofBary]
    linarith
  · simp [bary, ofBary]

/-- The positive parts of the last three coordinates. -/
def posPart3 (u : E3) (k : Fin 3) : ℝ := max (u k) 0

/-- Their sum, if it is at least one. -/
def posTotal (u : E3) : ℝ := max 1 (∑ k, posPart3 u k)

/-- **The retraction onto the closed tetrahedron**, in barycentric coordinates. -/
def simplexRetract : C(E3, stdSimplex ℝ (Fin 4)) :=
  ⟨fun u => ⟨Fin.cons (1 - (∑ k, posPart3 u k) / posTotal u) fun k => posPart3 u k / posTotal u,
    Fin.cases (by
      simp only [Fin.cons_zero, sub_nonneg]
      exact (div_le_one (one_pos.trans_le (le_max_left _ _))).2 (le_max_right _ _))
      (fun k => by
        simp only [Fin.cons_succ]
        exact div_nonneg (le_max_right _ _) (zero_le_one.trans (le_max_left _ _))),
    by rw [Fin.sum_univ_succ]; simp [Finset.sum_div]⟩, by
    refine Continuous.subtype_mk (continuous_pi (Fin.cases ?_ fun k => ?_)) _
    all_goals
      simp only [Fin.cons_zero, Fin.cons_succ, posPart3, posTotal]
    · exact continuous_const.sub ((by fun_prop : Continuous fun u : E3 =>
        ∑ k, max (u k) 0).div₀ (by fun_prop) fun u => (one_pos.trans_le (le_max_left _ _)).ne')
    · exact (by fun_prop : Continuous fun u : E3 => max (u k) 0).div₀ (by fun_prop)
        fun u => (one_pos.trans_le (le_max_left _ _)).ne'⟩

/-- The retraction fixes the closed tetrahedron. -/
theorem simplexRetract_apply {u : E3} (h : ∀ k, 0 ≤ bary u k) (k : Fin 4) :
    simplexRetract u k = bary u k := by
  have hp : ∀ k, posPart3 u k = u k := fun k => max_eq_left (by simpa [bary] using h k.succ)
  have hT : posTotal u = 1 := by
    refine max_eq_left ?_
    simp only [hp]
    simpa [bary] using h 0
  show Fin.cons (α := fun _ => ℝ) _ _ k = _
  simp only [hp, hT, div_one, bary]

/-- On the open tetrahedron the retraction gives the coordinates. -/
theorem simplexRetract_of_mem {u : E3} (h : u ∈ openSimplex) :
    simplexRetract u = openSimplex.toStdSimplex ⟨u, h⟩ :=
  Subtype.ext (funext (simplexRetract_apply fun k => ((mem_openSimplex_iff.1 h) k).le))

/-- Outside the open tetrahedron the retraction reaches the boundary. -/
theorem exists_simplexRetract_eq_zero {u : E3} (h : u ∉ openSimplex) :
    ∃ k, simplexRetract u k = 0 := by
  by_cases h' : ∀ k, 0 < u k
  · refine ⟨0, ?_⟩
    have h1 : (1 : ℝ) ≤ ∑ k, posPart3 u k := by
      simp only [posPart3, fun k => max_eq_left (h' k).le]
      exact not_lt.1 fun hlt => h ⟨h', hlt⟩
    show 1 - (∑ k, posPart3 u k) / posTotal u = 0
    rw [posTotal, max_eq_right h1, div_self (by linarith), sub_self]
  · obtain ⟨k, hk⟩ := not_forall.1 h'
    refine ⟨k.succ, ?_⟩
    show posPart3 u k / posTotal u = 0
    rw [posPart3, max_eq_right (not_lt.1 hk), zero_div]

/-- A point with positive coordinates is the retraction of one of the open tetrahedron. -/
theorem exists_mem_openSimplex {x : stdSimplex ℝ (Fin 4)} (hx : ∀ k, 0 < x k) :
    ∃ u ∈ openSimplex, simplexRetract u = x := by
  have hb : bary (ofBary x) = fun k => x k := bary_ofBary x.2.2
  refine ⟨ofBary x, mem_openSimplex_iff.2 fun k => hb ▸ hx k, Subtype.ext (funext fun k => ?_)⟩
  exact (simplexRetract_apply (fun k => hb ▸ (hx k).le) k).trans (congrFun hb k)

/-- The barycentric coordinates `v₂` at the vertex `i` and `1 - v₀ - v₁ - v₂, v₀, v₁` at the other
vertices in order. -/
def sideWeights (i : Fin 4) (v : E3) : Fin 4 → ℝ :=
  Fin.insertNth i (v 2) ![1 - v 0 - v 1 - v 2, v 0, v 1]

/-- The point with these coordinates. -/
def sideMap (i : Fin 4) (v : E3) : E3 := ofBary (sideWeights i v)

/-- The weights are the coordinates. -/
theorem bary_sideMap (i : Fin 4) (v : E3) : bary (sideMap i v) = sideWeights i v :=
  bary_ofBary (by
    rw [Fin.sum_univ_succAbove _ i]
    simp [sideWeights, Fin.sum_univ_three]
    ring)

/-- The affine map is continuous. -/
theorem continuous_sideMap (i : Fin 4) : Continuous (sideMap i) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
  rcases Fin.eq_self_or_eq_succAbove i k.succ with h | ⟨c, h⟩
  · simp only [h, sideWeights, Fin.insertNth_apply_same]
    exact PiLp.continuous_apply 2 _ 2
  · simp only [h, sideWeights, Fin.insertNth_apply_succAbove]
    fin_cases c <;> simp <;> fun_prop

/-- The affine map is injective. -/
theorem injective_sideMap (i : Fin 4) : Function.Injective (sideMap i) := fun v w h => by
  have h' := congrArg bary h
  rw [bary_sideMap, bary_sideMap] at h'
  have h2 := congrFun h' i
  have h0 := congrFun h' (i.succAbove 1)
  have h1 := congrFun h' (i.succAbove 2)
  simp only [sideWeights, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at h2 h0 h1
  ext k
  fin_cases k <;> first | exact h2 | simpa using h0 | simpa using h1

/-- The exchange of two neighbouring barycentric coordinates. -/
def swapMap (j : Fin 3) (u : E3) : E3 := ofBary fun k => bary u (Equiv.swap j.castSucc j.succ k)

/-- Exchanging moves the height to the next vertex. -/
theorem swapMap_sideMap (j : Fin 3) (v : E3) :
    swapMap j (sideMap j.castSucc v) = sideMap j.succ v := by
  rw [swapMap, bary_sideMap, sideMap]
  congr 1
  funext k
  fin_cases j <;> fin_cases k <;> rfl

/-- Affine coordinates in which an exchange is the reflection. -/
def swapChart (j : Fin 3) : E3 ≃ₜ E3 where
  toFun v := ![!₂[(1 - v 1 - v 2) / 2 + v 0, v 1, v 2], !₂[v 1 + v 0, v 1 - v 0, v 2],
    !₂[v 1, v 2 + v 0, v 2 - v 0]] j
  invFun u := ![!₂[u 0 - (1 - u 1 - u 2) / 2, u 1, u 2], !₂[(u 0 - u 1) / 2, (u 0 + u 1) / 2, u 2],
    !₂[(u 1 - u 2) / 2, u 0, (u 1 + u 2) / 2]] j
  left_inv v := by ext k; fin_cases j <;> fin_cases k <;> simp
  right_inv v := by ext k; fin_cases j <;> fin_cases k <;> simp <;> ring
  continuous_toFun := by
    refine continuous_pi_iff.1 (?_ : Continuous fun v : E3 => (![_, _, _] : Fin 3 → E3)) j
    refine continuous_pi fun c => ?_
    fin_cases c <;> simp <;> refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_) <;>
      fin_cases k <;> simp <;> fun_prop
  continuous_invFun := by
    refine continuous_pi_iff.1 (?_ : Continuous fun v : E3 => (![_, _, _] : Fin 3 → E3)) j
    refine continuous_pi fun c => ?_
    fin_cases c <;> simp <;> refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_) <;>
      fin_cases k <;> simp <;> fun_prop

/-- An exchange has degree `-1`. -/
theorem carries_swapMap (j : Fin 3) (u : E3) :
    Carries stdClass ((-1 : ℤ) • stdClass) (swapMap j) u := by
  refine carries_of_semiconj_reflect (swapChart j) (fun v => ?_) u
  ext k
  fin_cases j <;> fin_cases k <;>
    simp [swapMap, swapChart, ofBary, bary, Fin.sum_univ_three, Equiv.swap_apply_def,
      DoubleModels.reflect_apply_zero, DoubleModels.reflect_apply_of_ne] <;> ring

/-- **The degrees of the affine maps of the sides alternate.** -/
theorem exists_degree_sideMap : ∃ d : ℤ, (d = 1 ∨ d = -1) ∧
    ∀ (i : Fin 4) (v : E3), Carries stdClass ((d * (-1) ^ (i : ℕ)) • stdClass) (sideMap i) v := by
  obtain ⟨d, hd, h⟩ := exists_mapDegree isOpen_univ isPreconnected_univ
    (continuous_sideMap 0).continuousOn (injective_sideMap 0).injOn
  refine ⟨d, hd, fun i => Fin.induction (fun v => by simpa using h v trivial) (fun j ih v => ?_) i⟩
  have := carries_comp_degree (ih v) (carries_swapMap j _)
  rw [show swapMap j ∘ sideMap j.castSucc = sideMap j.succ from funext (swapMap_sideMap j),
    Fin.val_castSucc, mul_assoc, ← pow_succ, ← Fin.val_succ] at this
  exact this

/-- The exchange of the two sides of the base. -/
def flipSide (v : E3) : E3 := !₂[v 0, v 1, -(v 2)]

/-- The exchange of the two sides has degree `-1`. -/
theorem carries_flipSide (v : E3) : Carries stdClass ((-1 : ℤ) • stdClass) flipSide v := by
  refine carries_of_semiconj_reflect
    { toFun := fun v : E3 => !₂[v 2, v 1, v 0]
      invFun := fun v : E3 => !₂[v 2, v 1, v 0]
      left_inv := fun v => by ext k; fin_cases k <;> simp
      right_inv := fun v => by ext k; fin_cases k <;> simp
      continuous_toFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => by
        fin_cases k <;> simp <;> fun_prop)
      continuous_invFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => by
        fin_cases k <;> simp <;> fun_prop) } (fun w => ?_) v
  ext k
  fin_cases k <;>
    simp [flipSide, DoubleModels.reflect_apply_zero, DoubleModels.reflect_apply_of_ne]

end Hyperbolic

namespace OrderedGluing

variable {K : OrderedGluing} {t t' : Fin K.numTet} {x y : stdSimplex ℝ (Fin 4)}

/-- An interior point of a tetrahedron is identified with no other point. -/
theorem eq_of_toSpace_eq_of_pos (hx : ∀ k, 0 < x k) (h : K.toSpace t x = K.toSpace t' y) :
    t' = t ∧ y = x := by
  rw [toSpace_eq_toSpace_iff] at h
  rcases h.cases_head with h | ⟨b, ⟨i, hi, -, -⟩, -⟩
  · exact ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
  · exact absurd hi (hx i).ne'

/-- A point of an open side is identified with no other point but the one of the paired side. -/
theorem eq_or_side_of_toSpace_eq {i : Fin 4} (hi : x i = 0) (hx : ∀ k, k ≠ i → 0 < x k)
    (h : K.toSpace t x = K.toSpace t' y) :
    (t' = t ∧ y = x) ∨ (t' = (K.partner (t, i)).1 ∧ y (K.partner (t, i)).2 = 0 ∧
      ∀ c : Fin 3, y ((K.partner (t, i)).2.succAbove c) = x (i.succAbove c)) := by
  rw [toSpace_eq_toSpace_iff] at h
  suffices key : ∀ {b : Fin K.numTet × stdSimplex ℝ (Fin 4)},
      Relation.ReflTransGen K.GlueStep (t, x) b →
        (b.1 = t ∧ b.2 = x) ∨ (b.1 = (K.partner (t, i)).1 ∧ b.2 (K.partner (t, i)).2 = 0 ∧
          ∀ c : Fin 3, b.2 ((K.partner (t, i)).2.succAbove c) = x (i.succAbove c)) from key h
  intro b hb
  induction hb with
  | refl => exact Or.inl ⟨rfl, rfl⟩
  | @tail b c _ hstep ih =>
    obtain ⟨i', hi', hc1, hc2⟩ := hstep
    rcases ih with ⟨hb1, hb2⟩ | ⟨hb1, hb2, hb3⟩
    · obtain ⟨b1, b2⟩ := b
      dsimp only at hb1 hb2 hi' hc1 hc2
      subst hb1 hb2
      obtain rfl : i' = i := by_contra fun hne => (hx i' hne).ne' hi'
      refine Or.inr ⟨hc1, ?_, hc2⟩
      have e1 := c.2.2.2
      have e2 := b2.2.2
      rw [Fin.sum_univ_succAbove _ (K.partner (b1, i')).2] at e1
      rw [Fin.sum_univ_succAbove _ i'] at e2
      have e3 : ∀ d, c.2.1 ((K.partner (b1, i')).2.succAbove d) = b2.1 (i'.succAbove d) := hc2
      rw [Finset.sum_congr rfl fun d _ => e3 d] at e1
      show c.2.1 _ = 0
      have e4 : b2.1 i' = 0 := hi'
      linarith
    · obtain rfl : i' = (K.partner (t, i)).2 := by
        by_contra hne
        obtain ⟨d, rfl⟩ := Fin.exists_succAbove_eq hne
        exact (hx _ (Fin.succAbove_ne i d)).ne' ((hb3 d).symm.trans hi')
      have hp : K.partner (b.1, (K.partner (t, i)).2) = (t, i) := by
        rw [hb1]; exact K.partner_partner (t, i)
      refine Or.inl ⟨hc1.trans (congrArg Prod.fst hp), Subtype.ext (funext fun d => ?_)⟩
      have e : ∀ k, c.2 (i.succAbove k) = x (i.succAbove k) := fun k => by
        have := hc2 k
        rw [hp] at this
        exact this.trans (hb3 k)
      rcases Fin.eq_self_or_eq_succAbove i d with rfl | ⟨k, rfl⟩
      · have e1 := c.2.2.2
        have e2 := x.2.2
        rw [Fin.sum_univ_succAbove _ d] at e1 e2
        have e3 : ∀ k, c.2.1 (d.succAbove k) = x.1 (d.succAbove k) := e
        rw [Finset.sum_congr rfl fun k _ => e3 k] at e1
        show c.2.1 d = x.1 d
        linarith
      · exact e k

end OrderedGluing
