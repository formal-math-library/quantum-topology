/-
The flags of the theta cellulation of the three-sphere.
-/
import Canon.Lemmas.CombinatorialMap.PlaquetteSystemExamples
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The flags of the theta cellulation

The boundaries of the three faces of the theta graph cellulate the three-sphere by two vertices,
three edges, three discs and two balls. Its barycentric subdivision is the join of the pair of
vertices, a hexagon on the barycentres of the edges and the discs, and the pair of balls. The
tetrahedra are indexed by a vertex, a side of the hexagon and a ball; they are placed in `ℝ⁴`,
the vertices and balls on the first and last axes and the hexagon in the middle plane.

## Main definitions

* `CombinatorialMapB.ThetaSphere.flagEquiv`: flags as vertex, side of the hexagon and ball.
* `CombinatorialMapB.ThetaSphere.flagChange`: the four changes in these terms.
* `CombinatorialMapB.ThetaSphere.position`: the place in `ℝ⁴` of a point of a tetrahedron.

## Main results

* `CombinatorialMapB.ThetaSphere.eq_of_position_eq`: points with one place are identified by the
  changes across the vanishing coordinates.
* `CombinatorialMapB.ThetaSphere.exists_position_eq`: every point of `ℝ⁴` has a place.
-/

namespace CombinatorialMapB.ThetaSphere

/-- A vertex, a side of the hexagon and a ball. -/
abbrev FlagCoord : Type := Bool × Fin 6 × Bool

/-- A flag of the theta cellulation in coordinates. -/
def flagEquiv :
    {x : thetaSphere.SidePoint facialMid (fun _ => 0) // x.2.1 = false} × Bool ≃ FlagCoord where
  toFun
    | (⟨⟨d, false, true, i⟩, _⟩, side) =>
      (decide (3 ≤ (d : ℕ)),
        ![![5, 0], ![1, 2], ![3, 4], ![0, 5], ![2, 1], ![4, 3]] d i,
        decide ((i : ℕ) = 1) == side)
    | (⟨⟨_, false, false, i⟩, _⟩, _) => i.elim0
    | (⟨⟨_, true, _, _⟩, h⟩, _) => nomatch h
  invFun x :=
    let d : Fin 6 := if x.1 then ![3, 4, 4, 5, 5, 3] x.2.1 else ![0, 1, 1, 2, 2, 0] x.2.1
    let i : Fin 2 := if x.1 then ![0, 1, 0, 1, 0, 1] x.2.1 else ![1, 0, 1, 0, 1, 0] x.2.1
    (⟨⟨d, false, true, i⟩, rfl⟩, decide ((i : ℕ) = 1) == x.2.2)
  left_inv := by decide
  right_inv := by decide

/-- The four changes in coordinates: of the vertex, along either of the two sides next to a side
of the hexagon, and of the ball. -/
def flagChange (i : Fin 4) (x : FlagCoord) : FlagCoord :=
  ![(!x.1, x.2), (x.1, ![1, 0, 3, 2, 5, 4] x.2.1, x.2.2), (x.1, ![5, 2, 1, 4, 3, 0] x.2.1, x.2.2),
    (x.1, x.2.1, !x.2.2)] i

/-- The entry of a flag: its vertex, edge, disc or ball, by number. -/
def flagEntry (i : Fin 4) (x : FlagCoord) : Fin 3 :=
  ![bif x.1 then 1 else 0, ![0, 1, 1, 2, 2, 0] x.2.1, ![0, 0, 1, 1, 2, 2] x.2.1,
    bif x.2.2 then 1 else 0] i

/-- Only the change of an entry changes it. -/
theorem flagEntry_flagChange : ∀ i j : Fin 4, i ≠ j → ∀ x,
    flagEntry j (flagChange i x) = flagEntry j x := by
  decide

/-- The vertex `i` of the standard tetrahedron. -/
noncomputable def tetrahedronCorner (i : Fin 4) : stdSimplex ℝ (Fin 4) :=
  ⟨Pi.single i 1, single_mem_stdSimplex ℝ i⟩

/-- A corner of the tetrahedron vanishes in the other coordinates. -/
theorem tetrahedronCorner_apply_ne {i j : Fin 4} (h : j ≠ i) :
    (tetrahedronCorner i : Fin 4 → ℝ) j = 0 :=
  Pi.single_eq_of_ne h 1

/-- The `i`th corner of the tetrahedron has coordinate `1` at `i`. -/
theorem tetrahedronCorner_apply_self (i : Fin 4) : (tetrahedronCorner i : Fin 4 → ℝ) i = 1 :=
  Pi.single_eq_same i 1

/-- The point of `ℝ⁴` with barycentric coordinates `t` in the tetrahedron of `x`. -/
def position (x : FlagCoord) (t : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![(bif x.1 then -1 else 1) * t 0,
    ![t 1 + t 2, t 2, -t 2, -t 1 - t 2, -t 1, t 1] x.2.1,
    ![t 2, t 1 + t 2, t 1, -t 1, -t 1 - t 2, -t 2] x.2.1,
    (bif x.2.2 then -1 else 1) * t 3]

/-- Two points of the hexagon coincide on one side, on a shared end, or in the middle. -/
theorem hexagon_eq {k l : Fin 6} {s₁ s₂ t₁ t₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (ht₁ : 0 ≤ t₁)
    (ht₂ : 0 ≤ t₂)
    (ha : ![s₁ + s₂, s₂, -s₂, -s₁ - s₂, -s₁, s₁] k = ![t₁ + t₂, t₂, -t₂, -t₁ - t₂, -t₁, t₁] l)
    (hb : ![s₂, s₁ + s₂, s₁, -s₁, -s₁ - s₂, -s₂] k = ![t₂, t₁ + t₂, t₁, -t₁, -t₁ - t₂, -t₂] l) :
    (s₁ = t₁ ∧ s₂ = t₂) ∧
      (k = l ∨ (l = ![1, 0, 3, 2, 5, 4] k ∧ s₁ = 0) ∨ (l = ![5, 2, 1, 4, 3, 0] k ∧ s₂ = 0) ∨
        (s₁ = 0 ∧ s₂ = 0)) := by
  fin_cases k <;> fin_cases l <;> simp at ha hb <;> refine ⟨⟨by linarith, by linarith⟩, ?_⟩ <;>
    first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl ⟨rfl, by linarith⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨rfl, by linarith⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith⟩))

/-- Equal signed nonnegative numbers have equal size, and equal signs unless both are zero. -/
theorem eq_of_sign_eq {v w : Bool} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : (bif v then -1 else 1) * s = (bif w then -1 else 1) * t) :
    s = t ∧ (v = w ∨ (w = !v ∧ s = 0)) := by
  cases v <;> cases w <;> simp at h ⊢
  · linarith
  · constructor <;> linarith
  · constructor <;> linarith
  · linarith

/-- Points of the tetrahedra with one place have the same coordinates and are identified by
whatever is invariant under the changes across vanishing coordinates. -/
theorem eq_of_position_eq {A : Type*} {s t : Fin 4 → ℝ} (hs : ∀ i, 0 ≤ s i) (ht : ∀ i, 0 ≤ t i)
    {x y : FlagCoord} (h : position x s = position y t) :
    s = t ∧ ∀ c : FlagCoord → A, (∀ i z, s i = 0 → c z = c (flagChange i z)) → c x = c y := by
  obtain ⟨v, k, b⟩ := x
  obtain ⟨w, l, b'⟩ := y
  have e₀ := eq_of_sign_eq (hs 0) (ht 0) (congrFun h 0)
  have e₃ := eq_of_sign_eq (hs 3) (ht 3) (congrFun h 3)
  have e₁ := hexagon_eq (k := k) (l := l) (hs 1) (hs 2) (ht 1) (ht 2) (congrFun h 1) (congrFun h 2)
  refine ⟨funext fun i => by fin_cases i; exacts [e₀.1, e₁.1.1, e₁.1.2, e₃.1], fun c hc => ?_⟩
  have hv : c (v, k, b) = c (w, k, b) := by
    rcases e₀.2 with rfl | ⟨rfl, h0⟩
    exacts [rfl, hc 0 (v, k, b) h0]
  have hb : c (w, k, b) = c (w, k, b') := by
    rcases e₃.2 with rfl | ⟨rfl, h0⟩
    exacts [rfl, hc 3 (w, k, b) h0]
  refine hv.trans (hb.trans ?_)
  rcases e₁.2 with rfl | ⟨rfl, h0⟩ | ⟨rfl, h0⟩ | ⟨h1, h2⟩
  · rfl
  · exact hc 1 (w, k, b') h0
  · exact hc 2 (w, k, b') h0
  · have q₀ : c (w, 0, b') = c (w, 1, b') := hc 1 (w, 0, b') h1
    have q₁ : c (w, 1, b') = c (w, 2, b') := hc 2 (w, 1, b') h2
    have q₂ : c (w, 2, b') = c (w, 3, b') := hc 1 (w, 2, b') h1
    have q₃ : c (w, 3, b') = c (w, 4, b') := hc 2 (w, 3, b') h2
    have q₄ : c (w, 4, b') = c (w, 5, b') := hc 1 (w, 4, b') h1
    have key : ∀ m, c (w, m, b') = c (w, 0, b') := by
      intro m
      fin_cases m <;> simp [q₀, q₁, q₂, q₃, q₄]
    exact (key k).trans (key l).symm

/-- A change keeps the place of a point on the facet opposite to the changed entry. -/
theorem position_flagChange {i : Fin 4} {t : Fin 4 → ℝ} (h : t i = 0) (x : FlagCoord) :
    position (flagChange i x) t = position x t := by
  obtain ⟨v, k, b⟩ := x
  fin_cases i <;> simp at h <;> cases v <;> cases b <;> fin_cases k <;>
    simp [position, flagChange, h]

/-- The place of the corner of an entry. -/
def cornerPlace : Fin 4 → Fin 3 → Fin 4 → ℝ :=
  ![![![1, 0, 0, 0], ![-1, 0, 0, 0], 0],
    ![![0, 1, 0, 0], ![0, 0, 1, 0], ![0, -1, -1, 0]],
    ![![0, 1, 1, 0], ![0, -1, 0, 0], ![0, 0, -1, 0]],
    ![![0, 0, 0, 1], ![0, 0, 0, -1], 0]]

/-- The place of a corner depends only on the entry there. -/
theorem position_tetrahedronCorner (i : Fin 4) (x : FlagCoord) :
    position x (tetrahedronCorner i : Fin 4 → ℝ) = cornerPlace i (flagEntry i x) := by
  obtain ⟨v, k, b⟩ := x
  have h : ((tetrahedronCorner i : stdSimplex ℝ (Fin 4)) : Fin 4 → ℝ) =
      fun j => if j = i then 1 else 0 := funext fun j => Pi.single_apply i 1 j
  rw [h]
  funext j
  fin_cases i
  · cases v <;> fin_cases j <;> fin_cases k <;> simp [position, cornerPlace, flagEntry]
  · fin_cases k <;> fin_cases j <;> simp [position, cornerPlace, flagEntry]
  · fin_cases k <;> fin_cases j <;> simp [position, cornerPlace, flagEntry]
  · cases b <;> fin_cases j <;> fin_cases k <;> simp [position, cornerPlace, flagEntry]

/-- Every real number is a signed nonnegative number. -/
theorem exists_sign (a : ℝ) : ∃ v : Bool, ∃ t : ℝ, 0 ≤ t ∧ (bif v then -1 else 1) * t = a := by
  rcases le_total 0 a with h | h
  exacts [⟨false, a, h, one_mul a⟩, ⟨true, -a, neg_nonneg.2 h, by simp⟩]

/-- The sides of the hexagon span the plane. -/
theorem exists_hexagon (a b : ℝ) : ∃ k : Fin 6, ∃ t₁ t₂ : ℝ, 0 ≤ t₁ ∧ 0 ≤ t₂ ∧
    ![t₁ + t₂, t₂, -t₂, -t₁ - t₂, -t₁, t₁] k = a ∧
      ![t₂, t₁ + t₂, t₁, -t₁, -t₁ - t₂, -t₂] k = b := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rcases le_total b a with h | h
    · exact ⟨0, a - b, b, sub_nonneg.2 h, hb, by simp, by simp⟩
    · exact ⟨1, b - a, a, sub_nonneg.2 h, ha, by simp, by simp⟩
  · exact ⟨5, a, -b, ha, neg_nonneg.2 hb, by simp, by simp⟩
  · exact ⟨2, b, -a, hb, neg_nonneg.2 ha, by simp, by simp⟩
  · rcases le_total a b with h | h
    · exact ⟨3, -b, b - a, neg_nonneg.2 hb, sub_nonneg.2 h, by simp, by simp⟩
    · exact ⟨4, -a, a - b, neg_nonneg.2 ha, sub_nonneg.2 h, by simp, by simp⟩

/-- Every point of `ℝ⁴` is the place of non-negative coordinates in some tetrahedron. -/
theorem exists_position_eq (p : Fin 4 → ℝ) :
    ∃ x t, (∀ i, 0 ≤ t i) ∧ position x t = p := by
  obtain ⟨v, t₀, h₀, e₀⟩ := exists_sign (p 0)
  obtain ⟨k, t₁, t₂, h₁, h₂, e₁, e₂⟩ := exists_hexagon (p 1) (p 2)
  obtain ⟨b, t₃, h₃, e₃⟩ := exists_sign (p 3)
  refine ⟨(v, k, b), ![t₀, t₁, t₂, t₃], fun i => by fin_cases i; exacts [h₀, h₁, h₂, h₃], ?_⟩
  funext j
  fin_cases j
  exacts [e₀, e₁, e₂, e₃]

/-- The place in a flag's tetrahedron is homogeneous in the barycentric coordinates. -/
theorem position_smul (c : ℝ) (x : FlagCoord) (t : Fin 4 → ℝ) :
    position x (c • t) = c • position x t := by
  obtain ⟨v, k, b⟩ := x
  funext j
  fin_cases j <;> fin_cases k <;> simp [position] <;> ring

/-- A point of a flag's tetrahedron is never the origin. -/
theorem position_ne_zero (x : FlagCoord) (t : stdSimplex ℝ (Fin 4)) :
    position x (t : Fin 4 → ℝ) ≠ 0 := fun h => by
  have h0 : position x (t : Fin 4 → ℝ) = position x 0 := by
    rw [h, ← zero_smul ℝ (0 : Fin 4 → ℝ), position_smul]
    simp
  have ht := (eq_of_position_eq (A := Unit) (stdSimplex.zero_le t) (fun _ => le_rfl) h0).1
  have := stdSimplex.sum_eq_one t
  simp [ht] at this

/-- The place pushed out radially onto the round sphere. -/
noncomputable def spherePosition (x : FlagCoord) (t : stdSimplex ℝ (Fin 4)) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨‖WithLp.toLp 2 (position x (t : Fin 4 → ℝ))‖⁻¹ • WithLp.toLp 2 (position x (t : Fin 4 → ℝ)), by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀]
    simpa using position_ne_zero x t⟩

/-- The place on the sphere depends continuously on the barycentric coordinates. -/
theorem continuous_spherePosition (x : FlagCoord) : Continuous (spherePosition x) := by
  have hp : Continuous fun t : stdSimplex ℝ (Fin 4) =>
      WithLp.toLp 2 (position x (t : Fin 4 → ℝ)) := by
    have h : Continuous fun t : Fin 4 → ℝ => position x t := by
      obtain ⟨v, k, b⟩ := x
      refine continuous_pi fun j => ?_
      fin_cases j <;> fin_cases k <;> simp [position] <;> fun_prop
    exact (PiLp.continuous_toLp 2 _).comp (h.comp continuous_subtype_val)
  refine Continuous.subtype_mk ((hp.norm.inv₀ fun t => ?_).smul hp) _
  simpa using position_ne_zero x t

/-- Where coordinate `i` vanishes, changing the flag at `i` does not move the place. -/
theorem spherePosition_flagChange {i : Fin 4} {t : stdSimplex ℝ (Fin 4)}
    (h : (t : Fin 4 → ℝ) i = 0) (x : FlagCoord) :
    spherePosition (flagChange i x) t = spherePosition x t := by
  apply Subtype.ext
  simp only [spherePosition, position_flagChange h x]

/-- Points with one place on the sphere are identified by whatever is invariant under the changes
across vanishing coordinates. -/
theorem eq_of_spherePosition_eq {A : Type*} {x y : FlagCoord} {s t : stdSimplex ℝ (Fin 4)}
    (h : spherePosition x s = spherePosition y t) :
    s = t ∧ ∀ c : FlagCoord → A,
      (∀ i z, (s : Fin 4 → ℝ) i = 0 → c z = c (flagChange i z)) → c x = c y := by
  have hv := congrArg WithLp.ofLp (congrArg Subtype.val h)
  simp only [spherePosition, WithLp.ofLp_smul] at hv
  set a := ‖WithLp.toLp 2 (position x (s : Fin 4 → ℝ))‖⁻¹ with ha
  set b := ‖WithLp.toLp 2 (position y (t : Fin 4 → ℝ))‖⁻¹ with hb
  have ha0 : 0 < a := inv_pos.2 (norm_pos_iff.2 (by simpa using position_ne_zero x s))
  have hb0 : 0 < b := inv_pos.2 (norm_pos_iff.2 (by simpa using position_ne_zero y t))
  rw [← position_smul, ← position_smul] at hv
  obtain ⟨hst, hc⟩ := eq_of_position_eq (A := A) (fun i => mul_nonneg ha0.le (stdSimplex.zero_le s i))
    (fun i => mul_nonneg hb0.le (stdSimplex.zero_le t i)) hv
  have hab : a = b := by
    have hsum : ∑ i, a * (s : Fin 4 → ℝ) i = ∑ i, b * (t : Fin 4 → ℝ) i :=
      Finset.sum_congr rfl fun i _ => congrFun hst i
    rwa [← Finset.mul_sum, ← Finset.mul_sum, stdSimplex.sum_eq_one s, stdSimplex.sum_eq_one t, mul_one, mul_one] at hsum
  refine ⟨Subtype.ext (funext fun i => mul_left_cancel₀ ha0.ne' ?_), fun c h' => hc c fun i z hi =>
    h' i z ((mul_eq_zero.1 hi).resolve_left ha0.ne')⟩
  exact (congrFun hst i).trans (by rw [hab]; rfl)

/-- Every point of the sphere is a place. -/
theorem exists_spherePosition_eq (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ∃ x t, spherePosition x t = p := by
  obtain ⟨x, t, ht, he⟩ := exists_position_eq (WithLp.ofLp p.1)
  have hp : ‖p.1‖ = 1 := mem_sphere_zero_iff_norm.1 p.2
  have hS : 0 < ∑ i, t i := by
    refine (Finset.sum_nonneg fun i _ => ht i).lt_of_ne fun h0 => ?_
    have ht0 : t = 0 := funext fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => ht i).1 h0.symm i (Finset.mem_univ i)
    rw [ht0, ← zero_smul ℝ (0 : Fin 4 → ℝ), position_smul, zero_smul] at he
    have : p.1 = 0 := by simpa using congrArg (WithLp.toLp 2) he.symm
    rw [this, norm_zero] at hp
    exact zero_ne_one hp
  refine ⟨x, ⟨(∑ i, t i)⁻¹ • t, fun i => mul_nonneg (inv_pos.2 hS).le (ht i), by
    simp [← Finset.mul_sum, inv_mul_cancel₀ hS.ne']⟩, Subtype.ext ?_⟩
  change ‖WithLp.toLp 2 (position x ((∑ i, t i)⁻¹ • t))‖⁻¹ •
    WithLp.toLp 2 (position x ((∑ i, t i)⁻¹ • t)) = p.1
  simp only [position_smul, he, WithLp.toLp_smul, WithLp.toLp_ofLp, norm_smul,
    norm_inv, Real.norm_of_nonneg hS.le, hp, mul_one, inv_inv, smul_smul,
    mul_inv_cancel₀ hS.ne', one_smul]

end CombinatorialMapB.ThetaSphere
