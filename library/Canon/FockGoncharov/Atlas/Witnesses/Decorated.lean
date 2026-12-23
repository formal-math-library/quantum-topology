import Canon.FockGoncharov.Atlas.Witnesses.Framed

/-!
# Twisted decorated local systems on a trivalent ribbon graph

The coordinate of an edge of a twisted decorated `SL₂`-local system is the area of the vectors of
the two holes beside the edge. When the coordinates are not zero, they determine the system, they
can be any non-zero numbers, and a flip changes them by `FockGoncharov.aFlip`. The lines spanned by
the vectors are the flags of a framed local system.

## Main definitions and statements

* `FockGoncharov.AtlasSanity.DecoratedSystem`: the systems, with
  `FockGoncharov.AtlasSanity.DecoratedSystem.coordinate`.
* `FockGoncharov.AtlasSanity.DecoratedSystem.coordinate_flip`: the coordinates after a flip.
* `FockGoncharov.AtlasSanity.DecoratedSystem.exists_coordinate_eq`,
  `FockGoncharov.AtlasSanity.DecoratedSystem.isIsomorphic_iff`: the systems with given coordinates.
* `FockGoncharov.AtlasSanity.DecoratedSystem.framed`: the framed local system.
-/

open Matrix Projectivization
open scoped MatrixGroups

namespace FockGoncharov.AtlasSanity

variable {K : Type*} [Field K] {E : Type*} {Γ : TrivalentRibbonGraph E}

/-- The action of `SL₂` on the plane. -/
theorem smul_apply (g : SL(2, K)) (v : Fin 2 → K) (i : Fin 2) :
    (g • v) i = g.1 i 0 * v 0 + g.1 i 1 * v 1 := by
  simp only [Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec, mulVec, dotProduct,
    Fin.sum_univ_two]

/-- The area form is invariant under `SL₂`. -/
theorem area_smul (g : SL(2, K)) (v w : Fin 2 → K) : area (g • v) (g • w) = area v w := by
  have h := g.2
  rw [det_fin_two] at h
  simp only [area, smul_apply]
  linear_combination (v 0 * w 1 - v 1 * w 0) * h

/-- The area with the opposite of a vector. -/
theorem area_neg_left (v w : Fin 2 → K) : area (-v) w = -area v w := by
  simp only [area, Pi.neg_apply]
  ring

/-- Two bases of the same area are exchanged by an element of `SL₂`. -/
theorem exists_smul_eq {u v u' v' : Fin 2 → K} (h0 : area u v ≠ 0)
    (h : area u v = area u' v') : ∃ g : SL(2, K), g • u = u' ∧ g • v = v' := by
  have e : area u v = u 0 * v 1 - u 1 * v 0 := rfl
  have hdet : (!![(v 1 * u' 0 - u 1 * v' 0) / area u v, (u 0 * v' 0 - v 0 * u' 0) / area u v;
      (v 1 * u' 1 - u 1 * v' 1) / area u v, (u 0 * v' 1 - v 0 * u' 1) / area u v]).det = 1 := by
    rw [det_fin_two_of, ← mul_div_mul_comm, ← mul_div_mul_comm, ← sub_div,
      div_eq_one_iff_eq (mul_ne_zero h0 h0)]
    nth_rw 2 [h]
    simp only [area]
    ring
  refine ⟨⟨_, hdet⟩, funext fun i => (smul_apply _ _ _).trans ?_,
    funext fun i => (smul_apply _ _ _).trans ?_⟩ <;> fin_cases i <;> simp <;> field_simp <;>
    rw [e] <;> ring

/-- An element of `SL₂` is determined by the images of a basis. -/
theorem eq_of_smul_eq {u v : Fin 2 → K} (h0 : area u v ≠ 0) {g g' : SL(2, K)}
    (hu : g • u = g' • u) (hv : g • v = g' • v) : g = g' := by
  have key : ∀ i, g.1 i 0 = g'.1 i 0 ∧ g.1 i 1 = g'.1 i 1 := by
    intro i
    have h1 := congrFun hu i
    have h2 := congrFun hv i
    rw [smul_apply, smul_apply] at h1 h2
    constructor
    · refine mul_right_cancel₀ h0 ?_
      simp only [area]
      linear_combination v 1 * h1 - u 1 * h2
    · refine mul_right_cancel₀ h0 ?_
      simp only [area]
      linear_combination u 0 * h2 - v 0 * h1
  ext i j
  fin_cases j
  · exact (key i).1
  · exact (key i).2

/-- A vector is determined by its areas with a basis. -/
theorem eq_of_area_eq {u w v v' : Fin 2 → K} (h0 : area u w ≠ 0) (hu : area u v = area u v')
    (hw : area w v = area w v') : v = v' := by
  simp only [area] at hu hw
  refine funext (Fin.forall_fin_two.2 ⟨mul_left_cancel₀ h0 ?_, mul_left_cancel₀ h0 ?_⟩) <;>
    simp only [area]
  · linear_combination w 0 * hu - u 0 * hw
  · linear_combination w 1 * hu - u 1 * hw

/-- The central element `-1` of `SL₂`. -/
def minusOne (K : Type*) [Field K] : Subgroup.center SL(2, K) :=
  ⟨-1, Subgroup.mem_center_iff.2 fun g => by simp⟩

theorem minusOne_smul (v : Fin 2 → K) : (minusOne K : SL(2, K)) • v = -v := by
  funext i
  rw [smul_apply]
  fin_cases i <;> simp [minusOne]

/-- A twisted decorated `SL₂`-local system on the trivalent ribbon graph `Γ`: a twisted
`SL₂`-local system with an invariant vector of the plane at every hole. -/
abbrev DecoratedSystem (Γ : TrivalentRibbonGraph E) (K : Type*) [Field K] : Type _ :=
  FlaggedSystem Γ SL(2, K) (Fin 2 → K) (minusOne K)

namespace DecoratedSystem

open FockGoncharov.TrivalentRibbonGraph RibbonGraphSanity FlipSanity FlaggedSystem

variable (L : DecoratedSystem Γ K)

/-- The area of the vectors of the two holes beside the oriented edge `d`, in the fibre at its
start: first the hole on the right, then the hole on the left. -/
def edgeArea (d : E × Bool) : K :=
  area (L.flag (Γ.rot (Γ.rot d))) (L.flag d)

/-- The coordinate of an edge, the area of the vectors of the two holes beside it. -/
def coordinate (e : E) : K :=
  L.edgeArea (e, false)

theorem transport_otherEnd_smul (d : E × Bool) (v : Fin 2 → K) :
    L.transport (otherEnd d) • L.transport d • v = -v := by
  rw [smul_smul, L.transport_otherEnd, minusOne_smul]

/-- The vector of the hole on the right of an oriented edge changes its sign along the edge. -/
theorem transport_smul_flag_rot_rot (d : E × Bool) :
    L.transport d • L.flag (Γ.rot (Γ.rot d)) = -L.flag (otherEnd d) := by
  have h := L.transport_otherEnd_smul (otherEnd d) (L.flag (otherEnd d))
  rwa [otherEnd_otherEnd, L.transport_smul_flag_otherEnd] at h

/-- The area does not depend on the end at which it is taken. -/
theorem edgeArea_otherEnd (d : E × Bool) : L.edgeArea (otherEnd d) = L.edgeArea d := by
  rw [edgeArea, edgeArea, ← area_smul (L.transport d) (L.flag (Γ.rot (Γ.rot d))),
    transport_smul_flag_rot_rot, ← L.flag_left, area_neg_left, ← area_comm, ← rot_left Γ d,
    Γ.rot_rot_rot]

theorem edgeArea_eq (d : E × Bool) : L.edgeArea d = L.coordinate d.1 := by
  obtain ⟨e, b⟩ := d
  cases b
  · rfl
  · exact L.edgeArea_otherEnd (e, false)

/-- The coordinates of the four other edges at the vertices of an edge, as areas of the vectors of
the four holes around it in the fibre at its first vertex. -/
theorem coordinate_sides (e : E) :
    L.coordinate (Γ.rot (e, false)).1 = area (L.flag (e, false)) (L.flag (Γ.rot (e, false))) ∧
      L.coordinate (Γ.rot (Γ.rot (e, false))).1 =
        area (L.flag (Γ.rot (e, false))) (L.flag (Γ.rot (Γ.rot (e, false)))) ∧
      L.coordinate (Γ.rot (e, true)).1 = area (L.flag (Γ.rot (Γ.rot (e, false))))
        (L.transport (e, true) • L.flag (Γ.rot (e, true))) ∧
      L.coordinate (Γ.rot (Γ.rot (e, true))).1 =
        area (L.flag (e, false)) (L.transport (e, true) • L.flag (Γ.rot (e, true))) := by
  have h1 : L.transport (e, true) • L.flag (e, true) = L.flag (Γ.rot (Γ.rot (e, false))) :=
    L.transport_smul_flag_otherEnd (e, false)
  have h2 : L.transport (e, false) • L.flag (e, false) = L.flag (Γ.rot (Γ.rot (e, true))) :=
    L.transport_smul_flag_otherEnd (e, true)
  have h3 : L.transport (e, true) • L.transport (e, false) • L.flag (e, false) =
      -L.flag (e, false) := L.transport_otherEnd_smul (e, false) _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← edgeArea_eq, edgeArea, Γ.rot_rot_rot]
  · rw [← edgeArea_eq, edgeArea, Γ.rot_rot_rot]
  · rw [← edgeArea_eq, edgeArea, Γ.rot_rot_rot, ← h1, area_smul]
  · rw [← edgeArea_eq, edgeArea, Γ.rot_rot_rot, ← h2, ← area_smul (L.transport (e, true)), h3,
      area_comm, area_neg_left, neg_neg]

/-- There are vectors at the corners of the vertices with given non-zero areas. -/
theorem exists_area_eq (Γ : TrivalentRibbonGraph E) (a : E → K) (ha : ∀ e, a e ≠ 0) :
    ∃ v : E × Bool → Fin 2 → K, ∀ d, area (v (Γ.rot (Γ.rot d))) (v d) = a d.1 := by
  obtain ⟨n, hn⟩ := exists_position Γ
  refine ⟨fun d => if n d = 0 then ![1, 0] else if n d = 1 then ![0, a d.1]
    else ![-a d.1 / a (Γ.rot (Γ.rot d)).1, -a (Γ.rot d).1], fun d => ?_⟩
  simp only [hn, Γ.rot_rot_rot]
  have h := ha (Γ.rot (Γ.rot d)).1
  rcases (by decide : ∀ i : ZMod 3, i = 0 ∨ i = 1 ∨ i = 2) (n d) with e | e | e <;>
    simp +decide [e, area]
  field_simp

/-- **Every family of non-zero numbers is the family of coordinates of a twisted decorated local
system.** -/
theorem exists_coordinate_eq (Γ : TrivalentRibbonGraph E) (a : E → K) (ha : ∀ e, a e ≠ 0) :
    ∃ L : DecoratedSystem Γ K, L.coordinate = a := by
  obtain ⟨v, hv⟩ := exists_area_eq Γ a ha
  have hl : ∀ d, Γ.left d = Γ.rot (Γ.rot (otherEnd d)) := fun d =>
    (left_eq_iff Γ _ _).2 (Γ.rot_rot_rot _)
  have h0 : ∀ d, area (v (Γ.rot (Γ.rot d))) (v d) ≠ 0 := fun d => (hv d).symm ▸ ha d.1
  have h : ∀ d, ∃ g : SL(2, K), g • v (Γ.rot (Γ.rot d)) = -v (otherEnd d) ∧
      g • v d = v (Γ.left d) := fun d => exists_smul_eq (h0 d) (by
    rw [hv, area_neg_left, ← area_comm, hl, hv]
    rfl)
  choose g hg hg' using h
  refine ⟨⟨g, fun d => eq_of_smul_eq (h0 d) ?_ ?_, v, fun d => (hg' d).symm⟩,
    funext fun e => hv (e, false)⟩
  · rw [mul_smul, hg, smul_neg, hg', hl, otherEnd_otherEnd, minusOne_smul]
  · rw [mul_smul, hg', hl, hg, otherEnd_otherEnd, minusOne_smul]

/-- An isomorphism at one vertex: an element that carries the vectors of the three holes there to
those of another system with the same coordinates. -/
theorem exists_smul_flag_eq {L L' : DecoratedSystem Γ K} (h : ∀ e, L.coordinate e ≠ 0)
    (h' : L'.coordinate = L.coordinate) (d : E × Bool) :
    ∃ g : SL(2, K), g • L.flag d = L'.flag d ∧ g • L.flag (Γ.rot d) = L'.flag (Γ.rot d) ∧
      g • L.flag (Γ.rot (Γ.rot d)) = L'.flag (Γ.rot (Γ.rot d)) := by
  have e0 : ∀ d, L'.edgeArea d = L.edgeArea d := fun d => by rw [edgeArea_eq, edgeArea_eq, h']
  have h0 : ∀ d, L.edgeArea d ≠ 0 := fun d => by rw [edgeArea_eq]; exact h d.1
  obtain ⟨g, h2, h1⟩ := exists_smul_eq (h0 d) (e0 d).symm
  have e1 := e0 (Γ.rot d)
  have e2 := e0 (Γ.rot (Γ.rot d))
  rw [edgeArea, edgeArea, Γ.rot_rot_rot] at e1 e2
  refine ⟨g, h1, eq_of_area_eq ((e0 d).symm ▸ h0 d) ?_ ?_, h2⟩
  · rw [← h2, area_smul, area_comm, ← e2, ← area_comm, h2]
  · rw [← h1, area_smul, ← e1, h1]

/-- **A twisted decorated local system with non-zero coordinates is determined by them up to
isomorphism.** -/
theorem isIsomorphic_iff (L' : DecoratedSystem Γ K) (h : ∀ e, L.coordinate e ≠ 0) :
    L.IsIsomorphic L' ↔ L'.coordinate = L.coordinate := by
  constructor
  · rintro ⟨η, h1, -, h3⟩
    funext e
    rw [coordinate, edgeArea, h3, h3, h1, h1, area_smul]
    rfl
  · intro h'
    choose η h0 h1 h2 using exists_smul_flag_eq h h'
    have hA : ∀ d, area (L.flag (Γ.rot (Γ.rot d))) (L.flag d) ≠ 0 := fun d => by
      rw [← edgeArea, edgeArea_eq]
      exact h d.1
    have hη : ∀ d, η (Γ.rot d) = η d := fun d => by
      refine eq_of_smul_eq (hA (Γ.rot d)) ?_ ?_
      · rw [h2, Γ.rot_rot_rot, h0]
      · rw [h0, h1]
    have hη' : ∀ d, η (Γ.left d) = η (otherEnd d) := fun d => by rw [← hη (Γ.left d), rot_left]
    refine ⟨η, hη, fun d => eq_mul_inv_of_mul_eq (eq_of_smul_eq (hA d) ?_ ?_), fun d => (h0 d).symm⟩
    · rw [mul_smul, h2, transport_smul_flag_rot_rot, mul_smul, transport_smul_flag_rot_rot,
        smul_neg, h0]
    · rw [mul_smul, h0, ← L'.flag_left, mul_smul, ← L.flag_left, ← hη', h0]

/-- The vectors of the holes are not zero when the coordinates are not zero. -/
theorem flag_ne_zero (h : ∀ e, L.coordinate e ≠ 0) (d : E × Bool) : L.flag d ≠ 0 := by
  intro h0
  refine h d.1 ?_
  rw [← edgeArea_eq, edgeArea, h0]
  simp [area]

/-- The framed `PGL₂`-local system of a twisted decorated `SL₂`-local system without zero vectors:
the same transport up to sign, and at every hole the line spanned by its vector. -/
def framed (h : ∀ d, L.flag d ≠ 0) : FramedSystem Γ K where
  transport d := Matrix.SpecialLinearGroup.toPGL (L.transport d)
  transport_otherEnd d := by
    rw [← map_mul, L.transport_otherEnd]
    exact MonoidHom.mem_ker.1 ((Matrix.SpecialLinearGroup.toPGL_ker (n := Fin 2) (R := K)).symm ▸
      (minusOne K).2)
  flag d := mk K (L.flag d) (h d)
  flag_left d := by
    have e : mk K (L.flag (Γ.left d)) (h _) = mk K (L.transport d • L.flag d)
        (L.flag_left d ▸ h _) := by
      simp only [L.flag_left]
    exact e

/-- The projection of the `A`-space to the `X`-space in coordinates. -/
theorem coordinate_framed (h : ∀ d, L.flag d ≠ 0) (e : E) :
    (L.framed h).coordinate e =
      L.coordinate (Γ.rot (e, false)).1 * L.coordinate (Γ.rot (e, true)).1 /
        (L.coordinate (Γ.rot (Γ.rot (e, false))).1 * L.coordinate (Γ.rot (Γ.rot (e, true))).1) := by
  obtain ⟨p1, p2, p3, p4⟩ := L.coordinate_sides e
  have key : (L.framed h).coordinate e = pointCrossRatio (mk K _ (h (e, false)))
      (mk K _ (h (Γ.rot (e, false)))) (mk K _ (h (Γ.rot (Γ.rot (e, false)))))
      (mk K (L.transport (e, true) • L.flag (Γ.rot (e, true)))
        ((smul_ne_zero_iff_ne _).2 (h _))) := rfl
  rw [p1, p2, p3, p4, key, pointCrossRatio_mk, mul_comm (area (L.flag (Γ.rot (e, false))) _)]

variable [DecidableEq E]

/-- **The rule for a flip is the Ptolemy relation between the areas.** -/
theorem coordinate_flip (k : E) (h : L.coordinate k ≠ 0) :
    DecoratedSystem.coordinate (L.flip k) = aFlip Γ k L.coordinate := by
  funext e
  by_cases hk : Γ.IsLoop k
  · rw [aFlip, if_pos hk, coordinate, edgeArea]
    simp only [L.flip_eq_of_isLoop hk, flip_of_isLoop Γ k hk]
    rfl
  by_cases he : e = k
  · subst he
    obtain ⟨f1, f2, -, -, -, -⟩ := flip_rot Γ e hk
    obtain ⟨a1, -, -, -, a3, -⟩ := L.flip_flag_ends hk
    obtain ⟨p1, p2, p3, p4⟩ := L.coordinate_sides e
    rw [aFlip, if_neg hk, Function.update_self, p1, p2, p3, p4, eq_div_iff h, coordinate, edgeArea,
      f1, f2, a1, a3, coordinate, edgeArea]
    simp only [area]
    ring
  · have ho : (otherEnd (e, false)).1 ≠ k := he
    have t1 := (L.flip_eq_of_ne hk ho).1
    rw [otherEnd_otherEnd] at t1
    rw [aFlip, if_neg hk, Function.update_of_ne he, coordinate, edgeArea,
      ← transport_smul_flag_otherEnd, t1, (L.flip_eq_of_ne hk ho).2,
      (L.flip_eq_of_ne hk (d := (e, false)) he).2, smul_smul, inv_mul_cancel_right, mul_smul,
      transport_smul_flag_otherEnd, area_smul]
    rfl

end DecoratedSystem

end FockGoncharov.AtlasSanity
