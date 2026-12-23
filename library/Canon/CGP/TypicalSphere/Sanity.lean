/-
Tests for the decorated spheres `S_α`.
-/
import Canon.CGP.TypicalSphere
import Canon.Lemmas.CGP.TwoPointSphere
import Canon.Lemmas.QuantumGroup.TypicalDegree

/-!
# Tests for `CGP.DecoratedSurface.IsTypicalSphere`

* Examples: the sphere with a positive point at `(-1, 0, 0)` and a negative point at
  `(1, 0, 0)`, both coloured by `V_α`, with the polar class of value `α + r - 1`
  (`CGP.twoPointSphere`), is a sphere `S_α`; the sphere `Ŝ_0` is a sphere `S_0`.
* Non-examples: the spheres `Ŝ_k` with `k ≠ 0` have three marked points; the empty surface; the
  sphere `Ŝ_0` is not a sphere `S_1`, whose points have another degree.
* Properties: a sphere `S_α` has one base point and two marked points at distinct positions, of
  degree `α + r - 1` modulo `2ℤ`; its class takes the value `-(α + r - 1)` on a positive loop
  around the positive point and `α + r - 1` on a positive loop around the negative point; the
  colour is determined modulo `2ℤ`.
-/

namespace CGP.TypicalSphereSanity

open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 CGP.DecoratedSurface

/-! ### Examples -/

/-- Example. The sphere with the positive point `(-1, 0, 0)` and the negative point `(1, 0, 0)`,
both coloured by `V_α`, and the class of value `α + r - 1` modulo `2ℤ` on the positive loops
around the negative point, is a sphere `S_α`. -/
theorem isTypicalSphere_twoPointSphere (r : ℕ) [NeZero r] (α : ℂ) :
    IsTypicalSphere α
      (twoPointSphere (typicalModule r α) ((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        ((hasDegree_typicalModule_iff r α _).2 rfl)) :=
  ⟨rfl, _, _, rfl, rfl, rfl, rfl, rfl⟩

/-- Example. The sphere `Ŝ_0`, whose two marked points are coloured by `V_0` with the signs `+`
and `-`, is a sphere `S_0`. -/
theorem isTypicalSphere_sphere_zero (r : ℕ) [NeZero r] : IsTypicalSphere 0 (sphere r 0) :=
  ⟨rfl, sphereLeftMark r, sphereRightMark r, marks_sphere_zero, rfl, rfl, rfl, rfl⟩

/-! ### Non-examples -/

/-- Non-example. For `k ≠ 0` the sphere `Ŝ_k` is not a sphere `S_α`: it has a third marked point,
coloured by `σ^k`. -/
theorem not_isTypicalSphere_sphere_of_ne (r : ℕ) [NeZero r] {k : ℤ} (hk : k ≠ 0) (α : ℂ) :
    ¬ IsTypicalSphere α (sphere r k) := by
  rintro ⟨-, p₁, p₂, hm, -⟩
  have h1 : sphereLeftMark r = p₁ ∨ sphereLeftMark r = p₂ := by
    have h := sphereLeftMark_mem_marks_sphere (r := r) k
    rwa [hm] at h
  have h2 : sphereRightMark r = p₁ ∨ sphereRightMark r = p₂ := by
    have h := sphereRightMark_mem_marks_sphere (r := r) k
    rwa [hm] at h
  have h3 : sphereTopMark r k = p₁ ∨ sphereTopMark r k = p₂ := by
    have h := sphereTopMark_mem_marks_sphere (r := r) hk
    rwa [hm] at h
  have hLR : sphereLeftMark r ≠ sphereRightMark r := fun h =>
    rightPole_ne_leftPole (congrArg MarkedPoint.pt h).symm
  have hLT : sphereLeftMark r ≠ sphereTopMark r k := fun h =>
    topPole_ne_leftPole (congrArg MarkedPoint.pt h).symm
  have hRT : sphereRightMark r ≠ sphereTopMark r k := fun h =>
    topPole_ne_rightPole (congrArg MarkedPoint.pt h).symm
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
  · exact hLR (h1.trans h2.symm)
  · exact hLR (h1.trans h2.symm)
  · exact hLT (h1.trans h3.symm)
  · exact hRT (h2.trans h3.symm)
  · exact hRT (h2.trans h3.symm)
  · exact hLT (h1.trans h3.symm)
  · exact hLR (h1.trans h2.symm)
  · exact hLR (h1.trans h2.symm)

/-- Non-example. The empty decorated surface is not a sphere `S_α`. -/
theorem not_isTypicalSphere_empty (r : ℕ) (α : ℂ) :
    ¬ IsTypicalSphere α (DecoratedSurface.empty r) := by
  rintro ⟨-, p₁, -⟩
  exact isEmptyElim p₁.pt

/-! ### Properties -/

section Properties

variable {r : ℕ} [NeZero r] {α : ℂ} {S : DecoratedSurface r}

omit [NeZero r] in
/-- Property. A sphere `S_α` has exactly one base point. -/
theorem numComponentsB_of_isTypicalSphere (h : IsTypicalSphere α S) : S.numComponentsB = 1 := by
  have hS : S.surface = ClosedOrientedManifold.sphere 2 := congrArg ExtendedSurface.surface h.1
  have hc : ConnectedSpace S.surface.carrier := by
    rw [hS]
    infer_instance
  obtain ⟨i, -, hi⟩ := S.existsUnique_base (Classical.arbitrary _)
  have hsub : Subsingleton (Fin S.numComponentsB) :=
    ⟨fun a b => (hi a (by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial)).trans
      (hi b (by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial)).symm⟩
  have h1 := Fin.subsingleton_iff_le_one.1 hsub
  have h2 := i.pos
  omega

omit [NeZero r] in
/-- Property. The two marked points of a sphere `S_α` are at distinct positions, and there is no
other marked point. -/
theorem exists_pt_ne_of_isTypicalSphere (h : IsTypicalSphere α S) :
    ∃ p₁ p₂ : MarkedPoint r S.surface, S.marks = {p₁, p₂} ∧ p₁.pt ≠ p₂.pt := by
  obtain ⟨-, p₁, p₂, hm, -, h1, -, h2⟩ := h
  refine ⟨p₁, p₂, hm, fun hpt => ?_⟩
  have h12 : p₁ = p₂ :=
    S.injOn_pt (by rw [hm]; exact Or.inl rfl) (by rw [hm]; exact Or.inr rfl) hpt
  rw [h12, h2] at h1
  exact Bool.false_ne_true h1

/-- Property. The marked points of a sphere `S_α` have the degree of `V_α`: the class of
`α + r - 1` modulo `2ℤ`. -/
theorem degree_of_isTypicalSphere (h : IsTypicalSphere α S) (p : MarkedPoint r S.surface)
    (hp : p ∈ S.marks) : p.degree = ((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
  obtain ⟨-, p₁, p₂, hm, hc1, -, hc2, -⟩ := h
  rw [hm] at hp
  have hc : p.colour = typicalModule r α := by
    rcases hp with rfl | rfl
    · exact hc1
    · exact hc2
  exact (hasDegree_typicalModule_iff r α _).1 (hc ▸ p.hasDegree)

/-- Property, the class. In a sphere `S_α` each marked point has a meridian on which the class
takes the degree `α + r - 1` of `V_α`, modulo `2ℤ`: a loop around the point, positive for the
negative point; around the positive point the positive loop has the opposite value. -/
theorem exists_loop_of_isTypicalSphere (h : IsTypicalSphere α S) (p : MarkedPoint r S.surface)
    (hp : p ∈ S.marks) :
    ∃ (y : ↥(MarkedPoint.pt '' S.marks)ᶜ) (γ : Path y y),
      IsPositiveLoopAround S.surface (MarkedPoint.pt '' S.marks) p.pt γ ∧
        relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ
            S.cohomologyClass =
          if p.positive then -((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
          else ((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
  obtain ⟨y, γ, hγ, hv⟩ := S.exists_loop p hp
  exact ⟨y, γ, hγ, by rw [hv, degree_of_isTypicalSphere h p hp]⟩

/-- Property. A decorated surface is a sphere `S_α` for one class of `α` modulo `2ℤ` at most. -/
theorem mk_eq_of_isTypicalSphere {β : ℂ} (h : IsTypicalSphere α S) (h' : IsTypicalSphere β S) :
    (α : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = (β : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
  obtain ⟨p₁, p₂, hm, -⟩ := exists_pt_ne_of_isTypicalSphere h
  have hp : p₁ ∈ S.marks := by rw [hm]; exact Or.inl rfl
  have h1 := (degree_of_isTypicalSphere h p₁ hp).symm.trans (degree_of_isTypicalSphere h' p₁ hp)
  rw [QuotientAddGroup.eq] at h1 ⊢
  have h2 : -α + β = -(α + r - 1) + (β + r - 1) := by ring
  rwa [h2]

end Properties

/-- Non-example. The sphere `Ŝ_0` is not a sphere `S_1`: its marked points, coloured by `V_0`,
have the degree `r - 1` and not `r` modulo `2ℤ`. -/
theorem not_isTypicalSphere_one_sphere_zero (r : ℕ) [NeZero r] :
    ¬ IsTypicalSphere 1 (sphere r 0) := by
  intro h
  have h1 := mk_eq_of_isTypicalSphere h (isTypicalSphere_sphere_zero r)
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq).1 h1)
  rw [zsmul_eq_mul] at hk
  have h2 : ((2 * k + 1 : ℤ) : ℂ) = ((0 : ℤ) : ℂ) := by
    push_cast
    linear_combination hk
  have h3 : 2 * k + 1 = 0 := by exact_mod_cast h2
  omega

end CGP.TypicalSphereSanity
