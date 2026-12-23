import Canon.Topology.Homotopy.HomotopyGroup.Action

universe u v w

namespace PiOneActionBuild

open ContinuousMap

section Along

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] {y : Y}

/-- Every element of `π₁(Y, y)` in the field's product is the class of a loop. -/
theorem exists_mk (α : FundamentalGroup.Concat Y y) :
    ∃ a : Path y y, FundamentalGroup.Concat.mk a = α := by
  induction α using MulOpposite.rec' with
  | h p =>
    obtain ⟨a, ha⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath p)
    refine ⟨a, ?_⟩
    change MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk a)) = _
    rw [ha]

/-- `f` is homotopic to `g` along the loop `a` itself on the subset `A`: some homotopy
`H : f ≃ g` takes the value `a t` at time `t` at every point of `A`. -/
def HomotopicAlongPath (a : Path y y) (A : Set X) (f g : C(X, Y)) : Prop :=
  ∃ H : f.Homotopy g, ∀ (t : unitInterval) (x : X), x ∈ A → H (t, x) = a t

/-- Homotopy along a loop class is homotopy along some loop of that class. -/
theorem homotopicAlong_iff {α : FundamentalGroup.Concat Y y} {A : Set X} {f g : C(X, Y)} :
    HomotopicAlong α A f g ↔
      ∃ a : Path y y, FundamentalGroup.Concat.mk a = α ∧ HomotopicAlongPath a A f g := by
  constructor
  · rintro ⟨H, a, ha, hH⟩
    exact ⟨a, ha, H, hH⟩
  · rintro ⟨a, ha, H, hH⟩
    exact ⟨H, a, ha, hH⟩

/-- The unit law: a map sending `A` to `y` is homotopic to itself along the unit of `π₁`, by the
constant homotopy over the constant loop. -/
theorem homotopicAlong_one_self {A : Set X} {f : C(X, Y)} (hf : ∀ x ∈ A, f x = y) :
    HomotopicAlong (1 : FundamentalGroup.Concat Y y) A f f :=
  ⟨Homotopy.refl f, Path.refl y, rfl, fun t x hx => by simp [hf x hx]⟩

/-- The composition law: a homotopy from `f` to `g` along `a`, followed by one from `g` to `k`
along `b`, is a homotopy from `f` to `k` along the loop `a` then `b`. -/
theorem homotopicAlongPath_trans {a b : Path y y} {A : Set X} {f g k : C(X, Y)}
    (h₁ : HomotopicAlongPath a A f g) (h₂ : HomotopicAlongPath b A g k) :
    HomotopicAlongPath (a.trans b) A f k := by
  obtain ⟨H, hH⟩ := h₁
  obtain ⟨G, hG⟩ := h₂
  refine ⟨H.trans G, fun t x hx => ?_⟩
  rw [Homotopy.trans_apply, Path.trans_apply]
  split_ifs
  · exact hH _ x hx
  · exact hG _ x hx

/-- The composition law on classes: along `α` and then along `β` is along `α * β` in
`FundamentalGroup.Concat`, whose product concatenates the loop `α` followed by `β`. -/
theorem homotopicAlong_trans {α β : FundamentalGroup.Concat Y y} {A : Set X} {f g k : C(X, Y)}
    (h₁ : HomotopicAlong α A f g) (h₂ : HomotopicAlong β A g k) :
    HomotopicAlong (α * β) A f k := by
  obtain ⟨a, rfl, ha⟩ := homotopicAlong_iff.1 h₁
  obtain ⟨b, rfl, hb⟩ := homotopicAlong_iff.1 h₂
  exact homotopicAlong_iff.2 ⟨a.trans b, rfl, homotopicAlongPath_trans ha hb⟩

/-- The reversal law: a homotopy along `α`, run backwards, is a homotopy along `α⁻¹`. -/
theorem homotopicAlong_symm {α : FundamentalGroup.Concat Y y} {A : Set X} {f g : C(X, Y)}
    (h : HomotopicAlong α A f g) : HomotopicAlong α⁻¹ A g f := by
  obtain ⟨H, a, rfl, hH⟩ := h
  exact ⟨H.symm, a.symm, rfl, fun t x hx => hH (unitInterval.symm t) x hx⟩

end Along

section Graph

variable {N : Type w} {Y : Type v} [TopologicalSpace Y] {y : Y}

/-- A homotopy rel `∂Iⁿ` is a homotopy along the unit of `π₁` on `∂Iⁿ`. -/
theorem homotopicAlong_one_of_homotopic {γ δ : GenLoop N Y y} (h : GenLoop.Homotopic γ δ) :
    HomotopicAlong (1 : FundamentalGroup.Concat Y y) (Cube.boundary N) γ.1 δ.1 := by
  obtain ⟨H⟩ := h
  exact ⟨H.toHomotopy, Path.refl y, rfl, fun t z hz => (H.eq_fst t hz).trans (γ.2 z hz)⟩

/-- The unit of `π₁(Y, y)` relates every element of `πₙ(Y, y)` to itself. -/
theorem smulRel_one (c : HomotopyGroup N Y y) : HomotopyGroup.SMulRel 1 c c := by
  induction c using Quotient.inductionOn with
  | h γ => exact ⟨γ, γ, rfl, rfl, homotopicAlong_one_self γ.2⟩

/-- The left-action law of the graph: from `β · c = d` and `α · d = e` follows
`(α * β) · c = e`, in the field's product. -/
theorem smulRel_mul {α β : FundamentalGroup.Concat Y y} {c d e : HomotopyGroup N Y y}
    (h₁ : HomotopyGroup.SMulRel β c d) (h₂ : HomotopyGroup.SMulRel α d e) :
    HomotopyGroup.SMulRel (α * β) c e := by
  obtain ⟨γ, δ, rfl, rfl, hβ⟩ := h₁
  obtain ⟨δ', ε, hδ, rfl, hα⟩ := h₂
  have h1 := homotopicAlong_one_of_homotopic (Quotient.exact hδ)
  refine ⟨γ, ε, rfl, rfl, ?_⟩
  have h := homotopicAlong_trans (homotopicAlong_trans hα h1) hβ
  rwa [mul_one] at h

end Graph

end PiOneActionBuild

namespace PiOneActionBuild

open ContinuousMap GenLoop
open scoped Topology unitInterval Topology.Homotopy

variable {N : Type w} [DecidableEq N] {Y : Type v} [TopologicalSpace Y] {y : Y}

/-- The point of the first half of the cube, along the `i`-th coordinate, stretched to the
whole cube. -/
noncomputable def leftPt (i : N) (z : N → I) : N → I :=
  Function.update z i (Set.projIcc 0 1 zero_le_one (2 * z i))

/-- The point of the second half of the cube, along the `i`-th coordinate, stretched to the
whole cube. -/
noncomputable def rightPt (i : N) (z : N → I) : N → I :=
  Function.update z i (Set.projIcc 0 1 zero_le_one (2 * z i - 1))

/-- The stretch of the first half is continuous. -/
theorem continuous_leftPt (i : N) : Continuous (leftPt i : (N → I) → N → I) := by
  unfold leftPt
  fun_prop

/-- The stretch of the second half is continuous. -/
theorem continuous_rightPt (i : N) : Continuous (rightPt i : (N → I) → N → I) := by
  unfold rightPt
  fun_prop

/-- On the seam the first half reaches the face `tᵢ = 1`. -/
theorem leftPt_seam (i : N) (z : N → I) (h : (z i : ℝ) = 1 / 2) : leftPt i z i = 1 := by
  simp only [leftPt, Function.update_self]
  rw [h]
  norm_num

/-- On the seam the second half starts at the face `tᵢ = 0`. -/
theorem rightPt_seam (i : N) (z : N → I) (h : (z i : ℝ) = 1 / 2) : rightPt i z i = 0 := by
  simp only [rightPt, Function.update_self]
  rw [h]
  norm_num

/-- A boundary point in the first half is stretched to a boundary point. -/
theorem leftPt_boundary (i : N) {z : N → I} (hz : z ∈ Cube.boundary N)
    (hi : (z i : ℝ) ≤ 1 / 2) : leftPt i z ∈ Cube.boundary N := by
  obtain ⟨j, hj⟩ := hz
  by_cases hji : j = i
  · subst hji
    rcases hj with hj | hj
    · refine ⟨j, Or.inl ?_⟩
      simp only [leftPt, Function.update_self, hj]
      norm_num
    · rw [hj] at hi
      norm_num at hi
  · exact ⟨j, by simpa [leftPt, Function.update_of_ne hji] using hj⟩

/-- A boundary point in the second half is stretched to a boundary point. -/
theorem rightPt_boundary (i : N) {z : N → I} (hz : z ∈ Cube.boundary N)
    (hi : ¬ (z i : ℝ) ≤ 1 / 2) : rightPt i z ∈ Cube.boundary N := by
  obtain ⟨j, hj⟩ := hz
  by_cases hji : j = i
  · subst hji
    rcases hj with hj | hj
    · rw [hj] at hi
      norm_num at hi
    · refine ⟨j, Or.inr ?_⟩
      simp only [rightPt, Function.update_self, hj]
      norm_num
  · exact ⟨j, by simpa [rightPt, Function.update_of_ne hji] using hj⟩

/-- The value of `transAt`: the first loop on the first half, the second on the second. -/
theorem transAt_apply' (i : N) (f g : Ω^ N Y y) (z : N → I) :
    transAt i f g z = if (z i : ℝ) ≤ 1 / 2 then f (leftPt i z) else g (rightPt i z) := by
  simp only [transAt, GenLoop.coe_copy, leftPt, rightPt]

/-- Two maps on `I × Iⁿ` that agree on the seam, glued side by side along the `i`-th
coordinate: the first on the half `tᵢ ≤ 1/2`, the second on the other half. -/
noncomputable def glueMap (i : N) (H G : C(I × (N → I), Y))
    (hHG : ∀ p : I × (N → I), (p.2 i : ℝ) = 1 / 2 →
      H (p.1, leftPt i p.2) = G (p.1, rightPt i p.2)) :
    C(I × (N → I), Y) where
  toFun p := if (p.2 i : ℝ) ≤ 1 / 2 then H (p.1, leftPt i p.2) else G (p.1, rightPt i p.2)
  continuous_toFun := by
    refine Continuous.if_le ?_ ?_ (by fun_prop) continuous_const hHG
    · exact H.continuous.comp (continuous_fst.prodMk ((continuous_leftPt i).comp continuous_snd))
    · exact G.continuous.comp (continuous_fst.prodMk ((continuous_rightPt i).comp continuous_snd))

/-- The value of the glued map. -/
theorem glueMap_apply (i : N) (H G : C(I × (N → I), Y)) (hHG) (p : I × (N → I)) :
    glueMap i H G hHG p =
      if (p.2 i : ℝ) ≤ 1 / 2 then H (p.1, leftPt i p.2) else G (p.1, rightPt i p.2) :=
  rfl

/-- Same-track gluing: homotopies `δ ≃ γ` and `δ' ≃ γ'` along the same loop `a` on the boundary
glue along the `i`-th coordinate to a homotopy `transAt i δ δ' ≃ transAt i γ γ'` along `a`. -/
theorem homotopicAlongPath_transAt (i : N) {a : Path y y} {γ δ γ' δ' : Ω^ N Y y}
    (h : PiOneActionBuild.HomotopicAlongPath a (Cube.boundary N) δ.1 γ.1)
    (h' : PiOneActionBuild.HomotopicAlongPath a (Cube.boundary N) δ'.1 γ'.1) :
    PiOneActionBuild.HomotopicAlongPath a (Cube.boundary N)
      (transAt i δ δ').1 (transAt i γ γ').1 := by
  obtain ⟨H, hH⟩ := h
  obtain ⟨G, hG⟩ := h'
  have hseam : ∀ p : I × (N → I), (p.2 i : ℝ) = 1 / 2 →
      H.toContinuousMap (p.1, leftPt i p.2) = G.toContinuousMap (p.1, rightPt i p.2) := by
    intro p hp
    have hl : leftPt i p.2 ∈ Cube.boundary N := ⟨i, Or.inr (leftPt_seam i p.2 hp)⟩
    have hr : rightPt i p.2 ∈ Cube.boundary N := ⟨i, Or.inl (rightPt_seam i p.2 hp)⟩
    exact (hH p.1 _ hl).trans (hG p.1 _ hr).symm
  have h0 : ∀ z, glueMap i H.toContinuousMap G.toContinuousMap hseam (0, z) =
      (transAt i δ δ').1 z := by
    intro z
    rw [glueMap_apply]
    change _ = transAt i δ δ' z
    rw [transAt_apply']
    simp
  have h1 : ∀ z, glueMap i H.toContinuousMap G.toContinuousMap hseam (1, z) =
      (transAt i γ γ').1 z := by
    intro z
    rw [glueMap_apply]
    change _ = transAt i γ γ' z
    rw [transAt_apply']
    simp
  refine ⟨⟨glueMap i H.toContinuousMap G.toContinuousMap hseam, h0, h1⟩, fun t z hz => ?_⟩
  · change glueMap i H.toContinuousMap G.toContinuousMap hseam (t, z) = a t
    rw [glueMap_apply]
    split_ifs with hi
    · exact hH t _ (leftPt_boundary i hz hi)
    · exact hG t _ (rightPt_boundary i hz hi)

end PiOneActionBuild
