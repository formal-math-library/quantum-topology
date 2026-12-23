import Canon.Lemmas.AlgebraicTopology.CupI.LowDegree
import Canon.Lemmas.AlgebraicTopology.CupI.Singular
import Canon.Lemmas.AlgebraicTopology.SimplexLift
import Canon.Lemmas.RelativeCohomology.Basic
import Canon.Lemmas.SingularCohomology.Simplex

/-!
# Cochains of a quotient by a group action from a function on the total space

Let `p : E → X` be the quotient map of a free and properly discontinuous action of a group `G`,
and `h` a function on `E` with values in a commutative group whose differences
`h e - h e'` are invariant under `G`.  A singular simplex `σ` of `X` lifts to `E`, two lifts
differ by an element of `G`, and so the differences of the values of `h` at the vertices of a
lift depend only on `σ`: these are the labels `IsQuotientCoveringMap.vertexLabel` of the
vertices of `σ`.  The labels of a face are the labels of its vertices in `σ`, shifted to start
at `0`.

For `h` with values in `ℤ/2` the product over the edges `j → j + 1` of a `k`-simplex of the
differences of the labels is the `k`-cochain `IsQuotientCoveringMap.labelCochain` of `X`; for
the antipodal action on a sphere it is a cocycle representing the `k`-th power of the generator
of the first cohomology of the projective space.  This file shows that it is a cocycle relative
to a point in the degrees `1`, `2` and `3`, and computes cup-`i` products of these cocycles:
with `wₖ` the label cochain of degree `k`,
`w₁ ⌣₀ w₁ = w₂`, `w₂ ⌣₁ w₂ = 0`, `w₂ ⌣₀ w₂ = w₄`, `w₃ ⌣₂ w₃ = w₄`, `w₁ ⌣₀ w₂ = w₃` and
`w₃ ⌣₁ w₃ = w₅`.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace IsQuotientCoveringMap

variable {E : Type*} {X : Type u} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}
  {G : Type*} [Group G] [MulAction G E] {A : Type*} [AddCommGroup A]

/-- The labels of the vertices of a singular simplex `σ` of the quotient `X` of `E` by `G`, for
a function `h` on `E`: the label of the vertex `i` is the difference `h (F vᵢ) - h (F v₀)` of
the values of `h` at the vertices `i` and `0` of a lift `F` of `σ` to `E`. -/
noncomputable def vertexLabel (hp : IsQuotientCoveringMap p G) (h : E → A) {k : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌) (i : Fin (k + 1)) : A :=
  h ((hp.isCoveringMap.exists_stdSimplex_lift hp.surjective
      (SingularSimplex.toMap σ)).choose (stdSimplex.vertex i)) -
    h ((hp.isCoveringMap.exists_stdSimplex_lift hp.surjective
      (SingularSimplex.toMap σ)).choose (stdSimplex.vertex 0))

variable (hp : IsQuotientCoveringMap p G) (h : E → A)

/-- The label of the vertex `0` is `0`. -/
theorem vertexLabel_zero {k : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌) :
    hp.vertexLabel h σ 0 = 0 :=
  sub_self _

/-- When the differences of `h` are invariant under the group, the labels of a singular simplex
are computed by every lift of the simplex. -/
theorem vertexLabel_eq (hh : ∀ (g : G) (e e' : E), h (g • e) - h (g • e') = h e - h e') {k : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌) (F : C(stdSimplex ℝ (Fin (k + 1)), E))
    (hF : ∀ s, p (F s) = SingularSimplex.toMap σ s) (i : Fin (k + 1)) :
    hp.vertexLabel h σ i = h (F (stdSimplex.vertex i)) - h (F (stdSimplex.vertex 0)) := by
  have hc := (hp.isCoveringMap.exists_stdSimplex_lift hp.surjective
    (SingularSimplex.toMap σ)).choose_spec
  obtain ⟨g, hg⟩ := hp.exists_smul_eq_of_stdSimplex_lifts (F := F)
    (F' := (hp.isCoveringMap.exists_stdSimplex_lift hp.surjective
      (SingularSimplex.toMap σ)).choose) fun s => (hc s).trans (hF s).symm
  rw [vertexLabel, hg, hg, hh]

/-- The labels of the `j`-th face of a singular simplex are the labels of its vertices in the
simplex, shifted to start at `0`. -/
theorem vertexLabel_δ (hh : ∀ (g : G) (e e' : E), h (g • e) - h (g • e') = h e - h e') {k : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋k + 1⦌) (j : Fin (k + 2)) (i : Fin (k + 1)) :
    hp.vertexLabel h ((TopCat.toSSet.obj (TopCat.of X)).δ j σ) i =
      hp.vertexLabel h σ (j.succAbove i) - hp.vertexLabel h σ (j.succAbove 0) := by
  obtain ⟨F, hF⟩ := hp.isCoveringMap.exists_stdSimplex_lift hp.surjective
    (SingularSimplex.toMap σ)
  have hδ : ∀ s, p ((F.comp ⟨stdSimplex.map j.succAbove, stdSimplex.continuous_map _⟩) s) =
      SingularSimplex.toMap ((TopCat.toSSet.obj (TopCat.of X)).δ j σ) s := by
    intro s
    conv_rhs => rw [← SingularSimplex.ofMap_toMap σ, SingularSimplex.δ_ofMap,
      SingularSimplex.toMap_ofMap]
    exact hF _
  rw [hp.vertexLabel_eq h hh _ _ hδ, hp.vertexLabel_eq h hh σ F hF,
    hp.vertexLabel_eq h hh σ F hF]
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, stdSimplex.map_vertex]
  abel

/-- The labels of a constant singular simplex vanish. -/
theorem vertexLabel_eq_zero_of_const
    (hh : ∀ (g : G) (e e' : E), h (g • e) - h (g • e') = h e - h e') {k : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌)
    (hσ : ∀ s t, SingularSimplex.toMap σ s = SingularSimplex.toMap σ t) (i : Fin (k + 1)) :
    hp.vertexLabel h σ i = 0 := by
  obtain ⟨F, hF⟩ := hp.isCoveringMap.exists_stdSimplex_lift hp.surjective
    (SingularSimplex.toMap σ)
  rw [hp.vertexLabel_eq h hh σ F hF,
    hp.isCoveringMap.stdSimplex_lift_const F (fun s t => by rw [hF, hF, hσ s t])
      (stdSimplex.vertex i) (stdSimplex.vertex 0), sub_self]

/-! ### The cochains of the products of the label differences -/

section LabelCochain

open AlgebraicTopology

variable (hp : IsQuotientCoveringMap p G) (h : E → ZMod 2)

/-- The `k`-cochain modulo 2 of the quotient `X` of `E` by `G` given by a function `h` from `E`
to `ℤ/2`: its value on a singular simplex with vertex labels `ℓ₀, …, ℓₖ` is the product of the
differences `ℓⱼ₊₁ - ℓⱼ`, so it is `1` exactly when `h` changes along every edge `j → j + 1` of a
lift of the simplex. -/
noncomputable def labelCochain (k : ℕ) : singularCochain X (ZMod 2) k :=
  fun σ => ∏ j : Fin k, (hp.vertexLabel h σ j.succ - hp.vertexLabel h σ j.castSucc)

/-- The value of the label cochain, computed by a lift of the simplex. -/
theorem labelCochain_eq (hh : ∀ (g : G) (e e' : E), h (g • e) - h (g • e') = h e - h e')
    {k : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌)
    (F : C(stdSimplex ℝ (Fin (k + 1)), E)) (hF : ∀ s, p (F s) = SingularSimplex.toMap σ s) :
    hp.labelCochain h k σ =
      ∏ j : Fin k, (h (F (stdSimplex.vertex j.succ)) - h (F (stdSimplex.vertex j.castSucc))) := by
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [hp.vertexLabel_eq h hh σ F hF, hp.vertexLabel_eq h hh σ F hF, sub_sub_sub_cancel_right]

/-- The value of the label cochain on a face, in the labels of the simplex. -/
theorem labelCochain_δ (hh : ∀ (g : G) (e e' : E), h (g • e) - h (g • e') = h e - h e')
    {k : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋k + 1⦌) (j : Fin (k + 2)) :
    hp.labelCochain h k ((TopCat.toSSet.obj (TopCat.of X)).δ j σ) =
      ∏ i : Fin k, (hp.vertexLabel h σ (j.succAbove i.succ) -
        hp.vertexLabel h σ (j.succAbove i.castSucc)) := by
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hp.vertexLabel_δ h hh, hp.vertexLabel_δ h hh, sub_sub_sub_cancel_right]

/-- The value of the label cochain on a face of a face, in the labels of the simplex. -/
theorem labelCochain_δ_δ (hh : ∀ (g : G) (e e' : E), h (g • e) - h (g • e') = h e - h e')
    {k : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋k + 2⦌) (j : Fin (k + 3))
    (c : Fin (k + 2)) :
    hp.labelCochain h k ((TopCat.toSSet.obj (TopCat.of X)).δ c
        ((TopCat.toSSet.obj (TopCat.of X)).δ j σ)) =
      ∏ i : Fin k, (hp.vertexLabel h σ (j.succAbove (c.succAbove i.succ)) -
        hp.vertexLabel h σ (j.succAbove (c.succAbove i.castSucc))) := by
  rw [hp.labelCochain_δ h hh]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hp.vertexLabel_δ h hh, hp.vertexLabel_δ h hh, sub_sub_sub_cancel_right]

/-- The label cochains of positive degree are cochains relative to a point, and relative to the
empty set. -/
theorem labelCochain_mem_relativeCochains
    (hh : ∀ (g : G) (e e' : E), h (g • e) - h (g • e') = h e - h e') {S : Set X}
    (hS : S.Subsingleton) (k : ℕ) :
    hp.labelCochain h (k + 1) ∈ relativeCochains (ZMod 2) X (ZMod 2) S (k + 1) := by
  refine mem_relativeCochains_iff_forall.2 fun σ hσ => ?_
  have hconst : ∀ s t, SingularSimplex.toMap σ s = SingularSimplex.toMap σ t :=
    fun s t => hS (hσ s) (hσ t)
  refine Finset.prod_eq_zero (Finset.mem_univ 0) ?_
  rw [hp.vertexLabel_eq_zero_of_const h hh σ hconst, hp.vertexLabel_eq_zero_of_const h hh σ hconst,
    sub_self]

/-- The sum over the faces of a triangle of the differences of the labels of the two end points
vanishes modulo 2. -/
theorem sum_prod_sub_succAbove_one : ∀ ℓ : Fin 3 → ZMod 2,
    ∑ j : Fin 3, ∏ i : Fin 1, (ℓ (j.succAbove i.succ) - ℓ (j.succAbove i.castSucc)) = 0 := by
  decide

/-- The sum over the faces of a `3`-simplex of the products of the differences of the labels
along the two edges `0 → 1 → 2` of the face vanishes modulo 2. -/
theorem sum_prod_sub_succAbove_two : ∀ ℓ : Fin 4 → ZMod 2,
    ∑ j : Fin 4, ∏ i : Fin 2, (ℓ (j.succAbove i.succ) - ℓ (j.succAbove i.castSucc)) = 0 := by
  decide

/-- The sum over the faces of a `4`-simplex of the products of the differences of the labels
along the three edges `0 → 1 → 2 → 3` of the face vanishes modulo 2. -/
theorem sum_prod_sub_succAbove_three : ∀ ℓ : Fin 5 → ZMod 2,
    ∑ j : Fin 5, ∏ i : Fin 3, (ℓ (j.succAbove i.succ) - ℓ (j.succAbove i.castSucc)) = 0 := by
  decide

/-- The label cochain of degree `1` is a cocycle. -/
theorem singularCoboundary_labelCochain_one
    (hh : ∀ (g : G) (e e' : E), h (g • e) - h (g • e') = h e - h e') :
    singularCoboundary (ZMod 2) X (ZMod 2) 1 (hp.labelCochain h 1) = 0 := by
  rw [singularCoboundary_zmod_two]
  funext σ
  simp only [hp.labelCochain_δ h hh]
  exact sum_prod_sub_succAbove_one _

/-- The label cochain of degree `2` is a cocycle. -/
theorem singularCoboundary_labelCochain_two
    (hh : ∀ (g : G) (e e' : E), h (g • e) - h (g • e') = h e - h e') :
    singularCoboundary (ZMod 2) X (ZMod 2) 2 (hp.labelCochain h 2) = 0 := by
  rw [singularCoboundary_zmod_two]
  funext σ
  simp only [hp.labelCochain_δ h hh]
  exact sum_prod_sub_succAbove_two _

/-- The label cochain of degree `3` is a cocycle. -/
theorem singularCoboundary_labelCochain_three
    (hh : ∀ (g : G) (e e' : E), h (g • e) - h (g • e') = h e - h e') :
    singularCoboundary (ZMod 2) X (ZMod 2) 3 (hp.labelCochain h 3) = 0 := by
  rw [singularCoboundary_zmod_two]
  funext σ
  simp only [hp.labelCochain_δ h hh]
  exact sum_prod_sub_succAbove_three _

/-- The label cochain of degree `1` is a cocycle relative to a point, and relative to the empty
set. -/
theorem labelCochain_one_mem_relativeCocycles
    (hh : ∀ (g : G) (e e' : E), h (g • e) - h (g • e') = h e - h e') {S : Set X}
    (hS : S.Subsingleton) :
    hp.labelCochain h 1 ∈ relativeCocycles (ZMod 2) X (ZMod 2) S 1 :=
  ⟨hp.labelCochain_mem_relativeCochains h hh hS 0, hp.singularCoboundary_labelCochain_one h hh⟩

/-- The label cochain of degree `2` is a cocycle relative to a point, and relative to the empty
set. -/
theorem labelCochain_two_mem_relativeCocycles
    (hh : ∀ (g : G) (e e' : E), h (g • e) - h (g • e') = h e - h e') {S : Set X}
    (hS : S.Subsingleton) :
    hp.labelCochain h 2 ∈ relativeCocycles (ZMod 2) X (ZMod 2) S 2 :=
  ⟨hp.labelCochain_mem_relativeCochains h hh hS 1, hp.singularCoboundary_labelCochain_two h hh⟩

/-- The label cochain of degree `3` is a cocycle relative to a point, and relative to the empty
set. -/
theorem labelCochain_three_mem_relativeCocycles
    (hh : ∀ (g : G) (e e' : E), h (g • e) - h (g • e') = h e - h e') {S : Set X}
    (hS : S.Subsingleton) :
    hp.labelCochain h 3 ∈ relativeCocycles (ZMod 2) X (ZMod 2) S 3 :=
  ⟨hp.labelCochain_mem_relativeCochains h hh hS 2, hp.singularCoboundary_labelCochain_three h hh⟩

/-- The cup-`0` square of the label cochain of degree `1` is the label cochain of degree `2`. -/
theorem cochainCupI_zero_labelCochain_one
    (hh : ∀ (g : G) (e e' : E), h (g • e) - h (g • e') = h e - h e') :
    cochainCupI 0 1 1 2 (hp.labelCochain h 1) (hp.labelCochain h 1) = hp.labelCochain h 2 := by
  funext σ
  rw [cochainCupI_zero_one_one, hp.labelCochain_δ h hh, hp.labelCochain_δ h hh]
  have key : ∀ ℓ : Fin 3 → ZMod 2,
      (∏ i : Fin 1, (ℓ ((2 : Fin 3).succAbove i.succ) - ℓ ((2 : Fin 3).succAbove i.castSucc))) *
        (∏ i : Fin 1, (ℓ ((0 : Fin 3).succAbove i.succ) - ℓ ((0 : Fin 3).succAbove i.castSucc))) =
      ∏ j : Fin 2, (ℓ j.succ - ℓ j.castSucc) := by decide
  exact key _

/-- The cup-`1` square of the label cochain of degree `2` vanishes. -/
theorem cochainCupI_one_labelCochain_two
    (hh : ∀ (g : G) (e e' : E), h (g • e) - h (g • e') = h e - h e') :
    cochainCupI 1 2 2 3 (hp.labelCochain h 2) (hp.labelCochain h 2) = 0 := by
  funext σ
  rw [cochainCupI_one_two_two, hp.labelCochain_δ h hh, hp.labelCochain_δ h hh,
    hp.labelCochain_δ h hh, hp.labelCochain_δ h hh]
  have key : ∀ ℓ : Fin 4 → ZMod 2,
      (∏ i : Fin 2, (ℓ ((1 : Fin 4).succAbove i.succ) - ℓ ((1 : Fin 4).succAbove i.castSucc))) *
        (∏ i : Fin 2, (ℓ ((3 : Fin 4).succAbove i.succ) - ℓ ((3 : Fin 4).succAbove i.castSucc))) +
      (∏ i : Fin 2, (ℓ ((2 : Fin 4).succAbove i.succ) - ℓ ((2 : Fin 4).succAbove i.castSucc))) *
        (∏ i : Fin 2, (ℓ ((0 : Fin 4).succAbove i.succ) - ℓ ((0 : Fin 4).succAbove i.castSucc))) =
      0 := by decide
  exact key _

/-- The cup-`2` square of the label cochain of degree `3` is the label cochain of degree `4`. -/
theorem cochainCupI_two_labelCochain_three
    (hh : ∀ (g : G) (e e' : E), h (g • e) - h (g • e') = h e - h e') :
    cochainCupI 2 3 3 4 (hp.labelCochain h 3) (hp.labelCochain h 3) = hp.labelCochain h 4 := by
  funext σ
  rw [cochainCupI_two_three_three]
  simp only [hp.labelCochain_δ h hh]
  have key : ∀ ℓ : Fin 5 → ZMod 2,
      (∏ i : Fin 3, (ℓ ((4 : Fin 5).succAbove i.succ) - ℓ ((4 : Fin 5).succAbove i.castSucc))) *
        (∏ i : Fin 3, (ℓ ((2 : Fin 5).succAbove i.succ) - ℓ ((2 : Fin 5).succAbove i.castSucc))) +
      (∏ i : Fin 3, (ℓ ((1 : Fin 5).succAbove i.succ) - ℓ ((1 : Fin 5).succAbove i.castSucc))) *
        (∏ i : Fin 3, (ℓ ((3 : Fin 5).succAbove i.succ) - ℓ ((3 : Fin 5).succAbove i.castSucc))) +
      (∏ i : Fin 3, (ℓ ((4 : Fin 5).succAbove i.succ) - ℓ ((4 : Fin 5).succAbove i.castSucc))) *
        (∏ i : Fin 3, (ℓ ((0 : Fin 5).succAbove i.succ) - ℓ ((0 : Fin 5).succAbove i.castSucc))) +
      (∏ i : Fin 3, (ℓ ((2 : Fin 5).succAbove i.succ) - ℓ ((2 : Fin 5).succAbove i.castSucc))) *
        (∏ i : Fin 3, (ℓ ((0 : Fin 5).succAbove i.succ) - ℓ ((0 : Fin 5).succAbove i.castSucc))) =
      ∏ j : Fin 4, (ℓ j.succ - ℓ j.castSucc) := by decide
  exact key _

/-- The cup-`0` square of the label cochain of degree `2` is the label cochain of degree `4`. -/
theorem cochainCupI_zero_labelCochain_two
    (hh : ∀ (g : G) (e e' : E), h (g • e) - h (g • e') = h e - h e') :
    cochainCupI 0 2 2 4 (hp.labelCochain h 2) (hp.labelCochain h 2) = hp.labelCochain h 4 := by
  funext σ
  rw [cochainCupI_zero_two_two]
  simp only [hp.labelCochain_δ_δ h hh]
  have key : ∀ ℓ : Fin 5 → ZMod 2,
      (∏ i : Fin 2, (ℓ ((4 : Fin 5).succAbove ((3 : Fin 4).succAbove i.succ)) -
          ℓ ((4 : Fin 5).succAbove ((3 : Fin 4).succAbove i.castSucc)))) *
        (∏ i : Fin 2, (ℓ ((0 : Fin 5).succAbove ((0 : Fin 4).succAbove i.succ)) -
          ℓ ((0 : Fin 5).succAbove ((0 : Fin 4).succAbove i.castSucc)))) =
      ∏ j : Fin 4, (ℓ j.succ - ℓ j.castSucc) := by decide
  exact key _

/-- The cup-`0` product of the label cochains of degree `1` and `2` is the label cochain of
degree `3`. -/
theorem cochainCupI_zero_labelCochain_one_two
    (hh : ∀ (g : G) (e e' : E), h (g • e) - h (g • e') = h e - h e') :
    cochainCupI 0 1 2 3 (hp.labelCochain h 1) (hp.labelCochain h 2) = hp.labelCochain h 3 := by
  funext σ
  rw [cochainCupI_zero_one_two, hp.labelCochain_δ_δ h hh, hp.labelCochain_δ h hh]
  have key : ∀ ℓ : Fin 4 → ZMod 2,
      (∏ i : Fin 1, (ℓ ((3 : Fin 4).succAbove ((2 : Fin 3).succAbove i.succ)) -
          ℓ ((3 : Fin 4).succAbove ((2 : Fin 3).succAbove i.castSucc)))) *
        (∏ i : Fin 2, (ℓ ((0 : Fin 4).succAbove i.succ) - ℓ ((0 : Fin 4).succAbove i.castSucc))) =
      ∏ j : Fin 3, (ℓ j.succ - ℓ j.castSucc) := by decide
  exact key _

/-- The cup-`1` square of the label cochain of degree `3` is the label cochain of degree `5`. -/
theorem cochainCupI_one_labelCochain_three
    (hh : ∀ (g : G) (e e' : E), h (g • e) - h (g • e') = h e - h e') :
    cochainCupI 1 3 3 5 (hp.labelCochain h 3) (hp.labelCochain h 3) = hp.labelCochain h 5 := by
  funext σ
  rw [cochainCupI_one_three_three]
  simp only [hp.labelCochain_δ_δ h hh]
  have key : ∀ ℓ : Fin 6 → ZMod 2,
      (∏ i : Fin 3, (ℓ ((2 : Fin 6).succAbove ((1 : Fin 5).succAbove i.succ)) -
          ℓ ((2 : Fin 6).succAbove ((1 : Fin 5).succAbove i.castSucc)))) *
        (∏ i : Fin 3, (ℓ ((5 : Fin 6).succAbove ((4 : Fin 5).succAbove i.succ)) -
          ℓ ((5 : Fin 6).succAbove ((4 : Fin 5).succAbove i.castSucc)))) +
      (∏ i : Fin 3, (ℓ ((3 : Fin 6).succAbove ((2 : Fin 5).succAbove i.succ)) -
          ℓ ((3 : Fin 6).succAbove ((2 : Fin 5).succAbove i.castSucc)))) *
        (∏ i : Fin 3, (ℓ ((0 : Fin 6).succAbove ((4 : Fin 5).succAbove i.succ)) -
          ℓ ((0 : Fin 6).succAbove ((4 : Fin 5).succAbove i.castSucc)))) +
      (∏ i : Fin 3, (ℓ ((4 : Fin 6).succAbove ((3 : Fin 5).succAbove i.succ)) -
          ℓ ((4 : Fin 6).succAbove ((3 : Fin 5).succAbove i.castSucc)))) *
        (∏ i : Fin 3, (ℓ ((0 : Fin 6).succAbove ((0 : Fin 5).succAbove i.succ)) -
          ℓ ((0 : Fin 6).succAbove ((0 : Fin 5).succAbove i.castSucc)))) =
      ∏ j : Fin 5, (ℓ j.succ - ℓ j.castSucc) := by decide
  exact key _

end LabelCochain

end IsQuotientCoveringMap
