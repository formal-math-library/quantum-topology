import Canon.Geometry.Manifold.Euclidean.Boundary.Induced
import Canon.Lemmas.Manifold.HalfPlaneEdge
import Mathlib.Geometry.Manifold.Instances.Real

open scoped Manifold ContDiff

namespace Manifold.FormOrientation.IsInducedOnBoundaryTests

open Manifold Manifold.HalfPlaneEdge

section General

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] [BoundarylessManifold I N]

/-- The rule holds for any representatives `α ∈ o`, `α' ∈ o'`, not only the ones the predicate
names: at each `y` there is `c > 0` with `α_{f y}(-e₁, df w) = c · α'_y(w)`.
Original citation: Milnor, Stasheff, Characteristic Classes, §17.
See more: Friedl, Algebraic topology I-VI, Lemma 6.50 and Example (2) after it.
Catalogue: ht-def-induced-boundary-orientation-outward-normal-first. -/
theorem induced_rep {f : N → M} {o : FormOrientation (𝓡∂ n) M n}
    {o' : FormOrientation I N (n - 1)} (h : o.IsInducedOnBoundary f o')
    (α : VolumeForm (𝓡∂ n) M n) (hα : Quotient.mk _ α = o)
    (α' : VolumeForm I N (n - 1)) (hα' : Quotient.mk _ α' = o') (y : N) :
    ∃ c : ℝ, 0 < c ∧ ∀ w : Fin (n - 1) → TangentSpace I y,
      α.toFun (f y) (fun j : Fin n => if hj : (j : ℕ) = 0 then
          (-EuclideanSpace.single (⟨0, Nat.pos_of_neZero n⟩ : Fin n) (1 : ℝ) :
            TangentSpace (𝓡∂ n) (f y))
        else mfderiv I (𝓡∂ n) f y (w ⟨(j : ℕ) - 1, by omega⟩)) = c * α'.toFun y w := by
  obtain ⟨-, -, -, -, α₀, α₀', h₀, h₀', hc⟩ := h
  obtain ⟨c, hc0, hcw⟩ := hc y
  have e1 : ∀ x, SameRay ℝ (α.toFun x) (α₀.toFun x) := Quotient.exact (hα.trans h₀.symm)
  have e2 : ∀ y, SameRay ℝ (α'.toFun y) (α₀'.toFun y) := Quotient.exact (hα'.trans h₀'.symm)
  obtain ⟨r₁, r₂, hr₁, hr₂, hr⟩ := (e1 (f y)).exists_pos (α.ne_zero _) (α₀.ne_zero _)
  obtain ⟨s₁, s₂, hs₁, hs₂, hs⟩ := (e2 y).exists_pos (α'.ne_zero _) (α₀'.ne_zero _)
  refine ⟨r₂ * c * s₁ / (r₁ * s₂), by positivity, fun w => ?_⟩
  have k1 : ∀ v, r₁ * α.toFun (f y) v = r₂ * α₀.toFun (f y) v := fun v => DFunLike.congr_fun hr v
  have k1w := (k1 _).trans (congrArg (r₂ * ·) (hcw w))
  have k2 : s₁ * α'.toFun y w = s₂ * α₀'.toFun y w := DFunLike.congr_fun hs w
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
  linear_combination s₂ * k1w - r₂ * c * k2

/-- The induced orientation is unique: two orientations of `N` induced by the same `o` along the
same `f` are equal.
Original citation: Milnor, Stasheff, Characteristic Classes, §17.
See more: Friedl, Algebraic topology I-VI, Lemma 6.50 and Example (2) after it.
Catalogue: ht-def-induced-boundary-orientation-outward-normal-first. -/
theorem induced_unique {f : N → M} {o : FormOrientation (𝓡∂ n) M n}
    {o₁ o₂ : FormOrientation I N (n - 1)} (h₁ : o.IsInducedOnBoundary f o₁)
    (h₂ : o.IsInducedOnBoundary f o₂) : o₁ = o₂ := by
  obtain ⟨-, -, -, -, α, α₁, hα, hα₁, hc₁⟩ := h₁
  obtain ⟨α₂, hα₂⟩ := Quotient.exists_rep o₂
  subst hα₁ hα₂
  apply Quotient.sound
  intro y
  obtain ⟨c₁, hc₁0, e₁⟩ := hc₁ y
  obtain ⟨c₂, hc₂0, e₂⟩ := induced_rep h₂ α hα α₂ rfl y
  have hk : α₂.toFun y = (c₁ / c₂) • α₁.toFun y := by
    ext w
    have := (e₁ w).symm.trans (e₂ w)
    simp only [AlternatingMap.smul_apply, smul_eq_mul]
    field_simp
    linarith
  rw [hk]
  exact SameRay.sameRay_nonneg_smul_right _ (by positivity)

/-- Reversing `o` reverses the induced orientation: `∂(-M) = -∂M`.
Original citation: Milnor, Stasheff, Characteristic Classes, §17.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, §2.10.
Catalogue: ht-def-induced-boundary-orientation-outward-normal-first. -/
theorem induced_neg {f : N → M} {o : FormOrientation (𝓡∂ n) M n}
    {o' : FormOrientation I N (n - 1)} (h : o.IsInducedOnBoundary f o') :
    (-o).IsInducedOnBoundary f (-o') := by
  obtain ⟨h1, h2, h3, h4, α, α', hα, hα', hc⟩ := h
  refine ⟨h1, h2, h3, h4, -α, -α', ?_, ?_, fun y => ?_⟩
  · rw [← hα]; rfl
  · rw [← hα']; rfl
  · obtain ⟨c, hc0, e⟩ := hc y
    refine ⟨c, hc0, fun w => ?_⟩
    show (-α.toFun (f y)) _ = c * (-α'.toFun y) w
    rw [AlternatingMap.neg_apply, AlternatingMap.neg_apply, e w]
    ring

end General

section Two

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] [BoundarylessManifold I N]

/-- For `n = 2` the outward vector comes FIRST: `v` orients `T_yN` iff `ω_{f y}(-e₁, df v) > 0`.
The outward-normal-last rule would read `ω_{f y}(df v, -e₁) = -ω_{f y}(-e₁, df v)` and fails here.
Original citation: Milnor, Stasheff, Characteristic Classes, §17.
See more: Friedl, Algebraic topology I-VI, Lemma 6.50 and Example (2) after it.
Catalogue: ht-def-induced-boundary-orientation-outward-normal-first. -/
theorem two_induced_outward_first {f : N → M} {o : FormOrientation (𝓡∂ 2) M 2}
    {o' : FormOrientation I N (2 - 1)} (h : o.IsInducedOnBoundary f o')
    (α : VolumeForm (𝓡∂ 2) M 2) (hα : Quotient.mk _ α = o)
    (α' : VolumeForm I N (2 - 1)) (hα' : Quotient.mk _ α' = o') (y : N)
    (v : TangentSpace I y) :
    0 < α'.toFun y (fun _ => v) ↔
      0 < α.toFun (f y) ![(-EuclideanSpace.single 0 1 : TangentSpace (𝓡∂ 2) (f y)),
        mfderiv I (𝓡∂ 2) f y v] := by
  obtain ⟨c, hc, e⟩ := induced_rep h α hα α' hα' y
  have key : α.toFun (f y) ![(-EuclideanSpace.single 0 1 : TangentSpace (𝓡∂ 2) (f y)),
      mfderiv I (𝓡∂ 2) f y v] = c * α'.toFun y (fun _ => v) := by
    rw [← e]
    congr 1
    funext j
    fin_cases j <;> (simp; try rfl)
  rw [key]
  exact (mul_pos_iff_of_pos_left hc).symm

end Two

section Icc

/-- On `[0, 1] = Icc (0 : ℝ) 1` with its usual orientation `dx`, the induced signs are pinned:
`0` gets `-` and `1` gets `+`. In the chart at `⊥` (`t ↦ t`) `dx` is positive on `e₁`; in the
chart at `⊤` (`t ↦ 1 - t`) it is negative on `e₁`. The inward-normal rule gives the opposite
signs and fails here.
Original citation: Milnor, Stasheff, Characteristic Classes, §17.
See more: Friedl, Algebraic topology I-VI, §68.3, Definition (2), the bracketed case of a
1-dimensional manifold-with-boundary.
Catalogue: ht-def-induced-boundary-orientation-outward-normal-first. -/
theorem Icc_induced_signs {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) N] [IsManifold (𝓡 0) ∞ N]
    [BoundarylessManifold (𝓡 0) N]
    (f : N → Set.Icc (0 : ℝ) 1) (o : FormOrientation (𝓡∂ 1) (Set.Icc (0 : ℝ) 1) 1)
    (o' : FormOrientation (𝓡 0) N (1 - 1)) (h : o.IsInducedOnBoundary f o')
    (α : VolumeForm (𝓡∂ 1) (Set.Icc (0 : ℝ) 1) 1) (hα : Quotient.mk _ α = o)
    (hbot : 0 < α.toFun ⊥ (fun _ => EuclideanSpace.single 0 1))
    (htop : α.toFun ⊤ (fun _ => EuclideanSpace.single 0 1) < 0)
    (y₀ y₁ : N) (h₀ : f y₀ = ⊥) (h₁ : f y₁ = ⊤) (α' : VolumeForm (𝓡 0) N (1 - 1))
    (hα' : Quotient.mk _ α' = o') :
    α'.toFun y₀ Fin.elim0 < 0 ∧ 0 < α'.toFun y₁ Fin.elim0 := by
  have hneg : ∀ (x : Set.Icc (0 : ℝ) 1),
      α.toFun x (fun _ => -EuclideanSpace.single 0 1) =
        -α.toFun x (fun _ => EuclideanSpace.single 0 1) := by
    intro x
    have e : (fun _ : Fin 1 => (-EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))) =
        fun _ => (-1 : ℝ) • EuclideanSpace.single 0 1 := funext fun _ => (neg_one_smul ℝ _).symm
    have := (α.toFun x).map_smul_univ (fun _ => (-1 : ℝ)) (fun _ => EuclideanSpace.single 0 1)
    exact (congrArg (α.toFun x) e).trans (this.trans (by simp))
  have side : ∀ y x, f y = x → ∃ c : ℝ, 0 < c ∧
      -α.toFun x (fun _ => EuclideanSpace.single 0 1) = c * α'.toFun y Fin.elim0 := by
    intro y x hx
    obtain ⟨c, hc, e⟩ := induced_rep h α hα α' hα' y
    refine ⟨c, hc, ?_⟩
    rw [← e Fin.elim0, ← hneg, ← hx]
    congr 1
    funext j
    fin_cases j
    simp
  obtain ⟨c₀, hc₀, e₀⟩ := side y₀ ⊥ h₀
  obtain ⟨c₁, hc₁, e₁⟩ := side y₁ ⊤ h₁
  constructor
  · by_contra hn
    have := not_lt.mp hn
    nlinarith
  · by_contra hn
    have := not_lt.mp hn
    nlinarith

end Icc

section Empty

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] [BoundarylessManifold I N]

/-- Non-instance: `f` has to reach the whole boundary. If `∂M` has a point, no orientation of the
empty manifold is induced from `M`. -/
theorem not_isInducedOnBoundary_of_isEmpty [IsEmpty N] (f : N → M)
    (o : FormOrientation (𝓡∂ n) M n) (o' : FormOrientation I N (n - 1))
    (hM : ((𝓡∂ n).boundary M).Nonempty) : ¬ o.IsInducedOnBoundary f o' := by
  rintro ⟨-, -, -, h, -⟩
  obtain ⟨x, hx⟩ := hM
  rw [← h] at hx
  obtain ⟨y, -⟩ := hx
  exact isEmptyElim y

end Empty

section HalfLine

/-- What the form `halfLineForm s` of the tests below is: `s · dx` on the half-line `H¹`. -/
theorem halfLineForm_toFun (s : ℝ) (hs : s ≠ 0) (x : EuclideanHalfSpace 1)
    (v : Fin 1 → EuclideanSpace ℝ (Fin 1)) : (halfLineForm s hs).toFun x v = s * v 0 0 :=
  halfLineForm_apply s hs x v

/-- What the form `pointForm c` of the tests below is: the constant `c` on the point `ℝ⁰`. -/
theorem pointForm_toFun (c : ℝ) (hc : c ≠ 0) (y : EuclideanSpace ℝ (Fin 0))
    (w : Fin (1 - 1) → EuclideanSpace ℝ (Fin 0)) : (pointForm c hc).toFun y w = c :=
  pointForm_apply c hc y w

/-- The bracketed rule for `n = 1`, on the half-line `H¹ = [0, ∞)` with its end point `0`, for all
volume forms: `ω'` orients the end point as induced by `ω` iff the sign `ω'₀` is opposite to that
of `ω₀(e₁)`. The positive direction `e₁` points into `H¹`, so the end point gets `-` where `e₁` is
positively oriented and `+` where it is negatively oriented. -/
theorem isInducedOnBoundary_halfLine_iff (α : VolumeForm (𝓡∂ 1) (EuclideanHalfSpace 1) 1)
    (α' : VolumeForm (𝓡 0) (EuclideanSpace ℝ (Fin 0)) (1 - 1)) :
    FormOrientation.IsInducedOnBoundary
        (fun _ : EuclideanSpace ℝ (Fin 0) => (0 : EuclideanHalfSpace 1))
        (Quotient.mk _ α) (Quotient.mk _ α') ↔
      α.toFun 0 (fun _ => EuclideanSpace.single 0 1) * α'.toFun 0 Fin.elim0 < 0 := by
  have hsub : Subsingleton (EuclideanSpace ℝ (Fin 0)) := inferInstance
  have hneg : α.toFun 0 (fun _ => -EuclideanSpace.single 0 1) =
      -α.toFun 0 (fun _ => EuclideanSpace.single 0 1) := by
    have e : (fun _ : Fin 1 => (-EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))) =
        fun _ => (-1 : ℝ) • EuclideanSpace.single 0 1 := funext fun _ => (neg_one_smul ℝ _).symm
    have := (α.toFun 0).map_smul_univ (fun _ => (-1 : ℝ)) (fun _ => EuclideanSpace.single 0 1)
    exact (congrArg (α.toFun 0) e).trans (this.trans (by simp))
  have key : ∀ g : Fin 1 → EuclideanSpace ℝ (Fin 1), g 0 = -EuclideanSpace.single 0 1 →
      α.toFun 0 g = -α.toFun 0 (fun _ => EuclideanSpace.single 0 1) := fun g hg => by
    rw [← hneg]
    congr 1
    funext j
    obtain rfl : j = 0 := Subsingleton.elim j 0
    exact hg
  have hw (y : EuclideanSpace ℝ (Fin 0)) (w : Fin (1 - 1) → TangentSpace (𝓡 0) y) :
      α'.toFun y w = α'.toFun 0 Fin.elim0 := by
    obtain rfl : y = 0 := Subsingleton.elim _ _
    exact congrArg _ (funext fun i => i.elim0)
  have ha' : α'.toFun 0 Fin.elim0 ≠ 0 := fun h0 => α'.ne_zero 0 (by
    ext w
    rw [hw 0 w, h0]
    rfl)
  constructor
  · intro h
    obtain ⟨c, hc, e⟩ := induced_rep h α rfl α' rfl 0
    have h1 : -α.toFun 0 (fun _ => EuclideanSpace.single 0 1) = c * α'.toFun 0 Fin.elim0 :=
      (key _ (dif_pos rfl)).symm.trans (e Fin.elim0)
    have h2 := mul_pos hc (mul_self_pos.2 ha')
    have h3 : α.toFun 0 (fun _ => EuclideanSpace.single 0 1) * α'.toFun 0 Fin.elim0 =
        -(c * (α'.toFun 0 Fin.elim0 * α'.toFun 0 Fin.elim0)) := by
      rw [show α.toFun 0 (fun _ => EuclideanSpace.single 0 1) = -(c * α'.toFun 0 Fin.elim0) by
        linarith]
      ring
    linarith
  · intro h
    refine ⟨contMDiff_const, Topology.IsEmbedding.of_subsingleton _,
      fun y => @Function.injective_of_subsingleton _ _ hsub _, ?_, α, α', rfl, rfl,
      fun y => ⟨-α.toFun 0 (fun _ => EuclideanSpace.single 0 1) / α'.toFun 0 Fin.elim0, ?_,
        fun w => ?_⟩⟩
    · rw [boundary_halfLine]
      exact Set.range_const
    · have h1 := div_pos (neg_pos.2 h) (mul_self_pos.2 ha')
      have h2 : -(α.toFun 0 (fun _ => EuclideanSpace.single 0 1) * α'.toFun 0 Fin.elim0) /
          (α'.toFun 0 Fin.elim0 * α'.toFun 0 Fin.elim0) =
          -α.toFun 0 (fun _ => EuclideanSpace.single 0 1) / α'.toFun 0 Fin.elim0 := by
        field_simp
      rwa [h2] at h1
    · refine (key _ (dif_pos rfl)).trans ?_
      rw [hw y w]
      field_simp

/-- Example: the usual orientation `dx` of the half-line `H¹ = [0, ∞)` induces the sign `-` at its
end point, where the positive direction points in, and `-dx` induces `+`. -/
theorem isInducedOnBoundary_halfLine :
    FormOrientation.IsInducedOnBoundary
        (fun _ : EuclideanSpace ℝ (Fin 0) => (0 : EuclideanHalfSpace 1))
        (Quotient.mk _ (halfLineForm 1 one_ne_zero))
        (Quotient.mk _ (pointForm (-1) (neg_ne_zero.2 one_ne_zero))) ∧
      FormOrientation.IsInducedOnBoundary
        (fun _ : EuclideanSpace ℝ (Fin 0) => (0 : EuclideanHalfSpace 1))
        (Quotient.mk _ (halfLineForm (-1) (neg_ne_zero.2 one_ne_zero)))
        (Quotient.mk _ (pointForm 1 one_ne_zero)) := by
  constructor
  · rw [isInducedOnBoundary_halfLine_iff]
    show (1 : ℝ) * lineForm _ * (-1 : ℝ) < 0
    rw [lineForm_apply]
    simp
  · rw [isInducedOnBoundary_halfLine_iff]
    show (-1 : ℝ) * lineForm _ * (1 : ℝ) < 0
    rw [lineForm_apply]
    simp

/-- Non-instance: the usual orientation `dx` of the half-line does not induce the sign `+` at its
end point. -/
theorem not_isInducedOnBoundary_halfLine :
    ¬ FormOrientation.IsInducedOnBoundary
      (fun _ : EuclideanSpace ℝ (Fin 0) => (0 : EuclideanHalfSpace 1))
      (Quotient.mk _ (halfLineForm 1 one_ne_zero)) (Quotient.mk _ (pointForm 1 one_ne_zero)) := by
  rw [isInducedOnBoundary_halfLine_iff]
  show ¬ (1 : ℝ) * lineForm _ * (1 : ℝ) < 0
  rw [lineForm_apply]
  simp

end HalfLine

section HalfPlane

/-- What the map `edge` of the tests below is: `t ↦ (0, t)`, the edge of the half-plane
`H² = {x₁ ≥ 0}`. -/
theorem edge_val (t : EuclideanSpace ℝ (Fin 1)) : (edge t).1 = !₂[0, t 0] := by
  refine PiLp.ext fun i => ?_
  fin_cases i
  · exact edgeLinear_apply_zero t
  · exact edgeLinear_apply_one t

/-- What the form `halfPlaneForm s` of the tests below is: `s · dx₁ ∧ dx₂` on the half-plane. -/
theorem halfPlaneForm_toFun (s : ℝ) (hs : s ≠ 0) (x : EuclideanHalfSpace 2)
    (v : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    (halfPlaneForm s hs).toFun x v = s * (v 0 0 * v 1 1 - v 1 0 * v 0 1) :=
  halfPlaneForm_apply s hs x v

/-- What the form `edgeForm c` of the tests below is: `c · dt` on the line. -/
theorem edgeForm_toFun (c : ℝ) (hc : c ≠ 0) (t : EuclideanSpace ℝ (Fin 1))
    (w : Fin (2 - 1) → EuclideanSpace ℝ (Fin 1)) : (edgeForm c hc).toFun t w = c * w 0 0 :=
  edgeForm_apply c hc t w

/-- The half-plane `H² = {x₁ ≥ 0}` with its edge `t ↦ (0, t)`: for the constant forms
`s · dx₁ ∧ dx₂` and `c · dt`, the second orients the edge as induced by the first iff `s` and `c`
have opposite signs. The outward vector `-e₁` comes first, and `(-e₁, -e₂)` is positively
oriented for `dx₁ ∧ dx₂`. -/
theorem isInducedOnBoundary_halfPlane_iff (s c : ℝ) (hs : s ≠ 0) (hc : c ≠ 0) :
    FormOrientation.IsInducedOnBoundary edge (Quotient.mk _ (halfPlaneForm s hs))
      (Quotient.mk _ (edgeForm c hc)) ↔ s * c < 0 := by
  have key : ∀ (x : EuclideanHalfSpace 2) (y u : EuclideanSpace ℝ (Fin 1))
      (g : Fin 2 → EuclideanSpace ℝ (Fin 2)), g 0 = -EuclideanSpace.single 0 1 →
      g 1 = mfderiv (𝓡 1) (𝓡∂ 2) edge y u →
      (halfPlaneForm s hs).toFun x g = -s * u 0 := fun x y u g h0 h1 => by
    have h1' : g 1 = edgeLinear u := h1.trans (DFunLike.congr_fun (mfderiv_edge y) u)
    have h2 := halfPlaneForm_apply s hs x g
    rw [h0, h1', edgeLinear_apply_zero, edgeLinear_apply_one] at h2
    rw [h2]
    simp
  have h10 : ¬ ((1 : Fin 2) : ℕ) = 0 := by decide
  constructor
  · intro h
    obtain ⟨c', hc', e⟩ := induced_rep h _ rfl _ rfl 0
    have h0 : (edgeForm c hc).toFun 0 (fun _ => EuclideanSpace.single 0 1) = c * 1 := by
      show c * (EuclideanSpace.single (0 : Fin 1) (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) 0 = c * 1
      simp
    have h1 : -s * (EuclideanSpace.single (0 : Fin 1) (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) 0 =
        c' * (c * 1) :=
      ((key _ _ _ _ (dif_pos rfl) (dif_neg h10)).symm.trans
        (e fun _ => EuclideanSpace.single 0 1)).trans (congrArg (c' * ·) h0)
    have h2 : s = -(c' * c) := by
      simp only [PiLp.single_apply, if_true, mul_one] at h1
      linarith
    have h3 := mul_pos hc' (mul_self_pos.2 hc)
    rw [h2]
    nlinarith
  · intro h
    refine ⟨contMDiff_edge, isEmbedding_edge, fun y => ?_, range_edge, _, _, rfl, rfl,
      fun y => ⟨-s / c, ?_, fun w => ?_⟩⟩
    · rw [mfderiv_edge]
      exact injective_edgeLinear
    · have h1 := div_pos (neg_pos.2 h) (mul_self_pos.2 hc)
      have h2 : -(s * c) / (c * c) = -s / c := by field_simp
      rwa [h2] at h1
    · refine (key _ _ _ _ (dif_pos rfl) (dif_neg h10)).trans ?_
      have h2 (u : EuclideanSpace ℝ (Fin 1)) (hu : u = w 0) :
          (edgeForm c hc).toFun y w = c * u 0 := by
        subst hu
        rfl
      rw [h2 _ rfl]
      field_simp
      rfl

/-- Example: the usual orientation `dx₁ ∧ dx₂` of the half-plane `H² = {x₁ ≥ 0}` induces on its
edge `t ↦ (0, t)` the orientation `-dt`, the one in which the edge runs downwards, keeping the
half-plane on its left. -/
theorem isInducedOnBoundary_halfPlane :
    FormOrientation.IsInducedOnBoundary edge (Quotient.mk _ (halfPlaneForm 1 one_ne_zero))
      (Quotient.mk _ (edgeForm (-1) (neg_ne_zero.2 one_ne_zero))) :=
  (isInducedOnBoundary_halfPlane_iff _ _ _ _).2 (by norm_num)

/-- Non-instance: `dx₁ ∧ dx₂` on the half-plane `H² = {x₁ ≥ 0}` does not induce `dt` on the edge
`t ↦ (0, t)`; that is the orientation of the rule that puts the outward vector last. -/
theorem not_isInducedOnBoundary_halfPlane :
    ¬ FormOrientation.IsInducedOnBoundary edge (Quotient.mk _ (halfPlaneForm 1 one_ne_zero))
      (Quotient.mk _ (edgeForm 1 one_ne_zero)) := fun h =>
  absurd ((isInducedOnBoundary_halfPlane_iff _ _ _ _).1 h) (by norm_num)

end HalfPlane

end Manifold.FormOrientation.IsInducedOnBoundaryTests
