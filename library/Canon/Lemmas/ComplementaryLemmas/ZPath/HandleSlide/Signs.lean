/-
The signs of the Z-paths of a handle slide.
-/
import Canon.Lemmas.ComplementaryLemmas.ZPath.DetForm
import Canon.Lemmas.ComplementaryLemmas.ZPath.HandleSlide.Flow

/-!
# The signs of a handle slide

Coorientations of the descending and the ascending manifolds of the two saddles, normal frames where
they meet, and the sign of their intersection.

## Main results

* `ComplementaryLemmas.ZPath.HandleSlide.signData`: the choices behind the signs.
* `ComplementaryLemmas.ZPath.HandleSlide.sign_coorientation`: the sign is `1`.
-/

open Set Filter Bundle Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.ZPath.HandleSlide

/-- The `1`-form `a dt + b dx + c dy`. -/
def covec (a b c : ℝ) : ℝ × (Fin 2 → ℝ) →L[ℝ] Fin 1 → ℝ :=
  ContinuousLinearMap.pi fun _ ↦ a • ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ) +
    lin b c ∘L ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ)

theorem covec_apply (a b c : ℝ) (v : ℝ × (Fin 2 → ℝ)) (j : Fin 1) :
    covec a b c v j = a * v.1 + b * v.2 0 + c * v.2 1 := by
  simp [covec, lin, add_assoc]

theorem detForm_covec (a b c : ℝ) (v : Fin 1 → ℝ × (Fin 2 → ℝ)) :
    detForm (covec a b c) v = a * (v 0).1 + b * (v 0).2 0 + c * (v 0).2 1 := by
  rw [detForm_apply, Matrix.det_fin_one, Matrix.of_apply, covec_apply]

theorem detForm_covec_ne_zero {a b c : ℝ} (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    detForm (covec a b c) ≠ 0 := fun h0 ↦ by
  have key (v : ℝ × (Fin 2 → ℝ)) : a * v.1 + b * v.2 0 + c * v.2 1 = 0 :=
    (detForm_covec a b c fun _ ↦ v).symm.trans (by rw [h0]; rfl)
  rcases h with h | h | h
  · exact h (by simpa using key (1, 0))
  · exact h (by simpa using key (0, ![1, 0]))
  · exact h (by simpa using key (0, ![0, 1]))

/-- The function `6 (1 - x) y - t x (3 - 2 x)`, which vanishes on the descending manifold of
`(0, 0)`. -/
def gD (z : ℝ × (Fin 2 → ℝ)) : Fin 1 → ℝ :=
  fun _ ↦ 6 * (1 - z.2 0) * z.2 1 - z.1 * (3 * z.2 0 - 2 * z.2 0 ^ 2)

theorem gD_eq_zero {z : ℝ × (Fin 2 → ℝ)}
    (hz : (⟨z.1, z.2⟩ : Tot) ∈ descendingManifold ξ (locus 0)) : gD z = 0 :=
  funext fun _ ↦ by
    change 6 * (1 - z.2 0) * z.2 1 - z.1 * (3 * z.2 0 - 2 * z.2 0 ^ 2) = 0
    linear_combination (mem_descendingManifold_zero.1 hz).2

/-- Its derivative. -/
def gD' (z : ℝ × (Fin 2 → ℝ)) : ℝ × (Fin 2 → ℝ) →L[ℝ] Fin 1 → ℝ :=
  covec (-(3 * z.2 0 - 2 * z.2 0 ^ 2)) (-(6 * z.2 1) - z.1 * (3 - 4 * z.2 0)) (6 * (1 - z.2 0))

theorem hasFDerivAt_gD (z : ℝ × (Fin 2 → ℝ)) : HasFDerivAt gD (gD' z) z := by
  have ht := (ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)).hasFDerivAt (x := z)
  have hx := (ContinuousLinearMap.proj 0 ∘L ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ)).hasFDerivAt
    (x := z)
  have hy := (ContinuousLinearMap.proj 1 ∘L ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ)).hasFDerivAt
    (x := z)
  refine hasFDerivAt_pi.2 fun j ↦ ((((hx.const_sub 1).const_mul 6).mul hy).sub
    (ht.mul ((hx.const_mul 3).sub ((hx.pow 2).const_mul 2)))).congr_fderiv ?_
  ext v
  · simp
  · simp [lin]
    ring

/-- The function `6 x y + t (1 - x) (1 + 2 x)`, which vanishes on the ascending manifold of
`(1, 0)`. -/
def gA (z : ℝ × (Fin 2 → ℝ)) : Fin 1 → ℝ :=
  fun _ ↦ 6 * z.2 0 * z.2 1 + z.1 * (1 + z.2 0 - 2 * z.2 0 ^ 2)

theorem gA_eq_zero {z : ℝ × (Fin 2 → ℝ)}
    (hz : (⟨z.1, z.2⟩ : Tot) ∈ ascendingManifold ξ (locus 1)) : gA z = 0 :=
  funext fun _ ↦ by
    change 6 * z.2 0 * z.2 1 + z.1 * (1 + z.2 0 - 2 * z.2 0 ^ 2) = 0
    linear_combination (mem_ascendingManifold_one.1 hz).2

/-- Its derivative. -/
def gA' (z : ℝ × (Fin 2 → ℝ)) : ℝ × (Fin 2 → ℝ) →L[ℝ] Fin 1 → ℝ :=
  covec (1 + z.2 0 - 2 * z.2 0 ^ 2) (6 * z.2 1 + z.1 * (1 - 4 * z.2 0)) (6 * z.2 0)

theorem hasFDerivAt_gA (z : ℝ × (Fin 2 → ℝ)) : HasFDerivAt gA (gA' z) z := by
  have ht := (ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)).hasFDerivAt (x := z)
  have hx := (ContinuousLinearMap.proj 0 ∘L ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ)).hasFDerivAt
    (x := z)
  have hy := (ContinuousLinearMap.proj 1 ∘L ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ)).hasFDerivAt
    (x := z)
  refine hasFDerivAt_pi.2 fun j ↦ (((hx.const_mul 6).mul hy).add
    (ht.mul ((hx.const_add 1).sub ((hx.pow 2).const_mul 2)))).congr_fderiv ?_
  ext v
  · simp
  · simp [lin]
    ring

theorem continuous_covec {X : Type*} [TopologicalSpace X] {a b c : X → ℝ} (ha : Continuous a)
    (hb : Continuous b) (hc : Continuous c) : Continuous fun z ↦ covec (a z) (b z) (c z) := by
  have e : (fun z ↦ covec (a z) (b z) (c z)) =
      fun z ↦ a z • covec 1 0 0 + b z • covec 0 1 0 + c z • covec 0 0 1 := by
    funext z
    refine ContinuousLinearMap.ext fun v ↦ funext fun j ↦ ?_
    simp [covec_apply]
  rw [e]
  fun_prop

/-- The equation of the tangent spaces of the descending manifold of a critical locus. -/
def eqD (p : Set Tot) (z : ℝ × (Fin 2 → ℝ)) : ℝ × (Fin 2 → ℝ) →L[ℝ] Fin 1 → ℝ :=
  open scoped Classical in if p = locus 0 then gD' z else covec 0 1 0

/-- The equation of the tangent spaces of the ascending manifold of a critical locus. -/
def eqA (p : Set Tot) (z : ℝ × (Fin 2 → ℝ)) : ℝ × (Fin 2 → ℝ) →L[ℝ] Fin 1 → ℝ :=
  open scoped Classical in if p = locus 0 then covec 0 (-1) 0 else gA' z

theorem locus_ne : locus 1 ≠ locus 0 := fun h ↦ by
  have : (⟨0, ![1, 0]⟩ : Tot) ∈ locus 0 := h ▸ rfl
  exact one_ne_zero (congrFun this 0)

theorem isCoorientation_eqD {p : Set Tot} (hp : IsCriticalLocus f p) :
    IsCoorientationAlongPullback α (descendingManifold ξ p) fun z ↦ detForm (eqD p z) := by
  have hα : α.lo < α.hi := by norm_num [α]
  have hc (i : Fin 2) : Continuous fun z : ℝ × (Fin 2 → ℝ) ↦ z.2 i :=
    (continuous_apply i).comp _root_.continuous_snd
  rcases isCriticalLocus_iff_locus.1 hp with rfl | rfl
  · have e : eqD (locus 0) = gD' := funext fun _ ↦ if_pos rfl
    simp only [e]
    refine isCoorientationAlongPullback_detForm hα hasFDerivAt_gD ?_ fun z _ hz ↦ ?_
    · have := hc 0
      have := hc 1
      exact continuous_covec (by fun_prop) (by fun_prop) (by fun_prop)
    · exact ⟨gD_eq_zero hz, detForm_covec_ne_zero (.inr (.inr (mul_ne_zero (by norm_num)
        (sub_pos.2 (mem_descendingManifold_zero.1 hz).1.2).ne')))⟩
  · have e : eqD (locus 1) = fun _ ↦ covec 0 1 0 := funext fun _ ↦ if_neg locus_ne
    simp only [e]
    refine isCoorientationAlongPullback_detForm (G := fun z ↦ covec 0 1 0 z - 1) hα
      (fun z ↦ (covec 0 1 0).hasFDerivAt.sub_const 1) continuous_const fun z _ hz ↦ ?_
    have h : z.2 0 = 1 := mem_descendingManifold_one.1 hz
    exact ⟨funext fun j ↦ by simp [covec_apply, h],
      detForm_covec_ne_zero (.inr (.inl one_ne_zero))⟩

theorem isCoorientation_eqA {p : Set Tot} (hp : IsCriticalLocus f p) :
    IsCoorientationAlongPullback α (ascendingManifold ξ p) fun z ↦ detForm (eqA p z) := by
  have hα : α.lo < α.hi := by norm_num [α]
  have hc (i : Fin 2) : Continuous fun z : ℝ × (Fin 2 → ℝ) ↦ z.2 i :=
    (continuous_apply i).comp _root_.continuous_snd
  rcases isCriticalLocus_iff_locus.1 hp with rfl | rfl
  · have e : eqA (locus 0) = fun _ ↦ covec 0 (-1) 0 := funext fun _ ↦ if_pos rfl
    simp only [e]
    refine isCoorientationAlongPullback_detForm (G := covec 0 (-1) 0) hα
      (fun z ↦ (covec 0 (-1) 0).hasFDerivAt) continuous_const fun z _ hz ↦ ?_
    have h : z.2 0 = 0 := mem_ascendingManifold_zero.1 hz
    exact ⟨funext fun j ↦ by simp [covec_apply, h],
      detForm_covec_ne_zero (.inr (.inl (neg_ne_zero.2 one_ne_zero)))⟩
  · have e : eqA (locus 1) = gA' := funext fun _ ↦ if_neg locus_ne
    simp only [e]
    refine isCoorientationAlongPullback_detForm hα hasFDerivAt_gA ?_ fun z _ hz ↦ ?_
    · have := hc 0
      have := hc 1
      exact continuous_covec (by fun_prop) (by fun_prop) (by fun_prop)
    · exact ⟨gA_eq_zero hz, detForm_covec_ne_zero (.inr (.inr (mul_ne_zero (by norm_num)
        (mem_ascendingManifold_one.1 hz).1.1.ne')))⟩

/-- The tangent space at a point of a surface that contains the directions `(0, 1, 0)` and
`(1, 0, s)`. -/
theorem span_tangentCone {S : Set (ℝ × (Fin 2 → ℝ))} {z : ℝ × (Fin 2 → ℝ)}
    {G : ℝ × (Fin 2 → ℝ) → Fin 1 → ℝ} {L : ℝ × (Fin 2 → ℝ) →L[ℝ] Fin 1 → ℝ}
    (hG : HasFDerivAt G L z) (hS : ∀ w ∈ S, G w = 0) (hz : G z = 0) {s : ℝ}
    (h1 : (0, ![1, 0]) ∈ tangentConeAt ℝ S z) (h2 : (1, ![0, s]) ∈ tangentConeAt ℝ S z)
    (hL : ∀ v, L v = 0 → v.2 1 = v.1 * s) :
    Submodule.span ℝ (tangentConeAt ℝ S z) = L.ker := by
  refine le_antisymm (Submodule.span_le.2 fun v hv ↦
    apply_eq_zero_of_mem_tangentCone hG.hasFDerivWithinAt hS hz hv) fun v hv ↦ ?_
  have e : v = v.2 0 • (0, ![1, 0]) + v.1 • (1, ![0, s]) :=
    Prod.ext (by simp) (funext (Fin.forall_fin_two.2 ⟨by simp, by simp [hL v hv]⟩))
  rw [e]
  exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span h1))
    (Submodule.smul_mem _ _ (Submodule.subset_span h2))

/-- Lines in a surface give directions in its tangent space. -/
theorem mem_tangentCone_lines {S : Set (ℝ × (Fin 2 → ℝ))} {x s : ℝ}
    (h1 : ∀ᶠ r in 𝓝 x, ((0 : ℝ), ![r, 0]) ∈ S) (h2 : ∀ᶠ r in 𝓝 (0 : ℝ), (r, ![x, r * s]) ∈ S) :
    (0, ![1, 0]) ∈ tangentConeAt ℝ S (0, ![x, 0]) ∧
      (1, ![0, s]) ∈ tangentConeAt ℝ S (0, ![x, 0]) := by
  have d1 : HasDerivAt (fun r : ℝ ↦ ((0 : ℝ), ![r, 0])) (0, ![1, 0]) x :=
    (hasDerivAt_const x 0).prodMk (hasDerivAt_pi.2 (Fin.forall_fin_two.2
      ⟨hasDerivAt_id x, hasDerivAt_const x 0⟩))
  have d2 : HasDerivAt (fun r : ℝ ↦ (r, ![x, r * s])) (1, ![0, s]) 0 :=
    (hasDerivAt_id 0).prodMk (hasDerivAt_pi.2 (Fin.forall_fin_two.2
      ⟨hasDerivAt_const 0 x, (hasDerivAt_mul_const s)⟩))
  have e : ((0 : ℝ), ![x, 0 * s]) = (0, ![x, 0]) := by rw [zero_mul]
  exact ⟨mem_tangentCone_of_hasDerivAt d1 h1, e ▸ mem_tangentCone_of_hasDerivAt d2 h2⟩

theorem eventually_mem_Icc : ∀ᶠ r in 𝓝 (0 : ℝ), r ∈ Icc α.lo α.hi :=
  Icc_mem_nhds (by norm_num [α]) (by norm_num [α])

theorem span_eqD {x : ℝ} (hx : x ∈ Ioo 0 1) :
    Submodule.span ℝ (tangentConeAt ℝ (pullbackChart α.toFun 0 ⁻¹' descendingManifold ξ (locus 0) ∩
      Icc α.lo α.hi ×ˢ univ) (0, ![x, 0])) = (eqD (locus 0) (0, ![x, 0])).ker := by
  have h1 : 1 - x ≠ 0 := (sub_pos.2 hx.2).ne'
  obtain ⟨e1, e2⟩ := mem_tangentCone_lines (S := pullbackChart α.toFun 0 ⁻¹'
    descendingManifold ξ (locus 0) ∩ Icc α.lo α.hi ×ˢ univ) (x := x)
    (s := x * (3 - 2 * x) / (6 * (1 - x)))
    ((isOpen_Ioo.eventually_mem hx).mono fun r hr ↦ ⟨mem_descendingManifold_zero.2
      ⟨⟨hr.1.le, hr.2⟩, by simp [α]⟩, eventually_mem_Icc.self_of_nhds, trivial⟩)
    (eventually_mem_Icc.mono fun r hr ↦ ⟨mem_descendingManifold_zero.2 ⟨⟨hx.1.le, hx.2⟩, by
      simp [α]
      field_simp⟩, hr, trivial⟩)
  rw [show eqD (locus 0) = gD' from funext fun _ ↦ if_pos rfl]
  refine span_tangentCone (hasFDerivAt_gD _) (fun w hw ↦ gD_eq_zero hw.1)
    (funext fun _ ↦ by simp [gD]) e1 e2 fun v hv ↦ ?_
  have := congrFun hv 0
  rw [gD', covec_apply] at this
  simp at this
  field_simp
  linear_combination this

theorem span_eqA {x : ℝ} (hx : x ∈ Ioo 0 1) :
    Submodule.span ℝ (tangentConeAt ℝ (pullbackChart α.toFun 0 ⁻¹' ascendingManifold ξ (locus 1) ∩
      Icc α.lo α.hi ×ˢ univ) (0, ![x, 0])) = (eqA (locus 1) (0, ![x, 0])).ker := by
  have h0 : x ≠ 0 := hx.1.ne'
  obtain ⟨e1, e2⟩ := mem_tangentCone_lines (S := pullbackChart α.toFun 0 ⁻¹'
    ascendingManifold ξ (locus 1) ∩ Icc α.lo α.hi ×ˢ univ) (x := x)
    (s := -((1 - x) * (1 + 2 * x)) / (6 * x))
    ((isOpen_Ioo.eventually_mem hx).mono fun r hr ↦ ⟨mem_ascendingManifold_one.2
      ⟨⟨hr.1, hr.2.le⟩, by simp [α]⟩, eventually_mem_Icc.self_of_nhds, trivial⟩)
    (eventually_mem_Icc.mono fun r hr ↦ ⟨mem_ascendingManifold_one.2 ⟨⟨hx.1, hx.2.le⟩, by
      simp [α]
      field_simp⟩, hr, trivial⟩)
  rw [show eqA (locus 1) = gA' from funext fun _ ↦ if_neg locus_ne]
  refine span_tangentCone (hasFDerivAt_gA _) (fun w hw ↦ gA_eq_zero hw.1)
    (funext fun _ ↦ by simp [gA]) e1 e2 fun v hv ↦ ?_
  have := congrFun hv 0
  rw [gA', covec_apply] at this
  simp at this
  field_simp
  linear_combination this

/-- The coordinates `(t, x, y)`. -/
def coords : ℝ × (Fin 2 → ℝ) →L[ℝ] Fin 3 → ℝ :=
  ContinuousLinearMap.pi ![ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ),
    ContinuousLinearMap.proj 0 ∘L ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ),
    ContinuousLinearMap.proj 1 ∘L ContinuousLinearMap.snd ℝ ℝ (Fin 2 → ℝ)]

theorem detForm_coords (v : Fin 3 → ℝ × (Fin 2 → ℝ)) :
    detForm coords v =
      (v 0).1 * ((v 1).2 0 * (v 2).2 1 - (v 1).2 1 * (v 2).2 0) -
      (v 0).2 0 * ((v 1).1 * (v 2).2 1 - (v 1).2 1 * (v 2).1) +
      (v 0).2 1 * ((v 1).1 * (v 2).2 0 - (v 1).2 0 * (v 2).1) := by
  rw [detForm_apply, Matrix.det_fin_three]
  simp [coords]
  ring

theorem detForm_coords_ne_zero : detForm coords ≠ 0 := fun h ↦ by
  have := detForm_coords ![(1, 0), (0, ![1, 0]), (0, ![0, 1])]
  rw [h] at this
  simp at this

theorem finrank_eq : 3 = Module.finrank ℝ (ℝ × (Fin 2 → ℝ)) := by simp

/-- The orientation `dt ∧ dx ∧ dy`. -/
def or3 : Orientation ℝ (ℝ × (Fin 2 → ℝ)) (Fin (Module.finrank ℝ (ℝ × (Fin 2 → ℝ)))) :=
  orient coords finrank_eq detForm_coords_ne_zero

theorem finrank_fiber : 2 = Module.finrank ℝ (Fin 2 → ℝ) := by simp

/-- The form `dx ∧ dy` of the fibre. -/
theorem detForm_id (v : Fin 2 → Fin 2 → ℝ) :
    detForm (ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) v = v 0 0 * v 1 1 - v 0 1 * v 1 0 :=
  Matrix.det_fin_two _

theorem detForm_id_ne_zero : detForm (ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) ≠ 0 := fun h ↦ by
  have := detForm_id ![![1, 0], ![0, 1]]
  rw [h] at this
  simp at this

/-- The orientation `dx ∧ dy` of the fibre. -/
def or2 : Orientation ℝ (Fin 2 → ℝ) (Fin (Module.finrank ℝ (Fin 2 → ℝ))) :=
  orient (ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) finrank_fiber detForm_id_ne_zero

/-- The frame `∂/∂t, v` is positive if and only if the frame `v` of the fibre is. -/
theorem pos_parameterFrame
    (e : Module.finrank ℝ (Fin 2 → ℝ) + 1 = Module.finrank ℝ (ℝ × (Fin 2 → ℝ)))
    (v : Fin (Module.finrank ℝ (Fin 2 → ℝ)) → Fin 2 → ℝ) :
    0 < or3.someVector (parameterFrame v ∘ Fin.cast e.symm) ↔ 0 < or2.someVector v := by
  rw [← sign_eq_one_iff, ← sign_eq_one_iff, or2, or3, sign_orient, sign_orient,
    detForm_id, detForm_coords]
  refine iff_of_eq (congrArg (SignType.sign · = 1) ?_)
  change 1 * (v (Fin.cast finrank_fiber 0) 0 * v (Fin.cast finrank_fiber 1) 1 -
    v (Fin.cast finrank_fiber 0) 1 * v (Fin.cast finrank_fiber 1) 0) -
    0 * (0 * v (Fin.cast finrank_fiber 1) 1 - v (Fin.cast finrank_fiber 0) 1 * 0) +
    0 * (0 * v (Fin.cast finrank_fiber 1) 0 - v (Fin.cast finrank_fiber 0) 0 * 0) = _
  simp

theorem morseIndex_of_mem {p : Set Tot} (hp : IsCriticalLocus f p) {i : ℕ}
    (hi : ∀ x ∈ p, morseIndex 𝓘(ℝ, Fin 2 → ℝ) (fiberRep f x.proj) (trivializationCoord x) = i) :
    i = 1 := by
  rcases isCriticalLocus_iff_locus.1 hp with rfl | rfl
  exacts [(hi ⟨0, ![0, 0]⟩ rfl).symm.trans (morseIndex_fiberRep _ (mem_insert _ _)),
    (hi ⟨0, ![1, 0]⟩ rfl).symm.trans (morseIndex_fiberRep _ (mem_insert_of_mem _ rfl))]

/-- The equations of both tangent spaces and the field at a point `(0, x, 0)`. -/
theorem eq_of_isIIPoint {t : ℝ} {w : Fin 2 → ℝ} {p q : Set Tot} {i : ℕ}
    (h : IsIIPoint f ξ α t w p q i) :
    eqD p (t, w) = covec (-(3 * w 0 - 2 * w 0 ^ 2)) 0 (6 * (1 - w 0)) ∧
      eqA q (t, w) = covec (1 + w 0 - 2 * w 0 ^ 2) 0 (6 * w 0) ∧
      -ξ (pullbackChart α.toFun t (t, w)) = ![w 0 - w 0 ^ 2, 0] := by
  obtain ⟨rfl, -, hw, rfl, rfl, rfl⟩ := isIIPoint_iff.1 h
  refine ⟨(if_pos rfl).trans (by simp [gD', hw]), (if_neg locus_ne).trans (by simp [gA', hw]),
    funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)⟩
  · change -(w 0 ^ 2 - w 0) = w 0 - w 0 ^ 2
    ring
  · change -((1 - 2 * w 0) * w 1 - 0 * (w 0 - w 0 ^ 2)) = 0
    rw [hw]
    ring

/-- Normal frames of the two manifolds at a point `(0, x, 0)`. -/
def coorientation {t : ℝ} {w : Fin 2 → ℝ} {p q : Set Tot} {i : ℕ} (h : IsIIPoint f ξ α t w p q i) :
    IICoorientation ξ α t w p q (detForm (eqD p (t, w))) (detForm (eqA q (t, w))) :=
  have e := isIIPoint_iff.1 h
  have e' := eq_of_isIIPoint h
  have hw : w = ![w 0, 0] := funext (Fin.forall_fin_two.2 ⟨rfl, e.2.2.1⟩)
  have h0 : 0 < w 0 := e.2.1.1
  have h1 : 0 < 1 - w 0 := sub_pos.2 e.2.1.2
  iiCoorientation (fun _ ↦ (-1, ![0, (1 - w 0) * (1 + 2 * w 0) / (6 * w 0)]))
    (fun _ ↦ (1, ![0, w 0 * (3 - 2 * w 0) / (6 * (1 - w 0))])) h.2.2.2.2.2.1
    (by
      obtain ⟨rfl, hx, -, rfl, rfl, rfl⟩ := e
      rw [hw]
      exact span_eqD hx)
    (by
      obtain ⟨rfl, hx, -, rfl, rfl, rfl⟩ := e
      rw [hw]
      exact span_eqA hx)
    (by
      rw [e'.1, detForm_covec]
      simp
      have : 0 < w 0 * (3 - 2 * w 0) := by nlinarith
      have : 0 < (1 - w 0) * (1 + 2 * w 0) / (6 * w 0) := by positivity
      nlinarith [mul_pos h1 this])
    (by
      rw [e'.2.1, detForm_covec]
      simp
      have h3 : 0 < w 0 * (3 - 2 * w 0) := by nlinarith
      have : 0 < w 0 * (3 - 2 * w 0) / (6 * (1 - w 0)) := by positivity
      nlinarith [mul_pos h0 this])
    (fun j ↦ funext fun l ↦ by
      rw [e'.2.1, covec_apply]
      simp
      field_simp
      ring)
    (fun j ↦ funext fun l ↦ by
      rw [e'.1, covec_apply]
      simp
      field_simp
      ring) (by simp)
    (fun h2 ↦ by
      have := congrFun (congrArg Prod.snd h2) 0
      rw [e'.2.2] at this
      simp at this
      nlinarith [mul_pos h0 h1])
    (funext fun l ↦ by rw [e'.2.2, e'.1, covec_apply]; simp)
    (funext fun l ↦ by rw [e'.2.2, e'.2.1, covec_apply]; simp)

theorem sign_coorientation {t : ℝ} {w : Fin 2 → ℝ} {p q : Set Tot} {i : ℕ}
    (h : IsIIPoint f ξ α t w p q i) : (coorientation h).sign or3 = 1 := by
  have e := isIIPoint_iff.1 h
  have e' := (eq_of_isIIPoint h).2.2
  have h0 : 0 < w 0 := e.2.1.1
  have h1 : 0 < 1 - w 0 := sub_pos.2 e.2.1.2
  rw [IICoorientation.sign, or3, sign_orient, detForm_coords]
  rw [sign_pos]
  · rfl
  · change 0 < 0 * (0 * (w 0 * (3 - 2 * w 0) / (6 * (1 - w 0))) -
      (1 - w 0) * (1 + 2 * w 0) / (6 * w 0) * 0) -
      (-ξ (pullbackChart α.toFun t (t, w))) 0 * (-1 * (w 0 * (3 - 2 * w 0) / (6 * (1 - w 0))) -
        (1 - w 0) * (1 + 2 * w 0) / (6 * w 0) * 1) +
      (-ξ (pullbackChart α.toFun t (t, w))) 1 * (-1 * 0 - 0 * 1)
    rw [e']
    have h3 : 0 < w 0 * (3 - 2 * w 0) := by nlinarith
    have h4 : 0 < w 0 * (3 - 2 * w 0) / (6 * (1 - w 0)) := by positivity
    have h5 : 0 < (1 - w 0) * (1 + 2 * w 0) / (6 * w 0) := by positivity
    have h6 : 0 < w 0 - w 0 ^ 2 := by nlinarith [mul_pos h0 h1]
    simp
    nlinarith [mul_pos h6 h4, mul_pos h6 h5]

/-- The choices behind the signs. -/
def signData : IISignData f ξ α where
  fibreOrientation := fun _ ↦ or2
  orientation := fun _ ↦ or3
  isOrientation := fun z _ v hv ↦ eventually_mem_nhdsWithin.mono fun _ hz' ↦ by
    rwa [fderivWithin_pullbackTransition (by norm_num [α]) _ _ hz']
  orientation_iff := fun _ _ ↦ pos_parameterFrame
  codimD := fun _ ↦ 1
  codimA := fun _ ↦ 1
  codimD_eq := fun p i hp hi ↦ by rw [morseIndex_of_mem hp hi]; simp
  codimA_eq := fun p i hp hi ↦ (morseIndex_of_mem hp hi).symm
  coD := fun p z ↦ detForm (eqD p z)
  coA := fun p z ↦ detForm (eqA p z)
  isCoorientationD := fun _ ↦ isCoorientation_eqD
  isCoorientationA := fun _ ↦ isCoorientation_eqA
  normalised := by
    intro t _ p hp w hw e u v hu hv hcD hcA
    have key {s : Set (Fin 2 → ℝ)} {c : ℝ} (hs : ∀ w' ∈ s, w' 0 = c) (hc : w 0 = c) :
        Submodule.span ℝ (tangentConeAt ℝ s w) ≤
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).ker :=
      Submodule.span_le.2 fun z hz ↦ apply_eq_zero_of_mem_tangentCone
        (g := fun w' ↦ w' 0 - c) ((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) w).sub_const
          c).hasFDerivWithinAt (fun w' hw' ↦ sub_eq_zero.2 (hs w' hw')) (sub_eq_zero.2 hc) hz
    rw [← sign_eq_one_iff, or2, sign_orient, sign_eq_one_iff, detForm_id]
    change 0 < u (0 : Fin 1) 0 * v (0 : Fin 1) 1 - u (0 : Fin 1) 1 * v (0 : Fin 1) 0
    rcases isCriticalLocus_iff_locus.1 hp with rfl | rfl
    · have hw : w = ![0, 0] := hw
      have hu0 : u (0 : Fin 1) 0 = 0 :=
        key (fun w' hw' ↦ mem_ascendingManifold_zero.1 hw') (congrFun hw 0) (hu (0 : Fin 1))
      rw [show eqD (locus 0) = gD' from funext fun _ ↦ if_pos rfl, gD', detForm_covec, hw] at hcD
      rw [show eqA (locus 0) = fun _ ↦ covec 0 (-1) 0 from funext fun _ ↦ if_pos rfl,
        detForm_covec] at hcA
      simp [hu0] at hcD hcA ⊢
      nlinarith
    · have hw : w = ![1, 0] := hw
      have hv0 : v (0 : Fin 1) 0 = 0 :=
        key (fun w' hw' ↦ mem_descendingManifold_one.1 hw') (congrFun hw 0) (hv (0 : Fin 1))
      rw [show eqD (locus 1) = fun _ ↦ covec 0 1 0 from funext fun _ ↦ if_neg locus_ne,
        detForm_covec] at hcD
      rw [show eqA (locus 1) = gA' from funext fun _ ↦ if_neg locus_ne, gA', detForm_covec, hw]
        at hcA
      simp [hv0] at hcD hcA ⊢
      nlinarith
  coorientation := fun _ _ _ _ _ ↦ coorientation
  sign := fun _ ↦ 1
  sign_eq := fun _ _ _ _ _ _ _ _ _ h _ ↦ (sign_coorientation h).symm
  sign_eq_one := fun _ _ _ ↦ rfl

end ComplementaryLemmas.ZPath.HandleSlide
