/-
A proper submanifold of the ball extended radially to Euclidean space.
-/
import Canon.Lemmas.FoxMilnor.DoubleChart

/-!
# The radial extension of a proper submanifold of the ball

The radial retraction of `ℝⁿ` onto the closed unit ball fixes the ball and sends a point outside
it to the point of the sphere in its direction.  The preimage of a set `D` of the ball is `D`
continued radially to infinity.  If `D` is a proper submanifold, so with boundary on the sphere,
the extension is a closed locally flat submanifold of `ℝⁿ` without boundary: a half-space chart at
a boundary point continues to negative values of the normal coordinate `1 - ‖x‖`.

So a slice disc becomes a plane in `ℝ⁴` which is the cone on the knot outside the ball, and no
manifold with boundary is needed to speak of the branched covers of the disc.

## Main definitions and results

* `CassonGordon.radialRetract`: the retraction onto the closed unit ball.
* `CassonGordon.radialExtension D`: the preimage of `D` under the retraction.
* `CassonGordon.hasFlatChartAt_radialExtension`: it is locally flat.
* `CassonGordon.radialExtensionHomeomorph`: the extension of a disc is a plane.
-/

open Metric Set TopManifold FoxMilnor

namespace CassonGordon

variable {n : ℕ}

/-- The radial retraction of `ℝⁿ` onto its closed unit ball. -/
noncomputable def radialRetract (x : EuclideanSpace ℝ (Fin n)) :
    closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  ⟨(max 1 ‖x‖)⁻¹ • x, by
    have h : 0 < max 1 ‖x‖ := one_pos.trans_le (le_max_left _ _)
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg h.le,
      inv_mul_le_iff₀ h, mul_one]
    exact le_max_right _ _⟩

/-- The radial retraction is continuous. -/
theorem continuous_radialRetract : Continuous (radialRetract : EuclideanSpace ℝ (Fin n) → _) :=
  Continuous.subtype_mk (((continuous_const.max continuous_norm).inv₀ fun _ =>
    (one_pos.trans_le (le_max_left _ _)).ne').smul continuous_id) _

/-- The radial retraction fixes the closed unit ball. -/
theorem radialRetract_of_norm_le {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≤ 1) :
    (radialRetract x : EuclideanSpace ℝ (Fin n)) = x := by
  simp [radialRetract, max_eq_left hx]

/-- The radial retraction is the inclusion inverse on points of the ball. -/
theorem radialRetract_coe (y : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    radialRetract (y : EuclideanSpace ℝ (Fin n)) = y :=
  Subtype.ext (radialRetract_of_norm_le (mem_closedBall_zero_iff.1 y.2))

/-- Outside the ball the retraction is the direction. -/
theorem coe_radialRetract_of_one_le {x : EuclideanSpace ℝ (Fin n)} (hx : 1 ≤ ‖x‖) :
    (radialRetract x : EuclideanSpace ℝ (Fin n)) = ‖x‖⁻¹ • x := by
  simp [radialRetract, max_eq_right hx]

/-- A point is its retraction scaled by the larger of `1` and its norm. -/
theorem max_smul_radialRetract (x : EuclideanSpace ℝ (Fin n)) :
    max 1 ‖x‖ • (radialRetract x : EuclideanSpace ℝ (Fin n)) = x := by
  simp [radialRetract, smul_smul, (one_pos.trans_le (le_max_left 1 ‖x‖)).ne']

/-- The retraction lands on the sphere exactly from outside the open ball. -/
theorem norm_radialRetract_eq_one_iff (x : EuclideanSpace ℝ (Fin n)) :
    ‖(radialRetract x : EuclideanSpace ℝ (Fin n))‖ = 1 ↔ 1 ≤ ‖x‖ := by
  rcases le_total ‖x‖ 1 with h | h
  · rw [radialRetract_of_norm_le h]
    exact ⟨fun h' => h'.ge, fun h' => le_antisymm h h'⟩
  · rw [coe_radialRetract_of_one_le h, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (one_pos.trans_le h).ne']
    simp [h]

/-- The retraction of a multiple of a point of the sphere by a number at least one. -/
theorem radialRetract_smul {y : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1} {c : ℝ} (hc : 1 ≤ c)
    (hy : c = 1 ∨ ‖(y : EuclideanSpace ℝ (Fin n))‖ = 1) :
    radialRetract (c • (y : EuclideanSpace ℝ (Fin n))) = y := by
  rcases hy with rfl | hy
  · rw [one_smul, radialRetract_coe]
  · have hn : ‖c • (y : EuclideanSpace ℝ (Fin n))‖ = c := by
      rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans hc), hy, mul_one]
    refine Subtype.ext ?_
    rw [coe_radialRetract_of_one_le (hn.symm ▸ hc), hn, smul_smul,
      inv_mul_cancel₀ (one_pos.trans_le hc).ne', one_smul]

/-- The radial extension of a subset of the closed unit ball. -/
def radialExtension (D : Set (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  radialRetract ⁻¹' D

/-- The radial extension of a closed set is closed. -/
theorem isClosed_radialExtension {D : Set (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)}
    (hD : IsClosed D) : IsClosed (radialExtension D) :=
  hD.preimage continuous_radialRetract

/-- A point of the ball scaled by `max 1 c` has this as the larger of `1` and its norm, when the
factor is one or the point is on the sphere. -/
theorem max_one_norm_smul {y : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1} {c : ℝ} (hc : 1 ≤ c)
    (hy : c = 1 ∨ ‖(y : EuclideanSpace ℝ (Fin n))‖ = 1) :
    max 1 ‖c • (y : EuclideanSpace ℝ (Fin n))‖ = c := by
  rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans hc)]
  rcases hy with rfl | hy
  · rw [one_mul, max_eq_left (mem_closedBall_zero_iff.1 y.2)]
  · rw [hy, mul_one, max_eq_right hc]

/-- Along a map of balls which carries sphere to sphere, the image of the retraction of a point
is on the sphere unless the point is in the ball. -/
theorem eq_one_or_norm_eq_one {k : ℕ} {D : Set (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)}
    (h : closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 ≃ₜ D)
    (hs : ∀ p, ‖((h p).1 : EuclideanSpace ℝ (Fin n))‖ = 1 ↔
      ‖(p : EuclideanSpace ℝ (Fin k))‖ = 1) (v : EuclideanSpace ℝ (Fin k)) :
    max 1 ‖v‖ = 1 ∨ ‖((h (radialRetract v)).1 : EuclideanSpace ℝ (Fin n))‖ = 1 := by
  rcases le_total ‖v‖ 1 with hv | hv
  · exact Or.inl (max_eq_left hv)
  · exact Or.inr ((hs _).2 ((norm_radialRetract_eq_one_iff v).2 hv))

/-- The radially continued image of a point of a disc lies in the extension of the disc. -/
theorem smul_apply_mem_radialExtension {k : ℕ}
    {D : Set (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)}
    (h : closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 ≃ₜ D)
    (hs : ∀ p, ‖((h p).1 : EuclideanSpace ℝ (Fin n))‖ = 1 ↔
      ‖(p : EuclideanSpace ℝ (Fin k))‖ = 1) (v : EuclideanSpace ℝ (Fin k)) :
    max 1 ‖v‖ • ((h (radialRetract v)).1 : EuclideanSpace ℝ (Fin n)) ∈ radialExtension D := by
  show radialRetract _ ∈ D
  rw [radialRetract_smul (le_max_left _ _) (eq_one_or_norm_eq_one h hs v)]
  exact (h (radialRetract v)).2

/-- The radial continuation of a homeomorphism of closed balls that carries sphere to sphere:
the extension of the image of a disc is a Euclidean space. -/
noncomputable def radialExtensionHomeomorph {k : ℕ}
    {D : Set (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)}
    (h : closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 ≃ₜ D)
    (hs : ∀ p, ‖((h p).1 : EuclideanSpace ℝ (Fin n))‖ = 1 ↔
      ‖(p : EuclideanSpace ℝ (Fin k))‖ = 1) :
    EuclideanSpace ℝ (Fin k) ≃ₜ radialExtension D where
  toFun v := ⟨max 1 ‖v‖ • ((h (radialRetract v)).1 : EuclideanSpace ℝ (Fin n)),
    smul_apply_mem_radialExtension h hs v⟩
  invFun x := max 1 ‖(x : EuclideanSpace ℝ (Fin n))‖ •
    (h.symm ⟨radialRetract (x : EuclideanSpace ℝ (Fin n)), x.2⟩ : EuclideanSpace ℝ (Fin k))
  left_inv v := by
    have hc := le_max_left 1 ‖v‖
    have hw := eq_one_or_norm_eq_one h hs v
    have he : (⟨radialRetract (max 1 ‖v‖ • ((h (radialRetract v)).1 : EuclideanSpace ℝ (Fin n))),
        smul_apply_mem_radialExtension h hs v⟩ : D) =
          h (radialRetract v) := Subtype.ext (radialRetract_smul hc hw)
    show max 1 ‖max 1 ‖v‖ • ((h (radialRetract v)).1 : EuclideanSpace ℝ (Fin n))‖ • _ = v
    rw [max_one_norm_smul hc hw]
    conv_rhs => rw [← max_smul_radialRetract v]
    exact congrArg (fun z : closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 =>
      max 1 ‖v‖ • (z : EuclideanSpace ℝ (Fin k)))
        ((congrArg h.symm he).trans (h.symm_apply_apply _))
  right_inv := by
    rintro ⟨x, hx⟩
    set p := h.symm ⟨radialRetract x, hx⟩ with hp
    have hc := le_max_left 1 ‖x‖
    have hw : max 1 ‖x‖ = 1 ∨ ‖(p : EuclideanSpace ℝ (Fin k))‖ = 1 := by
      rcases le_total ‖x‖ 1 with h' | h'
      · exact Or.inl (max_eq_left h')
      · refine Or.inr ((hs p).1 ?_)
        rw [hp, h.apply_symm_apply]
        exact (norm_radialRetract_eq_one_iff x).2 h'
    refine Subtype.ext ?_
    show max 1 ‖max 1 ‖x‖ • (p : EuclideanSpace ℝ (Fin k))‖ •
      ((h (radialRetract _)).1 : EuclideanSpace ℝ (Fin n)) = x
    rw [max_one_norm_smul hc hw, radialRetract_smul hc hw, hp, h.apply_symm_apply]
    exact max_smul_radialRetract x
  continuous_toFun := Continuous.subtype_mk ((continuous_const.max continuous_norm).smul
    (continuous_subtype_val.comp (continuous_subtype_val.comp
      (h.continuous.comp continuous_radialRetract)))) _
  continuous_invFun := ((continuous_const.max continuous_norm).comp continuous_subtype_val).smul
    (continuous_subtype_val.comp (h.symm.continuous.comp
      ((continuous_radialRetract.comp continuous_subtype_val).subtype_mk _)))

/-- The open ball of `ℝⁿ` as a chart with values in the closed ball. -/
noncomputable def interiorChart (n : ℕ) :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
      (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) where
  toFun := radialRetract
  invFun := Subtype.val
  source := {x | ‖x‖ < 1}
  target := {y | ‖(y : EuclideanSpace ℝ (Fin n))‖ < 1}
  map_source' x hx := by
    show ‖(radialRetract x : EuclideanSpace ℝ (Fin n))‖ < 1
    rwa [radialRetract_of_norm_le (le_of_lt hx)]
  map_target' _ hy := hy
  left_inv' _ hx := radialRetract_of_norm_le (le_of_lt hx)
  right_inv' y _ := radialRetract_coe y
  open_source := isOpen_lt continuous_norm continuous_const
  open_target := isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const
  continuousOn_toFun := continuous_radialRetract.continuousOn
  continuousOn_invFun := continuous_subtype_val.continuousOn

/-- At a point of the open ball the extension has the chart of the set. -/
theorem hasFlatChartAt_radialExtension_of_lt {k : ℕ}
    {D : Set (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)} {x : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ < 1) (h : HasFlatChartAt n k D (radialRetract x)) :
    HasFlatChartAt n k (radialExtension D) x := by
  obtain ⟨Φ, hxs, hΦ⟩ := h
  refine ⟨(interiorChart n).trans Φ, ⟨hx, hxs⟩, image_source_inter_eq_of_mem_iff _ _ _ ?_⟩
  rintro z ⟨-, hz⟩
  exact mem_iff_of_image_source_inter_eq Φ hΦ hz

section Boundary

variable [NeZero n]

/-- The projection of `ℝⁿ` onto the closed half-space `y₀ ≥ 0`: a negative zeroth coordinate
becomes zero. -/
noncomputable def posZero (w : EuclideanSpace ℝ (Fin n)) : EuclideanHalfSpace n :=
  ⟨setZeroth w (max (w 0) 0), by rw [setZeroth_apply_zero]; exact le_max_right _ _⟩

theorem continuous_posZero : Continuous (posZero : EuclideanSpace ℝ (Fin n) → _) :=
  Continuous.subtype_mk (continuous_setZeroth.comp (continuous_id.prodMk
    (((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).max continuous_const))) _

theorem coe_posZero_apply_zero (w : EuclideanSpace ℝ (Fin n)) :
    (posZero w).1 0 = max (w 0) 0 :=
  setZeroth_apply_zero _ _

/-- Moving a point of the hyperplane to negative values and projecting back gives it back; so
does not moving it. -/
theorem posZero_setZeroth {y : EuclideanHalfSpace n} {t : ℝ} (ht : t = y.1 0 ∨ y.1 0 = 0 ∧ t ≤ 0) :
    posZero (setZeroth y.1 t) = y := by
  refine Subtype.ext ?_
  show setZeroth (setZeroth y.1 t) (max (setZeroth y.1 t 0) 0) = y.1
  rw [setZeroth_apply_zero, setZeroth_setZeroth]
  rcases ht with rfl | ⟨h0, ht⟩
  · rw [max_eq_left y.2, setZeroth_self]
  · rw [max_eq_right ht]
    exact (congrArg (setZeroth y.1) h0.symm).trans (setZeroth_self y.1)

variable (Φ : OpenPartialHomeomorph (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
  (EuclideanHalfSpace n))

/-- The radial continuation of a half-space chart of the ball: the chart of the retraction, with
the zeroth coordinate lowered by the amount by which the norm exceeds one. -/
noncomputable def extensionChart :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) where
  toFun x := setZeroth (Φ (radialRetract x)).1 ((Φ (radialRetract x)).1 0 + 1 - max 1 ‖x‖)
  invFun w := (1 + max (-(w 0)) 0) • (Φ.symm (posZero w) : EuclideanSpace ℝ (Fin n))
  source := radialRetract ⁻¹' Φ.source
  target := posZero ⁻¹' Φ.target
  map_source' x hx := by
    show posZero _ ∈ Φ.target
    rw [posZero_setZeroth]
    · exact Φ.map_source hx
    · rcases le_total ‖x‖ 1 with h | h
      · exact Or.inl (by rw [max_eq_left h]; ring)
      · have h0 := (coe_apply_zero_eq_zero_iff Φ hx).2 ((norm_radialRetract_eq_one_iff x).2 h)
        exact Or.inr ⟨h0, by rw [h0, max_eq_right h]; linarith⟩
  map_target' w hw := by
    show radialRetract _ ∈ Φ.source
    rw [radialRetract_smul (le_add_of_nonneg_right (le_max_right _ _))]
    · exact Φ.map_target hw
    · rcases le_total 0 (w 0) with h | h
      · exact Or.inl (by rw [max_eq_right (neg_nonpos.2 h), add_zero])
      · refine Or.inr ((coe_apply_zero_eq_zero_iff Φ (Φ.map_target hw)).1 ?_)
        rw [Φ.right_inv hw, coe_posZero_apply_zero, max_eq_right h]
  left_inv' x hx := by
    have h1 : max (-(setZeroth (Φ (radialRetract x)).1
        ((Φ (radialRetract x)).1 0 + 1 - max 1 ‖x‖) 0)) 0 = max 1 ‖x‖ - 1 := by
      rw [setZeroth_apply_zero]
      rcases le_total ‖x‖ 1 with h | h
      · rw [max_eq_left h]
        have := (Φ (radialRetract x)).2
        rw [max_eq_right (by linarith)]
        ring
      · rw [(coe_apply_zero_eq_zero_iff Φ hx).2 ((norm_radialRetract_eq_one_iff x).2 h),
          max_eq_right h, max_eq_left (by linarith)]
        ring
    have h2 : posZero (setZeroth (Φ (radialRetract x)).1
        ((Φ (radialRetract x)).1 0 + 1 - max 1 ‖x‖)) = Φ (radialRetract x) := by
      refine posZero_setZeroth ?_
      rcases le_total ‖x‖ 1 with h | h
      · exact Or.inl (by rw [max_eq_left h]; ring)
      · have h0 := (coe_apply_zero_eq_zero_iff Φ hx).2 ((norm_radialRetract_eq_one_iff x).2 h)
        exact Or.inr ⟨h0, by rw [h0, max_eq_right h]; linarith⟩
    show (1 + max _ 0) • _ = x
    rw [h1, h2, Φ.left_inv hx, add_sub_cancel, max_smul_radialRetract]
  right_inv' w hw := by
    have hc : (1 : ℝ) ≤ 1 + max (-(w 0)) 0 := le_add_of_nonneg_right (le_max_right _ _)
    have hs : 1 + max (-(w 0)) 0 = 1 ∨
        ‖(Φ.symm (posZero w) : EuclideanSpace ℝ (Fin n))‖ = 1 := by
      rcases le_total 0 (w 0) with h | h
      · exact Or.inl (by rw [max_eq_right (neg_nonpos.2 h), add_zero])
      · refine Or.inr ((coe_apply_zero_eq_zero_iff Φ (Φ.map_target hw)).1 ?_)
        rw [Φ.right_inv hw, coe_posZero_apply_zero, max_eq_right h]
    have hm : max 1 ‖(1 + max (-(w 0)) 0) • (Φ.symm (posZero w) : EuclideanSpace ℝ (Fin n))‖ =
        1 + max (-(w 0)) 0 := by
      rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans hc)]
      rcases hs with h | h
      · rw [h, one_mul, max_eq_left (mem_closedBall_zero_iff.1 (Φ.symm (posZero w)).2)]
      · rw [h, mul_one, max_eq_right hc]
    show setZeroth (Φ (radialRetract _)).1 _ = w
    rw [radialRetract_smul hc hs, Φ.right_inv hw, hm, coe_posZero_apply_zero]
    show setZeroth (setZeroth w (max (w 0) 0)) _ = w
    rw [setZeroth_setZeroth]
    conv_rhs => rw [← setZeroth_self w]
    congr 1
    rcases le_total 0 (w 0) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h)]
      ring
    · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]
      ring
  open_source := Φ.open_source.preimage continuous_radialRetract
  open_target := Φ.open_target.preimage continuous_posZero
  continuousOn_toFun := by
    have hc : ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) => (Φ (radialRetract x)).1)
        (radialRetract ⁻¹' Φ.source) :=
      continuous_subtype_val.comp_continuousOn
        (Φ.continuousOn.comp continuous_radialRetract.continuousOn fun _ h => h)
    exact continuous_setZeroth.comp_continuousOn (hc.prodMk
      (((((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).comp_continuousOn hc).add
        continuousOn_const).sub (continuous_const.max continuous_norm).continuousOn))
  continuousOn_invFun :=
    ((continuous_const.add
      ((((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).neg).max continuous_const)
        ).continuousOn).smul (continuous_subtype_val.comp_continuousOn
      (Φ.continuousOn_symm.comp continuous_posZero.continuousOn fun _ h => h))

/-- A boundary chart of the set gives a flat chart of the extension at every point over it. -/
theorem hasFlatChartAt_radialExtension_of_hasBoundaryChartAt {k : ℕ}
    {D : Set (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)} {x : EuclideanSpace ℝ (Fin n)}
    (h : HasBoundaryChartAt n k D (radialRetract x)) :
    HasFlatChartAt n k (radialExtension D) x := by
  obtain ⟨hk, Φ, hxs, -, hΦ⟩ := h
  refine ⟨extensionChart Φ, hxs, image_source_inter_eq_of_mem_iff _ _ _ ?_⟩
  intro z hz
  show radialRetract z ∈ D ↔ setZeroth _ _ ∈ coordPlane n k
  rw [mem_iff_of_image_source_inter_eq Φ hΦ hz, setZeroth_mem_coordPlane_iff hk]
  exact Iff.rfl

/-- The radial extension of a proper submanifold of the ball is locally flat. -/
theorem hasFlatChartAt_radialExtension {k : ℕ}
    {D : Set (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)} (hD : IsProperSubmanifold n k D)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ radialExtension D) :
    HasFlatChartAt n k (radialExtension D) x := by
  rcases lt_or_ge ‖x‖ 1 with h | h
  · refine hasFlatChartAt_radialExtension_of_lt h ((hD.hasFlatChartAt_iff_notMem_boundary hx).2 ?_)
    rw [boundary_closedBall]
    intro h1
    exact h.not_ge ((norm_radialRetract_eq_one_iff x).1 h1)
  · refine hasFlatChartAt_radialExtension_of_hasBoundaryChartAt
      ((hD.hasBoundaryChartAt_iff_mem_boundary hx).2 ?_)
    rw [boundary_closedBall]
    exact (norm_radialRetract_eq_one_iff x).2 h

end Boundary

end CassonGordon
