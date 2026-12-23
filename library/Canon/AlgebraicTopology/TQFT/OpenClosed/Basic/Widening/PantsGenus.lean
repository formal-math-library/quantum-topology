import Canon.Geometry.Manifold.Bordism.DisjointUnion

open Set Topology Function Real

noncomputable section

namespace OpenClosedPants

/-- The planar pants: the closed unit disc minus the open discs of radius `1/4` about `±1/2`.
See more: none quoted; the library's planar model, radii ours; Lazaroiu's figure 4.
Catalogue: qt-con-the-five-basic-open-closed-surfaces-closed-pants-open-pants. -/
abbrev Pants : Set ℂ := {z | ‖z‖ ≤ 1 ∧ 1 / 4 ≤ ‖z - 1 / 2‖ ∧ 1 / 4 ≤ ‖z + 1 / 2‖}

/-- The planar pants is closed in `ℂ`.
See more: none quoted; the library's planar model, radii ours; Lazaroiu's figure 4.
Catalogue: qt-con-the-five-basic-open-closed-surfaces-closed-pants-open-pants. -/
theorem isClosed_pants : IsClosed Pants :=
  (isClosed_le continuous_norm continuous_const).inter
    ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
      (isClosed_le continuous_const (continuous_id.add continuous_const).norm))

/-- The planar pants is compact.
See more: none quoted; the library's planar model, radii ours; Lazaroiu's figure 4.
Catalogue: qt-con-the-five-basic-open-closed-surfaces-closed-pants-open-pants. -/
instance : CompactSpace Pants :=
  isCompact_iff_compactSpace.mp ((isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
    isClosed_pants fun _ hz => mem_closedBall_zero_iff.2 hz.1)

/-- The class of a point of the disc in the genus-zero closed surface `D / ∂D`.
See more: none; plumbing for `hasGenus_pants`.
Catalogue: qt-con-the-five-basic-open-closed-surfaces-closed-pants-open-pants. -/
noncomputable def sph (w : Canon.Skein.Disc) : Canon.Skein.ClosedSurface 0 :=
  Quotient.mk (Setoid.ker (Canon.Skein.polygonCode 0)) w

/-- The gluing code of genus zero identifies the boundary circle to a point.
See more: none; plumbing for `hasGenus_pants`.
Catalogue: qt-con-the-five-basic-open-closed-surfaces-closed-pants-open-pants. -/
theorem polygonCode_zero (w : Canon.Skein.Disc) :
    Canon.Skein.polygonCode 0 w = if ‖(w : ℂ)‖ < 1 then .inl (w : ℂ) else .inr none := by
  unfold Canon.Skein.polygonCode Canon.Skein.polygonEdgeCode
  simp only [Nat.cast_zero, mul_zero, zero_mul, Int.fract_zero, ↓reduceIte]

/-- Boundary points of the disc are one point of `D / ∂D`.
See more: none; plumbing for `hasGenus_pants`.
Catalogue: qt-con-the-five-basic-open-closed-surfaces-closed-pants-open-pants. -/
theorem sph_eq_sph {v w : Canon.Skein.Disc} (hv : ¬ ‖(v : ℂ)‖ < 1) (hw : ¬ ‖(w : ℂ)‖ < 1) :
    sph v = sph w :=
  Quotient.sound (show Canon.Skein.polygonCode 0 v = Canon.Skein.polygonCode 0 w by
    rw [polygonCode_zero, polygonCode_zero, if_neg hv, if_neg hw])

/-- An interior point of the disc is identified with itself alone.
Catalogue: qt-con-the-five-basic-open-closed-surfaces-closed-pants-open-pants. -/
theorem eq_of_sph_eq {v w : Canon.Skein.Disc} (hv : ‖(v : ℂ)‖ < 1) (h : sph v = sph w) :
    v = w := by
  have h' : Canon.Skein.polygonCode 0 v = Canon.Skein.polygonCode 0 w := Quotient.exact h
  rw [polygonCode_zero, polygonCode_zero, if_pos hv] at h'
  by_cases hw : ‖(w : ℂ)‖ < 1
  · rw [if_pos hw] at h'
    exact Subtype.ext (Sum.inl_injective h')
  · rw [if_neg hw] at h'
    exact absurd h' Sum.inl_ne_inr

/-- The code `((1 - ‖w‖) w, ‖w‖)` separating the points of `D / ∂D`.
See more: none; plumbing for `hasGenus_pants`.
Catalogue: qt-con-the-five-basic-open-closed-surfaces-closed-pants-open-pants. -/
noncomputable def sphCode (w : ℂ) : ℂ × ℝ := (((1 - ‖w‖ : ℝ) : ℂ) * w, ‖w‖)

/-- The code is constant on the unit circle.
See more: none; a lemma for `hasGenus_pants`.
Catalogue: qt-con-the-five-basic-open-closed-surfaces-closed-pants-open-pants. -/
theorem sphCode_eq_of_norm {w : ℂ} (hw : ‖w‖ = 1) : sphCode w = (0, 1) := by
  simp only [sphCode, hw, sub_self, Complex.ofReal_zero, zero_mul]

/-- The code on `D / ∂D`.
See more: none; plumbing for `hasGenus_pants`.
Catalogue: qt-con-the-five-basic-open-closed-surfaces-closed-pants-open-pants. -/
noncomputable def sphE : Canon.Skein.ClosedSurface 0 → ℂ × ℝ :=
  Quotient.lift (fun w : Canon.Skein.Disc => sphCode w) fun v w h => by
    have h' : Canon.Skein.polygonCode 0 v = Canon.Skein.polygonCode 0 w := h
    rw [polygonCode_zero, polygonCode_zero] at h'
    have hv1 := mem_closedBall_zero_iff.1 v.2
    have hw1 := mem_closedBall_zero_iff.1 w.2
    by_cases hv : ‖(v : ℂ)‖ < 1 <;> by_cases hw : ‖(w : ℂ)‖ < 1
    · rw [if_pos hv, if_pos hw] at h'
      rw [Subtype.ext (Sum.inl_injective h')]
    · rw [if_pos hv, if_neg hw] at h'; exact absurd h' Sum.inl_ne_inr
    · rw [if_neg hv, if_pos hw] at h'; exact absurd h' Sum.inr_ne_inl
    · rw [sphCode_eq_of_norm (by linarith), sphCode_eq_of_norm (by linarith)]

/-- The code of a class is the code of a representative.
See more: none; plumbing for `hasGenus_pants`.
Catalogue: qt-con-the-five-basic-open-closed-surfaces-closed-pants-open-pants. -/
theorem sphE_sph (w : Canon.Skein.Disc) : sphE (sph w) = sphCode w := rfl

/-- The code is continuous.
See more: none; plumbing for `hasGenus_pants`.
Catalogue: qt-con-the-five-basic-open-closed-surfaces-closed-pants-open-pants. -/
theorem continuous_sphE : Continuous sphE :=
  Continuous.quotient_lift (by unfold sphCode; fun_prop) _

/-- The code separates the points of `D / ∂D`.
See more: none; plumbing for `hasGenus_pants`.
Catalogue: qt-con-the-five-basic-open-closed-surfaces-closed-pants-open-pants. -/
theorem injective_sphE : Injective sphE := by
  intro x y h
  induction x using Quotient.inductionOn with | h v =>
  induction y using Quotient.inductionOn with | h w =>
  have h' : sphCode v = sphCode w := h
  simp only [sphCode, Prod.mk.injEq] at h'
  obtain ⟨h1, h2⟩ := h'
  by_cases hv : ‖(v : ℂ)‖ < 1
  · have hne : ((1 - ‖(v : ℂ)‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.2 hv).ne'
    rw [h2] at h1
    rw [← h2] at h1
    exact congrArg sph (Subtype.ext (mul_left_cancel₀ hne h1))
  · exact sph_eq_sph hv (by rw [← h2]; exact hv)

/-- `D / ∂D` is Hausdorff.
See more: none; plumbing for `hasGenus_pants`.
Catalogue: qt-con-the-five-basic-open-closed-surfaces-closed-pants-open-pants. -/
theorem t2Space_sphere : T2Space (Canon.Skein.ClosedSurface 0) :=
  T2Space.of_injective_continuous injective_sphE continuous_sphE

/-- A continuous injection of a compact space into the open disc, followed by the
quotient map, is a closed embedding into `D / ∂D`.
See more: none.
Catalogue: qt-con-the-five-basic-open-closed-surfaces-closed-pants-open-pants. -/
theorem isClosedEmbedding_sph_comp {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {f : X → Canon.Skein.Disc} (hc : Continuous f) (hi : Injective f)
    (hin : ∀ x, ‖(f x : ℂ)‖ < 1) : IsClosedEmbedding (sph ∘ f) := by
  have := t2Space_sphere
  have hc' : Continuous (sph ∘ f) := continuous_quot_mk.comp hc
  exact hc'.isClosedEmbedding fun x y h => hi (eq_of_sph_eq (hin x) h)

/-- The radial map `z ↦ (1 - c‖z‖) e^{i arg z}`, sending `0` to `1 ∈ ∂D`.
See more: none; plumbing for `hasGenus_pants`.
Catalogue: qt-con-the-five-basic-open-closed-surfaces-closed-pants-open-pants. -/
noncomputable def rad (c : ℝ) (z : ℂ) : ℂ :=
  ((1 - c * ‖z‖ : ℝ) : ℂ) * Complex.exp (z.arg * Complex.I)

/-- The norm of `rad c z`.
See more: none; used for `hasGenus_pants`.
Catalogue: qt-con-the-five-basic-open-closed-surfaces-closed-pants-open-pants. -/
theorem norm_rad {c : ℝ} {z : ℂ} (_h0 : 0 ≤ c * ‖z‖) (h1 : c * ‖z‖ ≤ 1) :
    ‖rad c z‖ = 1 - c * ‖z‖ := by
  rw [rad, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by linarith)]

/-- The code of `rad c z`.
See more: none; plumbing for `hasGenus_pants`.
Catalogue: qt-con-the-five-basic-open-closed-surfaces-closed-pants-open-pants. -/
theorem sphCode_rad {c : ℝ} {z : ℂ} (h0 : 0 ≤ c * ‖z‖) (h1 : c * ‖z‖ ≤ 1) :
    sphCode (rad c z) = (((c * (1 - c * ‖z‖) : ℝ) : ℂ) * z, 1 - c * ‖z‖) := by
  rw [sphCode, norm_rad h0 h1]
  congr 1
  have hz : (‖z‖ : ℂ) * Complex.exp (z.arg * Complex.I) = z := Complex.norm_mul_exp_arg_mul_I z
  rw [rad]
  push_cast
  linear_combination ((c : ℂ) * (1 - c * ‖z‖)) * hz

/-- `rad c` as a self-map of the disc.
See more: none; plumbing for `hasGenus_pants`.
Catalogue: qt-con-the-five-basic-open-closed-surfaces-closed-pants-open-pants. -/
noncomputable def radD (c : ℝ) (hc : 0 ≤ c ∧ c ≤ 1) (z : Canon.Skein.Disc) : Canon.Skein.Disc :=
  ⟨rad c z, by
    have hz := mem_closedBall_zero_iff.1 z.2
    have h0 : 0 ≤ c * ‖(z : ℂ)‖ := mul_nonneg hc.1 (norm_nonneg _)
    have h1 : c * ‖(z : ℂ)‖ ≤ 1 := by nlinarith [norm_nonneg (z : ℂ)]
    rw [mem_closedBall_zero_iff, norm_rad h0 h1]
    linarith⟩

/-- The norm of `radD c z`.
See more: none; plumbing for `hasGenus_pants`.
Catalogue: qt-con-the-five-basic-open-closed-surfaces-closed-pants-open-pants. -/
theorem norm_radD {c : ℝ} (hc : 0 ≤ c ∧ c ≤ 1) (z : Canon.Skein.Disc) :
    ‖(radD c hc z : ℂ)‖ = 1 - c * ‖(z : ℂ)‖ := by
  have hz := mem_closedBall_zero_iff.1 z.2
  exact norm_rad (mul_nonneg hc.1 (norm_nonneg _)) (by nlinarith [norm_nonneg (z : ℂ)])

/-- For `0 < c ≤ 1/2`, `[rad c ·]` is a closed embedding of the disc into `D / ∂D`.
Catalogue: qt-con-the-five-basic-open-closed-surfaces-closed-pants-open-pants. -/
theorem isClosedEmbedding_sph_radD {c : ℝ} (hc : 0 < c ∧ c ≤ 1 / 2) :
    IsClosedEmbedding (sph ∘ radD c ⟨hc.1.le, by linarith⟩) := by
  have : CompactSpace Canon.Skein.Disc :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  have := t2Space_sphere
  have key : sphE ∘ sph ∘ radD c ⟨hc.1.le, by linarith⟩ = fun z : Canon.Skein.Disc =>
      ((((c * (1 - c * ‖(z : ℂ)‖)) : ℝ) : ℂ) * z, 1 - c * ‖(z : ℂ)‖) := by
    funext z
    have hz := mem_closedBall_zero_iff.1 z.2
    exact sphCode_rad (mul_nonneg hc.1.le (norm_nonneg _)) (by nlinarith [norm_nonneg (z : ℂ)])
  have hcont : Continuous (sph ∘ radD c ⟨hc.1.le, by linarith⟩) := by
    have hE : IsClosedEmbedding sphE := by
      have : CompactSpace (Canon.Skein.ClosedSurface 0) := by
        have : CompactSpace Canon.Skein.Disc :=
          isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
        exact Quotient.compactSpace
      exact continuous_sphE.isClosedEmbedding injective_sphE
    refine hE.continuous_iff.2 ?_
    rw [show sphE ∘ (sph ∘ radD c ⟨hc.1.le, by linarith⟩) =
      sphE ∘ sph ∘ radD c ⟨hc.1.le, by linarith⟩ from rfl, key]
    fun_prop
  refine hcont.isClosedEmbedding fun z z' h => ?_
  have h0 := congrArg sphE h
  have h1 : (sphE ∘ sph ∘ radD c ⟨hc.1.le, by linarith⟩) z =
      (sphE ∘ sph ∘ radD c ⟨hc.1.le, by linarith⟩) z' := h0
  rw [key] at h1
  simp only [Prod.mk.injEq] at h1
  obtain ⟨h1, h2⟩ := h1
  have hn : ‖(z : ℂ)‖ = ‖(z' : ℂ)‖ :=
    mul_left_cancel₀ hc.1.ne' (by linarith : c * ‖(z : ℂ)‖ = c * ‖(z' : ℂ)‖)
  rw [hn] at h1
  have hz := mem_closedBall_zero_iff.1 z'.2
  have hne : (((c * (1 - c * ‖(z' : ℂ)‖)) : ℝ) : ℂ) ≠ 0 := by
    have : 0 < c * (1 - c * ‖(z' : ℂ)‖) := mul_pos hc.1 (by nlinarith)
    exact_mod_cast this.ne'
  exact Subtype.ext (mul_left_cancel₀ hne h1)

/-- Every point of `D / ∂D` at radius at least `1 - c` is `rad c z`.
See more: none; plumbing for `hasGenus_pants`.
Catalogue: qt-con-the-five-basic-open-closed-surfaces-closed-pants-open-pants. -/
theorem exists_radD {c : ℝ} (hc : 0 < c ∧ c ≤ 1 / 2) (w : Canon.Skein.Disc)
    (hw : 1 - c ≤ ‖(w : ℂ)‖) : ∃ z : Canon.Skein.Disc, ‖(z : ℂ)‖ = (1 - ‖(w : ℂ)‖) / c ∧
      sph (radD c ⟨hc.1.le, by linarith⟩ z) = sph w := by
  have hw1 := mem_closedBall_zero_iff.1 w.2
  have hr0 : 0 ≤ (1 - ‖(w : ℂ)‖) / c := div_nonneg (by linarith) hc.1.le
  have hr1 : (1 - ‖(w : ℂ)‖) / c ≤ 1 := (div_le_one hc.1).2 (by linarith)
  let z : ℂ := (((1 - ‖(w : ℂ)‖) / c : ℝ) : ℂ) * Complex.exp ((w : ℂ).arg * Complex.I)
  have hzn : ‖z‖ = (1 - ‖(w : ℂ)‖) / c := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr0]
  refine ⟨⟨z, mem_closedBall_zero_iff.2 (hzn ▸ hr1)⟩, hzn, ?_⟩
  by_cases hb : ‖(w : ℂ)‖ < 1
  · have hw0 : (w : ℂ) ≠ 0 := by
      intro h; rw [h, norm_zero] at hw; linarith
    have harg : z.arg = (w : ℂ).arg := by
      rcases eq_or_lt_of_le hr0 with h | h
      · exfalso
        have : 1 - ‖(w : ℂ)‖ = 0 := by
          rcases (div_eq_zero_iff).1 h.symm with h' | h'
          · exact h'
          · exact absurd h' hc.1.ne'
        linarith
      · rw [Complex.arg_real_mul _ h, Complex.arg_exp_mul_I, toIocMod_eq_self]
        exact ⟨by linarith [Complex.neg_pi_lt_arg (w : ℂ)], by
          linarith [Complex.arg_le_pi (w : ℂ)]⟩
    congr 1
    apply Subtype.ext
    show rad c z = w
    rw [rad, hzn, harg]
    conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I (w : ℂ)]
    congr 2
    have hc0 := hc.1.ne'
    field_simp
    ring
  · refine sph_eq_sph ?_ hb
    rw [norm_radD, hzn, mul_div_cancel₀ _ hc.1.ne']
    linarith

/-- The disc of radius `1/8` about `c` (for `‖c‖ ≤ 1/4`), as a self-map of the disc.
See more: none; plumbing for `hasGenus_pants`.
Catalogue: qt-con-the-five-basic-open-closed-surfaces-closed-pants-open-pants. -/
noncomputable def holeIn (c : ℂ) (hc : ‖c‖ ≤ 1 / 4) (z : Canon.Skein.Disc) : Canon.Skein.Disc :=
  ⟨c + (z : ℂ) / 8, by
    have hz := mem_closedBall_zero_iff.1 z.2
    rw [mem_closedBall_zero_iff]
    have h8 : ‖(z : ℂ) / 8‖ = ‖(z : ℂ)‖ / 8 := by rw [norm_div]; norm_num
    linarith [norm_add_le c ((z : ℂ) / 8)]⟩

/-- The points of `holeIn c` have norm at most `3/8`.
See more: none; plumbing for `hasGenus_pants`.
Catalogue: qt-con-the-five-basic-open-closed-surfaces-closed-pants-open-pants. -/
theorem norm_holeIn_le {c : ℂ} (hc : ‖c‖ ≤ 1 / 4) (z : Canon.Skein.Disc) :
    ‖(holeIn c hc z : ℂ)‖ ≤ 3 / 8 := by
  have hz := mem_closedBall_zero_iff.1 z.2
  have h8 : ‖(z : ℂ) / 8‖ = ‖(z : ℂ)‖ / 8 := by rw [norm_div]; norm_num
  show ‖c + (z : ℂ) / 8‖ ≤ 3 / 8
  linarith [norm_add_le c ((z : ℂ) / 8)]

/-- `[holeIn c ·]` is an embedding of the disc into `D / ∂D`.
See more: none.
Catalogue: qt-con-the-five-basic-open-closed-surfaces-closed-pants-open-pants. -/
theorem isEmbedding_sph_holeIn {c : ℂ} (hc : ‖c‖ ≤ 1 / 4) :
    IsEmbedding (sph ∘ holeIn c hc) := by
  have : CompactSpace Canon.Skein.Disc :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  refine (isClosedEmbedding_sph_comp ((continuous_const.add
    (continuous_subtype_val.div_const _)).subtype_mk _) (fun z z' h => ?_)
    fun z => (norm_holeIn_le hc z).trans_lt (by norm_num)).isEmbedding
  have h' : c + (z : ℂ) / 8 = c + (z' : ℂ) / 8 := congrArg Subtype.val h
  have h'' : (z : ℂ) / 8 = (z' : ℂ) / 8 := add_left_cancel h'
  exact Subtype.ext ((div_left_inj' (by norm_num : (8 : ℂ) ≠ 0)).1 h'')

/-- The norm bound `‖1/4‖ ≤ 1/4`.
See more: none; plumbing for `hasGenus_pants`.
Catalogue: qt-con-the-five-basic-open-closed-surfaces-closed-pants-open-pants. -/
theorem norm_quarter : ‖(1 / 4 : ℂ)‖ ≤ 1 / 4 := by norm_num

/-- The norm bound `‖-1/4‖ ≤ 1/4`.
See more: none; plumbing for `hasGenus_pants`.
Catalogue: qt-con-the-five-basic-open-closed-surfaces-closed-pants-open-pants. -/
theorem norm_neg_quarter : ‖(-1 / 4 : ℂ)‖ ≤ 1 / 4 := by norm_num

/-- The three holes of the genus-zero bordered surface `S² ∖ (D ⊔ D ⊔ D)`.
See more: none.
Catalogue: qt-con-the-five-basic-open-closed-surfaces-closed-pants-open-pants. -/
noncomputable def pantsHole (i : Fin 3) : Canon.Skein.Disc → Canon.Skein.ClosedSurface 0 :=
  if i = 0 then sph ∘ holeIn (1 / 4) norm_quarter else
    if i = 1 then sph ∘ holeIn (-1 / 4) norm_neg_quarter else
      sph ∘ radD (1 / 2) ⟨by norm_num, by norm_num⟩

/-- Two small holes are disjoint.
See more: none; plumbing for `hasGenus_pants`.
Catalogue: qt-con-the-five-basic-open-closed-surfaces-closed-pants-open-pants. -/
theorem holeIn_ne (z z' : Canon.Skein.Disc) :
    sph (holeIn (1 / 4) norm_quarter z) ≠ sph (holeIn (-1 / 4) norm_neg_quarter z') := by
  intro e
  have h3 : ‖(holeIn (1 / 4) norm_quarter z : ℂ)‖ < 1 :=
    (norm_holeIn_le _ z).trans_lt (by norm_num)
  have e' : (1 / 4 : ℂ) + (z : ℂ) / 8 = -1 / 4 + (z' : ℂ) / 8 :=
    congrArg Subtype.val (eq_of_sph_eq h3 e)
  have hz := mem_closedBall_zero_iff.1 z.2
  have hz' := mem_closedBall_zero_iff.1 z'.2
  have hd : (z' : ℂ) - z = 4 := by linear_combination 8 * e'.symm
  have : ‖(z' : ℂ) - z‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
  rw [hd] at this
  norm_num at this

/-- A small hole and the hole about the collapsed boundary are disjoint.
See more: none; plumbing for `hasGenus_pants`.
Catalogue: qt-con-the-five-basic-open-closed-surfaces-closed-pants-open-pants. -/
theorem holeIn_ne_radD {c : ℂ} (hc : ‖c‖ ≤ 1 / 4) (z z' : Canon.Skein.Disc) :
    sph (holeIn c hc z) ≠ sph (radD (1 / 2) ⟨by norm_num, by norm_num⟩ z') := by
  intro e
  have h3 : ‖(holeIn c hc z : ℂ)‖ < 1 := (norm_holeIn_le hc z).trans_lt (by norm_num)
  have e' := congrArg (fun u : Canon.Skein.Disc => ‖(u : ℂ)‖) (eq_of_sph_eq h3 e)
  simp only [norm_radD] at e'
  have hz' := mem_closedBall_zero_iff.1 z'.2
  linarith [norm_holeIn_le hc z]

/-- The genus-zero bordered surface `S² ∖ (D ⊔ D ⊔ D)`: holes the discs of radius
`1/8` about `±1/4` and the disc `‖w‖ > 1/2` about the collapsed boundary.
See more: none; plumbing for `hasGenus_pants`.
Catalogue: qt-con-the-five-basic-open-closed-surfaces-closed-pants-open-pants. -/
noncomputable def pantsB : Canon.Skein.BorderedSurface where
  genus := 0
  holes := 3
  hole := pantsHole
  isEmbedding_hole i := by
    fin_cases i
    · exact isEmbedding_sph_holeIn norm_quarter
    · exact isEmbedding_sph_holeIn norm_neg_quarter
    · exact (isClosedEmbedding_sph_radD ⟨by norm_num, by norm_num⟩).isEmbedding
  pairwise_disjoint_hole i j h := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl h
    · exact Set.disjoint_left.2 fun x ⟨z, hz⟩ ⟨z', hz'⟩ => holeIn_ne z z' (hz.trans hz'.symm)
    · exact Set.disjoint_left.2 fun x ⟨z, hz⟩ ⟨z', hz'⟩ =>
        holeIn_ne_radD norm_quarter z z' (hz.trans hz'.symm)
    · exact Set.disjoint_left.2 fun x ⟨z, hz⟩ ⟨z', hz'⟩ => holeIn_ne z' z (hz'.trans hz.symm)
    · exact absurd rfl h
    · exact Set.disjoint_left.2 fun x ⟨z, hz⟩ ⟨z', hz'⟩ =>
        holeIn_ne_radD norm_neg_quarter z z' (hz.trans hz'.symm)
    · exact Set.disjoint_left.2 fun x ⟨z, hz⟩ ⟨z', hz'⟩ =>
        holeIn_ne_radD norm_quarter z' z (hz'.trans hz.symm)
    · exact Set.disjoint_left.2 fun x ⟨z, hz⟩ ⟨z', hz'⟩ =>
        holeIn_ne_radD norm_neg_quarter z' z (hz'.trans hz.symm)
    · exact absurd rfl h

/-- The point `z / 2` of the disc, for `z` in the pants.
See more: none; plumbing for `hasGenus_pants`.
Catalogue: qt-con-the-five-basic-open-closed-surfaces-closed-pants-open-pants. -/
noncomputable def pantsPt (p : Pants) : Canon.Skein.Disc :=
  ⟨(p : ℂ) / 2, by
    rw [mem_closedBall_zero_iff, norm_div]
    have := p.2.1
    norm_num
    linarith⟩

/-- The norm of `pantsPt p`.
Catalogue: qt-con-the-five-basic-open-closed-surfaces-closed-pants-open-pants. -/
theorem norm_pantsPt (p : Pants) : ‖(pantsPt p : ℂ)‖ = ‖(p : ℂ)‖ / 2 := by
  show ‖(p : ℂ) / 2‖ = _
  rw [norm_div]
  norm_num

/-- `p ↦ [p / 2]` is a closed embedding of the pants into `D / ∂D`.
See more: none; plumbing for `hasGenus_pants`.
Catalogue: qt-con-the-five-basic-open-closed-surfaces-closed-pants-open-pants. -/
theorem isClosedEmbedding_pantsMap : IsClosedEmbedding (sph ∘ pantsPt) := by
  refine isClosedEmbedding_sph_comp ((continuous_subtype_val.div_const _).subtype_mk _)
    (fun p q h => ?_) fun p => ?_
  · have h' : (p : ℂ) / 2 = (q : ℂ) / 2 := congrArg Subtype.val h
    exact Subtype.ext ((div_left_inj' (by norm_num : (2 : ℂ) ≠ 0)).1 h')
  · rw [norm_pantsPt]
    linarith [p.2.1]

/-- The image of the pants is the complement of the three open holes.
See more: none; used for `hasGenus_pants`.
Catalogue: qt-con-the-five-basic-open-closed-surfaces-closed-pants-open-pants. -/
theorem range_pantsMap :
    range (sph ∘ pantsPt) =
      {x | ∀ (i : Fin 3) (z : Canon.Skein.Disc), ‖(z : ℂ)‖ < 1 → pantsB.hole i z ≠ x} := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩ i z hz h
    have hp := p.2
    fin_cases i
    · change sph (holeIn (1 / 4) norm_quarter z) = sph (pantsPt p) at h
      have h3 : ‖(holeIn (1 / 4) norm_quarter z : ℂ)‖ < 1 :=
        (norm_holeIn_le _ z).trans_lt (by norm_num)
      have e : (1 / 4 : ℂ) + (z : ℂ) / 8 = (p : ℂ) / 2 :=
        congrArg Subtype.val (eq_of_sph_eq h3 h)
      have hd : (p : ℂ) - 1 / 2 = (z : ℂ) / 4 := by linear_combination 2 * e.symm
      have : ‖(p : ℂ) - 1 / 2‖ = ‖(z : ℂ)‖ / 4 := by rw [hd, norm_div]; norm_num
      linarith [hp.2.1]
    · change sph (holeIn (-1 / 4) norm_neg_quarter z) = sph (pantsPt p) at h
      have h3 : ‖(holeIn (-1 / 4) norm_neg_quarter z : ℂ)‖ < 1 :=
        (norm_holeIn_le _ z).trans_lt (by norm_num)
      have e : (-1 / 4 : ℂ) + (z : ℂ) / 8 = (p : ℂ) / 2 :=
        congrArg Subtype.val (eq_of_sph_eq h3 h)
      have hd : (p : ℂ) + 1 / 2 = (z : ℂ) / 4 := by linear_combination 2 * e.symm
      have : ‖(p : ℂ) + 1 / 2‖ = ‖(z : ℂ)‖ / 4 := by rw [hd, norm_div]; norm_num
      linarith [hp.2.2]
    · change sph (radD (1 / 2) ⟨by norm_num, by norm_num⟩ z) = sph (pantsPt p) at h
      have hin : ‖(pantsPt p : ℂ)‖ < 1 := by rw [norm_pantsPt]; linarith [hp.1]
      have e := congrArg (fun u : Canon.Skein.Disc => ‖(u : ℂ)‖) (eq_of_sph_eq hin h.symm)
      simp only [norm_radD, norm_pantsPt] at e
      linarith [hp.1]
  · intro hx
    induction x using Quotient.inductionOn with | h w =>
    have hw := mem_closedBall_zero_iff.1 w.2
    by_cases hw2 : 1 / 2 < ‖(w : ℂ)‖
    · exfalso
      obtain ⟨z, hzn, hz⟩ := exists_radD (c := 1 / 2) ⟨by norm_num, by norm_num⟩ w
        (by linarith)
      refine hx 2 z ?_ hz
      rw [hzn, div_lt_one (by norm_num)]
      linarith
    by_cases hq : ‖(w : ℂ) - 1 / 4‖ < 1 / 8
    · exfalso
      have hn : ‖8 * ((w : ℂ) - 1 / 4)‖ = 8 * ‖(w : ℂ) - 1 / 4‖ := by rw [norm_mul]; norm_num
      refine hx 0 ⟨8 * ((w : ℂ) - 1 / 4), mem_closedBall_zero_iff.2 (by linarith)⟩
        (show ‖8 * ((w : ℂ) - 1 / 4)‖ < 1 by linarith) ?_
      show sph (holeIn (1 / 4) norm_quarter _) = sph w
      congr 1
      apply Subtype.ext
      show (1 / 4 : ℂ) + 8 * ((w : ℂ) - 1 / 4) / 8 = w
      ring
    by_cases hq' : ‖(w : ℂ) + 1 / 4‖ < 1 / 8
    · exfalso
      have hn : ‖8 * ((w : ℂ) + 1 / 4)‖ = 8 * ‖(w : ℂ) + 1 / 4‖ := by rw [norm_mul]; norm_num
      refine hx 1 ⟨8 * ((w : ℂ) + 1 / 4), mem_closedBall_zero_iff.2 (by linarith)⟩
        (show ‖8 * ((w : ℂ) + 1 / 4)‖ < 1 by linarith) ?_
      show sph (holeIn (-1 / 4) norm_neg_quarter _) = sph w
      congr 1
      apply Subtype.ext
      show (-1 / 4 : ℂ) + 8 * ((w : ℂ) + 1 / 4) / 8 = w
      ring
    push Not at hw2 hq hq'
    have h1 : ‖2 * (w : ℂ)‖ = 2 * ‖(w : ℂ)‖ := by rw [norm_mul]; norm_num
    have h2 : ‖2 * (w : ℂ) - 1 / 2‖ = 2 * ‖(w : ℂ) - 1 / 4‖ := by
      rw [show 2 * (w : ℂ) - 1 / 2 = 2 * ((w : ℂ) - 1 / 4) by ring, norm_mul]; norm_num
    have h3 : ‖2 * (w : ℂ) + 1 / 2‖ = 2 * ‖(w : ℂ) + 1 / 4‖ := by
      rw [show 2 * (w : ℂ) + 1 / 2 = 2 * ((w : ℂ) + 1 / 4) by ring, norm_mul]; norm_num
    refine ⟨⟨2 * (w : ℂ), by linarith, by linarith, by linarith⟩, ?_⟩
    show sph (pantsPt _) = sph w
    congr 1
    apply Subtype.ext
    show 2 * (w : ℂ) / 2 = w
    ring

/-- The planar pants has genus zero: the witness `pantsB` has three holes; the statement records
genus only.
See more: none quoted; the library's planar model, radii ours; Lazaroiu's figure 4.
Catalogue: qt-con-the-five-basic-open-closed-surfaces-closed-pants-open-pants. -/
theorem hasGenus_pants : Surface.HasGenus Pants 0 :=
  ⟨pantsB, rfl, ⟨isClosedEmbedding_pantsMap.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr range_pantsMap)⟩⟩

end OpenClosedPants
