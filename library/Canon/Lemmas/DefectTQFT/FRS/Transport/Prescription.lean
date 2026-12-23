/-
A pushed network obeys the prescription of the other world sheet.
-/
import Canon.Lemmas.DefectTQFT.FRS.Transport.Collar

/-!
# The prescription is natural

If a network is made from `X` by the prescription inside the region of a double, its image under
an isomorphism is made from `Y` by the prescription inside the region of the other double.

## Main results

* `DefectTQFT.FRS.Network.isFRS_push`: naturality of the prescription.
-/

open CategoryTheory MonoidalCategory MonObj Set
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X Y : WorldSheet k A} {f : WorldSheet.Iso X Y}

namespace Network

variable {N : Network X} {F : AmbientMap f}

/-- The framing of a pushed ribbon over the world sheet. -/
theorem fst_framing_push (r : Fin N.graph.ribbons) (s : ℝ) :
    ((N.push F).framing r s).1 = (F.ratio (N.strand r s).1)⁻¹ •
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) f.toDiffeomorph (N.strand r s).1 (N.framing r s).1 :
        EuclideanSpace ℝ (Fin 2)) :=
  congrArg ((F.ratio (N.strand r s).1)⁻¹ • ·) (F.fst_mfderiv (N.strand r s) (N.framing r s))

/-- The height of a pushed ribbon. -/
theorem snd_strand_push (r : Fin N.graph.ribbons) (s : ℝ) :
    ((N.push F).strand r s).2 = F.ratio (N.strand r s).1 * (N.strand r s).2 := by
  show (F.toDiffeomorph (N.strand r s)).2 = _
  rw [F.apply_eq]

/-- A framing that is vertical keeps its height. -/
theorem snd_framing_push {r : Fin N.graph.ribbons} {s : ℝ} (h : (N.framing r s).1 = 0) :
    ((N.push F).framing r s).2 = (N.framing r s).2 := by
  show (F.ratio (N.strand r s).1)⁻¹ * (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
    F.toDiffeomorph (N.strand r s) (N.framing r s) : EuclideanSpace ℝ (Fin 2) × ℝ).2 = _
  rw [F.mfderiv_apply, h]
  refine (congrArg (fun z : ℝ => (F.ratio (N.strand r s).1)⁻¹ *
    (F.ratio (N.strand r s).1 * (N.framing r s).2 + (N.strand r s).2 * z)) (map_zero _)).trans ?_
  rw [mul_zero, add_zero, ← _root_.mul_assoc, inv_mul_cancel₀ (F.ratio_pos _).ne', _root_.one_mul]

variable (hh : ∀ x, 0 ≤ x → x = x) {D : Double X} {D' : Double Y}
  (hD : ∀ x, D'.height (f.toDiffeomorph x) = F.ratio x ^ 2 * D.height x)

omit hh

include hD

/-- A vertical ribbon is carried to a vertical ribbon. -/
theorem isColumn_push {p : X.Bulk} {Φ : ℝ × ℝ → X.carrier} {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hOsub : Icc (0 : ℝ) 4 ×ˢ Icc (0 : ℝ) 2 ⊆ O)
    (hΦ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ Φ O) (hΦ0 : Φ (0, 0) = X.bulkPt p) {above : Bool}
    {r : Fin N.graph.ribbons}
    (h : IsColumn D.height (X.bulkPt p) Φ above (N.strand r) (N.framing r)) :
    IsColumn D'.height (Y.bulkPt (f.bulkEquiv p)) (fun q => f.toDiffeomorph (Φ q)) above
      ((N.push F).strand r) ((N.push F).framing r) := by
  obtain ⟨g, hg, hg0, hg1, hpt, hstart, hin, hfr⟩ := h
  refine ⟨g, hg, hg0, hg1, fun s hs => ?_, ?_, fun s hs => ?_, fun s hs => ?_⟩
  · rw [fst_strand_push (N := N), hpt s hs]
  · rw [snd_strand_push (N := N), hstart]
    have hx : (N.strand r 0).1 = X.bulkPt p := by
      rw [hpt 0 (left_mem_Icc.2 zero_le_one), hg0, mul_zero, hΦ0]
    rw [hx, ← f.map_bulkPt, hD, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (F.ratio_pos _).le]
    ring
  · obtain ⟨hpos, hlt⟩ := hin s hs
    rw [snd_strand_push (N := N), fst_strand_push (N := N)]
    refine ⟨?_, ?_⟩
    · rw [mul_left_comm]
      exact mul_pos (F.ratio_pos _) hpos
    · rw [hD, mul_pow]
      exact mul_lt_mul_of_pos_left hlt (pow_pos (F.ratio_pos _) 2)
  · obtain ⟨a, b, hν, hb, hb0, hga⟩ := hfr s hs
    set σ : ℝ := if above then 1 else -1
    set x := (N.strand r s).1 with hx
    set q : ℝ × ℝ := ((if above then 1 else 3) * g s, g s) with hq
    have hgs : g s ∈ Icc (0 : ℝ) 1 :=
      ⟨hg0 ▸ hg (left_mem_Icc.2 zero_le_one) (Ioo_subset_Icc_self hs) hs.1.le,
      hg1 ▸ hg (Ioo_subset_Icc_self hs) (right_mem_Icc.2 zero_le_one) hs.2.le⟩
    have hqO : q ∈ O := hOsub (by
      refine ⟨?_, hgs.1, by linarith [hgs.2]⟩
      show (if above then (1 : ℝ) else 3) * g s ∈ Icc (0 : ℝ) 4
      split <;> constructor <;> nlinarith [hgs.1, hgs.2])
    have hxq : x = Φ q := hpt s (Ioo_subset_Icc_self hs)
    have hchain : ∀ w : ℝ × ℝ, (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun z => f.toDiffeomorph (Φ z)) q w :
        EuclideanSpace ℝ (Fin 2)) = mfderiv (𝓡∂ 2) (𝓡∂ 2) f.toDiffeomorph (Φ q)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ q w) := fun w =>
      mfderiv_comp_apply q (f.toDiffeomorph.mdifferentiable (by simp) _)
        ((hΦ.contMDiffAt (hO.mem_nhds hqO)).mdifferentiableAt (by simp)) w
    have hlin : ∀ (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
        (c : ℝ) (e e' : EuclideanSpace ℝ (Fin 2)),
        c • L ((σ * b) • e + a • e') = (σ * (c * b)) • L e + (c * a) • L e' := fun L c e e' => by
      rw [map_add, map_smul, map_smul, smul_add, smul_smul, smul_smul, mul_left_comm]
    refine ⟨(F.ratio x)⁻¹ * a, (F.ratio x)⁻¹ * b, ?_,
      mul_nonneg (inv_nonneg.2 (F.ratio_pos _).le) hb, fun hb' => ?_, fun hne => by simp [hga hne]⟩
    · rw [fst_framing_push (N := N), ← hx, hν, hchain, hchain, hxq]
      exact hlin _ _ _ _
    · have hb00 : b = 0 := (mul_eq_zero.1 hb').resolve_left (inv_ne_zero (F.ratio_pos _).ne')
      obtain ⟨ha, hpos⟩ := hb0 hb00
      refine ⟨by simp [ha], ?_⟩
      rw [snd_framing_push (N := N) (by rw [hν, hb00, ha]; simp; rfl)]
      exact hpos

omit hD in
/-- The rules of assembly are natural. -/
theorem isAssembled_push (hN : N.IsAssembled) : (N.push F).IsAssembled := by
  obtain ⟨hshape, hbulk, hpair, hfield, htarget, hfree⟩ := hN
  refine ⟨fun c => hasShape_push (hshape c), fun b => ?_, fun b => ?_, fun b => ?_,
    fun c i r h => hasTarget_push (htarget c i r h), fun r e => ?_⟩
  · obtain ⟨b, rfl⟩ := f.bulkEquiv.surjective b
    exact existsUnique_push (hbulk b)
  · obtain ⟨b, rfl⟩ := f.bulkEquiv.surjective b
    exact existsUnique_push (hpair b)
  · obtain ⟨b, rfl⟩ := f.bdryEquiv.surjective b
    exact existsUnique_push (hfield b)
  · refine (hfree r e).trans (and_congr_right fun _ => or_congr
      ⟨fun ⟨p, a, h⟩ => ⟨_, a, (isVertical_push_iff (N := N) (F := F) p a r).2 h⟩,
        fun ⟨p, a, h⟩ => ?_⟩
      ⟨fun ⟨b, h⟩ => ⟨_, (isBoundaryLeg_push_iff (N := N) (F := F) b r).2 h⟩, fun ⟨b, h⟩ => ?_⟩)
    · obtain ⟨p, rfl⟩ := f.bulkEquiv.surjective p
      exact ⟨p, a, (isVertical_push_iff (N := N) (F := F) p a r).1 h⟩
    · obtain ⟨b, rfl⟩ := f.bdryEquiv.surjective b
      exact ⟨b, (isBoundaryLeg_push_iff (N := N) (F := F) b r).1 h⟩

/-- The placement in the region is natural. -/
theorem isPlacedIn_push (hN : N.IsPlacedIn D.height) : (N.push F).IsPlacedIn D'.height := by
  obtain ⟨hmem, hframe, hleg, hchart⟩ := hN
  refine ⟨fun (r : Fin N.graph.ribbons) hr => ?_, fun (r : Fin N.graph.ribbons) hr hpos s hs => ?_,
    fun b (r : Fin N.graph.ribbons) h => ?_, ?_⟩
  · obtain ⟨h0, hint⟩ := hmem r ((isPlanar_push_iff (N := N) (F := F) r).1 hr)
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · exact (snd_strand_push (N := N) r s).trans (by rw [h0 s hs, mul_zero])
    · rw [fst_strand_push (N := N)]
      exact (mem_interior_iff f _).2 (hint s hs)
  · have hr' := (isPlanar_push_iff (N := N) (F := F) r).1 hr
    have h1 := hframe r hr' (fun b hb => (bdryPositive_iff (D' := D') b).1
      (hpos _ ((isBoundaryLeg_push_iff (N := N) (F := F) b r).2 hb))) s hs
    refine Prod.ext ?_ ?_
    · rw [fst_framing_push (N := N), h1]
      exact (congrArg _ (map_zero _)).trans (smul_zero _)
    · rw [snd_framing_push (N := N) (by rw [h1]), h1]
  · obtain ⟨b, rfl⟩ := f.bdryEquiv.surjective b
    obtain ⟨h0, hneg⟩ := hleg b r ((isBoundaryLeg_push_iff (N := N) (F := F) b r).1 h)
    refine ⟨?_, fun hn => ?_⟩
    · show F.toDiffeomorph (N.strand r 0) = _
      rw [h0, F.apply_eq]
      exact Prod.ext (f.map_bdryPt b) (mul_zero _)
    obtain ⟨⟨hν, hdown⟩, hturn, s₀, hs₀, hlean⟩ :=
      hneg fun hp => hn ((bdryPositive_iff (D' := D') b).2 hp)
    refine ⟨⟨?_, by rwa [snd_framing_push (N := N) hν]⟩, fun s hs => ?_, s₀, hs₀, fun h0 => ?_⟩
    · rw [fst_framing_push (N := N), hν]
      exact (congrArg _ (map_zero _)).trans (smul_zero _)
    rcases hturn s hs with h1 | h1
    · left
      rw [fst_framing_push (N := N), h1]
      exact (congrArg _ (map_zero _)).trans (smul_zero _)
    · right
      have key : ∀ (y : Y.carrier) (u v : EuclideanSpace ℝ (Fin 2)),
          y = f.toDiffeomorph (N.strand r s).1 →
          IsPositivePair Y.orientation (f.toDiffeomorph (N.strand r s).1) u v →
            IsPositivePair Y.orientation y u v := by
        rintro y u v rfl h
        exact h
      refine key _ _ _ (fst_strand_push (N := N) r s) ?_
      rw [fst_framing_push (N := N)]
      have hvel : (curveVelocity ((N.push F).strand r) s).1 =
          (mfderiv (𝓡∂ 2) (𝓡∂ 2) f.toDiffeomorph (N.strand r s).1
            (curveVelocity (N.strand r) s).1 : EuclideanSpace ℝ (Fin 2)) :=
        (congrArg Prod.fst (curveVelocity_diffeomorph F.toDiffeomorph (N.strand_contMDiffOn r)
          (Ioo_subset_Icc_self hs))).trans (F.fst_mfderiv _ _)
      rw [hvel]
      have h2 := (isPositivePair_map_iff f.preserves).2 h1
      have h3 := (isPositivePair_smul_iff (oX := Y.orientation)
        (inv_pos.2 (F.ratio_pos (N.strand r s).1)) one_pos).2 h2
      rw [one_smul] at h3
      exact h3
    · rw [fst_framing_push (N := N)] at h0
      rcases smul_eq_zero.1 h0 with h2 | h2
      · exact (inv_pos.2 (F.ratio_pos (N.strand r s₀).1)).ne' h2
      · exact hlean ((f.toDiffeomorph.mfderivToContinuousLinearEquiv (by simp)
          (N.strand r s₀).1).map_eq_zero_iff.1 h2)
  · obtain ⟨Φ, O, hdisj, hΦ⟩ := hchart
    refine ⟨fun p q => f.toDiffeomorph (Φ (f.bulkEquiv.symm p) q), fun p => O (f.bulkEquiv.symm p),
      fun p p' hpp => ?_, fun p => ?_⟩
    · have := hdisj (f.bulkEquiv.symm p) (f.bulkEquiv.symm p') (f.bulkEquiv.symm.injective.ne hpp)
      have := (disjoint_image_iff f.toDiffeomorph.injective).2 this
      rwa [image_image, image_image] at this
    beta_reduce
    have hp := (f.bulkEquiv.apply_symm_apply p).symm
    generalize f.bulkEquiv.symm p = p₀ at hp ⊢
    subst hp
    rename X.Bulk => p
    obtain ⟨hO, hsub, hinj, hsm, hmaps, hpos, h0, hdir, hcoup, hcol⟩ := hΦ p
    have hchain : ∀ q ∈ O p, ∀ w : ℝ × ℝ,
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun z => f.toDiffeomorph (Φ p z)) q w :
          EuclideanSpace ℝ (Fin 2)) = mfderiv (𝓡∂ 2) (𝓡∂ 2) f.toDiffeomorph (Φ p q)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (Φ p) q w) := fun q hq w =>
      mfderiv_comp_apply q (f.toDiffeomorph.mdifferentiable (by simp) _)
        ((hsm.contMDiffAt (hO.mem_nhds hq)).mdifferentiableAt (by simp)) w
    refine ⟨hO, hsub, fun q hq q' hq' e => hinj hq hq' (f.toDiffeomorph.injective e),
      f.toDiffeomorph.contMDiff.comp_contMDiffOn hsm,
      fun q hq => (mem_interior_iff f _).2 (hmaps hq),
      fun q hq => ?_, by rw [h0, f.map_bulkPt], ?_, fun c hc q hq => ?_, fun above r hr => ?_⟩
    · rw [hchain q hq, hchain q hq]
      exact (isPositivePair_map_iff f.preserves).2 (hpos q hq)
    · obtain ⟨a, ha, hv⟩ := hdir
      obtain ⟨c, hc, hbv⟩ := f.map_bulkVec p
      refine ⟨a * c, mul_pos ha hc, ?_⟩
      have h00 : ((0, 0) : ℝ × ℝ) ∈ O p := hsub ⟨⟨le_rfl, by norm_num⟩, le_rfl, by norm_num⟩
      rw [hchain _ h00, mul_smul]
      have key : ∀ (x : X.carrier) (w : EuclideanSpace ℝ (Fin 2)), x = X.bulkPt p →
          w = a • (X.bulkVec p : EuclideanSpace ℝ (Fin 2)) →
          (mfderiv (𝓡∂ 2) (𝓡∂ 2) f.toDiffeomorph x w : EuclideanSpace ℝ (Fin 2)) =
            a • c • (Y.bulkVec (f.bulkEquiv p) : EuclideanSpace ℝ (Fin 2)) := by
        rintro x w rfl rfl
        exact ((mfderiv (𝓡∂ 2) (𝓡∂ 2) f.toDiffeomorph (X.bulkPt p)).map_smul a _).trans
          (congrArg (a • ·) hbv)
      exact key _ _ h0 hv
    · exact congrArg f.toDiffeomorph
        (hcoup c ((kind_push_iff (N := N) (F := F) c (.bulkField p)).1 hc) q hq)
    · exact isColumn_push hD hO hsub hsm h0
        (hcol above r ((isVertical_push_iff (N := N) (F := F) p above r).1 hr))

/-- **The prescription is natural.** -/
theorem isFRS_push (hN : N.IsFRS D) : (N.push F).IsFRS D' := by
  obtain ⟨ha, hp, d, π, hcol, hsh, hface⟩ := hN
  exact ⟨isAssembled_push ha, isPlacedIn_push hD hp, _, _, hcol.comp_symm f.toDiffeomorph,
    isShiftedBoundary_push hsh, hasDiscFaces_push hface⟩

end Network

end DefectTQFT.FRS

end
