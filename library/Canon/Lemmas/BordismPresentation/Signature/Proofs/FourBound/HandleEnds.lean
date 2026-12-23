/-
The two ends of the handles of a framed surgery.
-/
import Canon.Lemmas.BordismPresentation.Signature.FourBound.Extension
import Canon.Lemmas.BordismPresentation.Signature.FourBound.Neck
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.HandleCobordism
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedSurgerySublink

/-!
# The handles of a framed surgery as a cobordism with two ends

The part of negative height of the handles of a surgery gluing is the half line times the
manifold, the part of positive height is the half line times the surgered manifold, and the part
of bounded height is compact. So the handles are an end cobordism; the heights of the ends are
reparametrised by a fixed profile.

## Main definitions

* `BordismPresentation.Signature.endProfile`: the profile of the ends.
* `BordismPresentation.Signature.HandleCobordism.topPoint g`: the point at a positive height over
  a point of the surgered manifold.
* `BordismPresentation.Signature.handleCobordism g`: the end cobordism.

## Main results

* `BordismPresentation.Signature.HandleCobordism.topPoint_image`,
  `BordismPresentation.Signature.HandleCobordism.topPoint_newTube`: the outgoing end in the
  charts.
-/

open scoped Manifold ContDiff Topology
open Set Function Module Filter BordismB
open Canon (coreCircle IsFramedSurgeryGluing exchangeCircles)
open Canon.RokhlinTrace

noncomputable section

namespace BordismPresentation.Signature

/-- An end profile exists. -/
theorem exists_isEndProfile : ∃ ρ : ℝ → ℝ, IsEndProfile ρ := by
  have he : ContDiff ℝ ∞ fun t : ℝ => Real.exp (t - 3) :=
    Real.contDiff_exp.comp (contDiff_id.sub contDiff_const)
  have hd : ∀ t : ℝ, 0 < deriv (fun t : ℝ => Real.exp (t - 3)) t := fun t => by
    rw [((hasDerivAt_id' t).sub_const 3).exp.deriv]
    positivity
  have hexp : ∀ t : ℝ, t ≤ 1 → Real.exp (t - 3) < 1 / 2 := fun t ht => by
    have h := Real.add_one_le_exp (2 : ℝ)
    have hinv : Real.exp (-2) * Real.exp 2 = 1 := by rw [← Real.exp_add]; simp
    have := Real.exp_le_exp.2 (show t - 3 ≤ -2 by linarith)
    nlinarith [Real.exp_pos (-2)]
  obtain ⟨ρ, hρ, hρd, hl, hr⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (a := 1 / 2) (b := 1) (by norm_num) isOpen_univ isOpen_univ (subset_univ _) (subset_univ _)
    he.contDiffOn (contDiff_id (𝕜 := ℝ) (E := ℝ)).contDiffOn (fun t _ => hd t)
    (fun t _ => by simp) fun t ht => ((hexp t ht.2).trans_le ht.1).le
  refine ⟨ρ, hρ, hρd, hr, subset_antisymm (range_subset_iff.2 fun t => ?_) fun u hu => ?_⟩
  · rcases le_or_gt t (1 / 2) with h | h
    · exact hl t h ▸ Real.exp_pos _
    · exact (hl (1 / 2) le_rfl ▸ Real.exp_pos _).trans (strictMono_of_deriv_pos hρd h)
  · have hu : (0 : ℝ) < u := hu
    refine mem_range_of_exists_le_of_exists_ge hρ.continuous
      ⟨min (1 / 2) (Real.log u + 3), ?_⟩ ⟨max 1 u, (hr _ (le_max_left _ _)).symm ▸ le_max_right _ _⟩
    rw [hl _ (min_le_left _ _)]
    refine (Real.exp_le_exp.2 ?_).trans (Real.exp_log hu).le
    linarith [min_le_right (1 / 2 : ℝ) (Real.log u + 3)]

/-- The profile of the ends. -/
def endProfile : ℝ → ℝ := exists_isEndProfile.choose

/-- The profile of the ends is one. -/
theorem isEndProfile_endProfile : IsEndProfile endProfile := exists_isEndProfile.choose_spec

/-- A function of the line with positive derivative is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_of_deriv_pos {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {t : ℝ} (hd : 0 < deriv f t) : IsLocalDiffeomorphAt 𝓘(ℝ) 𝓘(ℝ) ∞ f t := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hf.contMDiff y) ?_
  rw [Manifold.mfderiv_eq_smul_id_of_hasDerivAt (hf.differentiable (by simp) t).hasDerivAt]
  exact ⟨fun a b h => smul_right_injective ℝ hd.ne' h,
    fun a => ⟨(deriv f t)⁻¹ • a, smul_inv_smul₀ hd.ne' a⟩⟩

namespace HandleCobordism

variable {N N' : ClosedOrientedManifold 3} {ι : Type} {τ : ι → Circle × ℂ → N.carrier}
  {σ : ι → Circle × ℂ → N'.carrier} {ψ : N.carrier → N'.carrier}
  (g : IsFramedSurgeryGluing N.toOther.orientation N'.toOther.orientation τ σ ψ)

include g in
/-- The gluing map of a surgery preserves orientation off the cores. -/
theorem preservesAt_surgeryMap {x : N.carrier} (hx : x ∉ ⋃ i, coreCircle (τ i)) :
    N.orientation.PreservesAt N'.orientation ψ x :=
  (Manifold.Orientation.preservesAt_iff_other _ _ _ _).2
    (g.orientation x fun i hi => hx (mem_iUnion.2 ⟨i, hi⟩))

include g in
/-- The gluing map of a surgery is a local diffeomorphism off the cores. -/
theorem isLocalDiffeomorphAt_surgeryMap {x : N.carrier} (hx : x ∉ ⋃ i, coreCircle (τ i)) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ψ x := by
  obtain ⟨A, hA, -⟩ := preservesAt_surgeryMap g hx
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ?_ ?_
  · filter_upwards [(isClosed_cores g).isOpen_compl.mem_nhds hx] with y hy
    exact g.contMDiffOn.contMDiffAt ((isClosed_cores g).isOpen_compl.mem_nhds hy)
  · rw [← funext hA]
    exact A.bijective

/-- The point of a handle at a height over a point of a new tube. -/
def newTubePoint (p : Circle × ℂ) (T : ℝ) : ℂ × ℂ := (handleUntube (p, -T)).swap

/-- The height of the point over a point of a new tube. -/
theorem height_newTubePoint {p : Circle × ℂ} {T : ℝ} (h : p.2 ≠ 0 ∨ 0 < T) :
    ‖(newTubePoint p T).2‖ ^ 2 - ‖(newTubePoint p T).1‖ ^ 2 = T := by
  have h' := congrArg Prod.snd (handleTube_handleUntube (q := (p, -T)) (h.imp_right neg_lt_zero.2))
  simp only [handleTube] at h'
  simp only [newTubePoint, Prod.fst_swap, Prod.snd_swap]
  linarith

/-- Off the new core, the handle exchanges the circles. -/
theorem handleTube_newTubePoint {p : Circle × ℂ} (hp : p.2 ≠ 0) (T : ℝ) :
    (newTubePoint p T).1 ≠ 0 ∧ handleTube (newTubePoint p T) = (exchangeCircles p, T) := by
  have hr : 0 < coreRadius (p, -T) := coreRadius_pos (.inl hp)
  have hrc : (coreRadius (p, -T) : ℂ) ≠ 0 := by simp [hr.ne']
  have hne : (newTubePoint p T).1 ≠ 0 := by
    simp only [newTubePoint, handleUntube, Prod.fst_swap]
    exact mul_ne_zero (by simp [hr.ne']) hp
  refine ⟨hne, Prod.ext (Prod.ext (Circle.ext ?_) ?_) (height_newTubePoint (.inl hp))⟩
  · simp only [handleTube, newTubePoint, handleUntube, Prod.fst_swap, exchangeCircles]
    rw [Canon.circleDir_coe (by simp [hr.ne', hp]), Circle.coe_exp, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_inv, abs_of_pos hr]
    have hn : (‖p.2‖ : ℂ) ≠ 0 := by simpa using hp
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I p.2]
    push_cast
    field_simp
    simp
    exact hp
  · simp only [handleTube, newTubePoint, handleUntube, Prod.fst_swap, Prod.snd_swap,
      exchangeCircles, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hr]
    push_cast
    field_simp [hrc]

variable [Nonempty N.carrier]

/-- The point of a handle over a point of a new tube off its core lies on the levels. -/
theorem handle_newTubePoint (i : ι) {p : Circle × ℂ} (hp : p.2 ≠ 0) (T : ℝ) :
    handle g i (newTubePoint p T) = level g (T, τ i (exchangeCircles p)) := by
  obtain ⟨h₁, h₂⟩ := handleTube_newTubePoint hp T
  rw [handle_eq_level g i h₁, h₂]

open Classical in
/-- The point at a height over a point of the surgered manifold, meant for positive heights. -/
def topPoint (q : ℝ × N'.carrier) : Carrier g :=
  if h : ∃ x, x ∉ (⋃ i, coreCircle (τ i)) ∧ ψ x = q.2 then level g (q.1, h.choose)
  else if h' : ∃ i : ι, ∃ z : Circle, σ i (z, 0) = q.2 then
    handle g h'.choose (newTubePoint (h'.choose_spec.choose, 0) q.1)
  else level g (-1, Classical.arbitrary _)

/-- The outgoing end over an unchanged point is on the levels. -/
theorem topPoint_image (T : ℝ) {x : N.carrier} (hx : x ∉ ⋃ i, coreCircle (τ i)) :
    topPoint g (T, ψ x) = level g (T, x) := by
  have h : ∃ y, y ∉ (⋃ i, coreCircle (τ i)) ∧ ψ y = ψ x := ⟨x, hx, rfl⟩
  rw [topPoint, dif_pos h, g.injOn h.choose_spec.1 hx h.choose_spec.2]

/-- The outgoing end over a point of a new tube is on its handle. -/
theorem topPoint_newTube (i : ι) (p : Circle × ℂ) (T : ℝ) :
    topPoint g (T, σ i p) = handle g i (newTubePoint p T) := by
  rcases eq_or_ne p.2 0 with hp | hp
  · have hcore : σ i p ∈ ⋃ j, coreCircle (σ j) :=
      mem_iUnion.2 ⟨i, p.1, congrArg (σ i) (Prod.ext rfl hp.symm)⟩
    have h : ¬∃ x, x ∉ (⋃ j, coreCircle (τ j)) ∧ ψ x = σ i p := fun ⟨x, hx, he⟩ =>
      (g.image_compl.subset (mem_image_of_mem ψ hx) : ψ x ∈ (⋃ j, coreCircle (σ j))ᶜ)
        (he ▸ hcore)
    have h' : ∃ j : ι, ∃ z : Circle, σ j (z, 0) = σ i p :=
      ⟨i, p.1, congrArg (σ i) (Prod.ext rfl hp.symm)⟩
    have key : ∀ (j : ι) (z : Circle), σ j (z, 0) = σ i p →
        handle g j (newTubePoint (z, 0) T) = handle g i (newTubePoint p T) := fun j z hz => by
      obtain rfl : j = i := by
        by_contra hne
        exact Set.disjoint_left.1 (g.newTube_disjoint hne) ⟨z, hz⟩
          ⟨p.1, congrArg (σ i) (Prod.ext rfl hp.symm)⟩
      rw [(g.newTube_isOpenEmbedding j).injective hz]
    rw [topPoint, dif_neg h, dif_pos h']
    exact key _ _ h'.choose_spec.choose_spec
  · have hx : (exchangeCircles p).2 ≠ 0 :=
      mul_ne_zero (by simpa using hp) (Circle.coe_ne_zero _)
    have he : ψ (τ i (exchangeCircles p)) = σ i p :=
      (g.gluing i _ _ hx).trans (congrArg (σ i) (Canon.exchangeCircles_exchangeCircles hp))
    rw [handle_newTubePoint g i hp, ← he, topPoint_image g T (tube_notMem_cores g i hx)]

omit [Nonempty N.carrier] in
include g in
/-- The surgered manifold consists of the images of the unchanged points and the new cores. -/
theorem exists_image_or_core (y : N'.carrier) :
    (∃ x, x ∉ (⋃ i, coreCircle (τ i)) ∧ ψ x = y) ∨ ∃ i z, σ i (z, 0) = y := by
  by_cases h : y ∈ ⋃ i, coreCircle (σ i)
  · obtain ⟨i, z, hz⟩ := mem_iUnion.1 h
    exact .inr ⟨i, z, hz⟩
  · obtain ⟨x, hx, he⟩ := g.image_compl.symm.subset h
    exact .inl ⟨x, hx, he⟩

/-- The height of the outgoing end. -/
theorem height_topPoint {q : ℝ × N'.carrier} (hT : 0 < q.1) : height g (topPoint g q) = q.1 := by
  obtain ⟨T, y⟩ := q
  obtain ⟨x, hx, rfl⟩ | ⟨i, z, rfl⟩ := exists_image_or_core g y
  · rw [topPoint_image g T hx, height_level g (show (T, x) ∈ levelDomain g from .inr hx)]
  · rw [topPoint_newTube, height_handle, height_newTubePoint (.inr hT)]

/-- The outgoing end is embedded. -/
theorem injOn_topPoint : InjOn (topPoint g) {q : ℝ × N'.carrier | 0 < q.1} := by
  rintro ⟨T, y⟩ hT ⟨T', y'⟩ hT' h
  obtain rfl : T = T' := (height_topPoint g hT).symm.trans (h ▸ height_topPoint g hT')
  refine Prod.ext rfl ?_
  have h0 : ∀ z : Circle, (newTubePoint (z, 0) T).1 = 0 := fun z => by
    simp [newTubePoint, handleUntube]
  obtain ⟨x, hx, rfl⟩ | ⟨i, z, rfl⟩ := exists_image_or_core g y <;>
    obtain ⟨x', hx', rfl⟩ | ⟨j, z', rfl⟩ := exists_image_or_core g y'
  · rw [topPoint_image g T hx, topPoint_image g T hx'] at h
    exact congrArg ψ (Prod.ext_iff.1 (injOn_level g (.inr hx) (.inr hx') h)).2
  · rw [topPoint_image g T hx, topPoint_newTube] at h
    exact absurd (h0 z') ((level_eq_handle_iff g (.inr hx)).1 h).1
  · rw [topPoint_image g T hx', topPoint_newTube] at h
    exact absurd (h0 z) ((level_eq_handle_iff g (.inr hx')).1 h.symm).1
  · rw [topPoint_newTube, topPoint_newTube] at h
    obtain ⟨rfl, hp⟩ := (handle_eq_iff g).1 h
    have hmem : ∀ w : Circle, ((w, (0 : ℂ)), -T) ∈ handleTarget := fun _ =>
      .inr (neg_lt_zero.2 hT)
    have := congrArg Prod.fst
      (handleChart.symm.injOn (hmem z) (hmem z') (Prod.swap_injective hp))
    exact congrArg (σ i) this

/-- The exchanged coordinates at a height are a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_newTubePoint {r : ℝ × (Circle × ℂ)} (hT : r.2.2 ≠ 0 ∨ 0 < r.1) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) 𝓘(ℝ, ℂ × ℂ) ∞
      (fun r : ℝ × (Circle × ℂ) => newTubePoint r.2 r.1) r := by
  have h₁ := (Diffeomorph.prodComm 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ℝ (Circle × ℂ) ∞
    ).isLocalDiffeomorph r
  have h₂ := ((Diffeomorph.refl ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ) ∞).isLocalDiffeomorph r.2
    ).prodMap ((ContinuousLinearEquiv.neg ℝ (M := ℝ)).toDiffeomorph.isLocalDiffeomorph r.1)
  have h₃ : IsLocalDiffeomorphAt (((𝓡 1).prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ × ℂ) ∞ handleUntube
      (r.2, -r.1) := ⟨handleChart.symm, hT.imp_right neg_lt_zero.2, fun _ _ => rfl⟩
  have h₄ := (ContinuousLinearEquiv.prodComm ℝ ℂ ℂ).toDiffeomorph.isLocalDiffeomorph
    (handleUntube (r.2, -r.1))
  exact (((h₁.comp _ _ h₂).comp _ _ h₃).comp _ _ h₄).congr_of_eventuallyEq
    (Eventually.of_forall fun _ => rfl)

/-- The outgoing end is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_topPoint {q : ℝ × N'.carrier} (hT : 0 < q.1) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ (topPoint g) q := by
  obtain ⟨T, y⟩ := q
  obtain ⟨x, hx, rfl⟩ | ⟨i, z, rfl⟩ := exists_image_or_core g y
  · refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (w := (T, x))
      (((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph T).prodMap
        (isLocalDiffeomorphAt_surgeryMap g hx))
      (isLocalDiffeomorphAt_level g (show (T, x) ∈ levelDomain g from .inr hx)) ?_
    filter_upwards [((isClosed_cores g).isOpen_compl.preimage continuous_snd).mem_nhds
      (show (T, x).2 ∉ ⋃ i, coreCircle (τ i) from hx)] with u hu
    exact topPoint_image g u.1 hu
  · refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (w := (T, (z, (0 : ℂ))))
      (((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph T).prodMap
        (g.newTube_isLocalDiffeomorph i _))
      ((isLocalDiffeomorphAt_newTubePoint (.inr hT)).comp _ _ (isLocalDiffeomorph_handle g i _))
      (Eventually.of_forall fun u => topPoint_newTube g i u.2 u.1)

/-- The outgoing end preserves orientation. -/
theorem preservesAt_topPoint {q : ℝ × N'.carrier} (hT : 0 < q.1) :
    (Manifold.lineOrientation.prod N'.orientation).PreservesAt (orientation g) (topPoint g) q := by
  have key : ∀ x, x ∉ (⋃ i, coreCircle (τ i)) → ∀ T : ℝ, 0 < T →
      (Manifold.lineOrientation.prod N'.orientation).PreservesAt (orientation g) (topPoint g)
        (T, ψ x) := fun x hx T hT => by
    have hq : (T, x) ∈ levelDomain g := .inr hx
    have hd := (isLocalDiffeomorphAt_surgeryMap g hx).contMDiffAt.mdifferentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    refine Manifold.Orientation.PreservesAt.of_comp_right (j := Prod.map id ψ) (w := (T, x))
      ((Manifold.Orientation.preservesAt_id _ T).prodMap (preservesAt_surgeryMap g hx)
        mdifferentiableAt_id hd)
      ((preservesAt_level g hq).congr_of_eventuallyEq ?_)
      ((isLocalDiffeomorphAt_topPoint g (q := (T, ψ x)) hT).contMDiffAt.mdifferentiableAt (by simp))
      (mdifferentiableAt_id.prodMap hd)
    filter_upwards [((isClosed_cores g).isOpen_compl.preimage continuous_snd).mem_nhds
      (show (T, x).2 ∉ ⋃ i, coreCircle (τ i) from hx)] with u hu
    exact (topPoint_image g u.1 hu).symm
  obtain ⟨T, y⟩ := q
  obtain ⟨x, hx, rfl⟩ | ⟨i, z, rfl⟩ := exists_image_or_core g y
  · exact key x hx T hT
  · refine Manifold.Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt (n := ∞)
      (by simp) (isLocalDiffeomorphAt_topPoint g hT) (mem_closure_of_tendsto
        (f := fun s : ℝ => (T, σ i (z, (s : ℂ)))) (b := 𝓝[>] (0 : ℝ)) ?_ ?_)
    · exact (Continuous.tendsto' (continuous_const.prodMk
        ((g.newTube_isOpenEmbedding i).continuous.comp
          (continuous_const.prodMk Complex.continuous_ofReal))) 0 (T, σ i (z, 0))
          (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s (hs : (0 : ℝ) < s)
      have hp : ((z, (s : ℂ)) : Circle × ℂ).2 ≠ 0 := by simp [hs.ne']
      have hx : (exchangeCircles (z, (s : ℂ))).2 ≠ 0 :=
        mul_ne_zero (by simpa using hp) (Circle.coe_ne_zero _)
      have he : ψ (τ i (exchangeCircles (z, (s : ℂ)))) = σ i (z, (s : ℂ)) :=
        (g.gluing i _ _ hx).trans (congrArg (σ i) (Canon.exchangeCircles_exchangeCircles hp))
      simpa only [Set.mem_ofPred_eq, ← he] using key _ (tube_notMem_cores g i hx) T hT

/-- The points of positive height are on the outgoing end. -/
theorem exists_topPoint {x : Carrier g} (hx : 0 < height g x) :
    ∃ y, topPoint g (height g x, y) = x := by
  obtain ⟨q, hq, rfl⟩ | ⟨i, w, rfl⟩ := exists_level_or_cocore g x
  · rw [height_level g hq] at hx ⊢
    have h : q.2 ∉ ⋃ i, coreCircle (τ i) := hq.resolve_left (not_lt.2 hx.le)
    exact ⟨ψ q.2, topPoint_image g q.1 h⟩
  · rw [height_handle] at hx ⊢
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
      at hx ⊢
    have hw : w ≠ 0 := fun h => by simp [h] at hx
    refine ⟨σ i (Canon.circleDir w, 0), ?_⟩
    rw [topPoint_newTube, handle_eq_iff]
    refine ⟨rfl, ?_⟩
    have h := handleUntube_handleTube (p := (w, 0)) hw
    simp only [handleTube, norm_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_sub] at h
    rw [newTubePoint, h]
    rfl

/-- The points of negative height are on the incoming end. -/
theorem exists_level_of_height_neg {x : Carrier g} (hx : height g x < 0) :
    ∃ y, level g (height g x, y) = x := by
  obtain ⟨q, hq, rfl⟩ | ⟨i, w, rfl⟩ := exists_level_or_cocore g x
  · exact ⟨q.2, by rw [height_level g hq]⟩
  · rw [height_handle] at hx
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
      at hx
    exact absurd hx (not_lt.2 (sq_nonneg _))

/-- The part of bounded height is compact. -/
theorem isCompact_height_Icc (a b : ℝ) : IsCompact (height g ⁻¹' Icc a b) := by
  have := g.link.finite
  let K₁ : Set (ℝ × N.carrier) :=
    Icc a b ×ˢ (⋃ i, τ i '' (univ ×ˢ Metric.ball (0 : ℂ) 1))ᶜ
  have hK₁ : IsCompact K₁ := isCompact_Icc.prod (isOpen_iUnion fun i =>
    (g.link.tube i).isOpenEmbedding.isOpenMap _ (isOpen_univ.prod Metric.isOpen_ball)
      ).isClosed_compl.isCompact
  have hK₁d : K₁ ⊆ levelDomain g := fun q hq => .inr fun h => by
    obtain ⟨i, z, hz⟩ := mem_iUnion.1 h
    exact hq.2 (mem_iUnion.2 ⟨i, (z, 0), ⟨mem_univ _, by simp⟩, hz⟩)
  let S : Set (ℂ × ℂ) := {p | ‖p.1‖ * ‖p.2‖ ≤ 1} ∩ {p | ‖p.2‖ ^ 2 - ‖p.1‖ ^ 2 ∈ Icc a b}
  have hS : IsCompact S := by
    refine (isCompact_closedBall (0 : ℂ × ℂ) (2 + |a| + |b|)).of_isClosed_subset
      ((isClosed_le (by fun_prop) continuous_const).inter (isClosed_Icc.preimage (by fun_prop)))
      fun p hp => ?_
    obtain ⟨h₁, h₂, h₃⟩ : ‖p.1‖ * ‖p.2‖ ≤ 1 ∧ a ≤ ‖p.2‖ ^ 2 - ‖p.1‖ ^ 2 ∧
      ‖p.2‖ ^ 2 - ‖p.1‖ ^ 2 ≤ b := hp
    have bound : ∀ u v c : ℝ, 0 ≤ u → 0 ≤ v → u * v ≤ 1 → u ^ 2 - v ^ 2 ≤ c →
        u ≤ 2 + |c| := fun u v c hu hv huv hc => by
      by_contra hlt
      nlinarith [abs_nonneg c, le_abs_self c]
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    refine max_le ?_ ?_
    · linarith [bound ‖p.1‖ ‖p.2‖ (-a) (norm_nonneg _) (norm_nonneg _) h₁ (by linarith),
        abs_nonneg b, abs_neg a]
    · linarith [bound ‖p.2‖ ‖p.1‖ b (norm_nonneg _) (norm_nonneg _)
        ((mul_comm _ _).trans_le h₁) h₃, abs_nonneg a]
  refine ((hK₁.image_of_continuousOn fun q hq => (isLocalDiffeomorphAt_level g (hK₁d hq)
      ).contMDiffAt.continuousAt.continuousWithinAt).union (isCompact_iUnion fun i : ι =>
        hS.image (isLocalDiffeomorph_handle g i).contMDiff.continuous)).of_isClosed_subset
    (isClosed_Icc.preimage (contMDiff_height g).continuous) fun x hx => ?_
  obtain ⟨q, hq, rfl⟩ | ⟨i, w, rfl⟩ := exists_level_or_cocore g x
  · rw [mem_preimage, height_level g hq] at hx
    by_cases hm : q.2 ∈ ⋃ i, τ i '' (univ ×ˢ Metric.ball (0 : ℂ) 1)
    swap
    · exact .inl (mem_image_of_mem _ ⟨hx, hm⟩)
    obtain ⟨i, r, ⟨-, hr⟩, he⟩ := mem_iUnion.1 hm
    have ht : (r, q.1) ∈ handleTarget := hq.elim .inr fun h =>
      .inl fun h0 => h (mem_iUnion.2 ⟨i, r.1,
        (congrArg (τ i) (show ((r.1, 0) : Circle × ℂ) = r from Prod.ext rfl h0.symm)).trans he⟩)
    have h' := handleTube_handleUntube ht
    refine .inr (mem_iUnion.2 ⟨i, handleUntube (r, q.1), ⟨?_, ?_⟩, ?_⟩)
    · have hn := congrArg (fun u => ‖u.1.2‖) h'
      simp only [handleTube, norm_mul, Complex.norm_real, norm_norm] at hn
      simpa only [Set.mem_ofPred_eq, hn] using (mem_ball_zero_iff.1 hr).le
    · show (handleTube (handleUntube (r, q.1))).2 ∈ Icc a b
      rw [h']
      exact hx
    · refine ((level_eq_handle_iff g hq).2
        ⟨handleChart.map_target ht, ?_⟩).symm
      show q = ((handleTube (handleUntube (r, q.1))).2, τ i (handleTube (handleUntube (r, q.1))).1)
      rw [h', he]
  · refine .inr (mem_iUnion.2 ⟨i, _, ⟨?_, ?_⟩, rfl⟩)
    · simp
    · simpa [height_handle] using hx

/-- The incoming end of the handles. -/
def inPoint (q : ℝ × N.carrier) : Carrier g := level g (-endProfile (-q.1), q.2)

/-- The outgoing end of the handles. -/
def outPoint (q : ℝ × N'.carrier) : Carrier g := topPoint g (endProfile q.1, q.2)

omit [Nonempty N.carrier] in
/-- The incoming end lies over the domain of the levels. -/
theorem inPoint_mem (q : ℝ × N.carrier) : (-endProfile (-q.1), q.2) ∈ levelDomain g :=
  .inl (neg_lt_zero.2 (isEndProfile_endProfile.pos _))

/-- The height of the incoming end is read by the profile. -/
theorem image_inPoint (S : Set ℝ) :
    inPoint g '' {q | q.1 ∈ S} = height g ⁻¹' ((fun t => -endProfile (-t)) '' S) := by
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q.1, hq, (height_level g (inPoint_mem g q)).symm⟩
  · rintro ⟨t, ht, he⟩
    have he : -endProfile (-t) = height g x := he
    obtain ⟨y, hy⟩ := exists_level_of_height_neg g
      (he ▸ neg_lt_zero.2 (isEndProfile_endProfile.pos _))
    exact ⟨(t, y), ht, by simp only [inPoint, he, hy]⟩

/-- The height of the outgoing end is read by the profile. -/
theorem image_outPoint (S : Set ℝ) :
    outPoint g '' {q | q.1 ∈ S} = height g ⁻¹' (endProfile '' S) := by
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q.1, hq,
      (height_topPoint g (q := (endProfile q.1, q.2)) (isEndProfile_endProfile.pos _)).symm⟩
  · rintro ⟨t, ht, he⟩
    obtain ⟨y, hy⟩ := exists_topPoint g (he ▸ isEndProfile_endProfile.pos _)
    exact ⟨(t, y), ht, by simp only [outPoint, he, hy]⟩

/-- The incoming end is a local diffeomorphism. -/
theorem isLocalDiffeomorph_inPoint :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ (inPoint g) := fun q => by
  have hd : 0 < deriv (fun t => -endProfile (-t)) q.1 := by
    rw [deriv.fun_neg, deriv_comp_neg, neg_neg]
    exact isEndProfile_endProfile.deriv_pos _
  exact (((isLocalDiffeomorphAt_of_deriv_pos
    (isEndProfile_endProfile.contDiff.comp contDiff_neg).neg hd).prodMap
      ((Diffeomorph.refl (𝓡 3) N.carrier ∞).isLocalDiffeomorph q.2)).comp _ _
        (isLocalDiffeomorphAt_level g (inPoint_mem g q)))

/-- The outgoing end, reparametrised, is a local diffeomorphism. -/
theorem isLocalDiffeomorph_outPoint :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ (outPoint g) := fun q =>
  (((isLocalDiffeomorphAt_of_deriv_pos isEndProfile_endProfile.contDiff
    (isEndProfile_endProfile.deriv_pos _)).prodMap
      ((Diffeomorph.refl (𝓡 3) N'.carrier ∞).isLocalDiffeomorph q.2)).comp _ _
        (isLocalDiffeomorphAt_topPoint g (isEndProfile_endProfile.pos _)))

end HandleCobordism

open HandleCobordism in
/-- **The handles of a framed surgery**, a cobordism from the manifold to the surgered one. -/
def handleCobordism {N N' : ClosedOrientedManifold 3} [Nonempty N.carrier] {ι : Type}
    {τ : ι → Circle × ℂ → N.carrier} {σ : ι → Circle × ℂ → N'.carrier}
    {ψ : N.carrier → N'.carrier}
    (g : IsFramedSurgeryGluing N.toOther.orientation N'.toOther.orientation τ σ ψ) :
    EndCobordism N N' where
  carrier := Carrier g
  orientation := orientation g
  inMap := inPoint g
  outMap := outPoint g
  isLocalDiffeomorph_inMap := isLocalDiffeomorph_inPoint g
  isLocalDiffeomorph_outMap := isLocalDiffeomorph_outPoint g
  injective_inMap q q' h := by
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (injOn_level g (inPoint_mem g q) (inPoint_mem g q') h)
    exact Prod.ext (neg_inj.1 (isEndProfile_endProfile.strictMono.injective (neg_inj.1 h₁))) h₂
  injective_outMap q q' h := by
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (injOn_topPoint g (isEndProfile_endProfile.pos q.1)
      (isEndProfile_endProfile.pos q'.1) h)
    exact Prod.ext (isEndProfile_endProfile.strictMono.injective h₁) h₂
  preserves_inMap q := by
    have hf : ContDiff ℝ ∞ fun t => -endProfile (-t) :=
      (isEndProfile_endProfile.contDiff.comp contDiff_neg).neg
    have hd : 0 < deriv (fun t => -endProfile (-t)) q.1 := by
      rw [deriv.fun_neg, deriv_comp_neg, neg_neg]
      exact isEndProfile_endProfile.deriv_pos _
    exact (preservesAt_level g (inPoint_mem g q)).comp
      (f := Prod.map (fun t => -endProfile (-t)) id)
      ((Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos
        (hf.differentiable (by simp) q.1).hasDerivAt hd _).prodMap
          (Manifold.Orientation.preservesAt_id _ q.2)
          ((hf.contMDiff _).mdifferentiableAt (by simp)) mdifferentiableAt_id)
      ((isLocalDiffeomorphAt_level g (inPoint_mem g q)).contMDiffAt.mdifferentiableAt (by simp))
      (((hf.contMDiff _).mdifferentiableAt (by simp)).prodMap mdifferentiableAt_id)
  preserves_outMap q := by
    have hpos := isEndProfile_endProfile.pos q.1
    have hf := isEndProfile_endProfile.contDiff
    exact (preservesAt_topPoint g (q := (endProfile q.1, q.2)) hpos).comp
      (f := Prod.map endProfile id)
      ((Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos
        (hf.differentiable (by simp) q.1).hasDerivAt (isEndProfile_endProfile.deriv_pos _) _
          ).prodMap (Manifold.Orientation.preservesAt_id _ q.2)
            ((hf.contMDiff _).mdifferentiableAt (by simp)) mdifferentiableAt_id)
      ((isLocalDiffeomorphAt_topPoint g hpos).contMDiffAt.mdifferentiableAt (by simp))
      (((hf.contMDiff _).mdifferentiableAt (by simp)).prodMap mdifferentiableAt_id)
  isClosed_image_le a := by
    have h : (fun t => -endProfile (-t)) '' Iic a = Iic (-endProfile (-a)) := by
      ext u
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact neg_le_neg (isEndProfile_endProfile.strictMono.monotone (neg_le_neg ht))
      · intro hu
        obtain ⟨t, ht⟩ := isEndProfile_endProfile.range_eq.symm.subset
          (show -u ∈ Ioi 0 from lt_neg.1 ((show u ≤ _ from hu).trans_lt
            (by linarith [isEndProfile_endProfile.pos (-a)] : -endProfile (-a) < -0)))
        refine ⟨-t, neg_le.1 (isEndProfile_endProfile.strictMono.le_iff_le.1 ?_), by simp [ht]⟩
        rw [ht]
        exact le_neg.1 hu
    exact (image_inPoint g (Iic a)).symm ▸ h.symm ▸
      isClosed_Iic.preimage (contMDiff_height g).continuous
  isClosed_image_ge a := by
    have h : endProfile '' Ici a = Ici (endProfile a) := by
      ext u
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact isEndProfile_endProfile.strictMono.monotone ht
      · intro hu
        obtain ⟨t, rfl⟩ := isEndProfile_endProfile.range_eq.symm.subset
          (show u ∈ Ioi 0 from (isEndProfile_endProfile.pos a).trans_le hu)
        exact ⟨t, isEndProfile_endProfile.strictMono.le_iff_le.1 hu, rfl⟩
    exact (image_outPoint g (Ici a)).symm ▸ h.symm ▸
      isClosed_Ici.preimage (contMDiff_height g).continuous
  exists_disjoint := by
    refine ⟨0, Set.disjoint_left.2 ?_⟩
    rintro _ ⟨q, -, rfl⟩ ⟨q', -, h⟩
    have h := congrArg (height g) h
    rw [outPoint, inPoint, height_topPoint g (isEndProfile_endProfile.pos _),
      height_level g (inPoint_mem g q)] at h
    linarith [isEndProfile_endProfile.pos q'.1, isEndProfile_endProfile.pos (-q.1)]
  isCompact_compl a b := by
    refine (isCompact_height_Icc g (-endProfile (-a)) (endProfile b)).of_isClosed_subset
      (((isLocalDiffeomorph_inPoint g).isLocalHomeomorph.isOpenMap _
          (isOpen_lt continuous_fst continuous_const)).union
        ((isLocalDiffeomorph_outPoint g).isLocalHomeomorph.isOpenMap _
          (isOpen_lt continuous_const continuous_fst))).isClosed_compl fun x hx => ?_
    refine ⟨not_lt.1 fun h => hx (.inl ?_), not_lt.1 fun h => hx (.inr ?_)⟩
    · obtain ⟨t, ht⟩ := isEndProfile_endProfile.range_eq.symm.subset
        (show -height g x ∈ Ioi 0 from lt_neg.1 (h.trans_le
          (by linarith [isEndProfile_endProfile.pos (-a)] : -endProfile (-a) ≤ -0)))
      refine (image_inPoint g (Iio a)).symm.subset ⟨-t, ?_, by simp [ht]⟩
      exact neg_lt.1 (isEndProfile_endProfile.strictMono.lt_iff_lt.1
        (by rw [ht]; exact lt_neg.1 h))
    · obtain ⟨t, ht⟩ := isEndProfile_endProfile.range_eq.symm.subset
        (show height g x ∈ Ioi 0 from (isEndProfile_endProfile.pos b).trans h)
      exact (image_outPoint g (Ioi b)).symm.subset
        ⟨t, isEndProfile_endProfile.strictMono.lt_iff_lt.1 (ht ▸ h), ht⟩

end BordismPresentation.Signature
