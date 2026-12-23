/-
The link of a lift moved onto the drawn link of its bands.
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.Straight.Moved
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Extend.DrawnLink
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Extend.Redraw
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Tube
import Canon.Lemmas.Analysis.GaussLinking.Similarity
import Canon.Lemmas.FurtherTheory.GraphHQFT.Drawn.Box
import Canon.Lemmas.Knot.GaussLinking
import Canon.Lemmas.Knot.OrientedImage
import Canon.Lemmas.Knot.StereographicParallel
import Canon.Lemmas.FurtherProofs.SurgeryHQFT.Kink.Following
import Canon.Lemmas.Topology.TorusUntwist

/-!
# The link moved onto the drawn link

A redrawing takes each component of the link onto the middle loop of its drawn band.  An isotopy
of the sphere along these loops, fixed on the drawn graph, changes the parameters to those of the
drawing.  The tube and the surgery map follow, so the framing and the linking numbers of the link
are entries of the linking matrix of the word.

## Main results

* `ShortProofs.SurgeryHQFT.exists_settled`: the drawn link with its tube and surgery map.
* `ShortProofs.SurgeryHQFT.linkingMatrix_redrawing`: the linking matrix of the drawn link.
-/

open Set Filter Function CategoryTheory TensorCat DefectTQFT HQFT
open FieldTheoryResults.SurgeryHQFT
open Braid Braid.ClosedBraid IsotopyExtension
open scoped Manifold ContDiff Topology

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

/-- A common change of parameter of degree one leaves the linking integral of two curves. -/
theorem linkingIntegral_common_param {α β : ℝ → EuclideanSpace ℝ (Fin 3)} (hα : ContDiff ℝ 2 α)
    (hβ : ContDiff ℝ 2 β) (hαp : Periodic α (2 * Real.pi)) (hβp : Periodic β (2 * Real.pi))
    (hαβ : ∀ s t, α s ≠ β t) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφp : ∀ t, φ (t + 2 * Real.pi) = φ t + 2 * Real.pi) :
    Knot.linkingIntegral (α ∘ φ) (β ∘ φ) = Knot.linkingIntegral α β :=
  GaussLinking.gaussLinking_comp_reparam (c₁ := Knot.coords3 ∘ α) (c₂ := Knot.coords3 ∘ β)
    (Knot.coords3.contDiff.comp hα) (Knot.coords3.contDiff.comp hβ) (hαp.comp _) (hβp.comp _)
    (fun s t e => hαβ s t (Knot.coords3_injective e)) hφ hφ hφp hφp

/-- **An isotopy of the sphere along a link** that changes the parameters of the components and
fixes a compact set off the link. -/
theorem exists_sphereIsotopy_reparam {m : ℕ}
    (γ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) {C : Set (EuclideanSpace ℝ (Fin 3))}
    (hC : IsCompact C) (hoff : ∀ c t, γ c t ∉ C) {φ : Fin m → ℝ → ℝ}
    (hφs : ∀ c, ContDiff ℝ ∞ (φ c)) (hφd : ∀ c t, 0 < deriv (φ c) t)
    (hφp : ∀ c t, φ c (t + 2 * Real.pi) = φ c t + 2 * Real.pi) :
    ∃ R : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
        (fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => R p.1 p.2) ∧
      (∀ y, R 0 y = y) ∧
      (∀ u, (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (R u)) ∧
      (∀ u, ∀ x ∈ C, R u (Knot.stereoInv x) = Knot.stereoInv x) ∧
      (∀ u c, R u '' range (γ.toSphere c) = range (γ.toSphere c)) ∧
      ∀ c t, R 1 (Knot.stereoInv (γ c (φ c t))) = Knot.stereoInv (γ c t) := by
  have hLc : IsCompact (⋃ c, range (γ c)) := isCompact_iUnion fun c =>
    (γ.periodic c).compact_of_continuous Real.two_pi_pos.ne' (γ.contDiff c).continuous
  obtain ⟨ρ₀, hρ₀⟩ := (hC.union hLc).isBounded.exists_norm_le
  let st : ℝ → ℝ := Real.smoothTransition
  let ρ : Fin m → ℝ → ℝ → ℝ := fun c u t => st u * t + (1 - st u) * φ c t
  have hst : ContDiff ℝ ∞ fun x : ℝ × ℝ => st x.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hρ : ∀ c, ContDiff ℝ ∞ fun x : ℝ × ℝ => ρ c x.1 x.2 := fun c =>
    (hst.mul contDiff_snd).add ((contDiff_const.sub hst).mul ((hφs c).comp contDiff_snd))
  have hρd : ∀ c u t, HasDerivAt (ρ c u) (st u + (1 - st u) * deriv (φ c) t) t := fun c u t =>
    (((hasDerivAt_id' t).const_mul _).add
      ((((hφs c).differentiable (by simp)) t).hasDerivAt.const_mul _)).congr_deriv (by ring)
  have hpos : ∀ c u t, 0 < deriv (ρ c u) t := fun c u t => by
    rw [(hρd c u t).deriv]
    rcases (Real.smoothTransition.nonneg u).eq_or_lt with h | h
    · simp only [st, ← h]
      linarith [hφd c t]
    · nlinarith [hφd c t, Real.smoothTransition.le_one u]
  have hρp : ∀ c u t, ρ c u (t + 2 * Real.pi) = ρ c u t + 2 * Real.pi := fun c u t => by
    simp only [ρ, hφp]
    ring
  have hsurj : ∀ c u, Surjective (ρ c u) := fun c u =>
    Circle.surjective_of_add_int_mul_two_pi ((hρ c).continuous.comp (Continuous.prodMk_right u))
      (Knot.Link.add_int_mul_two_pi_of_add_two_pi (hρp c u))
  have hρC : ∀ x ∈ C ∪ {x | ρ₀ + 1 ≤ ‖x‖}, x ∉ ⋃ c, range (γ c) := fun x hx h => by
    rcases hx with hx | hx
    · obtain ⟨c, t, rfl⟩ := mem_iUnion.1 h
      exact hoff c t hx
    · linarith [hρ₀ x (Or.inr h), show ρ₀ + 1 ≤ ‖x‖ from hx]
  obtain ⟨ψ, τ, hψ, hψC, -, hτ0, hτ1, hψτ⟩ := exists_following_of_closedFamily
    (hC.isClosed.union (isClosed_le continuous_const continuous_norm))
    (U := (⋃ c, range (γ c))ᶜ) hLc.isClosed.isOpen_compl hρC
    (g := fun c u t => γ c (ρ c u t)) (fun c => (γ.contDiff c).comp (hρ c))
    (fun c u t => by simp only [hρp, γ.periodic c _])
    (fun u i j s t e => by
      obtain ⟨rfl, k, hk⟩ := γ.injective e
      refine ⟨rfl, k, ?_⟩
      have h := Knot.Link.add_int_mul_two_pi_of_add_two_pi (hρp i u) t k
      linarith [(strictMono_of_deriv_pos (hpos i u)).injective
        (show ρ i u s = ρ i u (t + k * (2 * Real.pi)) by linarith)])
    (fun c u t => by
      have h := (((γ.contDiff c).differentiable (by simp)) (ρ c u t)).hasDerivAt.scomp t (hρd c u t)
      show deriv (γ c ∘ ρ c u) t ≠ 0
      rw [h.deriv, ← (hρd c u t).deriv]
      exact smul_ne_zero (hpos c u t).ne' (γ.deriv_ne_zero c _))
    fun c u t h => absurd (mem_iUnion_of_mem c (mem_range_self (ρ c u t))) h
  have hK : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (ρ₀ + 1)) :=
    isCompact_closedBall _ _
  have hout : ∀ u x, x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (ρ₀ + 1) → ψ u x = x :=
    fun u x hx => hψC u (Or.inr (not_le.1 fun h => hx (mem_closedBall_zero_iff.2 h)).le)
  choose G hG hl hr using fun u => (hψ.2.2 u).1
  let D : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3) := fun u =>
    ⟨⟨ψ u, G u, hl u, hr u⟩, (hψ.1.comp (contDiff_prodMk_right u)).contMDiff, (hG u).contMDiff⟩
  let R := fun u => Knot.stereoExtendDiffeo (D u) hK (hout u)
  have hR : ∀ u y, R u (Knot.stereoInv y) = Knot.stereoInv (ψ u y) := fun u y => by
    rw [Knot.stereoExtendDiffeo_apply, Knot.stereoExtend_stereoInv]
    rfl
  refine ⟨R, ?_, fun y => ?_, fun u => ?_, fun u x hx => ?_, fun u c => ?_, fun c t => ?_⟩
  · exact (Knot.contMDiff_stereoExtend_family hψ.1 hK fun u => hout u).congr fun p =>
      Knot.stereoExtendDiffeo_apply _ _ _ _
  · rw [Knot.stereoExtendDiffeo_apply, show ⇑(D 0) = id from funext hψ.2.1,
      Knot.stereoExtend_id]
  · refine preserves_stereoExtendDiffeo hK _
      (Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun y =>
        Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_)
    exact hψ.det_pos u y
  · rw [hR, hψC u (Or.inl hx), id]
  · ext y
    constructor
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
      obtain ⟨t, rfl⟩ := hsurj c 0 s
      exact ⟨ρ c (τ u) t, ((hR u _).trans (congrArg _ (hψτ u c t))).symm⟩
    · rintro ⟨s, rfl⟩
      obtain ⟨t, rfl⟩ := hsurj c (τ u) s
      exact ⟨_, mem_range_self (ρ c 0 t), (hR u _).trans (congrArg _ (hψτ u c t))⟩
  · rw [hR]
    exact congrArg Knot.stereoInv (by simpa [hτ1, ρ, st] using hψτ 1 c t)

/-- A middle point of a drawn coupon of size one, pushed off, lies over its strand. -/
theorem drawnCoupon_push {n : ℕ} (w : List (Fin (n - 1) × Bool)) (k : Fin n) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) (z : ℝ) :
    drawnCoupon n k 1 (1 / 2, τ, z) = drawnStrand w k (Real.pi / 4 * (1 - 2 * τ)) +
      (z / 8) • EuclideanSpace.single 2 1 := by
  rw [drawnStrand_of_abs_le w k (by
    have := Real.pi_pos
    rw [abs_le]
    exact ⟨by nlinarith [hτ.2], by nlinarith [hτ.1]⟩), drawnCoupon_eq_cyl]
  rw [show ((n : ℝ) - (k : ℕ) + 3 / 8 - (((1 : ℕ) : ℝ) - 1 / 4) * (1 / 2)) = (n : ℝ) - (k : ℕ) by
    push_cast; ring]
  ext i
  fin_cases i <;> simp [cyl]

/-- A middle point of a drawn arc, pushed off, lies over its strand. -/
theorem drawnArc_push {n : ℕ} (w : List (Fin (n - 1) × Bool)) (k : Fin n) (r : ℕ) (τ z : ℝ) :
    drawnArc w k r (1 / 2, τ, z) = drawnStrand w k (drawnAngle r (1 - τ)) +
      (z / 8) • EuclideanSpace.single 2 1 := by
  simp only [drawnArc, drawnStrand, spacePoint]
  ext i
  fin_cases i <;> simp [cyl, pagePos]; ring

/-- A point of a drawn strand is on the drawn loop of its slot. -/
theorem drawnStrand_eq_drawnLoop {n : ℕ} (w : List (Fin (n - 1) × Bool)) (k : Fin n) (θ : ℝ) :
    drawnStrand w k θ = drawnLoop w k (θ / minimalPeriod (strandPerm w) k) := by
  rw [drawnLoop_eq_drawnStrand, mul_div_cancel₀ _ (Nat.cast_ne_zero.2
    (ClosedBraid.minimalPeriod_pos (strandPerm w) k).ne')]

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}
  {L : GraphLift P} {B : LoopBands L}

/-- The link of the drawn bands of a redrawing. -/
abbrev Redrawing.link (R : Redrawing B) :
    Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) L.components :=
  drawnLink R.word R.componentSlot R.componentSlot_unique

/-- The component of the word through the slot of a band. -/
abbrev Redrawing.cycle (R : Redrawing B) (c : Fin L.components) :
    ReshetikhinTuraev.Component R.word :=
  ReshetikhinTuraev.Component.mk R.word (R.componentSlot c)

/-- **The drawn link with the tube and the surgery map of the lift.** -/
theorem exists_settled (R : Redrawing B) :
    ∃ (T : Knot.Tube R.link.toSphere)
      (σ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → P.bare.W)
      (Φ : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1
        P.bare.orientation.toOrientation σ ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
        (fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => Φ p.1 p.2) ∧
      (∀ y, Φ 0 y = y) ∧
      (∀ u, (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (Φ u)) ∧
      (∀ u c, Φ u '' range (R.link.toSphere c) = range (R.link.toSphere c)) ∧
      (∀ c, ∀ᶠ q in 𝓝ˢ box, ∀ u,
        Φ u (R.map (Knot.stereoInv (L.coupon c q))) = R.map (Knot.stereoInv (L.coupon c q))) ∧
      (∀ a, ∀ᶠ q in 𝓝ˢ box, ∀ u,
        Φ u (R.map (Knot.stereoInv (L.arc a q))) = R.map (Knot.stereoInv (L.arc a q))) ∧
      (∀ y, σ (Φ 1 (R.map y)) = L.surgery y) ∧
      (∀ c t, Φ 1 (R.map (Knot.stereoInv (L.link c t))) = R.link.toSphere c t) ∧
      (∀ c, (T.corePair c).sphereLinkingNumber 0 1 =
        ReshetikhinTuraev.linkingMatrix R.word (R.cycle c) (R.cycle c)) ∧
      ∀ c, (T.corePair c).sphereLinkingNumber 0 1 =
        (L.tube.corePair c).sphereLinkingNumber 0 1 := by
  classical
  set p := fun c => minimalPeriod (strandPerm R.word) (R.componentSlot c) with hp
  have hp0 : ∀ c, (0 : ℝ) < p c := fun c => by
    exact_mod_cast ClosedBraid.minimalPeriod_pos _ _
  -- a band point, moved, pushed off its loop
  have hband : ∀ c, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1,
      (∃ s, R.map (Knot.stereoInv (B.coupon c (1 / 2, τ, z))) =
        Knot.stereoInv (R.link c s + (z / 8) • EuclideanSpace.single 2 1) ∧
        R.map (Knot.stereoInv (B.coupon c (1 / 2, τ, 0))) = Knot.stereoInv (R.link c s)) ∧
      ∃ s, R.map (Knot.stereoInv (B.arc c (1 / 2, τ, z))) =
        Knot.stereoInv (R.link c s + (z / 8) • EuclideanSpace.single 2 1) ∧
        R.map (Knot.stereoInv (B.arc c (1 / 2, τ, 0))) = Knot.stereoInv (R.link c s) :=
    fun c τ hτ z hz => by
    have h0 : ((1 / 2, τ, 0) : ℝ × ℝ × ℝ) ∈ box :=
      ⟨⟨by norm_num, by norm_num⟩, hτ, by norm_num, by norm_num⟩
    have hzb : ((1 / 2, τ, z) : ℝ × ℝ × ℝ) ∈ box := ⟨⟨by norm_num, by norm_num⟩, hτ, hz⟩
    refine ⟨⟨Real.pi / 4 * (1 - 2 * τ) / (minimalPeriod (strandPerm R.word) (R.componentSlot c)),
      ?_, ?_⟩, ⟨drawnAngle (minimalPeriod (strandPerm R.word) (R.componentSlot c)) (1 - τ) /
        (minimalPeriod (strandPerm R.word) (R.componentSlot c)), ?_, ?_⟩⟩
    · rw [R.bandCoupon_eq c _ hzb, drawnCoupon_push R.word _ hτ, drawnStrand_eq_drawnLoop]
      rfl
    · rw [R.bandCoupon_eq c _ h0, drawnCoupon_push R.word _ hτ, drawnStrand_eq_drawnLoop,
        zero_div, zero_smul, add_zero]
      rfl
    · rw [R.bandArc_eq c _ hzb, drawnArc_push, drawnStrand_eq_drawnLoop]
      rfl
    · rw [R.bandArc_eq c _ h0, drawnArc_push, drawnStrand_eq_drawnLoop, zero_div, zero_smul,
        add_zero]
      rfl
  have hz0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hon : ∀ c t, ∃ s, R.map (Knot.stereoInv (L.link c t)) = Knot.stereoInv (R.link c s) :=
    fun c t => by
    obtain ⟨τ, hτ, e | e⟩ := B.link_subset c t <;> rw [e]
    · exact (hband c τ hτ 0 hz0).1.imp fun _ h => h.2
    · exact (hband c τ hτ 0 hz0).2.imp fun _ h => h.2
  -- the moved link in space
  obtain ⟨M, -, hM⟩ := Knot.Link.exists_toSphere_eq (L.link.toSphere.mapDiffeo R.map) fun c t => by
    obtain ⟨s, hs⟩ := hon c t
    show R.map (Knot.stereoInv (L.link c t)) ≠ _
    rw [hs]
    exact Knot.stereoInv_ne_spherePole _
  have hMs : ∀ c t, Knot.stereoInv (M c t) = R.map (Knot.stereoInv (L.link c t)) := fun c t => by
    obtain ⟨s, hs⟩ := hon c t
    rw [hM]
    show Knot.stereoInv (Knot.stereoProj (R.map (Knot.stereoInv (L.link c t)))) = _
    rw [hs, Knot.stereoProj_stereoInv]
  have hrange : ∀ c, range (M c) ⊆ range (R.link c) := fun c => by
    rintro _ ⟨t, rfl⟩
    obtain ⟨s, hs⟩ := hon c t
    exact ⟨s, (Knot.stereoInv_injective ((hMs c t).trans hs)).symm⟩
  have horient : ∀ c, ∃ s t, M c s = R.link c t ∧
      ∃ l : ℝ, 0 < l ∧ deriv (M c) s = l • deriv (R.link c) t := fun c => by
    obtain ⟨t, τ, hτ, hval, l, hl, hd⟩ := B.forward c
    set F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun y => Knot.stereoProj (R.map (Knot.stereoInv y)) with hF
    have hFM : M c = F ∘ L.link c := funext fun s => hM c s
    have hne : R.map (Knot.stereoInv (L.link c t)) ≠ Knot.spherePole := by
      obtain ⟨s, hs⟩ := hon c t
      rw [hs]
      exact Knot.stereoInv_ne_spherePole _
    have hFd : DifferentiableAt ℝ F (L.link c t) :=
      (contMDiffAt_iff_contDiffAt.1
        (ContMDiffAt.comp (f := fun y => R.map (Knot.stereoInv y)) (L.link c t)
          (Knot.contMDiffOn_stereoProj_coe.contMDiffAt (isOpen_compl_singleton.mem_nhds hne))
          ((R.map.contMDiff.comp Knot.contMDiff_stereoInv).contMDiffAt))).differentiableAt
        (by simp)
    have hev : (fun u => F (B.arc c (1 / 2, u, 0))) =ᶠ[𝓝 τ]
        fun u => drawnStrand R.word (R.componentSlot c) (drawnAngle (p c) (1 - u)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hτ] with u hu
      have hu' : ((1 / 2, u, 0) : ℝ × ℝ × ℝ) ∈ box :=
        ⟨⟨by norm_num, by norm_num⟩, Ioo_subset_Icc_self hu, by norm_num, by norm_num⟩
      show Knot.stereoProj (R.map _) = _
      rw [R.bandArc_eq c _ hu', Knot.stereoProj_stereoInv, drawnArc_mid]
    have hA : DifferentiableAt ℝ (fun u => B.arc c (1 / 2, u, 0)) τ := by
      obtain ⟨U, hU, hbox, hs, -, -⟩ := B.isSpaceBox_arc c
      exact ((hs.contDiffAt (hU.mem_nhds (hbox ⟨⟨by norm_num, by norm_num⟩, Ioo_subset_Icc_self hτ,
        by norm_num, by norm_num⟩))).differentiableAt (by simp)).comp τ (by fun_prop)
    set θ := drawnAngle (p c) (1 - τ)
    have h₁ : HasDerivAt (fun u => F (B.arc c (1 / 2, u, 0)))
        (fderiv ℝ F (L.link c t) (deriv (fun u => B.arc c (1 / 2, u, 0)) τ)) τ := by
      rw [hval]
      have hFd' : DifferentiableAt ℝ F (B.arc c (1 / 2, τ, 0)) := by
        rw [← hval]
        exact hFd
      exact hFd'.hasFDerivAt.comp_hasDerivAt τ hA.hasDerivAt
    have hS : HasDerivAt
        (fun u => drawnStrand R.word (R.componentSlot c) (drawnAngle (p c) (1 - u)))
        ((deriv (drawnAngle (p c)) (1 - τ) * -1) •
          deriv (drawnStrand R.word (R.componentSlot c)) θ) τ :=
      HasDerivAt.scomp (g₁ := drawnStrand R.word (R.componentSlot c))
        (h := fun u => drawnAngle (p c) (1 - u)) τ
        ((contDiff_drawnStrand R.word (R.componentSlot c)).differentiable (by simp) θ).hasDerivAt
        (HasDerivAt.comp (h₂ := drawnAngle (p c)) (h := fun u => 1 - u) τ
          ((Exact.contDiff_drawnAngle (p c)).differentiable (by simp) (1 - τ)).hasDerivAt
          ((hasDerivAt_id' τ).const_sub 1))
    have h₂ := h₁.unique (hS.congr_of_eventuallyEq hev)
    have h₃ : deriv (M c) t = fderiv ℝ F (L.link c t) (deriv (L.link c) t) := by
      rw [hFM]
      exact (hFd.hasFDerivAt.comp_hasDerivAt t
        (((L.link.contDiff c).differentiable (by simp)) t).hasDerivAt).deriv
    refine ⟨t, θ / p c, ?_, l * deriv (drawnAngle (p c)) (1 - τ) / p c,
      div_pos (mul_pos hl (Exact.deriv_drawnAngle_pos
        (ClosedBraid.minimalPeriod_pos _ _) _)) (hp0 c), ?_⟩
    · rw [hFM, Function.comp_apply, hval]
      exact hev.self_of_nhds.trans (drawnStrand_eq_drawnLoop _ _ _)
    · have hloop : HasDerivAt (R.link c) ((p c : ℝ) •
          deriv (drawnStrand R.word (R.componentSlot c)) θ) (θ / p c) := by
        have h := ((contDiff_drawnStrand R.word (R.componentSlot c)).differentiable (by simp)
          ((p c : ℝ) * (θ / p c))).hasDerivAt.scomp (θ / p c)
          ((hasDerivAt_id (θ / p c)).const_mul (p c : ℝ))
        rw [mul_div_cancel₀ _ (hp0 c).ne', mul_one] at h
        exact h
      rw [h₃, hd, map_smul, h₂, hloop.deriv, smul_smul, smul_smul]
      congr 1
      field_simp [(hp0 c).ne']
  choose φ₀ hφs hφd hφp hφM using fun c => Knot.Link.exists_reparam_of_range_subset
    (R.link.contDiff c) (R.link.periodic c) (R.link.deriv_ne_zero c)
    (fun _ _ h => (R.link.injective h).2) (M.contDiff c) (M.periodic c) (M.deriv_ne_zero c)
    (fun _ _ h => (M.injective h).2) (hrange c) (horient c)
  -- the drawn graph, a little thickened
  have hbox : IsCompact box := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hthick : ∀ {p : ℝ × ℝ × ℝ → Prop}, (∀ᶠ q in 𝓝ˢ box, p q) →
      ∃ Q, IsCompact Q ∧ box ⊆ interior Q ∧ ∀ q ∈ Q, p q := fun {p} h => by
    obtain ⟨U, hU, hbU, hUp⟩ := mem_nhdsSet_iff_exists.1 h
    obtain ⟨Q, hQ, hbQ, hQU⟩ := exists_compact_between hbox hU hbU
    exact ⟨Q, hQ, hbQ, fun q hq => hUp (hQU hq)⟩
  choose Qc hQc hbQc hQcp using fun c => hthick ((R.coupon_eq c).and (L.coupon_eq c))
  have hArc : ∀ a, ∀ᶠ q in 𝓝ˢ box, R.map (Knot.stereoInv (L.arc a q)) =
      Knot.stereoInv (R.arc a q) ∧ (∀ i t, L.link i t ≠ L.arc a q) ∧
        ContinuousAt (R.arc a) q := fun a => by
    obtain ⟨U, hU, hbU, hs, -, -⟩ := R.isSpaceBox_arc a
    filter_upwards [R.arc_eq a, L.arc_eq a, hU.mem_nhdsSet.2 hbU] with q h h' hq
    exact ⟨h, h'.1, (hs.continuousOn.continuousAt (hU.mem_nhds hq))⟩
  choose Qa hQa hbQa hQap using fun a => hthick (hArc a)
  set K : Set (EuclideanSpace ℝ (Fin 3)) :=
    (⋃ c, drawnCoupon R.slots (R.first + P.portStart c) (P.graph.size c) '' Qc c) ∪
      ⋃ a, R.arc a '' Qa a
  have hK : IsCompact K := (isCompact_iUnion fun c => (hQc c).image (by
      unfold drawnCoupon spacePoint cyl pagePos; fun_prop)).union
    (isCompact_iUnion fun a => (hQa a).image_of_continuousOn
      fun q hq => (hQap a q hq).2.2.continuousWithinAt)
  have hoff : ∀ c t, R.link c t ∉ K := fun c s hs => by
    obtain ⟨t, rfl⟩ := Circle.surjective_of_add_int_mul_two_pi (hφs c).continuous
      (Knot.Link.add_int_mul_two_pi_of_add_two_pi (hφp c)) s
    rw [← hφM] at hs
    rcases hs with hs | hs <;> obtain ⟨d, q, hq, e⟩ := mem_iUnion.1 hs <;>
      have e' := congrArg Knot.stereoInv e
    · rw [← (hQcp d q hq).1, hMs] at e'
      exact (hQcp d q hq).2.1 c t (Knot.stereoInv_injective (R.map.injective e')).symm
    · rw [← (hQap d q hq).1, hMs] at e'
      exact (hQap d q hq).2.1 c t (Knot.stereoInv_injective (R.map.injective e')).symm
  obtain ⟨Φ, hΦs, hΦ0, hΦo, hΦK, hΦR, hΦ1⟩ :=
    exists_sphereIsotopy_reparam R.link hK hoff hφs hφd hφp
  have hΦlink : ∀ c t, Φ 1 (R.map (Knot.stereoInv (L.link c t))) = R.link.toSphere c t :=
    fun c t => by
    rw [← hMs, hφM]
    exact hΦ1 c t
  let Ω := R.map.trans (Φ 1)
  have hΩ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Ω := fun y =>
    (hΦo 1 _).comp (R.map_preserves y) ((Φ 1).mdifferentiable (by simp) _)
      (R.map.mdifferentiable (by simp) _)
  let T : Knot.Tube R.link.toSphere := (L.tube.mapDiffeo Ω).copy _ fun c t => (hΦlink c t).symm
  have hT : ∀ c, (T.corePair c).sphereLinkingNumber 0 1 =
      (L.tube.corePair c).sphereLinkingNumber 0 1 := fun c => by
    rw [show T.corePair c = (L.tube.corePair c).mapDiffeo Ω from Knot.Link.ext fun j t => rfl,
      Knot.Link.sphereLinkingNumber_mapDiffeo _ Ω hΩ]
  refine ⟨T, L.surgery ∘ Ω.symm, Φ, DefectTQFT.SurgeryHQFT.OpenBook.isSurgeryMap_comp_symm
    L.isSurgeryMap Ω hΩ.diffeomorph_symm hΩ T fun _ _ => rfl, hΦs, hΦ0, hΦo, hΦR,
    fun c => ?_, fun a => ?_,
    fun y => congrArg L.surgery (Ω.symm_apply_apply y), hΦlink, fun c => ?_, hT⟩
  · filter_upwards [subset_interior_iff_mem_nhdsSet.1 (hbQc c)] with q hq u
    rw [(hQcp c q hq).1]
    exact hΦK u _ (Or.inl (mem_iUnion.2 ⟨c, mem_image_of_mem _ hq⟩))
  · filter_upwards [subset_interior_iff_mem_nhdsSet.1 (hbQa a)] with q hq u
    rw [(hQap a q hq).1]
    exact hΦK u _ (Or.inr (mem_iUnion.2 ⟨a, mem_image_of_mem _ hq⟩))
  -- the framing
  obtain ⟨ε₀, hε₀, hB⟩ := B.framing c
  obtain ⟨ε₁, hε₁, hdraw⟩ := exists_linkingIntegral_drawn_pushoff R.componentSlot_unique
    (L := R.link) (fun _ _ => rfl) c
  set ε := min ε₀ (min 1 (8 * ε₁)) with hεdef
  have hε : 0 < ε := lt_min hε₀ (lt_min one_pos (by positivity))
  have hεz : ε ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, (min_le_right _ _).trans (min_le_left _ _)⟩
  obtain ⟨N, hN0, hN, hNlk⟩ := hB ε hε (min_le_left _ _)
  set e₂ : EuclideanSpace ℝ (Fin 3) := (ε / 8) • EuclideanSpace.single 2 1
  have hval : ∀ t, R.map (Knot.stereoInv (N 0 t)) = Knot.stereoInv (R.link c (φ₀ c t)) ∧
      R.map (Knot.stereoInv (N 1 t)) = Knot.stereoInv (R.link c (φ₀ c t) + e₂) := fun t => by
    have h0 : R.map (Knot.stereoInv (N 0 t)) = Knot.stereoInv (R.link c (φ₀ c t)) := by
      rw [hN0, ← hMs, hφM]
    refine ⟨h0, ?_⟩
    have key : ∀ {q q' : EuclideanSpace ℝ (Fin 3)}, N 0 t = q → N 1 t = q' →
        (∃ s, R.map (Knot.stereoInv q') = Knot.stereoInv (R.link c s + e₂) ∧
          R.map (Knot.stereoInv q) = Knot.stereoInv (R.link c s)) →
        R.map (Knot.stereoInv (N 1 t)) = Knot.stereoInv (R.link c (φ₀ c t) + e₂) := by
      rintro q q' rfl rfl ⟨s, hs', hs⟩
      rw [hs', Knot.stereoInv_injective (hs.symm.trans h0)]
    obtain ⟨τ, hτ, ⟨e0, e1⟩ | ⟨e0, e1⟩⟩ := hN t
    · exact key e0 e1 (hband c τ hτ ε hεz).1
    · exact key e0 e1 (hband c τ hτ ε hεz).2
  obtain ⟨N', hN'S, hN'⟩ := Knot.Link.exists_toSphere_eq (N.toSphere.mapDiffeo R.map) fun j t => by
    fin_cases j
    · exact ne_of_eq_of_ne (hval t).1 (Knot.stereoInv_ne_spherePole _)
    · exact ne_of_eq_of_ne (hval t).2 (Knot.stereoInv_ne_spherePole _)
  have hN'0 : ∀ t, N' 0 t = R.link c (φ₀ c t) := fun t => by
    rw [hN']
    exact (congrArg (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      Knot.stereoProj (y : EuclideanSpace ℝ (Fin 4))) (hval t).1).trans
      (Knot.stereoProj_stereoInv _)
  have hN'1 : ∀ t, N' 1 t = R.link c (φ₀ c t) + e₂ := fun t => by
    rw [hN']
    exact (congrArg (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      Knot.stereoProj (y : EuclideanSpace ℝ (Fin 4))) (hval t).2).trans
      (Knot.stereoProj_stereoInv _)
  have hsurj : Surjective (φ₀ c) := Circle.surjective_of_add_int_mul_two_pi (hφs c).continuous
    (Knot.Link.add_int_mul_two_pi_of_add_two_pi (hφp c))
  rw [hT, hNlk, ← Knot.Link.sphereLinkingNumber_toSphere N,
    ← Knot.Link.sphereLinkingNumber_mapDiffeo _ R.map R.map_preserves, ← hN'S,
    Knot.Link.sphereLinkingNumber_toSphere]
  refine Knot.Link.linkingNumber_eq_of_linkingIntegral_eq _ (by decide) ?_
  rw [show N' 0 = fun t => R.link c (φ₀ c t) from funext hN'0,
    show N' 1 = fun t => R.link c (φ₀ c t) + e₂ from funext hN'1,
    ← comp_def (R.link c), ← comp_def (fun t => R.link c t + e₂),
    linkingIntegral_common_param (β := fun t => R.link c t + e₂)
      ((R.link.contDiff c).of_le (WithTop.coe_le_coe.2 le_top))
      (((R.link.contDiff c).add contDiff_const).of_le (WithTop.coe_le_coe.2 le_top))
      (R.link.periodic c) (fun t => by simp only [R.link.periodic c t])
      (fun s s' e => by
        obtain ⟨t, rfl⟩ := hsurj s
        obtain ⟨t', rfl⟩ := hsurj s'
        rw [← hN'0, ← hN'1] at e
        exact absurd (N'.injective e).1 (by decide))
      ((hφs c).of_le (WithTop.coe_le_coe.2 le_top)) (hφp c)]
  refine hdraw (ε / 8) (by positivity) ?_
  have : ε ≤ 8 * ε₁ := (min_le_right _ _).trans (min_le_right _ _)
  linarith

/-- **The linking matrix of a redrawing** has the framings and the linking numbers of the link
of the lift. -/
theorem linkingMatrix_redrawing (R : Redrawing B) (a b : Fin L.components) :
    ReshetikhinTuraev.linkingMatrix R.word (R.cycle a) (R.cycle b) =
      if a = b then (L.tube.corePair a).sphereLinkingNumber 0 1 else L.link.linkingNumber a b := by
  obtain ⟨T, σ, Φ, -, -, -, hΦo, -, -, -, -, hlink, hfr, hfr'⟩ := exists_settled R
  split_ifs with h
  · subst h
    rw [← hfr, hfr']
  · let Ω := R.map.trans (Φ 1)
    have hΩ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Ω := fun y =>
      (hΦo 1 _).comp (R.map_preserves y) ((Φ 1).mdifferentiable (by simp) _)
        (R.map.mdifferentiable (by simp) _)
    rw [← linkingNumber_of_drawn (L := R.link) R.componentSlot_unique (fun _ _ => rfl) h,
      ← Knot.Link.sphereLinkingNumber_toSphere,
      show R.link.toSphere = L.link.toSphere.mapDiffeo Ω from
        Knot.Link.ext fun c t => (hlink c t).symm,
      Knot.Link.sphereLinkingNumber_mapDiffeo _ Ω hΩ, Knot.Link.sphereLinkingNumber_toSphere]

end ShortProofs.SurgeryHQFT

end
