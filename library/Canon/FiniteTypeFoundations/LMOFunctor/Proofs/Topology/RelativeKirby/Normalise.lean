/-
Configurations pushed off the wall and the cylinder of a twist.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.Anchor
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.Escape
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.Support
import Canon.Other.Proofs.Lemmas.Analysis.CountableAvoidance
import Canon.Other.Proofs.Lemmas.Knot.HopfPair
import Canon.Other.Proofs.Lemmas.Manifold.Link.DiscTheorem
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.WallPush
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryExamples

/-!
# Configurations in good position about a twist

By diffeomorphisms of compact support off the surgery link a configuration is brought into good
position: the exterior of the box is placed outside the cylinder of the twist and the tangle off
its wall.  The normal forms do not change.

## Main results

* `FiniteTypeFoundations.RelativeKirby.IsConfiguration.exists_off_circle`
* `FiniteTypeFoundations.RelativeKirby.IsConfiguration.exists_off_wall`
-/

open Set Filter Topology Function Metric Module
open Canon (SphereThree SpatialFramedLink toSphereThree twistWall twistCylinder
  horizontalUnitCircle)
open scoped Manifold ContDiff NNReal

noncomputable section

namespace FiniteTypeFoundations.RelativeKirby

/-- Three-space. -/
private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The exterior of the box of side `w` and height `h` as placed in space by `A`. -/
def placedExterior (w h : ℝ) (A : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree) : Set E :=
  {x | toSphereThree x ∈ A '' boxExterior w h}

variable {a m : ℕ} {P : FramedTangleB a m} {L : SpatialFramedLink}
  {ψ : SphereThree → SphereThree} {G A : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree}
  {u : ℝ × ℝ × ℝ → E}

/-- A motion from the identity gives a diffeomorphism with the same support. -/
theorem exists_diffeomorph_apply_eq {Ω : Set E} (hΩ : IsOpen Ω) (hc : IsPreconnected Ω) {x y : E}
    (hx : x ∈ Ω) (hy : y ∈ Ω) :
    ∃ (D : E ≃ₘ⟮𝓡 3, 𝓡 3⟯ E) (K : Set E), IsCompact K ∧ K ⊆ Ω ∧ (∀ z ∉ K, D z = z) ∧ D x = y := by
  obtain ⟨T, ⟨K, hKΩ, hK, hT⟩, hTx⟩ := Canon.exists_motion_apply_eq (J := 𝓡 3) hΩ hc
    (fun z _ => BoundarylessManifold.isInteriorPoint) hx hy
  exact ⟨{ toFun := T.toFun 1, invFun := T.invFun 1, left_inv := T.left_inv 1,
           right_inv := T.right_inv 1, contMDiff_toFun := T.contMDiff_toFun_apply 1,
           contMDiff_invFun := T.contMDiff_invFun_apply 1 }, K, hK, hKΩ, hT 1, hTx⟩

/-- **A compact star is carried into a ball about a point of a connected open set through its
centre.** -/
theorem exists_diffeomorph_contract (a₁ : E ≃ₘ⟮𝓡 3, 𝓡 3⟯ E) {S U Ω : Set E} (hS : IsCompact S)
    (hstar : ∀ x ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, t • x ∈ S) (hU : IsOpen U) (hSU : a₁ '' S ⊆ U)
    (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) (hΩU : Ω ⊆ U) (h0 : a₁ 0 ∈ Ω) {q : E} (hq : q ∈ Ω)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (h : E ≃ₘ⟮𝓡 3, 𝓡 3⟯ E) (C : Set E), IsCompact C ∧ C ⊆ U ∧ (∀ x ∉ C, h x = x) ∧
      h '' (a₁ '' S) ⊆ ball q δ := by
  obtain ⟨D, K, hK, hKΩ, hD, hDq⟩ := exists_diffeomorph_apply_eq hΩ hΩc h0 hq
  obtain ⟨η, hη, hsmall⟩ := Metric.mem_nhds_iff.1
    ((D.contMDiff.continuous.comp a₁.contMDiff.continuous).continuousAt.preimage_mem_nhds
      (show ball q δ ∈ 𝓝 ((D ∘ a₁) 0) by rw [comp_apply, hDq]; exact ball_mem_nhds q hδ))
  obtain ⟨s, C, hC, hCU, hfix, hs⟩ := exists_diffeomorph_shrink hS
    (hU.preimage a₁.contMDiff.continuous) (image_subset_iff.1 hSU) hstar hη
  refine ⟨(a₁.symm.trans (s.trans a₁)).trans D, a₁ '' C ∪ K,
    (hC.image a₁.contMDiff.continuous).union hK,
    union_subset (image_subset_iff.2 hCU) (hKΩ.trans hΩU), fun x hx => ?_, ?_⟩
  · rw [mem_union, not_or] at hx
    show D (a₁ (s (a₁.symm x))) = x
    rw [hfix _ fun hm => hx.1 ⟨_, hm, a₁.apply_symm_apply x⟩, a₁.apply_symm_apply, hD x hx.2]
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    show D (a₁ (s (a₁.symm (a₁ x)))) ∈ ball q δ
    rw [a₁.symm_apply_apply]
    exact hsmall (hs hx)

namespace IsConfiguration

/-- The placed exterior and the placed tangle are compact and off the link. -/
theorem isCompact_placed (hc : IsConfiguration P L ψ G A u) :
    IsCompact (placedExterior P.width P.height A) ∧ IsCompact (u '' P.carrier) ∧
      Disjoint (placedExterior P.width P.height A ∪ u '' P.carrier) L.toLink.image := by
  obtain ⟨a₀, S, hS, -, e⟩ := exists_anchor A hc.exterior_finite
  refine ⟨by rw [placedExterior, ← e]; exact hS.image a₀.contMDiff.continuous,
    (TangleB.isCompact_carrier P.toTangleB).image_of_continuousOn fun p hp =>
      (hc.passive.self_of_nhdsSet p hp).1.continuousAt.continuousWithinAt,
    disjoint_left.2 fun x hx hL => ?_⟩
  rcases hx with ⟨q, hq, e⟩ | ⟨p, hp, rfl⟩
  · exact (hc.exterior.self_of_nhdsSet q hq).1 (e ▸ mem_image_of_mem _ hL)
  · exact (hc.passive.self_of_nhdsSet p hp).2.1 hL

/-- The exterior placed by a moved configuration is the moved exterior. -/
theorem placedExterior_moved (hc : IsConfiguration P L ψ G A u)
    {A' : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} {h : E → E}
    (hA : ∀ q x, A q = toSphereThree x → A' q = toSphereThree (h x)) :
    placedExterior P.width P.height A' = h '' placedExterior P.width P.height A := by
  ext y
  refine ⟨fun ⟨q, hq, e⟩ => ?_, fun ⟨x, ⟨q, hq, e⟩, e'⟩ => ?_⟩
  · obtain ⟨x, hx⟩ : ∃ x, toSphereThree x = A q :=
      ⟨_, Canon.toSphereThree_ofSphereThree (hc.exterior_finite q hq)⟩
    exact ⟨x, ⟨q, hq, hx.symm⟩,
      Canon.toSphereThree_injective ((hA q x hx.symm).symm.trans e)⟩
  · exact ⟨q, hq, (hA q x e).trans (congrArg toSphereThree e')⟩

variable (g : L.IsGluedBy (Canon.ManifoldOrientation.sphere 3) ψ)
include g

/-- **A configuration moved off the horizontal circle**, when the link misses it. -/
theorem exists_off_circle (hc : IsConfiguration P L ψ G A u)
    (hLC : Disjoint horizontalUnitCircle L.toLink.image) :
    ∃ (G' A' : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree) (u' : ℝ × ℝ × ℝ → E),
      IsConfiguration P L ψ G' A' u' ∧
      Disjoint (placedExterior P.width P.height A' ∪ u' '' P.carrier) horizontalUnitCircle ∧
      ∀ S, IsNormalForm P L A u S → IsNormalForm P L A' u' S := by
  obtain ⟨a₀, S, hS, hstar, ea⟩ := exists_anchor A hc.exterior_finite
  have hL := L.toLink.isCompact_image
  have hU : IsOpen L.toLink.imageᶜ := hL.isClosed.isOpen_compl
  have hcircle : IsCompact horizontalUnitCircle := by
    have e : horizontalUnitCircle = range Canon.HopfPair.horizontalCircle :=
      Canon.SurgeryExamples.range_horizontalCircle.symm
    rw [e]
    exact Canon.HopfPair.periodic_horizontalCircle.compact_of_continuous one_ne_zero
      Canon.HopfPair.contDiff_horizontalCircle.continuous
  have hCc := hcircle.isClosed
  -- first the exterior
  have hSU : a₀ '' S ⊆ L.toLink.imageᶜ := fun x hx hxL =>
    disjoint_left.1 hc.isCompact_placed.2.2 (.inl (ea.subset hx)) hxL
  obtain ⟨r, hr, hrU⟩ : ∃ r > 0, ball (a₀ 0) r ⊆ L.toLink.imageᶜ := by
    rcases S.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · exfalso
      obtain ⟨x, hx⟩ : ∃ x, toSphereThree x = A SphereThree.northPole :=
        ⟨_, Canon.toSphereThree_ofSphereThree
          (hc.exterior_finite _ (isCompact_boxExterior P.width P.height).2)⟩
      obtain ⟨y, hy, -⟩ := ea.symm.subset
        (show toSphereThree x ∈ A '' boxExterior P.width P.height from
          ⟨_, (isCompact_boxExterior P.width P.height).2, hx.symm⟩)
      exact absurd hy (h ▸ notMem_empty y)
    · exact Metric.isOpen_iff.1 hU _ (hSU ⟨_, hstar x hx 0 (left_mem_Icc.2 zero_le_one),
        by rw [zero_smul]⟩)
  obtain ⟨q, hq, hqC⟩ : ∃ q ∈ ball (a₀ 0) r, q ∉ horizontalUnitCircle := by
    by_cases h0 : a₀ 0 ∈ horizontalUnitCircle
    · refine ⟨a₀ 0 + EuclideanSpace.single 2 (r / 2), ?_, fun hm => ?_⟩
      · rw [mem_ball, dist_self_add_left, EuclideanSpace.norm_single, Real.norm_of_nonneg (by positivity)]
        exact half_lt_self hr
      · have h2 := hm.2
        simp [h0.2] at h2
        exact hr.ne' (by linarith)
    · exact ⟨_, mem_ball_self hr, h0⟩
  obtain ⟨δ, hδ, hδC⟩ := Metric.isOpen_iff.1 hCc.isOpen_compl q hqC
  obtain ⟨h₁, C₁, hC₁, hC₁U, hfix₁, hh₁⟩ := exists_diffeomorph_contract a₀ hS hstar hU hSU
    isOpen_ball (convex_ball _ _).isPreconnected hrU (mem_ball_self hr) hq hδ
  obtain ⟨G₁, A₁, hc₁, hA₁, hN₁⟩ := hc.exists_moved g h₁ hC₁
    (disjoint_left.2 fun x hx hxL => hC₁U hx hxL) hfix₁
  have hext : Disjoint (placedExterior P.width P.height A₁) horizontalUnitCircle := by
    rw [hc.placedExterior_moved hA₁, placedExterior, ← ea]
    exact disjoint_left.2 fun y hy hy' => hδC (hh₁ hy) hy'
  -- then the tangle by a short translation
  obtain ⟨Φ, hΦ, hΦe⟩ := exists_contDiff_eventuallyEq (TangleB.isCompact_carrier P.toTangleB)
    (f := h₁ ∘ u) (hc₁.passive.mono fun p hp => hp.1)
  obtain ⟨β', hβ', hX, hLd⟩ : ∃ β' > 0,
      Disjoint (cthickening β' horizontalUnitCircle) (placedExterior P.width P.height A₁) ∧
      Disjoint (cthickening β' horizontalUnitCircle) L.toLink.image := by
    obtain ⟨c, hc', hsub⟩ := hcircle.exists_cthickening_subset_open
      (hc₁.isCompact_placed.1.isClosed.union hL.isClosed).isOpen_compl fun x hx hm => hm.elim
        (fun h => disjoint_left.1 hext h hx) fun h => disjoint_left.1 hLC hx h
    exact ⟨c, hc', disjoint_left.2 fun x hx h => hsub hx (.inl h),
      disjoint_left.2 fun x hx h => hsub hx (.inr h)⟩
  obtain ⟨C, hC, hTC, hCU⟩ := exists_compact_between
    (hcircle.cthickening (r := β')) hU fun x hx hxL => disjoint_left.1 hLd hx hxL
  obtain ⟨β, hb0, hb1, hb⟩ := exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, E) (n := (⊤ : ℕ∞))
    (isOpen_interior (s := C)).isClosed_compl (hcircle.cthickening (r := β')).isClosed
    (disjoint_left.2 fun x hx hx' => hx (hTC hx'))
  have hout : ∀ x ∉ C, β x = 0 := fun x hx => hb0 fun h => hx (interior_subset h)
  obtain ⟨Kl, hKl⟩ := (β.contMDiff.contDiff).lipschitzWith_of_hasCompactSupport
    (HasCompactSupport.intro hC hout) (n := (∞ : WithTop ℕ∞)) (by simp)
  let f : Fin a ⊕ Fin m → ℝ × ℝ → E := Sum.elim
    (fun i z => Canon.HopfPair.horizontalCircle z.1 - Φ (P.arc i z.2))
    (fun j z => Canon.HopfPair.horizontalCircle z.1 - Φ (P.circle j z.2))
  have hdense : Dense (⋃ i, f i '' univ)ᶜ := Canon.dense_compl_iUnion_of_dimH_lt fun i => by
    refine (Canon.dimH_image_le_of_contDiffAt fun z _ => ?_).trans_lt (by simp; norm_num)
    have h1 : ContDiff ℝ 1 fun z : ℝ × ℝ => Canon.HopfPair.horizontalCircle z.1 :=
      Canon.HopfPair.contDiff_horizontalCircle.comp contDiff_fst
    have h2 : ContDiff ℝ 1 Φ := hΦ.of_le (by simp)
    rcases i with i | j
    · exact (h1.sub (h2.comp (((P.arc_contDiff i).of_le (by simp)).comp contDiff_snd))).contDiffAt
    · exact (h1.sub (h2.comp (((P.circle_contDiff j).of_le (by simp)).comp
        contDiff_snd))).contDiffAt
  obtain ⟨v, hv, hvbad⟩ := hdense.exists_dist_lt (0 : E)
    (ε := min β' (1 / (2 * ((Kl : ℝ) + 1)))) (lt_min hβ' (by positivity))
  have hv1 : ‖v‖ < β' := by
    rw [dist_zero] at hvbad; exact hvbad.trans_le (min_le_left _ _)
  have hv2 : (Kl : ℝ) * ‖v‖ ≤ 1 / 2 := by
    rw [dist_zero] at hvbad
    have h := hvbad.le.trans (min_le_right _ _)
    calc (Kl : ℝ) * ‖v‖ ≤ (Kl + 1) * (1 / (2 * ((Kl : ℝ) + 1))) :=
          mul_le_mul (by linarith) h (norm_nonneg v) (by positivity)
      _ = 1 / 2 := by field_simp
  have hLip : LipschitzWith (1 / 2) fun x => β x • v := LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_eq_norm, ← sub_smul, norm_smul, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    have h := hKl.dist_le_mul x y
    rw [dist_eq_norm] at h
    calc ‖β x - β y‖ * ‖v‖ ≤ (Kl * dist x y) * ‖v‖ := mul_le_mul_of_nonneg_right h (norm_nonneg v)
      _ = (Kl * ‖v‖) * dist x y := by ring
      _ ≤ 1 / 2 * dist x y := mul_le_mul_of_nonneg_right hv2 dist_nonneg
  let h₂ := SmoothPerturbation.diffeomorph (fun x => β x • v) hLip
    (by rw [one_div]; exact inv_lt_one_of_one_lt₀ one_lt_two)
    (β.contMDiff.contDiff.smul contDiff_const)
  have hfix₂ : ∀ x ∉ C, h₂ x = x := fun x hx => by
    show x + β x • v = x
    rw [hout x hx, zero_smul, add_zero]
  obtain ⟨G₂, A₂, hc₂, hA₂, hN₂⟩ := hc₁.exists_moved g h₂ hC
    (disjoint_left.2 fun x hx hxL => hCU hx hxL) hfix₂
  refine ⟨G₂, A₂, _, hc₂, disjoint_left.2 fun y hy hyC => ?_, fun T hT => hN₂ T (hN₁ T hT)⟩
  have hclose : ∀ x, h₂ x ∈ horizontalUnitCircle → x ∈ cthickening β' horizontalUnitCircle :=
    fun x hx => by
    refine mem_cthickening_of_dist_le _ _ _ _ hx ?_
    show dist x (x + β x • v) ≤ β'
    rw [dist_self_add_right, norm_smul, Real.norm_of_nonneg (hb x).1]
    exact (mul_le_of_le_one_left (norm_nonneg v) (hb x).2).trans hv1.le
  rcases hy with hy | ⟨p, hp, rfl⟩
  · rw [hc₁.placedExterior_moved hA₂] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact disjoint_left.1 hX (hclose x hyC) hx
  · have hb' : β (h₁ (u p)) = 1 := hb1 (hclose _ hyC)
    have hyC' : h₁ (u p) + v ∈ horizontalUnitCircle := by
      have e : h₂ (h₁ (u p)) = h₁ (u p) + v := by
        show h₁ (u p) + β (h₁ (u p)) • v = _
        rw [hb', one_smul]
      exact e ▸ hyC
    obtain ⟨t, ht⟩ := Canon.SurgeryExamples.range_horizontalCircle.symm.subset hyC'
    have hp' : Φ p = h₁ (u p) := hΦe.self_of_nhdsSet hp
    have hkey : Canon.HopfPair.horizontalCircle t - Φ p = v := by rw [ht, hp', add_sub_cancel_left]
    refine hv ?_
    rcases hp with hp | hp <;> simp only [mem_iUnion, mem_range, mem_image] at hp
    · obtain ⟨i, s, -, rfl⟩ := hp
      exact mem_iUnion.2 ⟨.inl i, (t, s), mem_univ _, hkey⟩
    · obtain ⟨j, s, rfl⟩ := hp
      exact mem_iUnion.2 ⟨.inr j, (t, s), mem_univ _, hkey⟩

/-- **A configuration pushed off the wall, with the exterior outside the cylinder.** -/
theorem exists_off_wall (hc : IsConfiguration P L ψ G A u) {F : Set E} (hF : IsCompact F)
    (hFW : Disjoint F twistWall) (hLF : L.toLink.image ⊆ horizontalUnitCircle ∪ F)
    (hd : Disjoint (placedExterior P.width P.height A ∪ u '' P.carrier)
      (horizontalUnitCircle ∪ F)) :
    ∃ (G' A' : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree) (u' : ℝ × ℝ × ℝ → E),
      IsConfiguration P L ψ G' A' u' ∧
      Disjoint (placedExterior P.width P.height A') twistCylinder ∧
      Disjoint (u' '' P.carrier) twistWall ∧
      ∀ S, IsNormalForm P L A u S → IsNormalForm P L A' u' S := by
  obtain ⟨hKX, hKu, -⟩ := hc.isCompact_placed
  obtain ⟨φ, C₁, hC₁, hC₁d, hφ, hoff⟩ :=
    Canon.exists_ambientIsotopy_off_twistWall (hKX.union hKu) hF hFW hd
  let h₁ : E ≃ₘ⟮𝓡 3, 𝓡 3⟯ E :=
    { toFun := φ.toFun 1, invFun := φ.invFun 1, left_inv := φ.left_inv 1,
      right_inv := φ.right_inv 1, contMDiff_toFun := (φ.smooth_at 1).contMDiff,
      contMDiff_invFun := (φ.smooth_inv_at 1).contMDiff }
  obtain ⟨G₁, A₁, hc₁, hA₁, hN₁⟩ := hc.exists_moved g h₁ hC₁
    (disjoint_left.2 fun x hx hxL => disjoint_left.1 hC₁d hx (hLF hxL)) (hφ 1)
  obtain ⟨a₁, S, hS, hstar, ea⟩ := exists_anchor A₁ hc₁.exterior_finite
  have hK₁ : placedExterior P.width P.height A₁ ∪ h₁ ∘ u '' P.carrier =
      h₁ '' (placedExterior P.width P.height A ∪ u '' P.carrier) := by
    rw [image_union, hc.placedExterior_moved hA₁, image_comp]
  have hwall : IsClosed twistWall := by
    have h1 : Continuous fun p : E => p 0 ^ 2 + p 1 ^ 2 := by fun_prop
    have h2 : Continuous fun p : E => |p 2| := by fun_prop
    exact (isClosed_eq h1 continuous_const).inter (isClosed_le h2 continuous_const)
  set U := (twistWall ∪ L.toLink.image)ᶜ with hUdef
  have hU : IsOpen U := (hwall.union L.toLink.isCompact_image.isClosed).isOpen_compl
  have hSU : a₁ '' S ⊆ U := fun x hx hm => hm.elim
    (fun hw => disjoint_left.1 hoff (hK₁.subset (.inl (ea.subset hx))) hw)
    fun hl => disjoint_left.1 hc₁.isCompact_placed.2.2 (.inl (ea.subset hx)) hl
  obtain ⟨x₀, hx₀⟩ : ∃ x, toSphereThree x = A₁ SphereThree.northPole :=
    ⟨_, Canon.toSphereThree_ofSphereThree
      (hc₁.exterior_finite _ (isCompact_boxExterior P.width P.height).2)⟩
  obtain ⟨y₀, hy₀, -⟩ := ea.symm.subset
    (show toSphereThree x₀ ∈ A₁ '' boxExterior P.width P.height from
      ⟨_, (isCompact_boxExterior P.width P.height).2, hx₀.symm⟩)
  have ha0 : a₁ 0 ∈ U :=
    hSU ⟨_, hstar y₀ hy₀ 0 (left_mem_Icc.2 zero_le_one), by rw [zero_smul]⟩
  have hLr : L.toLink.image = ⋃ i, range (L.curve i) := rfl
  obtain ⟨Ω, q, hΩ, hΩc, hΩW, hΩL, h0, hq, hqC⟩ :=
    exists_isPreconnected_leaving_cylinder (γ := L.curve) (fun i => (L.smooth i).of_le (by simp))
      (hLr ▸ L.toLink.isCompact_image.isClosed) (fun h => ha0 (.inl h))
      (fun h => ha0 (.inr (hLr ▸ h)))
  obtain ⟨δ, hδ, hδC⟩ :=
    Metric.isOpen_iff.1 Canon.isCompact_twistCylinder.isClosed.isOpen_compl q hqC
  obtain ⟨h₂, C₂, hC₂, hC₂U, hfix₂, hh₂⟩ := exists_diffeomorph_contract a₁ hS hstar hU hSU hΩ hΩc
    (fun x hx hm => hm.elim (disjoint_left.1 hΩW hx) fun hl => disjoint_left.1 hΩL hx (hLr ▸ hl))
    h0 hq hδ
  obtain ⟨G₂, A₂, hc₂, hA₂, hN₂⟩ := hc₁.exists_moved g h₂ hC₂
    (disjoint_left.2 fun x hx hxL => hC₂U hx (.inr hxL)) hfix₂
  refine ⟨G₂, A₂, _, hc₂, disjoint_left.2 fun y hy hyC => ?_, disjoint_left.2 ?_,
    fun T hT => hN₂ T (hN₁ T hT)⟩
  · rw [hc₁.placedExterior_moved hA₂, placedExterior, ← ea] at hy
    exact hδC (hh₂ hy) hyC
  · rintro _ ⟨p, hp, rfl⟩ hw
    have e : h₂ (h₂ (h₁ (u p))) = h₂ (h₁ (u p)) := hfix₂ _ fun hc' => hC₂U hc' (.inl hw)
    refine disjoint_left.1 hoff (mem_image_of_mem h₁ (.inr ⟨p, hp, rfl⟩)) ?_
    exact h₂.injective e ▸ hw

end IsConfiguration

end FiniteTypeFoundations.RelativeKirby

end
