import Canon.Lemmas.Manifold.CircleProdEuler
import Canon.Lemmas.Surface.EulerType
import Canon.Lemmas.Surface.FiniteOrderSimple.SeparatingSides
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Geometry.Manifold.Sheaf.Basic
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.TotallySplit
import Mathlib.Topology.Separation.Lemmas

/-!
# Outside a band that does not separate

A band in a closed surface of genus `g` whose core does not separate.  Outside the open strip
between the heights zero and two lies a compact surface with two boundary circles, a sublevel set
of a smooth function of the height; by inclusion and exclusion for the Euler characteristic its
genus is `g - 1`.

## Main results

* `DefectTQFT.AGS.exists_isOfType_outside`
-/

open Function Set Topology Surface AlgebraicTopology
open Surface.FiniteOrderSimple (annulusMap core saturation)
open scoped Manifold ContDiff Real

noncomputable section

namespace DefectTQFT.AGS

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  {U : TopologicalSpace.Opens M}
  (Ψ : (Circle × ℝ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, ℝ), 𝓡∂ 2⟯ U)

/-- What lies outside the open strip between the heights zero and two. -/
def outsideBand : Set M :=
  (annulusMap Ψ '' (univ ×ˢ Ioo (0 : ℝ) 2))ᶜ

/-- A point of the annulus lies outside exactly when its height is not between zero and two. -/
theorem annulusMap_mem_outsideBand (p : Circle × ℝ) :
    annulusMap Ψ p ∈ outsideBand Ψ ↔ p.2 ∉ Ioo (0 : ℝ) 2 := by
  rw [outsideBand, mem_compl_iff,
    (FiniteOrderSimple.isOpenEmbedding_annulusMap Ψ).injective.mem_set_image]
  simp

variable [T2Space M]

/-- Outside a band whose core does not separate is connected. -/
theorem isConnected_outsideBand (hcon : IsPreconnected (core Ψ)ᶜ) :
    IsConnected (outsideBand Ψ) := by
  have hΦ := FiniteOrderSimple.isOpenEmbedding_annulusMap Ψ
  -- push the points above the core to height two or more
  let r : Circle × ℝ → Circle × ℝ := fun p => if p.2 ≤ 0 then p else (p.1, max p.2 2)
  let q : M → M := Function.extend (annulusMap Ψ) (annulusMap Ψ ∘ r) id
  have hq : ∀ p, q (annulusMap Ψ p) = annulusMap Ψ (r p) := fun p => hΦ.injective.extend_apply ..
  have hqo : ∀ x, x ∉ range (annulusMap Ψ) → q x = x := fun x hx =>
    Function.extend_apply' _ _ _ hx
  have hK : IsClosed (annulusMap Ψ '' (univ ×ˢ Icc (0 : ℝ) 2)) :=
    ((isCompact_univ.prod isCompact_Icc).image hΦ.continuous).isClosed
  have hcont : ContinuousOn q (core Ψ)ᶜ := fun x hx => ContinuousAt.continuousWithinAt <| by
    by_cases hxr : x ∈ range (annulusMap Ψ)
    · obtain ⟨p, rfl⟩ := hxr
      refine hΦ.continuousAt_iff.1 ?_
      have hp : p.2 ≠ 0 := fun h => hx ⟨p, h, rfl⟩
      rw [show q ∘ annulusMap Ψ = annulusMap Ψ ∘ r from funext hq]
      refine hΦ.continuous.continuousAt.comp ?_
      rcases hp.lt_or_gt with h | h
      · exact continuousAt_id.congr (Filter.eventuallyEq_of_mem
          ((isOpen_Iio.preimage continuous_snd).mem_nhds h) fun y hy => (if_pos (le_of_lt hy)).symm)
      · exact (by fun_prop : Continuous fun y : Circle × ℝ => (y.1, max y.2 2)).continuousAt.congr
          (Filter.eventuallyEq_of_mem ((isOpen_Ioi.preimage continuous_snd).mem_nhds h)
            fun y hy => (if_neg (not_le.2 hy)).symm)
    · refine continuousAt_id.congr ?_
      filter_upwards [hK.isOpen_compl.mem_nhds fun h => hxr (image_subset_range _ _ h)] with y hy
      by_cases hyr : y ∈ range (annulusMap Ψ)
      · obtain ⟨p, rfl⟩ := hyr
        rw [hq]
        refine (congrArg (annulusMap Ψ) ?_).symm
        by_cases h : p.2 ≤ 0
        · exact if_pos h
        · refine (if_neg h).trans (Prod.ext rfl (max_eq_left ?_))
          exact le_of_not_gt fun h2 => hy ⟨p, ⟨mem_univ _, (not_le.1 h).le, h2.le⟩, rfl⟩
      · exact (hqo y hyr).symm
  have hmem : q '' (core Ψ)ᶜ ⊆ outsideBand Ψ := by
    rintro _ ⟨x, -, rfl⟩
    by_cases hxr : x ∈ range (annulusMap Ψ)
    · obtain ⟨p, rfl⟩ := hxr
      rw [hq, annulusMap_mem_outsideBand]
      by_cases h : p.2 ≤ 0
      · rw [show r p = p from if_pos h]
        exact fun h' => h'.1.not_ge h
      · rw [show r p = (p.1, max p.2 2) from if_neg h]
        exact fun h' => h'.2.not_ge (le_max_right _ _)
    · rw [hqo x hxr]
      exact fun ⟨p, _, hp⟩ => hxr ⟨p, hp⟩
  refine ⟨⟨annulusMap Ψ (1, 0), (annulusMap_mem_outsideBand Ψ _).2 (by simp)⟩,
    (hcon.image q hcont).subset_closure hmem fun x hx => ?_⟩
  by_cases hxc : x ∈ core Ψ
  · obtain ⟨p, hp, rfl⟩ := hxc
    refine mem_closure_of_tendsto (f := fun t : ℝ => annulusMap Ψ (p.1, t))
      (b := nhdsWithin (0 : ℝ) (Iio 0)) ?_ ?_
    · rw [show p = (p.1, (0 : ℝ)) from Prod.ext rfl hp]
      exact ((hΦ.continuous.comp (by fun_prop)).tendsto _).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      refine ⟨annulusMap Ψ (p.1, t), fun ⟨p', hp', he⟩ => ?_, ?_⟩
      · rw [hΦ.injective he] at hp'
        exact (ne_of_lt ht) hp'
      · rw [hq, show r (p.1, t) = (p.1, t) from if_pos (le_of_lt ht)]
  · refine subset_closure ⟨x, hxc, ?_⟩
    by_cases hxr : x ∈ range (annulusMap Ψ)
    · obtain ⟨p, rfl⟩ := hxr
      rw [hq]
      refine congrArg (annulusMap Ψ) ?_
      by_cases h : p.2 ≤ 0
      · exact if_pos h
      · refine (if_neg h).trans (Prod.ext rfl (max_eq_left ?_))
        exact le_of_not_gt fun h2 => (annulusMap_mem_outsideBand Ψ p).1 hx ⟨not_le.1 h, h2⟩
    · exact hqo x hxr

variable [CompactSpace M] [ConnectedSpace M] [IsManifold (𝓡∂ 2) ∞ M]
  [BoundarylessManifold (𝓡∂ 2) M]

omit [CompactSpace M] [ConnectedSpace M] [IsManifold (𝓡∂ 2) ∞ M]
  [BoundarylessManifold (𝓡∂ 2) M] in
/-- A smooth function with the outside as sublevel set and the two circles as regular level. -/
theorem exists_height_outside :
    ∃ f : M → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f ∧ (∀ x, f x ≤ 0 ↔ x ∈ outsideBand Ψ) ∧
      (∀ x, f x = 0 ↔ ∃ z : Circle, x = annulusMap Ψ (z, 0) ∨ x = annulusMap Ψ (z, 2)) ∧
      ∀ x, f x = 0 → mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) f x ≠ 0 := by
  classical
  have hΦ := FiniteOrderSimple.isOpenEmbedding_annulusMap Ψ
  let φ : ℝ → ℝ := fun h => saturation (1 - (h - 1) ^ 2)
  have hφs : ContDiff ℝ ∞ φ := FiniteOrderSimple.contDiff_saturation.comp (by fun_prop)
  have hφsign : ∀ h, (φ h ≤ 0 ↔ h ∉ Ioo (0 : ℝ) 2) ∧ (φ h = 0 ↔ h = 0 ∨ h = 2) ∧
      (h ∉ Icc (-1 : ℝ) 3 → φ h = -1) := fun h => by
    have key : ∀ t, (saturation t ≤ 0 ↔ t ≤ 0) ∧ (saturation t = 0 ↔ t = 0) := fun t => by
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · have := FiniteOrderSimple.saturation_neg ht
        exact ⟨iff_of_true this.le ht.le, iff_of_false this.ne ht.ne⟩
      · rw [FiniteOrderSimple.saturation_of_sq_le (by norm_num)]
        simp
      · have := FiniteOrderSimple.saturation_pos ht
        exact ⟨iff_of_false this.not_ge ht.not_ge, iff_of_false this.ne' ht.ne'⟩
    refine ⟨(key _).1.trans ⟨fun h' hh => by nlinarith [hh.1, hh.2], fun h' => ?_⟩,
      (key _).2.trans ⟨fun h' => ?_, ?_⟩, fun h' => ?_⟩
    · rcases not_and_or.1 h' with h'' | h'' <;> rw [not_lt] at h'' <;> nlinarith
    · have : h * (2 - h) = 0 := by linarith [h']
      rcases mul_eq_zero.1 this with h'' | h''
      exacts [Or.inl h'', Or.inr (by linarith)]
    · rintro (rfl | rfl) <;> norm_num
    · refine FiniteOrderSimple.saturation_of_le_neg_one ?_
      rcases not_and_or.1 h' with h'' | h'' <;> rw [not_le] at h'' <;> nlinarith
  let f : M → ℝ := fun x => if hx : x ∈ U then φ (Ψ.symm ⟨x, hx⟩).2 else -1
  have hfA : ∀ p, f (annulusMap Ψ p) = φ p.2 := fun p => by
    have hp : annulusMap Ψ p ∈ U := (Ψ p).2
    simp only [f, dif_pos hp]
    exact congrArg (fun q => φ q.2) (Ψ.left_inv p)
  have hU : ∀ x, x ∈ U → ∃ p, annulusMap Ψ p = x := fun x hx =>
    ⟨Ψ.symm ⟨x, hx⟩, congrArg Subtype.val (Ψ.right_inv ⟨x, hx⟩)⟩
  have hK : IsClosed (annulusMap Ψ '' (univ ×ˢ Icc (-1 : ℝ) 3)) :=
    ((isCompact_univ.prod isCompact_Icc).image hΦ.continuous).isClosed
  have hfU : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ fun y : U => f y := by
    rw [show (fun y : U => f y) = fun y : U => φ (Ψ.symm y).2 from
      funext fun y => by simp only [f, dif_pos y.2]]
    exact hφs.contMDiff.comp (contMDiff_snd.comp Ψ.symm.contMDiff)
  refine ⟨f, fun x => ?_, fun x => ?_, fun x => ?_, fun x hx hd => ?_⟩
  · by_cases hxU : x ∈ U
    · exact (contMDiffAt_subtype_iff (x := (⟨x, hxU⟩ : U))).1 (hfU ⟨x, hxU⟩)
    · refine (contMDiffAt_const (c := (-1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hK.isOpen_compl.mem_nhds fun ⟨p, _, hp⟩ => hxU (hp ▸ (Ψ p).2)] with y hy
      by_cases hyU : y ∈ U
      · obtain ⟨p, rfl⟩ := hU y hyU
        rw [hfA]
        exact (hφsign _).2.2 fun h => hy ⟨p, ⟨mem_univ _, h⟩, rfl⟩
      · simp [f, hyU]
  · by_cases hxU : x ∈ U
    · obtain ⟨p, rfl⟩ := hU x hxU
      rw [hfA, annulusMap_mem_outsideBand]
      exact (hφsign _).1
    · exact iff_of_true (by simp [f, hxU]) fun ⟨p, _, hp⟩ => hxU (hp ▸ (Ψ p).2)
  · by_cases hxU : x ∈ U
    · obtain ⟨⟨z, h⟩, rfl⟩ := hU x hxU
      rw [hfA, (hφsign _).2.1]
      constructor
      · rintro (rfl | rfl)
        exacts [⟨z, Or.inl rfl⟩, ⟨z, Or.inr rfl⟩]
      · rintro ⟨z', he | he⟩
        exacts [Or.inl (congrArg Prod.snd (hΦ.injective he)),
          Or.inr (congrArg Prod.snd (hΦ.injective he))]
    · refine iff_of_false (by simp [f, hxU]) ?_
      rintro ⟨z, rfl | rfl⟩ <;> exact hxU (Ψ _).2
  · have hxU : x ∈ U := by
      by_contra h
      simp [f, h] at hx
    obtain ⟨p, rfl⟩ := hU x hxU
    rw [hfA, (hφsign _).2.1] at hx
    let v : ℝ → M := fun t => annulusMap Ψ (p.1, t)
    have hv : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ v :=
      contMDiff_subtype_val.comp (Ψ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))
    have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (f ∘ v) p.2 = 0 := by
      have hf : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f (v p.2) := by
        exact (contMDiffAt_subtype_iff (x := (⟨annulusMap Ψ p, hxU⟩ : U))).1 (hfU _)
      rw [mfderiv_comp p.2 (hf.mdifferentiableAt (by simp)) (hv.mdifferentiableAt (by simp)),
        show v p.2 = annulusMap Ψ p from rfl, hd]
      rfl
    rw [show f ∘ v = φ from funext fun t => hfA (p.1, t), mfderiv_eq_fderiv] at h1
    have h2 : deriv φ p.2 = 0 := by rw [← fderiv_apply_one_eq_deriv, h1]; rfl
    have h3 : HasDerivAt (fun h : ℝ => 1 - (h - 1) ^ 2) (-(2 * (p.2 - 1))) p.2 := by
      simpa using (((hasDerivAt_id p.2).sub_const 1).pow 2).const_sub 1
    have h0 : (1 - (p.2 - 1) ^ 2) = 0 := by rcases hx with h | h <;> rw [h] <;> norm_num
    have h4 : HasDerivAt φ (1 * -(2 * (p.2 - 1))) p.2 :=
      HasDerivAt.comp p.2 (h₂ := saturation) (h₂' := (1 : ℝ))
        (show HasDerivAt saturation 1 (1 - (p.2 - 1) ^ 2) by
          rw [h0]; exact FiniteOrderSimple.hasDerivAt_saturation_zero) h3
    rw [h4.deriv] at h2
    rcases hx with h | h <;> rw [h] at h2 <;> norm_num at h2

omit [ConnectedSpace M] in
/-- **Outside a band that does not separate.**  The outside of the strip is a compact surface of
genus one less with two boundary circles, and the two ends of the strip are these circles. -/
theorem exists_isOfType_outside (o : Manifold.Orientation (𝓡∂ 2) M) {g : ℕ}
    (hM : IsOfType M g 0 0) (hcon : IsPreconnected (core Ψ)ᶜ) :
    ∃ k, k + 1 = g ∧ IsOfType ↥(outsideBand Ψ) k 2 0 := by
  have hΦ := FiniteOrderSimple.isOpenEmbedding_annulusMap Ψ
  obtain ⟨f, hf, hle, hzero, hreg⟩ := exists_height_outside Ψ
  have hset : {x | f x ≤ 0} = outsideBand Ψ := Set.ext hle
  have hproper : ∀ a, IsCompact (f ⁻¹' Iic a) := fun a =>
    (isClosed_Iic.preimage hf.continuous).isCompact
  obtain ⟨D⟩ := Surface.nonempty_levelCollar o hf hproper hreg
  obtain ⟨W, j, hj, hji, hjr⟩ := D.exists_bordism_preimage_Iic hf.continuous (hproper 0)
  let eW : W.carrier ≃ₜ ↥(outsideBand Ψ) :=
    (hj.continuous.isClosedEmbedding hji).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (hjr.trans hset))
  -- the level consists of two circles
  have hβc : Continuous fun y : D.L.carrier => D.β (0, y) :=
    continuous_iff_continuousAt.2 fun y =>
      (D.continuousAt_β (p := ((0 : ℝ), y)) (by simpa using D.δ_pos)).comp
        (continuousAt_const.prodMk continuousAt_id)
  have hβi : Injective fun y : D.L.carrier => D.β (0, y) := fun y y' h =>
    congrArg Prod.snd (D.injOn_β (x₁ := ((0 : ℝ), y)) (x₂ := ((0 : ℝ), y'))
      (by simpa using D.δ_pos) (by simpa using D.δ_pos) h)
  have hβr : range (fun y : D.L.carrier => D.β (0, y)) = {x | f x = 0} := by
    ext x
    rw [mem_ofPred_eq, D.eq_iff_mem_image]
    exact ⟨fun ⟨y, hy⟩ => ⟨(0, y), rfl, hy⟩, fun ⟨⟨s, y⟩, hs, hy⟩ => ⟨y, by
      rw [← hy, show s = 0 from hs]⟩⟩
  let c : Bool × Circle → M := fun q => annulusMap Ψ (q.2, bif q.1 then 2 else 0)
  have hc : Continuous c := hΦ.continuous.comp (continuous_snd.prodMk
    ((continuous_of_discreteTopology (f := fun b : Bool => bif b then (2 : ℝ) else 0)).comp
      continuous_fst))
  have hci : Injective c := by
    rintro ⟨b, z⟩ ⟨b', z'⟩ h
    obtain ⟨rfl, h2⟩ := Prod.mk.injEq .. ▸ hΦ.injective h
    cases b <;> cases b' <;> simp at h2 ⊢
  have hcr : range c = {x | f x = 0} := by
    ext x
    rw [mem_ofPred_eq, hzero]
    constructor
    · rintro ⟨⟨(_ | _), z⟩, rfl⟩
      exacts [⟨z, Or.inl rfl⟩, ⟨z, Or.inr rfl⟩]
    · rintro ⟨z, rfl | rfl⟩
      exacts [⟨(false, z), rfl⟩, ⟨(true, z), rfl⟩]
  let eL : D.L.carrier ≃ₜ Bool × Circle :=
    ((hβc.isClosedEmbedding hβi).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (hβr.trans hcr.symm))).trans
      (hc.isClosedEmbedding hci).isEmbedding.toHomeomorph.symm
  have h2 : Fintype.card (ConnectedComponents D.L.carrier) = 2 := by
    have hcS : ConnectedSpace Circle := Circle.connectedSpace
    have hlift : Bijective (Continuous.connectedComponentsLift
        (continuous_fst.comp eL.continuous)) := by
      refine ⟨fun a b hab => ?_, fun i => ⟨ConnectedComponents.mk (eL.symm (i, 1)), ?_⟩⟩
      · obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe a
        obtain ⟨y', rfl⟩ := ConnectedComponents.surjective_coe b
        simp only [Continuous.connectedComponentsLift_apply_coe, comp_apply] at hab
        refine ConnectedComponents.coe_eq_coe'.2 ?_
        refine ((isPreconnected_range (f := fun z : Circle => eL.symm ((eL y).1, z))
          (by fun_prop)).subset_connectedComponent (x := y') ⟨(eL y').2, ?_⟩) ⟨(eL y).2, ?_⟩
        · rw [hab]
          exact eL.symm_apply_apply y'
        · exact eL.symm_apply_apply y
      · simp [Continuous.connectedComponentsLift_apply_coe]
    rw [Fintype.card_congr (Equiv.ofBijective _ hlift), Fintype.card_bool]
  have hconn : ConnectedSpace ↥(outsideBand Ψ) :=
    isConnected_iff_connectedSpace.1 (isConnected_outsideBand Ψ hcon)
  have : ConnectedSpace W.carrier := eW.symm.surjective.connectedSpace eW.symm.continuous
  obtain ⟨w⟩ : Nonempty W.carrier := inferInstance
  have hW := BordismB.isOfType_carrier_of_connectedSpace W (ConnectedComponents.mk w)
  have h0 : Fintype.card (ConnectedComponents
      (BordismB.ClosedOrientedManifold.empty 1).carrier) = 0 :=
    Fintype.card_eq_zero_iff.2 ⟨fun c => by
      obtain ⟨y, -⟩ := ConnectedComponents.surjective_coe c
      exact isEmptyElim y⟩
  rw [h0, h2] at hW
  set k := BordismB.genus W (ConnectedComponents.mk w) with hk
  refine ⟨k, ?_, hW.of_homeomorph eW⟩
  -- the Euler characteristic
  have hχA : eulerCharacteristic W.carrier = 2 - 2 * (k : ℤ) - 2 := by
    rw [(BordismB.eulerCharacteristic_eq_and_eq_zero_of_connectedSpace W (γ := k)
      fun c => by rw [hk]; congr 1; exact Subsingleton.elim _ _).1, h2]
    rfl
  obtain ⟨N, hN⟩ := exists_isHomologyFinite_of_compactSpace (𝓡∂ 2) W.carrier
  let A₀ : Set M := annulusMap Ψ '' (univ ×ˢ Ioo (-1 : ℝ) 3)
  let eA : Circle × ↥(Ioo (-1 : ℝ) 3) ≃ₜ ↥A₀ :=
    (((Homeomorph.Set.univ Circle).symm.prodCongr (Homeomorph.refl _)).trans
      (Homeomorph.Set.prod univ (Ioo (-1 : ℝ) 3)).symm).trans
        (hΦ.isEmbedding.homeomorphImage _)
  let eI : Circle × ↥(Ioo (-1 : ℝ) 3 \ Ioo 0 2) ≃ₜ ↥(A₀ ∩ outsideBand Ψ) :=
    ((((Homeomorph.Set.univ Circle).symm.prodCongr (Homeomorph.refl _)).trans
      (Homeomorph.Set.prod univ _).symm).trans (hΦ.isEmbedding.homeomorphImage _)).trans
        (Homeomorph.setCongr (by
          rw [outsideBand, ← sdiff_eq, ← image_sdiff hΦ.injective]
          congr 1
          ext p
          simp [and_assoc]))
  obtain ⟨fA, χA⟩ := Manifold.eulerCharacteristic_circle_prod_eq_zero
    (isHomologyFinite_of_convex (convex_Ioo (-1 : ℝ) 3))
  obtain ⟨fJ, -⟩ := IsHomologyFinite.of_cover
    (Subtype.val ⁻¹' Iio (1 : ℝ) : Set ↥(Ioo (-1 : ℝ) 3 \ Ioo 0 2)) (Subtype.val ⁻¹' Ioi (1 : ℝ))
    (by
      rw [(isOpen_Iio.preimage continuous_subtype_val).interior_eq,
        (isOpen_Ioi.preimage continuous_subtype_val).interior_eq]
      refine eq_univ_of_forall fun x => ?_
      rcases lt_trichotomy (x : ℝ) 1 with h | h | h
      · exact Or.inl h
      · exact absurd ⟨by linarith, by linarith⟩ x.2.2
      · exact Or.inr h)
    ((isHomologyFinite_of_convex (convex_Ioc (-1 : ℝ) 0)).of_homeomorph
      (SingularHomology.subspaceHomeomorph (T := Ioo (-1 : ℝ) 3 \ Ioo 0 2)
        (W := Ioc (-1 : ℝ) 0) _ (fun t ht => ⟨⟨ht.1, by linarith [ht.2]⟩,
        fun h => h.1.not_ge ht.2⟩) fun x => ⟨fun h => ⟨x.2.1.1, not_lt.1 fun h' =>
          x.2.2 ⟨h', by linarith [show (x : ℝ) < 1 from h]⟩⟩,
        fun h => show (x : ℝ) < 1 by linarith [h.2]⟩).symm)
    ((isHomologyFinite_of_convex (convex_Ico (2 : ℝ) 3)).of_homeomorph
      (SingularHomology.subspaceHomeomorph (T := Ioo (-1 : ℝ) 3 \ Ioo 0 2)
        (W := Ico (2 : ℝ) 3) _ (fun t ht => ⟨⟨by linarith [ht.1], ht.2⟩,
        fun h => h.2.not_ge ht.1⟩) fun x => ⟨fun h => ⟨not_lt.1 fun h' =>
          x.2.2 ⟨by linarith [show 1 < (x : ℝ) from h], h'⟩, x.2.1.2⟩,
        fun h => show 1 < (x : ℝ) by linarith [h.1]⟩).symm)
    (by
      have : IsEmpty ↥((Subtype.val ⁻¹' Iio (1 : ℝ) : Set ↥(Ioo (-1 : ℝ) 3 \ Ioo 0 2)) ∩
          Subtype.val ⁻¹' Ioi (1 : ℝ)) := ⟨fun x =>
        lt_asymm (show (x.1 : ℝ) < 1 from x.2.1) (show 1 < (x.1 : ℝ) from x.2.2)⟩
      exact isHomologyFinite_of_isEmpty.mono zero_le_one)
  obtain ⟨fI, χI⟩ := Manifold.eulerCharacteristic_circle_prod_eq_zero fJ
  have hcov : interior A₀ ∪ interior (outsideBand Ψ) = univ := by
    rw [(hΦ.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)).interior_eq]
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ A₀
    · exact Or.inl hx
    · refine Or.inr (interior_maximal (t := (annulusMap Ψ '' (univ ×ˢ Icc (0 : ℝ) 2))ᶜ)
        (compl_subset_compl.2 (image_mono (prod_mono_right Ioo_subset_Icc_self)))
        ((isCompact_univ.prod isCompact_Icc).image hΦ.continuous).isClosed.isOpen_compl
        fun h => hx (image_mono (prod_mono_right (show Icc (0 : ℝ) 2 ⊆ Ioo (-1) 3 from
          fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)) h))
  set K := N + 4
  obtain ⟨-, hχ⟩ := IsHomologyFinite.of_cover A₀ (outsideBand Ψ) hcov (N := K)
    ((fA.of_homeomorph eA).mono (by omega)) ((hN.of_homeomorph eW).mono (by omega))
    ((fI.of_homeomorph eI).mono (by omega))
  rw [hM.eulerCharacteristic_eq_of_punctured, ← eulerCharacteristic_eq_of_homeomorph eA, χA,
    ← eulerCharacteristic_eq_of_homeomorph eI, χI, ← eulerCharacteristic_eq_of_homeomorph eW,
    hχA] at hχ
  push_cast at hχ
  omega

end DefectTQFT.AGS
