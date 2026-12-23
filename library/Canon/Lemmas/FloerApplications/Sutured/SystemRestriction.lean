/-
A coherent system of orientations at one path, on an open subset of the target.
-/
import Canon.Lemmas.FloerApplications.Sutured.OpenSubsetReps
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Homotopy
import Canon.Lemmas.FloerAnalysis.Orientation.Framing.FrameConjugation
import Canon.Lemmas.FloerAnalysis.TR.DiskSpace

/-!
# Systems on an open subset

At one path a coherent system of orientations restricts to an open subset of the target: a framing
over a class of the subset has the sign that it has in the whole space.  A rigid disc of the
subset has the same sign there as in the whole space.

## Main definitions and results

* `FarFloer.Sutured.restrictOrientation`: the restricted system.
* `FarFloer.Sutured.hasDiskSign_restrict_iff`: discs keep their signs.
-/

open Set Metric Filter TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarFloer.Sutured

open HeegaardFloer FloerAnalysis SingularInstanton

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] (W : Opens X)
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {Tα Tβ : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hJ : J ∈ 𝒥)
  (hac : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (o : CoherentOrientation 𝒥 Tα Tβ)

include hac in
/-- **The restricted system**, for the one restricted path. -/
def restrictOrientation :
    CoherentOrientation ({restrictPath W J} : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) W))
      (((↑) : W → X) ⁻¹' Tα) (((↑) : W → X) ⁻¹' Tβ) where
  sign x y φ _ r b :=
    o.sign (x := inclPoint W x) (y := inclPoint W y) (inclClass W φ) J (inclRep r) b
  sign_eq_one_or x y φ K r b hK hr hb := by
    obtain rfl : K = restrictPath W J := hK
    exact o.sign_eq_one_or (x := inclPoint W x) (y := inclPoint W y) (inclClass W φ) J (inclRep r)
      b hJ (isOver_inclRep hr) (by rwa [operator_inclRep])
  sign_mul_relSign x y φ K r b b' hK hr hb hb' := by
    obtain rfl : K = restrictPath W J := hK
    rw [← operator_inclRep] at hb hb' ⊢
    exact o.sign_mul_relSign (x := inclPoint W x) (y := inclPoint W y) (inclClass W φ) J
      (inclRep r) b b' hJ (isOver_inclRep hr) hb hb'
  sign_transport x y φ K r b b' σ hK hKc hr hb hb' hσ := by
    have e : ∀ τ ∈ Icc (0 : ℝ) 1, (r τ).operator (K τ) = (inclRep (r τ)).operator J :=
      fun τ hτ => by rw [show K τ = restrictPath W J from (hK τ hτ).1]; rfl
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    refine o.sign_transport (x := inclPoint W x) (y := inclPoint W y) (inclClass W φ) (fun _ => J)
      (fun τ => inclRep (r τ)) b b' σ (fun τ hτ => ⟨hJ, isOver_inclRep (hK τ hτ).2⟩)
      continuousOn_const (isContinuousFamily_inclRep hr) (e 0 h0 ▸ hb) (e 1 h1 ▸ hb') ?_
    exact FloerAnalysis.Orientation.transportSign_congr
      (fun τ hτ ξ _ => congrFun (e τ hτ) ξ) hσ
  sign_reframe x y φ K r q b hK hr hq hmap hop hb := by
    obtain rfl : K = restrictPath W J := hK
    exact o.sign_reframe (x := inclPoint W x) (y := inclPoint W y) (inclClass W φ) J (inclRep r)
      (inclRep q.1, q.2) b hJ (isOver_inclRep hr) (isOver_inclRep hq)
      (fun p hp => congrArg Subtype.val (hmap p hp)) hop hb
  sign_glue x y z φ φ' K r r' b b' R hK hr hr' hst hst' hseam hb hb' := by
    obtain rfl : K = restrictPath W J := hK
    obtain ⟨T₀, hT₀⟩ := o.sign_glue (x := inclPoint W x) (y := inclPoint W y)
      (z := inclPoint W z) (inclClass W φ) (inclClass W φ') J (inclRep r) (inclRep r') b b' R hJ
      (isOver_inclRep hr) (isOver_inclRep hr') (isStaticBeyond_inclRep hst)
      (isStaticBeyond_inclRep hst') hseam hb hb'
    refine ⟨T₀, fun T hT ψ hψ => ?_⟩
    rw [inclRep_glue]
    exact hT₀ T hT _ (inclRep_glue r r' T ▸ isOver_inclRep hψ)
  sign_sphereSum x y φ φ' K r r' b n M p v Q hK hr hr' hS hQ hb hb' := by
    obtain rfl : K = restrictPath W J := hK
    exact o.sign_sphereSum (x := inclPoint W x) (y := inclPoint W y) (inclClass W φ)
      (inclClass W φ') J (inclRep r) (inclRep r') b n M p v Q hJ (isOver_inclRep hr)
      (isOver_inclRep hr') (isSphereSum_inclRep hac hS) hQ hb hb'

variable {W}

/-- A continuous map of the disc into the subset, in the whole space. -/
abbrev inclDisk (u : C(closedBall (0 : ℂ) 1, W)) : C(closedBall (0 : ℂ) 1, X) :=
  (inclMap W).comp u

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The operator at a point depends on the map only there. -/
theorem operator_congr_map {r r₁ : StripRep d X} {p : ℝ × ℝ} (hm : r.map p = r₁.map p)
    (he : r.2 = r₁.2) (K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (ξ : ℝ × ℝ → Fin d → ℂ) :
    r.operator K ξ p = r₁.operator K ξ p := by
  obtain ⟨m, rest⟩ := r
  obtain ⟨m₁, rest₁⟩ := r₁
  obtain rfl : rest = rest₁ := he
  replace hm : m p = m₁ p := hm
  simp only [StripRep.operator, StripRep.map]
  generalize m p = a at hm ⊢
  subst hm
  rfl

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The frame read in a chart at a point depends on the map only there. -/
theorem frameInChart_congr_map {r r₁ : StripRep d X} {p : ℝ × ℝ} (hm : r.map p = r₁.map p)
    (he : r.2 = r₁.2) (z : X) : r.frameInChart z p = r₁.frameInChart z p := by
  obtain ⟨m, rest⟩ := r
  obtain ⟨m₁, rest₁⟩ := r₁
  obtain rfl : rest = rest₁ := he
  replace hm : m p = m₁ p := hm
  simp only [StripRep.frameInChart, StripRep.map]
  generalize m p = a at hm ⊢
  subst hm
  rfl

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Discs of the subset are holomorphic exactly when they are in the whole space. -/
theorem isHolomorphicDisk_inclDisk
    (u : C(closedBall (0 : ℂ) 1, W)) :
    IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J (inclDisk u) ↔
      IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) (restrictPath W J) u := by
  have he : diskExtension (inclDisk u) = Subtype.val ∘ diskExtension u :=
    funext fun z => MaslovTransport.diskExtension_comp (inclMap W) u z
  have hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension (inclDisk u)) (ball 0 1) ↔
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) (ball 0 1) := by
    rw [he]
    exact forall₂_congr fun z _ => ContMDiffWithinAt.subtypeVal_comp_iff W (diskExtension u) _ z
  show _ ∧ _ ↔ _ ∧ _
  rw [hsm]
  refine and_congr_right fun hu => forall₂_congr fun z hz => ?_
  have hd : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension (inclDisk u)) z =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z := by
    rw [he]
    refine (mfderiv_comp z ((contMDiff_subtype_val (n := ∞) _).mdifferentiableAt (by simp))
      (((hu.contMDiffAt (isOpen_ball.mem_nhds hz))).mdifferentiableAt (by simp))).trans ?_
    rw [mfderiv_opens_val]
    rfl
  rw [hd, MaslovTransport.diskExtension_comp]
  rfl

variable {x y : ↥(((↑) : W → X) ⁻¹' Tα ∩ ((↑) : W → X) ⁻¹' Tβ)}
  {φ : WhitneyClass (((↑) : W → X) ⁻¹' Tα) (((↑) : W → X) ⁻¹' Tβ) (x : W) y}

include hac in
/-- A disc of a moduli space of the subset lies in the one of the image class. -/
theorem inclDisk_mem_moduliSpace {u : C(closedBall (0 : ℂ) 1, W)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) (restrictPath W J) (((↑) : W → X) ⁻¹' Tα)
      (((↑) : W → X) ⁻¹' Tβ) (x : W) y φ) :
    inclDisk u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x.1 : X) y.1 (inclClass W φ) := by
  obtain ⟨-, hW, rfl, hol⟩ := hu
  exact ⟨hac, MaslovTransport.isWhitneyDisk_comp (inclMap W) (fun _ h => h) (fun _ h => h) rfl rfl
    hW, rfl, (isHolomorphicDisk_inclDisk u).2 hol⟩

/-- A translate in the whole space of a disc of the subset lies in the subset. -/
theorem image_setOf_isTranslate_inclDisk (u : C(closedBall (0 : ℂ) 1, W)) :
    inclDisk '' {v | IsTranslate u v} = {v' | IsTranslate (inclDisk u) v'} := by
  refine Subset.antisymm ?_ fun v' hv' => ?_
  · rintro _ ⟨v, ⟨c, hc, h⟩, rfl⟩
    exact ⟨c, hc, fun z z' hz => congrArg Subtype.val (h z z' hz)⟩
  · obtain ⟨τ, rfl⟩ := GLUB.exists_translate_eq hv'
    exact ⟨translate τ u, GLUB.isTranslate_translate τ u, rfl⟩

/-- A representative agreeing on the strip with the inclusion of one of the subset lies over the
class, has the sign and is the linearisation as well. -/
theorem sign_inclRep_congr {r : StripRep d W} {r₁ : StripRep d X} {b : StripBorder d}
    {x' y' : ↥(Tα ∩ Tβ)} {ψ : WhitneyClass Tα Tβ (x' : X) y'}
    (hr : (inclRep r).IsOver ψ) (hr₁ : r₁.IsOver ψ) (hJ : J ∈ 𝒥)
    (hmap : ∀ p ∈ strip, (r.map p : X) = r₁.map p) (he : r.2 = r₁.2)
    (hb : b.IsFraming (r₁.operator J) (stripSections d) (stripTargets d) (stripForms d)) :
    o.sign ψ J (inclRep r) b = o.sign ψ J r₁ b := by
  have hfr : ∀ p, (inclRep r).frame p = r₁.frame p ∧ (inclRep r).coframe p = r₁.coframe p :=
    fun p => ⟨congrFun (congrArg Prod.fst he) p,
      congrFun (congrArg (Prod.fst ∘ Prod.snd) he) p⟩
  have hid : ∀ (ξ : ℝ × ℝ → Fin d → ℂ), ∀ p ∈ strip,
      r₁.reframe (inclRep r) 0 ξ p = ξ p ∧ (inclRep r).reframe r₁ (-0) ξ p = ξ p := by
    intro ξ p hp
    have h := (hr₁.2.1 p hp).2
    constructor <;>
    · simp only [StripRep.reframe, neg_zero, sub_zero, Prod.mk.eta, (hfr p).1, (hfr p).2]
      exact DFunLike.congr_fun h (ξ p)
  have hop : ∀ (ξ : ℝ × ℝ → Fin d → ℂ), ∀ p ∈ strip,
      (inclRep r).operator J (r₁.reframe (inclRep r) 0 ξ) p = r₁.operator J ξ p := by
    intro ξ p hp
    rw [← operator_congr_map (r := inclRep r) (r₁ := r₁) (hmap p hp) he J ξ]
    simp only [StripRep.operator, if_pos hp]
    rw [fderivWithin_congr (fun q hq => (hid ξ q hq).1) (hid ξ p hp).1, (hid ξ p hp).1]
  have h := o.sign_reframe ψ J r₁ (inclRep r, 0) b hJ hr₁ hr
    (fun p hp => by rw [sub_zero]; exact hmap p hp)
    (fun ξ _ p hp => (hop ξ p hp).trans ((hid _ p hp).1).symm) hb
  rw [← h]
  congr 1
  obtain ⟨m, n, ψ', Q, M⟩ := b
  have hψ' : (fun j => r₁.reframe (inclRep r) 0 (ψ' j)) = ψ' := funext fun j => funext fun p => by
    by_cases hp : p ∈ strip
    · exact (hid _ p hp).1
    · show (inclRep r).coframe p (r₁.frame _ (ψ' j (p.1, p.2 - 0))) = _
      rw [sub_zero]
      show (inclRep r).coframe p (r₁.frame p (ψ' j p)) = ψ' j p
      rw [show ψ' j p = 0 from (hb.1 j).1 p hp, map_zero, map_zero]
  have hQ : (fun u => Q ((inclRep r).reframe r₁ (-0) u)) = Q := funext fun u => funext fun i => by
    obtain ⟨p, ℓ, hp, heq⟩ := hb.2.1 i
    have h : ∀ w, Q w i = ℓ (w p) := congrFun heq
    rw [h, h, (hid u p hp).2]
  show (⟨m, n, ψ', Q, M⟩ : StripBorder d) = ⟨m, n, fun j => r₁.reframe (inclRep r) 0 (ψ' j),
    fun u => Q ((inclRep r).reframe r₁ (-0) u), M⟩
  rw [hψ', hQ]

include hac in
/-- **Discs keep their signs.** -/
theorem hasDiskSign_restrict_iff {u₀ : C(closedBall (0 : ℂ) 1, W)}
    (hu₀ : u₀ ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) (restrictPath W J) (((↑) : W → X) ⁻¹' Tα)
      (((↑) : W → X) ⁻¹' Tβ) (x : W) y φ) {ε : ℤ} :
    (restrictOrientation W hJ hac o).HasDiskSign (restrictPath W J) φ {v | IsTranslate u₀ v} ε ↔
      o.HasDiskSign (x := inclPoint W x) (y := inclPoint W y) J (inclClass W φ)
        {v | IsTranslate (inclDisk u₀) v} ε := by
  have hO' : {v | IsTranslate (inclDisk u₀) v} ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J Tα Tβ
      (x.1 : X) y.1 (inclClass W φ) := ⟨_, inclDisk_mem_moduliSpace hac hu₀, rfl⟩
  constructor
  · rintro ⟨-, -, u, hu, r, b, hr, hmap, hlin, hm, hn, hb, ⟨v, hv, hvel, hpos⟩, hε⟩
    refine ⟨hJ, hO', inclDisk u,
      (image_setOf_isTranslate_inclDisk u₀).le (mem_image_of_mem _ hu), inclRep r, b,
      FloerAnalysis.Orientation.isSmoothlyOver_of_isOver (isOver_inclRep hr.1), fun p hp => ?_,
      (isLinearization_inclRep J).2 hlin, hm, hn, hb,
      ⟨v, hv, isTranslationVelocity_inclRep.2 hvel, hpos⟩, hε⟩
    show (r.map p : X) = _
    rw [hmap p hp, MaslovTransport.diskExtension_comp]
    rfl
  · rintro ⟨-, -, u', hu', r₁, b, hr₁, hmap, hlin, hm, hn, hb, ⟨v, hv, hvel, hpos⟩, hε⟩
    obtain ⟨u, hu, rfl⟩ := (image_setOf_isTranslate_inclDisk u₀).ge hu'
    set r : StripRep d W := (fun p => diskExtension u (stripPoint p), r₁.2) with hr_def
    have heq : ∀ p ∈ strip, (r.map p : X) = r₁.map p := fun p hp => by
      rw [hmap p hp, MaslovTransport.diskExtension_comp]
      rfl
    obtain ⟨τ, rfl⟩ := GLUB.exists_translate_eq hu
    have huM := translate_mem_moduliSpace hu₀ τ
    obtain ⟨-, hW, hφ, -⟩ := id huM
    have hr : r.IsOver φ := isOver_of_eqOn hr₁.1 hW hφ heq rfl fun _ _ => rfl
    have hnhds : ∀ {p : ℝ × ℝ}, p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) → strip ∈ 𝓝 p := fun hp =>
      mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp)
        (prod_mono Ioo_subset_Icc_self Subset.rfl)
    have hmapn : ∀ {p : ℝ × ℝ}, p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) →
        (inclRep r).map =ᶠ[𝓝 p] r₁.map := fun hp =>
      eventually_of_mem (hnhds hp) fun q hq => heq q hq
    have hop : (inclRep r).operator J = r₁.operator J := by
      funext ξ p
      by_cases hp : p ∈ strip
      · exact operator_congr_map (r := inclRep r) (r₁ := r₁) (heq p hp) rfl J ξ
      · simp only [StripRep.operator, if_neg hp]
    refine ⟨rfl, ⟨u₀, hu₀, rfl⟩, translate τ u₀, hu, r, b,
      FloerAnalysis.Orientation.isSmoothlyOver_of_isOver hr, fun _ _ => rfl, ?_, hm, hn,
      by rw [← operator_inclRep, hop]; exact hb, ⟨v, hv, ?_, hpos⟩, ?_⟩
    · refine (isLinearization_inclRep J).1 fun ξ hξ p hp => ?_
      have he := hmapn hp
      rw [hop, show (inclRep r).frame p = r₁.frame p from rfl]
      refine (hlin ξ hξ p hp).trans ?_
      have h1 : (fun p' => (inclRep r).frameInChart (r₁.map p) p' (ξ p')) =ᶠ[𝓝 p]
          fun p' => r₁.frameInChart (r₁.map p) p' (ξ p') := he.mono fun q hq =>
        DFunLike.congr_fun (frameInChart_congr_map hq rfl _) _
      have h2 : (fun p' => extChartAt 𝓘(ℝ, Fin d → ℂ) (r₁.map p) ((inclRep r).map p')) =ᶠ[𝓝 p]
          fun p' => extChartAt 𝓘(ℝ, Fin d → ℂ) (r₁.map p) (r₁.map p') := he.mono fun q hq => by
        simp only [hq]
      rw [he.self_of_nhds, h1.fderiv_eq, h2.fderiv_eq]
    · refine isTranslationVelocity_inclRep.1 ⟨fun p hp => ?_, by rw [hop]; exact hvel.2⟩
      have h2 : (fun p' => extChartAt 𝓘(ℝ, Fin d → ℂ) (r₁.map p) ((inclRep r).map p')) =ᶠ[𝓝 p]
          fun p' => extChartAt 𝓘(ℝ, Fin d → ℂ) (r₁.map p) (r₁.map p') :=
        (hmapn hp).mono fun q hq => by simp only [hq]
      rw [(hmapn hp).self_of_nhds, h2.fderiv_eq]
      exact hvel.1 p hp
    · show o.sign _ J (inclRep r) b = ε
      rw [← hε]
      exact sign_inclRep_congr o (isOver_inclRep hr) hr₁.1 hJ heq rfl hb

end FarFloer.Sutured
