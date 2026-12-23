/-
A band of saddles of a flow is the cobordism of the handles.
-/
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.BandShape
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.HandleModelExists

/-!
# A band of saddles is the cobordism of the handles

If the feet of the sides and of the cocores of a band are a surgery gluing with the exit map, the
filling by the larger part is the filling by the smaller one extended by the handles.

## Main results

* `BordismPresentation.Signature.IsFlowBand.nonempty_iso_extend`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric
open Canon
open Canon.RokhlinTrace
open Canon.FlowHandle (boxExtend)

noncomputable section

attribute [local instance] finrank_real_complex_fact'

namespace BordismPresentation.Signature

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [IsManifold (𝓡 4) ∞ X]
  {o : Manifold.Orientation (𝓡 4) X}
  {V : X → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → X → X} {A K A' K' : Set X}
  {Y Y' : BordismB.ClosedOrientedManifold 3} {κ : Y.carrier → X} {κ' : Y'.carrier → X}
  {J : Type} {c : J → ℂ × ℂ → X} [Nonempty Y.carrier] [Nonempty Y'.carrier]

omit [T2Space X] in
/-- A map into an open part preserves orientation when it does into the whole manifold. -/
theorem preserves_of_val_comp {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
    {oM : Manifold.Orientation (𝓡 4) M} (U : TopologicalSpace.Opens X) {f : M → U}
    (h : oM.Preserves o (Subtype.val ∘ f)) (hd : MDifferentiable (𝓡 4) (𝓡 4) f) :
    oM.Preserves (o.restrictOpens U) f := fun z =>
  Manifold.Orientation.PreservesAt.of_comp_left (g := Subtype.val)
    (o.restrictOpens_preserves U (f z)) (h z)
    ((Manifold.isLocalDiffeomorph_subtype_val (n := ∞) U (f z)).mdifferentiableAt (by simp)) (hd z)

namespace IsFlowBand

variable (hA : IsFlowEnd φ V o A K κ) (hA' : IsFlowEnd φ V o A' K' κ')
  (h : IsFlowBand φ A A' κ κ' c)

include h in
/-- **A band of saddles is the cobordism of the handles**: if its feet are a surgery gluing with
the exit map, the larger filling is the smaller one extended by the handles. -/
theorem nonempty_iso_extend [Finite J]
    (g : IsFramedSurgeryGluing Y.toOther.orientation Y'.toOther.orientation
      (fun j q => (sideCoord φ κ (c j) q).2) (fun j q => (cofootCoord φ κ' (c j) q).2)
      (exitMap φ κ κ')) :
    Nonempty (Filling.Iso (hA.filling.extend (handleCobordism g)) hA'.filling) := by
  classical
  obtain ⟨C, M, S, D, hS⟩ := h.exists_bandTime hA hA'
  have hφ := hA.isFlow
  have hρ := isEndProfile_endProfile
  have hH := isHandleModel_handleCobordism g
  set E := orbitPoint φ κ
  set fH : J → ℂ × ℂ → X := fun j => bandHandle φ (c j) (D j)
  let inT : ℝ × Y.carrier → ℝ × Y.carrier := fun p => (-endProfile (-p.1), p.2)
  have hinT : ∀ p, inT p ∈ bandDomain φ κ c := fun p =>
    .inl (neg_lt_zero.2 (hρ.pos (-p.1)))
  -- the map of the handles
  obtain ⟨G, hGl, hGh, hGd, hGp, hGi⟩ := hH.exists_desc o (bandLevel φ κ S) fH
    (fun j x h1 _ => h.bandHandle_eq hA hS j h1)
    (fun v p hp => h.isLocalDiffeomorphAt_bandLevel hA hS (.inr hp))
    (h.isLocalDiffeomorph_bandHandle hA hS) fun v p hp => h.preservesAt_bandLevel hA hS (.inr hp)
  have hlevel : ∀ p, bandLevel φ κ S p ∈ range E := fun p => mem_range_self _
  have haxis : ∀ j (x : ℂ × ℂ), x.1 ≠ 0 → fH j x ∈ range E := fun j x hx => by
    rw [show fH j x = _ from h.bandHandle_eq hA hS j hx]
    exact hlevel _
  have hGrange : ∀ z, G z ∈ range E ∨ G z ∈ A' \ A := fun z => by
    rcases hH.cover z with ⟨v, p, hp, rfl⟩ | ⟨j, x, hx, rfl⟩
    · exact .inl (hGl v p hp ▸ hlevel _)
    · rw [hGh]
      by_cases h1 : x.1 = 0
      · obtain ⟨a, b⟩ := x
        obtain rfl : a = 0 := h1
        exact .inr (by simp only [fH, bandHandle_cocore]; exact h.cocore_mem j _)
      · exact .inl (haxis j x h1)
  have hEA : range E ⊆ A := hA.range_orbitPoint_subset
  have hGA' : ∀ z, G z ∈ A' := fun z =>
    (hGrange z).elim (fun hz => h.subset (hEA hz)) fun hz => hz.1
  have hcore : ∀ (j : J) (x : ℂ × ℂ), x.2 = 0 →
      (sideCoord φ κ (c j) (handleTube x).1).2 ∈ cores φ κ c := fun j x hx =>
    (h.foot_mem_cores_iff hA).2 (by simp [handleTube, hx])
  have hGinj : Injective G := by
    refine hGi (fun p hp q hq e => ?_) (fun i j x y hx hy e => ?_) fun i x v p hx hp e => ?_
    · obtain ⟨T, y⟩ := p
      obtain ⟨T', y'⟩ := q
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (hA.injective e)
      obtain rfl : y = y' := e2
      exact Prod.ext ((hS.strictMonoOn_bandTime y).injOn (.inr hp) (.inr hq) e1) rfl
    · by_cases h1 : x.1 = 0 <;> by_cases h2 : y.1 = 0
      · obtain ⟨a, b⟩ := x
        obtain ⟨a', b'⟩ := y
        obtain rfl : a = 0 := h1
        obtain rfl : a' = 0 := h2
        simp only [fH, bandHandle_cocore] at e
        obtain ⟨rfl, e'⟩ := h.cocore_injective hφ e
        refine ⟨rfl, Prod.ext rfl ?_⟩
        rcases eq_or_ne b 0 with rfl | hb
        · rw [smul_zero] at e'
          exact ((smul_eq_zero.1 e'.symm).resolve_left (Real.exp_ne_zero _)).symm
        have hb' : b' ≠ 0 := fun h0 => by
          rw [h0, smul_zero] at e'
          exact hb ((smul_eq_zero.1 e').resolve_left (Real.exp_ne_zero _))
        have hpol : ∀ w : ℂ, w = ‖w‖ • (circleDir w : ℂ) := fun w => by
          rw [Complex.real_smul, norm_mul_circleDir]
        have hdir : circleDir b = circleDir b' := by
          have hd : ∀ w : ℂ, w ≠ 0 → ∀ a : ℝ, 0 < a → circleDir (a • w) = circleDir w :=
            fun w hw a ha => by
              conv_lhs => rw [hpol w, smul_smul, Complex.real_smul,
                circleDir_mul (mul_pos ha (norm_pos_iff.2 hw))]
          rw [← hd b hb _ (Real.exp_pos (D i (0, b))), e', hd b' hb' _ (Real.exp_pos _)]
        have hr : ‖b‖ = ‖b'‖ := by
          refine (hS.strictMonoOn_radial i (circleDir b)).injOn (norm_nonneg b) (norm_nonneg b') ?_
          show Real.exp (D i (0, ‖b‖ • (circleDir b : ℂ))) * ‖b‖ =
            Real.exp (D i (0, ‖b'‖ • (circleDir b : ℂ))) * ‖b'‖
          rw [← hpol b, hdir, ← hpol b']
          simpa [norm_smul] using congrArg norm e'
        rw [hpol b, hpol b', hr, hdir]
      · obtain ⟨a, b⟩ := x
        obtain rfl : a = 0 := h1
        simp only [fH, bandHandle_cocore] at e
        exact absurd
          (e.symm ▸ (show bandHandle φ (c j) (D j) y ∈ range E from haxis j y h2))
          (h.cocore_notMem_range hA i _)
      · obtain ⟨a, b⟩ := y
        obtain rfl : a = 0 := h2
        simp only [fH, bandHandle_cocore] at e
        exact absurd
          (e ▸ (show bandHandle φ (c i) (D i) x ∈ range E from haxis i x h1))
          (h.cocore_notMem_range hA j _)
      · obtain ⟨a, b⟩ := x
        obtain ⟨a', b'⟩ := y
        obtain rfl : b = 0 := hx.resolve_left h1
        obtain rfl : b' = 0 := hy.resolve_left h2
        simp only [fH, h.bandHandle_eq hA hS _ h1, h.bandHandle_eq hA hS _ h2] at e
        obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (hA.injective e)
        obtain ⟨rfl, e3⟩ := h.foot_injective hA e2
        have hd : ∀ w : ℂ, w ≠ 0 → (handleTube (w, (0 : ℂ))).2 < 0 := fun w hw => by
          show ‖(0 : ℂ)‖ ^ 2 - ‖w‖ ^ 2 < 0
          rw [norm_zero]
          linarith [pow_pos (norm_pos_iff.2 hw) 2]
        have hd1 := hd a h1
        have hd2 := hd a' h2
        have e4 : (handleTube (a, (0 : ℂ))).2 = (handleTube (a', (0 : ℂ))).2 := by
          refine (hS.strictMonoOn_bandTime
            (sideCoord φ κ (c i) (handleTube (a, (0 : ℂ))).1).2).injOn
            (.inl hd1) (.inl hd2) ?_
          rw [← e3] at e1
          exact e1
        exact ⟨rfl, handleChart.injOn h1 h2 (Prod.ext e3 e4)⟩
    · by_cases h1 : x.1 = 0
      · obtain ⟨a, b⟩ := x
        obtain rfl : a = 0 := h1
        simp only [fH, bandHandle_cocore] at e
        exact h.cocore_notMem_range hA i _ (e ▸ hlevel _)
      · simp only [fH, h.bandHandle_eq hA hS i h1] at e
        have e2 : (sideCoord φ κ (c i) (handleTube x).1).2 = p :=
          (Prod.ext_iff.1 (hA.injective e)).2
        exact hp (e2 ▸ hcore i x (hx.resolve_left h1))
  let GA : (handleCobordism g).carrier → hA'.filling.carrier := fun z => ⟨G z, hGA' z⟩
  have hGAd : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ GA := fun z =>
    Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt
      (Manifold.isLocalDiffeomorph_subtype_val _ (GA z))
      (show IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (Subtype.val ∘ GA) z from hGd z)
      (Topology.IsInducing.subtypeVal.continuousAt_iff.2 (hGd z).contMDiffAt.continuousAt)
  -- the map of the smaller part
  let f₀ : X → X := fun x =>
    if x ∈ range E then bandLevel φ κ S (inT (invFun E x)) else x
  have hf₀E : ∀ p, f₀ (E p) = bandLevel φ κ S (inT p) := fun p => by
    simp only [f₀, if_pos (mem_range_self p)]
    exact congrArg (fun q => bandLevel φ κ S (inT q)) (leftInverse_invFun hA.injective p)
  have hfA : ∀ x ∈ A, f₀ x ∈ A := fun x hx => by
    by_cases hxE : x ∈ range E
    · obtain ⟨p, rfl⟩ := hxE
      exact hf₀E p ▸ hEA (hlevel _)
    · rw [show f₀ x = x from if_neg hxE]
      exact hx
  have hrd : ∀ t : ℝ, 0 < deriv (fun t => -endProfile (-t)) t := fun t => by
    rw [deriv.fun_neg, deriv_comp_neg, neg_neg]
    exact hρ.deriv_pos _
  have hrsm : ContDiff ℝ ∞ fun t => -endProfile (-t) := (hρ.contDiff.comp contDiff_neg).neg
  have hinTd : ∀ p, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ inT p :=
    fun p => (isLocalDiffeomorphAt_of_deriv_pos hrsm (hrd p.1)).prodMap
      ((Diffeomorph.refl (𝓡 3) Y.carrier ∞).isLocalDiffeomorph p.2)
  have hfix : ∀ x ∈ A, x ∉ range E → f₀ =ᶠ[𝓝 x] id := fun x hx hxE => by
    have hmem : x ∈ A ∩ φ M ⁻¹' (K \ range κ) := by
      refine ⟨hx, ?_⟩
      by_contra hn
      have hm : x ∈ A ∩ φ (- -M) ⁻¹' (K \ range κ)ᶜ := ⟨hx, by rwa [neg_neg]⟩
      rw [← hA.image_ge] at hm
      obtain ⟨p, -, hp⟩ := hm
      exact hxE ⟨p, hp⟩
    filter_upwards [(hA.isOpen.inter (hA.isOpen_diff.preimage
      (hA.isFlow.contMDiff_time M).continuous)).mem_nhds hmem] with w hw
    by_cases hwE : w ∈ range E
    · obtain ⟨⟨t, y⟩, rfl⟩ := hwE
      have ht : t < -M := by
        by_contra hle
        have hm : orbitPoint φ κ (t, y) ∈
            (fun p : ℝ × Y.carrier => φ p.1 (κ p.2)) '' {p | -M ≤ p.1} :=
          ⟨(t, y), not_lt.1 hle, rfl⟩
        rw [hA.image_ge, neg_neg] at hm
        exact hm.2 hw.2
      rw [hf₀E]
      have e : inT (t, y) = (t, y) := by
        simp only [inT, hρ.eq_self (-t) (by linarith [hS.two_le]), neg_neg]
      rw [e, bandLevel, hS.low t y ht.le]
      rfl
    · exact if_neg hwE
  have hfd : ∀ x ∈ A, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ f₀ x ∧ o.PreservesAt o f₀ x := by
    intro x hx
    by_cases hxE : x ∈ range E
    · obtain ⟨p, rfl⟩ := hxE
      have hev : f₀ ∘ E =ᶠ[𝓝 p] bandLevel φ κ S ∘ inT := .of_forall hf₀E
      have hl := h.isLocalDiffeomorphAt_bandLevel hA hS (hinT p)
      have hd := Manifold.isLocalDiffeomorphAt_of_comp_right (ψ := f₀)
        (hA.isLocalDiffeomorph_orbitPoint p)
        (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq ((hinTd p).comp (𝓡 4) X hl) hev.symm)
      refine ⟨hd, ?_⟩
      refine Manifold.Orientation.PreservesAt.of_comp_right (preserves_orbits hA.isFlow hA.slice p)
        (Manifold.Orientation.PreservesAt.congr_of_eventuallyEq ?_ hev.symm)
        (hd.mdifferentiableAt (by simp))
        ((hA.isLocalDiffeomorph_orbitPoint p).mdifferentiableAt (by simp))
      exact (h.preservesAt_bandLevel hA hS (hinT p)).comp
        (f := Prod.map (fun t => -endProfile (-t)) id)
        ((Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos
          (hrsm.differentiable (by simp) p.1).hasDerivAt (hrd p.1) _).prodMap
            (Manifold.Orientation.preservesAt_id _ p.2)
            ((hrsm.contMDiff _).mdifferentiableAt (by simp)) mdifferentiableAt_id)
        (hl.mdifferentiableAt (by simp))
        (((hrsm.contMDiff _).mdifferentiableAt (by simp)).prodMap mdifferentiableAt_id)
    · exact ⟨Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
          ((Diffeomorph.refl (𝓡 4) X ∞).isLocalDiffeomorph x) (hfix x hx hxE).symm,
        (Manifold.Orientation.preservesAt_id o x).congr_of_eventuallyEq (hfix x hx hxE).symm⟩
  let fA : hA.filling.carrier → hA'.filling.carrier := fun x =>
    ⟨f₀ (Subtype.val x), h.subset (hfA _ x.2)⟩
  have hfAd : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ fA := fun x => by
    have h1 : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (Subtype.val ∘ fA) x :=
      IsLocalDiffeomorphAt.comp (𝓡 4) X
        (Manifold.isLocalDiffeomorph_subtype_val (⟨A, hA.isOpen⟩ : TopologicalSpace.Opens X) x)
        (hfd _ x.2).1
    exact Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt
      (Manifold.isLocalDiffeomorph_subtype_val _ (fA x)) h1
      (Topology.IsInducing.subtypeVal.continuousAt_iff.2 h1.contMDiffAt.continuousAt)
  have hin : ∀ p, G ((handleCobordism g).inMap p) = f₀ (E p) := fun ⟨t, y⟩ => by
    rw [hf₀E]
    by_cases hy : y ∈ cores φ κ c
    · obtain ⟨j, z, rfl⟩ := mem_iUnion.1 hy
      have hr : 0 < √(endProfile (-t)) := Real.sqrt_pos.2 (hρ.pos _)
      rw [hH.inMap_core j t z, hGh]
      refine (h.bandHandle_eq hA hS j (mul_ne_zero (by simpa using hr.ne')
        (Circle.coe_ne_zero z))).trans ?_
      rw [handleTube_radial hr z, Real.sq_sqrt (hρ.pos (-t)).le]
    · rw [hH.inMap_eq t y hy]
      exact hGl _ _ hy
  refine Filling.nonempty_iso_extend hA.filling (handleCobordism g) hA'.filling fA GA hfAd hGAd
    ?_ (fun z w e => hGinj (congrArg Subtype.val e)) ?_ ?_
    (fun p => Subtype.ext (hin p)) ?_ ?_ ?_
  · rintro ⟨x, hx⟩ ⟨x', hx'⟩ e
    have e : f₀ x = f₀ x' := congrArg Subtype.val e
    have hmem : ∀ x ∈ A, f₀ x ∈ range E ↔ x ∈ range E := fun x _ => by
      by_cases hxE : x ∈ range E
      · simp only [f₀, if_pos hxE, iff_true_intro (hlevel _), hxE]
      · simp only [f₀, if_neg hxE]
    refine Subtype.ext ?_
    by_cases hxE : x ∈ range E
    · obtain ⟨p, rfl⟩ := hxE
      obtain ⟨q, rfl⟩ := (hmem x' hx').1 (e ▸ (hmem _ hx).2 (mem_range_self p))
      rw [hf₀E, hf₀E] at e
      obtain ⟨t, y⟩ := p
      obtain ⟨t', y'⟩ := q
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (hA.injective e)
      obtain rfl : y = y' := e2
      have e3 : -endProfile (-t) = -endProfile (-t') :=
        (hS.strictMonoOn_bandTime y).injOn (hinT (t, y)) (hinT (t', y)) e1
      exact congrArg E (Prod.ext (neg_inj.1 (hρ.strictMono.injective (neg_inj.1 e3))) rfl)
    · have hx'E : x' ∉ range E := fun hm => hxE ((hmem x hx).1 (e ▸ (hmem x' hx').2 hm))
      rwa [show f₀ x = x from if_neg hxE, show f₀ x' = x' from if_neg hx'E] at e
  · exact Manifold.Orientation.preserves_restrictOpens_of_comp (V := ⟨A, hA.isOpen⟩)
      (U := ⟨A', hA'.isOpen⟩) (j := f₀) (fun _ => rfl)
      (fun x => (hfAd x).mdifferentiableAt (by simp))
      (fun x hx => (hfd x hx).1.mdifferentiableAt (by simp)) fun x hx => (hfd x hx).2
  · exact preserves_of_val_comp ⟨A', hA'.isOpen⟩ hGp fun z => (hGAd z).mdifferentiableAt (by simp)
  · rintro ⟨x, hx⟩ z e
    have e : f₀ x = G z := congrArg Subtype.val e
    by_contra hn
    have hxE : x ∉ range E := fun ⟨p, hp⟩ => hn ⟨p, Subtype.ext hp⟩
    simp only [f₀, if_neg hxE] at e
    rcases hGrange z with hz | hz
    · exact hxE (e ▸ hz)
    · exact hz.2 (e ▸ hx)
  · refine eq_univ_of_forall fun ⟨x, hx⟩ => ?_
    by_cases hxA : x ∈ A
    · by_cases hxE : x ∈ range E
      · obtain ⟨⟨s, y⟩, rfl⟩ := hxE
        obtain ⟨T, hT, he⟩ := hS.exists_bandTime_eq y s
        have he' : bandLevel φ κ S (T, y) = E (s, y) :=
          congrArg (fun u => orbitPoint φ κ (u, y)) he
        by_cases hy : y ∈ cores φ κ c
        · have hT0 : T < 0 := hT.resolve_right (not_not.2 hy)
          obtain ⟨t, ht⟩ := hρ.range_eq.ge (show (0 : ℝ) < -T by linarith)
          refine .inl ⟨⟨E (-t, y), hEA (mem_range_self _)⟩, Subtype.ext ?_⟩
          show f₀ (E (-t, y)) = _
          rw [hf₀E, show inT (-t, y) = (T, y) by simp [inT, ht], he']
        · exact .inr ⟨_, Subtype.ext ((hGl T y hy).trans he')⟩
      · exact .inl ⟨⟨x, hxA⟩, Subtype.ext (if_neg hxE)⟩
    · obtain ⟨j, y, rfl⟩ := mem_iUnion.1 (h.diff_eq.subset ⟨hx, hxA⟩)
      obtain ⟨r, -, hr⟩ := hS.exists_radial_eq j (circleDir y) (norm_nonneg y)
      refine .inr ⟨HandleCobordism.handle g j (0, r • (circleDir y : ℂ)), Subtype.ext ?_⟩
      show G _ = _
      rw [hGh]
      rw [show fH j _ = _ from bandHandle_cocore (φ := φ) (c j) (D j) _, smul_smul, hr,
        Complex.real_smul, norm_mul_circleDir]
  · refine ⟨M, C, fun t y' ht => Subtype.ext ?_⟩
    have ht1 : 1 ≤ t := by linarith [hS.two_le]
    show G _ = φ (t + C) (κ' y')
    by_cases hy : y' ∈ ⋃ i, coreCircle fun q => (cofootCoord φ κ' (c i) q).2
    · obtain ⟨j, z, rfl⟩ := mem_iUnion.1 hy
      have hr : 0 < √t := Real.sqrt_pos.2 (by linarith)
      rw [hH.outMap_core j t z, hρ.eq_self t ht1, hGh]
      simp only [fH, bandHandle_cocore, ← Complex.real_smul]
      rw [hS.cocore_high j z √t hr (by rw [Real.sq_sqrt (by linarith : (0:ℝ) ≤ t)]; exact ht.le),
        Real.sq_sqrt (by linarith : (0:ℝ) ≤ t), smul_smul, Real.exp_sub, Real.exp_log hr,
        div_mul_cancel₀ _ hr.ne', ← h.flow_cocore hφ, ← h.flow_cofoot hA hA', ← hφ.map_add]
      have hz : (sidePoint (z, 0)).swap = ((0 : ℂ), (z : ℂ)) := by
        simp [sidePoint, Canon.BorromeanTubes.squeeze_zero]
      rw [hz, (h.isFlowBox j).boxExtend_of_mem hφ (by simp [Canon.FlowHandle.boxOrbits])
        (by simp [Canon.FlowHandle.boxDomain, Circle.norm_coe])]
    · obtain ⟨p, hp, rfl⟩ := g.image_compl.ge hy
      rw [hH.outMap_eq t p hp, hρ.eq_self t ht1, hGl t p hp]
      exact h.bandLevel_high hA hA' hS hp ht.le

end IsFlowBand

end BordismPresentation.Signature

end
