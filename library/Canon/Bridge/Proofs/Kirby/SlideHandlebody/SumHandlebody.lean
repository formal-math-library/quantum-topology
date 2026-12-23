/-
A band sum and its two components have a common 2-handlebody.
-/
import Canon.Bridge.Proofs.Kirby.SlideBanded
import Canon.Bridge.Proofs.Kirby.SlideHandlebody.CapChange
import Canon.Bridge.Proofs.Kirby.SlideHandlebody.Tubes
import Canon.Bridge.Proofs.Surgery.Tube
import Canon.Lemmas.Kirby.SlideHandlebody.PushedHandlebody

/-!
# The common 2-handlebody of a band sum

For a band sum in normal form the framed link before and the one after the sum have, after
isotopies that keep the numbering and the directions, tubes that differ by a push across the
handle of the component slid over, so they have a common compact 2-handlebody.

## Main results

* `Kirby.SlideHandlebody.exists_common_of_sumLink`: the common 2-handlebody.
-/

noncomputable section

open Set Function Metric Canon Canon.Skein.Slide Real SpatialFramedLink
open scoped ContDiff Topology Manifold

namespace Kirby.SlideHandlebody

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The motion of a loop down the annulus of a band to its far edge. -/
theorem exists_ambientIsotopy_lower {S : Set (EuclideanSpace ℝ (Fin 3))} (D : SlideData S)
    (X : Canon.Link) (j : Fin X.numComponents)
    (hX : ∀ k, k ≠ j → range (X.curve k) ⊆ S ∪ range D.a) :
    ∃ ψ : AmbientIsotopy, (∀ t, ψ.toFun 1 (D.b t) = D.b t - D.width • D.vb t) ∧
      ∀ k, k ≠ j → ∀ t, ψ.toFun 1 (X.curve k t) = X.curve k t := by
  have hw := D.width_pos
  have hm : ∀ u, smoothTransition u * D.width ∈ Icc 0 D.width := fun u =>
    ⟨mul_nonneg (smoothTransition.nonneg u) hw.le,
      mul_le_of_le_one_left hw.le (smoothTransition.le_one u)⟩
  obtain ⟨ψ, h0, hk⟩ := exists_ambientIsotopy_component X j
    (H := fun u t => D.b t - (smoothTransition u * D.width) • D.vb t)
    ((D.smooth_b.comp contDiff_snd).sub
      (((smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const).smul
        (D.smooth_vb.comp contDiff_snd)))
    (fun u =>
      { smooth := D.smooth_b.sub (D.smooth_vb.const_smul _)
        periodic := fun t => by simp only [D.periodic_b t, D.periodic_vb t]
        deriv_ne_zero := fun t => (D.independent_b _ (hm u) t).ne_zero 0
        eq_imp := fun x y h => (D.injective_annulus _ (hm u) _ (hm u) x y h).2 })
    fun u t k hk s h => by
      rcases hX k hk (mem_range_self s) with hs | ⟨x, hx⟩
      · exact D.spectators_annulus _ (hm u) t (h ▸ hs)
      · exact D.annulus_ne_a _ (hm u) t x (h.trans hx.symm)
  exact ⟨ψ, fun t => by simpa [smoothTransition.zero, smoothTransition.one] using h0 t, hk⟩

/-- The tube of a window as a tube family of its core. -/
theorem isOpenTubeFamily_window {S : Set (EuclideanSpace ℝ (Fin 3))} {D : SlideData S}
    (C : SlideWindow D) :
    (C.isSmoothTubeMap_tube.isEmbeddedLoop 0).toLink.IsOpenTubeFamily fun _ => C.tube where
  smooth _ := C.isSmoothTubeMap_tube.smooth
  periodic _ := C.isSmoothTubeMap_tube.periodic
  deriv_bijective _ := C.isSmoothTubeMap_tube.deriv_bijective
  eq_imp k l p q e := ⟨Subsingleton.elim (α := Fin 1) k l, C.isSmoothTubeMap_tube.eq_imp p q e⟩
  core _ _ := rfl

/-- **The common 2-handlebody of a band sum in normal form.** -/
theorem exists_common_of_sumLink {N M : SpatialFramedLink}
    (f : Fin N.numComponents ≃ Fin M.numComponents) {i j : Fin N.numComponents}
    {D : SlideData (spectators N i j)} {c d : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : IsBandCap c)
    (hd : IsBandCap d) (ha : D.a = N.curve i) (hva : D.va = N.framing i) (hb : D.b = N.curve j)
    (hvb : D.vb = N.framing j) (hM : D.IsSumLink N i j c d M f) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CompactSpace W)
      (_ : ChartedSpace (EuclideanHalfSpace 4) W) (_ : IsManifold (𝓡∂ 4) ∞ W)
      (o : Manifold.Orientation (𝓡∂ 4) W)
      (K K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) N.numComponents)
      (T : Knot.Tube K) (T' : Knot.Tube K'),
      haveI : IsManifold (𝓡∂ 4) 1 W := IsManifold.of_le (n := ∞) (by simp)
      K.IsotopicB (Knot.Link.ofPeriodOne N.toLink (Equiv.refl _)).toSphere ∧
      K'.IsotopicB (Knot.Link.ofPeriodOne M.toLink f).toSphere ∧
      (∀ k, (T.corePair k).sphereLinkingNumber 0 1 = N.framingNumber k) ∧
      (∀ k, (T'.corePair k).sphereLinkingNumber 0 1 = M.framingNumber (f k)) ∧
      (∃ φ g η, IsTwoHandlebodyData o T φ g η) ∧ ∃ φ g η, IsTwoHandlebodyData o T' φ g η := by
  classical
  obtain ⟨C⟩ := SlideWindow.exists_window D
  have hij := hM.ne
  have hfij : f i ≠ f j := f.injective.ne hij
  set far : ℝ → E3 := fun t => D.b t - D.width • D.vb t
  have hspec : ∀ k, k ≠ i → k ≠ j → range (N.curve k) ⊆ spectators N i j := fun k hi hj =>
    subset_iUnion (fun k : {k // k ≠ i ∧ k ≠ j} => range (N.curve k)) ⟨k, hi, hj⟩
  have hcap := C.isBandCap_cap
  have hcore : ∀ t, C.tube (t, 0) = far (C.rho.toFun t) := C.tube_core
  have hMj : M.curve (f j) = far := hM.curve_over
  -- the band sum by the caps of the window
  have hne : ∀ k, k ≠ f i → ∀ s t,
      D.sumCurve (windowCap C.eps) (windowCap C.eps) s ≠ M.curve k t := fun k hk s t e => by
    obtain ⟨k, rfl⟩ := f.surjective k
    by_cases hkj : k = j
    · subst hkj
      rw [hMj] at e
      exact D.sumCurve_ne_annulus hcap hcap (right_mem_Ioc.2 D.width_pos) s t e
    · have hki : k ≠ i := fun h => hk (h ▸ rfl)
      rw [hM.curve_of_ne k hki hkj] at e
      exact D.sumCurve_notMem hcap hcap s (e ▸ hspec k hki hkj (mem_range_self t))
  have hsl := C.isEmbeddedLoop_sum
  have hfit₀ : FitsAt M (f i) (D.sumCurve (windowCap C.eps) (windowCap C.eps))
      (D.sumFraming (windowCap C.eps) (windowCap C.eps)) :=
    ⟨hsl.smooth, hsl.periodic, hsl.deriv_ne_zero, hsl.eq_imp, hne,
      D.contDiff_sumFraming hcap hcap, D.periodic_sumFraming, fun t r e => by
        have := (LinearIndependent.pair_iff.1 (D.linearIndependent_sum hcap hcap t) r (-1)
          (by rw [e]; module)).2
        norm_num at this⟩
  set M' := replace hfit₀
  have hM' : D.IsSumLink N i j (windowCap C.eps) (windowCap C.eps) M' f :=
    { ne := hij
      curve_sum := replace_curve_self hfit₀
      framing_sum := replace_framing_self hfit₀
      curve_over := (replace_curve_of_ne hfit₀ hfij.symm).trans hM.curve_over
      framing_over := (replace_framing_of_ne hfit₀ hfij.symm).trans hM.framing_over
      curve_of_ne := fun k hi hj =>
        (replace_curve_of_ne hfit₀ (f.injective.ne hi)).trans (hM.curve_of_ne k hi hj)
      framing_of_ne := fun k hi hj =>
        (replace_framing_of_ne hfit₀ (f.injective.ne hi)).trans (hM.framing_of_ne k hi hj) }
  obtain ⟨hacr, hacrk⟩ := C.acrossFraming_props
  have hsumk : HasPushOffLinking (D.sumCurve (windowCap C.eps) (windowCap C.eps)) C.acrossFraming
      (M.framingNumber (f i)) := by
    refine hacrk _ ?_
    have hk : M'.framingNumber (f i) = M.framingNumber (f i) :=
      (hM'.framingNumber_eq hcap hcap ha hva hb hvb).trans
        (hM.framingNumber_eq hc hd ha hva hb hvb).symm
    have h := M'.hasPushOffLinking_framingNumber (f i)
    rw [show M'.curve (f i) = _ from hM'.curve_sum,
      show M'.framing (f i) = _ from hM'.framing_sum] at h
    exact hk ▸ h
  have hfit₁ : FitsAt M (f i) (D.sumCurve (windowCap C.eps) (windowCap C.eps)) C.acrossFraming :=
    ⟨hsl.smooth, hsl.periodic, hsl.deriv_ne_zero, hsl.eq_imp, hne, hacr⟩
  set M₁ := replace hfit₁
  have hM₁j : M₁.curve (f j) = far ∧ M₁.framing (f j) = D.vb :=
    ⟨(replace_curve_of_ne hfit₁ hfij.symm).trans hM.curve_over,
      (replace_framing_of_ne hfit₁ hfij.symm).trans hM.framing_over⟩
  -- the far edge in the time of the window
  have hjl : IsEmbeddedLoop (M.curve (f j)) :=
    ⟨M.smooth _, M.periodic _, M.deriv_ne_zero _, fun s t e => (M.eq_imp _ _ s t e).2⟩
  have hfit₂ : FitsAt M₁ (f j) (fun t => C.tube (t, 0)) (fun t => D.vb (C.rho.toFun t)) :=
    { smooth := (C.isSmoothTubeMap_tube.isEmbeddedLoop 0).smooth
      periodic := (C.isSmoothTubeMap_tube.isEmbeddedLoop 0).periodic
      deriv_ne_zero := (C.isSmoothTubeMap_tube.isEmbeddedLoop 0).deriv_ne_zero
      eq_imp := (C.isSmoothTubeMap_tube.isEmbeddedLoop 0).eq_imp
      ne_curve := fun k hk s t e => by
        rw [hcore, ← congrFun hM₁j.1] at e
        exact hk (M₁.eq_imp _ _ _ _ e).1.symm
      isFraming := by
        have := (M₁.isFraming (f j)).comp C.rho.smooth
          (fun t => ⟨1, by simp [C.rho.map_add_one]⟩) (M₁.smooth (f j))
        rw [hM₁j.1, hM₁j.2] at this
        rwa [funext hcore] }
  set M₂ := replace hfit₂
  have hM₂i : M₂.curve (f i) = D.sumCurve (windowCap C.eps) (windowCap C.eps) ∧
      M₂.framing (f i) = C.acrossFraming :=
    ⟨(replace_curve_of_ne hfit₂ hfij).trans (replace_curve_self hfit₁),
      (replace_framing_of_ne hfit₂ hfij).trans (replace_framing_self hfit₁)⟩
  have hM₂j : M₂.curve (f j) = (fun t => C.tube (t, 0)) ∧
      M₂.framing (f j) = fun t => D.vb (C.rho.toFun t) :=
    ⟨replace_curve_self hfit₂, replace_framing_self hfit₂⟩
  have hM₂k : ∀ k, k ≠ i → k ≠ j →
      M₂.curve (f k) = N.curve k ∧ M₂.framing (f k) = M.framing (f k) := fun k hi hj =>
    ⟨(replace_curve_of_ne hfit₂ (f.injective.ne hj)).trans
        ((replace_curve_of_ne hfit₁ (f.injective.ne hi)).trans (hM.curve_of_ne k hi hj)),
      (replace_framing_of_ne hfit₂ (f.injective.ne hj)).trans
        (replace_framing_of_ne hfit₁ (f.injective.ne hi))⟩
  have hn₂ : ∀ k, M₂.framingNumber (f k) = M.framingNumber (f k) := fun k => by
    refine M₂.framingNumber_eq_of_hasPushOffLinking (f k) ?_
    by_cases hki : k = i
    · subst hki
      rw [hM₂i.1, hM₂i.2]; exact hsumk
    by_cases hkj : k = j
    · subst hkj
      rw [hM₂j.1, hM₂j.2, funext hcore]
      have := hasPushOffLinking_comp hjl (M.isFraming (f k)) C.rho
        (M.hasPushOffLinking_framingNumber (f k))
      rwa [hM.framing_over, hMj] at this
    · rw [(hM₂k k hki hkj).1, (hM₂k k hki hkj).2, ← hM.curve_of_ne k hki hkj]
      exact M.hasPushOffLinking_framingNumber (f k)
  -- the tubes
  obtain ⟨w, hP, I, τ, τ', hτ, hτ', hPk, hnear, hmoved⟩ :=
    C.exists_pushedTubes M₂ hfij hM₂i.1 hM₂i.2 hM₂j.1 hM₂j.2 fun k hi hj => by
      obtain ⟨k, rfl⟩ := f.surjective k
      rw [(hM₂k k (fun h => hi (h ▸ rfl)) (fun h => hj (h ▸ rfl))).1]
      exact hspec k (fun h => hi (h ▸ rfl)) (fun h => hj (h ▸ rfl))
  set P := replace hP
  have hnP : ∀ k, P.framingNumber (f k) = N.framingNumber k := fun k => by
    by_cases hki : k = i
    · subst hki
      exact hPk _ (C.fingerFraming_linking (ha ▸ hva ▸ N.hasPushOffLinking_framingNumber k))
    · refine (P.framingNumber_eq_of_hasPushOffLinking (f k) ?_).trans
        ((hn₂ k).trans (hM.framingNumber_eq_of_ne hb hvb hki))
      rw [show P.curve (f k) = M₂.curve (f k) from replace_curve_of_ne hP (f.injective.ne hki),
        show P.framing (f k) = M₂.framing (f k) from
          replace_framing_of_ne hP (f.injective.ne hki)]
      exact M₂.hasPushOffLinking_framingNumber (f k)
  -- in the sphere
  set S := (Knot.Tube.ofPeriodOne (isOpenTubeFamily_window C) (Equiv.refl (Fin 1))).toSphere
  set T := (Knot.Tube.ofPeriodOne hτ'.1 f).toSphere
  set T' := (Knot.Tube.ofPeriodOne hτ.1 f).toSphere
  have hcol : ∀ (θ : ℝ) (z : ℂ), collarMap S 0 (Complex.exp ((θ : ℂ) * Complex.I), z) =
      (Knot.stereoInv (C.tube ((2 * π)⁻¹ * θ, z)) : EuclideanSpace ℝ (Fin 4)) := fun θ z => by
    rw [← Circle.coe_exp, collarMap, (Circle.exp θ).norm_coe, show (2 : ℝ) - 1 = 1 by norm_num,
      one_smul]
    exact congrArg Subtype.val (tube_apply_arg_exp S 0 θ z)
  have hpush : IsPushed I S j T' T :=
    { eq_left := fun t z hz => congrArg Knot.stereoInv (hnear _ z hz).1
      eq_right := fun t z hz => congrArg Knot.stereoInv (hnear _ z hz).2
      moved := fun k hk t z _ => by
        rcases hmoved (f k) (f.injective.ne hk) ((2 * π)⁻¹ * t) z with
          ⟨h, e⟩ | ⟨u, v, u', v', hv, e, hv', e', hp⟩
        · refine .inl ⟨fun q hq he => ?_, congrArg Knot.stereoInv e⟩
          rw [collarMap, hq, show (2 : ℝ) - 1 = 1 by norm_num, one_smul] at he
          exact h _ _ (Knot.stereoInv_injective (Subtype.coe_injective he))
        · refine .inr ⟨(Complex.exp ((2 * π * u : ℝ) * Complex.I), v),
            Complex.norm_exp_ofReal_mul_I _, hv, ?_, by rw [hp]; exact hv', ?_⟩
          · rw [hcol, inv_mul_cancel_left₀ (by positivity)]
            exact congrArg (fun p => (Knot.stereoInv p : EuclideanSpace ℝ (Fin 4))) e
          · rw [hp, hcol, inv_mul_cancel_left₀ (by positivity)]
            exact congrArg (fun p => (Knot.stereoInv p : EuclideanSpace ℝ (Fin 4))) e' }
  have : NeZero N.numComponents := ⟨(i.pos).ne'⟩
  obtain ⟨W, i₁, i₂, i₃, i₄, i₅, o, hW', hW⟩ := exists_common_twoHandlebodyData hpush
  -- the isotopies
  obtain ⟨ψ₁, hψ₁, hψ₁k⟩ := exists_ambientIsotopy_lower D N.toLink j fun k hk => by
    by_cases hki : k = i
    · rw [hki, ← ha]; exact subset_union_right
    · exact (hspec k hki hk).trans subset_union_left
  obtain ⟨H, W₀, α, hH, -, hHl, -, hH1, -, hH0, hHS, hHfar⟩ := C.exists_fingerMotion
  obtain ⟨ψ₂, hψ₂, hψ₂k⟩ := exists_ambientIsotopy_component M₂.toLink (f i) hH hHl
    fun u t k hk s h => by
      obtain ⟨k, rfl⟩ := f.surjective k
      by_cases hkj : k = j
      · rw [hkj, hM₂j.1] at h
        exact hHfar u t _ (h.trans (hcore s))
      · have hki : k ≠ i := fun h => hk (h ▸ rfl)
        rw [(hM₂k k hki hkj).1] at h
        exact hHS u t (h ▸ hspec k hki hkj (mem_range_self s))
  let r : Fin N.numComponents → CircleReparam := fun k =>
    if k = i then α.symm else if k = j then C.rho.symm else .id
  have hmove : ∀ (k : Fin N.numComponents) (t : ℝ),
      ψ₂.toFun 1 (ψ₁.toFun 1 (N.curve k t)) = P.curve (f k) ((r k).toFun t) := fun k t => by
    by_cases hki : k = i
    · subst hki
      refine Eq.trans ?_
        (congrFun (show P.curve (f k) = C.fingerCurve from replace_curve_self hP) _).symm
      rw [hψ₁k k hij t, ← ha]
      simp only [r, if_true]
      rw [← comp_reparam_symm D.a α t, ← (hH0 _).1, hψ₂, hH1]
    by_cases hkj : k = j
    · subst hkj
      refine Eq.trans ?_ (congrFun (show P.curve (f k) = M₂.curve (f k) from
        replace_curve_of_ne hP (f.injective.ne hki)) _).symm
      rw [← hb, hψ₁]
      have e : far t = M₂.curve (f k) (C.rho.symm.toFun t) := by
        rw [hM₂j.1]
        exact ((hcore _).trans (congrArg far (C.rho.toFun_symm t))).symm
      simp only [r, if_neg hki, if_true]
      rw [show D.b t - D.width • D.vb t = _ from e, hψ₂k _ (f.injective.ne hki)]
    · refine Eq.trans ?_ (congrFun (show P.curve (f k) = M₂.curve (f k) from
        replace_curve_of_ne hP (f.injective.ne hki)) _).symm
      simp only [r, if_neg hki, if_neg hkj]
      rw [hψ₁k k hkj t, ← (hM₂k k hki hkj).1, hψ₂k _ (f.injective.ne hki)]
      rfl
  have hiso : (Knot.Link.ofPeriodOne N.toLink (Equiv.refl _)).IsotopicB
      (Knot.Link.ofPeriodOne P.toLink f) := by
    refine Knot.Link.isotopicB_ofPeriodOne (M := P.toLink) f (ψ₁.trans ψ₂) r fun k t => ?_
    show ψ₂.toFun 1 (ψ₁.toFun 1 (N.curve k ((2 * π)⁻¹ * (2 * π * t)))) = _
    rw [inv_mul_cancel_left₀ (by positivity)]
    exact hmove k t
  obtain ⟨Φ, hΦ, hΦS⟩ := exists_ambientIsotopy_caps D hc hd hcap hcap
  let r' : Fin N.numComponents → CircleReparam := fun k => if k = j then C.rho.symm else .id
  have hmove' : ∀ (k : Fin N.numComponents) (t : ℝ),
      Φ.toFun 1 (M.curve (f k) t) = M₂.curve (f k) ((r' k).toFun t) := fun k t => by
    by_cases hkj : k = j
    · subst hkj
      refine Eq.trans ?_ (congrFun hM₂j.1 _).symm
      simp only [r', if_true]
      rw [hMj, hΦS _ (.inr (mem_range_self t))]
      exact ((hcore _).trans (congrArg far (C.rho.toFun_symm t))).symm
    by_cases hki : k = i
    · subst hki
      refine Eq.trans ?_ (congrFun hM₂i.1 _).symm
      simp only [r', if_neg hkj]
      rw [hM.curve_sum, hΦ]
      rfl
    · refine Eq.trans ?_ (congrFun (hM₂k k hki hkj).1 _).symm
      simp only [r', if_neg hkj]
      rw [hM.curve_of_ne k hki hkj, hΦS _ (.inl (hspec k hki hkj (mem_range_self t)))]
      rfl
  have hiso' : (Knot.Link.ofPeriodOne M.toLink f).IsotopicB
      (Knot.Link.ofPeriodOne M₂.toLink f) := by
    refine Knot.Link.isotopicB_ofPeriodOne (M := M₂.toLink) f Φ r' fun k t => ?_
    show Φ.toFun 1 (M.curve (f k) ((2 * π)⁻¹ * (2 * π * t))) = _
    rw [inv_mul_cancel_left₀ (by positivity)]
    exact hmove' k t
  refine ⟨W, i₁, i₂, i₃, i₄, i₅, o, _, _, T, T', hiso.symm.toSphere, hiso'.symm.toSphere,
    fun k => (Knot.Tube.sphereLinkingNumber_corePair_ofPeriodOne hτ' f k).trans (hnP k),
    fun k => (Knot.Tube.sphereLinkingNumber_corePair_ofPeriodOne hτ f k).trans (hn₂ k), hW, hW'⟩

end Kirby.SlideHandlebody

end
