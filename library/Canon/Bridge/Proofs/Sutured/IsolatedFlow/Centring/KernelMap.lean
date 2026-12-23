/-
A map to the circle on the diagram from integers on the saddles that kill the loops of the sheet.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Centring.EntryMap
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Centring.SutureDiscs
import Canon.Lemmas.Topology.CircleMissesPoint

/-!
# The map of the whole diagram that reads the integers

On a section let loops detect the logarithms of maps to the circle, and let integers on the
saddles be exponents of a product of dual maps with degree zero along these loops.  The map read
next to the entries then has, times a power of the map that gives the levels, an extension over
the feet of the suture discs: a map of the whole diagram with degree zero along the lower circles,
along the upper circles off the middle and along the loops, and with the given integers on the
middle upper circles.

## Main results

* `Circle.degree_eq_zero_of_missed`
* `Canon.Sutured.FilledFlow.Reading.exists_kernelMap`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff Real

namespace Canon.Sutured.FilledFlow.Reading

open FloerAnalysis (coordCircle curvePath)

/-- A map to the circle that misses a point has degree zero. -/
theorem _root_.Circle.degree_eq_zero_of_missed (f : C(Circle, Circle)) (c : Circle) (h : ∀ z, f z ≠ c) :
    Circle.degree f = 0 := by
  obtain ⟨θ, hθ⟩ := Circle.exists_continuous_lift_of_forall_ne f c h
  obtain ⟨α, rfl⟩ := Circle.exp_surjective c
  exact Bruschlinsky.isNull_iff_degree_eq_zero.1
    ⟨ContinuousMap.const _ α + θ, fun z => by simp [hθ, Circle.exp_add]⟩

variable {M : ClosedOrientedManifold 3} {K : Knot.Link (𝓡 3) M.carrier 1} {h s : M.carrier → ℝ}
  {F : SideFlow (Manifold.Orientation.ofOther M.orientation) h s} {G : FilledFlow K F}
  {D : FloerAnalysis.PointedDiagram} {z : Fin D.k → D.Surface} (R : G.Reading D z)

/-- **The map of the whole diagram that reads the integers.** -/
theorem exists_kernelMap {T : Knot.Tube K} {r : ℝ} (he : IsExteriorSide T r h s)
    {S K' : Set M.carrier} (hS : F.IsSection S) (hK' : IsCompact K')
    (hSK : ∀ x, x ∈ S ↔ x ∈ K' ∧ 0 < h x) (hK'h : ∀ x ∈ K', 0 ≤ h x)
    (hfin : (R.back '' {x ∈ K' | h x = 0 ∧ s x = 0}).Finite)
    {κ : Type*} [Fintype κ] (q : κ → D.Surface) {rA rB : κ → Fin D.d}
    (hq : ∀ k, (∃ p ∈ S, R.back p = q k) ∧ q k ∈ range (D.lower (rA k)) ∧
      q k ∈ range (D.upper (rB k)))
    (hlowS : ∀ p ∈ S, ∀ a, R.back p ∈ range (D.lower a) → a ∈ range rA)
    (hupS : ∀ p ∈ S, ∀ b, R.back p ∈ range (D.upper b) → b ∈ range rB)
    (hcross : ∀ p ∈ S, ∀ j k, R.back p ∈ range (D.lower (rA j)) →
      R.back p ∈ range (D.upper (rB k)) → j = k ∧ R.back p = q k)
    (hout : ∀ k, ∀ x ∈ closure {p | p ∈ S ∧ R.back p ∈ range (D.lower (rA k))},
      h x = 0 → 0 < s x)
    (hin : ∀ k, ∀ x ∈ closure {p | p ∈ S ∧ R.back p ∈ range (D.upper (rB k))},
      h x = 0 → s x < 0)
    {u : Fin D.d → C(D.Surface, Circle)} (hu : ∀ a x, u a x = -1 ↔ x ∈ range (D.lower a))
    {ν : D.Surface → ℤˣ}
    (hsign : ∀ a b t θ, D.lower a t = D.upper b (Circle.exp θ) → ∀ᶠ w in 𝓝[≠] θ,
      ((ν (D.lower a t) : ℤ) : ℝ) * (w - θ) * (u a (D.upper b (Circle.exp w)) : ℂ).im < 0)
    {n : Type*} [Finite n] (p : n → C(Circle, D.Surface)) (hp : ∀ j t, p j t ∈ R.back '' S)
    (hlog : ∀ W : C(D.Surface, Circle), (∀ j, Circle.degree (W.comp (p j)) = 0) →
      ∃ ℓ : C(S, ℝ), ∀ x : S, Circle.exp (ℓ x) = W (R.back x))
    (m : Fin D.k) {U : TopologicalSpace.Opens D.Surface} (v : C(U, Circle))
    (hU : (U : Set D.Surface) = {D.w m, z m}ᶜ)
    (hdisp : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (h : ∀ ζ, coordCircle (z m) ε ζ ∈ U)
      (hc : Continuous fun ζ => (⟨coordCircle (z m) ε ζ, h ζ⟩ : U)),
      Circle.displacement v
        (curvePath (fun ζ => (⟨coordCircle (z m) ε ζ, h ζ⟩ : U)) hc 0 (2 * π)) = 1)
    (hlow : ∀ a ζ (h : D.lower a ζ ∈ U), (v ⟨D.lower a ζ, h⟩ : ℂ) ≠ -Complex.I)
    (hupp : ∀ b ζ (h : D.upper b ζ ∈ U), (v ⟨D.upper b ζ, h⟩ : ℂ) ≠ Complex.I)
    (hloop : ∀ j (δ : C(Circle, U)), (∀ t, (δ t : D.Surface) = p j t) →
      Circle.degree (v.comp δ) = 0)
    (l : κ → ℤ)
    (hl : ∀ j, ∑ k, l k * ((ν (q k) : ℤ) * Circle.degree ((u (rA k)).comp (p j))) = 0) :
    ∃ Z : C(D.Surface, Circle),
      (∀ a, Circle.degree (Z.comp ⟨D.lower a, D.isCurveFamily_lower.continuous a⟩) = 0) ∧
      (∀ k, Circle.degree
        (Z.comp ⟨D.upper (rB k), D.isCurveFamily_upper.continuous (rB k)⟩) = l k) ∧
      (∀ b, b ∉ range rB →
        Circle.degree (Z.comp ⟨D.upper b, D.isCurveFamily_upper.continuous b⟩) = 0) ∧
      ∀ j, Circle.degree (Z.comp (p j)) = 0 := by
  classical
  -- the product of the dual maps has a logarithm on the section
  obtain ⟨ℓ, hℓ⟩ := hlog (∏ k, u (rA k) ^ (l k * ν (q k))) fun j => by
    have key : ∀ s : Finset κ, Bruschlinsky.cls (∏ k ∈ s, u (rA k) ^ (l k * (ν (q k) : ℤ))) =
        ∑ k ∈ s, (l k * (ν (q k) : ℤ)) • Bruschlinsky.cls (u (rA k)) := fun s => by
      induction s using Finset.induction_on with
      | empty => rfl
      | insert k s hk ih =>
        rw [Finset.prod_insert hk, Finset.sum_insert hk, Bruschlinsky.cls_mul,
          Bruschlinsky.cls_zsmul, ih]
    rw [← Bruschlinsky.degree_cls, key, map_sum, ← hl j]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_zsmul, Bruschlinsky.degree_cls, smul_eq_mul, mul_assoc]
  obtain ⟨Z₀, hZS, hZlow, hZup, hZmid⟩ := R.exists_entryMap he hS hK' hSK hK'h q hq hlowS hupS
    hcross hout hin hu hsign l ℓ fun x => by
      rw [hℓ, ContinuousMap.prod_apply]
      simp only [ContinuousMap.zpow_apply]
  -- the circles and the loops miss the feet of the suture discs
  set A : Set D.Surface :=
    (⋃ a, range (D.lower a)) ∪ (⋃ b, range (D.upper b)) ∪ ⋃ j, range (p j)
  have hA : IsClosed A :=
    ((isClosed_iUnion_of_finite fun a =>
      (isCompact_range (D.isCurveFamily_lower.continuous a)).isClosed).union
      (isClosed_iUnion_of_finite fun b =>
        (isCompact_range (D.isCurveFamily_upper.continuous b)).isClosed)).union
      (isClosed_iUnion_of_finite fun j => (isCompact_range (p j).continuous).isClosed)
  have hAd : ∀ x, h x ≤ 0 → s x = 0 → R.back x ∉ A := fun x hx hs hxA => by
    obtain ⟨hr, hoff⟩ := R.back_mem_offCurves_of_outside he hx hs
    rcases hxA with (ha | hb) | hj
    · exact hoff (Or.inl ha)
    · exact hoff (Or.inr hb)
    obtain ⟨j, t, ht⟩ := mem_iUnion.1 hj
    obtain ⟨y, hy, hyt⟩ := hp j t
    have hy' := R.collar_back (G.mem_range_of_section he.contMDiff_height.continuous hS hy)
    rw [hyt, ht] at hy'
    refine (hS.pos y hy).not_ge ?_
    have e : G.flow.flow ((G.middle.coords y).2 - (G.middle.coords x).2) x = y := by
      have h' := congrArg (G.flow.flow ((G.middle.coords y).2 - (G.middle.coords x).2))
        (R.collar_back hr)
      rw [G.middle.flow_collar, sub_add_cancel] at h'
      exact h'.symm.trans hy'
    exact e ▸ G.flow_nonpos hx hs _
  obtain ⟨Z, N, hZ⟩ := R.exists_extension_off_sutures he m hA hAd hfin
    (image_mono fun x hx => ⟨hx.2.1.le, hx.2.2⟩) v hU hdisp Z₀
  have hAU : ∀ y ∈ A, y ∈ U := fun y hy => by
    obtain ⟨⟨a, ha, ea⟩, b, hb, eb⟩ := R.basepoints_mem_back he m
    rw [← SetLike.mem_coe, hU]
    rintro (rfl | rfl)
    · exact hAd a ha.1 ha.2 (ea.symm ▸ hy)
    · exact hAd b hb.1 hb.2 (eb.symm ▸ hy)
  have hAQ : ∀ y ∈ A, y ∈ (R.back '' {x ∈ K' | h x = 0 ∧ s x = 0})ᶜ := fun y hy => by
    rintro ⟨x, ⟨-, hx, hs⟩, rfl⟩
    exact hAd x hx.le hs hy
  have main : ∀ (γ : C(Circle, D.Surface)) (hγ : ∀ t, γ t ∈ A),
      Circle.degree (v.comp ⟨fun t => ⟨γ t, hAU _ (hγ t)⟩, γ.continuous.subtype_mk _⟩) = 0 →
      Circle.degree (Z.comp γ) =
        Circle.degree (Z₀.comp ⟨fun t => ⟨γ t, hAQ _ (hγ t)⟩, γ.continuous.subtype_mk _⟩) :=
    fun γ hγ h0 => by
      rw [hZ γ hγ (fun t => hAQ _ (hγ t)) fun t => hAU _ (hγ t), h0, mul_zero, add_zero]
  have hmiss : ∀ (γ : C(Circle, U)) (c : Circle), (∀ t, v (γ t) ≠ c) →
      Circle.degree (v.comp γ) = 0 := fun γ c hc => Circle.degree_eq_zero_of_missed _ c hc
  refine ⟨Z, fun a => ?_, fun k => ?_, fun b hb => ?_, fun j => ?_⟩
  · have hmem : ∀ t, D.lower a t ∈ A := fun t => Or.inl (Or.inl (mem_iUnion.2 ⟨a, t, rfl⟩))
    rw [main _ hmem (hmiss _ (Circle.exp (-(π / 2))) fun t e => hlow a t _ ((congrArg
      Subtype.val e).trans (by simp [Circle.coe_exp])))]
    exact hZlow a _ fun t => rfl
  · have hmem : ∀ t, D.upper (rB k) t ∈ A := fun t => Or.inl (Or.inr (mem_iUnion.2 ⟨_, t, rfl⟩))
    rw [main _ hmem (hmiss _ (Circle.exp (π / 2)) fun t e => hupp _ t _ ((congrArg
      Subtype.val e).trans (by simp [Circle.coe_exp, Complex.exp_pi_div_two_mul_I])))]
    exact hZmid k _ fun t => rfl
  · have hmem : ∀ t, D.upper b t ∈ A := fun t => Or.inl (Or.inr (mem_iUnion.2 ⟨b, t, rfl⟩))
    rw [main _ hmem (hmiss _ (Circle.exp (π / 2)) fun t e => hupp _ t _ ((congrArg
      Subtype.val e).trans (by simp [Circle.coe_exp, Complex.exp_pi_div_two_mul_I])))]
    exact hZup b hb _ fun t => rfl
  · have hmem : ∀ t, p j t ∈ A := fun t => Or.inr (mem_iUnion.2 ⟨j, t, rfl⟩)
    rw [main _ hmem (hloop j _ fun t => rfl)]
    exact hZS _ fun t => hp j t

end Canon.Sutured.FilledFlow.Reading

end
