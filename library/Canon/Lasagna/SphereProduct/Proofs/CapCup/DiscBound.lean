/-
The homology of a link with a component that bounds a disc, for every chart of the disc.
-/
import Canon.Lasagna.SphereProduct.Proofs.CapCup.DiscDots
import Canon.Lasagna.SphereProduct.Proofs.CapCup.LikeAssembly
import Canon.Lasagna.SphereProduct.Proofs.CapCup.NegatedFraming

/-!
# The bound for a component that bounds a disc

A framed link which in a chart is the unit circle, framed by the vertical, and the other components
stay off the chart: the homology modulo the dot on the circle is no bigger than that of the other
components.  The circle may have either direction: if the ball of the neck does not keep the
orientation, all framings are negated and the height is turned.

## Main results

* `StatementNotions.finrank_quotient_le_of_disc`: the bound.
-/

open scoped Manifold ContDiff Topology DirectSum
open Set Metric Function Module
open Lasagna
open Lasagna.LevelSheet (Slice)

noncomputable section

namespace StatementNotions

attribute [local instance] optionOrder

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere. -/
private abbrev S3 : Type := sphere (0 : E4) 1

variable {q : Slice → S3} {K K' rest : SphereLink}

/-- **The bound for a component that bounds a disc.**  Let a framed link be the unit circle in a
chart about the closed unit disc, framed by the vertical, and let the other components be off the
chart.  The homology modulo the dot on the circle is no bigger than that of the other
components. -/
theorem finrank_quotient_le_of_disc {k : Type} [Field k] [CharZero k] {A : Theory.{0} k 2}
    (hA : A.IsKhRTwo) {x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)} (hx : A.IsDot x)
    {V : Set Slice} (hV : IsOpen V) (hq : ContMDiffOn 𝓘(ℝ, Slice) (𝓡 3) ∞ q V) (hinj : InjOn q V)
    (himm : ∀ p ∈ V, Injective (mfderiv 𝓘(ℝ, Slice) (𝓡 3) q p))
    (hVd : ∀ w : ℂ, ‖w‖ ≤ 1 → ((w, 0) : Slice) ∈ V) {σ : ℝ} (hσ : σ * σ = 1)
    (hK : K.IsPlanarLevel q V fun w => σ * (‖w‖ ^ 2 - 1))
    (hrest : ∀ p ∈ rest.carrier, p ∉ q '' V)
    (hoff : ∀ v : TangentBundle (𝓡 3) S3, v.proj ∉ q '' V →
      (v ∈ K.tangents ↔ v ∈ rest.tangents) ∧ (v ∈ K.framing ↔ v ∈ rest.framing))
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {C : Diagram (fun _ : Unit => K) K}
    (hbC : ∀ p ∈ closedBall (0 : E4) 1, (C.ball ()).toFun p = s • p)
    (hcC : C.surface.carrier = K.cone s)
    {F : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => K) K} (hF : C.IsDottedOn F)
    {w : ℂ} (hw : ‖w‖ = 1) (h0 : ∃ t : ℝ, 0 < t ∧ (F.ball none).toFun 0 = t • (q (w, 0) : E4)) :
    finrank k ((⨁ p, A.space K p) ⧸ LinearMap.range (A.dotMap F x)) ≤
      finrank k (⨁ p, A.space rest p) := by
  have hσ0 : σ ≠ 0 := fun e => by simp [e] at hσ
  obtain ⟨Q, hQ, hQi, hQd, hQV, hQc, hQK⟩ := exists_squeezedChart hV hq hinj himm hVd
  -- the circle of radius `3 / 5`
  have hsq : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w => by
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  have hK' := hQK K σ hσ0 hK
  simp only [hsq] at hK'
  set w₀ : ℂ := (3 / 5 : ℝ) • w with hw₀
  have hw₀' : w₀.re ^ 2 + w₀.im ^ 2 = 9 / 25 := by
    rw [← hsq, hw₀, norm_smul, hw]
    norm_num
  rw [← hQc w hw] at h0
  -- the other components
  have hrest' : ∀ p ∈ rest.carrier, p ∉ range Q := fun p hp h => hrest p hp (hQV h)
  have hoff' : ∀ v : TangentBundle (𝓡 3) S3, v.proj ∉ range Q →
      (v ∈ K.tangents ↔ v ∈ rest.tangents) ∧ (v ∈ K.framing ↔ v ∈ rest.framing) := fun v hv => by
    by_cases hvV : v.proj ∈ q '' V
    · have hnK : v.proj ∉ K.carrier := fun h => by
        obtain ⟨⟨u, z⟩, hp, e⟩ := hvV
        obtain ⟨hz, hu⟩ := (hK.mem_carrier _ hp).1 (e ▸ h)
        obtain rfl : z = 0 := hz
        exact hv ⟨_, (hQc u ((pow_eq_one_iff_of_nonneg (norm_nonneg u) two_ne_zero).1
          (sub_eq_zero.1 ((mul_eq_zero.1 hu).resolve_left hσ0)))).trans e⟩
      have hnr : v.proj ∉ rest.carrier := fun h => hrest _ h hvV
      exact ⟨iff_of_false (fun h => hnK (mem_image_of_mem _ h)) fun h => hnr (mem_image_of_mem _ h),
        iff_of_false (fun h => hnK (K.proj_mem_carrier_of_mem_framing h)) fun h =>
          hnr (rest.proj_mem_carrier_of_mem_framing h)⟩
    · exact hoff v hvV
  obtain ⟨Q', hQ', b, hb⟩ := exists_discBall hQ hQi hQd hσ0
  rcases hQ' with rfl | rfl
  · exact finrank_quotient_le_of_ball hA hx hQ hQi hQd hσ hb hK' hrest' hoff' hs hbC hcC hF hw₀' h0
  -- the framings are negated
  obtain ⟨K₁, ht, hf, e, he⟩ := exists_negatedFraming hA K
  obtain ⟨rest₁, ht', hf', e', -⟩ := exists_negatedFraming hA rest
  have hcar : ∀ {L L' : SphereLink}, L'.tangents = L.tangents → L'.carrier = L.carrier :=
    fun {L L'} h => by rw [OrientedFramedLink.carrier, h]; rfl
  have hrange : range (Q ∘ turnHeight) = range Q := turnHeight.surjective.range_comp Q
  have hK₁ := isPlanarLevel_comp_turnHeight hQ ht hf hK'
  have hturn : (Q ∘ turnHeight) (w₀, 0) = Q (w₀, 0) := congrArg Q (Prod.ext rfl neg_zero)
  have hq₀ : Q (w₀, 0) ∈ K.carrier :=
    (hK'.mem_carrier _ (mem_univ _)).2 ⟨rfl, by simp only [hw₀', sub_self, mul_zero]⟩
  obtain ⟨C₁, F₁, hb₁, hc₁, hF₁, h₁⟩ := exists_dottedCylinder K₁ (hcar ht ▸ hq₀)
  have h2 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have key := finrank_quotient_le_of_ball hA hx (contMDiff_comp_turnHeight hQ)
    (hQi.comp turnHeight.injective) (injective_mfderiv_comp_turnHeight hQ hQd) hσ hb hK₁
    (rest := rest₁) (fun p hp => hrange ▸ hrest' p (hcar ht' ▸ hp))
    (fun v hv => by
      rw [hrange] at hv
      rw [ht, ht', hf, hf']
      exact ⟨(hoff' v hv).1, (hoff' ⟨v.proj, -v.2⟩ hv).2⟩)
    h2 hb₁ hc₁ hF₁ hw₀' ⟨3 / 4, by norm_num, by rw [h₁, hturn]⟩
  rw [e'.finrank_eq]
  refine (LinearEquiv.finrank_eq (Submodule.Quotient.equiv _ (LinearMap.range (A.dotMap F₁ x)) e
    (le_antisymm ?_ ?_))).trans_le key
  · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨e v, (he _ hq₀ hs h2 hbC hb₁ hcC hc₁ hF hF₁ h0 ⟨3 / 4, by norm_num, h₁⟩ Even.zero x
      v).symm⟩
  · rintro _ ⟨v, rfl⟩
    refine ⟨_, ⟨e.symm v, rfl⟩, ?_⟩
    exact (he _ hq₀ hs h2 hbC hb₁ hcC hc₁ hF hF₁ h0 ⟨3 / 4, by norm_num, h₁⟩ Even.zero x
      (e.symm v)).trans (congrArg _ (e.apply_symm_apply v))

end StatementNotions

end
