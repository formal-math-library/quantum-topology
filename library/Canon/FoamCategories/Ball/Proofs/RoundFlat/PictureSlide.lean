/-
Two placements of one diagram on one link are joined by sliding the picture along itself.
-/
import Canon.Lemmas.FloerLinks.TraceMatching.Proofs.Unique
import Canon.Lemmas.FoamCategories.Lasagna.DrawingCode.DoublePoints
import Canon.Lemmas.Jordan.Arc
import Canon.Lemmas.Knot.OrientedImage

/-!
# Slides of a picture

If one diagram is drawn on a link under two placements that agree on the segments of the crossings
and put every plain point on one free arc, the picture slides along itself from the first
placement to the second, and what the two placements do alike stays where it is.  Each component
is slid by interpolating its parameters.

## Main results

* `FloerLinks.EventValues.exists_linkSlide`: the change of parameters of the components.
* `FloerLinks.EventValues.exists_pictureSlide`: **the slide**.
-/

noncomputable section

open Set Function GlFoam FoamCat FoamCat.DrawingCode Filter Topology
open scoped Manifold

namespace FloerLinks.EventValues

set_option maxSynthPendingDepth 3

/-- A compact graph is that of a function continuous on its shadow. -/
theorem exists_continuousOn_of_graph {α β : Type*} [TopologicalSpace α] [T2Space α] [Nonempty α]
    [TopologicalSpace β] [Nonempty β] {G : Set (α × β)} (hG : IsCompact G)
    (hfun : InjOn Prod.fst G) :
    ∃ f : α → β, ContinuousOn f (Prod.fst '' G) ∧ ∀ p ∈ G, f p.1 = p.2 :=
  ⟨fun a => (invFunOn Prod.fst G a).2,
    continuous_snd.comp_continuousOn (Jordan.continuousOn_invFunOn hG continuous_fst.continuousOn
      hfun), fun _ hp => congrArg Prod.snd (hfun.leftInvOn_invFunOn hp)⟩

/-- A preconnected set covered by finitely many closed sets that are disjoint on it lies in the
one that it meets. -/
theorem subset_of_meets {X ι : Type*} [TopologicalSpace X] [Finite ι] {R : Set X}
    (hR : IsPreconnected R) {S : ι → Set X} (hS : ∀ a, IsClosed (S a)) (hcov : R ⊆ ⋃ a, S a)
    (hdisj : ∀ x ∈ R, ∀ a b, x ∈ S a → x ∈ S b → a = b) {i : ι} {y : X} (hy : y ∈ R)
    (hyi : y ∈ S i) : R ⊆ S i := by
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 hR (S i) (⋃ a : {a // a ≠ i}, S a.1) (hS i)
    (isClosed_iUnion_of_finite fun a => hS _) (fun x hx => ?_) ?_).resolve_right fun h => ?_
  · obtain ⟨a, ha⟩ := mem_iUnion.1 (hcov hx)
    by_cases hai : a = i
    · exact .inl (hai ▸ ha)
    · exact .inr (mem_iUnion.2 ⟨⟨a, hai⟩, ha⟩)
  · refine eq_empty_iff_forall_notMem.2 fun x ⟨hx, hxi, hxo⟩ => ?_
    obtain ⟨⟨a, hai⟩, ha⟩ := mem_iUnion.1 hxo
    exact hai (hdisj x hx a i ha hxi)
  · obtain ⟨⟨a, hai⟩, ha⟩ := mem_iUnion.1 (h hy)
    exact hai (hdisj y hy a i ha hyi)

/-- A continuous function that increases a little to the right of every point increases. -/
theorem strictMono_of_right {φ : ℝ → ℝ} (hφ : Continuous φ)
    (h : ∀ t, ∃ ε > 0, StrictMonoOn φ (Icc t (t + ε))) : StrictMono φ := by
  have mono : ∀ a b, a ≤ b → φ a ≤ φ b := fun a b hab => by
    refine (IsClosed.Icc_subset_of_forall_mem_nhdsWithin (a := a) (b := b)
      (s := {x | φ a ≤ φ x}) ((isClosed_le continuous_const hφ).inter isClosed_Icc) (le_refl (φ a))
      fun x hx => ?_) (right_mem_Icc.2 hab)
    obtain ⟨ε, hε, hm⟩ := h x
    refine mem_of_superset (Ioc_mem_nhdsGT (lt_add_of_pos_right x hε)) fun y hy => ?_
    exact hx.1.trans (hm ⟨le_rfl, by linarith⟩ ⟨hy.1.le, hy.2⟩ hy.1).le
  intro a b hab
  obtain ⟨ε, hε, hm⟩ := h a
  have hlt : a < min b (a + ε) := lt_min hab (lt_add_of_pos_right a hε)
  exact (hm ⟨le_rfl, by linarith⟩ ⟨hlt.le, min_le_right _ _⟩ hlt).trans_le
    (mono _ _ (min_le_left _ _))

variable {n : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {D : DrawnDiagram} {k k' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}

/-- A point of the link is a point of one of its components. -/
theorem mem_carrier (i : Fin n) (θ : ℝ) : L i θ ∈ L.carrier :=
  mem_iUnion.2 ⟨i, θ, rfl⟩

/-- The components are closed. -/
theorem isClosed_component (i : Fin n) : IsClosed (range (L i)) :=
  ((L.periodic i).compact_of_continuous Real.two_pi_pos.ne' (L.contDiff i).continuous).isClosed

/-- A preconnected set of the link stays in one component. -/
theorem subset_component {R : Set (EuclideanSpace ℝ (Fin 3))} (hR : IsPreconnected R)
    (hsub : R ⊆ L.carrier) {i : Fin n} {t : ℝ} (ht : L i t ∈ R) : R ⊆ range (L i) :=
  subset_of_meets hR (S := fun j => range (L j)) isClosed_component
    (fun x hx => by
      obtain ⟨j, θ, rfl⟩ := mem_iUnion.1 (hsub hx)
      exact mem_iUnion.2 ⟨j, θ, rfl⟩)
    (fun x _ a b ha hb => by
      obtain ⟨s, rfl⟩ := ha
      obtain ⟨s', hs'⟩ := hb
      exact (L.injective hs'.symm).1) ht ⟨t, rfl⟩

/-- What the second placement does over the first keeps the link: the point over the picture that
the second placement gives the point, the same where the first one is double. -/
def IsPartner (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (k k' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (x y : EuclideanSpace ℝ (Fin 3)) : Prop :=
  x ∈ L.carrier ∧ y ∈ L.carrier ∧ planeProj y = k' (k.symm (planeProj x)) ∧
    (IsDouble L x ∨ IsDouble L y → y = x)

/-- Partners are unique both ways. -/
theorem IsPartner.unique {x x' y y' : EuclideanSpace ℝ (Fin 3)} (h : IsPartner L k k' x y)
    (h' : IsPartner L k k' x' y') : (x = x' → y = y') ∧ (y = y' → x = x') := by
  obtain ⟨hx, hy, e, hd⟩ := h
  obtain ⟨hx', hy', e', hd'⟩ := h'
  refine ⟨fun he => ?_, fun he => ?_⟩ <;> subst he <;> by_contra hne
  · have hdy : IsDouble L y := ⟨hy, y', hy', Ne.symm hne, e'.trans e.symm⟩
    have hdy' : IsDouble L y' := ⟨hy', y, hy, hne, e.trans e'.symm⟩
    exact hne ((hd (.inr hdy)).trans (hd' (.inr hdy')).symm)
  · have he : planeProj x = planeProj x' := k.symm.injective (k'.injective (e.symm.trans e'))
    exact hne ((hd (.inl ⟨hx, x', hx', Ne.symm hne, he.symm⟩)).symm.trans
      (hd' (.inl ⟨hx', x, hx, hne, he⟩)))

section Tracings

variable {comp comp' : Fin D.numEdges → Fin n} {u u' : Fin D.numEdges → ℝ → ℝ}
  (H : IsTracing D L k comp u) (H' : IsTracing D L k' comp' u')
  (hfix : ∀ c, EqOn k' k (segment ℝ (D.tail (D.overEdge c)) (D.head (D.overEdge c)) ∪
    segment ℝ (D.tail (D.underEdge c)) (D.head (D.underEdge c))))
include H H' hfix

/-- The two tracings give partners. -/
theorem isPartner_tracing (e : Fin D.numEdges) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    IsPartner L k k' (L (comp e) (u e s)) (L (comp' e) (u' e s)) := by
  refine ⟨mem_carrier _ _, mem_carrier _ _, ?_, fun hd => ?_⟩
  · rw [H.proj e s hs, H'.proj e s hs, k.symm_apply_apply]
  -- either is over a crossing point of the segment
  obtain ⟨c, hc, -, hcp⟩ : ∃ c, (D.overEdge c = e ∨ D.underEdge c = e) ∧ s ∈ Ioo (0 : ℝ) 1 ∧
      Placement.IsCrossPoint D c (AffineMap.lineMap (D.tail e) (D.head e) s) :=
    hd.elim (H.exists_crossing_of_isDouble hs) (H'.exists_crossing_of_isDouble hs)
  set p := AffineMap.lineMap (D.tail e) (D.head e) s with hp
  have hkp : k' p = k p := hfix c (Or.inl hcp.1)
  obtain ⟨so, hso, eo⟩ : ∃ t ∈ Icc (0 : ℝ) 1,
      AffineMap.lineMap (D.tail (D.overEdge c)) (D.head (D.overEdge c)) t = p := by
    have h := hcp.1
    rwa [segment_eq_image_lineMap] at h
  obtain ⟨su, hsu, eu⟩ : ∃ t ∈ Icc (0 : ℝ) 1,
      AffineMap.lineMap (D.tail (D.underEdge c)) (D.head (D.underEdge c)) t = p := by
    have h := hcp.2
    rwa [segment_eq_image_lineMap] at h
  set xo := L (comp (D.overEdge c)) (u (D.overEdge c) so)
  set xu := L (comp (D.underEdge c)) (u (D.underEdge c) su)
  set yo := L (comp' (D.overEdge c)) (u' (D.overEdge c) so)
  set yu := L (comp' (D.underEdge c)) (u' (D.underEdge c) su)
  have h₁ : xu 2 < xo 2 := H.over c so hso su hsu (eo.trans eu.symm)
  have h₂ : yu 2 < yo 2 := H'.over c so hso su hsu (eo.trans eu.symm)
  have e₁ : planeProj xo = k p := (H.proj _ so hso).trans (congrArg k eo)
  have e₂ : planeProj xu = k p := (H.proj _ su hsu).trans (congrArg k eu)
  have e₃ : planeProj yo = k p := ((H'.proj _ so hso).trans (congrArg k' eo)).trans hkp
  have e₄ : planeProj yu = k p := ((H'.proj _ su hsu).trans (congrArg k' eu)).trans hkp
  have hxy : xo ≠ xu := fun h => h₁.ne (by rw [h])
  have two : ∀ z ∈ L.carrier, planeProj z = k p → z = xo ∨ z = xu := fun z hz hzp =>
    eq_or_eq_of_double H.draws.2.1 (mem_carrier _ _) (mem_carrier _ _) hz hxy (e₁.trans e₂.symm)
      (e₁.trans hzp.symm)
  have key : ∀ a b, yo = a → yu = b → b 2 < a 2 := fun a b ea eb => by
    rw [← ea, ← eb]
    exact h₂
  have ho : yo = xo := (two _ (mem_carrier _ _) e₃).resolve_right fun h =>
    (two _ (mem_carrier _ _) e₄).elim (fun h' => lt_asymm h₁ (key _ _ h h'))
      fun h' => lt_irrefl _ (key _ _ h h')
  have hu : yu = xu := (two _ (mem_carrier _ _) e₄).resolve_left fun h =>
    lt_irrefl _ (key _ _ ho h)
  rcases hc with rfl | rfl
  · obtain rfl : so = s := AffineMap.lineMap_injective ℝ (D.tail_ne_head _) eo
    exact ho
  · obtain rfl : su = s := AffineMap.lineMap_injective ℝ (D.tail_ne_head _) eu
    exact hu

/-- The point of the link that goes to each. -/
theorem exists_partnerMap : ∃ Λ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
    ContinuousOn Λ L.carrier ∧ (∀ x ∈ L.carrier, IsPartner L k k' x (Λ x)) ∧
      ∀ e, ∀ s ∈ Icc (0 : ℝ) 1, Λ (L (comp e) (u e s)) = L (comp' e) (u' e s) := by
  let G : Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
    ⋃ e, (fun s => (L (comp e) (u e s), L (comp' e) (u' e s))) '' Icc (0 : ℝ) 1
  have hG : IsCompact G := isCompact_iUnion fun e => isCompact_Icc.image_of_continuousOn
    (((L.contDiff _).continuous.comp_continuousOn (H.continuousOn e)).prodMk
      ((L.contDiff _).continuous.comp_continuousOn (H'.continuousOn e)))
  have hpart : ∀ p ∈ G, IsPartner L k k' p.1 p.2 := fun p hp => by
    obtain ⟨e, s, hs, rfl⟩ := mem_iUnion.1 hp
    exact isPartner_tracing H H' hfix e hs
  obtain ⟨Λ, hΛ, hΛG⟩ := exists_continuousOn_of_graph hG
    fun p hp q hq e => Prod.ext e (((hpart p hp).unique (hpart q hq)).1 e)
  have hcov : Prod.fst '' G = L.carrier := by
    refine Subset.antisymm (image_subset_iff.2 fun p hp => (hpart p hp).1) fun x hx => ?_
    obtain ⟨i, θ, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨e, s, hs, he⟩ := H.cover i θ
    exact ⟨_, mem_iUnion.2 ⟨e, s, hs, rfl⟩, he.symm⟩
  refine ⟨Λ, hcov ▸ hΛ, fun x hx => ?_, fun e s hs => hΛG _ (mem_iUnion.2 ⟨e, s, hs, rfl⟩)⟩
  obtain ⟨p, hp, rfl⟩ := hcov.superset hx
  rw [hΛG p hp]
  exact hpart p hp

omit H' hfix in
/-- Partners lie on one component. -/
theorem exists_componentLift (hA : CrossingsApart D)
    (hjoin : ∀ x ∈ plainSupport D,
      JoinedIn (k '' TraceMatching.freeSupport D) (k x) (k' x))
    {Λ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hΛ : ContinuousOn Λ L.carrier)
    (hΛp : ∀ x ∈ L.carrier, IsPartner L k k' x (Λ x)) (i : Fin n) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ ∀ θ, Λ (L i θ) = L i (φ θ) := by
  have hc : Continuous fun θ => Λ (L i θ) :=
    hΛ.comp_continuous (L.contDiff i).continuous (mem_carrier i)
  -- a plain point of the component
  obtain ⟨θ₀, e₀, he₀, s₀, hs₀, hθ₀⟩ : ∃ θ₀ e, D.IsPlain e ∧
      ∃ s ∈ Icc (0 : ℝ) 1, L i θ₀ = L (comp e) (u e s) := by
    obtain ⟨e, s, hs, he⟩ := H.cover i 0
    obtain ⟨rfl, -⟩ := L.injective he
    rcases hA e (D.succEdge e) (D.tail_succEdge e) with hp | hp
    · exact ⟨0, e, hp, s, hs, he⟩
    · refine ⟨u e 1, D.succEdge e, hp, 0, left_mem_Icc.2 zero_le_one, ?_⟩
      exact (H.next e _ (D.tail_succEdge e)).symm
  set x₀ := AffineMap.lineMap (D.tail e₀) (D.head e₀) s₀
  have hx₀ : x₀ ∈ plainSupport D := mem_iUnion₂.2 ⟨e₀, he₀, by
    rw [segment_eq_image_lineMap]
    exact mem_image_of_mem _ hs₀⟩
  obtain ⟨γ, hγ⟩ := hjoin x₀ hx₀
  -- the path stays in the picture of one component, and so does its end
  have hnd : ∀ z ∈ k '' TraceMatching.freeSupport D, ∀ a b : Fin n,
      z ∈ planeProj '' range (L a) → z ∈ planeProj '' range (L b) → a = b := by
    rintro _ ⟨q, hq, rfl⟩ a b ⟨_, ⟨s, rfl⟩, ha⟩ ⟨_, ⟨s', rfl⟩, hb⟩
    by_contra hab
    obtain ⟨c, hc⟩ := Placement.exists_crossPoint_of_double H.draws (mem_carrier a s)
      (mem_carrier b s') (fun h => hab (L.injective h).1) (ha.trans hb.symm)
    rw [ha, k.symm_apply_apply] at hc
    exact hq.2 c hc
  have hcproj : Continuous planeProj := by unfold planeProj; fun_prop
  have hsub := subset_of_meets (isPreconnected_range γ.continuous)
    (S := fun a => planeProj '' range (L a))
    (fun a => (((L.periodic a).compact_of_continuous Real.two_pi_pos.ne'
      (L.contDiff a).continuous).image hcproj).isClosed)
    (fun z hz => by
      obtain ⟨τ, rfl⟩ := hz
      obtain ⟨x, hx, e⟩ : γ τ ∈ planeProj '' L.carrier :=
        Placement.image_support H.draws ▸ image_mono (fun q hq => hq.1) (hγ τ)
      obtain ⟨a, θ, rfl⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨a, _, ⟨θ, rfl⟩, e⟩)
    (fun z hz => by
      obtain ⟨τ, rfl⟩ := hz
      exact hnd _ (hγ τ))
    (i := i) (y := γ 0) ⟨0, rfl⟩
    ⟨_, ⟨θ₀, rfl⟩, by rw [γ.source, hθ₀, H.proj e₀ s₀ hs₀]⟩
  obtain ⟨j, t, ht⟩ := mem_iUnion.1 (hΛp _ (mem_carrier i θ₀)).2.1
  obtain rfl : j = i := by
    refine hnd _ (γ.target ▸ hγ 1) j i ⟨_, ⟨t, rfl⟩, ?_⟩ (hsub ⟨1, γ.target⟩)
    change L j t = _ at ht
    rw [ht, (hΛp _ (mem_carrier i θ₀)).2.2.1, hθ₀, H.proj e₀ s₀ hs₀, k.symm_apply_apply]
  exact Knot.Link.exists_continuous_lift_of_range_subset (L.contDiff j).continuous (L.periodic j)
    (fun s t e => by
      obtain ⟨-, l, hl⟩ := L.injective e
      exact ⟨l, by linarith⟩)
    hc (subset_component (isPreconnected_range hc)
      (range_subset_iff.2 fun θ => (hΛp _ (mem_carrier j θ)).2.1)
      (show L j t ∈ range _ from ⟨θ₀, ht.symm⟩))

end Tracings

/-- **The change of parameters of the components** from the first placement to the second. -/
theorem exists_linkSlide (hk : Draws D L k) (hk' : Draws D L k') (hA : CrossingsApart D)
    (hfix : ∀ c, EqOn k' k (segment ℝ (D.tail (D.overEdge c)) (D.head (D.overEdge c)) ∪
      segment ℝ (D.tail (D.underEdge c)) (D.head (D.underEdge c))))
    (hjoin : ∀ x ∈ plainSupport D,
      JoinedIn (k '' TraceMatching.freeSupport D) (k x) (k' x)) :
    ∃ φ : Fin n → ℝ → ℝ,
      (∀ i, Continuous (φ i) ∧ StrictMono (φ i) ∧
        ∀ θ, φ i (θ + 2 * Real.pi) = φ i θ + 2 * Real.pi) ∧
      (∀ i θ, planeProj (L i (φ i θ)) = k' (k.symm (planeProj (L i θ)))) ∧
      (∀ i θ, IsDouble L (L i θ) → φ i θ = θ) ∧
      ∀ i θ, planeProj (L i (φ i θ)) = planeProj (L i θ) → φ i θ = θ := by
  obtain ⟨comp, u, H⟩ := exists_isTracing hk
  obtain ⟨comp', u', H'⟩ := exists_isTracing hk'
  obtain ⟨Λ, hΛ, hΛp, hΛe⟩ := exists_partnerMap H H' hfix
  choose ψ hψc hψ using exists_componentLift H hA hjoin hΛ hΛp
  have h2π := Real.two_pi_pos
  -- increasing to the right of every parameter
  have hright : ∀ i θ, ∃ ε > 0, StrictMonoOn (ψ i) (Icc θ (θ + ε)) := by
    intro i θ
    obtain ⟨e, s, hs, hs1, he⟩ : ∃ e, ∃ s ∈ Icc (0 : ℝ) 1, s < 1 ∧
        L i θ = L (comp e) (u e s) := by
      obtain ⟨e, s, hs, he⟩ := H.cover i θ
      rcases hs.2.lt_or_eq with hlt | rfl
      · exact ⟨e, s, hs, hlt, he⟩
      · exact ⟨D.succEdge e, 0, left_mem_Icc.2 zero_le_one, zero_lt_one,
          he.trans (H.next e _ (D.tail_succEdge e)).symm⟩
    obtain ⟨rfl, l, hl⟩ := L.injective he
    set z := θ - u e s
    have hz : ∀ v, L (comp e) (v + z) = L (comp e) v := fun v => by
      rw [show v + z = v + l * (2 * Real.pi) by simp only [z]; linarith]
      exact ((L.periodic _).int_mul l) v
    refine ⟨u e 1 - u e s, sub_pos.2 (H.strictMonoOn e hs (right_mem_Icc.2 zero_le_one) hs1), ?_⟩
    -- along the segment the lift is the second tracing
    have key : ∀ v ∈ Icc s 1, ∃ m : ℤ,
        ψ (comp e) (u e v + z) = u' e v + m * (2 * Real.pi) := fun v hv => by
      have hv' : v ∈ Icc (0 : ℝ) 1 := ⟨hs.1.trans hv.1, hv.2⟩
      have h := (hψ (comp e) (u e v + z)).symm.trans ((congrArg Λ (hz _)).trans (hΛe e v hv'))
      obtain ⟨-, m, hm⟩ := L.injective h
      exact ⟨m, by linarith⟩
    have hcont : ContinuousOn (fun v => ψ (comp e) (u e v + z) - u' e v) (Icc s 1) :=
      ((hψc _).comp_continuousOn (((H.continuousOn e).mono (Icc_subset_Icc_left hs.1)).add
        continuousOn_const)).sub ((H'.continuousOn e).mono (Icc_subset_Icc_left hs.1))
    obtain ⟨m₀, hm₀⟩ := key s (left_mem_Icc.2 hs1.le)
    have hconst : ∀ v ∈ Icc s 1,
        ψ (comp e) (u e v + z) = u' e v + m₀ * (2 * Real.pi) := fun v hv => by
      obtain ⟨m, hm⟩ := key v hv
      rcases lt_trichotomy m m₀ with h | rfl | h
      · exfalso
        -- the turns do not jump
        obtain ⟨w, hw, hwe⟩ := intermediate_value_Icc' hv.1
          (hcont.mono (Icc_subset_Icc_right hv.2))
          (show ((m₀ : ℝ) - 1 / 2) * (2 * Real.pi) ∈ Icc _ _ from ⟨by
            have : (m : ℝ) ≤ m₀ - 1 := by exact_mod_cast Int.le_sub_one_of_lt h
            nlinarith, by nlinarith⟩)
        obtain ⟨q, hq⟩ := key w ⟨hw.1, hw.2.trans hv.2⟩
        have : ((2 * q - (2 * m₀ - 1) : ℤ) : ℝ) * (2 * Real.pi) = 0 := by
          push_cast
          linarith
        rcases mul_eq_zero.1 this with h0 | h0
        · have : (2 * q - (2 * m₀ - 1) : ℤ) = 0 := by exact_mod_cast h0
          omega
        · exact h2π.ne' h0
      · exact hm
      · exfalso
        obtain ⟨w, hw, hwe⟩ := intermediate_value_Icc hv.1
          (hcont.mono (Icc_subset_Icc_right hv.2))
          (show ((m₀ : ℝ) + 1 / 2) * (2 * Real.pi) ∈ Icc _ _ from ⟨by nlinarith, by
            have : (m₀ : ℝ) + 1 ≤ m := by exact_mod_cast h
            nlinarith⟩)
        obtain ⟨q, hq⟩ := key w ⟨hw.1, hw.2.trans hv.2⟩
        have : ((2 * q - (2 * m₀ + 1) : ℤ) : ℝ) * (2 * Real.pi) = 0 := by
          push_cast
          linarith
        rcases mul_eq_zero.1 this with h0 | h0
        · have : (2 * q - (2 * m₀ + 1) : ℤ) = 0 := by exact_mod_cast h0
          omega
        · exact h2π.ne' h0
    intro a ha b hb hab
    have hw : ∀ w ∈ Icc θ (θ + (u e 1 - u e s)), ∃ v ∈ Icc s 1, u e v + z = w := fun w hw => by
      obtain ⟨v, hv, hvw⟩ := H.exists_param e hs (right_mem_Icc.2 zero_le_one) hs1.le (r := w - z)
        ⟨by simp only [z]; linarith [hw.1], by simp only [z]; linarith [hw.2]⟩
      exact ⟨v, hv, by linarith⟩
    obtain ⟨v, hv, rfl⟩ := hw a ha
    obtain ⟨v', hv', rfl⟩ := hw b hb
    rw [hconst v hv, hconst v' hv']
    have hlt : v < v' := by
      by_contra hge
      have := (H.strictMonoOn e).monotoneOn ⟨hs.1.trans hv'.1, hv'.2⟩ ⟨hs.1.trans hv.1, hv.2⟩
        (not_lt.1 hge)
      linarith
    have := H'.strictMonoOn e ⟨hs.1.trans hv.1, hv.2⟩ ⟨hs.1.trans hv'.1, hv'.2⟩ hlt
    linarith
  have hmono : ∀ i, StrictMono (ψ i) := fun i => strictMono_of_right (hψc i) (hright i)
  -- one turn
  have hturn : ∀ i θ, ψ i (θ + 2 * Real.pi) = ψ i θ + 2 * Real.pi := fun i θ => by
    have e : L i (ψ i (θ + 2 * Real.pi)) = L i (ψ i θ) := by
      rw [← hψ, ← hψ, L.periodic i θ]
    obtain ⟨-, d, hd⟩ := L.injective e
    have hlt := hmono i (show θ < θ + 2 * Real.pi by linarith)
    have hinj : ∀ a ∈ Ioo θ (θ + 2 * Real.pi), ψ i a ≠ ψ i θ + 2 * Real.pi := by
      intro a ha h
      have eL : Λ (L i a) = Λ (L i θ) := by
        rw [hψ, hψ, h, L.periodic i]
      obtain ⟨-, l, hl⟩ :=
        L.injective (((hΛp _ (mem_carrier i a)).unique (hΛp _ (mem_carrier i θ))).2 eL)
      have h₀ : (l : ℝ) * (2 * Real.pi) ≠ 0 ∧ |(l : ℝ) * (2 * Real.pi)| < 2 * Real.pi := by
        constructor
        · intro h0
          linarith [ha.1]
        · rw [abs_lt]
          constructor <;> linarith [ha.1, ha.2]
      obtain ⟨h₁, h₂⟩ := h₀
      rw [abs_mul, abs_of_pos h2π, mul_lt_iff_lt_one_left h2π, ← Int.cast_abs] at h₂
      have : |l| < 1 := by exact_mod_cast h₂
      exact h₁ (by rw [Int.abs_lt_one_iff.1 this]; simp)
    rcases lt_trichotomy (ψ i (θ + 2 * Real.pi)) (ψ i θ + 2 * Real.pi) with h | h | h
    · exfalso
      have hd0 : (0 : ℝ) < |(d : ℝ)| ∧ |(d : ℝ) * (2 * Real.pi)| < 1 * (2 * Real.pi) := by
        refine ⟨abs_pos.2 fun h0 => ?_, ?_⟩
        · rw [h0, zero_mul] at hd
          linarith
        · rw [one_mul, abs_lt]
          constructor <;> linarith
      rw [abs_mul, abs_of_pos h2π, mul_lt_mul_iff_of_pos_right h2π, ← Int.cast_abs] at hd0
      have : |d| < 1 := by exact_mod_cast hd0.2
      rw [Int.abs_lt_one_iff.1 this] at hd0
      simp at hd0
    · exact h
    · obtain ⟨a, ha, hae⟩ := intermediate_value_Ioo (by linarith : θ ≤ θ + 2 * Real.pi)
        (hψc i).continuousOn ⟨by linarith, h⟩
      exact absurd hae (hinj a ha)
  -- the turn that keeps what is kept
  have hoff : ∀ i, ∃ l : ℤ, ∀ θ, Λ (L i θ) = L i θ → ψ i θ = θ + l * (2 * Real.pi) := by
    intro i
    by_cases hex : ∃ θ, Λ (L i θ) = L i θ
    · obtain ⟨θ₀, hθ₀⟩ := hex
      obtain ⟨-, l, hl⟩ := L.injective ((hψ i θ₀).symm.trans hθ₀)
      refine ⟨l, fun θ hθ => ?_⟩
      obtain ⟨-, l', hl'⟩ := L.injective ((hψ i θ).symm.trans hθ)
      set m := ⌊(θ - θ₀) / (2 * Real.pi)⌋
      have hm₁ : θ₀ + m * (2 * Real.pi) ≤ θ := by
        have := Int.floor_le ((θ - θ₀) / (2 * Real.pi))
        rw [le_div_iff₀ h2π] at this
        linarith
      have hm₂ : θ < θ₀ + m * (2 * Real.pi) + 2 * Real.pi := by
        have := Int.lt_floor_add_one ((θ - θ₀) / (2 * Real.pi))
        rw [div_lt_iff₀ h2π] at this
        linarith
      have hshift : ψ i (θ₀ + m * (2 * Real.pi)) = ψ i θ₀ + m * (2 * Real.pi) := by
        have hper : Periodic (fun x => ψ i x - x) (2 * Real.pi) := fun x => by
          simp only [hturn]
          ring
        have : ψ i (θ₀ + m * (2 * Real.pi)) - (θ₀ + m * (2 * Real.pi)) = ψ i θ₀ - θ₀ :=
          hper.int_mul m θ₀
        linarith
      have h₁ := (hmono i).monotone hm₁
      have h₂ := hmono i hm₂
      rw [hturn, hshift] at h₂
      rw [hshift] at h₁
      have hbound : |((l' - l : ℤ) : ℝ) * (2 * Real.pi)| < 1 * (2 * Real.pi) := by
        rw [one_mul, abs_lt]
        push_cast
        constructor <;> nlinarith
      rw [abs_mul, abs_of_pos h2π, mul_lt_mul_iff_of_pos_right h2π, ← Int.cast_abs] at hbound
      have : |l' - l| < 1 := by exact_mod_cast hbound
      obtain rfl : l' = l := sub_eq_zero.1 (Int.abs_lt_one_iff.1 this)
      linarith
    · exact ⟨0, fun θ hθ => absurd ⟨θ, hθ⟩ hex⟩
  choose l hl using hoff
  have hproj : ∀ i θ, L i (ψ i θ - l i * (2 * Real.pi)) = Λ (L i θ) := fun i θ => by
    rw [(L.periodic i).sub_int_mul_eq, hψ]
  refine ⟨fun i θ => ψ i θ - l i * (2 * Real.pi),
    fun i => ⟨(hψc i).sub continuous_const, fun a b hab => sub_lt_sub_right (hmono i hab) _,
      fun θ => by simp only [hturn]; ring⟩,
    fun i θ => by rw [hproj]; exact (hΛp _ (mem_carrier i θ)).2.2.1, fun i θ hd => ?_,
    fun i θ hp => ?_⟩
  · simp only [hl i θ ((hΛp _ (mem_carrier i θ)).2.2.2 (.inl hd))]
    ring
  · obtain ⟨hx, hy, -, hd⟩ := hΛp _ (mem_carrier i θ)
    rw [hproj] at hp
    have hsame : Λ (L i θ) = L i θ := by
      by_contra hne
      exact hne (hd (.inl ⟨hx, _, hy, hne, hp⟩))
    simp only [hl i θ hsame]
    ring

/-- **The picture slides along itself** from the first placement to the second, and what they do
alike stays. -/
theorem exists_pictureSlide (hk : Draws D L k) (hk' : Draws D L k') (hA : CrossingsApart D)
    (hfix : ∀ c, EqOn k' k (segment ℝ (D.tail (D.overEdge c)) (D.head (D.overEdge c)) ∪
      segment ℝ (D.tail (D.underEdge c)) (D.head (D.underEdge c))))
    (hjoin : ∀ x ∈ plainSupport D,
      JoinedIn (k '' TraceMatching.freeSupport D) (k x) (k' x)) :
    ∃ K : ℝ × (ℝ × ℝ) → ℝ × ℝ,
      ContinuousOn K (Icc (0 : ℝ) 1 ×ˢ (k '' diagramSupport D)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, InjOn (fun z => K (t, z)) (k '' diagramSupport D) ∧
        (fun z => K (t, z)) '' (k '' diagramSupport D) = k '' diagramSupport D ∧
        ∀ x ∈ diagramSupport D, k' x = k x → K (t, k x) = k x) ∧
      ∀ x ∈ diagramSupport D, K (0, k x) = k x ∧ K (1, k x) = k' x := by
  obtain ⟨φ, hφ, hproj, hdouble, hsame⟩ := exists_linkSlide hk hk' hA hfix hjoin
  have hpic : k '' diagramSupport D = planeProj '' L.carrier := Placement.image_support hk
  have h2π := Real.two_pi_pos
  let ψ : ℝ → Fin n → ℝ → ℝ := fun t i θ => (1 - t) * θ + t * φ i θ
  have hψc : ∀ i, Continuous fun p : ℝ × ℝ => ψ p.1 i p.2 := fun i =>
    ((continuous_const.sub continuous_fst).mul continuous_snd).add
      (continuous_fst.mul ((hφ i).1.comp continuous_snd))
  have hψm : ∀ {t}, t ∈ Icc (0 : ℝ) 1 → ∀ i, StrictMono (ψ t i) := fun {t} ht i a b hab => by
    have h₁ := (hφ i).2.1 hab
    rcases ht.1.eq_or_lt with rfl | hpos
    · simpa [ψ] using hab
    · show (1 - t) * a + t * φ i a < (1 - t) * b + t * φ i b
      nlinarith [mul_lt_mul_of_pos_left h₁ hpos,
        mul_le_mul_of_nonneg_left hab.le (sub_nonneg.2 ht.2)]
  have hψt : ∀ t i θ, ψ t i (θ + 2 * Real.pi) = ψ t i θ + 2 * Real.pi := fun t i θ => by
    simp only [ψ, (hφ i).2.2]
    ring
  have hψl : ∀ t i θ (l : ℤ),
      ψ t i (θ + l * (2 * Real.pi)) = ψ t i θ + l * (2 * Real.pi) := by
    intro t i θ l
    have hper : Periodic (fun x => ψ t i x - x) (2 * Real.pi) := fun x => by
      simp only [hψt]
      ring
    have : ψ t i (θ + l * (2 * Real.pi)) - (θ + l * (2 * Real.pi)) = ψ t i θ - θ :=
      hper.int_mul l θ
    linarith
  -- a double point stays, so the moved points over one place are over one place
  have hfixd : ∀ t i θ, IsDouble L (L i θ) → ψ t i θ = θ := fun t i θ hd => by
    simp only [ψ, hdouble i θ hd]
    ring
  have hfwd : ∀ t i j θ θ', planeProj (L i θ) = planeProj (L j θ') →
      planeProj (L i (ψ t i θ)) = planeProj (L j (ψ t j θ')) := by
    intro t i j θ θ' e
    by_cases h : L i θ = L j θ'
    · obtain ⟨rfl, l, hl⟩ := L.injective h
      rw [show θ = θ' + l * (2 * Real.pi) by linarith, hψl, ((L.periodic i).int_mul l)]
    · rw [hfixd t i θ ⟨mem_carrier _ _, _, mem_carrier _ _, Ne.symm h, e.symm⟩,
        hfixd t j θ' ⟨mem_carrier _ _, _, mem_carrier _ _, h, e⟩, e]
  have hsurj : ∀ {t}, t ∈ Icc (0 : ℝ) 1 → ∀ i, Surjective (ψ t i) := fun {t} ht i y => by
    have hc : Continuous (ψ t i) := (hψc i).comp (continuous_const.prodMk continuous_id)
    set b : ℝ := ψ t i 0
    obtain ⟨l, hl₁, hl₂⟩ : ∃ l : ℤ, b + l * (2 * Real.pi) ≤ y ∧
        y ≤ b + (l + 1) * (2 * Real.pi) := by
      refine ⟨⌊(y - b) / (2 * Real.pi)⌋, ?_, ?_⟩
      · have := Int.floor_le ((y - b) / (2 * Real.pi))
        rw [le_div_iff₀ h2π] at this
        linarith
      · have := (Int.lt_floor_add_one ((y - b) / (2 * Real.pi))).le
        rw [div_le_iff₀ h2π] at this
        linarith
    have e₁ := hψl t i 0 l
    have e₂ := hψl t i 0 (l + 1)
    push_cast at e₂
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc (a := 0 + l * (2 * Real.pi))
      (b := 0 + (l + 1) * (2 * Real.pi)) (by linarith) hc.continuousOn
      (show y ∈ Icc _ _ from ⟨e₁.trans_le hl₁, hl₂.trans e₂.ge⟩)
    exact ⟨x, hx⟩
  -- the graph
  let G : Set ((ℝ × (ℝ × ℝ)) × (ℝ × ℝ)) := ⋃ i, (fun p : ℝ × ℝ =>
    ((p.1, planeProj (L i p.2)), planeProj (L i (ψ p.1 i p.2)))) ''
      Icc (0 : ℝ) 1 ×ˢ Icc 0 (2 * Real.pi)
  have hcproj : Continuous planeProj := by unfold planeProj; fun_prop
  have hG : IsCompact G := isCompact_iUnion fun i =>
    (isCompact_Icc.prod isCompact_Icc).image ((continuous_fst.prodMk
      (hcproj.comp ((L.contDiff i).continuous.comp continuous_snd))).prodMk
      (hcproj.comp ((L.contDiff i).continuous.comp (hψc i))))
  obtain ⟨K, hK, hKG⟩ := exists_continuousOn_of_graph hG fun p hp q hq e => by
    obtain ⟨i, ⟨t, θ⟩, -, rfl⟩ := mem_iUnion.1 hp
    obtain ⟨j, ⟨t', θ'⟩, -, rfl⟩ := mem_iUnion.1 hq
    obtain ⟨rfl, e₂⟩ := Prod.mk.inj e
    exact Prod.ext e (hfwd t i j θ θ' e₂)
  have hKval : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i θ,
      K (t, planeProj (L i θ)) = planeProj (L i (ψ t i θ)) := by
    intro t ht i θ
    obtain ⟨θ', hθ', e⟩ := (L.periodic i).exists_mem_Ico₀ h2π θ
    rw [e, hKG ((t, planeProj (L i θ')), planeProj (L i (ψ t i θ')))
      (mem_iUnion.2 ⟨i, (t, θ'), ⟨ht, hθ'.1, hθ'.2.le⟩, rfl⟩)]
    exact (hfwd t i i θ θ' (congrArg planeProj e)).symm
  have hdom : Icc (0 : ℝ) 1 ×ˢ (k '' diagramSupport D) ⊆ Prod.fst '' G := by
    rintro ⟨t, z⟩ ⟨ht, hz⟩
    rw [hpic] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    obtain ⟨i, θ, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨θ', hθ', e⟩ := (L.periodic i).exists_mem_Ico₀ h2π θ
    exact ⟨_, mem_iUnion.2 ⟨i, (t, θ'), ⟨ht, hθ'.1, hθ'.2.le⟩, rfl⟩, by rw [e]⟩
  have hpt : ∀ z ∈ k '' diagramSupport D, ∃ i θ, z = planeProj (L i θ) := fun z hz => by
    rw [hpic] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    obtain ⟨i, θ, rfl⟩ := mem_iUnion.1 hx
    exact ⟨i, θ, rfl⟩
  refine ⟨K, hK.mono hdom, fun t ht => ⟨fun z hz z' hz' e => ?_, ?_, fun x hx hkx => ?_⟩,
    fun x hx => ?_⟩
  · obtain ⟨i, θ, rfl⟩ := hpt z hz
    obtain ⟨j, θ', rfl⟩ := hpt z' hz'
    simp only [hKval t ht] at e
    by_cases h : L i (ψ t i θ) = L j (ψ t j θ')
    · obtain ⟨rfl, l, hl⟩ := L.injective h
      have h' := (hψm ht i).injective (show ψ t i θ = ψ t i (θ' + l * (2 * Real.pi)) by
        rw [hψl]; linarith)
      rw [h', ((L.periodic i).int_mul l)]
    · -- a moved double point was one before
      have hback : ∀ {a : Fin n} {v : ℝ}, IsDouble L (L a (ψ t a v)) → ψ t a v = v :=
        fun {a v} hd => by
          obtain ⟨w, hw⟩ : ∃ w, w = ψ t a v := ⟨_, rfl⟩
          rw [← hw] at hd ⊢
          exact (hψm ht a).injective ((hfixd t a w hd).trans hw)
      have e₁ := hback ⟨mem_carrier _ _, _, mem_carrier _ _, Ne.symm h, e.symm⟩
      have e₂ := hback (a := j) ⟨mem_carrier _ _, _, mem_carrier _ _, h, e⟩
      rwa [e₁, e₂] at e
  · refine Subset.antisymm (image_subset_iff.2 fun z hz => ?_) fun z hz => ?_
    · obtain ⟨i, θ, rfl⟩ := hpt z hz
      rw [mem_preimage, hKval t ht, hpic]
      exact mem_image_of_mem _ (mem_carrier _ _)
    · obtain ⟨i, θ, rfl⟩ := hpt z hz
      obtain ⟨θ', hθ'⟩ := hsurj ht i θ
      refine ⟨planeProj (L i θ'), by rw [hpic]; exact mem_image_of_mem _ (mem_carrier _ _), ?_⟩
      show K _ = _
      rw [hKval t ht, hθ']
  · obtain ⟨i, θ, hθ⟩ := hpt _ (mem_image_of_mem k hx)
    rw [hθ, hKval t ht]
    have hfix' : φ i θ = θ := hsame i θ (by
      rw [hproj, ← hθ, k.symm_apply_apply, hkx])
    simp only [ψ, hfix', show (1 - t) * θ + t * θ = θ by ring]
  · obtain ⟨i, θ, hθ⟩ := hpt _ (mem_image_of_mem k hx)
    have h0 : ψ 0 i θ = θ := by simp [ψ]
    have h1 : ψ 1 i θ = φ i θ := by simp [ψ]
    rw [hθ, hKval 0 ⟨le_rfl, zero_le_one⟩, hKval 1 ⟨zero_le_one, le_rfl⟩, h0, h1, hproj, ← hθ,
      k.symm_apply_apply]
    exact ⟨rfl, rfl⟩

end FloerLinks.EventValues

end
