/-
Holomorphic embeddings into surfaces with changed coordinates.
-/
import Canon.Lemmas.BareCurves.Domains.RealFunctions
import Canon.Lemmas.BareCurves.RealCharts
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Recognition.Liftable

/-!
# Embeddings into surfaces with changed coordinates

A compact Riemann surface with a real structure embeds, off small neighbourhoods of finitely many
points, into the surfaces with slightly changed coordinates: near the identity there is exactly one
map with given values of a function.

## Main results

* `BareCurves.IsRealStructure.exists_embedding`
-/

open Filter Metric RiemannSurface Set StableMappingClass.Moduli Topology
open scoped ComplexConjugate ContDiff Manifold

noncomputable section

namespace BareCurves

open CoordinateChange (small)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

namespace CoordinateChange

/-- A function that is unramified at a point can be inverted along functions that tend to it. -/
theorem isLiftablePoint {l : Filter (CoordinateChange X)} (hl : l ≤ small X) {Q : Finset X}
    {F : X → ℂ} {G : ∀ c : CoordinateChange X, c.Surface → ℂ}
    (hF : ∀ x ∉ Q, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F x)
    (hG : ∀ᶠ c in l, ∀ x ∉ Q, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (G c) (c.toSurface x))
    (hGF : ∀ K, IsCompact K → Disjoint K (Q : Set X) →
      TendstoUniformlyOn (fun c x => G c (c.toSurface x)) F l K) {x : X} (hx : x ∉ Q)
    (h1 : order (fun y => F y - F x) x = ((1 : ℤ) : WithTop ℤ)) :
    IsLiftablePoint l (fun c => c.toSurface) F G x := by
  set φ := chartAt ℂ x
  have hQ : IsOpen (Q : Set X)ᶜ := Q.finite_toSet.isClosed.isOpen_compl
  have hxφ : x ∈ φ.source := mem_chart_source ℂ x
  obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem (φ.open_target.mem_nhds
    (φ.map_source hxφ)) ((φ.continuousAt_symm (φ.map_source hxφ)).preimage_mem_nhds
      (by rw [φ.left_inv hxφ]; exact hQ.mem_nhds hx)))
  have hlim : IsCoordinateLimit l (fun c => c.toSurface) φ (φ x) r fun c => c.chart x := by
    have h := isCoordinateLimit x hr fun w hw => (h hw).1
    exact ⟨h.mem_atlas, h.pos, h.subset_target, h.eventually_chart.filter_mono hl,
      fun u hu => (h.tendsto u hu).filter_mono hl⟩
  have hr2 : r / 2 ≤ r := by linarith
  have hF' (w : ℂ) (hw : w ∈ closedBall (φ x) r) : DifferentiableAt ℂ (F ∘ φ.symm) w :=
    ((hF _ (h hw).2).comp w ((mdifferentiable_chart x).mdifferentiableAt_symm
      (h hw).1)).differentiableAt
  refine ⟨φ, r / 2, fun c => c.chart x, id, hxφ, hlim.mono (half_pos hr) hr2,
    Function.injective_id, fun w hw => (hF' w (closedBall_subset_closedBall hr2
      (ball_subset_closedBall hw))).differentiableWithinAt, ?_, ?_, ?_⟩
  · exact deriv_comp_symm_ne_zero (IsManifold.chart_mem_maximalAtlas x) hxφ
      (analyticAt_chart hxφ (eventually_of_mem (hQ.mem_nhds hx) hF)) h1
  · filter_upwards [hG, (hlim.mono (half_pos hr) hr2).eventually_chart] with c hc hch w hw
    obtain ⟨_, ⟨v, hv, rfl⟩, hvw⟩ := hch.2.2.2 (mem_image_of_mem _ hw)
    have h2 := hc _ (h (closedBall_subset_closedBall hr2 (ball_subset_closedBall hv))).2
    exact ((hvw ▸ h2).comp w ((mdifferentiable_chart (I := 𝓘(ℂ)) (c.toSurface x)
      ).mdifferentiableAt_symm (hch.2.2.1 hw))).differentiableAt.differentiableWithinAt
  · exact (hlim.tendstoUniformlyOn_comp_symm hQ
      (fun y hy => (hF y hy).continuousAt.continuousWithinAt)
      (fun K hK hKQ => hGF K hK (Set.disjoint_left.2 fun y hy => hKQ hy))
      (isCompact_closedBall (φ x) (r / 2 / 2)) (closedBall_subset_ball (by linarith)) (by
        rintro _ ⟨w, hw, rfl⟩
        exact (h (closedBall_subset_closedBall (by linarith) hw)).2)).mono ball_subset_closedBall

end CoordinateChange

variable {τ : X → X} {B : Set X}

/-- Near each point an equivariant embedding close to the identity keeps the halves. -/
theorem IsHalfIn.exists_nhds_mem_iff (hτ : IsRealStructure τ) (hB : IsHalfIn τ B univ)
    {G : Set X} (hG : IsOpen G) {y : X} (hy : y ∈ G) :
    ∃ N ∈ 𝓝 y, ∃ O : Set (X × X), IsOpen O ∧ (∀ x, (x, x) ∈ O) ∧ ∀ Φ : X → X,
      ContinuousOn Φ G → InjOn Φ G → (∀ x ∈ G, τ x ∈ G ∧ Φ (τ x) = τ (Φ x)) →
        (∀ x ∈ G, (x, Φ x) ∈ O) → ∀ x ∈ N, Φ x ∈ B ↔ x ∈ B := by
  -- a point that is not fixed has a neighbourhood on its side
  have hside (x : X) (hx : τ x ≠ x) : ∃ T : Set X, IsOpen T ∧ x ∈ T ∧
      ∀ z ∈ T, z ∈ B ↔ x ∈ B := by
    by_cases hxB : x ∈ B
    · exact ⟨τ ⁻¹' (univ \ B), hB.isOpen_diff.preimage hτ.continuous,
        ⟨mem_univ _, fun h => hx (hB.apply_eq x trivial hxB h)⟩, fun z hz =>
          iff_of_true ((hB.mem_or_mem z trivial).resolve_right hz.2) hxB⟩
    · exact ⟨univ \ B, hB.isOpen_diff, ⟨mem_univ _, hxB⟩, fun z hz => iff_of_false hz.2 hxB⟩
  by_cases hfix : τ y = y
  · obtain ⟨ζ, -, hyζ, hζG, -, ⟨r, hr, hζr⟩, hζ⟩ := hτ.exists_chart hfix (hG.mem_nhds hy)
    have hw : (r / 2 : ℝ) * Complex.I ∈ ζ.target := by
      rw [hζr, mem_ball_zero_iff, norm_mul, Complex.norm_I, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
      linarith
    set p := ζ.symm ((r / 2 : ℝ) * Complex.I)
    have hp : p ∈ ζ.source := ζ.map_target hw
    have hpi : (ζ p).im = r / 2 := by
      rw [ζ.right_inv hw]
      simp
    obtain ⟨T, hT, hpT, hTB⟩ := hside p fun h => by
      have h1 := congrArg Complex.im ((hζ p hp).2.symm.trans (congrArg ζ h))
      rw [Complex.conj_im, hpi] at h1
      linarith
    refine ⟨ζ.source, ζ.open_source.mem_nhds hyζ, {p}ᶜ ×ˢ univ ∪ univ ×ˢ T,
      (isOpen_compl_singleton.prod isOpen_univ).union (isOpen_univ.prod hT), fun x => ?_,
      fun Φ hΦ hi hΦτ hO => ?_⟩
    · by_cases h : x = p
      · exact Or.inr ⟨trivial, h ▸ hpT⟩
      · exact Or.inl ⟨h, trivial⟩
    · have hpB : Φ p ∈ B ↔ p ∈ B := hTB _
        ((hO p (hζG hp)).resolve_left fun h => h.1 rfl).2
      have hA : IsHalfIn τ (Φ ⁻¹' B) G := by
        refine ⟨?_, fun q hq => (hΦτ q hq).1, fun q hq => ?_, fun q hq h1 h2 => ?_⟩
        · convert hΦ.isOpen_inter_preimage hG hB.isOpen_diff using 1
          ext q
          simp
        · rw [mem_preimage, mem_preimage, (hΦτ q hq).2]
          exact hB.mem_or_mem _ trivial
        · rw [mem_preimage, (hΦτ q hq).2] at h2
          exact hi (hΦτ q hq).1 hq ((hΦτ q hq).2.trans (hB.apply_eq _ trivial h1 h2))
      intro x hx
      have h3 := hA.mem_iff_or hτ.continuous hζG hζr hζ
      have h4 := hB.mem_iff_or hτ.continuous (subset_univ _) hζr hζ
      have h5 : ¬ (ζ p).im ≤ 0 := by rw [hpi]; linarith
      have h6 : 0 ≤ (ζ p).im := by rw [hpi]; linarith
      rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4
      · exact (h3 x hx).trans (h4 x hx).symm
      · exact absurd ((h4 p hp).1 (hpB.1 ((h3 p hp).2 h6))) h5
      · exact absurd ((h3 p hp).1 (hpB.2 ((h4 p hp).2 h6))) h5
      · exact (h3 x hx).trans (h4 x hx).symm
  · obtain ⟨T, hT, hyT, hTB⟩ := hside y hfix
    have := ChartedSpace.locallyCompactSpace ℂ X
    obtain ⟨N, hN, hNT, hNc⟩ := local_compact_nhds ((hT.inter hG).mem_nhds ⟨hyT, hy⟩)
    refine ⟨N, hN, Nᶜ ×ˢ univ ∪ univ ×ˢ T,
      (hNc.isClosed.isOpen_compl.prod isOpen_univ).union (isOpen_univ.prod hT), fun x => ?_,
      fun Φ hΦ hi hΦτ hO x hx => ?_⟩
    · by_cases h : x ∈ N
      · exact Or.inr ⟨trivial, (hNT h).1⟩
      · exact Or.inl ⟨h, trivial⟩
    · exact (hTB _ ((hO x (hNT hx).2).resolve_left fun h => h.1 hx).2).trans
        (hTB x (hNT hx).1).symm

variable [CompactSpace X]

/-- **Embeddings into surfaces with changed coordinates.**  Off a finite set without the points of a
given one, the surface embeds into those with slightly changed coordinates, by maps near the
identity that keep the halves. -/
theorem IsRealStructure.exists_embedding (hτ : IsRealStructure τ) (hB : IsHalfIn τ B univ)
    (A : Finset X) : ∃ Q : Finset X, Disjoint Q A ∧ (∀ x, τ x ∈ Q ↔ x ∈ Q) ∧
      ∀ K, IsCompact K → Disjoint K (Q : Set X) → ∀ N : Set (X × X), IsOpen N →
        (∀ x, (x, x) ∈ N) → ∀ᶠ c in small X, c.IsReal τ → ∃ (U : Set X) (Φ : X → X), IsOpen U ∧
          K ⊆ U ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun x => c.toSurface (Φ x)) U ∧ InjOn Φ U ∧
          (∀ x ∈ U, (x, Φ x) ∈ N ∧ (Φ x ∈ B ↔ x ∈ B)) ∧ K ⊆ Φ '' U := by
  obtain ⟨Q, F, G, hQA, hQτ, hFτ, hGτ, hF, hG, hGF⟩ := hτ.exists_generic_function A
  refine ⟨Q, hQA, hQτ, fun K hK hKQ N hN hNd => ?_⟩
  have hQo : IsOpen (Q : Set X)ᶜ := Q.finite_toSet.isClosed.isOpen_compl
  have := ChartedSpace.locallyCompactSpace ℂ X
  -- a compact neighbourhood and its image
  obtain ⟨K₁, hK₁, hKK₁, hK₁Q⟩ := exists_compact_between hK hQo
    (Set.subset_compl_iff_disjoint_right.2 hKQ)
  have hK₂ : IsCompact (K₁ ∪ τ '' K₁) := hK₁.union (hK₁.image hτ.continuous)
  have hK₂Q : K₁ ∪ τ '' K₁ ⊆ (Q : Set X)ᶜ := union_subset hK₁Q (by
    rintro _ ⟨x, hx, rfl⟩ h
    exact hK₁Q hx ((hQτ x).1 h))
  set l : Filter (CoordinateChange X) := small X ⊓ 𝓟 {c | c.IsReal τ}
  have hl : l ≤ small X := inf_le_left
  obtain ⟨U, O₀, hU, hKU, hUQ, hO₀, hO₀d, hlift⟩ := eventually_exists_lift (l := l)
    (h := fun c => c.toSurface) (F := G) (f := F) hK₂ hQo hK₂Q
    (fun C _ _ => Eventually.of_forall fun c => c.toSurface.injective.injOn) fun x hx =>
      CoordinateChange.isLiftablePoint hl (fun x hx => (hF x hx).1)
        (eventually_inf_principal.2 (Eventually.of_forall hG))
        (fun K hK hKQ u hu => (hGF K hK hKQ u hu).filter_mono hl) (hK₂Q hx) (hF x (hK₂Q hx)).2
  -- the halves
  set V := U ∩ τ ⁻¹' U
  have hV : IsOpen V := hU.inter (hU.preimage hτ.continuous)
  have hKV : K₁ ⊆ V := fun x hx => ⟨hKU (Or.inl hx), hKU (Or.inr (mem_image_of_mem τ hx))⟩
  obtain ⟨O₁, hO₁, hO₁d, hhalf⟩ : ∃ O : Set (X × X), IsOpen O ∧ (∀ x, (x, x) ∈ O) ∧
      ∀ Φ : X → X, ContinuousOn Φ V → InjOn Φ V → (∀ x ∈ V, τ x ∈ V ∧ Φ (τ x) = τ (Φ x)) →
        (∀ x ∈ V, (x, Φ x) ∈ O) → ∀ x ∈ K₁, Φ x ∈ B ↔ x ∈ B := by
    refine hK₁.induction_on ⟨univ, isOpen_univ, fun _ => trivial, by simp⟩ ?_ ?_ ?_
    · rintro s t hst ⟨O, hO, hOd, h⟩
      exact ⟨O, hO, hOd, fun Φ h1 h2 h3 h4 x hx => h Φ h1 h2 h3 h4 x (hst hx)⟩
    · rintro s t ⟨O, hO, hOd, h⟩ ⟨O', hO', hOd', h'⟩
      refine ⟨O ∩ O', hO.inter hO', fun x => ⟨hOd x, hOd' x⟩, fun Φ h1 h2 h3 h4 x hx => ?_⟩
      exact hx.elim (h Φ h1 h2 h3 (fun y hy => (h4 y hy).1) x)
        (h' Φ h1 h2 h3 (fun y hy => (h4 y hy).2) x)
    · intro y hy
      obtain ⟨N, hN, O, h⟩ := hB.exists_nhds_mem_iff hτ hV (hKV hy)
      exact ⟨N, mem_nhdsWithin_of_mem_nhds hN, O, h⟩
  have hOpen : IsOpen (interior K₁ ×ˢ (univ : Set X) ∪ univ ×ˢ Kᶜ) :=
    (isOpen_interior.prod isOpen_univ).union (isOpen_univ.prod hK.isClosed.isOpen_compl)
  refine (eventually_inf_principal.1 (hlift (N ∩ Prod.map τ τ ⁻¹' O₀ ∩ O₁ ∩
    (interior K₁ ×ˢ univ ∪ univ ×ˢ Kᶜ)) (((hN.inter (hO₀.preimage
      (hτ.continuous.prodMap hτ.continuous))).inter hO₁).inter hOpen) fun x =>
        ⟨⟨⟨hNd x, hO₀d _⟩, hO₁d x⟩, ?_⟩)).mono fun c hc hcτ => ?_
  · by_cases hx : x ∈ K
    · exact Or.inl ⟨hKK₁ hx, trivial⟩
    · exact Or.inr ⟨trivial, hx⟩
  obtain ⟨Φ, hΦ, hi, hval, huniq, himg⟩ := hc hcτ
  set Ψ : X → X := fun x => c.toSurface.symm (Φ x)
  have hΨ (x : X) : c.toSurface (Ψ x) = Φ x := c.toSurface.apply_symm_apply _
  have hmem {x : X} (hx : x ∈ U) : (x, Ψ x) ∈ N ∩ Prod.map τ τ ⁻¹' O₀ ∩ O₁ ∩
      (interior K₁ ×ˢ univ ∪ univ ×ˢ Kᶜ) := by
    obtain ⟨x', hx', h⟩ := (hval x hx).2
    rwa [show Ψ x = x' from c.toSurface.symm_apply_eq.2 h.symm]
  have hKU' : interior K₁ ⊆ U := fun x hx => (hKV (interior_subset hx)).1
  have hΨc : ContinuousOn Ψ V := c.toSurface.symm.continuous.comp_continuousOn
    (hΦ.continuousOn.mono inter_subset_left)
  have hΨi : InjOn Ψ U := fun x hx y hy h => hi hx hy (c.toSurface.symm.injective h)
  have hΨτ (x : X) (hx : x ∈ V) : τ x ∈ V ∧ Ψ (τ x) = τ (Ψ x) := by
    refine ⟨⟨hx.2, by rw [mem_preimage, hτ.involutive x]; exact hx.1⟩, ?_⟩
    refine c.toSurface.symm_apply_eq.2 (huniq (τ x) hx.2 _ (hmem hx.1).1.1.2 ?_).symm
    rw [hGτ, hΨ, (hval x hx.1).1, hFτ]
  refine ⟨interior K₁, Ψ, isOpen_interior, hKK₁, ?_, hΨi.mono hKU', fun x hx =>
    ⟨(hmem (hKU' hx)).1.1.1, hhalf Ψ hΨc (hΨi.mono inter_subset_left) hΨτ
      (fun x hx => (hmem hx.1).1.2) x (interior_subset hx)⟩, fun y hy => ?_⟩
  · simp only [hΨ]
    exact hΦ.mono hKU'
  · obtain ⟨x, hx, h⟩ := himg (mem_image_of_mem _ (Or.inl (interior_subset (hKK₁ hy))))
    have hxy : Ψ x = y := c.toSurface.symm_apply_eq.2 h
    refine ⟨x, ((hmem hx).2.resolve_right fun h => h.2 (hxy ▸ hy)).1, hxy⟩

end BareCurves

end
