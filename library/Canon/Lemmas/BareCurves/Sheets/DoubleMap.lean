/-
Lemmas only: holomorphic embeddings of open parts of a surface give such maps of the doubles.
-/
import Canon.Lemmas.BareCurves.HolomorphicEmbedding
import Canon.Lemmas.BareCurves.Sheets.Kernel
import Canon.Lemmas.FurtherProofs.SkeinCount.Unbordered

/-!
# Maps of doubles

Let a map be a holomorphic embedding near the complement of a part of a surface with boundary.  Then
the map on both copies is one near the complement of this part in the double, by the reflection
principle.

## Main definition

* `BareCurves.Sheets.doubleMap ψ`: the map `ψ` on both copies.

## Main results

* `SkeinCount.Unbordered.isHolomorphic_coe`: holomorphic maps of Riemann surfaces, as maps of
  surfaces with empty boundary.
* `BareCurves.Sheets.isPieceOff_doubleMap`: the double of a piece.
* `BareCurves.Sheets.IsNear.double`: the double of a map close to the identity.
-/

open EuclideanHalfSpace Filter Manifold Set SkeinCount Topology TopologicalSpace
open BorderedRiemannSurface (IsHolomorphic isHolomorphicInside_of_eventuallyEq)
open scoped ComplexConjugate

noncomputable section

namespace SkeinCount.Unbordered

variable {S T : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T]

/-- Holomorphic maps of Riemann surfaces are holomorphic maps of surfaces with empty boundary. -/
theorem isHolomorphic_coe {f : S → T} {O : Opens (Unbordered S)}
    (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f (O : Set (Unbordered S))) :
    IsHolomorphic (Y := Unbordered T) fun p : O => f (p : Unbordered S) := by
  have hc : Continuous fun p : O => f (p : Unbordered S) := hf.continuousOn.domRestrict
  refine ⟨hc, fun e he e' he' => ?_⟩
  obtain ⟨x, hx⟩ := mem_iUnion.1 he
  obtain rfl := mem_singleton_iff.1 hx
  obtain ⟨y, rfl⟩ := he'
  let x' : S := (x : Unbordered S)
  let c : ℂ → S := fun u => (chartAt ℂ x').symm (u + -(Complex.I - chartAt ℂ x' x'))
  set e := (chartAt (EuclideanHalfSpace 2) (x : Unbordered S)).subtypeRestr ⟨x⟩
  have hsymm {u : ℂ} (hu : 0 < u.im) (hu' : ofComplex u ∈ e.target) :
      ((e.symm (ofComplex u) : O) : Unbordered S) = c u := by
    refine (subtypeRestr_symm_coe x hu').trans ?_
    show (chartAt ℂ x').symm (toComplex (ofComplex u) + _) = _
    rw [toComplex_ofComplex hu.le]
    rfl
  refine isHolomorphicInside_of_eventuallyEq fun z hz hs => ?_
  have h1 := hsymm hz hs.1
  have h2 : c z ∈ (O : Set (Unbordered S)) := h1 ▸ Subtype.property _
  have h3 : z + -(Complex.I - chartAt ℂ x' x') ∈ (chartAt ℂ x').target := by
    have h : toComplex (ofComplex z) + -(Complex.I - chartAt ℂ x' x') ∈ (chartAt ℂ x').target :=
      (OpenPartialHomeomorph.subtypeRestr_target_subset _ _ hs.1).2.2
    rwa [toComplex_ofComplex hz.le] at h
  have h4 : f (c z) ∈ (chart y).source := congrArg f h1 ▸ hs.2
  have h5 : DifferentiableAt ℂ (fun u => chartAt ℂ y (f (c u)) + (Complex.I - chartAt ℂ y y)) z :=
    ((mdifferentiableAt_atlas (chart_mem_atlas ℂ y) h4.1.1).comp z
      (((hf _ h2).mdifferentiableAt (O.isOpen.mem_nhds h2)).comp z
        ((mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ x') h3).comp z
          (differentiableAt_id.add_const _).mdifferentiableAt))).differentiableAt.add_const _
  refine ⟨_, h5, ?_⟩
  have h6 : 0 < (chartAt ℂ y (f (c z)) + (Complex.I - chartAt ℂ y y)).im := h4.2
  filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz),
    (Complex.continuous_im.continuousAt.comp h5.continuousAt).eventually (lt_mem_nhds h6),
    (e.open_target.preimage continuous_ofComplex).mem_nhds hs.1]
    with u hu hu' hu''
  refine (congrArg (fun p : S => toComplex (chart y (f p))) (hsymm hu hu'')).trans ?_
  exact toComplex_ofComplex hu'.le

end SkeinCount.Unbordered

namespace BareCurves.Sheets

open Double

variable {S T : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]

/-- The map `ψ` on both copies of `S` in its double. -/
def doubleMap (ψ : S → T) (p : Double S) : Double T :=
  open Classical in if p ∈ range upper then upper (ψ (fold p)) else lower (ψ (fold p))

theorem doubleMap_upper (ψ : S → T) (s : S) : doubleMap ψ (upper s) = upper (ψ s) :=
  if_pos (mem_range_self s)

theorem doubleMap_lower {ψ : S → T} {s : S}
    (h : s ∈ (𝓡∂ 2).boundary S → ψ s ∈ (𝓡∂ 2).boundary T) :
    doubleMap ψ (lower s) = lower (ψ s) := by
  by_cases hs : lower s ∈ range upper
  · obtain ⟨t, ht⟩ := hs
    obtain ⟨rfl, hb⟩ := upper_eq_lower_iff.1 ht
    rw [← ht, doubleMap_upper]
    exact upper_eq_lower_iff.2 ⟨rfl, h hb⟩
  · exact if_neg hs

theorem fold_doubleMap (ψ : S → T) (p : Double S) : fold (doubleMap ψ p) = ψ (fold p) := by
  by_cases h : p ∈ range upper
  exacts [congrArg fold (if_pos h), congrArg fold (if_neg h)]

variable [BorderedRiemannSurface S] [BorderedRiemannSurface T] {ψ : S → T} {O : Opens S}
  (hi : IsOpenEmbedding fun p : O => ψ p) (hψ : IsHolomorphic fun p : O => ψ p)

include hi

omit [BorderedRiemannSurface S] [BorderedRiemannSurface T] in
/-- Embeddings of open parts map inner points to inner points. -/
theorem mem_boundary_iff_of_opens {p : S} (hp : p ∈ O) :
    ψ p ∈ (𝓡∂ 2).boundary T ↔ p ∈ (𝓡∂ 2).boundary S :=
  (mem_boundary_iff_of_isOpenEmbedding hi ⟨p, hp⟩).trans
    (mem_boundary_iff_of_isOpenEmbedding O.isOpenEmbedding' ⟨p, hp⟩).symm

theorem continuousOn_doubleMap : ContinuousOn (doubleMap ψ) (fold ⁻¹' (O : Set S)) := by
  have h : ContinuousOn (fun p => ψ (fold p)) (fold ⁻¹' (O : Set S)) :=
    (continuousOn_iff_continuous_domRestrict.2 hi.continuous).comp continuous_fold.continuousOn
      fun p hp => hp
  refine continuousOn_of_isClosed isClosedEmbedding_upper.isClosed_range
    isClosedEmbedding_lower.isClosed_range ?_ ?_ ?_
  · refine eq_univ_of_forall fun p => ?_
    obtain ⟨s, rfl⟩ | ⟨s, rfl⟩ := upper_or_lower p
    exacts [.inl ⟨s, rfl⟩, .inr ⟨s, rfl⟩]
  · refine (isClosedEmbedding_upper.continuous.comp_continuousOn
      (h.mono inter_subset_left)).congr ?_
    rintro _ ⟨hs, s, rfl⟩
    exact doubleMap_upper ψ s
  · refine (isClosedEmbedding_lower.continuous.comp_continuousOn
      (h.mono inter_subset_left)).congr ?_
    rintro _ ⟨hs, s, rfl⟩
    exact doubleMap_lower (mem_boundary_iff_of_opens hi hs).2

omit [BorderedRiemannSurface S] [BorderedRiemannSurface T] in
theorem injOn_doubleMap : InjOn (doubleMap ψ) (fold ⁻¹' (O : Set S)) := by
  have hinj {s t : S} (hs : s ∈ O) (ht : t ∈ O) (h : ψ s = ψ t) : s = t :=
    congrArg Subtype.val (hi.injective (a₁ := ⟨s, hs⟩) (a₂ := ⟨t, ht⟩) h)
  have hb {s : S} (hs : s ∈ O) := mem_boundary_iff_of_opens hi hs
  have key {s t : S} (hs : s ∈ O) (ht : t ∈ O) (h : upper (ψ s) = lower (ψ t)) :
      upper s = lower t := by
    obtain ⟨h1, h2⟩ := upper_eq_lower_iff.1 h
    exact upper_eq_lower_iff.2 ⟨hinj hs ht h1, (hb hs).1 h2⟩
  intro p hp q hq h
  obtain ⟨s, hs, rfl | rfl⟩ := exists_of_fold_mem hp <;>
    obtain ⟨t, ht, rfl | rfl⟩ := exists_of_fold_mem hq
  · rw [doubleMap_upper, doubleMap_upper] at h
    exact congrArg upper (hinj hs ht (congrArg fold h))
  · rw [doubleMap_upper, doubleMap_lower (hb ht).2] at h
    exact key hs ht h
  · rw [doubleMap_upper, doubleMap_lower (hb hs).2] at h
    exact (key ht hs h.symm).symm
  · rw [doubleMap_lower (hb hs).2, doubleMap_lower (hb ht).2] at h
    exact congrArg lower (hinj hs ht (congrArg fold h))

omit [BorderedRiemannSurface T] in
theorem isOpen_image_doubleMap {V : Set (Double S)} (hV : IsOpen V)
    (hVO : V ⊆ fold ⁻¹' (O : Set S)) : IsOpen (doubleMap ψ '' V) := by
  have key {ι : S → Double S} {ι' : T → Double T} (hι : Continuous ι) (h1 : ∀ s, fold (ι s) = s)
      (h2 : ∀ t, fold (ι' t) = t) (h3 : ∀ s ∈ O, doubleMap ψ (ι s) = ι' (ψ s)) :
      IsOpen (ι' ⁻¹' (doubleMap ψ '' V)) := by
    convert! isOpen_image_of_isOpenEmbedding hi (hV.preimage hι) (fun s hs => h1 s ▸ hVO hs) using 1
    ext t
    constructor
    · rintro ⟨p, hp, h⟩
      have h4 : ψ (fold p) = t := (fold_doubleMap ψ p).symm.trans ((congrArg fold h).trans (h2 t))
      have h5 : ι (fold p) = p := by
        refine injOn_doubleMap hi ?_ (hVO hp) ((h3 _ (hVO hp)).trans (h4 ▸ h.symm))
        rw [mem_preimage, h1]
        exact hVO hp
      exact ⟨fold p, by rwa [mem_preimage, h5], h4⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨ι s, hs, h3 s (h1 s ▸ hVO hs)⟩
  exact isOpen_coinduced.2 (isOpen_sum_iff.2
    ⟨key isClosedEmbedding_upper.continuous (fun _ => rfl) (fun _ => rfl) fun s _ =>
      doubleMap_upper ψ s, key isClosedEmbedding_lower.continuous (fun _ => rfl) (fun _ => rfl)
        fun s hs => doubleMap_lower (mem_boundary_iff_of_opens hi hs).2⟩)

include hψ

/-- **The map on the doubles is holomorphic.** -/
theorem mdifferentiableOn_doubleMap :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (doubleMap ψ) (fold ⁻¹' (O : Set S)) := by
  intro p hp
  set x : O := ⟨fold p, hp⟩
  set e := chartAt (EuclideanHalfSpace 2) (x : S)
  set e' := chartAt (EuclideanHalfSpace 2) (ψ x)
  have he : e ∈ atlas (EuclideanHalfSpace 2) S := chart_mem_atlas _ _
  have he' : e' ∈ atlas (EuclideanHalfSpace 2) T := chart_mem_atlas _ _
  have hψc : ContinuousOn ψ O := continuousOn_iff_continuous_domRestrict.2 hi.continuous
  have hO : IsOpen (O ∩ ψ ⁻¹' e'.source : Set S) :=
    hψc.isOpen_inter_preimage O.isOpen e'.open_source
  set V : Set (EuclideanHalfSpace 2) := e.target ∩ e.symm ⁻¹' (O ∩ ψ ⁻¹' e'.source)
  have hV : IsOpen V := e.isOpen_inter_preimage_symm hO
  have hVz {z : ℂ} (hz : z ∈ up ⁻¹' V) (h0 : 0 ≤ z.im) : ofComplex z ∈ V := up_of_nonneg h0 ▸ hz
  set f : ℂ → ℂ := toComplex ∘ (e' ∘ ψ ∘ e.symm) ∘ ofComplex
  have hr : ∀ z ∈ up ⁻¹' V, z.im = 0 → (f z).im = 0 := fun z hz h0 => by
    have h1 := hVz hz h0.ge
    have h2 := (im_toComplex_eq_zero he (e.map_target h1.1)).1 (by
      rw [e.right_inv h1.1, toComplex_ofComplex h0.ge, h0])
    exact (im_toComplex_eq_zero he' h1.2.2).2 ((mem_boundary_iff_of_opens hi h1.2.1).2 h2)
  have hf : DifferentiableOn ℂ (Port.schwarzExtension f) (up ⁻¹' V) := by
    refine Port.differentiableOn_schwarzExtension (hV.preimage continuous_up)
      (fun z hz => by rwa [mem_preimage, up_conj]) ?_ ?_ hr
    · exact continuous_toComplex.comp_continuousOn (ContinuousOn.comp (t := V)
        (e'.continuousOn.comp (hψc.comp (e.continuousOn_symm.mono inter_subset_left)
          fun v hv => hv.2.1) fun v hv => hv.2.2) continuous_ofComplex.continuousOn
            fun z hz => hVz hz.1 hz.2)
    · set c := chartAt (EuclideanHalfSpace 2) x
      have hc {v : EuclideanHalfSpace 2} (hv : v ∈ V) : v ∈ c.target := by
        have h1 : c ⟨e.symm v, hv.2.1⟩ = v := e.right_inv hv.1
        have h2 : c.source = Subtype.val ⁻¹' e.source := e.subtypeRestr_source ⟨x⟩
        rw [← h1]
        exact c.map_source (h2 ▸ e.map_target hv.1)
      have hcz {z : ℂ} (hz : z ∈ up ⁻¹' V ∩ {z | 0 < z.im}) :
          (c.symm (ofComplex z) : S) = e.symm (ofComplex z) :=
        subtypeRestr_symm_coe x (hc (hVz hz.1 hz.2.le))
      refine ((hψ.2 c (chart_mem_atlas _ _) e' he').mono fun z hz => ⟨hz.2, hc (hVz hz.1 hz.2.le),
        ?_⟩).congr fun z hz => congrArg (fun s => toComplex (e' (ψ s))) (hcz hz).symm
      rw [mem_preimage, mem_preimage, hcz hz]
      exact (hVz hz.1 hz.2.le).2.2
  -- the map in the charts
  have hs {s : S} (hs : s ∈ e.source ∩ (O ∩ ψ ⁻¹' e'.source)) :
      e s ∈ V ∧ f (toComplex (e s)) = toComplex (e' (ψ s)) := by
    refine ⟨⟨e.map_source hs.1, ?_⟩, ?_⟩
    · rw [mem_preimage, e.left_inv hs.1]
      exact hs.2
    · simp only [f, Function.comp_apply, ofComplex_toComplex, e.left_inv hs.1]
  have hq {q : Double S} (hq : fold q ∈ e.source ∩ (O ∩ ψ ⁻¹' e'.source)) :
      chart e' he' (doubleMap ψ q) = Port.schwarzExtension f (chart e he q) := by
    obtain ⟨s, h1, rfl | rfl⟩ := exists_of_fold_mem hq
    · have h3 : chart e he (upper s) = toComplex (e s) := coord_upper e s
      rw [doubleMap_upper, h3, Port.schwarzExtension_of_nonneg (e s).2, (hs h1).2]
      exact coord_upper e' (ψ s)
    · have h3 : chart e he (lower s) = conj (toComplex (e s)) := coord_lower he h1.1
      rw [doubleMap_lower (mem_boundary_iff_of_opens hi h1.2.1).2, h3,
        Port.schwarzExtension_of_nonpos (hr _ ?_) (neg_nonpos.2 (e s).2), Complex.conj_conj,
        (hs h1).2]
      · exact coord_lower he' h1.2.2
      · rw [mem_preimage, up_conj, up_toComplex]
        exact (hs h1).1
  have hp' : fold p ∈ e.source ∩ (O ∩ ψ ⁻¹' e'.source) :=
    ⟨mem_chart_source _ _, hp, mem_chart_source _ _⟩
  have hfold {q : Double S} (hq : fold q ∈ e.source ∩ (O ∩ ψ ⁻¹' e'.source)) :
      doubleMap ψ q ∈ (chart e' he').source := by
    show fold (doubleMap ψ q) ∈ e'.source
    rw [fold_doubleMap]
    exact hq.2.2
  refine (MDifferentiableAt.congr_of_eventuallyEq (f := fun q =>
    (chart e' he').symm (Port.schwarzExtension f (chart e he q))) ?_ (mem_of_superset
      (((e.open_source.inter hO).preimage continuous_fold).mem_nhds hp') fun q h => ?_)
        ).mdifferentiableWithinAt
  · have h1 : chart e he p ∈ up ⁻¹' V := by
      show up (coord e p) ∈ V
      rw [up_coord]
      exact (hs hp').1
    have h2 : chart e he ∈ atlas ℂ (Double S) := ⟨e, he, rfl⟩
    have h3 : chart e' he' ∈ atlas ℂ (Double T) := ⟨e', he', rfl⟩
    exact (mdifferentiableAt_atlas_symm h3 (hq hp' ▸ (chart e' he').map_source (hfold hp'))).comp p
      ((hf.differentiableAt ((hV.preimage continuous_up).mem_nhds h1)).mdifferentiableAt.comp p
        (mdifferentiableAt_atlas h2 hp'.1))
  · exact ((chart e' he').left_inv (hfold h)).symm.trans (congrArg (chart e' he').symm (hq h))

omit hi hψ in
/-- **The double of a piece** is a piece of the double. -/
theorem isPieceOff_doubleMap {W : Set S} (h : IsPieceOff W ψ) :
    IsPieceOff (S := Unbordered (Double S)) (T := Unbordered (Double T)) (fold ⁻¹' W)
      (doubleMap ψ) := by
  obtain ⟨O, hO, hi, hψ⟩ := h
  let O' : Opens (Unbordered (Double S)) := ⟨fold ⁻¹' O, O.isOpen.preimage continuous_fold⟩
  refine ⟨O', fun p hp => hO hp, .of_continuous_injective_isOpenMap
    (continuousOn_doubleMap hi).domRestrict (injOn_doubleMap hi).injective fun U hU => ?_,
      Unbordered.isHolomorphic_coe (mdifferentiableOn_doubleMap hi hψ)⟩
  exact (image_image (doubleMap ψ) (Subtype.val : O' → Double S) U).subst
    (isOpen_image_doubleMap hi (O'.isOpen.isOpenMap_subtype_val U hU)
      (by rintro _ ⟨p, -, rfl⟩; exact p.2))

omit hi hψ in
/-- Nearby functions on surfaces are near each other on the doubles. -/
theorem IsNear.double {W : Set S} {δ : ℝ} {A : S → ℝ} {A' : T → ℝ} (h : IsNear W δ ψ A A') :
    IsNear (S := Unbordered (Double S)) (T := Unbordered (Double T)) (fold ⁻¹' W) δ (doubleMap ψ)
      (A ∘ fold) (A' ∘ fold) := by
  refine ⟨isPieceOff_doubleMap h.isPieceOff, fun p hp => ?_, fun y hy => ?_⟩
  · have h1 : fold (doubleMap ψ p) = ψ (fold p) := fold_doubleMap ψ p
    exact (congrArg (fun t => |A' t - A (fold p)|) h1).trans_le (h.abs_sub_le _ hp)
  · obtain ⟨O, hO, hi, -⟩ := h.isPieceOff
    obtain ⟨p, hp, h1⟩ := h.exists_abs_sub_le (fold y) fun ⟨s, hs, h2⟩ => hy <| by
      obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := upper_or_lower y
      · exact ⟨upper s, hs, (doubleMap_upper ψ s).trans (congrArg upper h2)⟩
      · exact ⟨lower s, hs, (doubleMap_lower (mem_boundary_iff_of_opens hi (hO hs)).2).trans
          (congrArg lower h2)⟩
    exact ⟨upper p, hp, h1⟩

end BareCurves.Sheets
