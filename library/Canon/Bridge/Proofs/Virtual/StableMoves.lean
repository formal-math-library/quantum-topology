import Canon.Bridge.Proofs.Virtual.DiscCollapse
import Canon.Bridge.Proofs.Virtual.SurfaceLinkModel
import Canon.Other.Proofs.Lemmas.Knot.Virtual.LinkImage
import Canon.Other.Proofs.Lemmas.Knot.Virtual.Cellular
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveSides

/-!
# The moves of stable equivalence in the two parts of the library

For a link and a model of it, diffeomorphisms of product form and destabilisations along vertical
annuli are isomorphisms and destabilisations of the models; conversely every destabilisation of
the model is one of the link, up to isomorphism of the resulting models.  The one library cuts
two closed discs out of the new surface, the other two points: the discs are collapsed to their
centres away from the link.

* `Virtual.SurfaceLink.IsProductIsomorphic.isModelledBy`
* `Virtual.SurfaceLink.IsVerticalDestabilisation.exists_partialDiffeomorph`,
  `Virtual.SurfaceLink.IsVerticalDestabilisation.isDestabilisation_models`
* `Virtual.SurfaceLink.exists_isVerticalDestabilisation_of_models`
* `Virtual.SurfaceLink.IsModelledBy.exists_of_isIsomorphic`
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff Topology
open Real Module

namespace Manifold

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {H H' H'' : Type*} [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'} {K : ModelWithCorners ℝ G H''}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P] [IsManifold K 1 P]

/-- A composite of partial diffeomorphisms that preserve orientation preserves it. -/
theorem Orientation.preservesAt_partialTrans {o : Orientation I M} {o' : Orientation J N}
    {o'' : Orientation K P} (g : PartialDiffeomorph I J M N ∞) (h : PartialDiffeomorph J K N P ∞)
    (hg : ∀ x ∈ g.source, o.PreservesAt o' g x) (hh : ∀ y ∈ h.source, o'.PreservesAt o'' h y)
    {x : M} (hx : x ∈ (g.trans h).source) : o.PreservesAt o'' (g.trans h) x :=
  (hh _ hx.2).comp (hg _ hx.1)
    ((h.contMDiffOn_toFun.contMDiffAt (h.open_source.mem_nhds hx.2)).mdifferentiableAt (by simp))
    ((g.contMDiffOn_toFun.contMDiffAt (g.open_source.mem_nhds hx.1)).mdifferentiableAt (by simp))

/-- Orientation is preserved at a point in the one library exactly when it is in the other. -/
theorem Orientation.preservesAt_ofOther_iff [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {o : Canon.ManifoldOrientation I M} {o' : Canon.ManifoldOrientation J N} {f : M → N} {x : M} :
    (Orientation.ofOther o).PreservesAt (Orientation.ofOther o') f x ↔
      Canon.PreservesOrientationAt o o' f x :=
  (Orientation.ofOther o).preservesAt_iff_other (Orientation.ofOther o') f x

end Manifold

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A knot of period `2π` read through a diffeomorphism is a simple closed curve of period one. -/
theorem exists_simpleClosedCurve_of_knot {T : ClosedOrientedManifold 2}
    (e : M ≃ₘ^∞⟮I, 𝓡 2⟯ T.carrier) (c : Knot.Link I M 1) :
    ∃ C : SimpleClosedCurve (𝓡 2) T.carrier, C.range = e '' c.carrier := by
  have hm : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ fun t : ℝ => 2 * π * t :=
    (contDiff_const.mul contDiff_id).contMDiff
  refine ⟨{
    toFun := fun t => e (c 0 (2 * π * t))
    contMDiff_toFun := e.contMDiff.comp ((c.contMDiff 0).comp hm)
    periodic := fun t => by
      show e (c 0 (2 * π * (t + 1))) = e (c 0 (2 * π * t))
      rw [mul_add, mul_one, c.periodic 0]
    injective_mod := fun s t h => by
      obtain ⟨-, k, hk⟩ := c.injective (e.injective h)
      refine ⟨-k, mul_left_cancel₀ (by positivity : (2 * π) ≠ 0) ?_⟩
      push_cast
      linear_combination -hk
    immersion := fun t => Virtual.mfderiv_one_ne_zero (Virtual.mfderiv_ne_zero_of_comp
      ((e.contMDiff.comp ((c.contMDiff 0).comp hm)).mdifferentiableAt (by simp))
      (e.symm.contMDiff.mdifferentiableAt (by simp)) ?_) }, ?_⟩
  · rw [show (e.symm ∘ fun s => e (c 0 (2 * π * s))) = fun s => c 0 (2 * π * s) from
      funext fun s => e.symm_apply_apply _]
    exact Virtual.mfderiv_comp_const_mul_ne_zero (by positivity)
      ((c.contMDiff 0).mdifferentiableAt (by simp)) (c.mfderiv_ne_zero 0 _)
  · show Set.range (fun t => e (c 0 (2 * π * t))) = _
    rw [Knot.Link.carrier, show (⋃ i : Fin 1, Set.range (c i)) = Set.range (c 0) by ext; simp,
      ← range_comp]
    exact ((mul_left_surjective₀ (by positivity : (2 * π) ≠ 0)).range_comp (e ∘ c 0))

/-- A simple closed curve of period one read through a diffeomorphism is a knot of period `2π`. -/
theorem exists_knot_of_simpleClosedCurve [IsManifold I ∞ M] [T2Space M]
    {T : ClosedOrientedManifold 2} (e : M ≃ₘ^∞⟮I, 𝓡 2⟯ T.carrier)
    (C : SimpleClosedCurve (𝓡 2) T.carrier) :
    ∃ c : Knot.Link I M 1, c.carrier = e.symm '' C.range := by
  have hm : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ fun t : ℝ => (2 * π)⁻¹ * t :=
    (contDiff_const.mul contDiff_id).contMDiff
  refine ⟨{
    toFun := fun _ t => e.symm (C ((2 * π)⁻¹ * t))
    contMDiff' := fun _ => e.symm.contMDiff.comp (C.contMDiff_toFun.comp hm)
    periodic' := fun _ t => by
      show e.symm (C ((2 * π)⁻¹ * (t + 2 * π))) = e.symm (C ((2 * π)⁻¹ * t))
      rw [show (2 * π)⁻¹ * (t + 2 * π) = (2 * π)⁻¹ * t + 1 by field_simp, C.periodic]
    mfderiv_ne_zero' := fun _ t => Virtual.mfderiv_ne_zero_of_comp
      ((e.symm.contMDiff.comp (C.contMDiff_toFun.comp hm)).mdifferentiableAt (by simp))
      (e.contMDiff.mdifferentiableAt (by simp)) ?_
    injective' := fun i j s t h => by
      obtain ⟨k, hk⟩ := C.injective_mod _ _ (e.symm.injective h)
      refine ⟨Subsingleton.elim _ _, -k, ?_⟩
      field_simp at hk
      push_cast
      linear_combination -hk }, ?_⟩
  · rw [show (e ∘ fun s => e.symm (C ((2 * π)⁻¹ * s))) = fun s => C ((2 * π)⁻¹ * s) from
      funext fun s => e.apply_symm_apply _]
    exact Virtual.mfderiv_comp_const_mul_ne_zero (by positivity)
      (C.contMDiff_toFun.mdifferentiableAt (by simp))
      fun h => C.immersion _ (congrArg (fun A => A (1 : ℝ)) h)
  · show (⋃ _ : Fin 1, Set.range fun t => e.symm (C ((2 * π)⁻¹ * t))) = _
    rw [iUnion_const, SimpleClosedCurve.range, ← range_comp]
    exact ((mul_left_surjective₀ (by positivity : (2 * π)⁻¹ ≠ 0)).range_comp (e.symm ∘ C.toFun))

end Canon

namespace Virtual.SurfaceLink

variable {P Q : SurfaceLink} {L M : Canon.LinkInThickenedSurface}

/-- Shadows of a model are the images of the projections of the link. -/
theorem IsModelledBy.shadowImage_eq {e : P.S ≃ₘ^∞⟮P.model, 𝓡 2⟯ L.surface.carrier}
    {h : P.n = L.link.numComponents}
    (hc : ∀ i t, (L.link.curve (Fin.cast h i) t).1 = e (P.link i (2 * π * t)).1) :
    L.link.shadowImage = ⋃ (i : Fin P.n) (t : ℝ), {e (P.link i t).1} := by
  ext y
  simp only [Canon.SurfaceLink.shadowImage, Canon.SurfaceLink.shadow, mem_iUnion, Set.mem_range,
    mem_singleton_iff]
  constructor
  · rintro ⟨j, t, rfl⟩
    exact ⟨Fin.cast h.symm j, 2 * π * t, by rw [← hc]; simp⟩
  · rintro ⟨i, t, rfl⟩
    exact ⟨Fin.cast h i, t / (2 * π), by rw [hc, mul_div_cancel₀ _ (by positivity : (2 * π) ≠ 0)]⟩

/-- A diffeomorphism of product form carries a model of the one link to a model of the other. -/
theorem IsProductIsomorphic.isModelledBy (h : P.IsProductIsomorphic Q) (hQ : Q.IsModelledBy M) :
    P.IsModelledBy M := by
  obtain ⟨f, hn, hf, hfl⟩ := h
  obtain ⟨e, he, h', hc⟩ := hQ
  refine ⟨f.trans e, hf.diffeomorph_trans he, hn.trans h', fun i t => ?_⟩
  obtain ⟨a, b⟩ := hc (Fin.cast hn i) t
  rw [hfl] at a b
  simp only [Fin.cast_cast] at a b
  exact ⟨a, b⟩

/-- A vertical destabilisation of links, read in their models: the surface less a circle off the
link is the new surface less two points, and the link is carried to the new one with its numbering
and parameters. -/
theorem IsVerticalDestabilisation.exists_partialDiffeomorph (h : P.IsVerticalDestabilisation Q)
    (hP : P.IsModelledBy L) (hQ : Q.IsModelledBy M) :
    ∃ (C : Canon.SimpleClosedCurve (𝓡 2) L.surface.carrier) (p q : M.surface.carrier)
      (k : PartialDiffeomorph (𝓡 2) (𝓡 2) L.surface.carrier M.surface.carrier ∞)
      (hn : L.link.numComponents = M.link.numComponents),
      Disjoint C.range L.link.shadowImage ∧ p ≠ q ∧ k.source = C.rangeᶜ ∧ k.target = {p, q}ᶜ ∧
      (∀ x ∈ C.rangeᶜ,
        Canon.PreservesOrientationAt L.surface.orientation M.surface.orientation k x) ∧
      ∀ i t, M.link.curve (Fin.cast hn i) t = (k (L.link.curve i t).1, (L.link.curve i t).2) := by
  obtain ⟨c, g, hn, ⟨hgs, ⟨D₁, D₂, ⟨d₁, hd₁, hi₁, hm₁, rfl⟩, ⟨d₂, hd₂, hi₂, hm₂, rfl⟩, hD, hgt⟩,
    hgo⟩, hmiss, hlink⟩ := h
  obtain ⟨e, he, hnL, hcL⟩ := hP
  obtain ⟨e', he', hnM, hcM⟩ := hQ
  obtain ⟨C, hC⟩ := Canon.exists_simpleClosedCurve_of_knot e c
  let g₀ := e.symm.toPartialDiffeomorph.trans (g.trans e'.toPartialDiffeomorph)
  have hs₀ : g₀.source = C.rangeᶜ := by
    ext y
    rw [hC, Set.image_eq_preimage_of_inverse e.symm_apply_apply e.apply_symm_apply]
    show (y ∈ univ ∧ e.symm y ∈ g.source ∧ g (e.symm y) ∈ univ) ↔ e.symm y ∉ c.carrier
    simp [hgs]
  have ht₀ : g₀.target = (e' ∘ d₁ '' closedBall 0 1 ∪ e' ∘ d₂ '' closedBall 0 1)ᶜ := by
    rw [image_comp, image_comp, ← image_union,
      Set.image_eq_preimage_of_inverse e'.symm_apply_apply e'.apply_symm_apply]
    ext y
    show ((y ∈ univ ∧ e'.symm y ∈ g.target) ∧ g.symm (e'.symm y) ∈ univ) ↔
      e'.symm y ∉ d₁ '' closedBall 0 1 ∪ d₂ '' closedBall 0 1
    simp [hgt]
  have ho₀ : ∀ y ∈ g₀.source, (Manifold.Orientation.ofOther L.surface.orientation).PreservesAt
      (Manifold.Orientation.ofOther M.surface.orientation) g₀ y := fun y hy =>
    Manifold.Orientation.preservesAt_partialTrans _ _ (fun x _ => he.diffeomorph_symm x)
      (fun x hx => Manifold.Orientation.preservesAt_partialTrans _ _ hgo (fun x _ => he' x) hx) hy
  have himm : ∀ (d : EuclideanSpace ℝ (Fin 2) → Q.S),
      ContMDiff (𝓡 2) Q.model ∞ d → (∀ z, Injective (mfderiv (𝓡 2) Q.model d z)) →
      ∀ z, Injective (mfderiv (𝓡 2) (𝓡 2) (e' ∘ d) z) := fun d hd hm z => by
    rw [mfderiv_comp z (e'.contMDiff.mdifferentiableAt (by simp)) (hd.mdifferentiableAt (by simp))]
    exact (e'.mfderivToContinuousLinearEquiv (by simp) (d z)).injective.comp (hm z)
  have hKt : M.link.shadowImage ⊆ g₀.target := by
    rw [ht₀, image_comp, image_comp, ← image_union, IsModelledBy.shadowImage_eq fun i t =>
      (hcM i t).1]
    simp only [iUnion_subset_iff, singleton_subset_iff, mem_compl_iff]
    intro i t hmem
    obtain ⟨y, hy, he''⟩ := hmem
    have h1 := hlink (Fin.cast hn.symm i) t
    simp only [Fin.cast_cast, Fin.cast_refl] at h1
    have h2 : g (P.link (Fin.cast hn.symm i) t).1 ∈ g.target :=
      g.map_source (hgs ▸ hmiss _ t)
    rw [hgt] at h2
    refine h2 ?_
    have h3 : (Q.link i t).1 = g (P.link (Fin.cast hn.symm i) t).1 := congrArg Prod.fst h1
    rw [← h3, ← e'.injective he'']
    exact hy
  rw [ht₀, compl_union, subset_inter_iff, subset_compl_iff_disjoint_right,
    subset_compl_iff_disjoint_right] at hKt
  obtain ⟨q, hqs, hqt, hqK, hqo⟩ := Canon.exists_discsCollapse (e'.contMDiff.comp hd₁)
    (e'.injective.comp hi₁) (himm d₁ hd₁ hm₁) (e'.contMDiff.comp hd₂) (e'.injective.comp hi₂)
    (himm d₂ hd₂ hm₂) (by
      rw [image_comp, image_comp]
      exact disjoint_image_of_injective e'.injective hD)
    (M.link.isCompact_shadowImage.isClosed) hKt.1 hKt.2
  let k := g₀.trans q
  have hks : k.source = C.rangeᶜ := by
    show g₀.source ∩ g₀ ⁻¹' q.source = _
    rw [hqs, ← ht₀]
    exact (inter_eq_left.2 fun x hx => g₀.map_source hx).trans hs₀
  have hkt : k.target = {e' (d₁ 0), e' (d₂ 0)}ᶜ := by
    show q.target ∩ q.symm ⁻¹' g₀.target = _
    rw [ht₀, ← hqs]
    exact (inter_eq_left.2 fun x hx => q.map_target hx).trans hqt
  refine ⟨C, e' (d₁ 0), e' (d₂ 0), k, (hnL.symm.trans hn).trans hnM, ?_, ?_, hks, hkt,
    fun x hx => ?_, fun i t => ?_⟩
  · rw [hC, IsModelledBy.shadowImage_eq fun i t => (hcL i t).1]
    simp only [disjoint_iUnion_right, disjoint_singleton_right]
    rintro i t ⟨y, hy, hye⟩
    exact hmiss i t (e.injective hye ▸ hy)
  · exact fun h => disjoint_left.1 hD ⟨0, by simp, rfl⟩ ⟨0, by simp, (e'.injective h).symm⟩
  · exact Manifold.Orientation.preservesAt_ofOther_iff.1
      (Manifold.Orientation.preservesAt_partialTrans g₀ q ho₀
        (fun y hy => Manifold.Orientation.preservesAt_ofOther_iff.2 (hqo y hy))
        (hks.symm ▸ hx : x ∈ k.source))
  · obtain ⟨a, b⟩ := hcL (Fin.cast hnL.symm i) t
    obtain ⟨a', b'⟩ := hcM (Fin.cast hn (Fin.cast hnL.symm i)) t
    rw [hlink] at a' b'
    simp only [Fin.cast_cast, Fin.cast_refl, id_eq] at a b a' b'
    refine Prod.ext ?_ (Subtype.ext ?_)
    · show (M.link.curve _ t).1 = q (e' (g (e.symm (L.link.curve i t).1)))
      rw [a, e.symm_apply_apply, hqK]
      · exact a'
      · exact mem_iUnion.2 ⟨_, mem_range.2 ⟨t, a'⟩⟩
    · exact b'.trans b.symm

/-- A vertical destabilisation of links is a destabilisation of their models. -/
theorem IsVerticalDestabilisation.isDestabilisation_models (h : P.IsVerticalDestabilisation Q)
    (hP : P.IsModelledBy L) (hQ : Q.IsModelledBy M) : L.IsDestabilisation M := by
  obtain ⟨C, p, q, k, hn, hmiss, hpq, hs, ht, ho, hM⟩ := h.exists_partialDiffeomorph hP hQ
  exact ⟨C, p, q, k, k.symm, hmiss, hpq, hs ▸ k.contMDiffOn_toFun, ht ▸ k.contMDiffOn_invFun,
    fun x hx => ht ▸ k.map_source (hs.symm ▸ hx), fun x hx => hs ▸ k.map_target (ht.symm ▸ hx),
    fun x hx => k.left_inv (hs.symm ▸ hx), fun x hx => k.right_inv (ht.symm ▸ hx), ho,
    ⟨finCongr hn, fun _ => Canon.CircleReparam.id, hM⟩⟩

/-- A link isomorphic, in the other part of the library, to a model is the model of a link with the same
surface that is isotopic to it. -/
theorem IsModelledBy.exists_of_isIsomorphic (hP : P.IsModelledBy L) (h : L.IsIsomorphic M) :
    ∃ (M₀ : Canon.SurfaceLink M.surface) (hM₀ : M.link.IsIsotopic M₀),
      P.IsModelledBy (M.replaceLink M₀ hM₀) := by
  obtain ⟨e, he, hn, hc⟩ := hP
  obtain ⟨f, M₁, hf, ⟨σ, r, hM₁⟩, hiso⟩ := h
  let M₀ : Canon.SurfaceLink M.surface := ⟨_, _, L.link.isFamily.map_diffeomorph f⟩
  have h01 : M₀.IsIsotopic M₁ := ⟨σ, r, fun i p => M₀.curve i p.2,
    fun i => (M₀.isFamily.smooth i).comp contDiff_snd.contMDiff, fun _ => M₀.isFamily,
    fun _ _ => rfl, fun i t => (hM₁ i t).symm⟩
  refine ⟨M₀, (h01.trans hiso).symm, e.trans f,
    he.diffeomorph_trans ((Manifold.Orientation.preserves_ofOther_iff _ _ _).2 hf), hn,
    fun i t => ?_⟩
  exact ⟨congrArg f (hc i t).1, (hc i t).2⟩

/-- A destabilisation of a model is a vertical destabilisation of the link, up to isomorphism of
the model of the result. -/
theorem exists_isVerticalDestabilisation_of_models (hP : P.IsModelledBy L)
    (h : L.IsDestabilisation M) : ∃ (Q : SurfaceLink) (M' : Canon.LinkInThickenedSurface),
      P.IsVerticalDestabilisation Q ∧ Q.IsModelledBy M' ∧ M'.IsIsomorphic M := by
  obtain ⟨e, he, hn, hc⟩ := hP
  obtain ⟨C, p, q, f, f', hmiss, hpq, hf, hf', hfm, hfm', hl, hr, hfo, σ, r, hM⟩ := h
  let k : PartialDiffeomorph (𝓡 2) (𝓡 2) L.surface.carrier M.surface.carrier ∞ :=
    { toFun := f
      invFun := f'
      source := C.rangeᶜ
      target := {p, q}ᶜ
      map_source' := hfm
      map_target' := hfm'
      left_inv' := hl
      right_inv' := hr
      open_source := C.isCompact_range.isClosed.isOpen_compl
      open_target := (Set.toFinite _).isClosed.isOpen_compl
      contMDiffOn_toFun := hf
      contMDiffOn_invFun := hf' }
  have hLU : L.link.shadowImage ⊆ C.rangeᶜ := subset_compl_iff_disjoint_left.2 hmiss
  have hshadow : ∀ i t, (L.link.curve i t).1 ∈ C.rangeᶜ := fun i t =>
    hLU (mem_iUnion.2 ⟨i, t, rfl⟩)
  -- the image of the link with numbering and parameters kept
  let N : Canon.SurfaceLink M.surface := L.link.mapOn C.isCompact_range.isClosed.isOpen_compl hLU hf
    k.toPartialEquiv.injOn fun x hx => (hfo x hx).bijective.1
  have hNM : N.IsIsotopic M.link := ⟨σ, r, fun i z => N.curve i z.2,
    fun i => (N.isFamily.smooth i).comp contDiff_snd.contMDiff, fun _ => N.isFamily,
    fun _ _ => rfl, fun i t => (hM i t).symm⟩
  let M' := M.replaceLink N hNM.symm
  have hK : IsClosed N.shadowImage := N.isCompact_shadowImage.isClosed
  have hKt : N.shadowImage ⊆ {p, q}ᶜ :=
    iUnion_subset fun i => by rintro _ ⟨t, rfl⟩; exact hfm (hshadow i t)
  obtain ⟨d₁, d₂, ⟨hd₁, hi₁, hm₁⟩, ⟨hd₂, hi₂, hm₂⟩, hd₁0, hd₂0, hD, hK₁, hK₂⟩ :=
    Canon.exists_discs hpq hK (fun h => hKt h (.inl rfl)) (fun h => hKt h (.inr rfl))
  obtain ⟨w, hws, hwt, hwK, hwo⟩ :=
    Canon.exists_discsCollapse hd₁ hi₁ hm₁ hd₂ hi₂ hm₂ hD hK hK₁ hK₂
  rw [hd₁0, hd₂0] at hwt
  obtain ⟨Q, (e' : Q.S ≃ₘ^∞⟮Q.model, 𝓡 2⟯ M.surface.carrier), he', hn', hc'⟩ := exists_models M'
  obtain ⟨c, hcC⟩ := Canon.exists_knot_of_simpleClosedCurve e C
  have heM : (Manifold.Orientation.ofOther M.surface.orientation).Preserves Q.orientation e'.symm :=
    he'.diffeomorph_symm
  let g₁ := k.trans w.symm
  let g := e.toPartialDiffeomorph.trans (g₁.trans e'.symm.toPartialDiffeomorph)
  have h₁s : g₁.source = C.rangeᶜ := by
    show k.source ∩ k ⁻¹' w.target = _
    rw [hwt]
    exact inter_eq_left.2 fun x hx => hfm hx
  have h₁t : g₁.target = (d₁ '' closedBall 0 1 ∪ d₂ '' closedBall 0 1)ᶜ := by
    show w.source ∩ w ⁻¹' k.target = _
    rw [hws]
    refine inter_eq_left.2 fun x hx => ?_
    show w x ∈ ({p, q} : Set _)ᶜ
    rw [← hwt]
    exact w.map_source (hws.symm ▸ hx)
  have hgs : g.source = c.carrierᶜ := by
    ext y
    rw [hcC, mem_compl_iff, Set.image_eq_preimage_of_inverse e.apply_symm_apply e.symm_apply_apply]
    show (y ∈ univ ∧ e y ∈ g₁.source ∧ g₁ (e y) ∈ univ) ↔ e y ∉ C.range
    simp [h₁s]
  have hgt : g.target = (e'.symm ∘ d₁ '' closedBall 0 1 ∪ e'.symm ∘ d₂ '' closedBall 0 1)ᶜ := by
    rw [image_comp, image_comp, ← image_union,
      Set.image_eq_preimage_of_inverse e'.apply_symm_apply e'.symm_apply_apply]
    ext y
    show ((y ∈ univ ∧ e' y ∈ g₁.target) ∧ g₁.symm (e' y) ∈ univ) ↔
      e' y ∉ d₁ '' closedBall 0 1 ∪ d₂ '' closedBall 0 1
    simp [h₁t]
  have hdisc : ∀ d : EuclideanSpace ℝ (Fin 2) → M.surface.carrier,
      ContMDiff (𝓡 2) (𝓡 2) ∞ d → Injective d →
      (∀ z, Injective (mfderiv (𝓡 2) (𝓡 2) d z)) →
      IsSmoothDisc Q.model (e'.symm ∘ d '' closedBall 0 1) := fun d hd hi hm =>
    ⟨e'.symm ∘ d, e'.symm.contMDiff.comp hd, e'.symm.injective.comp hi, fun z => by
      rw [mfderiv_comp z (e'.symm.contMDiff.mdifferentiableAt (by simp))
        (hd.mdifferentiableAt (by simp))]
      exact (e'.symm.mfderivToContinuousLinearEquiv (by simp) (d z)).injective.comp (hm z), rfl⟩
  have hgo : ∀ x ∈ g.source, P.orientation.PreservesAt Q.orientation g x := fun x hx =>
    Manifold.Orientation.preservesAt_partialTrans _ _ (fun y _ => he y) (fun y hy =>
      Manifold.Orientation.preservesAt_partialTrans
        (o' := Manifold.Orientation.ofOther M.surface.orientation) _ _ (fun y hy =>
        Manifold.Orientation.preservesAt_partialTrans k w.symm
          (fun y hy => Manifold.Orientation.preservesAt_ofOther_iff.2 (hfo y hy))
          (fun y hy => Manifold.Orientation.preservesAt_ofOther_iff.2
            (Canon.preservesOrientationAt_symm w hwo hy)) hy)
        (fun y _ => heM y) hy) hx
  have hmissP : ∀ i t, (P.link i t).1 ∉ c.carrier := by
    intro i t hmem
    obtain ⟨y, hy, hye⟩ := hcC ▸ hmem
    have h1 := (hc i (t / (2 * π))).1
    rw [mul_div_cancel₀ _ (by positivity : (2 * π) ≠ 0), ← hye, e.apply_symm_apply] at h1
    exact hshadow (Fin.cast hn i) (t / (2 * π)) (h1 ▸ hy)
  refine ⟨Q, M', ⟨c, g, hn.trans hn'.symm, ⟨hgs, ⟨_, _, hdisc d₁ hd₁ hi₁ hm₁,
      hdisc d₂ hd₂ hi₂ hm₂, ?_, hgt⟩, hgo⟩, hmissP, fun i t => ?_⟩,
    ⟨e', he', hn', hc'⟩, ?_⟩
  · rw [image_comp, image_comp]
    exact disjoint_image_of_injective e'.symm.injective hD
  · obtain ⟨a, b⟩ := hc i (t / (2 * π))
    obtain ⟨a', b'⟩ := hc' (Fin.cast (hn.trans hn'.symm) i) (t / (2 * π))
    rw [mul_div_cancel₀ _ (by positivity : (2 * π) ≠ 0)] at a b a' b'
    simp only [Fin.cast_cast] at a' b'
    refine Prod.ext ?_ (Subtype.ext (b'.symm.trans b))
    show _ = e'.symm (w.symm (f (e (P.link i t).1)))
    have hN : f (e (P.link i t).1) = (N.curve (Fin.cast hn i) (t / (2 * π))).1 := congrArg f a.symm
    have hwf : w.symm (f (e (P.link i t).1)) = f (e (P.link i t).1) := by
      have hfix := hwK _ (show f (e (P.link i t).1) ∈ N.shadowImage from
        mem_iUnion.2 ⟨_, mem_range.2 ⟨_, hN.symm⟩⟩)
      conv_lhs => rw [← hfix]
      refine w.left_inv ?_
      rw [hws, hN]
      exact fun h => h.elim (disjoint_left.1 hK₁ (mem_iUnion.2 ⟨_, mem_range.2 ⟨_, rfl⟩⟩))
        (disjoint_left.1 hK₂ (mem_iUnion.2 ⟨_, mem_range.2 ⟨_, rfl⟩⟩))
    rw [hwf, hN]
    exact (e'.symm_apply_apply _).symm.trans (congrArg e'.symm a'.symm)
  · exact (M.isIsomorphic_replaceLink hNM.symm).symm

end Virtual.SurfaceLink

end
