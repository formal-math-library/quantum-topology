/-
Moduli spaces of holomorphic discs whose orbits under translation are isolated.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.ModuliQuotient

/-!
# Moduli spaces with isolated orbits

When no disc of a class is constant and the unparametrised discs are isolated, each orbit of the
translations is a line that is open in the moduli space.  So the moduli space is the product of the
space of unparametrised discs with the line, and is determined by the former, with its translations.

## Main results

* `ComplementaryLemmas.ModuliSplitting.discreteTopology_of_charts`: the unparametrised discs are isolated
  when the moduli space has charts in the line.
* `ComplementaryLemmas.ModuliSplitting.exists_homeomorph_prod`: the product.
* `ComplementaryLemmas.ModuliSplitting.exists_homeomorph_of_unparametrized`: a homeomorphism of the spaces
  of unparametrised discs lifts to one of the moduli spaces that commutes with the translations.
-/

open Metric Set Topology
open scoped Manifold ContDiff

open HeegaardFloer (WhitneyClass moduliSpace)
open FloerAnalysis

namespace ComplementaryLemmas.ModuliSplitting

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] {J : ℝ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p}
  {Tα Tβ : Set X} {x y : X} {φ : WhitneyClass Tα Tβ x y}

/-- The translates of a disc of a moduli space, in the moduli space. -/
noncomputable def shift (u : moduliSpace I J Tα Tβ x y φ) (t : ℝ) : moduliSpace I J Tα Tβ x y φ :=
  ⟨translate t u.1, translate_mem_moduliSpace u.2 t⟩

/-- The translates of a translate. -/
theorem shift_shift (u : moduliSpace I J Tα Tβ x y φ) (t r : ℝ) :
    shift (shift u t) r = shift u (t + r) := by
  refine Subtype.ext ?_
  show translate r (translate t u.1) = translate (t + r) u.1
  rw [translate_eq_comp_diskShift, translate_eq_comp_diskShift, translate_eq_comp_diskShift,
    ContinuousMap.comp_assoc, diskShift_add]

/-- The translates of a disc have its orbit. -/
theorem mk_shift (u : moduliSpace I J Tα Tβ x y φ) (t : ℝ) :
    UnparametrizedModuliSpace.mk I J Tα Tβ x y φ (shift u t) =
      UnparametrizedModuliSpace.mk I J Tα Tβ x y φ u :=
  ((GLUB.mk_eq_mk_iff u _).2 (GLUB.isTranslate_translate t u.1)).symm

variable [T2Space X]

/-- The translates of a non-constant disc form a closed line. -/
theorem isClosedEmbedding_shift (hne : ∀ u ∈ moduliSpace I J Tα Tβ x y φ, ∃ z z', u z ≠ u z')
    (u : moduliSpace I J Tα Tβ x y φ) : IsClosedEmbedding (shift u) := by
  have hp := isProperMap_translate hne fun τ u hu => translate_mem_moduliSpace hu τ
  have hl : IsClosedEmbedding fun t : ℝ => (t, u) :=
    .of_continuous_injective_isClosedMap (by fun_prop) (fun t r h => congrArg Prod.fst h)
      fun C hC => by
        rw [← prod_singleton]
        exact hC.prod isClosed_singleton
  have hpl := hp.comp hl.isProperMap
  have hc : Continuous (shift u) := continuous_fst.comp hpl.continuous
  refine .of_continuous_injective_isClosedMap hc (fun t r h => ?_)
    (isProperMap_of_comp_of_inj hc (g := fun v => (v, u)) (by fun_prop) hpl
      fun v w h => congrArg Prod.fst h).isClosedMap
  have h0 : shift (shift u t) (r - t) = shift u t := by rw [shift_shift, add_sub_cancel, h]
  linarith [translate_free (hne _ (shift u t).2) (congrArg Subtype.val h0)]

/-- A space with a chart in the line at a point of an injective path is covered by the path near the
point. -/
theorem range_mem_nhds {M : Type*} [TopologicalSpace M] {γ : ℝ → M} (hγ : Continuous γ)
    (hinj : Function.Injective γ) {t : ℝ} (e : OpenPartialHomeomorph M ℝ) (ht : γ t ∈ e.source) :
    range γ ∈ 𝓝 (γ t) := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hγ.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds ht))
  rw [Real.closedBall_eq_Icc] at hsub
  have hle : t - δ ≤ t + δ := by linarith
  have hl : t - δ ∈ Icc (t - δ) (t + δ) := left_mem_Icc.2 hle
  have hr : t + δ ∈ Icc (t - δ) (t + δ) := right_mem_Icc.2 hle
  have hm : t ∈ Icc (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
  have hc : ContinuousOn (e ∘ γ) (Icc (t - δ) (t + δ)) :=
    e.continuousOn.comp hγ.continuousOn hsub
  have key : (e ∘ γ) '' Icc (t - δ) (t + δ) ∈ 𝓝 (e (γ t)) := by
    rcases hc.strictMonoOn_of_injOn_Icc' hle (e.injOn.comp hinj.injOn hsub) with h | h
    · exact Filter.mem_of_superset (Icc_mem_nhds (h hl hm (by linarith)) (h hm hr (by linarith)))
        (intermediate_value_Icc hle hc)
    · exact Filter.mem_of_superset (Icc_mem_nhds (h hm hr (by linarith)) (h hl hm (by linarith)))
        (intermediate_value_Icc' hle hc)
  filter_upwards [(e.continuousAt ht).preimage_mem_nhds key, e.open_source.mem_nhds ht]
    with v ⟨r, hr, hv⟩ hvs
  exact ⟨r, e.injOn (hsub hr) hvs hv⟩

/-- The unparametrised discs are isolated when no disc is constant and the moduli space has charts
in the line. -/
theorem discreteTopology_of_charts (hne : ∀ u ∈ moduliSpace I J Tα Tβ x y φ, ∃ z z', u z ≠ u z')
    (hchart : ∀ u : moduliSpace I J Tα Tβ x y φ,
      ∃ e : OpenPartialHomeomorph (moduliSpace I J Tα Tβ x y φ) ℝ, u ∈ e.source) :
    DiscreteTopology (UnparametrizedModuliSpace I J Tα Tβ x y φ) := by
  refine discreteTopology_iff_isOpen_singleton.2 fun O =>
    GLUB.isOpenQuotientMap_mk.isQuotientMap.isOpen_preimage.1 (isOpen_iff_mem_nhds.2 fun u hu => ?_)
  have h0 : shift u 0 = u := Subtype.ext (by
    show translate 0 u.1 = u.1
    rw [translate_eq_comp_diskShift, diskShift_zero, ContinuousMap.comp_id])
  obtain ⟨e, he⟩ := hchart u
  have hs := isClosedEmbedding_shift hne u
  have hr := range_mem_nhds hs.continuous hs.injective (t := 0) e (h0.symm ▸ he)
  rw [h0] at hr
  exact Filter.mem_of_superset hr (range_subset_iff.2 fun t => (mk_shift u t).trans hu)

/-- **The moduli space is the product** of the space of unparametrised discs, when that is discrete,
and the line, on which the translations act by addition. -/
theorem exists_homeomorph_prod (hne : ∀ u ∈ moduliSpace I J Tα Tβ x y φ, ∃ z z', u z ≠ u z')
    [DiscreteTopology (UnparametrizedModuliSpace I J Tα Tβ x y φ)] :
    ∃ e : UnparametrizedModuliSpace I J Tα Tβ x y φ × ℝ ≃ₜ moduliSpace I J Tα Tβ x y φ,
      ∀ O t, UnparametrizedModuliSpace.mk I J Tα Tβ x y φ (e (O, t)) = O ∧
        ∀ r, e (O, t + r) = shift (e (O, t)) r := by
  choose σ hσ using GLUB.isOpenQuotientMap_mk (φ := φ) (I := I) (J := J)|>.surjective
  have hmk : ∀ O t, UnparametrizedModuliSpace.mk I J Tα Tβ x y φ (shift (σ O) t) = O :=
    fun O t => (mk_shift _ _).trans (hσ O)
  let f : UnparametrizedModuliSpace I J Tα Tβ x y φ × ℝ → moduliSpace I J Tα Tβ x y φ :=
    fun p => shift (σ p.1) p.2
  have hinj : Function.Injective f := by
    rintro ⟨O, t⟩ ⟨O', t'⟩ h
    obtain rfl : O = O' := by rw [← hmk O t, ← hmk O' t']; exact congrArg _ h
    exact congrArg (Prod.mk O) ((isClosedEmbedding_shift hne (σ O)).injective h)
  have hsurj : Function.Surjective f := fun u => by
    obtain ⟨t, ht⟩ := GLUB.exists_translate_eq_of_mk_eq
      (hσ (UnparametrizedModuliSpace.mk I J Tα Tβ x y φ u))
    exact ⟨(_, t), Subtype.ext ht⟩
  have hcont : Continuous f := continuous_prod_of_discrete_left.2 fun O =>
    (isClosedEmbedding_shift hne (σ O)).continuous
  have hopen : IsOpenMap f := fun U hU => by
    have himg : f '' U = ⋃ O, shift (σ O) '' (Prod.mk O ⁻¹' U) := by
      ext u
      simp only [mem_image, Prod.exists, mem_iUnion, mem_preimage, f]
    rw [himg]
    refine isOpen_iUnion fun O => ?_
    have hrange : range (shift (σ O)) = UnparametrizedModuliSpace.mk I J Tα Tβ x y φ ⁻¹' {O} := by
      ext u
      refine ⟨fun ⟨t, ht⟩ => ht ▸ hmk O t, fun hu => ?_⟩
      obtain ⟨t, ht⟩ := GLUB.exists_translate_eq_of_mk_eq ((hσ O).trans hu.symm)
      exact ⟨t, Subtype.ext ht⟩
    have ho : IsOpenEmbedding (shift (σ O)) := ⟨(isClosedEmbedding_shift hne (σ O)).isEmbedding,
      hrange ▸ (isOpen_discrete {O}).preimage GLUB.isOpenQuotientMap_mk.continuous⟩
    exact ho.isOpenMap _ (hU.preimage (by fun_prop))
  exact ⟨(Equiv.ofBijective f ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen hcont hopen,
    fun O t => ⟨hmk O t, fun r => (shift_shift _ _ _).symm⟩⟩

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {X' : Type*} [TopologicalSpace X'] [ChartedSpace H' X']
  [IsManifold I' ∞ X'] [T2Space X'] {J' : ℝ → ∀ p : X', TangentSpace I' p →L[ℝ] TangentSpace I' p}
  {Tα' Tβ' : Set X'} {x' y' : X'} {φ' : WhitneyClass Tα' Tβ' x' y'}

/-- **Moduli spaces with homeomorphic discrete spaces of unparametrised discs** are homeomorphic, by
a map that commutes with the translations. -/
theorem exists_homeomorph_of_unparametrized
    (hne : ∀ u ∈ moduliSpace I J Tα Tβ x y φ, ∃ z z', u z ≠ u z')
    (hne' : ∀ u ∈ moduliSpace I' J' Tα' Tβ' x' y' φ', ∃ z z', u z ≠ u z')
    [DiscreteTopology (UnparametrizedModuliSpace I J Tα Tβ x y φ)]
    (h : UnparametrizedModuliSpace I J Tα Tβ x y φ ≃ₜ
      UnparametrizedModuliSpace I' J' Tα' Tβ' x' y' φ') :
    ∃ e : moduliSpace I J Tα Tβ x y φ ≃ₜ moduliSpace I' J' Tα' Tβ' x' y' φ',
      ∀ u, UnparametrizedModuliSpace.mk I' J' Tα' Tβ' x' y' φ' (e u) =
          h (UnparametrizedModuliSpace.mk I J Tα Tβ x y φ u) ∧
        ∀ t, e (shift u t) = shift (e u) t := by
  have : DiscreteTopology (UnparametrizedModuliSpace I' J' Tα' Tβ' x' y' φ') :=
    h.symm.isEmbedding.discreteTopology
  obtain ⟨a, ha⟩ := exists_homeomorph_prod hne
  obtain ⟨b, hb⟩ := exists_homeomorph_prod hne'
  refine ⟨a.symm.trans ((h.prodCongr (Homeomorph.refl ℝ)).trans b), fun u => ?_⟩
  obtain ⟨⟨O, t⟩, rfl⟩ := a.surjective u
  refine ⟨?_, fun r => ?_⟩
  · rw [(ha O t).1]
    simp [(hb _ t).1]
  · rw [← (ha O t).2 r]
    simp [(hb _ t).2 r]

end ComplementaryLemmas.ModuliSplitting
