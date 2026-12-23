/-
A complete hyperbolic 3-manifold of finite volume that is not compact.
-/
import Canon.Agreement.Mostow.ManifoldLinks
import Canon.Lemmas.Hyperbolic.CompleteQuotientStructure
import Canon.Lemmas.Hyperbolic.HalfSpaceModelLow
import Canon.Lemmas.Hyperbolic.PicardCusps
import Canon.Lemmas.Hyperbolic.PicardVolume
import Canon.Lemmas.Hyperbolic.QuotientManifoldCovering

/-!
# A cusped hyperbolic 3-manifold of finite volume

If a set of finite volume meets every fibre of an isometric covering by hyperbolic space, the
structure on the base has finite volume: disjoint measurable pieces of the set lie in domains of
local inverses of the covering. The quotient of hyperbolic 3-space by the congruence subgroup of
level `2 + i` of the Picard group is therefore complete of finite volume. It is not compact, as
the orbit of a point high up in the cusp at infinity meets no ball of given radius.

## Main results

* `RefAgreement.Mostow.hasFiniteTotalVolume_ofCovering`: the criterion for finite volume.
* `RefAgreement.Mostow.exists_isCompleteOfFiniteTotalVolume_not_compactSpace`: the example.
-/

open Set Topology MeasureTheory Metric
open scoped ENNReal

noncomputable section

namespace RefAgreement.Mostow

open Hyperbolic

/-- The base of an isometric covering has finite volume when a set of finite volume meets every
fibre. -/
theorem hasFiniteTotalVolume_ofCovering {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] {q : Space (n + 1) → M} (hq : IsIsometricCovering q)
    {C : Set (Space (n + 1))} (hC : ∀ a, ∃ b ∈ C, q b = q a)
    (hfin : (volume.withDensity fun z : EuclideanSpace ℝ (Fin (n + 1)) =>
      ENNReal.ofReal ((z (Fin.last n)) ^ (n + 1))⁻¹) (Space.coord '' C) < ⊤) :
    HasFiniteTotalVolume (ManifoldStructure.ofCovering hq) := by
  have hemb : IsOpenEmbedding (Space.coord (n := n)) := HalfSpaceModel.isOpenEmbedding_val
  have : SecondCountableTopology (Space (n + 1)) := hemb.isEmbedding.secondCountableTopology
  choose e he heq using hq.isCoveringMap.isLocalHomeomorph
  obtain ⟨s, hsc, hs⟩ := TopologicalSpace.countable_cover_nhds (f := fun a => (e a).source)
    fun a => (e a).open_source.mem_nhds (he a)
  have hne : s.Nonempty := by
    obtain ⟨x⟩ : Nonempty (Space (n + 1)) := inferInstance
    obtain ⟨a, ha, -⟩ := mem_iUnion₂.1 (hs.symm ▸ mem_univ x : x ∈ ⋃ a ∈ s, (e a).source)
    exact ⟨a, ha⟩
  obtain ⟨a, rfl⟩ := hsc.exists_eq_range hne
  let W : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1))) := fun k => Space.coord '' (e (a k)).source
  let D : ℕ → Set (Space (n + 1)) := fun k => C ∩ Space.coord ⁻¹' disjointed W k
  have hW : ∀ k, MeasurableSet (disjointed W k) :=
    MeasurableSet.disjointed fun k => (hemb.isOpenMap _ (e (a k)).open_source).measurableSet
  have hD : ∀ k, D k ⊆ (e (a k)).source := fun k x hx => by
    obtain ⟨y, hy, hyx⟩ := disjointed_subset W k hx.2
    exact hemb.injective hyx ▸ hy
  have himg : ∀ k, (e (a k)).symm '' (q '' D k) = D k := fun k => by
    rw [image_image]
    refine (image_congr fun x hx => ?_).trans (image_id _)
    rw [congrFun (heq (a k)) x]
    exact (e (a k)).left_inv (hD k hx)
  let F : ℕ → OpenPartialHomeomorph M (Space (n + 1)) × Set M :=
    fun k => ((e (a k)).symm, q '' D k)
  refine ⟨range F, countable_range F, ?_, ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    refine ⟨ManifoldStructure.mem_atlas_ofCovering hq fun y hy => ?_, ?_⟩
    · exact (congrFun (heq (a k)) _).trans ((e (a k)).right_inv hy)
    · rintro _ ⟨x, hx, rfl⟩
      rw [congrFun (heq (a k)) x]
      exact (e (a k)).map_source (hD k hx)
  · refine eq_univ_of_forall fun y => ?_
    obtain ⟨x, rfl⟩ := hq.surjective y
    obtain ⟨b, hb, hbx⟩ := hC x
    obtain ⟨c, hc, hbc⟩ := mem_iUnion₂.1 (hs.symm ▸ mem_univ b :
      b ∈ ⋃ c ∈ range a, (e c).source)
    obtain ⟨k, rfl⟩ := hc
    have hbW : Space.coord b ∈ ⋃ k, disjointed W k := by
      rw [iUnion_disjointed]
      exact mem_iUnion.2 ⟨k, mem_image_of_mem _ hbc⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hbW
    exact mem_iUnion₂.2 ⟨F j, mem_range_self j, hbx ▸ mem_image_of_mem q ⟨hb, hj⟩⟩
  · set μ : Measure (EuclideanSpace ℝ (Fin (n + 1))) := volume.withDensity fun z =>
      ENNReal.ofReal ((z (Fin.last n)) ^ (n + 1))⁻¹
    let g : OpenPartialHomeomorph M (Space (n + 1)) × Set M → ℝ≥0∞ := fun p =>
      μ (Space.coord '' (p.1 '' p.2))
    refine lt_of_le_of_lt ?_ hfin
    calc ∑' p : range F, g p = ∑' p : range F, g (F (rangeSplitting F p)) :=
          tsum_congr fun p => by rw [apply_rangeSplitting F p]
      _ ≤ ∑' k, g (F k) :=
          ENNReal.tsum_comp_le_tsum_of_injective (rangeSplitting_injective F) _
      _ = ∑' k, μ.restrict (Space.coord '' C) (disjointed W k) := tsum_congr fun k => by
          rw [Measure.restrict_apply (hW k), inter_comm, ← image_inter_preimage]
          exact congrArg (fun t => μ (Space.coord '' t)) (himg k)
      _ = μ.restrict (Space.coord '' C) (⋃ k, disjointed W k) :=
          (measure_iUnion (disjoint_disjointed W) hW).symm
      _ ≤ μ.restrict (Space.coord '' C) univ := measure_mono (subset_univ _)
      _ = μ (Space.coord '' C) := Measure.restrict_apply_univ _

/-- The coordinates of the upper half-space model of dimension 3, read in `ℂ × ℝ`, preserve the
hyperbolic volume. -/
theorem withDensity_coord_image_upperHalfSpaceIsometryEquiv (s : Set Hyperbolic.UpperHalfSpace) :
    (volume.withDensity fun z : EuclideanSpace ℝ (Fin 3) =>
      ENNReal.ofReal ((z (Fin.last 2)) ^ 3)⁻¹)
        (Space.coord '' (upperHalfSpaceIsometryEquiv '' s : Set (Space (2 + 1)))) =
      volume s := by
  let ψ : EuclideanSpace ℝ (Fin 3) ≃ᵐ ℂ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) (Fin.last 2)).trans
        (MeasurableEquiv.prodComm.trans
          (Complex.measurableEquivPi.symm.prodCongr (MeasurableEquiv.refl ℝ))))
  have hψ : MeasurePreserving ψ volume volume := by
    refine (PiLp.volume_preserving_ofLp (Fin 3)).trans ?_
    refine (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) (Fin.last 2)).trans ?_
    refine MeasurePreserving.trans (μb := volume) ?_ ?_
    · exact Measure.measurePreserving_swap
    · exact (Complex.volume_preserving_equiv_pi.symm _).prod (MeasurePreserving.id _)
  have hψv : ∀ v, ψ v = (⟨v 0, v 1⟩, v 2) := fun v => by
    refine Prod.ext (Complex.ext ?_ ?_) ?_ <;>
      simp [ψ, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.prodComm,
        MeasurableEquiv.prodCongr, Fin.removeNth]
    rfl
  have himg : Space.coord '' (upperHalfSpaceIsometryEquiv '' s : Set (Space (2 + 1))) =
      ψ ⁻¹' (Hyperbolic.UpperHalfSpace.coords '' s) := by
    ext v
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      refine ⟨p, hp, ?_⟩
      rw [hψv]
      rfl
    · rintro ⟨p, hp, hpv⟩
      refine ⟨upperHalfSpaceIsometryEquiv p, mem_image_of_mem _ hp, ψ.injective ?_⟩
      rw [← hpv, hψv]
      rfl
  rw [himg, Hyperbolic.UpperHalfSpace.volume_eq_withDensity, withDensity_apply',
    withDensity_apply', ← hψ.setLIntegral_comp_preimage_emb ψ.measurableEmbedding
      (fun q : ℂ × ℝ => ENNReal.ofReal (1 / q.2 ^ 3))]
  refine lintegral_congr fun v => ?_
  rw [hψv, one_div]
  rfl

/-- High up in the cusp at infinity lie points whose orbits under the congruence subgroup of
level `2 + i` of the Picard group miss a given ball. -/
theorem exists_forall_mem_isomGamma_notMem_ball (r : ℝ) :
    ∃ p : Hyperbolic.UpperHalfSpace, ∀ g ∈ Picard.isomGamma,
      g p ∉ ball Hyperbolic.UpperHalfSpace.basePoint r := by
  set T : ℝ := Real.exp r + 1 with hT
  have hT0 : 0 < T := by positivity
  refine ⟨Hyperbolic.UpperHalfSpace.mk 0 T hT0, ?_⟩
  rintro g ⟨γ, -, rfl⟩ hmem
  rw [mem_ball, MonoidHom.comp_apply, moebius_apply] at hmem
  set p := Hyperbolic.UpperHalfSpace.mk 0 T hT0
  have hb : Hyperbolic.UpperHalfSpace.basePoint.t = 1 := rfl
  have h1 := Hyperbolic.UpperHalfSpace.t_le_mul_exp_dist (Picard.toSL γ • p)
    Hyperbolic.UpperHalfSpace.basePoint
  have h2 := Hyperbolic.UpperHalfSpace.t_le_mul_exp_dist Hyperbolic.UpperHalfSpace.basePoint
    (Picard.toSL γ • p)
  rw [dist_comm] at h2
  have hlt := Real.exp_lt_exp.2 hmem
  rw [hb] at h1 h2
  have htpos := (Picard.toSL γ • p).t_pos
  by_cases hc : γ 1 0 = 0
  · have ht : (Picard.toSL γ • p).t = T := Picard.toSL_smul_t_eq hc p
    rw [ht] at h1
    linarith
  · have ht : (Picard.toSL γ • p).t =
        T / Hyperbolic.UpperHalfSpace.denom (Picard.toSL γ) p :=
      Hyperbolic.UpperHalfSpace.smul_t _ _
    have hd : T ^ 2 ≤ Hyperbolic.UpperHalfSpace.denom (Picard.toSL γ) p := by
      rw [Picard.denom_toSL]
      have h3 := Picard.one_le_normSq_of_ne_zero hc
      have h4 := Complex.normSq_nonneg
        (((γ 1 0 : GaussianInt) : ℂ) * p.z + (γ 1 1 : GaussianInt))
      have h5 : p.t = T := rfl
      simp only [Picard.rowForm, h5]
      nlinarith [sq_nonneg T]
    have h6 : (Picard.toSL γ • p).t * T ≤ 1 := by
      rw [ht, div_mul_eq_mul_div, div_le_one (lt_of_lt_of_le (by positivity) hd)]
      linarith [hd, sq T]
    have h7 : 1 ≤ (Picard.toSL γ • p).t * Real.exp r :=
      h2.trans (mul_le_mul_of_nonneg_left hlt.le htpos.le)
    nlinarith

/-- Some connected hyperbolic 3-manifold is complete of finite volume without being compact. -/
theorem exists_isCompleteOfFiniteTotalVolume_not_compactSpace :
    ∃ (M : Type) (_ : TopologicalSpace M) (S : ManifoldStructure (2 + 1) M),
      ConnectedSpace M ∧ HasFiniteTotalVolume S ∧ IsCompleteOfFiniteTotalVolume S ∧
        ¬ CompactSpace M := by
  let ι := upperHalfSpaceIsometryEquiv
  let Γ : Subgroup (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2) :=
    Picard.isomGamma.map conjUpperHalfSpace
  have hfree : ∀ γ ∈ Γ, ∀ x : HalfSpaceModel 2, γ x = x → γ = 1 := by
    rintro _ ⟨g, hg, rfl⟩ x hx
    obtain ⟨p, rfl⟩ := ι.surjective x
    rw [conjUpperHalfSpace_apply] at hx
    rw [Picard.eq_one_of_mem_isomGamma_of_fixed g hg p (ι.injective hx), map_one]
  have hpd : ∀ (c : HalfSpaceModel 2) (r : ℝ), {γ : HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2 |
      γ ∈ Γ ∧ (γ '' closedBall c r ∩ closedBall c r).Nonempty}.Finite := by
    intro c r
    refine ((Picard.finite_closedBall_inter (ι.symm c) r).image
      conjUpperHalfSpace).subset ?_
    rintro _ ⟨⟨g, hg, rfl⟩, _, ⟨x, hx, rfl⟩, hgx⟩
    obtain ⟨p, rfl⟩ := ι.surjective x
    rw [conjUpperHalfSpace_apply, mem_closedBall, ← ι.apply_symm_apply c, ι.dist_eq] at hgx
    rw [mem_closedBall, ← ι.apply_symm_apply c, ι.dist_eq] at hx
    exact ⟨g, ⟨hg, g p, ⟨p, hx, rfl⟩, hgx⟩, rfl⟩
  let q : Space (2 + 1) → QuotientManifold Γ := QuotientManifold.mk Γ
  have hq : IsIsometricCovering q :=
    { isCoveringMap := (QuotientManifold.isQuotientCoveringMap_mk hfree hpd).isCoveringMap
      surjective := Quotient.mk_surjective
      exists_deck := fun x y hxy => by
        obtain ⟨γ, hγ⟩ := (Quotient.exact hxy.symm :)
        exact ⟨γ.1, hγ, fun z => Quotient.sound ⟨γ, rfl⟩⟩ }
  have : T2Space (QuotientManifold Γ) := (QuotientManifold.manifoldStructure hfree hpd).t2Space
  have : SecondCountableTopology (QuotientManifold Γ) :=
    (QuotientManifold.manifoldStructure hfree hpd).secondCountableTopology
  have hvol : HasFiniteTotalVolume (ManifoldStructure.ofCovering hq) := by
    refine hasFiniteTotalVolume_ofCovering hq (C := ι '' Picard.coverSet)
      (fun x => ?_) ?_
    · obtain ⟨p, rfl⟩ := ι.surjective x
      obtain ⟨g, hg, hgC⟩ := Picard.exists_mem_isomGamma_mem_coverSet p
      exact ⟨ι (g p), mem_image_of_mem _ hgC,
        Quotient.sound ⟨⟨_, Subgroup.mem_map_of_mem _ hg⟩, conjUpperHalfSpace_apply g p⟩⟩
    · exact (withDensity_coord_image_upperHalfSpaceIsometryEquiv _).trans_lt
        Picard.volume_coverSet_lt_top
  have hconn : ConnectedSpace (Space (2 + 1)) :=
    inferInstanceAs (ConnectedSpace (HalfSpaceModel 2))
  refine ⟨QuotientManifold Γ, inferInstance, ManifoldStructure.ofCovering hq,
    hq.surjective.connectedSpace hq.isCoveringMap.continuous, hvol,
    ⟨ManifoldStructure.completeSpace_ofCovering hq, hvol⟩, fun hK => ?_⟩
  let O : ℕ → Set (QuotientManifold Γ) := fun k =>
    q '' (ι '' ball Hyperbolic.UpperHalfSpace.basePoint k)
  have hO : ∀ k, IsOpen (O k) := fun k =>
    hq.isCoveringMap.isLocalHomeomorph.isOpenMap _
      (ι.toHomeomorph.isOpenMap _ isOpen_ball)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover O hO fun y _ => by
    obtain ⟨x, rfl⟩ := hq.surjective y
    obtain ⟨p, rfl⟩ := ι.surjective x
    obtain ⟨k, hk⟩ := exists_nat_gt (dist p Hyperbolic.UpperHalfSpace.basePoint)
    exact mem_iUnion.2 ⟨k, mem_image_of_mem q (mem_image_of_mem ι hk)⟩
  obtain ⟨p, hp⟩ := exists_forall_mem_isomGamma_notMem_ball (t.sup id : ℕ)
  obtain ⟨k, hk, _, ⟨p', hp', rfl⟩, hkp⟩ := mem_iUnion₂.1 (ht (mem_univ (q (ι p))))
  obtain ⟨⟨_, g, hg, rfl⟩, hgp⟩ := (Quotient.exact hkp :)
  refine hp g hg ?_
  have hgp' : ι (g p) = ι p' := (conjUpperHalfSpace_apply g p).symm.trans hgp
  rw [ι.injective hgp']
  exact ball_subset_ball (Nat.cast_le.2 (Finset.le_sup (f := id) hk)) hp'

end RefAgreement.Mostow

end
