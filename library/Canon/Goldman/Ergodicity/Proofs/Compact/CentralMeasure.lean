/-
The Liouville measure on the representations with central centraliser in a compact Lie group.
-/
import Canon.Lemmas.Goldman.Ergodicity.FiniteMass
import Canon.Lemmas.Goldman.Ergodicity.FixedNullDensity
import Canon.Lemmas.Goldman.Ergodicity.LiouvilleExistence
import Canon.Lemmas.Goldman.Ergodicity.OrbifoldChart
import Canon.Lemmas.Goldman.Symplectic.CentraliserOpen
import Canon.Lemmas.Goldman.Symplectic.QuotientManifold

/-!
# Representations with central centraliser and their Liouville measures

In a compact connected Lie group, with centre finite or not, the representations of a surface
group whose centraliser is the centre have minimal infinitesimal centraliser.  In a slice the
density of the pairing has no zero, so the parameters with larger stabiliser are null: the classes
with central centraliser are dense among those with minimal infinitesimal centraliser, and the
null sets of the Liouville measure are those that are null in slices, for every invariant form.

## Main results

* `Goldman.CompactErgodicity.isCompact_univ_homConj`: the classes form a compact space.
* `Goldman.CompactErgodicity.isOpen_image_mk`: classes of open sets form open sets.
* `Goldman.CompactErgodicity.pairingDensity_ne_zero_of_isSliceChart`: no zeros of the density.
* `Goldman.CompactErgodicity.image_minimal_subset_closure_centralLocus`: density.
* `Goldman.CompactErgodicity.measure_eq_zero_of_measure_eq_zero`: the null sets do not depend on
  the form.
* `Goldman.CompactErgodicity.measure_ne_zero_of_isOpen`: open sets are not null.
-/

open Set Filter Function Module MeasureTheory LieGroup.ChartCalculus
open CharacterVariety (HomConj)
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace Goldman.CompactErgodicity

/-- The classes of representations in a compact Hausdorff group form a compact space. -/
theorem isCompact_univ_homConj (π : Type*) [Group π] (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] :
    letI := homConjTopology π G
    IsCompact (univ : Set (HomConj π G)) := by
  let _ := homTopology π G
  let _ := homConjTopology π G
  have hrange : IsClosed (range fun φ : π →* G => (φ : π → G)) := by
    have : range (fun φ : π →* G => (φ : π → G)) = {f | ∀ a b, f (a * b) = f a * f b} :=
      Subset.antisymm (range_subset_iff.2 fun φ a b => map_mul φ a b)
        fun f hf => ⟨MonoidHom.mk' f hf, rfl⟩
    rw [this]
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_eq (continuous_apply _)
      ((continuous_apply a).mul (continuous_apply b))
  have hcompact : IsCompact (univ : Set (π →* G)) := by
    rw [Topology.IsInducing.isCompact_iff ⟨rfl⟩, image_univ]
    exact hrange.isCompact
  rw [← image_univ_of_surjective (f := (HomConj.mk : (π →* G) → HomConj π G)) Quot.mk_surjective]
  exact hcompact.image continuous_coinduced_rng

/-- The quotient map to classes of representations is open. -/
theorem isOpen_image_mk {π : Type} {G : Type*} [Group π] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {N : Set (π →* G)} (hN : IsOpen[homTopology π G] N) :
    IsOpen[homConjTopology π G] (HomConj.mk '' N) := by
  let _ := homTopology π G
  let _ := homConjTopology π G
  refine isOpen_coinduced.2 ?_
  rw [show HomConj.mk ⁻¹' (HomConj.mk '' N) = ⋃ k : G, conjHom k ⁻¹' N from Set.ext fun φ => by
    simp only [mem_preimage, mem_image, mem_iUnion]
    exact ⟨fun ⟨ψ, hψ, h⟩ => by
      obtain ⟨k, rfl⟩ := homConj_mk_eq_iff.1 h.symm
      exact ⟨k, hψ⟩, fun ⟨k, hk⟩ => ⟨conjHom k φ, hk, (homConj_mk_eq_iff.2 ⟨k, rfl⟩).symm⟩⟩]
  exact isOpen_iUnion fun k => hN.preimage (continuous_conjHom k)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type u} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] {π : Type} [Group π]

omit [ConnectedSpace G] [FiniteDimensional ℝ E] in
/-- Representations with central centraliser have minimal infinitesimal centraliser. -/
theorem centralLocus_subset_minimal [FiniteDimensional ℝ E] :
    centralLocus π G ⊆ minimalInfinitesimalCentralizer 𝓘(ℝ, E) G π := by
  intro φ hφ X
  refine ⟨fun h k => (adRepresentation_apply k X).trans
    ((forall_chartAd_apply_eq_iff_of_mem_centralLocus hφ (@id E X)).1
      (fun γ => (adRepresentation_apply (φ γ) X).symm.trans (h γ)) k), fun h γ => h (φ γ)⟩

omit [FiniteDimensional ℝ E] [ConnectedSpace G] in
include E in
/-- The classes with central centraliser form an open set. -/
theorem isOpen_image_centralLocus :
    IsOpen[homConjTopology π G] (HomConj.mk '' centralLocus π G) := by
  let _ := homTopology π G
  refine isOpen_coinduced.2 ?_
  convert isOpen_centralLocus_of_compact (E := E) (G := G) π using 1
  refine Subset.antisymm ?_ (subset_preimage_image _ _)
  rintro φ ⟨ψ, hψ, h⟩
  obtain ⟨k, rfl⟩ := homConj_mk_eq_iff.1 h
  exact conjHom_mem_centralLocus k hψ

variable {g : ℕ} (e : π ≃* SurfaceGroup g)
  (B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
  {Bc : E →L[ℝ] E →L[ℝ] ℝ} (hBc : ∀ X Y, Bc X Y = B X Y) {c : π × π →₀ ℤ}
  (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
  (hsym : ∀ a b : E, Bc a b = Bc b a) (hnd : ∀ a, (∀ b, Bc a b = 0) → a = 0)
  (hcyc : ∀ h : π → ℝ, ∑ ab ∈ c.support, (c ab : ℝ) * (h ab.1 + h ab.2 - h (ab.1 * ab.2)) = 0)
  {r : ℝ} (hr : r ≠ 0)
  (hval : ∀ f : π → π → ℝ, (∀ a b d, f b d + f a (b * d) = f (a * b) d + f a b) → f 1 1 = 0 →
    ∑ ab ∈ c.support, (c ab : ℝ) * f ab.1 ab.2 =
      r * handleSum (surfaceA g) (surfaceB g) fun a b => f (e.symm a) (e.symm b))

omit [T2Space G] [CompactSpace G] [ConnectedSpace G] in
include hBc hB hsym hnd hcyc hr hval in
/-- Where every cocycle is the velocity of exactly one direction up to a coboundary, the density
of the pairing is not zero. -/
theorem pairingDensity_ne_zero_of_existsUnique {n : ℕ}
    {ρ : EuclideanSpace ℝ (Fin n) → (π →* G)} {y : EuclideanSpace ℝ (Fin n)}
    (hρ : ∀ γ, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) ∞ (fun w => ρ w γ) y)
    (huniq : ∀ u : π → E, (∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (ρ y a) (u b)) →
      ∃! v, ∃ X : E, ∀ γ, u γ = rightLogDeriv 𝓘(ℝ, E) (fun w => ρ w γ) y v +
        (chartAd 𝓘(ℝ, E) (ρ y γ) X - X)) :
    pairingDensity 𝓘(ℝ, E) B c ρ y ≠ 0 := by
  let vel : EuclideanSpace ℝ (Fin n) → π → E := fun v γ =>
    rightLogDeriv 𝓘(ℝ, E) (fun w => ρ w γ) y v
  have hvel : ∀ v a b, vel v (a * b) = vel v a + chartAd 𝓘(ℝ, E) (ρ y a) (vel v b) := fun v a b =>
    DFunLike.congr_fun (rightLogDeriv_map_mul 𝓘(ℝ, E) hρ a b) v
  have hadd : ∀ v w, vel (v + w) = vel v + vel w := fun v w => funext fun γ => map_add _ v w
  have hsmul : ∀ (t : ℝ) v, vel (t • v) = t • vel v := fun t v => funext fun γ => map_smul _ t v
  let b : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun v w => cupSum Bc (ρ y) c (vel v) (vel w))
      (fun v v' w => by rw [hadd, cupSum_add_left])
      (fun t v w => by rw [hsmul, cupSum_smul_left, smul_eq_mul])
      (fun v w w' => by rw [hadd, cupSum_add_right])
      (fun t v w => by rw [hsmul, cupSum_smul_right, smul_eq_mul])
  let bs := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hM : LinearMap.toMatrix₂ bs bs b = Matrix.of fun i j : Fin n => cupSum Bc (ρ y) c
      (vel (EuclideanSpace.single i 1)) (vel (EuclideanSpace.single j 1)) := by
    ext i j
    simp [bs, b, LinearMap.toMatrix₂_apply]
  have hsep : b.SeparatingLeft := fun v hv => by
    obtain ⟨X, hX⟩ := exists_coboundary_of_forall_cupSum_eq_zero hB hsym (hvel v) e hr hval hnd
      fun u hu => by
        obtain ⟨w, ⟨Y, hY⟩, -⟩ := huniq u hu
        rw [cupSum_congr_coboundary (u := vel v) (v := vel w) (X := 0) hB hsym hcyc
          (hvel v) (hvel w) (fun γ => by simp) hY]
        exact hv w
    exact (huniq (vel v) (hvel v)).unique ⟨0, fun γ => by simp [vel]⟩
      ⟨X, fun γ => by rw [map_zero, zero_add]; exact hX γ⟩
  rw [pairingDensity_eq_sqrt_cupSum B Bc hBc c hρ, Ne,
    Real.sqrt_eq_zero (abs_nonneg _), abs_eq_zero]
  have := (LinearMap.separatingLeft_iff_det_ne_zero bs).1 hsep
  rwa [hM] at this

include e hBc hB hsym hnd hcyc hr hval in
/-- **The density of the pairing has no zero in a slice.** -/
theorem pairingDensity_ne_zero_of_isSliceChart
    {D : Set (EuclideanSpace ℝ (Fin (orbitSpaceDim ℝ E G g)))}
    {σ : EuclideanSpace ℝ (Fin (orbitSpaceDim ℝ E G g)) → (π →* G)} (hS : IsSliceChart E D σ)
    {q : EuclideanSpace ℝ (Fin (orbitSpaceDim ℝ E G g))} (hq : q ∈ D) :
    pairingDensity 𝓘(ℝ, E) B c σ q ≠ 0 := by
  obtain ⟨D', σ', -, hD', h0, hσ0, -, hsm, -, -, -, -, -, -, huniq⟩ :=
    exists_orbifoldChart e Bc hB hsym hnd (hS.mem_minimal q hq)
  have hρ := fun γ => (hsm γ).contMDiffAt (hD'.mem_nhds h0)
  obtain ⟨s, κ, hs, hs0, hκ, -, hw⟩ := hS.lift σ' 0 hρ q hq 1 (by
    rw [hσ0]; ext γ; simp [conjHom])
  have h : pairingDensity 𝓘(ℝ, E) B c σ' 0 =
      |(fderiv ℝ s 0).det| * pairingDensity 𝓘(ℝ, E) B c σ (s 0) :=
    pairingDensity_eq_mul_of_conjugate B Bc hBc c hB hsym hcyc hρ
      (fun γ => hs0.symm ▸ hS.contMDiffAt q hq γ) (hs.differentiableAt (by simp)) hκ
      (hw.mono fun w hw => by simpa using hw.2.1)
  rw [hs0] at h
  intro h0'
  refine pairingDensity_ne_zero_of_existsUnique e B hBc hB hsym hnd hcyc hr hval hρ ?_
    (by rw [h, h0', mul_zero])
  rw [hσ0]
  exact huniq

include e B hBc hB hsym hnd hcyc hr hval in
/-- **Density of the classes with central centraliser** among those with minimal infinitesimal
centraliser. -/
theorem image_minimal_subset_closure_centralLocus (hg : 2 ≤ g)
    (hpos : ∀ a : E, a ≠ 0 → 0 < Bc a a) :
    letI := homConjTopology π G
    HomConj.mk '' minimalInfinitesimalCentralizer 𝓘(ℝ, E) G π ⊆
      closure (HomConj.mk '' centralLocus π G) := by
  let _ := homTopology π G
  let _ := homConjTopology π G
  rintro _ ⟨φ, hφ, rfl⟩
  obtain ⟨D, σ, hS, h0, rfl⟩ := exists_isSliceChart e Bc hB hsym hnd hφ
  set s := {q ∈ D | σ q ∈ centralLocus π G} with hs
  have hnull : volume {q ∈ D | pairingDensity 𝓘(ℝ, E) B c σ q ≠ 0 ∧
      ∃ k ∉ Subgroup.center G, conjHom k (σ q) = σ q} = 0 :=
    volume_setOf_pairingDensity_ne_zero_fixed_eq_zero e B Bc hBc c hB hcyc hpos hg hS.isOpen
      (fun γ q hq => (hS.contMDiffAt q hq γ).contMDiffWithinAt) hS.mem_minimal
      fun q hq => finrank_H1_eq_orbitSpaceDim e Bc hB hsym hnd (hS.mem_minimal q hq)
  have hsub : D \ s ⊆ {q ∈ D | pairingDensity 𝓘(ℝ, E) B c σ q ≠ 0 ∧
      ∃ k ∉ Subgroup.center G, conjHom k (σ q) = σ q} := fun q hq =>
    ⟨hq.1, pairingDensity_ne_zero_of_isSliceChart e B hBc hB hsym hnd hcyc hr hval hS hq.1, by
      by_contra hk
      push Not at hk
      exact hq.2 ⟨hq.1, fun k hk' => by_contra fun hc => hk k hc hk'⟩⟩
  have hcl : (0 : EuclideanSpace ℝ (Fin (orbitSpaceDim ℝ E G g))) ∈ closure s := by
    refine mem_closure_iff.2 fun O hO h0O => ?_
    by_contra hne
    refine ((hO.inter hS.isOpen).measure_pos volume ⟨0, h0O, h0⟩).ne' (measure_mono_null ?_ hnull)
    exact fun q hq => hsub ⟨hq.2, fun hqs => hne ⟨q, hq.1, hqs⟩⟩
  have hc : ContinuousWithinAt (fun q => HomConj.mk (σ q)) s 0 :=
    (hS.continuousOn.2 0 h0).mono fun q hq => hq.1
  refine closure_mono ?_ (hc.mem_closure_image hcl)
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨σ q, hq.2, rfl⟩

include e hBc hB hsym hnd hcyc hr hval in
/-- **The null sets do not depend on the form**: for two invariant forms the Liouville measures
on an open set of representations with minimal infinitesimal centralisers have the same null
sets. -/
theorem measure_eq_zero_of_measure_eq_zero {U : Set (π →* G)}
    (hUW : U ⊆ minimalInfinitesimalCentralizer 𝓘(ℝ, E) G π) (hUo : IsOpen[homTopology π G] U)
    (B' : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)) {Bc' : E →L[ℝ] E →L[ℝ] ℝ}
    (hB' : ∀ (k : G) (a b : E), Bc' (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc' a b)
    (hsym' : ∀ a b : E, Bc' a b = Bc' b a) (hnd' : ∀ a, (∀ b, Bc' a b = 0) → a = 0)
    {ν ν' : letI : TopologicalSpace (HomConj π G) := homConjTopology π G
      @Measure (HomConj π G) (borel (HomConj π G))}
    (hν : IsLiouvilleMeasure 𝓘(ℝ, E) B c U ν) (hν' : IsLiouvilleMeasure 𝓘(ℝ, E) B' c U ν')
    {A : Set (HomConj π G)} (hA : ν A = 0) : ν' A = 0 := by
  let _ := homTopology π G
  let _ := homConjTopology π G
  let _ : MeasurableSpace (HomConj π G) := borel _
  obtain ⟨D, P, σ, hS, hP, hdisj, hcov⟩ := exists_slicePieces hBc hB hsym hcyc e hnd hUW hUo
  obtain ⟨S, hAS, hSm, hS0⟩ := exists_measurable_superset_of_null hA
  refine measure_mono_null hAS ?_
  rw [hν.measure_eq_tsum e hB hsym hnd hUW hS (fun n => (hP n).1) (fun n => (hP n).2.1)
    (fun n => (hP n).2.2.1) hdisj hcov S hSm, ENNReal.tsum_eq_zero] at hS0
  rw [hν'.measure_eq_tsum e hB' hsym' hnd' hUW hS (fun n => (hP n).1) (fun n => (hP n).2.1)
    (fun n => (hP n).2.2.1) hdisj hcov S hSm, ENNReal.tsum_eq_zero]
  intro n
  refine setLIntegral_measure_zero _ _ ?_
  have hm := (hS n).1.measurableSet_inter_preimage (hP n).1 (hP n).2.1 S hSm
  have hf : AEMeasurable (fun q => ENNReal.ofReal (pairingDensity 𝓘(ℝ, E) B c (σ n) q))
      (volume.restrict (P n ∩ (fun q => HomConj.mk (σ n q)) ⁻¹' S)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable (((continuousOn_pairingDensity hBc
      fun y hy => (hS n).1.contMDiffAt y hy).mono
        (inter_subset_left.trans (hP n).1)).aemeasurable hm)
  have hae := (setLIntegral_eq_zero_iff' hm hf).1 (hS0 n)
  refine measure_mono_null (fun q hq => ?_) (ae_iff.1 hae)
  exact fun h => (ENNReal.ofReal_ne_zero_iff.2 (lt_of_le_of_ne (Real.sqrt_nonneg _)
    (pairingDensity_ne_zero_of_isSliceChart e B hBc hB hsym hnd hcyc hr hval (hS n).1
      ((hP n).1 hq.1)).symm)) (h hq)

include e hBc hB hsym hnd hcyc hr hval in
/-- **Open sets of classes are not null**: an open set that meets the classes with central
centraliser has positive Liouville measure. -/
theorem measure_ne_zero_of_isOpen {ν : letI : TopologicalSpace (HomConj π G) := homConjTopology π G
      @Measure (HomConj π G) (borel (HomConj π G))}
    (hν : IsLiouvilleMeasure 𝓘(ℝ, E) B c (centralLocus π G) ν) {O : Set (HomConj π G)}
    (hO : IsOpen[homConjTopology π G] O) {φ : π →* G} (hφ : φ ∈ centralLocus π G)
    (hφO : HomConj.mk φ ∈ O) : ν O ≠ 0 := by
  let _ := homTopology π G
  let _ := homConjTopology π G
  let _ : MeasurableSpace (HomConj π G) := borel _
  have hφW := centralLocus_subset_minimal (E := E) hφ
  obtain ⟨D, σ, a, hD, h0, hσ0, hW, hsm, -, hZ, -, hiff, -, -, huniq⟩ :=
    exists_orbifoldChart e Bc hB hsym hnd hφW
  have hsmAt : ∀ q ∈ D, ∀ γ,
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (orbitSpaceDim ℝ E G g))) 𝓘(ℝ, E) ∞
        (fun w => σ w γ) q := fun q hq γ => (hsm γ).contMDiffAt (hD.mem_nhds hq)
  have hcont : ContinuousOn σ D := fun q hq => by
    refine ContinuousAt.continuousWithinAt ?_
    rw [(Topology.IsInducing.induced fun φ : π →* G => (φ : π → G)).continuousAt_iff]
    exact continuousAt_pi.2 fun γ => (hsmAt q hq γ).continuousAt
  have hdens : ContinuousOn (pairingDensity 𝓘(ℝ, E) B c σ) D :=
    continuousOn_pairingDensity hBc hsmAt
  -- an open set of parameters with distinct classes, in `O`, on which the density has no zero
  set V := (D ∩ σ ⁻¹' (centralLocus π G ∩ HomConj.mk ⁻¹' O)) ∩
    (D ∩ pairingDensity 𝓘(ℝ, E) B c σ ⁻¹' {0}ᶜ)
  have hV : IsOpen V :=
    (hcont.isOpen_inter_preimage hD
      ((isOpen_centralLocus_of_compact (E := E) π).inter (isOpen_coinduced.1 hO))).inter
      (hdens.isOpen_inter_preimage hD isOpen_compl_singleton)
  have h0V : 0 ∈ V := ⟨⟨h0, by rw [mem_preimage, hσ0]; exact ⟨hφ, hφO⟩⟩, h0,
    pairingDensity_ne_zero_of_existsUnique e B hBc hB hsym hnd hcyc hr hval (hsmAt 0 h0)
      (by rw [hσ0]; exact huniq)⟩
  have hinj : InjOn (fun q => HomConj.mk (σ q)) V := fun q hq q' hq' h => by
    obtain ⟨k, hk, rfl⟩ := (hiff q hq.1.1 q' hq'.1.1).1 h
    exact (hZ k (hφ k hk) hq.1.1).symm
  intro hνO
  have hzero : ν ((fun q => HomConj.mk (σ q)) '' V) = 0 :=
    measure_mono_null (image_subset_iff.2 fun q hq => hq.1.2.2) hνO
  rw [hν.2.2.1 _ V σ hV (fun γ q hq => (hsmAt q hq.1.1 γ).contMDiffWithinAt)
    (fun q hq => ⟨hq.1.2.1, finrank_H1_eq_orbitSpaceDim e Bc hB hsym hnd (hW q hq.1.1)⟩)
    V subset_rfl hV.measurableSet hinj] at hzero
  have hf : AEMeasurable (fun q => ENNReal.ofReal (pairingDensity 𝓘(ℝ, E) B c σ q))
      (volume.restrict V) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((hdens.mono fun q hq => hq.1.1).aemeasurable hV.measurableSet)
  refine (hV.measure_pos volume ⟨0, h0V⟩).ne' (measure_mono_null (fun q hq => ?_)
    (ae_iff.1 ((setLIntegral_eq_zero_iff' hV.measurableSet hf).1 hzero)))
  exact fun h => (ENNReal.ofReal_ne_zero_iff.2
    (lt_of_le_of_ne (Real.sqrt_nonneg _) (fun e => hq.2.2 e.symm))) (h hq)

end Goldman.CompactErgodicity
