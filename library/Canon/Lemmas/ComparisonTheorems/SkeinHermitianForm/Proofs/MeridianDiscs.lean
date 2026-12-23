/-
Meridian links of a handlebody in the 3-sphere bound disjoint smooth discs with product slabs.
-/
import Canon.Bridge.Proofs.BHMV.SplittingSide
import Canon.Bridge.Proofs.Waldhausen.BandOfCurve
import Canon.Lemmas.FusionFieldTheory.Closed.SplittingHeight
import Canon.Lemmas.Links2.Proofs.Heegaard.DisjointDiscs
import Canon.Lemmas.Topology.RadialExtension
import Canon.WRT.SkeinHermitianForm.MeridianLink

/-!
# The discs of a meridian link

The components of a meridian link of a Heegaard splitting of the 3-sphere bound disjoint smooth
discs in the closed first handlebody.

## Main results

* `ComparisonTheorems.SkeinHermitianForm.exists_regularSide`: the closed handlebodies as the two sides of
  a smooth function.
* `ComparisonTheorems.SkeinHermitianForm.exists_meridianDiscs`: the discs.
-/

open Set Metric Function Topology Canon Canon.Chartwise WaldhausenSphere WRT
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.SkeinHermitianForm

/-- A curve that bounds a singular disc embedded on its rim is null by every parametrisation. -/
theorem isNullIn_of_image_eq {N : Type*} [TopologicalSpace N] [T2Space N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {h : N → ℝ} (a : Band h) {A : Set N} {D : ℂ → N}
    (hD : ContinuousOn D (closedBall 0 1)) (hA : MapsTo D (closedBall 0 1) A)
    (hi : InjOn D (sphere 0 1)) (hr : D '' sphere 0 1 = a.core) : a.IsNullIn A := by
  have hc : CompactSpace (sphere (0 : ℂ) 1) := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  have hDe : IsEmbedding ((sphere (0 : ℂ) 1).domRestrict D) :=
    ((hD.mono sphere_subset_closedBall).domRestrict.isClosedEmbedding
      fun x y hxy => Subtype.ext (hi x.2 y.2 hxy)).isEmbedding
  have hae : IsEmbedding ((sphere (0 : ℂ) 1).domRestrict a.toFun) :=
    ((a.contMDiffOn.continuousOn.mono fun z hz => Band.norm_mem (mem_sphere_zero_iff_norm.1 hz)
      ).domRestrict.isClosedEmbedding fun x y hxy => Subtype.ext (a.injOn
        (Band.norm_mem (mem_sphere_zero_iff_norm.1 x.2))
        (Band.norm_mem (mem_sphere_zero_iff_norm.1 y.2)) hxy)).isEmbedding
  have hrange : range ((sphere (0 : ℂ) 1).domRestrict a.toFun) =
      range ((sphere (0 : ℂ) 1).domRestrict D) := by
    rw [range_domRestrict, range_domRestrict, hr]
    rfl
  let τ : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1 :=
    (hae.toHomeomorph.trans (Homeomorph.setCongr hrange)).trans hDe.toHomeomorph.symm
  have hτ : ∀ z, D (τ z) = a.toFun z := fun z =>
    congrArg Subtype.val (hDe.toHomeomorph.apply_symm_apply
      ((hae.toHomeomorph.trans (Homeomorph.setCongr hrange)) z))
  have hball : ∀ z ∈ closedBall (0 : ℂ) 1, Homeomorph.radialExtension τ z ∈ closedBall (0 : ℂ) 1 :=
    fun z hz => by rwa [mem_closedBall_zero_iff, Homeomorph.norm_radialExtension,
      ← mem_closedBall_zero_iff]
  refine ⟨fun z => D (Homeomorph.radialExtension τ z),
    hD.comp (Homeomorph.radialExtension τ).continuous.continuousOn hball,
    fun z hz => hA (hball z hz), fun z hz => ?_⟩
  exact (congrArg D (Homeomorph.radialExtension_of_mem_sphere τ ⟨z, hz⟩)).trans (hτ ⟨z, hz⟩)

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ}

omit [T2Space F] in
/-- The closed handlebodies of a splitting are the two sides of a smooth function, regular on the
Heegaard surface. -/
theorem exists_regularSide (s : HeegaardSplitting oF g) :
    ∃ h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ, IsRegularSide h ∧
      (∀ x, 0 ≤ h x ↔ x ∉ s.upper) ∧ (∀ x, h x ≤ 0 ↔ x ∉ s.lower) ∧
      homTwoCard {x // h x = 0} = 2 ^ (2 * g) := by
  have hH := s.isHeegaardSplitting
  obtain ⟨hcF, -, -⟩ := compactSpace_of_bicollar hH s.isLocalDiffeomorph s.injective s.image_zero
  have hsc := IsSplittingCollar.of_isHeegaardSplitting hH s.isLocalDiffeomorph s.injective
    s.preserves s.image_zero s.mem_lower s.mem_upper
  obtain ⟨f, hf, hreg, h1, h2, -⟩ := FusionFieldTheory.exists_height_of_bicollar
    (β := fun p : ℝ × F => s.bicollar (p.2, p.1)) (J := J) (I := 𝓡 3)
    (H₁ := (s.upper : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ)
    (H₂ := (s.lower : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ)
    (fun p => ((Diffeomorph.prodComm 𝓘(ℝ, ℝ) J ℝ F ∞).isLocalDiffeomorph p).comp (𝓡 3) _
      (s.isLocalDiffeomorph (p.2, p.1)))
    (fun p q hpq => by
      have := s.injective hpq
      exact Prod.ext (congrArg Prod.snd this) (congrArg Prod.fst this))
    hH.isClosed_fst hH.isClosed_snd hH.union_eq_univ
    (fun p => by rw [mem_compl_iff, SetLike.mem_coe, hsc.mem_right_iff, not_lt])
    (fun p => by rw [mem_compl_iff, SetLike.mem_coe, hsc.mem_left_iff, not_lt])
    (fun x hx => by
      have hx' : x ∈ ((s.lower : Set _) ∪ s.upper)ᶜ := fun h => h.elim hx.2 hx.1
      rw [← s.image_zero] at hx'
      obtain ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩ := hx'
      exact ⟨(t, p), ht, rfl⟩)
  have h1' : ∀ x, 0 ≤ -f x ↔ x ∉ s.upper := fun x => by
    rw [Left.nonneg_neg_iff]
    exact (Set.ext_iff.1 h1 x).symm
  have h2' : ∀ x, -f x ≤ 0 ↔ x ∉ s.lower := fun x => by
    rw [Left.neg_nonpos_iff]
    exact (Set.ext_iff.1 h2 x).symm
  have hz : {x | -f x = 0} = (s.upper : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ ∩
      (s.lower : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ := by
    ext x
    exact ⟨fun h => ⟨(h1' x).1 (show -f x = 0 from h).ge, (h2' x).1 (show -f x = 0 from h).le⟩,
      fun h => le_antisymm ((h2' x).2 h.2) ((h1' x).2 h.1)⟩
  refine ⟨fun x => -f x, ⟨hf.neg, fun x hx hd => hreg x (neg_eq_zero.1 hx) ?_,
    (isClosed_le continuous_const hf.continuous.neg).isCompact, hz ▸ hH.isConnected_inter,
    (Set.ext h1' : {x | 0 ≤ -f x} = _) ▸ hH.isConnected_fst⟩, h1', h2', ?_⟩
  · rw [show (fun x => -f x) = -f from rfl, mfderiv_neg] at hd
    exact neg_eq_zero.1 hd
  · have hS := Bridge.isHeegaardSplitting_toOther hH
    obtain ⟨-, ψ, -⟩ := hS.isHandlebody_left.exists_isSideParametrisation hS.inter_eq_boundary_left
    exact (homTwoCard_congr ((Homeomorph.setCongr hz).trans ψ.symm)).trans
      (StandardSurface.homTwoCard_surface g)

/-- A component of a link on a regular level is the core of a band. -/
theorem exists_band_of_link {N : Type*} [TopologicalSpace N] [T2Space N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (o : Manifold.Orientation (𝓡 3) N) {h : N → ℝ} (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) {n : ℕ} (L : Knot.Link (𝓡 3) N n)
    (i : Fin n) (h0 : ∀ t, h (L i t) = 0) : ∃ a : Band h, a.core = range (L i) := by
  have hπ : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
  have hlin : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun t : ℝ => 2 * Real.pi * t :=
    (contDiff_const.mul contDiff_id).contMDiff
  have hd : ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => L i (2 * Real.pi * t)) t (1 : ℝ) ≠ 0 := by
    intro t hd
    have h1 : HasFDerivAt (fun t : ℝ => 2 * Real.pi * t)
        ((2 * Real.pi) • ContinuousLinearMap.id ℝ ℝ) t := (hasFDerivAt_id t).const_mul _
    have hc := ((L.contMDiff i).mdifferentiableAt (by simp)
      (x := 2 * Real.pi * t)).hasMFDerivAt.comp t h1.hasMFDerivAt
    let D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L i) (2 * Real.pi * t)
    have h2 : (2 * Real.pi) • D 1 = 0 := by
      rw [← map_smul]
      exact (congrArg (fun D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => D 1) hc.mfderiv).symm.trans hd
    exact L.mfderiv_ne_zero i (2 * Real.pi * t)
      (ContinuousLinearMap.ext_ring (f := D) (g := 0) ((smul_eq_zero.1 h2).resolve_left hπ))
  obtain ⟨a, -, ha, -⟩ := exists_band_of_curve o hh hreg
    (γ := fun t => L i (2 * Real.pi * t)) ((L.contMDiff i).comp hlin) (fun t => by
      rw [mul_add, mul_one, L.periodic i]) hd (fun t => h0 _) (fun s t hst => by
      obtain ⟨-, k, hk⟩ := L.injective hst
      exact ⟨k, by
        have : 2 * Real.pi * (s - t - k) = 0 := by linarith
        linarith [(mul_eq_zero.1 this).resolve_left hπ]⟩) isOpen_univ (subset_univ _)
  refine ⟨a, ha.trans ?_⟩
  ext x
  exact ⟨fun ⟨t, ht⟩ => ⟨_, ht⟩, fun ⟨t, ht⟩ => ⟨t / (2 * Real.pi), by
    rw [← ht]
    exact congrArg (L i) (mul_div_cancel₀ t hπ)⟩⟩

/-- **The discs of a meridian link.** The components of a meridian link are the rims of disjoint
discs of the closed handlebody, and the handlebody cut along them has a connected edge. -/
theorem exists_meridianDiscs {s : HeegaardSplitting oF g}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) g}
    (hL : IsMeridianLink s L) :
    ∃ (h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ) (D : DiscSystem h) (e : D.card = g),
      IsRegularSide h ∧ (∀ x, 0 ≤ h x ↔ x ∉ s.upper) ∧ (∀ x, h x ≤ 0 ↔ x ∉ s.lower) ∧
      (∀ i, D.rim (Fin.cast e.symm i) = range (L.toLink i)) ∧
      IsConnected ({x | h x = 0} \ D.rims) ∧ homTwoCard {x // h x = 0} ≤ 2 ^ (2 * D.card) := by
  obtain ⟨γ, T, ⟨-, hγd, hγc, hγ⟩, -, hLγ⟩ := hL
  obtain ⟨h, hh, hup, hlow, hcard⟩ := exists_regularSide s
  have hz : {x | h x = 0} = range fun x => s.bicollar (x, 0) := by
    have h1 : {x | h x = 0} = ((s.lower : Set _) ∪ s.upper)ᶜ := by
      ext x
      rw [mem_ofPred_eq, le_antisymm_iff, hlow, hup, mem_compl_iff, mem_union, not_or]
      rfl
    rw [h1, ← s.image_zero]
    ext x
    simp
  have hS : IsCompact {x | h x = 0} :=
    (isClosed_eq hh.contMDiff.continuous continuous_const).isCompact
  have hinj : Injective fun x => s.bicollar (x, 0) := fun x y hxy =>
    congrArg Prod.fst (s.injective hxy)
  have h0 : ∀ i t, h (L.toLink i t) = 0 := fun i t => by
    have h1 : L.toLink i t ∈ {x | h x = 0} := by
      rw [hz]
      exact image_subset_range _ _ ((hLγ i).1 ▸ mem_range_self t)
    exact h1
  choose a ha using fun i => exists_band_of_link s.orientation hh.contMDiff hh.regular L.toLink i
    (h0 i)
  obtain ⟨D, e, hD⟩ := Published2.Links.Heegaard.exists_discSystem hh.contMDiff hh.regular hS a
    (fun i j hij => by
      show Disjoint (a i).core (a j).core
      rw [ha, ha, (hLγ i).1, (hLγ j).1, disjoint_image_iff hinj]
      exact hγd hij)
    fun i => by
      obtain ⟨Δ, hΔ, hΔu, hΔi, hΔr⟩ := hγ i
      exact isNullIn_of_image_eq (a i) hΔ (fun w hw => (hup _).2 (hΔu w hw)) hΔi
        (by rw [hΔr, ha, (hLγ i).1])
  have hrims : D.rims = (fun x => s.bicollar (x, 0)) '' ⋃ i, γ i := by
    rw [image_iUnion]
    ext x
    simp only [DiscSystem.rims, mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨Fin.cast e i, ?_⟩
      rw [← (hLγ _).1, ← ha, ← hD]
      exact hi
    · rintro ⟨i, hi⟩
      refine ⟨Fin.cast e.symm i, ?_⟩
      rwa [hD, ha, (hLγ _).1]
  refine ⟨h, D, e, hh, hup, hlow, fun i => (hD i).trans (ha i), ?_, by rw [e]; exact hcard.le⟩
  rw [hz, hrims, ← image_univ, ← image_sdiff hinj, ← compl_eq_univ_sdiff]
  exact hγc.image _ (s.isLocalDiffeomorph.contMDiff.continuous.comp (by fun_prop)).continuousOn

end ComparisonTheorems.SkeinHermitianForm
