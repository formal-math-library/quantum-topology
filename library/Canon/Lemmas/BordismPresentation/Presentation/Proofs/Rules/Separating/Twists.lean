/-
A side of a separating curve with the twists of a system, and what they give on the capped side.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.Generation
import Canon.Bridge.Proofs.Surface.DehnLickorish.PushesTop
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Separating.Component

/-!
# The capped group on a side with the twists of a system

On a capped side let the twists about the lifts of a Humphries system off the new point, and about
the lift of the lower parallel of a band through that point whose upper parallel is the first curve
of the system, lie in a subgroup. Then every diffeomorphism of the side fixing the point extends
into the capped group: the twists of the system give every class, and the chain every push.

## Main definitions

* `BordismPresentation.Separating.SideTwists C H p`: such a system on the component of `p`.

## Main results

* `BordismPresentation.Separating.SideTwists.pushes_eq_top`: all loops at the point are pushes.
* `BordismPresentation.Separating.SideTwists.extend_mem_cappedGroup`: the extension.
-/

noncomputable section

open Set Function Filter Canon
open scoped Topology ContDiff Manifold unitInterval
open Homeomorph (fixing IsotopicThrough)
open Surface (humphriesIndices humphriesMeets)
open Surface.DehnLickorish (puncturedAt punctureGroup pushes)
open Canon.Band renaming twistClass → bandClass

namespace BordismPresentation.Separating

variable {S : ClosedOrientedManifold 2} {γ : SimpleClosedCurve (𝓡 2) S.carrier}
  (C : γ.CutAndCap) (H : Subgroup (MappingClassGroup S.orientation (∅ : Set S.carrier)))
  (p : C.surface.carrier)

/-- The twists about every band with core the lift of `s` are in `H`. -/
def HasTwists (s : Set (side C p).carrier) : Prop :=
  ∀ (b : ℝ × ℝ → S.carrier) (hb : IsAnnularBand (𝓡 2) b),
    range (fun x : ℝ => b (x, 0)) = C.invFun '' (incl C p '' s) →
      bandClass S.orientation hb 1 ∈ H

/-- A system on the capped side of `p` whose twists lie in `H`: the curves of a Humphries system
off `p`, a band through `p` with the first of them as a parallel, and a point off all of these. -/
structure SideTwists where
  /-- The genus of the side. -/
  genus : ℕ
  /-- The genus is positive. -/
  one_le_genus : 1 ≤ genus
  /-- The side has this genus. -/
  isSurfaceOfType : IsSurfaceOfType genus 0 (side C p).carrier
  /-- The curves. -/
  curve : ℕ → SimpleClosedCurve (𝓡 2) (side C p).carrier
  /-- The pairs of the pattern cross once. -/
  meets : ∀ i ∈ humphriesIndices genus, ∀ j ∈ humphriesIndices genus, humphriesMeets i j →
    (curve i).IsTransverse (curve j) ∧ ((curve i).range ∩ (curve j).range).ncard = 1
  /-- The other pairs are disjoint. -/
  disjoint : ∀ i ∈ humphriesIndices genus, ∀ j ∈ humphriesIndices genus, i ≠ j →
    ¬ humphriesMeets i j → Disjoint (curve i).range (curve j).range
  /-- The curves miss the point. -/
  notMem_curve : ∀ i ∈ humphriesIndices genus, sidePoint C p ∉ (curve i).range
  /-- The twists about the curves are in the subgroup. -/
  hasTwists_curve : ∀ i ∈ humphriesIndices genus, HasTwists C H p (curve i).range
  /-- The band through the point. -/
  band : ℝ × ℝ → (side C p).carrier
  /-- It is a band. -/
  isAnnularBand_band : IsAnnularBand (𝓡 2) band
  /-- It runs through the point. -/
  band_zero : band (0, 0) = sidePoint C p
  /-- Its upper parallel is the first curve. -/
  range_band_one : (range fun t : ℝ => band (t, 1)) = (curve 1).range
  /-- The twists about the lower parallel are in the subgroup. -/
  hasTwists_lower : HasTwists C H p (range fun t : ℝ => band (t, -1))
  /-- The point off the band and the chain. -/
  far : (side C p).carrier
  /-- It is off the band. -/
  far_notMem_band : far ∉ range band
  /-- It is off the chain. -/
  far_notMem_chain : ∀ i, 1 ≤ i → i ≤ 2 * genus → far ∉ (curve i).range
  /-- The parameter where the path ends. -/
  shift : ℝ
  /-- The path to the upper parallel. -/
  path : Path ((0 : ℝ), (0 : ℝ)) (shift, 1)
  /-- It avoids the later curves of the chain. -/
  path_avoids : ∀ t, ∀ j, 2 ≤ j → j ≤ 2 * genus → band (path t) ∉ (curve j).range

/-- The homeomorphisms of a side whose extensions lie in the capped group. -/
def sideGroup : Subgroup ((side C p).carrier ≃ₜ (side C p).carrier) :=
  (C.cappedGroup H).comap (extend C p)

variable {C H p}

/-- The side group fixes the point, if it is a new point. -/
theorem sideGroup_le_fixing (hpc : p ∈ C.centres) : sideGroup C H p ≤ fixing {sidePoint C p} := by
  intro u hu z hz
  obtain rfl := mem_singleton_iff.1 hz
  have h := SimpleClosedCurve.CutAndCap.cappedGroup_le_fixing hu p hpc
  exact injective_incl ((extend_apply_incl u (sidePoint C p)).symm.trans h)

/-- The twist along a band is in the side group if its middle misses the point and the twists
about its core are in `H`. -/
theorem twistHomeomorph_mem_sideGroup
    (hp : ∀ z ∈ C.centres, z ∈ connectedComponent p → z = p)
    {b : ℝ × ℝ → (side C p).carrier} (hb : IsAnnularBand (𝓡 2) b)
    (hoff : ∀ q : ℝ × ℝ, |q.2| ≤ 1 / 2 → b q ≠ sidePoint C p)
    {s : Set (side C p).carrier} (hs : (range fun x : ℝ => b (x, 0)) = s)
    (hH : HasTwists C H p s) : Band.twistHomeomorph hb 1 ∈ sideGroup C H p := by
  show extend C p _ ∈ C.cappedGroup H
  rw [extend_twistHomeomorph hb 1]
  refine SimpleClosedCurve.CutAndCap.twistHomeomorph_mem_cappedGroup _
    (fun q hq hc => hoff q hq (injective_incl ?_)) fun e he hr => hH e he (hr.trans ?_)
  · exact hp _ hc (b q).2
  · rw [← hs, ← range_comp, ← range_comp]
    rfl

/-- An isotopy fixing the point keeps the side group. -/
theorem mem_sideGroup_of_isotopicThrough
    (hp : ∀ z ∈ C.centres, z ∈ connectedComponent p → z = p)
    {u v : (side C p).carrier ≃ₜ (side C p).carrier}
    (h : IsotopicThrough (fixing {sidePoint C p}) u v) (hv : v ∈ sideGroup C H p) :
    u ∈ sideGroup C H p := by
  obtain ⟨f, hf, hvf⟩ := hv
  exact ⟨f, hf, (isotopicThrough_extend hp h).trans hvf⟩

namespace SideTwists

variable (D : SideTwists C H p)

/-- The labels of the chain. -/
theorem mem_humphriesIndices {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ 2 * D.genus) :
    i ∈ humphriesIndices D.genus := by
  unfold humphriesIndices; split <;> simp <;> omega

/-- The chain of the system. -/
theorem isTransverseChain : Canon.IsTransverseChain D.curve (2 * D.genus) :=
  ⟨fun i h1 h2 => (D.meets i (D.mem_humphriesIndices h1 (by omega)) (i + 1)
      (D.mem_humphriesIndices (by omega) h2) (.inl ⟨h1, rfl⟩)).1,
    fun i h1 h2 => (D.meets i (D.mem_humphriesIndices h1 (by omega)) (i + 1)
      (D.mem_humphriesIndices (by omega) h2) (.inl ⟨h1, rfl⟩)).2,
    fun i j h1 h2 h3 => D.disjoint i (D.mem_humphriesIndices h1 (by omega)) j
      (D.mem_humphriesIndices (by omega) h3) (by omega) (by unfold humphriesMeets; omega)⟩

include D in
/-- All loops at the point are pushes of the side group. -/
theorem pushes_eq_top (hp : ∀ z ∈ C.centres, z ∈ connectedComponent p → z = p) :
    pushes (sideGroup C H p) (sidePoint C p) = ⊤ := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) (side C p).carrier
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) (side C p).carrier
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) (side C p).carrier
  have : PathConnectedSpace (side C p).carrier := pathConnectedSpace_iff_connectedSpace.2
    inferInstance
  have hcard : homTwoCard (side C p).carrier = 2 ^ (2 * D.genus) := by
    obtain ⟨φ, -⟩ := StandardSurface.exists_diffeomorph_of_isSurfaceOfType (side C p)
      D.isSurfaceOfType
    exact (homTwoCard_congr φ.toHomeomorph).trans (StandardSurface.homTwoCard_surface D.genus)
  have hne : sidePoint C p ≠ D.far := fun h => D.far_notMem_band ⟨_, D.band_zero.trans h⟩
  have hoffs : ∀ u : ℝ × ℝ, u.2 ≠ 0 → D.band u ≠ sidePoint C p := fun u hu h =>
    hu (D.isAnnularBand_band.injective_mod u (0, 0) (h.trans D.band_zero.symm)).1
  let y : puncturedAt D.far := ⟨sidePoint C p, hne⟩
  have htop : pushes (punctureGroup D.far (sideGroup C H p)) y = ⊤ := by
    refine Surface.DehnLickorish.pushes_punctureGroup_eq_top D.isTransverseChain D.one_le_genus
      hcard ?_ ?_ D.isAnnularBand_band D.band_zero D.far_notMem_band D.range_band_one D.path
      D.path_avoids ?_ ?_ (fun i h1 h2 b hb hbr hbc => ?_) rfl
    · intro hmem
      obtain ⟨i, h1, h2, hi⟩ := Canon.mem_chainSupport.1 hmem
      exact D.far_notMem_chain i h1 h2 hi
    · intro hmem
      obtain ⟨i, h1, h2, hi⟩ := Canon.mem_chainSupport.1 hmem
      exact D.notMem_curve i (D.mem_humphriesIndices h1 h2) hi
    · refine twistHomeomorph_mem_sideGroup hp _ (fun u hu =>
        hoffs _ (show u.2 + 1 ≠ 0 by linarith [(abs_le.1 hu).1])) ?_
        (D.hasTwists_curve 1 (D.mem_humphriesIndices le_rfl (by linarith [D.one_le_genus])))
      simpa using D.range_band_one
    · refine twistHomeomorph_mem_sideGroup hp _ (fun u hu =>
        hoffs _ (show u.2 + -1 ≠ 0 by linarith [(abs_le.1 hu).2])) ?_ D.hasTwists_lower
      simp
    · exact twistHomeomorph_mem_sideGroup hp hb (fun u _ hu => hbr ⟨u, rfl⟩ (.inl hu)) hbc
        (D.hasTwists_curve i (D.mem_humphriesIndices h1 h2))
  have hsurj := (isPathConnected_compl_finite_and_surjective
    (isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
      (manifoldInterior_eq_univ_of_chartedSpace (M := (side C p).carrier)))
    (finite_singleton D.far)
    (by rw [manifoldInterior_eq_univ_of_chartedSpace]; exact subset_univ _)).2 ⟨y, y.2⟩
  refine eq_top_iff.2 fun δ _ => ?_
  obtain ⟨δ', rfl⟩ := hsurj δ
  exact Surface.DehnLickorish.map_mem_pushes (p := D.far) (y := y) (htop ▸ Subgroup.mem_top δ')

include D in
/-- **The extension.** A diffeomorphism of the side fixing the point extends into the capped
group. -/
theorem extend_mem_cappedGroup (hpc : p ∈ C.centres)
    (hp : ∀ z ∈ C.centres, z ∈ connectedComponent p → z = p)
    (u : markedDiffeomorphismGroup (side C p).orientation (∅ : Set (side C p).carrier))
    (hu : (u : (side C p).carrier ≃ₜ (side C p).carrier) ∈ fixing {sidePoint C p}) :
    extend C p u ∈ C.cappedGroup H := by
  let o := (side C p).orientation
  -- every class comes from the side group
  let K : Subgroup (MappingClassGroup o (∅ : Set (side C p).carrier)) :=
    ((sideGroup C H p).comap (markedDiffeomorphismGroup o ∅).subtype).map
      (MappingClassGroup.mk o ∅)
  have hK : K = ⊤ := by
    refine Surface.DehnLickorish.eq_top_of_system D.one_le_genus D.isSurfaceOfType K D.curve
      D.meets D.disjoint fun i hi b hb _ hr => ?_
    obtain ⟨r, hr0, hrm⟩ := hb.exists_pos_forall_strip_mem isClosed_singleton.isOpen_compl
      (fun x h => D.notMem_curve i hi (hr ▸ ⟨x, mem_singleton_iff.1 h⟩) :
        ∀ x : ℝ, b (x, 0) ∈ ({sidePoint C p}ᶜ : Set (side C p).carrier))
    have hσ : ContDiff ℝ ∞ (squeezeLine r) := contDiff_squeezeLine r
    have hσ' : ∀ y, 0 < deriv (squeezeLine r) y := fun y => by
      rw [show squeezeLine r = fun s => r * (2 / Real.pi) * Real.arctan s from rfl,
        ((Real.hasDerivAt_arctan y).const_mul (r * (2 / Real.pi))).deriv]
      have := Real.pi_pos
      positivity
    have hid : ∀ x : ℝ, 0 < deriv id x := fun x => by simp
    have hb' := Band.isAnnularBand_comp_prod hb (u := id) contDiff_id (fun _ => rfl) hid hσ hσ'
    refine ⟨Band.twistDiffeo o hb' 1, twistHomeomorph_mem_sideGroup hp hb'
      (fun q _ => hrm q.1 _ (abs_squeezeLine_lt hr0 q.2).le) ?_ (D.hasTwists_curve i hi), ?_⟩
    · simpa [squeezeLine_zero] using hr
    · exact (Band.twistClass_comp_prod hb contDiff_id (fun _ => rfl) hid hσ hσ' hb' 1).symm
  obtain ⟨g, hg, hgu⟩ := Subgroup.mem_map.1
    (hK ▸ Subgroup.mem_top (MappingClassGroup.mk o ∅ u) : MappingClassGroup.mk o ∅ u ∈ K)
  replace hg : (g : (side C p).carrier ≃ₜ (side C p).carrier) ∈ sideGroup C H p := hg
  set k := g⁻¹ * u with hk
  have hk1 : MappingClassGroup.mk o ∅ k = 1 := by rw [hk, map_mul, map_inv, hgu, inv_mul_cancel]
  have hkp : (k : (side C p).carrier ≃ₜ (side C p).carrier) ∈ fixing {sidePoint C p} :=
    mul_mem (inv_mem (sideGroup_le_fixing hpc hg)) hu
  suffices hkmem : (k : (side C p).carrier ≃ₜ (side C p).carrier) ∈ sideGroup C H p by
    have := (sideGroup C H p).mul_mem hg hkmem
    rwa [← Subgroup.coe_mul, hk, mul_inv_cancel_left] at this
  have hiso : IsotopicThrough ⊤ (k : (side C p).carrier ≃ₜ (side C p).carrier) 1 := by
    obtain ⟨F, G, hF, hG, hGF, hFG, -, hF0, hF1⟩ := MappingClassGroup.mk_eq_one_iff.1 hk1
    refine Homeomorph.isotopicThrough_iff.2 ⟨⟨fun q => F (1 - (q.1 : ℝ), q.2),
      hF.continuous.comp ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).prodMk
        continuous_snd)⟩, fun x => by simpa using hF1 x, fun x => by simpa using hF0 x,
      fun t => ⟨⟨⟨fun x => F (1 - (t : ℝ), x), fun x => G (1 - (t : ℝ), x), fun x => hGF _ x,
          fun x => hFG _ x⟩,
        hF.continuous.comp (continuous_const.prodMk continuous_id),
        hG.continuous.comp (continuous_const.prodMk continuous_id)⟩, Subgroup.mem_top _,
        fun x => rfl⟩⟩
  -- pushing the point
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) (side C p).carrier
  obtain ⟨F, hF, hFG, hF0, hF1, q, hq⟩ :=
    Surface.exists_track_of_isotopicThrough_one hiso (hkp (sidePoint C p) rfl)
  obtain ⟨F', hF', hF0', hF1', q', hq', hqq⟩ :=
    show FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q) ∈
      pushes (sideGroup C H p) (sidePoint C p) from D.pushes_eq_top hp ▸ Subgroup.mem_top _
  have hi := Surface.isotopicThrough_fixing_of_homotopic_tracks
    (o := Manifold.Orientation.ofOther o) (G := ⊤) le_top
    (fun _ _ _ _ => BoundarylessManifold.isInteriorPoint)
    BoundarylessManifold.isInteriorPoint hF hFG hF0 hF' (fun _ => trivial) hF0' hq hq'
    (FundamentalGroup.fromPath_mk_eq_iff.1 hqq).symm
  rw [top_inf_eq, hF1] at hi
  exact mem_sideGroup_of_isotopicThrough hp hi hF1'

end SideTwists

end BordismPresentation.Separating
