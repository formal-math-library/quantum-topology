/-
The space of the maps of the disk into the symmetric product of a pointed diagram, and its
non-constant holomorphic disks under translation.
-/
import Canon.FloerAnalysis.Diagram
import Canon.FloerAnalysis.Translation
import Canon.HeegaardFloer.Holomorphic.Moduli
import Canon.Lemmas.FloerAnalysis.TR.TranslationAction
import Canon.Lemmas.HeegaardFloer.CauchyRiemann
import Canon.Lemmas.HeegaardFloer.StripMap
import Canon.Lemmas.HeegaardFloer.WhitneyTranslation
import Canon.Lemmas.SymmetricProduct.Topology
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# The topology of the spaces of holomorphic disks

The symmetric product of the surface of a pointed diagram is compact, Hausdorff and second
countable, so the spaces of its disks with the topology of uniform convergence are Hausdorff and
second countable.  The translations preserve the non-constant disks of every moduli space and act
on them freely and properly.

## Main results

* `FloerAnalysis.secondCountableTopology_diskMaps`
* `FloerAnalysis.translate_mem_moduliSpace`, `FloerAnalysis.translate_free`,
  `FloerAnalysis.isProperMap_translate`
-/

open Metric Set Topology
open scoped Manifold ContDiff

namespace FloerAnalysis

/-- The symmetric product of the surface of a pointed diagram is compact. -/
theorem compactSpace_symmetricProduct (D : PointedDiagram) :
    CompactSpace (SymmetricProductSpace D.Surface D.d) := by
  refine ⟨?_⟩
  rw [← SymmetricProductSpace.mk_surjective.range_eq]
  exact isCompact_range SymmetricProductSpace.isOpenQuotientMap_mk.continuous

/-- The symmetric product of the surface of a pointed diagram is second countable. -/
theorem secondCountableTopology_symmetricProduct (D : PointedDiagram) :
    SecondCountableTopology (SymmetricProductSpace D.Surface D.d) :=
  have := compactSpace_symmetricProduct D
  ChartedSpace.secondCountable_of_sigmaCompact (Fin D.d → ℂ) _

/-- The maps of the closed disk into the symmetric product of a pointed diagram form a second
countable space for uniform convergence. -/
theorem secondCountableTopology_diskMaps (D : PointedDiagram) :
    SecondCountableTopology C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) :=
  have := secondCountableTopology_symmetricProduct D
  inferInstance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] {J : ℝ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p}
  {Tα Tβ : Set X} {x y : X} {φ : HeegaardFloer.WhitneyClass Tα Tβ x y}

/-- A translate of a disk is the composite with the translation of the disk. -/
theorem translate_eq_comp_diskShift (τ : ℝ) (u : C(closedBall (0 : ℂ) 1, X)) :
    translate τ u = u.comp (diskShift τ) :=
  rfl

omit [IsManifold I ∞ X] in
/-- On the open disk a translate of a holomorphic disk is holomorphic: the translations of the
strip preserve the equation `∂u/∂s + J_s ∂u/∂t = 0`. -/
theorem isHolomorphicDisk_translate
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (p : X) (v : TangentSpace I p), J s p (J s p v) = -v)
    {u : C(closedBall (0 : ℂ) 1, X)} (hu : HeegaardFloer.IsHolomorphicDisk I J u) (τ : ℝ) :
    HeegaardFloer.IsHolomorphicDisk I J (translate τ u) := by
  obtain ⟨hs, heq⟩ := hu
  set c := shiftParam τ
  have hc : |c| < 1 := abs_shiftParam_lt τ
  have hmaps : MapsTo (HeegaardFloer.diskTranslationFun c) (ball (0 : ℂ) 1) (ball 0 1) :=
    fun z hz => mem_ball_zero_iff.2
      (HeegaardFloer.norm_diskTranslationFun_lt hc (mem_ball_zero_iff.1 hz))
  have hext : ∀ z ∈ ball (0 : ℂ) 1, HeegaardFloer.diskExtension (translate τ u) z =
      HeegaardFloer.diskExtension u (HeegaardFloer.diskTranslationFun c z) := fun z hz => by
    rw [HeegaardFloer.diskExtension, HeegaardFloer.diskExtension,
      dif_pos (ball_subset_closedBall hz), dif_pos (ball_subset_closedBall (hmaps hz))]
    rfl
  have hder : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt (HeegaardFloer.diskTranslationFun c)
      ((1 - c ^ 2) / (1 + Complex.I * c * z) ^ 2) z := fun z hz =>
    HeegaardFloer.hasDerivAt_diskTranslationFun c
      (HeegaardFloer.one_add_I_mul_ne_zero hc (mem_ball_zero_iff.1 hz).le)
  have hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (HeegaardFloer.diskTranslationFun c) (ball 0 1) :=
    ((DifferentiableOn.contDiffOn (fun z hz =>
      (hder z hz).differentiableAt.differentiableWithinAt) isOpen_ball).restrict_scalars
        ℝ).contMDiffOn
  refine ⟨(hs.comp hsm hmaps).congr hext, fun z hz => ?_⟩
  have hev : HeegaardFloer.diskExtension (translate τ u) =ᶠ[𝓝 z]
      HeegaardFloer.diskExtension u ∘ HeegaardFloer.diskTranslationFun c :=
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hext
  rw [hev.mfderiv_eq, hext z hz]
  have hf : MDifferentiableAt 𝓘(ℝ, ℂ) I (HeegaardFloer.diskExtension u)
      (HeegaardFloer.diskTranslationFun c z) :=
    (hs.contMDiffAt (isOpen_ball.mem_nhds (hmaps hz))).mdifferentiableAt (by simp)
  have hsc : HeegaardFloer.stripCoordinate (HeegaardFloer.diskTranslationFun c z) =
      HeegaardFloer.stripCoordinate z := by
    rw [HeegaardFloer.stripCoordinate, HeegaardFloer.stripCoordinate,
      HeegaardFloer.arg_diskTranslationFun hc (mem_ball_zero_iff.1 hz).le]
  have hmem : HeegaardFloer.stripCoordinate z ∈ Icc (0 : ℝ) 1 := by
    have h := mem_ball_zero_iff.1 hz
    rw [show HeegaardFloer.stripCoordinate z = (HeegaardFloer.stripInv z).re from
      (HeegaardFloer.re_stripInv z).symm]
    exact ⟨(HeegaardFloer.re_stripInv_pos h).le,
      (HeegaardFloer.re_stripInv_lt_one h).le⟩
  have h := heq _ (hmaps hz)
  rw [hsc] at h
  exact HeegaardFloer.mfderiv_comp_I_eq
    (j := J (HeegaardFloer.stripCoordinate z) _) (hJ _ hmem _) hf (hder z hz) h

/-- Translations preserve every moduli space. -/
theorem translate_mem_moduliSpace {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : u ∈ HeegaardFloer.moduliSpace I J Tα Tβ x y φ) (τ : ℝ) :
    translate τ u ∈ HeegaardFloer.moduliSpace I J Tα Tβ x y φ := by
  obtain ⟨hJ, hw, hφ, hhol⟩ := hu
  exact ⟨hJ, hw.comp_diskTranslation (abs_shiftParam_lt τ),
    (hw.whitneyClass_mk_comp_diskTranslation (abs_shiftParam_lt τ)).trans hφ,
    isHolomorphicDisk_translate hJ.1 hhol τ⟩

/-- A translate of a non-constant map is not constant. -/
theorem exists_translate_ne {u : C(closedBall (0 : ℂ) 1, X)} (hu : ∃ z z', u z ≠ u z') (τ : ℝ) :
    ∃ z z', translate τ u z ≠ translate τ u z' := by
  obtain ⟨z, z', h⟩ := hu
  refine ⟨diskShift (-τ) z, diskShift (-τ) z', ?_⟩
  have he : ∀ w, translate τ u (diskShift (-τ) w) = u w := fun w => by
    rw [translate_eq_comp_diskShift, ContinuousMap.comp_apply, ← ContinuousMap.comp_apply
      (f := diskShift τ), ← diskShift_add, add_neg_cancel, diskShift_zero, ContinuousMap.id_apply]
  rwa [he, he]

/-- A non-constant map is fixed by no translation but the trivial one. -/
theorem translate_free [T2Space X] {u : C(closedBall (0 : ℂ) 1, X)} (hu : ∃ z z', u z ≠ u z')
    {τ : ℝ} (h : translate τ u = u) : τ = 0 :=
  eq_zero_of_comp_diskShift_eq hu h

/-- On an invariant set of non-constant maps the translations act properly. -/
theorem isProperMap_translate [T2Space X] {M : Set C(closedBall (0 : ℂ) 1, X)}
    (hM : ∀ u ∈ M, ∃ z z', u z ≠ u z') (hinv : ∀ τ, ∀ u ∈ M, translate τ u ∈ M) :
    IsProperMap fun p : ℝ × M =>
      ((⟨translate p.1 (p.2 : C(closedBall (0 : ℂ) 1, X)), hinv p.1 _ p.2.2⟩ : M), p.2) :=
  isProperMap_comp_diskShift hM hinv

end FloerAnalysis
