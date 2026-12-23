/-
Maps from the representations of a surface onto a manifold of their conjugacy classes.
-/
import Canon.Bridge.Proofs.Casson.Heegaard.Isotopy.Nearest
import Canon.Other.Proofs.Lemmas.Manifold.Casson.IntersectionUnique
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Class maps of the representations of a surface

A class map is a map from the irreducible representations of a surface, as tuples in `SU(2)`, to a
manifold whose fibres are the conjugacy classes and which locally extends smoothly to the entries
and has local sections with smooth entries.  The irreducible locus of a surface group in trace
coordinates has one.

## Main results

* `Casson.HeegaardLift.IsClassMap.continuous`
* `Casson.HeegaardLift.IsClassMap.exists_section_through`
* `Casson.HeegaardLift.IsClassMap.exists_isCompact_lift`
* `Casson.HeegaardLift.IsClassMap.isCompact_image_inter`
-/

noncomputable section

open Matrix Set Filter Topology Function
open scoped ContDiff Manifold

namespace Casson.HeegaardLift

open Canon Canon.CassonHeegaard
open Canon.CassonHeegaard.Transverse (Entries)

variable {g n : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]

variable (n) in
/-- A map of the irreducible representations of the surface of genus `g` onto `N` whose fibres are
the conjugacy classes, with local smooth extensions to the entries and local smooth sections. -/
structure IsClassMap (q : ↥(surfaceRepresentations g) → N) : Prop where
  /-- The fibres are the conjugacy classes. -/
  eq_iff : ∀ x y : ↥(surfaceRepresentations g), q x = q y ↔ ∃ k, conjugate k x.1 = y.1
  /-- It extends smoothly to the entries near every representation. -/
  exists_extension : ∀ x : ↥(surfaceRepresentations g),
    ∃ O : Set (Entries g), IsOpen O ∧ entries x.1 ∈ O ∧
    ∃ Q : Entries g → N, ContMDiffOn 𝓘(ℝ, Entries g) (𝓡 n) ∞ Q O ∧
      ∀ y : ↥(surfaceRepresentations g), entries y.1 ∈ O → Q (entries y.1) = q y
  /-- Near every class there is a section with smooth entries. -/
  exists_section : ∀ c : N, ∃ O : Set N, IsOpen O ∧ c ∈ O ∧
    ∃ S : N → Entries g, ContMDiffOn (𝓡 n) 𝓘(ℝ, Entries g) ∞ S O ∧
      ∀ d ∈ O, ∃ x : ↥(surfaceRepresentations g), q x = d ∧ entries x.1 = S d

/-- An irreducible representation of the surface has no common centraliser but the scalars. -/
theorem isIrreducibleTuple_of_mem {x : SUTwoTuple (Fin g × Fin 2)}
    (hx : x ∈ surfaceRepresentations g) : CharacterVariety.IsIrreducibleTuple x :=
  Transverse.isIrreducibleTuple_of_comp (e := id) hx.2

/-- Conjugation of the entries by a fixed element, as a linear map. -/
def conjEntries (k : SUTwoGroup) : Entries g →L[ℝ] Entries g :=
  LinearMap.toContinuousLinearMap
    { toFun := fun e p i j => ((k : Matrix (Fin 2) (Fin 2) ℂ) * of (e p) *
        star (k : Matrix (Fin 2) (Fin 2) ℂ)) i j
      map_add' := fun a b => by
        funext p i j
        simp [← Matrix.of_add_of, mul_add, add_mul]
      map_smul' := fun t a => by
        funext p i j
        simp [← Matrix.smul_of] }

/-- Conjugating the entries gives the entries of the conjugate. -/
theorem conjEntries_entries (k : SUTwoGroup) (x : SUTwoTuple (Fin g × Fin 2)) :
    conjEntries k (entries x) = entries (conjugate k x) := by
  funext p i j
  simp only [entries, conjugate, coe_mul, CassonHeegaard.coe_inv]
  rfl

namespace IsClassMap

variable {q : ↥(surfaceRepresentations g) → N} (hq : IsClassMap n q)
include hq

/-- Conjugate representations have one class. -/
theorem apply_eq {x y : ↥(surfaceRepresentations g)} (k : SUTwoGroup)
    (h : conjugate k x.1 = y.1) : q x = q y :=
  (hq.eq_iff x y).2 ⟨k, h⟩

/-- Every class is that of a representation. -/
theorem surjective : Surjective q := fun c => by
  obtain ⟨O, -, hc, S, -, hS⟩ := hq.exists_section c
  obtain ⟨x, hx, -⟩ := hS c hc
  exact ⟨x, hx⟩

/-- A class map is continuous. -/
theorem continuous : Continuous q := continuous_iff_continuousAt.2 fun x => by
  obtain ⟨O, hO, hx, Q, hQ, hQq⟩ := hq.exists_extension x
  have hc : Continuous fun y : ↥(surfaceRepresentations g) => entries y.1 :=
    continuous_tupleEntries.comp continuous_subtype_val
  have hQc : ContinuousAt Q (entries x.1) := hQ.continuousOn.continuousAt (hO.mem_nhds hx)
  refine (ContinuousAt.comp (g := Q) (f := fun y : ↥(surfaceRepresentations g) => entries y.1)
    hQc hc.continuousAt).congr ?_
  filter_upwards [(hO.preimage hc).mem_nhds hx] with y hy
  exact hQq y hy

/-- A smooth local section through a given representation. -/
theorem exists_section_through (x : ↥(surfaceRepresentations g)) :
    ∃ O : Set N, IsOpen O ∧ q x ∈ O ∧
      ∃ S : N → Entries g, ContMDiffOn (𝓡 n) 𝓘(ℝ, Entries g) ∞ S O ∧ S (q x) = entries x.1 ∧
        ∀ d ∈ O, ∃ y, q y = d ∧ entries y.1 = S d := by
  obtain ⟨O, hO, hc, S, hS, hSq⟩ := hq.exists_section (q x)
  obtain ⟨y, hy, hyS⟩ := hSq _ hc
  obtain ⟨k, hk⟩ := (hq.eq_iff y x).1 hy
  refine ⟨O, hO, hc, fun d => conjEntries k (S d),
    (conjEntries k).contDiff.contMDiff.comp_contMDiffOn hS, ?_, fun d hd => ?_⟩
  · simp only [← hyS, conjEntries_entries, hk]
  · obtain ⟨z, hz, hzS⟩ := hSq d hd
    refine ⟨⟨conjugate k z.1, CassonHeegaard.conjugate_mem z.2 k⟩, ?_,
      by simp only [← hzS, conjEntries_entries]⟩
    exact (hq.apply_eq k rfl).symm.trans hz

/-- A compact set of classes has all its representations in a compact set. -/
theorem exists_isCompact_lift {K : Set N} (hK : IsCompact K) :
    ∃ C ⊆ surfaceRepresentations g, IsCompact C ∧ ∀ x, q x ∈ K → x.1 ∈ C := by
  have := CharacterVariety.compactSpace_suTwo
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) N
  choose O hO hcO S hS hSq using hq.exists_section
  choose L hL hLO hLc using fun c => local_compact_nhds ((hO c).mem_nhds (hcO c))
  obtain ⟨T, -, hT⟩ := hK.elim_nhds_subcover L fun c _ => hL c
  let A : N → Set (SUTwoTuple (Fin g × Fin 2)) := fun c => entries ⁻¹' (S c '' L c)
  have hA : ∀ c, IsCompact (A c) := fun c =>
    ((((hLc c).image_of_continuousOn ((hS c).continuousOn.mono (hLO c))).isClosed).preimage
      continuous_tupleEntries).isCompact
  have hAs : ∀ c, A c ⊆ surfaceRepresentations g := by
    rintro c x ⟨d, hd, hdx⟩
    obtain ⟨y, -, hyS⟩ := hSq c d (hLO c hd)
    have e : x = y.1 := funext fun i => Subtype.ext (Matrix.ext fun r s =>
      congrFun (congrFun (congrFun (hdx.symm.trans hyS.symm) i) r) s)
    rw [e]
    exact y.2
  refine ⟨⋃ c ∈ T, (fun z : SUTwoTuple (Fin g × Fin 2) × SUTwoGroup => conjugate z.2 z.1) ''
      (A c ×ˢ Set.univ), ?_, T.isCompact_biUnion fun c _ =>
        ((hA c).prod isCompact_univ).image continuous_conjugate, fun x hx => ?_⟩
  · simp only [iUnion_subset_iff]
    rintro c - _ ⟨⟨z, k⟩, ⟨hz, -⟩, rfl⟩
    exact CassonHeegaard.conjugate_mem (hAs c hz) k
  · obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 (hT hx)
    obtain ⟨y, hy, hyS⟩ := hSq c (q x) (hLO c hxc)
    obtain ⟨k, hk⟩ := (hq.eq_iff y x).1 hy
    exact mem_iUnion₂.2 ⟨c, hc, (y.1, k), ⟨⟨q x, hxc, hyS.symm⟩, mem_univ _⟩, hk⟩

/-- If two conjugation invariant sets of representations meet in a compact set, so do their
images. -/
theorem isCompact_image_inter {A B : Set (SUTwoTuple (Fin g × Fin 2))}
    (hB : ∀ x ∈ B, ∀ k, conjugate k x ∈ B) (hAs : A ⊆ surfaceRepresentations g)
    (hAB : IsCompact (A ∩ B)) :
    IsCompact (q '' (Subtype.val ⁻¹' A) ∩ q '' (Subtype.val ⁻¹' B)) := by
  have hc : IsCompact (Subtype.val ⁻¹' (A ∩ B) : Set ↥(surfaceRepresentations g)) := by
    rw [Topology.IsInducing.subtypeVal.isCompact_iff, image_preimage_eq_inter_range,
      Subtype.range_coe, inter_eq_left.2 fun x hx => hAs hx.1]
    exact hAB
  convert hc.image hq.continuous using 1
  refine Subset.antisymm ?_ fun c ⟨x, hx, hxc⟩ => ⟨⟨x, hx.1, hxc⟩, x, hx.2, hxc⟩
  rintro c ⟨⟨x, hx, rfl⟩, y, hy, hyx⟩
  obtain ⟨k, hk⟩ := (hq.eq_iff y x).1 hyx
  have hxB : x.1 ∈ B := by
    rw [← hk]
    exact hB _ hy k
  exact ⟨x, ⟨hx, hxB⟩, rfl⟩

end IsClassMap

end Casson.HeegaardLift

end
