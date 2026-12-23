import Canon.Geometry.Manifold.GeometricStructure.Pseudogroup
import Canon.Geometry.Hyperbolic.DehnSurgery

/-!
# Local isometries of hyperbolic space

Hyperbolic `n`-space is modelled here by the hyperboloid `SpaceForm.quadricSheet .neg n`. This file
defines the structure groupoid of its local isometries, which supplies the gluing maps of
hyperbolic manifolds and the transverse structure of hyperbolic foliations, and the group of its
global isometries.

## Main definitions

* `SpaceForm.localIsometries n`: the structure groupoid of local isometries of hyperbolic
  `n`-space. It is closed under restriction.
* `SpaceForm.isometryGroup n`: the group of isometries of hyperbolic `n`-space.
-/

open Set Filter Topology

namespace SpaceForm

variable (n : ℕ)

/-- Local isometries between subsets of hyperbolic `n`-space, as a pregroupoid on the upper sheet
of the hyperboloid in `ℝ^(n+1)`. Membership of `φ` on `S` means that `φ` is continuous on `S` and
that each point of `S` has a neighbourhood on which `φ` preserves the Lorentz form of the
difference of two points, hence their hyperbolic distance. -/
def localIsometryPregroupoid :
    Pregroupoid (quadricSheet .neg n) where
  property φ S := ContinuousOn φ S ∧ ∀ c ∈ S, ∃ N ∈ 𝓝 c, ∀ a ∈ N ∩ S, ∀ b ∈ N ∩ S,
    metricForm .neg n ((φ a : Fin (n + 1) → ℝ) - φ b) = metricForm .neg n
      ((a : Fin (n + 1) → ℝ) - b)
  comp {φ χ S T} hφ hχ hS _ _ := by
    refine ⟨hχ.1.comp (hφ.1.mono inter_subset_left) (fun _ h => h.2), fun c hc => ?_⟩
    obtain ⟨N, hN, isoφ⟩ := hφ.2 c hc.1
    obtain ⟨M, hM, isoχ⟩ := hχ.2 (φ c) hc.2
    have back : φ ⁻¹' M ∈ 𝓝 c :=
      (hφ.1.continuousAt (hS.mem_nhds hc.1)).preimage_mem_nhds hM
    refine ⟨N ∩ φ ⁻¹' M, inter_mem hN back, fun a ha b hb => ?_⟩
    have outer := isoχ (φ a) ⟨ha.1.2, ha.2.2⟩ (φ b) ⟨hb.1.2, hb.2.2⟩
    have inner := isoφ a ⟨ha.1.1, ha.2.1⟩ b ⟨hb.1.1, hb.2.1⟩
    exact outer.trans inner
  id_mem := by
    exact ⟨continuousOn_id, fun _ _ => ⟨univ, univ_mem, fun _ _ _ _ => rfl⟩⟩
  locality {φ S} hS cover := by
    refine ⟨fun c hc => ?_, fun c hc => ?_⟩
    · obtain ⟨W, openW, cW, cont, -⟩ := cover c hc
      have near : S ∩ W ∈ 𝓝 c := (hS.inter openW).mem_nhds ⟨hc, cW⟩
      exact (cont.continuousAt near).continuousWithinAt
    · obtain ⟨W, openW, cW, -, iso⟩ := cover c hc
      obtain ⟨N, hN, isoN⟩ := iso c ⟨hc, cW⟩
      exact ⟨N ∩ W, inter_mem hN (openW.mem_nhds cW), fun a ha b hb =>
        isoN a ⟨ha.1.1, ha.2, ha.1.2⟩ b ⟨hb.1.1, hb.2, hb.1.2⟩⟩
  congr {φ χ S} _ agree hφ := by
    refine ⟨hφ.1.congr agree, fun c hc => ?_⟩
    obtain ⟨N, hN, isoN⟩ := hφ.2 c hc
    refine ⟨N, hN, fun a ha b hb => ?_⟩
    rw [agree a ha.2, agree b hb.2]
    exact isoN a ha b hb

/-- The structure groupoid of local isometries of hyperbolic `n`-space: homeomorphisms between open
subsets of the hyperboloid that locally preserve the Lorentz form of differences, as do their
inverses. -/
def localIsometries : StructureGroupoid (quadricSheet .neg n) :=
  Pregroupoid.groupoid (localIsometryPregroupoid n)

/-- A local isometry of hyperbolic space remains one when restricted to an open set. -/
instance localIsometries.closedUnderRestriction :
    ClosedUnderRestriction (localIsometries n) :=
  ⟨fun {ψ} hψ O _ => by
    have shrink : ∀ (φ : quadricSheet .neg n → quadricSheet .neg n)
        (S T : Set (quadricSheet .neg n)), T ⊆ S →
          (localIsometryPregroupoid n).property φ S →
            (localIsometryPregroupoid n).property φ T := by
      rintro φ S T sub ⟨cont, iso⟩
      refine ⟨cont.mono sub, fun c hc => ?_⟩
      obtain ⟨N, hN, isoN⟩ := iso c (sub hc)
      exact ⟨N, hN, fun a ha b hb => isoN a ⟨ha.1, sub ha.2⟩ b ⟨hb.1, sub hb.2⟩⟩
    obtain ⟨forth, back⟩ := mem_groupoid_of_pregroupoid.1 hψ
    refine mem_groupoid_of_pregroupoid.2 ⟨shrink _ _ _ ?_ forth, shrink _ _ _ ?_ back⟩
    · rw [ψ.restr_source]
      exact inter_subset_left
    · rw [ψ.restr_target]
      exact inter_subset_left⟩

/-- The group of isometries of hyperbolic `n`-space: those permutations of the hyperboloid that
preserve the Lorentz form of the difference of every two points. -/
def isometryGroup :
    Subgroup (Equiv.Perm (quadricSheet .neg n)) where
  carrier := {σ | ∀ a b, metricForm .neg n ((σ a : Fin (n + 1) → ℝ) - σ b) =
    metricForm .neg n ((a : Fin (n + 1) → ℝ) - b)}
  one_mem' _ _ := rfl
  mul_mem' {_ τ} hσ hτ a b := (hσ (τ a) (τ b)).trans (hτ a b)
  inv_mem' {σ} hσ a b := by
    have cancel : ∀ c, σ (σ⁻¹ c) = c := fun c => σ.apply_symm_apply c
    have moved := hσ (σ⁻¹ a) (σ⁻¹ b)
    simpa only [cancel] using moved.symm

end SpaceForm
