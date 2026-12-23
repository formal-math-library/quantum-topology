/-
The kernel of the extension of a surface group read in the punctured surface.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Marking.MappingClass

/-!
# The central extension of a surface group

In the quotient of `π₁(S ∖ p)` by the commutators with the loops that die in `π₁(S)`, these loops
become the powers of the class of a loop round `p`.  This class is central, and in positive genus
it has infinite order, so the extension of `π₁(S)` is one by `ℤ`.

## Main results

* `Checks.PuncturedSurfaceExtension.map_punctureKernel`: the powers of the loop round `p`.
* `Checks.PuncturedSurfaceExtension.zpow_loopClass_injective`: the central `ℤ`.
-/

open FurtherTheory.Faithful.Marking FlatConnection Surface Surface.PunctureMarking Topology
open scoped Manifold ContDiff

noncomputable section

namespace Checks.PuncturedSurfaceExtension

variable {S : Type*} [TopologicalSpace S] {p : S} {q : ({p}ᶜ : Set S)}

/-- The loops that die in `π₁(S)` become central. -/
theorem map_punctureKernel_le_center :
    (punctureKernel p q).map (QuotientGroup.mk' _) ≤ Subgroup.center (PuncturedExtension p q) := by
  rintro _ ⟨z, hz, rfl⟩
  refine Subgroup.mem_center_iff.2 fun x => ?_
  induction x using QuotientGroup.induction_on with
  | H x => exact (commute_mk_of_mem_punctureKernel hz x).symm

/-- **The loops that die in `π₁(S)` become the powers of the loop round the puncture**, the boundary
of a disc about it joined to the base point by a path. -/
theorem map_punctureKernel [T2Space S] [PathConnectedSpace ({p}ᶜ : Set S)]
    {D : EuclideanSpace ℝ (Fin 2) → S} (hD : IsOpenEmbedding D) (h0 : D 0 = p)
    (c : C(Circle, ({p}ᶜ : Set S))) (hc : ∀ z, (c z : S) = D (circlePlane z))
    (δ : Path (c 1) q) : (punctureKernel p q).map (QuotientGroup.mk' _) =
      Subgroup.zpowers (QuotientGroup.mk (loopClass c δ) : PuncturedExtension p q) := by
  refine le_antisymm ?_ (Subgroup.zpowers_le.2 ⟨loopClass c δ, ?_, rfl⟩)
  · rintro _ ⟨z, hz, rfl⟩
    exact mk_mem_zpowers hD h0 c hc δ hz
  · rw [SetLike.mem_coe, punctureKernel_eq_normalClosure hD h0 c hc δ]
    exact Subgroup.subset_normalClosure rfl

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] {g : ℕ}

/-- **The central `ℤ` of the extension**: on a closed oriented surface of positive genus the loop
round the puncture has infinite order in the extension, for every disc about the puncture. -/
theorem zpow_loopClass_injective (Sg : ClosedOriented S g) (hg : 0 < g)
    {D : EuclideanSpace ℝ (Fin 2) → S} (hD : IsOpenEmbedding D) (h0 : D 0 = p)
    (c : C(Circle, ({p}ᶜ : Set S))) (hc : ∀ z, (c z : S) = D (circlePlane z))
    (δ : Path (c 1) q) : Function.Injective fun k : ℤ =>
      (QuotientGroup.mk (loopClass c δ) : PuncturedExtension p q) ^ k := by
  have : T2Space S := Sg.isOfType.isTopologicalManifold.t2Space
  have : PathConnectedSpace ({p}ᶜ : Set S) :=
    (Sg.isOfType.compl_of_closed (Set.finite_singleton p)).pathConnectedSpace
  obtain ⟨μ, D', c', δ', hD', h0', -, hc', hμ⟩ := exists_marking_disc Sg hg p q
  have h := (map_punctureKernel hD' h0' c' hc' δ').symm.trans (map_punctureKernel hD h0 c hc δ)
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 (h ▸ Subgroup.mem_zpowers _)
  refine fun k l hkl => centre_zpow_injective g hg ?_
  have hpow : ∀ m : ℤ, SurfaceGroupExtension.centre g ^ m =
      μ (((QuotientGroup.mk (loopClass c δ) : PuncturedExtension p q) ^ m) ^ i) := fun m => by
    rw [← hμ, ← hi, ← map_zpow, ← zpow_mul, ← zpow_mul, mul_comm]
  exact (hpow k).trans ((congrArg (fun x => μ (x ^ i)) hkl).trans (hpow l).symm)

end Checks.PuncturedSurfaceExtension
