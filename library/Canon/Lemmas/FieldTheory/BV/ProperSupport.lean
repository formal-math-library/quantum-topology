/-
Functionals whose support is proper over each factor.
-/
import Canon.FieldTheory.BV.ClassicalTheory
import Canon.Lemmas.FieldTheory.BV.DiffOp.Chart
import Canon.Lemmas.FieldTheory.BV.Localisation
import Canon.Lemmas.Geometry.Manifold.JetBundle.Pi
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Proper supports

The support of a functional of degree `k` is proper when each of its `k` projections to the
manifold is a proper map.  Local functionals have this property, also those of degree one, whose
support need not be compact.

## Main results

* `BVTheory.hasProperSupport_iff_isProperMap`: the property in terms of proper maps.
* `BVTheory.hasProperSupport_two_iff`: for two points it is enough to know all points but one.
* `BVTheory.hasProperSupport_iff_isAdmissible`: it says that the functional takes all smooth arrays
  with compact support in one of the variables.
* `BVTheory.hasProperSupport_of_isLocalFunctional`: local functionals have proper support.
-/

open scoped Manifold ContDiff Topology
open Set MeasureTheory

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k : ℕ} {F : Functional E k} [T2Space M]

/-- The support of a functional is proper if and only if each of its projections to the manifold is
a proper map. -/
theorem hasProperSupport_iff_isProperMap :
    HasProperSupport F ↔ ∀ j, IsProperMap fun x : distSupport F => x.1 j := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  refine forall_congr' fun j => ?_
  have hc : Continuous fun x : distSupport F => x.1 j :=
    (continuous_apply j).comp continuous_subtype_val
  rw [isProperMap_iff_isCompact_preimage, and_iff_right hc]
  refine forall₂_congr fun C _ => ?_
  rw [Subtype.isCompact_iff, show (fun x : distSupport F => x.1 j) ⁻¹' C =
    Subtype.val ⁻¹' {x | x j ∈ C} from rfl, Subtype.image_preimage_coe]

/-- For functionals of degree two the support is proper if and only if it is compact over compact
sets of values of all the points but one. -/
theorem hasProperSupport_two_iff {F : Functional E 2} : HasProperSupport F ↔
    ∀ (i : Fin 2) (C : Set (Fin 1 → M)), IsCompact C →
      IsCompact (distSupport F ∩ {x | i.removeNth x ∈ C}) := by
  have he (i : Fin 2) (x : Fin 2 → M) : i.removeNth x = fun _ => x (i + 1) := by
    funext j
    fin_cases i <;> fin_cases j <;> rfl
  refine ⟨fun h i C hC => ?_, fun h j C hC => ?_⟩
  · have hc := h (i + 1) _ (hC.image (continuous_apply 0))
    exact hc.of_isClosed_subset ((isClosed_distSupport F).inter
      (hC.isClosed.preimage (continuous_pi fun _ => continuous_apply _)))
      fun x hx => ⟨hx.1, _, hx.2, congrFun (he i x) 0⟩
  · have hc := h (j + 1) _ (hC.image (f := fun y _ => y) (continuous_pi fun _ => continuous_id))
    refine hc.of_isClosed_subset ((isClosed_distSupport F).inter
      (hC.isClosed.preimage (continuous_apply j))) fun x hx => ⟨hx.1, x j, hx.2, ?_⟩
    rw [he, show j + 1 + 1 = j by fin_cases j <;> rfl]

/-- A functional whose support lies on the diagonal has proper support. -/
theorem hasProperSupport_of_forall_eq (h : ∀ x ∈ distSupport F, ∀ i j, x i = x j) :
    HasProperSupport F := fun j C hC => by
  refine (hC.image (f := fun y _ => y) (continuous_pi fun _ => continuous_id)).of_isClosed_subset
    ((isClosed_distSupport F).inter (hC.isClosed.preimage (continuous_apply j))) ?_
  exact fun x hx => ⟨x j, hx.2, funext fun i => h x hx.1 j i⟩

variable [IsManifold (𝓡 n) ∞ M]

/-- The support of a local functional lies on the diagonal. -/
theorem eq_of_isLocalFunctional [MeasurableSpace M] {μ : Measure M} (h : IsLocalFunctional μ F)
    {x : Fin k → M} (hx : x ∈ distSupport F) (i j : Fin k) : x i = x j := by
  obtain ⟨D, ⟨r, hD⟩, hF⟩ := h
  by_contra hij
  obtain ⟨s, hs, hsub, hne⟩ := hx {y | y i ≠ y j}
    (isOpen_ne_fun (continuous_apply i) (continuous_apply j)) hij
  refine hne ((hF s hs).trans ?_)
  have h0 : ∀ y : M, D s (fun _ => y) = 0 := fun y => by
    have : IsManifold (powModel n k) ∞ (Fin k → M) := Manifold.isManifold_pi _ _
    rw [hD.apply_congr_nhds hs.1 contMDiff_const (v := fun _ => 0)
      (notMem_tsupport_iff_eventuallyEq.1 fun hy => hsub hy rfl)]
    exact congrFun hD.map_zero _
  simp [h0]

/-- **Local functionals have proper support.** -/
theorem hasProperSupport_of_isLocalFunctional [MeasurableSpace M] {μ : Measure M}
    (h : IsLocalFunctional μ F) : HasProperSupport F :=
  hasProperSupport_of_forall_eq fun _ hx => eq_of_isLocalFunctional h hx

/-- The support of a functional is proper if and only if the functional takes every smooth array
whose support is compact in one of the variables. -/
theorem hasProperSupport_iff_isAdmissible (hF : IsDistribution F) : HasProperSupport F ↔
    ∀ (j : Fin k) (s : Kernel E k), IsSmoothKernel s →
      (∃ C, IsCompact C ∧ ∀ x ∈ tsupport s, x j ∈ C) → IsAdmissible F s := by
  refine ⟨fun h j s hs ⟨C, hC, hsC⟩ => ⟨hs, ?_⟩, fun h j C hC => ?_⟩
  · exact (h j C hC).of_isClosed_subset ((isClosed_tsupport s).inter (isClosed_distSupport F))
      fun x hx => ⟨hx.2, hsC x hx.1⟩
  · obtain ⟨χ, hχ, hχc, -, h1⟩ := exists_pow_cutoff (n := n) (k := 1)
      (hC.image (f := fun (y : M) (_ : Fin 1) => y) (continuous_pi fun _ => continuous_id))
      isOpen_univ (subset_univ _)
    let s : Kernel E k := fun x _ => χ fun _ => x j
    have hg : Continuous fun (x : Fin k → M) (_ : Fin 1) => x j :=
      continuous_pi fun _ => continuous_apply j
    have hs : IsSmoothKernel s := contMDiff_pi_space.2 fun _ =>
      hχ.comp (contMDiff_pow_comp fun _ => j)
    have hss : tsupport s ⊆ {x | (fun _ => x j) ∈ tsupport χ} :=
      closure_minimal (fun x hx => subset_tsupport _ fun h0 => hx (funext fun _ => h0))
        ((isClosed_tsupport χ).preimage hg)
    have ha := h j s hs ⟨(fun y => y 0) '' tsupport χ, hχc.image (continuous_apply 0),
      fun x hx => ⟨_, hss hx, rfl⟩⟩
    refine ha.2.of_isClosed_subset
      ((isClosed_distSupport F).inter (hC.isClosed.preimage (continuous_apply j))) fun x hx => ?_
    refine ⟨subset_tsupport _ fun h0 => ?_, hx.1⟩
    obtain ⟨t, -, -, ht⟩ := hx.1 univ isOpen_univ trivial
    refine ht (Eq.trans (congrArg F (funext fun y => funext fun α => ?_)) hF.map_zero)
    exact absurd ((h1 _ ⟨x j, hx.2, rfl⟩).eq_of_nhds.symm.trans (congrFun h0 α)) one_ne_zero

end BVTheory
