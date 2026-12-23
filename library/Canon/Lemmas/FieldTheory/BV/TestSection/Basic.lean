/-
The space of test sections of an external power of a bundle, with its usual topology.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.TestFunctional
import Canon.Lemmas.Geometry.Manifold.JetBundle.Pi
import Canon.Lemmas.Manifold.DifferentialForm.FunctionWedge
import Canon.Manifold.SmoothFormTopology
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Test sections

The test sections of `E^{⊠ k}` are its smooth sections over `M^k` with compact support.  They carry
the usual topology, the finest locally convex one for which the sections with support in any one
compact set, with uniform convergence of all derivatives, are included continuously.

## Main definitions and results

* `BVTheory.TestSection`: the space of test sections.
* `BVTheory.TestSection.continuous_iff`: a linear form is continuous exactly when it is so on the
  sections with support in any one compact set.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k : ℕ}

/-- The projection of arrays is additive. -/
theorem projectKernel_add (s t : Kernel E k) :
    E.projectKernel (s + t) = E.projectKernel s + E.projectKernel t := by
  funext x α
  simp [FieldBundle.projectKernel, mul_add, Finset.sum_add_distrib]

/-- The projection of arrays commutes with scalars. -/
theorem projectKernel_const_smul (c : ℝ) (s : Kernel E k) :
    E.projectKernel (c • s) = c • E.projectKernel s :=
  projectKernel_mul_fun (fun _ => c) s

variable (E k) in
/-- The test kernels that are sections of `E^{⊠ k}`, as a space of arrays. -/
def testSections : Submodule ℝ (Kernel E k) where
  carrier := {s | IsTestKernel s ∧ E.projectKernel s = s}
  add_mem' hs ht := ⟨hs.1.add ht.1, by rw [projectKernel_add, hs.2, ht.2]⟩
  zero_mem' := ⟨isTestKernel_zero, by simpa using projectKernel_const_smul 0 (0 : Kernel E k)⟩
  smul_mem' c _ hs := ⟨hs.1.const_smul c, by rw [projectKernel_const_smul, hs.2]⟩

variable (E k) in
/-- The space of **test sections**: the smooth sections of `E^{⊠ k}` over `M^k` with compact
support. -/
def TestSection : Type u :=
  testSections E k

namespace TestSection

instance : AddCommGroup (TestSection E k) := inferInstanceAs (AddCommGroup (testSections E k))

instance : Module ℝ (TestSection E k) := inferInstanceAs (Module ℝ (testSections E k))

/-- The array of a test section. -/
def toKernel : TestSection E k →ₗ[ℝ] Kernel E k := (testSections E k).subtype

/-- A test section is determined by its array. -/
theorem toKernel_injective : Function.Injective (toKernel (E := E) (k := k)) :=
  Subtype.val_injective

/-- The array of a test section is a test kernel. -/
theorem isTestKernel (s : TestSection E k) : IsTestKernel (toKernel s) :=
  (s : testSections E k).2.1

/-- The array of a test section is a section of `E^{⊠ k}`. -/
theorem projectKernel_toKernel (s : TestSection E k) :
    E.projectKernel (toKernel s) = toKernel s :=
  (s : testSections E k).2.2

/-- The test section that a test kernel gives by projection. -/
def _root_.BVTheory.IsTestKernel.toTestSection {s : Kernel E k} (hs : IsTestKernel s) :
    TestSection E k :=
  (⟨E.projectKernel s, hs.projectKernel, projectKernel_projectKernel s⟩ : testSections E k)

variable [IsManifold (𝓡 n) ∞ M]

variable (E k) in
/-- Uniform convergence of the components with all their derivatives, on compact sets in charts. -/
@[instance_reducible]
def smoothTopology : TopologicalSpace (TestSection E k) :=
  ⨅ α : Fin k → Fin E.size, .induced
    (fun s => functionForm (powModel n k) fun x => toKernel s x α)
    (smoothFormTopology (powModel n k) (Fin k → M) ℝ 0)

/-- The sections with support in a set, with uniform convergence of all derivatives. -/
abbrev supportTopology (K : Set (Fin k → M)) :
    TopologicalSpace {s : TestSection E k // tsupport (toKernel s) ⊆ K} :=
  (smoothTopology E k).induced Subtype.val

/-- The usual topology on test sections: the finest locally convex one for which the sections with
support in any one compact set, with uniform convergence of all derivatives, are included
continuously. -/
instance : TopologicalSpace (TestSection E k) :=
  sInf {t | (∀ K : Set (Fin k → M), IsCompact K → Continuous[supportTopology K, t] Subtype.val) ∧
    @IsTopologicalAddGroup _ t _ ∧ @ContinuousSMul ℝ _ _ _ t ∧ @LocallyConvexSpace ℝ _ _ _ _ _ t}

instance : IsTopologicalAddGroup (TestSection E k) :=
  topologicalAddGroup_sInf fun _ ht => ht.2.1

instance : ContinuousSMul ℝ (TestSection E k) :=
  continuousSMul_sInf fun _ ht => ht.2.2.1

instance : LocallyConvexSpace ℝ (TestSection E k) :=
  .sInf fun _ ht => ht.2.2.2

/-- A linear form on test sections is continuous exactly when it is so on the sections with support
in any one compact set, for uniform convergence of all derivatives. -/
theorem continuous_iff {T : TestSection E k →ₗ[ℝ] ℝ} : Continuous T ↔
    ∀ K : Set (Fin k → M), IsCompact K → Continuous[supportTopology K, _]
      fun s : {s : TestSection E k // tsupport (toKernel s) ⊆ K} => T s.1 := by
  refine ⟨fun h K hK => ?_, fun h => ?_⟩
  · exact @Continuous.comp _ _ _ (supportTopology K) _ _ _ _ h
      (continuous_sInf_rng.2 fun t ht => ht.1 K hK)
  · exact continuous_iff_le_induced.2 (sInf_le ⟨fun K hK => continuous_induced_rng.2 (h K hK),
      topologicalAddGroup_induced T, continuousSMul_induced T, .induced T⟩)

end TestSection

end BVTheory
