/-
The classes of generators of a diagram with analytic data that are joined by Whitney disks.
-/
import Canon.HeegaardFloer.Invariance
import Canon.Lemmas.FloerAnalysis.CLS.DomainJump
import Canon.Lemmas.FloerAnalysis.HAT.Generators
import Canon.Lemmas.FloerAnalysis.SpinClass.BallChangeExists
import Canon.Lemmas.FloerAnalysis.SpinClass.GeneratorClass
import Canon.Lemmas.FloerAnalysis.SpinClass.JoinedClass
import Canon.Lemmas.HeegaardFloer.DiagramClasses
import Canon.Lemmas.Manifold3.Heegaard

/-!
# Generators joined by disks

With a compatible field every generator of a diagram with analytic data has a class.  On a
manifold with a frame generators joined by a class of Whitney disks have the same class, as the
domain of the disks jumps across each circle by the passages between the two generators.

Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Section 2.6.

## Main results

* `FloerAnalysis.SpinClass.exists_mem_spinGenerators`: a class of each generator.
* `FloerAnalysis.SpinClass.mem_spinGenerators_of_whitneyClass`: joined generators share it.
* `FloerAnalysis.SpinClass.not_whitneyClass_of_ne`: different classes are not joined.
-/

open scoped Manifold ContDiff Topology
open Set Function HeegaardFloer

noncomputable section

namespace FloerAnalysis.SpinClass

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  (D : AnalyticDiagram o)

omit [CompactSpace M] in
/-- The base point is off the circles. -/
theorem basepoint_notMem_circles (i : Fin (D.genus + 1 - 1)) :
    D.inclusion D.basepoint ∉ range (fun u => D.inclusion (D.lower i u)) ∧
      D.inclusion D.basepoint ∉ range fun u => D.inclusion (D.upper i u) :=
  have hz := (D.isDiagram.isPointed.basepoint_mem 0).2
  ⟨fun h => hz (Or.inl (mem_iUnion.2 ⟨i, h⟩)), fun h => hz (Or.inr (mem_iUnion.2 ⟨i, h⟩))⟩

/-- **A class for each generator**, given a compatible field. -/
theorem exists_mem_spinGenerators {w : ∀ q : M, TangentSpace (𝓡 3) q}
    (hw : IsGeneratorSpinClass.IsCompatibleField D.lowerBody D.upperBody
      (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i) w)
    (x : D.Generator) : ∃ s, x ∈ D.spinGenerators s := by
  obtain ⟨⟨a, ha, hax⟩, b, hb, hbx⟩ := x.2
  obtain ⟨τ, hτ⟩ := (SymmetricProductSpace.mk_eq_mk_iff b a).1 (hbx.trans hax.symm)
  have hD := D.isDiagram.isPointed
  obtain ⟨v, hv, hball⟩ := exists_isBallChange hw hD.isHeegaardSplitting.union_eq_univ
    (x := D.inclusion ∘ a) (Equiv.refl _) τ
    (fun k => (ha k).imp fun c hc => congrArg D.inclusion hc)
    (fun k => (hb (τ k)).imp fun c hc => congrArg D.inclusion (hc.trans (congrFun hτ k).symm))
    (hD.basepoint_mem 0).1 (fun i => (basepoint_notMem_circles D i).1)
    fun i => (basepoint_notMem_circles D i).2
  exact ⟨_, a, hax, SpinBalls.isGeneratorSpinClass_iff.2 ⟨w, hw, v, hv, hball, rfl⟩⟩

variable {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

include he in
/-- **Joined generators have one class.** -/
theorem mem_spinGenerators_of_whitneyClass {x y : D.Generator}
    {s : Manifold.VectorFieldClass (𝓡 3) M} (hx : x ∈ D.spinGenerators s)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : D.SymProduct) (y : D.SymProduct)) : y ∈ D.spinGenerators s := by
  obtain ⟨hA, hB, hAB⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram
    (a := D.lower) (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  have hD := D.isDiagram.isPointed
  have hC := D.isDiagram.complexStructure
  have hsurf : PreconnectedSpace D.Surface := by
    refine ⟨hC.isEmbedding.isInducing.isPreconnected_image.1 ?_⟩
    rw [image_univ, hC.range_eq]
    exact hD.isHeegaardSplitting.isConnected_inter.isPreconnected
  have : T2Space D.Surface := hC.isEmbedding.t2Space
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  obtain ⟨f, hf⟩ := exists_isDomain φ
  obtain ⟨s₀, t₀, s₁, t₁, hs, ht, hs', ht', hja, hjb⟩ := exists_boundary_jumps hA hB hf
  set x₀ := fun k => D.lower k (Circle.exp (s₀ k))
  set y₀ := fun k => D.lower k (Circle.exp (t₀ k))
  obtain ⟨p, hpx, hp⟩ := hx
  obtain ⟨π, hπ⟩ := (SymmetricProductSpace.mk_eq_mk_iff p x₀).1 (hpx.trans hs.symm)
  obtain ⟨πy, hπy⟩ := (SymmetricProductSpace.mk_eq_mk_iff y₀ _).1 (ht.trans hs'.symm)
  obtain ⟨πx, hπx⟩ := (SymmetricProductSpace.mk_eq_mk_iff x₀ _).1 (hs.trans ht'.symm)
  have hp₀ := isGeneratorSpinClass_comp_perm π hp
  rw [show (D.inclusion ∘ p) ∘ π = D.inclusion ∘ x₀ by rw [hπ]; rfl,
    SpinBalls.isGeneratorSpinClass_iff] at hp₀
  obtain ⟨w, hw, v, hv, hball, rfl⟩ := hp₀
  have hz : ∀ i, D.basepoint ∉ range (D.lower i) ∧ D.basepoint ∉ range (D.upper i) := fun i =>
    ⟨fun ⟨c, hc⟩ => (basepoint_notMem_circles D i).1 ⟨c, congrArg D.inclusion hc⟩,
      fun ⟨c, hc⟩ => (basepoint_notMem_circles D i).2 ⟨c, congrArg D.inclusion hc⟩⟩
  obtain ⟨v', hv', hball'⟩ := exists_isBallChange hw hD.isHeegaardSplitting.union_eq_univ
    (x := D.inclusion ∘ y₀) (Equiv.refl _) πy.symm (fun k => ⟨_, rfl⟩)
    (fun k => ⟨Circle.exp (s₁ (πy.symm k)), congrArg D.inclusion
      ((congrFun hπy (πy.symm k)).trans (congrArg y₀ (πy.apply_symm_apply k)))⟩)
    (hD.basepoint_mem 0).1 (fun i => (basepoint_notMem_circles D i).1)
    fun i => (basepoint_notMem_circles D i).2
  refine ⟨y₀, ht, SpinBalls.isGeneratorSpinClass_iff.2 ⟨w, hw, v', hv', hball', ?_⟩⟩
  refine (mk_eq_mk_of_jumps he hD.isHeegaardSplitting.union_eq_univ hC.contMDiff hC.isEmbedding
    hC.injective_mfderiv hC.range_eq hA hB
    (fun i j => (finite_curves_inter hA hB hAB).subset
      (inter_subset_inter (subset_iUnion (fun i => range (D.lower i)) i)
        (subset_iUnion (fun j => range (D.upper j)) j)))
    hw (fun i => (hz i).1) (fun j => (hz j).2) (f := f) (fun p hp => ?_) πx πy
    (fun _ => rfl) (fun _ => rfl) (fun k => congrFun hπy k) (fun k => congrFun hπx k) hja hjb
    hv hv' hball hball').symm
  have hp' : p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := hp
  filter_upwards [((isOpen_offCurves (fun k => (isCompact_range (hA.continuous k)).isClosed)
    fun k => (isCompact_range (hB.continuous k)).isClosed).connectedComponentIn).mem_nhds
      (mem_connectedComponentIn hp')] with q hq
  exact hf.eq_of_mem_connectedComponentIn (fun k => (isCompact_range (hA.continuous k)).isClosed)
    (fun k => (isCompact_range (hB.continuous k)).isClosed) hp' hq

include he in
/-- **Generators of different classes are not joined.** -/
theorem not_whitneyClass_of_ne {x y : D.Generator} {s t : Manifold.VectorFieldClass (𝓡 3) M}
    (hx : x ∈ D.spinGenerators s) (hy : y ∈ D.spinGenerators t) (hne : s ≠ t) :
    IsEmpty (WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : D.SymProduct) (y : D.SymProduct)) :=
  ⟨fun φ => hne (eq_of_mem_spinGenerators he D (mem_spinGenerators_of_whitneyClass D he hx φ) hy)⟩

end FloerAnalysis.SpinClass
