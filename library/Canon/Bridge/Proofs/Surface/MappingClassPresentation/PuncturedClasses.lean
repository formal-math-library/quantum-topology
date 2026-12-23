/-
Homeomorphisms of a closed surface fixing a point and automorphisms keeping the peripheral class.
-/
import Canon.Bridge.Proofs.Surface.MappingClassPresentation.FixedPoint
import Canon.Bridge.Proofs.Surface.MappingClassPresentation.Isotopy
import Canon.Bridge.Proofs.Surface.MappingClassPresentation.Marking
import Canon.Lemmas.GroupTheory.FreeGroup.ClassStabilizer
import Canon.Surface.ClosedOriented

/-!
# The automorphisms induced off a point

Let `S` be a closed oriented surface of genus `g ≥ 1` and `y` a point of it. In a free marking of
the fundamental group off `y`, the automorphisms induced by orientation-preserving homeomorphisms
fixing `y` are exactly those that keep the conjugacy class of a small circle about `y`.

## Main results

* `Homeomorph.exists_compl_singleton`
* `Surface.exists_marking_classStabilizer`
-/

open Set Filter Topology Metric Function
open scoped Manifold ContDiff
open FundamentalGroup (fundamentalGroupMulEquivOfPath map)

noncomputable section

/-- A homeomorphism fixing a point restricts to the complement of the point. -/
theorem Homeomorph.exists_compl_singleton {X : Type*} [TopologicalSpace X] {y : X} (f : X ≃ₜ X)
    (hf : f y = y) :
    ∃ f' : ↥({y}ᶜ : Set X) ≃ₜ ↥({y}ᶜ : Set X), ∀ z, (f' z : X) = f z :=
  ⟨f.subtype fun _ => not_congr ⟨fun e => e ▸ hf, fun e => f.injective (e.trans hf.symm)⟩,
    fun _ => rfl⟩

namespace Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]

/-- A closed oriented surface of positive genus has, off some point, a free fundamental group
with a word whose class stabiliser consists exactly of the automorphisms induced by
orientation-preserving homeomorphisms fixing the point. -/
theorem exists_marking_classStabilizer {g : ℕ} (Sg : ClosedOriented S g) (hg : 1 ≤ g) :
    ∃ (n : ℕ) (y : S) (x : ↥({y}ᶜ : Set S))
      (θ : FreeGroup (Fin n × Fin 2) ≃* FundamentalGroup ↥({y}ᶜ : Set S) x)
      (R : FreeGroup (Fin n × Fin 2)),
      (∀ φ ∈ FreeGroup.classStabilizer (fun _ : Unit => R),
        ∃ (f : S ≃ₜ S) (f' : ↥({y}ᶜ : Set S) ≃ₜ ↥({y}ᶜ : Set S)),
          f ∈ homeoGroup Sg.orientation (∅ : Set S) ∧ f y = y ∧ (∀ z, (f' z : S) = f z) ∧
            f'.Induces θ.toMonoidHom φ) ∧
      ∀ f ∈ homeoGroup Sg.orientation (∅ : Set S), f y = y →
        ∀ f' : ↥({y}ᶜ : Set S) ≃ₜ ↥({y}ᶜ : Set S), (∀ z, (f' z : S) = f z) →
          ∀ φ, f'.Induces θ.toMonoidHom φ →
            φ ∈ FreeGroup.classStabilizer (fun _ : Unit => R) := by
  have := Sg.isOfType.t2Space
  have := Sg.isOfType.connectedSpace
  obtain ⟨n, y, e, c, θ, R, he, he0, hc, ⟨a₀, ha₀⟩, hreal⟩ :=
    exists_marking_realise Sg.isOfType hg
  refine ⟨n, y, c 1, θ, R, fun φ hφ => ?_, fun f hfG hf f' hf' φ hφ _ => ?_⟩
  · obtain ⟨b, hb⟩ := isConj_iff.1 (hφ ())
    obtain ⟨h, h', hh', hid, hind⟩ := hreal (MulAut.conj b * φ) hb
    refine ⟨h, h', mem_homeoGroup_empty
      (Manifold.Orientation.homeomorphPreserves_of_eventuallyEq_id hid), hid.eq_of_nhds, hh', ?_⟩
    have := hind.conj_mul b⁻¹
    rwa [← mul_assoc, ← map_mul MulAut.conj, inv_mul_cancel, map_one MulAut.conj, one_mul] at this
  · have hdeg := hfG.1.otherPreservingAt_of_fixed he (p := 0) (by rw [he0, hf])
    obtain ⟨K⟩ := homotopic_comp_circle he he0 hc f hf hdeg hf'
    refine hφ.isConj θ.bijective ⟨K.evalAt 1, ?_⟩
    show θ R = fundamentalGroupMulEquivOfPath _ (map (f' : C(_, _)) (c 1) (θ R))
    rw [← ha₀]
    refine (FundamentalGroup.map_eq_mulEquivOfPath_evalAt K 1 a₀).trans ?_
    exact congrArg (fundamentalGroupMulEquivOfPath (K.evalAt 1))
      (FundamentalGroup.map_comp_apply _ c 1 a₀)

end Surface
