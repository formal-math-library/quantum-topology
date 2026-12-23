/-
First lemmas: convergence to curves with multiplicities.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.EmbeddedContact.Translation
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Basic

/-!
# Convergence to curves with multiplicities: first lemmas

## Main results

* `EmbeddedContact.IsWeightedCurve.comp_raise`: translations of curves.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric FarFloer.Taubes

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  SeminormedAddCommGroup.toPseudoMetricSpace SeminormedAddCommGroup.toIsTopologicalAddGroup
  NormedSpace.toModule DivisionSemiring.toSemiring Field.toDivisionRing NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi
  NormedShortcuts.piLp

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {Ω : Set (ℝ × M)} {Z : ℕ → Set (ℝ × M)}
  {c : ℕ → (ℂ → ℝ × M) → ℤ} {a b : ℕ → ℝ} {m : ℝ × M → ℕ}

section Translation

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
theorem raise_neg_raise (s : ℝ) (p : ℝ × M) : raise (-s) (raise s p) = p :=
  Prod.ext (add_neg_cancel_right _ _) rfl

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
theorem raise_raise_neg (s : ℝ) (p : ℝ × M) : raise s (raise (-s) p) = p :=
  Prod.ext (neg_add_cancel_right _ _) rfl

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
theorem continuous_raise : Continuous fun p : ℝ × ℝ × M => raise p.1 p.2 :=
  (continuous_snd.fst.add continuous_fst).prodMk continuous_snd.snd

omit [IsManifold (𝓡 3) ∞ M] in
theorem contMDiff_raise (s : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (raise s : ℝ × M → ℝ × M) :=
  ((contDiff_id.add contDiff_const).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd

omit [IsManifold (𝓡 3) ∞ M] in
theorem pairDeriv_raise (s : ℝ) (φ : ℂ → ℝ × M) (z : ℂ) :
    pairDeriv (fun z => raise s (φ z)) z = pairDeriv φ z :=
  funext fun h => Prod.ext (DFunLike.congr_fun (heightDeriv_shift (planeMap ∅ φ) s z) h) rfl

omit [IsManifold (𝓡 3) ∞ M] in
theorem IsHolomorphicMap.raise {U : Set ℂ} {φ : ℂ → ℝ × M} (h : IsHolomorphicMap X U φ) (s : ℝ) :
    IsHolomorphicMap X U fun z => EmbeddedContact.raise s (φ z) :=
  ⟨(contMDiff_raise s).comp_contMDiffOn h.1, fun z hz v => by
    have h1 (v : ℂ) : curveDeriv (planeMap ∅ fun z => EmbeddedContact.raise s (φ z)) z v =
        curveDeriv (planeMap ∅ φ) z v := congrFun (pairDeriv_raise s φ z) v
    rw [h1, h1]
    exact h.2 z hz v⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- **Translations** of curves are curves. -/
theorem IsWeightedCurve.comp_raise (hm : IsWeightedCurve X univ m) (s : ℝ) :
    IsWeightedCurve X univ (m ∘ EmbeddedContact.raise s) := fun p _ => by
  obtain ⟨n, φ, k, h1, h2, h3, h4, h5⟩ := hm (EmbeddedContact.raise s p) (mem_univ _)
  refine ⟨n, fun j z => EmbeddedContact.raise (-s) (φ j z), k,
    fun j => ⟨(h1 j).1, ?_, (h1 j).2.2.raise _⟩,
    (Function.LeftInverse.injective (raise_raise_neg s)).comp_injOn h2,
    fun j z hz => ⟨fun h => (h3 j z hz).1 ?_, ?_⟩, fun U hU => ?_, h5⟩
  · exact (congrArg _ (h1 j).2.1).trans (raise_neg_raise s p)
  · rw [← h, raise_raise_neg]
  · rw [Function.comp_apply, raise_raise_neg, (h3 j z hz).2]
  · filter_upwards [((continuous_raise.comp (Continuous.prodMk_right s)).tendsto p).eventually
      (h4 U hU)] with q hq hq0
    obtain ⟨j, z, hz, h7⟩ := hq hq0
    exact ⟨j, z, hz, (congrArg _ h7).trans (raise_neg_raise s q)⟩

end Translation

end EmbeddedContact
