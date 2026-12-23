/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.AlgebraicTopology.ChainPush
import Canon.Lemmas.Bordism.BoundingOfCollar
import Canon.Lemmas.BordismPresentation.Generation.Translation.Surface
import Canon.Lemmas.BordismPresentation.Signature.Unique
import Canon.Lemmas.FiniteGauge.BundleIntegral
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.Bordism.ChainRealisation

/-!
# Singular chains of a subset represented by compact manifolds in the subset

Let `f : S → X` be a map of a closed oriented manifold of dimension one, two or three with values in
a subset `U`, and let `b` be a singular chain of `U` whose boundary is the image of a fundamental
cycle of `S`.  Then `f` extends to a map of a compact oriented manifold with boundary `S`, with
values in `U`, which represents `b`: the image of a fundamental chain differs from `b` by a boundary
of `U`.

## Main results

* `BordismB.exists_bordism_mem`: the manifold as a bordism from the empty manifold.
* `BordismB.exists_bounding_mem`: for a closed bordism, the manifold as a bounding manifold.
-/

open AlgebraicTopology Set Function
open BordismPresentation.Generation (surfaceEquiv collarEquiv toSurface preserves_surfaceEquiv
  preserves_collarEquiv)
open BordismPresentation.SignatureLayer (isFundamentalCycle_push_of_homeomorph)
open Manifold (halfLineMk)
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

variable {m : ℕ} {X : Type} [TopologicalSpace X] {U : Set X}

/-- **A map of a closed manifold into a subset which bounds as a chain of the subset** extends to a
compact manifold in the subset, which represents the chain. -/
theorem exists_bordism_mem (hm : m + 1 ≤ 3) {S : ClosedOrientedManifold (m + 1)}
    (f : C(S.carrier, X)) (hf : ∀ x, f x ∈ U) {y : singularChain S.carrier (m + 1)}
    (hy : Manifold.IsFundamentalCycle S.orientation y) {b : singularChain X (m + 2)}
    (hbU : b ∈ singularChainsIn X U (m + 2))
    (hb : singularChainBoundary X (m + 2) b = singularChainPush (m + 1) f y) :
    ∃ (W : BordismB (ClosedOrientedManifold.empty (m + 1)) S) (F : C(W.carrier, X))
      (w : singularChain W.carrier (m + 2)) (e : singularChain X (m + 3)),
        (∀ p, F p ∈ U) ∧ F.comp W.outEnd = f ∧ Manifold.IsFundamentalCycle W.orientation w ∧
        singularChainBoundary W.carrier (m + 2) w = singularChainPush (m + 1) W.outEnd y ∧
        e ∈ singularChainsIn X U (m + 3) ∧
        singularChainBoundary X (m + 3) e = singularChainPush (m + 2) F w - b := by
  let i : C(U, X) := (ContinuousMap.id X).restrict U
  rw [singularChainsIn_eq_range_singularChainPush] at hbU
  obtain ⟨b', rfl⟩ := hbU
  let f' : C(S.carrier, U) := ⟨fun x => ⟨f x, hf x⟩, f.continuous.subtype_mk _⟩
  have hb' : singularChainBoundary U (m + 2) b' = singularChainPush (m + 1) f' y := by
    refine singularChainPush_injective (m + 1) (f := i) Subtype.val_injective ?_
    rw [← singularChainPush_comp]
    exact (singularChainBoundary_singularChainPush (m + 2) i b').symm.trans hb
  rcases isEmpty_or_nonempty U with hU | hU
  · have : IsEmpty S.carrier := ⟨fun x => isEmptyElim (f' x)⟩
    refine ⟨emptyBordism _ S, ⟨fun p => isEmptyElim p, continuous_of_const fun p => isEmptyElim p⟩,
      0, 0, fun p => isEmptyElim p, ContinuousMap.ext fun x => isEmptyElim x,
      ⟨by simp, by simp, fun x => isEmptyElim x⟩, ?_, Submodule.zero_mem _, ?_⟩
    · rw [singularChain_eq_zero_of_isEmpty y, map_zero, map_zero]
    · rw [singularChain_eq_zero_of_isEmpty b', map_zero, map_zero, map_zero, sub_zero]
  · obtain ⟨W, F, w, e, hF, hw, hdw, he⟩ :=
      FurtherTheorems.StableTheory.exists_bordism_of_boundary_eq hm f' hy hb'
    refine ⟨W, i.comp F, w, singularChainPush (m + 3) i e, fun p => (F p).2, ?_, hw, hdw, ?_, ?_⟩
    · exact congrArg i.comp hF
    · rw [singularChainsIn_eq_range_singularChainPush]
      exact ⟨e, rfl⟩
    · rw [singularChainPush_comp, ← map_sub, ← he]
      exact singularChainBoundary_singularChainPush (m + 3) i e

/-- **A map of a closed bordism into a subset which bounds as a chain of the subset** extends to a
bounding manifold in the subset, which represents the chain. -/
theorem exists_bounding_mem (hm : m + 1 ≤ 3) {L N : ClosedOrientedManifold m} [IsEmpty L.carrier]
    [IsEmpty N.carrier] {K : BordismB L N} (f : C(K.carrier, X)) (hf : ∀ x, f x ∈ U)
    {y : singularChain K.carrier (m + 1)} (hy : Manifold.IsFundamentalCycle K.orientation y)
    {b : singularChain X (m + 2)} (hbU : b ∈ singularChainsIn X U (m + 2))
    (hb : singularChainBoundary X (m + 2) b = singularChainPush (m + 1) f y) :
    ∃ (A : Bounding (𝓡∂ (m + 1)) K.carrier K.orientation) (F : C(A.carrier, X))
      (w : singularChain A.carrier (m + 2)) (e : singularChain X (m + 3)),
        (∀ p, F p ∈ U) ∧ (∀ x, F (A.collar (halfLineMk 0, x)) = f x) ∧
        Manifold.IsFundamentalCycle A.orientation w ∧
        singularChainBoundary A.carrier (m + 2) w = singularChainPush (m + 1)
          ⟨fun x => A.collar (halfLineMk 0, x),
            A.isLocalDiffeomorph_collar.contMDiff.continuous.comp (Continuous.prodMk_right _)⟩ y ∧
        e ∈ singularChainsIn X U (m + 3) ∧
        singularChainBoundary X (m + 3) e = singularChainPush (m + 2) F w - b := by
  have h0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  -- the closed bordism as a closed manifold
  let s := surfaceEquiv K
  let k := collarEquiv K
  let f' : C((toSurface K).carrier, X) := f.comp ⟨s.symm, s.symm.continuous⟩
  have hf' : f'.comp ⟨s, s.continuous⟩ = f := ContinuousMap.ext fun x =>
    congrArg f (s.symm_apply_apply x)
  have hy' := isFundamentalCycle_push_of_homeomorph hy rfl s.toHomeomorph
    (fun x => ((s.isLocalDiffeomorph x).isBoundaryPoint_iff h0).symm) dense_univ fun x _ _ =>
      ⟨s.mdifferentiable h0 x, preserves_surfaceEquiv K x⟩
  obtain ⟨W, F, w, e, hFU, hF, hw, hdw, heU, he⟩ := exists_bordism_mem hm f' (fun x => hf _) hy' hbU
    (by rw [hb, ← singularChainPush_comp]; exact congrArg (singularChainPush (m + 1) · y) hf'.symm)
  -- the bordism as a bounding manifold
  obtain ⟨A, h, ho, hA⟩ := exists_bounding_diffeomorph_of_collar (I := 𝓡∂ (m + 1))
    (o := K.orientation) (J := 𝓡∂ (m + 2)) (by simp) W.orientation
    (c := W.outCollar ∘ k) (fun p => (k.isLocalDiffeomorph p).comp _ _
      (W.isLocalDiffeomorph_outCollar _)) (W.injective_outCollar.comp k.injective)
    (fun p => (W.reverses_outCollar (k p)).comp (preserves_collarEquiv K p)
      (W.isLocalDiffeomorph_outCollar.contMDiff.mdifferentiable h0 _) (k.mdifferentiable h0 p)) (by
      rw [W.boundary_eq, image_comp, show W.inCollar '' {p | p.1.1 0 = 0} = ∅ from
        image_eq_empty.2 (eq_empty_of_forall_notMem fun p _ => isEmptyElim p.2), empty_union]
      congr 1
      ext p
      exact ⟨fun hp => ⟨k.symm p, hp, k.apply_symm_apply p⟩, by rintro ⟨q, hq, rfl⟩; exact hq⟩)
  refine ⟨A, F.comp ⟨h.symm, h.symm.continuous⟩, singularChainPush (m + 2) ⟨h, h.continuous⟩ w, e,
    fun p => hFU _, fun x => ?_, isFundamentalCycle_push_of_homeomorph hw (by simp [add_comm])
      h.toHomeomorph (fun x => ((h.isLocalDiffeomorph x).isBoundaryPoint_iff h0).symm) dense_univ
      fun x _ _ => ⟨h.mdifferentiable h0 x, ho x⟩, ?_, heU, ?_⟩
  · refine (congrArg (F ∘ h.symm) (hA _)).trans ((congrArg F (h.symm_apply_apply _)).trans ?_)
    exact (DFunLike.congr_fun hF (s x)).trans (DFunLike.congr_fun hf' x)
  · refine (singularChainBoundary_singularChainPush (m + 2) _ w).trans
      ((congrArg (singularChainPush (m + 1) _) hdw).trans ?_)
    refine ((singularChainPush_comp _ _ _ _).trans (singularChainPush_comp _ _ _ _)).symm.trans
      (congrArg (singularChainPush (m + 1) · y)
        (ContinuousMap.ext fun x => (hA (halfLineMk 0, x)).symm))
  · rw [← singularChainPush_comp, he]
    exact congrArg (singularChainPush (m + 2) · w - b)
      (ContinuousMap.ext fun p => congrArg F (h.symm_apply_apply p).symm)

end BordismB
