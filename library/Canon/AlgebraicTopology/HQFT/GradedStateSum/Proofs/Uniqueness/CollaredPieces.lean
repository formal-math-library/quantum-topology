/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Uniqueness.AdaptedEnds
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Uniqueness.CollarSplit
import Canon.Lemmas.Triangulation.CommonPieces

/-!
# Adding one triangulated collar to every filling

A triangulated collar, renumbered to match the end of a filling, is amalgamated with the filling
pushed off the collar.  The collar, its embedding and the push do not depend on the filling, so
that the new fillings contain one common piece around the base.

## Main results

* `HQFT.StateSum.exists_collarPiece₀`, `HQFT.StateSum.exists_collarPiece₁`: the new fillings.
-/

open CategoryTheory MonoidalCategory TensorCat
open scoped Manifold ContDiff Topology
open Set Manifold

universe u w w' v₁ u₁ v'

noncomputable section

namespace HQFT.StateSum

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {X : Type v'} [TopologicalSpace X] {x : X}
  (φ : FundamentalGroup.Concat X x ≃* G) (R : Reps k γ) {W : XCobordism.{u} X x 2}

open Classical in
/-- **One collar for all fillings, at the incoming base.** -/
theorem exists_collarPiece₀ {c : EuclideanHalfSpace 1 × W.base₀.M → W.W}
    (hloc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ c) (hinj : Function.Injective c)
    (hc0 : ∀ m, c (halfLineMk 0, m) = W.incl₀ m) {j : W.xBase₀.cylinderCobordism.W → W.W}
    (hjs : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ j) (hjinj : Function.Injective j)
    (hjp : W.xBase₀.cylinderCobordism.orientation.IsPreserving W.orientation j)
    (hj : ∀ t m, j (W.xBase₀.slice t m) = c (halfLineMk (t : ℝ), m))
    {a : Mark x W.xBase₀} (S : Filling W.xBase₀.cylinderCobordism a a)
    (hS : cylValue φ R S = a.collarValue φ R)
    (hfull₀ : ∀ s ∈ S.T.faces, (∀ v ∈ s, v ∈ range S.ι₀) → ∃ t ∈ a.T.faces, t.image S.ι₀ = s)
    (hfull₁ : ∀ s ∈ S.T.faces, (∀ v ∈ s, v ∈ range S.ι₁) → ∃ t ∈ a.T.faces, t.image S.ι₁ = s)
    (hlow₀ : ∀ u v, v ∉ range S.ι₀ → {S.ι₀ u, v} ∈ S.T.faces → S.ι₀ u < v)
    (hlow₁ : ∀ u v, v ∉ range S.ι₁ → {S.ι₁ u, v} ∈ S.T.faces → S.ι₁ u < v) :
    ∃ σ : W.W → W.W, Continuous σ ∧ Function.Injective σ ∧
      (∀ m, range j ∈ 𝓝 (W.incl₀ m)) ∧
      (∀ m, σ (W.incl₁ m) = W.incl₁ m ∧ range σ ∈ 𝓝 (W.incl₁ m)) ∧
      ∀ {b : Mark x W.xBase₁} (F : Filling W a b),
        ∃ (H : Filling W a b) (g : Fin S.T.numVertices → Fin H.T.numVertices)
          (g₁ : Fin F.T.numVertices → Fin H.T.numVertices),
          H.T.IsPiece S.T j g ∧ H.T.IsPiece F.T σ g₁ ∧
          H.value φ R = F.value φ R * a.collarValue φ R ∧ StrictMono H.ι₀ ∧
          ∀ s ∈ H.T.faces, (∀ v ∈ s, v ∈ range H.ι₀) → ∃ t ∈ a.T.faces, t.image H.ι₀ = s := by
  obtain ⟨σ, hσ, hσinj, hjn, hσ1, hsplit⟩ :=
    exists_amalgam_collar₀ φ R hloc hinj hc0 hjs hjinj hjp hj
  refine ⟨σ, hσ, hσinj, hjn, hσ1, fun {b} F => ?_⟩
  obtain ⟨A, e, hv, hap, he, -, -, hord₀, hord₁, hA₀, hA₁⟩ :=
    Filling.exists_renumber_ends (W := W.xBase₀.cylinderCobordism) φ R S hfull₀ hfull₁ hlow₀
      hlow₁ (fun v => v) Fin.val_injective (fun _ _ h _ => h) (fun v => F.ι₀ v)
      (Fin.val_injective.comp F.injective₀) F.lt₀
  have hpiece : A.T.IsPiece S.T id e := ⟨e.injective, fun s hs => (he s).2 hs, hap⟩
  obtain ⟨H, g₀, g₁, hH, hι₀, -, hHv⟩ := hsplit A F (fun u v => hord₁ u v) fun s hs _ => by
    obtain ⟨t, ht, hts⟩ := hA₁ _ hs fun v hv => (Finset.mem_image.1 hv).imp fun _ h => h.2
    exact Finset.image_injective A.injective₁ hts ▸ ht
  have hι : H.ι₀ = g₀ ∘ A.ι₀ := funext hι₀
  refine ⟨H, g₀ ∘ e, g₁, hH.isPiece₀.comp hpiece, hH.isPiece₁, ?_, ?_, fun s hs h => ?_⟩
  · rw [hHv, ← hS]
    exact congrArg _ hv
  · exact fun u v huv => hι ▸ hH.strictMono₀ ((hord₀ u v).2 huv)
  · rw [hι] at h ⊢
    exact hH.exists_image_eq₀ A.ι₀_ne_ι₁ hA₀ hs h

open Classical in
/-- **One collar for all fillings, at the outgoing base.** -/
theorem exists_collarPiece₁ {c : EuclideanHalfSpace 1 × W.base₁.M → W.W}
    (hloc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ c) (hinj : Function.Injective c)
    (hc0 : ∀ m, c (halfLineMk 0, m) = W.incl₁ m) {j : W.xBase₁.cylinderCobordism.W → W.W}
    (hjs : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ j) (hjinj : Function.Injective j)
    (hjp : W.xBase₁.cylinderCobordism.orientation.IsPreserving W.orientation j)
    (hj : ∀ t m, j (W.xBase₁.slice t m) = c (halfLineMk (1 - (t : ℝ)), m))
    {b : Mark x W.xBase₁} (S : Filling W.xBase₁.cylinderCobordism b b)
    (hS : cylValue φ R S = b.collarValue φ R)
    (hfull₀ : ∀ s ∈ S.T.faces, (∀ v ∈ s, v ∈ range S.ι₀) → ∃ t ∈ b.T.faces, t.image S.ι₀ = s)
    (hfull₁ : ∀ s ∈ S.T.faces, (∀ v ∈ s, v ∈ range S.ι₁) → ∃ t ∈ b.T.faces, t.image S.ι₁ = s)
    (hlow₀ : ∀ u v, v ∉ range S.ι₀ → {S.ι₀ u, v} ∈ S.T.faces → S.ι₀ u < v)
    (hlow₁ : ∀ u v, v ∉ range S.ι₁ → {S.ι₁ u, v} ∈ S.T.faces → S.ι₁ u < v) :
    ∃ σ : W.W → W.W, Continuous σ ∧ Function.Injective σ ∧
      (∀ m, range j ∈ 𝓝 (W.incl₁ m)) ∧
      (∀ m, σ (W.incl₀ m) = W.incl₀ m ∧ range σ ∈ 𝓝 (W.incl₀ m)) ∧
      ∀ {a : Mark x W.xBase₀} (F : Filling W a b),
        ∃ (H : Filling W a b) (g : Fin S.T.numVertices → Fin H.T.numVertices)
          (g₀ : Fin F.T.numVertices → Fin H.T.numVertices),
          H.T.IsPiece S.T j g ∧ H.T.IsPiece F.T σ g₀ ∧
          H.value φ R = b.collarValue φ R * F.value φ R ∧ StrictMono H.ι₁ ∧
          ∀ s ∈ H.T.faces, (∀ v ∈ s, v ∈ range H.ι₁) → ∃ t ∈ b.T.faces, t.image H.ι₁ = s := by
  obtain ⟨σ, hσ, hσinj, hjn, hσ0, hsplit⟩ :=
    exists_amalgam_collar₁ φ R hloc hinj hc0 hjs hjinj hjp hj
  refine ⟨σ, hσ, hσinj, hjn, hσ0, fun {a} F => ?_⟩
  obtain ⟨A, e, hv, hap, he, -, -, hord₀, hord₁, hA₀, hA₁⟩ :=
    Filling.exists_renumber_ends (W := W.xBase₁.cylinderCobordism) φ R S hfull₀ hfull₁ hlow₀
      hlow₁ (fun v => F.ι₁ v) (Fin.val_injective.comp F.injective₁) F.lt₁
      (fun v => v) Fin.val_injective (fun _ _ h _ => h)
  have hpiece : A.T.IsPiece S.T id e := ⟨e.injective, fun s hs => (he s).2 hs, hap⟩
  obtain ⟨H, g₀, g₁, hH, -, hι₁, hHv⟩ := hsplit F A (fun u v => (hord₀ u v).symm) fun s _ hs => by
    obtain ⟨t, ht, hts⟩ := hA₀ _ hs fun v hv => (Finset.mem_image.1 hv).imp fun _ h => h.2
    exact Finset.image_injective A.injective₀ hts ▸ ht
  have hι : H.ι₁ = g₁ ∘ A.ι₁ := funext hι₁
  refine ⟨H, g₁ ∘ e, g₀, hH.isPiece₁.comp hpiece, hH.isPiece₀, ?_, ?_, fun s hs h => ?_⟩
  · rw [hHv, ← hS]
    exact congrArg (· * F.value φ R) hv
  · exact fun u v huv => hι ▸ hH.strictMono₁ ((hord₁ u v).2 huv)
  · rw [hι] at h ⊢
    exact hH.exists_image_eq₁ (fun u v => (A.ι₀_ne_ι₁ v u).symm) hA₁ hs h

end HQFT.StateSum

end
