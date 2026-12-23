/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Cylinder.CollarFilling
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Uniqueness.CollaredEq
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Uniqueness.CollaredPieces
import Canon.Lemmas.HQFT.CollarEmbedding

/-!
# Adding a collar at an end of a filling

Every filling acquires a triangulated collar at either end: the value gains the value of the
collar, and the end is numbered as the mark and carries no other simplices.  Two fillings acquire
collars at both ends so that they agree linearly near the boundary.

## Main results

* `HQFT.StateSum.Filling.exists_addCollar₀`, `HQFT.StateSum.Filling.exists_addCollar₁`: the collar
  at either end.
* `HQFT.StateSum.Filling.exists_agree`: two collared fillings that agree near the boundary.
-/

open CategoryTheory MonoidalCategory TensorCat
open scoped Manifold ContDiff Topology
open Set Manifold

universe u w w' v₁ u₁ v'

noncomputable section

namespace HQFT.StateSum.Filling

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {X : Type v'} [TopologicalSpace X] {x : X}
  (φ : FundamentalGroup.Concat X x ≃* G) (R : Reps k γ)
  {W : XCobordism.{u} X x 2} {a : Mark x W.xBase₀} {b : Mark x W.xBase₁}

open Classical in
/-- **A collar at the incoming end.** -/
theorem exists_addCollar₀ (F : Filling W a b) :
    ∃ F' : Filling W a b, F'.value φ R = F.value φ R * a.collarValue φ R ∧ StrictMono F'.ι₀ ∧
      ∀ s ∈ F'.T.faces, (∀ v ∈ s, v ∈ range F'.ι₀) → ∃ t ∈ a.T.faces, t.image F'.ι₀ = s := by
  obtain ⟨c, hloc, hinj, hc0⟩ := W.exists_baseCollar₀
  obtain ⟨j, hjs, hjinj, -, hjp, hj⟩ := W.exists_collarEmbedding₀ hloc hinj hc0
  obtain ⟨S, hS, ⟨hf₀, hl₀⟩, hf₁, hl₁⟩ := a.exists_collarFilling φ R
  obtain ⟨σ, -, -, -, -, hadd⟩ :=
    exists_collarPiece₀ φ R hloc hinj hc0 hjs hjinj hjp hj S hS hf₀ hf₁
      (fun u v h h' => hl₀ u v h' h) (fun u v h h' => hl₁ u v h' h)
  obtain ⟨F', g, g₁, -, -, h⟩ := hadd F
  exact ⟨F', h⟩

open Classical in
/-- **A collar at the outgoing end.** -/
theorem exists_addCollar₁ (F : Filling W a b) :
    ∃ F' : Filling W a b, F'.value φ R = b.collarValue φ R * F.value φ R ∧ StrictMono F'.ι₁ ∧
      ∀ s ∈ F'.T.faces, (∀ v ∈ s, v ∈ range F'.ι₁) → ∃ t ∈ b.T.faces, t.image F'.ι₁ = s := by
  obtain ⟨c, hloc, hinj, hc0⟩ := W.exists_baseCollar₁
  obtain ⟨j, hjs, hjinj, -, hjp, hj⟩ := W.exists_collarEmbedding₁ hloc hinj hc0
  obtain ⟨S, hS, ⟨hf₀, hl₀⟩, hf₁, hl₁⟩ := b.exists_collarFilling φ R
  obtain ⟨σ, -, -, -, -, hadd⟩ :=
    exists_collarPiece₁ φ R hloc hinj hc0 hjs hjinj hjp hj S hS hf₀ hf₁
      (fun u v h h' => hl₀ u v h' h) (fun u v h h' => hl₁ u v h' h)
  obtain ⟨F', g, g₀, -, -, h⟩ := hadd F
  exact ⟨F', h⟩

open Classical in
/-- **Two fillings with common collars at both ends.**  They agree linearly near the boundary. -/
theorem exists_agree (F F' : Filling W a b) :
    ∃ (H H' : Filling W a b) (U : Set W.W)
      (L : (Fin H.T.numVertices → ℝ) →ₗ[ℝ] Fin H'.T.numVertices → ℝ),
      IsOpen U ∧ (𝓡∂ 3).boundary W.W ⊆ U ∧
      (∀ y, H.T.toHomeomorph y ∈ U → L y = H'.T.toHomeomorph.symm (H.T.toHomeomorph y)) ∧
      H.value φ R = b.collarValue φ R * F.value φ R * a.collarValue φ R ∧
      H'.value φ R = b.collarValue φ R * F'.value φ R * a.collarValue φ R := by
  obtain ⟨c₀, hloc₀, hinj₀, hc₀⟩ := W.exists_baseCollar₀
  obtain ⟨c₁, hloc₁, hinj₁, hc₁⟩ := W.exists_baseCollar₁
  obtain ⟨j₀, hj₀s, hj₀inj, -, hj₀p, hj₀⟩ := W.exists_collarEmbedding₀ hloc₀ hinj₀ hc₀
  obtain ⟨j₁, hj₁s, hj₁inj, -, hj₁p, hj₁⟩ := W.exists_collarEmbedding₁ hloc₁ hinj₁ hc₁
  obtain ⟨S₀, hS₀, ⟨hf₀, hl₀⟩, hf₀', hl₀'⟩ := a.exists_collarFilling φ R
  obtain ⟨S₁, hS₁, ⟨hf₁, hl₁⟩, hf₁', hl₁'⟩ := b.exists_collarFilling φ R
  obtain ⟨σ₀, -, -, hn₀, -, hadd₀⟩ :=
    exists_collarPiece₀ φ R hloc₀ hinj₀ hc₀ hj₀s hj₀inj hj₀p hj₀ S₀ hS₀ hf₀ hf₀'
      (fun u v h h' => hl₀ u v h' h) (fun u v h h' => hl₀' u v h' h)
  obtain ⟨σ₁, hσ₁, hσ₁inj, hn₁, hfix₁, hadd₁⟩ :=
    exists_collarPiece₁ φ R hloc₁ hinj₁ hc₁ hj₁s hj₁inj hj₁p hj₁ S₁ hS₁ hf₁ hf₁'
      (fun u v h h' => hl₁ u v h' h) (fun u v h h' => hl₁' u v h' h)
  obtain ⟨E, g, -, hg, -, hE, -, -⟩ := hadd₀ F
  obtain ⟨E', g', -, hg', -, hE', -, -⟩ := hadd₀ F'
  obtain ⟨H, l, l₀, hl, hl₀H, hH, -, -⟩ := hadd₁ E
  obtain ⟨H', l', l₀', hl', hl₀H', hH', -, -⟩ := hadd₁ E'
  have hnear : ∀ m, range (σ₁ ∘ j₀) ∈ 𝓝 (W.incl₀ m) := fun m => by
    rw [← (hfix₁ m).1]
    exact TriangulationB.range_comp_mem_nhds (hσ₁.isClosedEmbedding hσ₁inj).isEmbedding (hn₀ m)
      ((hfix₁ m).1.symm ▸ (hfix₁ m).2)
  obtain ⟨U, L, hU, hbd, hL⟩ := exists_agree_of_common_pieces H H' hnear hn₁
    (hl₀H.comp hg) (hl₀H'.comp hg') hl hl'
  exact ⟨H, H', U, L, hU, hbd, hL, by rw [hH, hE, Matrix.mul_assoc],
    by rw [hH', hE', Matrix.mul_assoc]⟩

end HQFT.StateSum.Filling

end
