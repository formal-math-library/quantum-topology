/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Assembly.CollaredMatrix
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Uniqueness.CollarSplit
import Canon.Lemmas.HQFT.CollarEmbedding

/-!
# The laws of stacking

A filling of the cylinder over a base stacks on a filling of an X-cobordism through a double
collar: a collar on each of the two numbers the vertices in between in the order of the mark, and
they amalgamate along a collar of the base.
-/

open CategoryTheory MonoidalCategory TensorCat Matrix
open scoped Manifold ContDiff

universe u w w' v₁ u₁ v'

noncomputable section

namespace HQFT.StateSum

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {X : Type v'} [TopologicalSpace X] {x : X}
  {φ : FundamentalGroup.Concat X x ≃* G} {R : Reps k γ}
  (hadd₀ : ∀ {W : XCobordism.{u} X x 2} {a : Mark x W.xBase₀} {b : Mark x W.xBase₁}
    (F : Filling W a b), ∃ F' : Filling W a b,
      F'.value φ R = F.value φ R * a.collarValue φ R ∧ StrictMono F'.ι₀)
  (hadd₁ : ∀ {W : XCobordism.{u} X x 2} {a : Mark x W.xBase₀} {b : Mark x W.xBase₁}
    (F : Filling W a b), ∃ F' : Filling W a b,
      F'.value φ R = b.collarValue φ R * F.value φ R ∧ StrictMono F'.ι₁ ∧
        ∀ s ∈ F'.T.faces, (∀ v ∈ s, v ∈ Set.range F'.ι₁) → ∃ t ∈ b.T.faces, t.image F'.ι₁ = s)

variable {W : XCobordism.{u} X x 2}
include hadd₀ hadd₁

open Classical in
/-- A filling of the cylinder over the incoming base stacks through a double collar. -/
theorem exists_value_eq_stack₀
    {a a' : Mark x W.xBase₀} {b : Mark x W.xBase₁} (F : Filling W a b)
    (A : Filling W.xBase₀.cylinderCobordism a' a) :
    ∃ F' : Filling W a' b,
      F'.value φ R = F.value φ R * a.collarValue φ R ^ 2 * cylValue φ R A := by
  obtain ⟨c, hloc, hinj, hc0⟩ := W.exists_baseCollar₀
  obtain ⟨j, hjs, hjinj, -, hjp, hj⟩ := W.exists_collarEmbedding₀ hloc hinj hc0
  obtain ⟨σ, -, -, -, -, h⟩ :=
    exists_amalgam_collar₀ φ R hloc hinj hc0 hjs hjinj hjp hj
  obtain ⟨F₁, hF₁, hmono⟩ := hadd₀ F
  obtain ⟨A₁, hA₁, hmono', hfull⟩ := hadd₁ A
  obtain ⟨F', -, -, -, -, -, hF'⟩ := h A₁ F₁
    (fun u v => hmono'.lt_iff_lt.trans hmono.lt_iff_lt.symm) (fun s hs _ => by
      obtain ⟨t, ht, hts⟩ := hfull _ hs fun v hv =>
        (Finset.mem_image.1 hv).imp fun _ h => h.2
      exact Finset.image_injective A₁.injective₁ hts ▸ ht)
  exact ⟨F', by rw [hF', hF₁, show cylValue φ R A₁ = a.collarValue φ R * cylValue φ R A from hA₁,
    sq, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]⟩

open Classical in
/-- A filling of the cylinder over the outgoing base stacks through a double collar. -/
theorem exists_value_eq_stack₁
    {a : Mark x W.xBase₀} {b b' : Mark x W.xBase₁} (F : Filling W a b)
    (B : Filling W.xBase₁.cylinderCobordism b b') :
    ∃ F' : Filling W a b',
      F'.value φ R = cylValue φ R B * b.collarValue φ R ^ 2 * F.value φ R := by
  obtain ⟨c, hloc, hinj, hc0⟩ := W.exists_baseCollar₁
  obtain ⟨j, hjs, hjinj, -, hjp, hj⟩ := W.exists_collarEmbedding₁ hloc hinj hc0
  obtain ⟨σ, -, -, -, -, h⟩ :=
    exists_amalgam_collar₁ φ R hloc hinj hc0 hjs hjinj hjp hj
  obtain ⟨F₁, hF₁, hmono, hfull⟩ := hadd₁ F
  obtain ⟨B₁, hB₁, hmono'⟩ := hadd₀ B
  obtain ⟨F', -, -, -, -, -, hF'⟩ := h F₁ B₁
    (fun u v => hmono.lt_iff_lt.trans hmono'.lt_iff_lt.symm) (fun s hs _ => by
      obtain ⟨t, ht, hts⟩ := hfull _ hs fun v hv =>
        (Finset.mem_image.1 hv).imp fun _ h => h.2
      exact Finset.image_injective F₁.injective₁ hts ▸ ht)
  exact ⟨F', by rw [hF', hF₁, show cylValue φ R B₁ = cylValue φ R B * b.collarValue φ R from hB₁,
    sq, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]⟩

end HQFT.StateSum

end
