/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Assembly.Transport
import Canon.Lemmas.HQFT.StateSum.Existence.Gluing

/-!
# The law of gluing

Two fillings whose middle marks correspond under the gluing X-homeomorphism glue through a double
collar: a collar on the end of each of them numbers the middle vertices in the order of the mark,
and after the collar on the first one no set of middle vertices is a simplex without being one of
the mark, so the two glue to a filling whose value is the product of their values.
-/

open CategoryTheory MonoidalCategory TensorCat Matrix
open scoped Manifold

universe u w w' v₁ u₁ v'

noncomputable section

namespace HQFT.StateSum

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {X : Type v'} [TopologicalSpace X] {x : X}
  {φ : FundamentalGroup.Concat X x ≃* G} {R : Reps k γ}

open Classical in
/-- Two fillings with corresponding middle marks glue through a double collar. -/
theorem exists_value_eq_glue
    (hadd₀ : ∀ {W : XCobordism.{u} X x 2} {a : Mark x W.xBase₀} {b : Mark x W.xBase₁}
      (F : Filling W a b), ∃ F' : Filling W a b,
        F'.value φ R = F.value φ R * a.collarValue φ R ∧ StrictMono F'.ι₀)
    (hadd₁ : ∀ {W : XCobordism.{u} X x 2} {a : Mark x W.xBase₀} {b : Mark x W.xBase₁}
      (F : Filling W a b), ∃ F' : Filling W a b,
        F'.value φ R = b.collarValue φ R * F.value φ R ∧ StrictMono F'.ι₁ ∧
          ∀ s ∈ F'.T.faces, (∀ v ∈ s, v ∈ Set.range F'.ι₁) → ∃ t ∈ b.T.faces, t.image F'.ι₁ = s)
    (hnat : ∀ {M N : XManifold.{u} X x 2} (f : M.XHomeomorph N) {m : Mark x M}
      {m' : Mark x N} (i : Mark.Iso f m m'),
      (m'.collarValue φ R).submatrix (i.colEquiv φ R) (i.colEquiv φ R) = m.collarValue φ R)
    {W₀ W₁ W : XCobordism.{u} X x 2} {f : W₀.xBase₁.XHomeomorph W₁.xBase₀}
    (D : XCobordism.Gluing W₀ W₁ W f) {a : Mark x W₀.xBase₀} {b : Mark x W₀.xBase₁}
    {d : Mark x W₁.xBase₁} (Z₀ : Filling W₀ a b) (Z₁ : Filling W₁ (b.push f) d) :
    ∃ Z : Filling W (a.push D.base₀) (d.push D.base₁),
      (Z.value φ R).submatrix ((Mark.pushIso D.base₁ d).colEquiv φ R)
          ((Mark.pushIso D.base₀ a).colEquiv φ R) =
        (Z₁.value φ R).submatrix id ((Mark.pushIso f b).colEquiv φ R) *
          b.collarValue φ R ^ 2 * Z₀.value φ R := by
  obtain ⟨F₀, hF₀, hmono₀, hfull⟩ := hadd₁ Z₀
  obtain ⟨F₁, hF₁, hmono₁⟩ := hadd₀ Z₁
  obtain ⟨Z, hZ⟩ := exists_filling_gluing D (Mark.pushIso f b) (Mark.pushIso D.base₀ a)
    (Mark.pushIso D.base₁ d) F₀ F₁ (fun u v => hmono₀.lt_iff_lt.trans hmono₁.lt_iff_lt.symm)
    (fun s hs _ => by
      obtain ⟨t, ht, hts⟩ := hfull _ hs fun v hv =>
        (Finset.mem_image.1 hv).imp fun _ h => h.2
      exact Finset.image_injective F₀.injective₁ hts ▸ ht)
  refine ⟨Z, ?_⟩
  rw [hZ φ R, hF₀, hF₁, sq, ← submatrix_mul_equiv (Z₁.value φ R) ((b.push f).collarValue φ R) id
    ((Mark.pushIso f b).colEquiv φ R) ((Mark.pushIso f b).colEquiv φ R), hnat f]
  simp only [Matrix.mul_assoc]

end HQFT.StateSum

end
