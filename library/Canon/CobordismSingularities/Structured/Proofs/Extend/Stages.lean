import Canon.CobordismSingularities.Structured.Proofs.Extend.Sections

/-!
# Stages of a deformation

A deformation is built in stages: each stage is a homotopy that depends on data extending from
faces, is defined where the previous stages end, and need not keep the subcomplex at all times.
It is enough that on the subcomplex it starts and ends as a homotopy within it does.

## Main results

* `CobordismSingularities.Extend.exists_subHomotopicId_stage`: one stage.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite HigherCat

noncomputable section

namespace CobordismSingularities.Extend

open Test (IsSubHomotopicId)

variable {B T : SSet.{u}} {S P Q : B.Subcomplex} {f : B ⟶ B}

/-- **One stage.** After a map homotopic to the identity relative to `S` that lands in `P`, a
homotopy `H` over `P` that depends on data extending from faces, and agrees at both ends over `S`
with a homotopy `H'` within `S`, gives such a map landing where `H` ends. -/
theorem exists_subHomotopicId_stage (hf : IsSubHomotopicId S f)
    (hP : ∀ (L : SimplexCategoryᵒᵖ) (x : B.obj L), f.app L x ∈ P.obj L)
    {π : T ⟶ (P : SSet.{u})} (hπ : HasExtensions π) (H : T ⊗ Δ[1] ⟶ B)
    (h₀ : SSet.ι₀ ≫ H = π ≫ P.ι)
    (H' : ((S.preimage (π ≫ P.ι) : T.Subcomplex) : SSet.{u}) ⊗ Δ[1] ⟶ (S : SSet.{u}))
    (h₀' : SSet.ι₀ ≫ H' ≫ S.ι = (S.preimage (π ≫ P.ι)).ι ≫ π ≫ P.ι)
    (h₁' : SSet.ι₁ ≫ H' ≫ S.ι = (S.preimage (π ≫ P.ι)).ι ≫ SSet.ι₁ ≫ H)
    (hQ : ∀ (L : SimplexCategoryᵒᵖ) (y : T.obj L), (SSet.ι₁ ≫ H).app L y ∈ Q.obj L) :
    ∃ g : B ⟶ B, IsSubHomotopicId S g ∧
      ∀ (L : SimplexCategoryᵒᵖ) (x : B.obj L), g.app L x ∈ Q.obj L := by
  obtain ⟨s, hs⟩ := exists_section hπ
  obtain ⟨hf₁, f', hf', hf₂⟩ := hf
  have hrange : SSet.Subcomplex.range f ≤ P := by
    rintro L _ ⟨x, rfl⟩
    exact hP L x
  let c : B ⟶ T := SSet.Subcomplex.lift f hrange ≫ s
  have hc : c ≫ π ≫ P.ι = f := by
    rw [Category.assoc, reassoc_of% hs]
    exact SSet.Subcomplex.lift_ι f hrange
  let c' : (S : SSet.{u}) ⟶ ((S.preimage (π ≫ P.ι) : T.Subcomplex) : SSet.{u}) :=
    SSet.Subcomplex.lift (S.ι ≫ c) (by
      rintro L _ ⟨x, rfl⟩
      show (c ≫ π ≫ P.ι).app L x.1 ∈ S.obj L
      rw [hc]
      exact (congrArg (fun g => g.app L x) hf') ▸ (f'.app L x).2)
  have hc' : c' ≫ (S.preimage (π ≫ P.ι)).ι = S.ι ≫ c := SSet.Subcomplex.lift_ι _ _
  refine ⟨c ≫ SSet.ι₁ ≫ H, ⟨?_, c' ≫ SSet.ι₁ ≫ H', ?_, ?_⟩, fun L x => hQ L (c.app L x)⟩
  · refine (Test.mk_eq_of_pairing (c ▷ _ ≫ H) ?_ (SSet.ι₁_comp_assoc _ _)).symm.trans hf₁
    rw [SSet.ι₀_comp_assoc, h₀, hc]
  · rw [Category.assoc, Category.assoc, h₁', reassoc_of% hc']
  · refine (Test.mk_eq_of_pairing (c' ▷ _ ≫ H') ?_ (SSet.ι₁_comp_assoc _ _)).symm.trans hf₂
    rw [← cancel_mono S.ι, Category.assoc, Category.assoc, SSet.ι₀_comp_assoc, h₀',
      reassoc_of% hc', hc, hf']

end CobordismSingularities.Extend
