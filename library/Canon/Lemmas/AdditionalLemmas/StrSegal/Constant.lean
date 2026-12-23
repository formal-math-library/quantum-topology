import Canon.Lemmas.AdditionalLemmas.PBordSegal.Constant
import Canon.Lemmas.AdditionalLemmas.StrSegal.Basic

/-!
# Structured bordisms that are cut everywhere in one direction

A family of structured bordisms with a single interval in one direction does not depend on its
intervals in the later directions: the spaces of structured bordisms are essentially constant behind
a `0`.

## Main definitions

* `AdditionalLemmas.StrSegal.onPart`: the structure of a family on its part over smaller boxes.

## Main results

* `AdditionalLemmas.StrSegal.isEssentiallyConstant_freeze`: essential constancy behind a `0`.
-/

open CategoryTheory Simplicial Opposite Bundle HigherCat HigherBord AdditionalLemmas.PBordSegal

namespace AdditionalLemmas.StrSegal

variable {r n d l : ℕ} {k k' : Fin d → ℕ} {X : Type} [TopologicalSpace X] {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {E : X → Type} [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E]

/-- The structure of a family, on the part `τ` of it over smaller boxes. -/
noncomputable def onPart (σ : StrSimplex F E r n d k l) (τ : PBordSimplex r n d k' l)
    (h : τ.M = σ.M ∩ Prod.snd ⁻¹' boxFamily τ.I) : StrSimplex F E r n d k' l :=
  have hv (x) (hx : x ∈ τ.M) : verticalSpace τ.M x = verticalSpace σ.M x := by
    rw [h, verticalSpace_inter_box σ.M τ.I (τ.subset_box x hx)]
  .ofContinuous τ (fun x => σ.base ⟨x.1, (h.subset x.2).1⟩)
    (σ.continuous_base.comp (continuous_subtype_val.subtype_mk _))
    (fun x => (LinearEquiv.ofEq _ _ (hv x.1 x.2)).trans (σ.triv ⟨x.1, (h.subset x.2).1⟩))
    (σ.continuous_triv.comp (f := fun p : verticalBundle τ.M =>
      (⟨p.1, (h.subset p.2.1).1, hv _ p.2.1 ▸ p.2.2⟩ : verticalBundle σ.M))
      (continuous_subtype_val.subtype_mk _))

section Slide

variable {τ : ExtSimplex l → ℝ} (hτ : ExtSimplex.IsSmooth τ) (σ : StrSimplex F E r n d k l)
  {g : ∀ j, Fin (k j + 1) →o Fin (k j + 1)} {i : Fin d} (hi : k i = 0)
  (hg : ∀ j, g j = OrderHom.id ∨ i < j)

/-- The intervals of a structured family that is cut everywhere in the direction `i` slide in the
later directions to a selection of them. -/
noncomputable def slide : StrSimplex F E r n d k l :=
  onPart σ (PBordSegal.slide hτ σ.toPBordSimplex hi hg) rfl

/-- The slide is natural in the parameters. -/
theorem spatial_slide {m : ℕ} (f : Fin (m + 1) → Fin (l + 1)) :
    (slide hτ σ hi hg).spatial f = slide (hτ.comp_map f) (σ.spatial f) hi hg :=
  StrSimplex.ext_total (PBordSegal.spatial_slide hτ _ hi hg f) fun _ _ _ => rfl

/-- The slide begins with the family itself. -/
theorem slide_zero : slide (ExtSimplex.isSmooth_const 0) σ hi hg = σ :=
  StrSimplex.ext_total (PBordSegal.slide_zero _ hi hg) fun _ _ _ => rfl

/-- The slide ends with the selected intervals. -/
theorem slide_one : slide (ExtSimplex.isSmooth_const 1) σ hi hg = σ.reindex g :=
  StrSimplex.ext_total (PBordSegal.slide_one _ hi hg) fun _ _ _ => rfl

end Slide

variable (F E) in
/-- **Structured bordisms with a single interval in the direction `i` do not depend on the intervals
in the later directions**, up to weak equivalence. -/
theorem isEssentiallyConstant_freeze (r n : ℕ) (i : Fin d) (k : Fin d → SimplexCategory) :
    IsEssentiallyConstant ((freezeFunctor i k).op ⋙ PBordStrV F E r n d) :=
  isEssentiallyConstant_freeze_of_mk_eq (fun {K} g i hi hg => by
    have hg' : ∀ j, (g j).toOrderHom = OrderHom.id ∨ i < j := fun j =>
      (hg j).imp_left fun h => by rw [h]; rfl
    exact (mk_eq_mk_of_smooth (A := (PBordStrV F E r n d).obj (op K))
      (B := (PBordStrV F E r n d).obj (op K)) (fun σ τ hτ => slide hτ σ hi hg')
      (fun f σ τ hτ => spatial_slide hτ σ hi hg' _) (fun σ => slide_zero σ hi hg')
      fun σ => slide_one σ hi hg').symm) i k

end AdditionalLemmas.StrSegal
