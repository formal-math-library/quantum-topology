/-
The finite tensor categories in the Morita category of finitely cocomplete linear categories form a
symmetric monoidal uple Segal space.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.CellPart.Segal
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Rows.Morita
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.TensorPart.Closure

/-!
# The Segal conditions of the part on the finite tensor categories

In the `Γ`-object of composite algebras in the rows of `Rex_k`, the part on the finite tensor
categories and the finite bimodule categories is a union of path components at every level.  Given a
labelling of this part by strings of finite tensor categories, it inherits the Segal conditions.

## Main results

* `ComparisonTheorems.TCPresentation.isNUpleSegal_tensorPart`, `isWeakEquivalence_segal_tensorPart`: the
  Segal conditions of the part on the finite tensor categories.
-/

universe w u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge InfinityCat TensorCat
open Published2.DuskinNerve CobordismLow.DualLink
open BraidedDualizability.BrTensModel.Small (UTrans)

namespace ComparisonTheorems.TCPresentation

section CellPart

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
  {P₀ : ((A.obj (1 : ℕ)).obj (op (zeroIndex n))) _⦋0⦌ → Prop}
  {P₁ : ((A.obj (1 : ℕ)).obj (op ((cellIndexFunctor 1 n).obj (⦋1⦌, ⦋0⦌)))) _⦋0⦌ → Prop}

/-- The identities cut a point out of itself. -/
theorem part_id {m : (Fin n → SimplexCategory)ᵒᵖ} (y : ((A.obj (1 : ℕ)).obj m) _⦋0⦌) :
    picardSubgroupoid.part A (𝟙 _) (𝟙 m.unop) (𝟙 ⦋0⦌) y = y := by
  unfold picardSubgroupoid.part
  rw [op_id, op_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id]
  rfl

/-- The objects of the part have the given property. -/
theorem prop_of_mem_range_object {y : ((A.obj (1 : ℕ)).obj (op (zeroIndex n))) _⦋0⦌}
    (hy : y ∈ Set.range (((cellPart.inclusion A P₀ P₁).app (1 : ℕ)).app _ |>.app (op ⦋0⦌))) :
    P₀ y := by
  obtain ⟨z, rfl⟩ := hy
  exact (congrArg P₀ (part_id z.1)).mp ((z.2 (𝟙 _) (𝟙 _)).1 (𝟙 _))

/-- The 1-morphisms of the part have the given property. -/
theorem prop_of_mem_range_morphism
    {y : ((A.obj (1 : ℕ)).obj (op ((cellIndexFunctor 1 n).obj (⦋1⦌, ⦋0⦌)))) _⦋0⦌}
    (hy : y ∈ Set.range (((cellPart.inclusion A P₀ P₁).app (1 : ℕ)).app _ |>.app (op ⦋0⦌))) :
    P₁ y := by
  obtain ⟨z, rfl⟩ := hy
  exact (congrArg P₁ (part_id z.1)).mp ((z.2 (𝟙 _) (𝟙 _)).2 (𝟙 _))

end CellPart

variable {k : Type w} [Field k] {Y : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1)}
  {ι : Y ⟶ rowsAmbient (rows (RexOp.{w} k)) 1}

/-- Equivalence to an algebra is a property of path components. -/
theorem IsEquivalentToAlgebra.of_π₀ {K : Fin (1 + 1 + 1) → SimplexCategory}
    {y y' : ((Y.obj (1 : ℕ)).obj (op K)) _⦋0⦌} (h : SSet.π₀.mk y = SSet.π₀.mk y')
    {J : Fin 1 → SimplexCategory} {a : RexAlgebra.{w} k J}
    (hy : IsEquivalentToAlgebra ι y a) : IsEquivalentToAlgebra ι y' a := by
  obtain ⟨z, g, hz, hg⟩ := hy
  exact ⟨z, g, h.symm.trans hz, hg⟩

variable (ι) in
/-- The part on the finite tensor categories is a union of path components at every level. -/
theorem isComponentInclusion_tensorPart (m : SegalGamma)
    (K : (Fin (1 + 1 + 1) → SimplexCategory)ᵒᵖ) :
    IsComponentInclusion (((tensorPart.inclusion ι).app m).app K) :=
  isComponentInclusion_cellPart (fun _ _ h ⟨C, hC⟩ => ⟨C, hC.of_π₀ h⟩)
    (fun _ _ h ⟨C, D, M, hM⟩ => ⟨C, D, M, hM.of_π₀ h⟩) m K

variable (h : IsAlgRowsEmbedding (rexProj k) ι)

include h

/-- The part on the finite tensor categories consists of Kan complexes. -/
theorem kanComplex_tensorPart (m : SegalGamma) (K : (Fin (1 + 1 + 1) → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex (((tensorPart ι).obj m).obj K) :=
  have := kanComplex_of_isAlgRowsEmbedding h m K
  (isComponentInclusion_tensorPart ι m K).kanComplex

variable {P : Canon.TensorMoritaDiagram.{w}} {d : Canon.TensorMoritaCellData k P}
  {U : UTrans P.stringSpace.anchored (toGammaSpace (tensorPart ι))} (hU : IsLabelling d U)
  (h₁ : ∀ (C D : FinTensorCat.{w, w, w + 1} k) (M : FinBimodCat k C D)
    (y : ((Y.obj (1 : ℕ)).obj (op ((cellIndexFunctor 1 3).obj (⦋1⦌, ⦋0⦌)))) _⦋0⦌),
    IsEquivalentToAlgebra ι y (bimoduleAlgebra M) →
      y ∈ Set.range (((tensorPart.inclusion ι).app (1 : ℕ)).app _ |>.app (op ⦋0⦌)))

include hU h₁

/-- The part on the finite tensor categories consists of 3-uple Segal spaces. -/
theorem isNUpleSegal_tensorPart (m : SegalGamma) : IsNUpleSegal ((tensorPart ι).obj m) := by
  refine isNUpleSegal_cellPart (fun _ _ h ⟨C, hC⟩ => ⟨C, hC.of_π₀ h⟩)
    (fun _ _ h ⟨C, D, M, hM⟩ => ⟨C, D, M, hM.of_π₀ h⟩) ?_ (isNUpleSegal_of_isAlgRowsEmbedding h m)
  rintro t ⟨C, D, M, hM⟩ ⟨C', D', M', hM'⟩
  have e : CategoryTheory.Prod.sectL SimplexCategory ⦋0⦌ ⋙ cellIndexFunctor 1 3 =
      CategoryTheory.Prod.sectL SimplexCategory (Canon.MultiSimplex.zero 2) ⋙
        Canon.MultiSimplex.cons 2 :=
    Functor.pi_ext _ _ fun i => by fin_cases i <;> rfl
  exact prop_of_mem_range_morphism (mem_range_composite (isComponentInclusion_tensorPart ι) hU
    (isNUpleSegal_of_isAlgRowsEmbedding h _) e t (h₁ _ _ _ _ hM) (h₁ _ _ _ _ hM'))

variable (h₀ : ∀ (C : FinTensorCat.{w, w, w + 1} k)
  (y : ((Y.obj (1 : ℕ)).obj (op (zeroIndex 3))) _⦋0⦌), IsEquivalentToAlgebra ι y (tensorAlgebra C) →
    y ∈ Set.range (((tensorPart.inclusion ι).app (1 : ℕ)).app _ |>.app (op ⦋0⦌)))

include h₀

/-- The part on the finite tensor categories satisfies the Segal condition of `Γ`. -/
theorem isWeakEquivalence_segal_tensorPart [PerfectField k] (m : ℕ)
    (K : (Fin (1 + 1 + 1) → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (Limits.Pi.lift fun β : Fin m =>
      ((tensorPart ι).map (SegalGamma.segalMorphism m β)).app K) := by
  have hi := isComponentInclusion_tensorPart ι
  have hA := isWeakEquivalence_segal_of_isAlgRowsEmbedding h
  refine isWeakEquivalence_pi_lift_cellPart (fun _ _ h ⟨C, hC⟩ => ⟨C, hC.of_π₀ h⟩)
    (fun _ _ h ⟨C, D, M, hM⟩ => ⟨C, D, M, hM.of_π₀ h⟩) (fun y => ?_) ?_ (fun y => ?_) ?_
    (kanComplex_of_isAlgRowsEmbedding h) (hA m K)
  · exact prop_of_mem_range_object (mem_range_map_unit d U hi (hA 0 _) y _)
  · rintro y ⟨C, hC⟩ ⟨D, hD⟩
    refine prop_of_mem_range_object (mem_range_map_objects hi hU (hA 2 _) (fun β => ?_) _)
    fin_cases β
    exacts [h₀ _ _ hC, h₀ _ _ hD]
  · exact prop_of_mem_range_morphism (mem_range_map_unit d U hi (hA 0 _) y _)
  · rintro y ⟨C, D, M, hM⟩ ⟨C', D', M', hM'⟩
    refine prop_of_mem_range_morphism (mem_range_map_edges hi hU (kanComplex_tensorPart h _)
      (congrArg op (funext fun i => by fin_cases i <;> rfl)) (hA 2 _) (fun β => ?_) _)
    fin_cases β
    exacts [h₁ _ _ _ _ hM, h₁ _ _ _ _ hM']

end ComparisonTheorems.TCPresentation
