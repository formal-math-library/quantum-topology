import Canon.AlgebraicTopology.Quasicategory.LimitOfDiagram
import Canon.AlgebraicTopology.Quasicategory.LimitOfDiagram.SliceOver
import Canon.InfinityFoundations.MappingSpace
import Canon.Lemmas.SSet.CoconeSpaceNerve

/-!
# The cones over a diagram in the two forms

Let `F : I ⟶ A` be a diagram in an ∞-category `A`.  The objects of the slice `A/F` are the cones
over `F`.  The library defines limits by another ∞-category of cones, `SSet.coneSpace F`, whose
objects are the same cones.

## Main definition

* `ComparisonTheorems.LimitOfDiagram.toConeOver c`: the cone that an object `c` of `A/F` is, as an object
  of `SSet.coneSpace F`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite

namespace ComparisonTheorems.LimitOfDiagram

variable {I A : SSet.{u}} {F : I ⟶ A} (c : (sliceOverDiagram F) _⦋0⦌)

/-- The apex `a` of a cone `(a, λ)`, an object of `A/F`: its image under the projection
`A/F ⟶ A`. -/
noncomputable def apex : A _⦋0⦌ :=
  (pullback.snd _ _ : sliceOverDiagram F ⟶ A).app _ c

/-- The natural transformation `λ` of a cone `(a, λ)`, an object of `A/F`, as an edge of
`Hom(I, A)`: the map `Δ¹ = Δ⁰ ⋆ Δ⁰ ⟶ Hom(I, A)` that its image in `Hom(I, A)/F` is. -/
noncomputable def edge : ((ihom I).obj A) _⦋1⦌ :=
  InfinityFoundations.coneOver ((pullback.fst _ _ : sliceOverDiagram F ⟶ _).app _ c)

/-- The natural transformation of a cone starts at the constant diagram at the apex. -/
theorem edge_source :
    ((ihom I).obj A).δ 1 (edge c) = (SSet.constDiagram I A).app _ (apex c) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := Export.sliceOverVertexForget (SSet.diagramVertex F)) (g := SSet.constDiagram I A))
      (op ⦋0⦌)) c
  refine Eq.trans ?_ ((InfinityFoundations.coneOver_base
    ((pullback.fst _ _ : sliceOverDiagram F ⟶ _).app (op ⦋0⦌) c)).symm.trans h)
  refine congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ => ((ihom I).obj A).map f.op (edge c)) ?_
  ext i : 3
  fin_cases i
  rfl

/-- The natural transformation of a cone ends at the diagram. -/
theorem edge_target : ((ihom I).obj A).δ 0 (edge c) = SSet.diagramVertex F := by
  refine Eq.trans ?_ (InfinityFoundations.coneOver_vertex
    ((pullback.fst _ _ : sliceOverDiagram F ⟶ _).app _ c))
  refine congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ => ((ihom I).obj A).map f.op (edge c)) ?_
  ext i : 3
  fin_cases i
  rfl

/-- The natural transformation of a cone as a homotopy `I × Δ¹ ⟶ A`. -/
noncomputable def homotopy : I ⊗ Δ[1] ⟶ A :=
  uncurry (SSet.yonedaEquiv.symm (edge c))

/-- The homotopy of a cone starts at the constant map at the apex. -/
theorem ι₀_homotopy : SSet.ι₀ ≫ homotopy c = SSet.const (apex c) := by
  have h : SSet.yonedaEquiv.symm (apex c) ≫ SSet.constDiagram I A =
      SSet.stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm (edge c) := by
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, edge_source]
    exact SSet.yonedaEquiv.injective (by simp)
  calc SSet.ι₀ ≫ homotopy c = lift (𝟙 I) (SSet.stdSimplex.isTerminalObj₀.from I) ≫
        I ◁ SSet.stdSimplex.δ 1 ≫ uncurry (SSet.yonedaEquiv.symm (edge c)) := rfl
    _ = SSet.const (apex c) := by
      rw [← uncurry_natural_left, ← h, SSet.constDiagram, uncurry_natural_left, uncurry_curry,
        whiskerLeft_snd, lift_snd_assoc, SSet.yonedaEquiv_symm_zero, SSet.comp_const]

/-- The homotopy of a cone ends at the diagram. -/
theorem ι₁_homotopy : SSet.ι₁ ≫ homotopy c = F := by
  have h : SSet.yonedaEquiv.symm (SSet.diagramVertex F) =
      SSet.stdSimplex.δ 0 ≫ SSet.yonedaEquiv.symm (edge c) := by
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, edge_target]
  calc SSet.ι₁ ≫ homotopy c = lift (𝟙 I) (SSet.stdSimplex.isTerminalObj₀.from I) ≫
        I ◁ SSet.stdSimplex.δ 0 ≫ uncurry (SSet.yonedaEquiv.symm (edge c)) := rfl
    _ = F := by
      rw [← uncurry_natural_left, ← h, SSet.diagramVertex, Equiv.symm_apply_apply, uncurry_curry,
        lift_fst_assoc, Category.id_comp]

/-- The legs of a cone `(a, λ)`: the natural transformation `λ` as a diagram `I ⟶ A^Δ¹` of edges
of `A`, those from `a` to the values of `F`. -/
noncomputable def legs : I ⟶ SimplicialCategory.sHom Δ[1] A :=
  curry ((β_ Δ[1] I).hom ≫ homotopy c)

/-- The legs of a cone start at the apex. -/
theorem legs_evVertex_zero :
    legs c ≫ A.evVertex 0 = SSet.const (apex c) ≫ A.toEHomStdSimplexZero := by
  rw [← ι₀_homotopy, SSet.comp_toEHomStdSimplexZero]
  exact SSet.curry_comp_eHomWhiskerRight _ _

/-- The legs of a cone end at the diagram. -/
theorem legs_evVertex_one : legs c ≫ A.evVertex 1 = F ≫ A.toEHomStdSimplexZero := by
  conv_rhs => rw [← ι₁_homotopy c, SSet.comp_toEHomStdSimplexZero]
  exact SSet.curry_comp_eHomWhiskerRight _ _

/-- The **cone `(a, λ)`** that an object of `A/F` is, as an object of the ∞-category
`SSet.coneSpace F` of cones by which the library defines limits: the object with the same apex `a`
and with the legs that make up the same natural transformation `λ`.  Every object of
`SSet.coneSpace F` is the cone of exactly one object of `A/F`.

Original citation: Cisinski (2019), Higher Categories and Homotopical Algebra, p.293.
See more: Lurie, Kerodon, Exercise 4.6.4.16 (Tag 02GK)
Convention: defined for every simplicial set `A`; in the usual definition `A` is an ∞-category. -/
noncomputable def toConeOver : SSet.ConeOver F :=
  SSet.yonedaEquiv (pullback.lift (SSet.const (SSet.diagramVertex (legs c)))
    (SSet.const (apex c)) (by
      rw [SSet.const_diagramVertex, SSet.const_diagramVertex]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, ← curry_natural_right, Category.assoc, legs_evVertex_zero,
          Category.assoc, lift_fst, ← curry_natural_left, whiskerLeft_snd_assoc]
        rfl
      · rw [Category.assoc, lift_snd, ← curry_natural_right, Category.assoc, legs_evVertex_one,
          Category.assoc, lift_snd, ← curry_natural_left, whiskerLeft_fst_assoc]))

end ComparisonTheorems.LimitOfDiagram
