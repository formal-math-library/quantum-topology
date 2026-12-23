import Canon.CategoryTheory.Abelian.ResolutionDeformation
import Canon.CategoryTheory.Enriched.LiftingProperties
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.Embedding.StupidTrunc
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.Algebra.Homology.HomotopyCofiber
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.AlgebraicTopology.RelativeCellComplex.Basic
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty

universe w w' u v

open CategoryTheory Limits HomotopicalAlgebra

namespace ChainComplex

section Suspension

variable {V : Type u} [Category.{v} V] [Preadditive V]

/-- The `n`-fold suspension `ΣⁿX = X ⊗ Sⁿ` of a chain complex: `(ΣⁿX)_k = X_{k-n}` with the
differential of `X`, unsigned (in `X ⊗ Sⁿ` the Koszul sign falls on the second factor, whose
differential is zero).
Original citation: May, Ponto, More Concise Algebraic Topology, §18.1.
See more: Barthel–May–Riehl, Six model structures for DG-modules over DGAs, arXiv:1310.1159, §1.1;
Lück, A Basic Introduction to Surgery Theory.
Catalogue: ht-con-suspension-of-a-chain-complex. -/
def suspension (n : ℤ) (X : ChainComplex V ℤ) : ChainComplex V ℤ where
  X k := X.X (k - n)
  d i j := X.d (i - n) (j - n)
  shape i j h := X.shape _ _ (by simp only [ComplexShape.down_Rel] at h ⊢; omega)
  d_comp_d' _ _ _ _ _ := X.d_comp_d _ _ _

/-- The `n`-fold suspension as a functor `X ↦ ΣⁿX`: a chain map `f : X ⟶ Y` goes to the chain
map with `(Σⁿf)_k = f_{k-n}`.
Original citation: May, Ponto, More Concise Algebraic Topology, §18.1.
See more: Barthel–May–Riehl, Six model structures for DG-modules over DGAs, arXiv:1310.1159, §1.1;
Lück, A Basic Introduction to Surgery Theory.
Catalogue: ht-con-suspension-of-a-chain-complex. -/
def suspensionFunctor (n : ℤ) : ChainComplex V ℤ ⥤ ChainComplex V ℤ where
  obj := suspension n
  map f :=
    { f := fun k => f.f (k - n)
      comm' := fun _ _ _ => by dsimp only [suspension]; cat_disch }
  map_id _ := rfl
  map_comp _ _ := rfl

end Suspension

variable (R : Type u) [Ring R]

/-- The algebraic homotopy group `πₙ(X)`: the group of morphisms from `Sⁿ` to `X` in the homotopy
category of underlying chain complexes of abelian groups (the `R`-module structure forgotten),
where `Sⁿ = ℤ` in degree `n`; it is an abelian group as a hom-group of the homotopy category.
Original citation: May, Ponto, More Concise Algebraic Topology, §18.1.
See more: Barthel–May–Riehl, Six model structures for DG-modules over DGAs, arXiv:1310.1159, §1.1;
Lück, A Basic Introduction to Surgery Theory.
Catalogue: ht-def-homotopy-groups-of-a-chain-complex-algebraic-homotopy-groups. -/
abbrev HomotopyGroup (n : ℤ) (X : ChainComplex (ModuleCat.{u} R) ℤ) : Type u :=
  (HomotopyCategory.quotient AddCommGrpCat.{u} (ComplexShape.down ℤ)).obj
      ((HomologicalComplex.single AddCommGrpCat.{u} (ComplexShape.down ℤ) n).obj
        (AddCommGrpCat.of (ULift.{u} ℤ))) ⟶
    (HomotopyCategory.quotient AddCommGrpCat.{u} (ComplexShape.down ℤ)).obj
      (((forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).mapHomologicalComplex _).obj X)

/-- The boundary inclusion `Sⁿ⁻¹ ⟶ Dⁿ` (identity of `R` in degree `n - 1`), the generating
cofibrations `I` of the q-model structure.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 18.4.1.
See more: Barthel–May–Riehl, Six model structures for DG-modules over DGAs, arXiv:1310.1159,
Definition 1.2; Remark 1.3.
Catalogue: ht-def-q-fibration-algebraic-serre-fibration. -/
noncomputable def sphereToDisk (n : ℤ) : sphere R (n - 1) ⟶ disk R n :=
  HomologicalComplex.mkHomFromSingle
    (HomologicalComplex.doubleXIso₁ (𝟙 (ModuleCat.of R R)) _ (by omega)).inv
    (fun _ _ => by
      rw [show (disk R n).d (n - 1) _ = 0 from
        HomologicalComplex.double_d_eq_zero₀ _ _ _ _ (by omega)]
      exact Limits.comp_zero)

/-- The q-fibrations: maps with the right lifting property against
`J = {i₀ : Dⁿ ⟶ Dⁿ ⊗ I | n ∈ ℤ}`, with `Dⁿ ⊗ I` the cylinder on the disk `Dⁿ`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 18.4.1.
See more: Barthel–May–Riehl, Six model structures for DG-modules over DGAs, arXiv:1310.1159,
Definition 1.2; Remark 1.3.
Catalogue: ht-def-q-fibration-algebraic-serre-fibration. -/
def qFibrations : MorphismProperty (ChainComplex (ModuleCat.{u} R) ℤ) :=
  (MorphismProperty.ofHoms fun n : ℤ => HomologicalComplex.cylinder.ι₀ (disk R n)).rlp

/-- The q-cofibrations: maps with the left lifting property against every map that is both a
q-fibration and a quasi-isomorphism.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 18.4.1.
See more: Barthel–May–Riehl, Six model structures for DG-modules over DGAs, arXiv:1310.1159,
Definition 1.2; Remark 1.3.
Catalogue: ht-def-q-cofibration-algebraic-cofibration. -/
def qCofibrations : MorphismProperty (ChainComplex (ModuleCat.{u} R) ℤ) :=
  (qFibrations R ⊓ HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.down ℤ)).llp

end ChainComplex

namespace ChainComplex

variable {V : Type u} [Category.{v} V] [HasZeroMorphisms V] [HasZeroObject V]

open scoped Classical in
/-- The skeletal filtration term `X_{≤q}`: the subcomplex of elements of degree `≤ q` (the
stupid truncation along `ComplexShape.embeddingDownIntLE q`, `i ↦ q - i`), as an object over `X`
via its inclusion.
Original citation: May, Ponto, More Concise Algebraic Topology, Remark 18.4.6.
See more: Stacks Project, Homological Algebra, Section 15; Barthel–May–Riehl, Six model structures for
DG-modules over DGAs, arXiv:1310.1159, Definition 6.2; Mustaţă, D-modules and singularities, Example
A.19.
Catalogue: ht-con-filtrations-of-an-i-cell-complex. -/
noncomputable def skeleton (q : ℤ) (X : ChainComplex V ℤ) : Over X :=
  Over.mk (Y := X.stupidTrunc (ComplexShape.embeddingDownIntLE q))
    { f := fun k => if hk : ∃ a, (ComplexShape.embeddingDownIntLE q).f a = k then
          (X.stupidTruncXIso _ hk.choose_spec).hom else 0
      comm' := fun i j hij => by
        simp only [ComplexShape.down_Rel] at hij
        by_cases hi : ∃ a, (ComplexShape.embeddingDownIntLE q).f a = i
        · have hj : ∃ b, (ComplexShape.embeddingDownIntLE q).f b = j := ⟨hi.choose + 1, by
            have := hi.choose_spec
            simp only [ComplexShape.embeddingDownIntLE_f] at this ⊢; push_cast; omega⟩
          rw [dif_pos hi, dif_pos hj]
          simp only [HomologicalComplex.stupidTrunc, HomologicalComplex.stupidTruncXIso,
            HomologicalComplex.extend_d_eq _ _ hi.choose_spec hj.choose_spec,
            HomologicalComplex.restriction_d_eq _ _ hi.choose_spec hj.choose_spec,
            HomologicalComplex.restrictionXIso, Iso.trans_hom, eqToIso.hom, eqToIso.inv,
            Category.assoc, Iso.inv_hom_id_assoc]
          simp only [eqToHom_trans, eqToHom_refl, Category.comp_id]
        · rw [dif_neg hi]
          exact (HomologicalComplex.isZero_stupidTrunc_X _ _ _ (fun a h => hi ⟨a, h⟩)).eq_of_src
            _ _ }

variable (R : Type u) [Ring R]

/-- The filtration `F_j X` of a (relative) `I`-cell complex by its successive terms, each over
`X` via its structure map; `I = {Sⁿ⁻¹ ⟶ Dⁿ}` and `F_j X` may have elements of any degree.
Original citation: May, Ponto, More Concise Algebraic Topology, Remark 18.4.6.
See more: Malkiewich, Spectra and stable homotopy theory, Example 5.1.2.
Catalogue: ht-con-filtrations-of-an-i-cell-complex. -/
def cellFiltration {J : Type w'} [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]
    {X₀ X : ChainComplex (ModuleCat.{u} R) ℤ} {f : X₀ ⟶ X}
    (c : RelativeCellComplex.{w} (fun (_ : J) => sphereToDisk R) f) : J ⥤ Over X :=
  c.F.toOver X c.incl.app (fun g => (c.incl.naturality g).trans (Category.comp_id _))

end ChainComplex
