import Canon.CategoryTheory.Linear.ModuleOverCategory
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

namespace CategoryTheory

open MonoidalCategory Limits

universe v u u₁

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [SymmetricCategory V]
  {A : Type u₁} [EnrichedCategory V A]

namespace EnrichedRightModule

/-- The multispan of `P ⊗_A N` in the printed order: `P Y ⊗ A(X, Y) ⊗ N X ⇉ P X ⊗ N X, P Y ⊗ N Y`,
the actions of `P` and of `N` read through the braiding.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §4.3, unnumbered.
Catalogue: qt-con-tensor-product-over-a-category-coend. -/
@[simps]
abbrev printedCoendIndex (P : EnrichedRightModule V A) (N : EnrichedLeftModule V A) :
    MultispanIndex ⟨A × A, A, fun p => p.1, fun p => p.2⟩ V where
  left p := P.obj p.2 ⊗ (p.1 ⟶[V] p.2) ⊗ N.obj p.1
  right X := P.obj X ⊗ N.obj X
  fst p := (α_ _ _ _).inv ≫ (β_ (P.obj p.2) (p.1 ⟶[V] p.2)).hom ▷ N.obj p.1 ≫
    P.act p.1 p.2 ▷ N.obj p.1
  snd p := P.obj p.2 ◁ (β_ (p.1 ⟶[V] p.2) (N.obj p.1)).hom ≫ P.obj p.2 ◁ N.act p.1 p.2

/-- The braiding `N X ⊗ (A(X, Y) ⊗ P Y) ≅ P Y ⊗ (A(X, Y) ⊗ N X)` on the sources of the multispan.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §4.3, unnumbered.
Catalogue: qt-con-tensor-product-over-a-category-coend. -/
def coendLeftIso (N H P : V) : N ⊗ (H ⊗ P) ≅ P ⊗ (H ⊗ N) :=
  β_ N (H ⊗ P) ≪≫ whiskerRightIso (β_ H P) N ≪≫ α_ P H N

/-- The dictionary on `fst`: `N ◁ act_P` against the printed action on `P`.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §4.3, unnumbered.
Catalogue: qt-con-tensor-product-over-a-category-coend. -/
theorem coendLeftIso_fst {N H P P' : V} (actP : H ⊗ P ⟶ P') :
    N ◁ actP ≫ (β_ N P').hom =
      (coendLeftIso N H P).hom ≫ (α_ P H N).inv ≫ (β_ P H).hom ▷ N ≫ actP ▷ N := by
  simp only [coendLeftIso, Iso.trans_hom, whiskerRightIso_hom, Category.assoc,
    Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, SymmetricCategory.symmetry, id_whiskerRight,
    Category.id_comp, BraidedCategory.braiding_naturality_right]

/-- The dictionary on `snd`: `act_N ▷ P` against the printed action on `N`.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §4.3, unnumbered.
Catalogue: qt-con-tensor-product-over-a-category-coend. -/
theorem coendLeftIso_snd {N H P N' : V} (actN : N ⊗ H ⟶ N') :
    (α_ N H P).inv ≫ actN ▷ P ≫ (β_ N' P).hom =
      (coendLeftIso N H P).hom ≫ P ◁ (β_ H N).hom ≫ P ◁ actN := by
  simp only [coendLeftIso, Iso.trans_hom, whiskerRightIso_hom, Category.assoc,
    BraidedCategory.braiding_naturality_left]
  simp only [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom,
    Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% (BraidedCategory.yang_baxter N H P), ← whiskerLeft_comp, ← whiskerLeft_comp,
    SymmetricCategory.symmetry_assoc]

/-- The isomorphism of multispans from `coendIndex P N` to the printed `printedCoendIndex P N`:
`coendLeftIso` on the sources, the braiding `N X ⊗ P X ≅ P X ⊗ N X` on the targets.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §4.3, unnumbered.
Catalogue: qt-con-tensor-product-over-a-category-coend. -/
def coendIndexIsoPrinted (P : EnrichedRightModule V A) (N : EnrichedLeftModule V A) :
    (P.coendIndex N).multispan ≅ (P.printedCoendIndex N).multispan :=
  NatIso.ofComponents
    (fun
      | .left p => coendLeftIso (N.obj p.1) (p.1 ⟶[V] p.2) (P.obj p.2)
      | .right X => β_ (N.obj X) (P.obj X))
    (by
      rintro (p | X) _ (_ | p | p)
      · exact (Category.id_comp _).trans (Category.comp_id _).symm
      · exact coendLeftIso_fst (P.act p.1 p.2)
      · exact (Category.assoc _ _ _).trans
          (coendLeftIso_snd (P := P.obj p.2) (N.act p.1 p.2))
      · exact (Category.id_comp _).trans (Category.comp_id _).symm)

/-- The printed multispan has a colimit when the library's one does.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §4.3, unnumbered.
Catalogue: qt-con-tensor-product-over-a-category-coend. -/
instance instHasMulticoequalizerPrintedCoendIndex (P : EnrichedRightModule V A)
    (N : EnrichedLeftModule V A) [HasMulticoequalizer (P.coendIndex N)] : HasMulticoequalizer (P.printedCoendIndex N) :=
  hasColimit_of_iso (P.coendIndexIsoPrinted N).symm

/-- `P ⊗_A N` is the coend in the printed order, `multicoequalizer (printedCoendIndex P N)`.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §4.3, unnumbered.
Catalogue: qt-lem-tensor-product-over-a-category-in-the-printed-order. -/
noncomputable def coendTensorIsoPrinted (P : EnrichedRightModule V A)
    (N : EnrichedLeftModule V A) [HasMulticoequalizer (P.coendIndex N)] :
    P.coendTensor N ≅ multicoequalizer (P.printedCoendIndex N) :=
  HasColimit.isoOfNatIso (P.coendIndexIsoPrinted N)

/-- The legs match: `π_X ≫ iso = β ≫ π'_X`, `π'` the printed legs `P X ⊗ N X ⟶ P ⊗_A N`.
See more: Costello, Topological conformal field theories and Calabi–Yau categories, §4.3, unnumbered.
Catalogue: qt-lem-tensor-product-over-a-category-in-the-printed-order. -/
theorem π_coendTensorIsoPrinted_hom (P : EnrichedRightModule V A) (N : EnrichedLeftModule V A)
    [HasMulticoequalizer (P.coendIndex N)] (X : A) :
    Multicoequalizer.π (P.coendIndex N) X ≫ (P.coendTensorIsoPrinted N).hom =
      (β_ (N.obj X) (P.obj X)).hom ≫ Multicoequalizer.π (P.printedCoendIndex N) X :=
  HasColimit.isoOfNatIso_ι_hom _ _

end EnrichedRightModule

end CategoryTheory
