/-
The cells of 3- and 4-morphisms compared with those of a presented space.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.LabelsThree
import Canon.BraidedDualizability.BrFusDuals.Proofs.ThreeCells.CellsEnd
import Canon.Lemmas.BraidedDualizability.ThreeCells.BinaryTransfer
import Mathlib.CategoryTheory.Bicategory.End
import Mathlib.CategoryTheory.Preadditive.Transfer

/-!
# Cells read in a presented space

The labelled 3- and 4-morphisms of a presented space have the 1- and 2-morphisms of the cells,
composed in the same way on pairs; associators and unitors are those of the space. So the linear
structure, finiteness, regularity and growth carry over, and adjunctions of cells give binary
adjunction data in the space.

* `BraidedDualizability.ThreeCells.readBack`, `comparison`: the two directions.
* `BraidedDualizability.ThreeCells.exists_isBinaryAdjunction`: binary data for every labelled
  3-morphism on both sides.
* `BraidedDualizability.ThreeCells.exists_regular_cell`, `exists_measure_cell`.
-/

noncomputable section

namespace BraidedDualizability.ThreeCells

open CategoryTheory Bicategory PrTensor HigherCat HigherCat.NUpleSimplicialSpace Reading

universe v w w' u u'

variable {k : Type u} [Field k] {S : SubBrTens k}
  {B : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} {P : BrTensPresentation S B}
  {X Y : S.Obj} {C D : S.One X Y} {T : Type u'} [Bicategory.{w, w'} T]
  (K : Comparison (n := 0) (isComplete_twoHom P C D) T)

/-- The transformations of a 2-morphism of the space, as an equivalence. -/
def fourEquiv {i j : (threeLabels P C D).Bicat K} (f g : i ⟶ j) :
    (threeFunctor K f ⟶ threeFunctor K g) ≃ (f ⟶ g) :=
  Equiv.ofBijective _ (fourCell_bijective K f g)

/-- 1- and 2-morphisms of the space as cells. -/
def readBack (i j : (threeLabels P C D).Bicat K) :
    (i ⟶ j) ⥤ ((⟨i.val⟩ : Cells C D) ⟶ ⟨j.val⟩) where
  obj f := f
  map φ := (fourEquiv K _ _).symm φ
  map_id f := (Equiv.symm_apply_eq _).2 (fourCell_id K f).symm
  map_comp {f g h} φ ψ := by
    obtain ⟨a, rfl⟩ := (fourEquiv K f g).surjective φ
    obtain ⟨b, rfl⟩ := (fourEquiv K g h).surjective ψ
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact (Equiv.symm_apply_eq _).2 (fourCell_comp K a b).symm

/-- The reading is fully faithful. -/
def fullyFaithfulReadBack (i j : (threeLabels P C D).Bicat K) :
    (readBack K i j).FullyFaithful where
  preimage {f g} η := fourEquiv K f g η
  map_preimage {f g} η := (fourEquiv K f g).symm_apply_apply η
  preimage_map {f g} φ := (fourEquiv K f g).apply_symm_apply φ

instance (i j : (threeLabels P C D).Bicat K) : (readBack K i j).Faithful :=
  (fullyFaithfulReadBack K i j).faithful

/-- The reading commutes with whiskering on the left. -/
theorem readBack_whiskerLeft {i j l : (threeLabels P C D).Bicat K} (f : i ⟶ j) {g g' : j ⟶ l}
    (φ : g ⟶ g') : (readBack K i l).map (f ◁ φ) =
      (readBack K i j).obj f ◁ (readBack K j l).map φ := by
  obtain ⟨a, rfl⟩ := (fourEquiv K g g').surjective φ
  refine ((cellsData C D).map ⟨i.val⟩ ⟨l.val⟩).map_injective ?_
  refine Eq.trans ?_ (Cells.transformation_whiskerLeft (M := ⟨i.val⟩) (N := ⟨j.val⟩) (P := ⟨l.val⟩)
    ((readBack K i j).obj f) _).symm
  exact ((congrArg (fourEquiv K _ _).symm (whiskerLeft_fourCell K f a)).trans
    ((fourEquiv K _ _).symm_apply_apply _)).trans
      (congrArg (threeFunctor K f ◁ ·) ((fourEquiv K g g').symm_apply_apply a).symm)

/-- The reading commutes with whiskering on the right. -/
theorem readBack_whiskerRight {i j l : (threeLabels P C D).Bicat K} {f f' : i ⟶ j} (φ : f ⟶ f')
    (g : j ⟶ l) : (readBack K i l).map (φ ▷ g) =
      (readBack K i j).map φ ▷ (readBack K j l).obj g := by
  obtain ⟨a, rfl⟩ := (fourEquiv K f f').surjective φ
  refine ((cellsData C D).map ⟨i.val⟩ ⟨l.val⟩).map_injective ?_
  refine Eq.trans ?_ (Cells.transformation_whiskerRight (M := ⟨i.val⟩) (N := ⟨j.val⟩) (P := ⟨l.val⟩)
    _ ((readBack K j l).obj g)).symm
  exact ((congrArg (fourEquiv K _ _).symm (fourCell_whiskerRight K a g)).trans
    ((fourEquiv K _ _).symm_apply_apply _)).trans
      (congrArg (· ▷ threeFunctor K g) ((fourEquiv K f f').symm_apply_apply a).symm)

/-- Sums of 2-morphisms of the space. -/
instance cellPreadditive (i j : (threeLabels P C D).Bicat K) : Preadditive (i ⟶ j) :=
  Preadditive.ofFullyFaithful (fullyFaithfulReadBack K i j)

instance (i j : (threeLabels P C D).Bicat K) : (readBack K i j).Additive :=
  (fullyFaithfulReadBack K i j).additive_ofFullyFaithful

/-- Multiples of one 2-morphism of the space. -/
instance cellModule {i j : (threeLabels P C D).Bicat K} (f g : i ⟶ j) : Module k (f ⟶ g) :=
  (fullyFaithfulReadBack K i j).homEquiv.module k

/-- The reading is homogeneous. -/
theorem readBack_smul {i j : (threeLabels P C D).Bicat K} {f g : i ⟶ j} (r : k) (φ : f ⟶ g) :
    (readBack K i j).map (r • φ) = r • (readBack K i j).map φ :=
  ((fullyFaithfulReadBack K i j).homEquiv (X := f) (Y := g)).apply_symm_apply _

/-- Multiples of 2-morphisms of the space. -/
instance cellLinear (i j : (threeLabels P C D).Bicat K) : Linear k (i ⟶ j) where
  homModule f g := cellModule K f g
  smul_comp f g h r φ ψ := (readBack K i j).map_injective <| by
    rw [readBack_smul, Functor.map_comp, Functor.map_comp, readBack_smul, Linear.smul_comp]
  comp_smul f g h φ r ψ := (readBack K i j).map_injective <| by
    rw [readBack_smul, Functor.map_comp, Functor.map_comp, readBack_smul, Linear.comp_smul]

/-- Whiskering on the left is additive. -/
theorem cell_whiskerLeft_add {i j l : (threeLabels P C D).Bicat K} (f : i ⟶ j) {g g' : j ⟶ l}
    (φ ψ : g ⟶ g') : f ◁ (φ + ψ) = f ◁ φ + f ◁ ψ := by
  refine (readBack K i l).map_injective ?_
  rw [readBack_whiskerLeft, Functor.map_add, Functor.map_add, readBack_whiskerLeft,
    readBack_whiskerLeft]
  exact Cells.whiskerLeft_add ((readBack K i j).obj f) _ _

/-- Whiskering on the right is additive. -/
theorem cell_add_whiskerRight {i j l : (threeLabels P C D).Bicat K} {f f' : i ⟶ j} (φ ψ : f ⟶ f')
    (g : j ⟶ l) : (φ + ψ) ▷ g = φ ▷ g + ψ ▷ g := by
  refine (readBack K i l).map_injective ?_
  rw [readBack_whiskerRight, Functor.map_add, Functor.map_add, readBack_whiskerRight,
    readBack_whiskerRight]
  exact Cells.add_whiskerRight _ _ ((readBack K j l).obj g)

/-- Cells, compared with the space through composites of two 1-morphisms. -/
def comparison : BinaryComparison (Cells C D) ((threeLabels P C D).Bicat K) where
  obj a := ⟨a.val⟩
  hom a b :=
    { obj := fun f => f
      map := fun η => fourEquiv K (i := ⟨a.val⟩) (j := ⟨b.val⟩) _ _ η
      map_id := fun f => fourCell_id K (i := ⟨a.val⟩) (j := ⟨b.val⟩) f
      map_comp := fun η θ => fourCell_comp K (i := ⟨a.val⟩) (j := ⟨b.val⟩) η θ }
  isEquivalence a b :=
    { faithful := ⟨fun h => (fourEquiv K (i := ⟨a.val⟩) (j := ⟨b.val⟩) _ _).injective h⟩
      full := ⟨fun φ => (fourEquiv K (i := ⟨a.val⟩) (j := ⟨b.val⟩) _ _).surjective φ⟩
      essSurj := ⟨fun f => ⟨f, ⟨Iso.refl _⟩⟩⟩ }
  idIso _ := Iso.refl _
  compIso _ _ := Iso.refl _
  map_whiskerRight {a b c _ _} θ g :=
    (Category.comp_id _).trans
      (((congrArg (fourCell K (i := ⟨a.val⟩) (j := ⟨c.val⟩))
        (Cells.transformation_whiskerRight θ g)).trans
          (fourCell_whiskerRight K (i := ⟨a.val⟩) (j := ⟨b.val⟩) (l := ⟨c.val⟩) θ g).symm).trans
        (Category.id_comp _).symm)
  map_whiskerLeft {a b c} f {_ _} θ :=
    (Category.comp_id _).trans
      (((congrArg (fourCell K (i := ⟨a.val⟩) (j := ⟨c.val⟩))
        (Cells.transformation_whiskerLeft f θ)).trans
          (whiskerLeft_fourCell K (i := ⟨a.val⟩) (j := ⟨b.val⟩) (l := ⟨c.val⟩) f θ).symm).trans
        (Category.id_comp _).symm)

instance (a b : Cells C D) : ((comparison K).hom a b).Additive where
  map_add {f g} η θ :=
    (readBack K ⟨a.val⟩ ⟨b.val⟩).map_injective
      ((((fourEquiv K (i := ⟨a.val⟩) (j := ⟨b.val⟩) f g).symm_apply_apply _).trans
        (congrArg₂ (· + ·)
          ((fourEquiv K (i := ⟨a.val⟩) (j := ⟨b.val⟩) f g).symm_apply_apply η).symm
          ((fourEquiv K (i := ⟨a.val⟩) (j := ⟨b.val⟩) f g).symm_apply_apply θ).symm)).trans
        (readBack K ⟨a.val⟩ ⟨b.val⟩).map_add.symm)

variable (hS : S.IsBrFus) {i j : (threeLabels P C D).Bicat K}

include hS

/-- Every labelled 3-morphism has binary data of a right and of a left adjoint. -/
theorem exists_isBinaryAdjunction (f : i ⟶ j) :
    (∃ (g : j ⟶ i) (η : 𝟙 i ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 j), IsBinaryAdjunction η ε) ∧
      ∃ (g : j ⟶ i) (η : 𝟙 j ⟶ g ≫ f) (ε : f ≫ g ⟶ 𝟙 i), IsBinaryAdjunction η ε := by
  obtain ⟨⟨g, ⟨adj⟩⟩, g', ⟨adj'⟩⟩ :=
    Cells.exists_adjunctions hS (M := ⟨i.val⟩) (N := ⟨j.val⟩) f
  exact ⟨⟨g', _, _, (comparison K).isBinaryAdjunction adj'⟩,
    g, _, _, (comparison K).isBinaryAdjunction adj⟩

/-- Spaces of 2-morphisms of the space are finite-dimensional. -/
theorem finite_cell (f g : i ⟶ j) : Module.Finite k (f ⟶ g) :=
  have := Cells.finite_hom hS ((readBack K i j).obj f) ((readBack K i j).obj g)
  Module.Finite.of_injective
    ({ toFun := (readBack K i j).map
       map_add' := fun _ _ => (readBack K i j).map_add
       map_smul' := fun r φ => readBack_smul K r φ } :
      (f ⟶ g) →ₗ[k] ((readBack K i j).obj f ⟶ (readBack K i j).obj g))
    (readBack K i j).map_injective

omit hS

section Endomorphisms

variable {T' : Type u'} [Bicategory.{w, w'} T']
  (L : Comparison (n := 0) (isComplete_twoHom P C C) T')

/-- The identity 2-morphism, as a label. -/
abbrev regularLabel : (threeLabels P C C).Bicat L :=
  ⟨(Cells.regular C).val⟩

include hS

/-- 2-morphisms between endomorphisms of the identity 2-morphism are regular. -/
theorem exists_regular_cell {f g : regularLabel L ⟶ regularLabel L} (t : f ⟶ g) :
    ∃ s : g ⟶ f, t ≫ s ≫ t = t := by
  obtain ⟨s, hs⟩ := Cells.exists_regular hS ((readBack L _ _).map t)
  refine ⟨(fullyFaithfulReadBack L _ _).preimage s, (readBack L _ _).map_injective ?_⟩
  rw [Functor.map_comp, Functor.map_comp, Functor.FullyFaithful.map_preimage]
  exact hs

/-- The endomorphisms of the identity 2-morphism have a faithful measure of linear growth. -/
theorem exists_measure_cell :
    ∃ (F : (regularLabel L ⟶ regularLabel L) ⥤ ModuleCat.{u} k), F.Additive ∧ F.Faithful ∧
      (∀ f, FiniteDimensional k (F.obj f)) ∧
      ∀ G x : regularLabel L ⟶ regularLabel L, ∃ c : ℕ,
        ∀ (Z : regularLabel L ⟶ regularLabel L) (e : Z ⟶ Z),
          Module.finrank k (LinearMap.range (F.map (G ◁ x ◁ e)).hom) ≤
            c * Module.finrank k (LinearMap.range (F.map e).hom) := by
  obtain ⟨g, hg, hfin, hc⟩ := Cells.exists_measure hS C
  let R : (regularLabel L ⟶ regularLabel L) ⥤ (Cells.regular C ⟶ Cells.regular C) := readBack L _ _
  have : R.Additive := (fullyFaithfulReadBack L _ _).additive_ofFullyFaithful
  have : R.Faithful := (fullyFaithfulReadBack L _ _).faithful
  refine ⟨R ⋙ Cells.valueAtUnit C g, inferInstance, inferInstance, fun f => hfin _, fun G x => ?_⟩
  obtain ⟨c, hc⟩ := hc ((readBack L _ _).obj G) ((readBack L _ _).obj x)
  refine ⟨c, fun Z e => ?_⟩
  have h : (readBack L _ _).map (G ◁ x ◁ e) =
      (readBack L _ _).obj G ◁ (readBack L _ _).obj x ◁ (readBack L _ _).map e :=
    (readBack_whiskerLeft L G (x ◁ e)).trans (congrArg _ (readBack_whiskerLeft L x e))
  rw [Functor.comp_map, h]
  exact hc _ _

end Endomorphisms

end BraidedDualizability.ThreeCells
