/-
Tests for derived external and tensor products of equivariant sheaves.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.DerivedTensor
import Canon.AlgebraicGeometry.EquivariantSheaf.Exactness
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.BoundedCoherent
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.DerivedExternalTriangle
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.DerivedTensorOpen
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.DerivedTensorSymmetry
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ExternalProductFree
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ExternalProductSingle
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.LineModel
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Point
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PullbackExternal
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SingleObjects
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TensorUnit
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.DerivedFree

/-!
# Tests for derived external and tensor products

The derived external product is exact in both variables, commutes with shifts and is the total
complex on complexes.  In degree zero it is the external product, free sheaves giving free sheaves,
and the cohomology of the product of a sheaf and an object is the product of the sheaf and the
cohomology.  The derived tensor product of the free sheaves generated on one open in weights `a` and
`b` is the free sheaf generated there in weight `a + b`, with no cohomology in other degrees; so
the structure sheaf is a unit on free sheaves.  It is symmetric and associative with the structure
sheaf as unit, and on an open its cohomology on two sheaves is `Tor` over the functions there.  On a
point lines of weights `a` and `b` give the line of weight `a + b` in degree zero and nothing else.
The sheaf of the origin of the line, which is not flat, tensored with itself has weight one in
degree `-1`.
-/

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram.EquivariantDerivedTensorSanity

open CategoryTheory CategoryTheory.Linear Limits DirectSum TensorProduct Opposite LaurentCoaction
  LaurentPolynomial External ComplexShape Pretriangulated

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q}

/-- The free module with one generator at an open and a weight. -/
abbrev freeModule (A₀ : X.Site) : X.Modules := RightModule.corep ℂ A₀

instance : Localization.Lifting₂ DerivedCategory.Q DerivedCategory.Q
    (HomologicalComplex.quasiIso X.Modules (up ℤ)) (HomologicalComplex.quasiIso Y.Modules (up ℤ))
    (externalTotal X Y ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q)
    (derivedExternalProduct X Y) := by
  delta derivedExternalProduct
  infer_instance

/-- In degree zero the derived external product is the external product. -/
theorem nonempty_derivedExternalProduct_single (M : X.Modules) (N : Y.Modules) :
    Nonempty (((derivedExternalProduct X Y).obj
        ((DerivedCategory.singleFunctor X.Modules 0).obj M)).obj
        ((DerivedCategory.singleFunctor Y.Modules 0).obj N) ≅
      (DerivedCategory.singleFunctor (X.prod Y).Modules 0).obj
        (((externalProduct X Y).obj M).obj N)) :=
  ⟨((Localization.Lifting₂.iso DerivedCategory.Q DerivedCategory.Q
      (HomologicalComplex.quasiIso X.Modules (up ℤ)) (HomologicalComplex.quasiIso Y.Modules (up ℤ))
      (externalTotal X Y ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q)
      (derivedExternalProduct X Y)).app _).app _ ≪≫
    DerivedCategory.Q.mapIso (externalTotalSingleIso M N)⟩

/-- On complexes the derived external product is the total complex of the external products of the
terms. -/
theorem nonempty_derivedExternalProduct_Q_iso (K : CochainComplex X.Modules ℤ)
    (L : CochainComplex Y.Modules ℤ) :
    Nonempty (((derivedExternalProduct X Y).obj (DerivedCategory.Q.obj K)).obj
        (DerivedCategory.Q.obj L) ≅
      DerivedCategory.Q.obj (HomologicalComplex.mapBifunctor K L (externalProduct X Y) (up ℤ))) :=
  ⟨((Localization.Lifting₂.iso DerivedCategory.Q DerivedCategory.Q
      (HomologicalComplex.quasiIso X.Modules (up ℤ)) (HomologicalComplex.quasiIso Y.Modules (up ℤ))
      (externalTotal X Y ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q)
      (derivedExternalProduct X Y)).app K).app L⟩

/-- The external product of a shifted object with another is shifted, on either side. -/
theorem nonempty_derivedExternalProduct_shift_iso (A : DerivedCategory X.Modules)
    (B : DerivedCategory Y.Modules) (n : ℤ) :
    Nonempty (((derivedExternalProduct X Y).obj (A⟦n⟧)).obj B ≅
        (((derivedExternalProduct X Y).obj A).obj B)⟦n⟧) ∧
      Nonempty (((derivedExternalProduct X Y).obj A).obj (B⟦n⟧) ≅
        (((derivedExternalProduct X Y).obj A).obj B)⟦n⟧) :=
  ⟨⟨(((derivedExternalProduct X Y).flip.obj B).commShiftIso n).app A⟩,
    ⟨(((derivedExternalProduct X Y).obj A).commShiftIso n).app B⟩⟩

/-- The derived external product is exact in the first variable. -/
theorem exists_distinguished_left {T : Triangle (DerivedCategory X.Modules)}
    (hT : T ∈ distTriang (DerivedCategory X.Modules)) (B : DerivedCategory Y.Modules) :
    ∃ h, Triangle.mk (((derivedExternalProduct X Y).map T.mor₁).app B)
      (((derivedExternalProduct X Y).map T.mor₂).app B) h ∈
        distTriang (DerivedCategory (X.prod Y).Modules) :=
  ⟨_, ((derivedExternalProduct X Y).flip.obj B).map_distinguished T hT⟩

/-- The derived external product is exact in the second variable. -/
theorem exists_distinguished_right (A : DerivedCategory X.Modules)
    {T : Triangle (DerivedCategory Y.Modules)} (hT : T ∈ distTriang (DerivedCategory Y.Modules)) :
    ∃ h, Triangle.mk (((derivedExternalProduct X Y).obj A).map T.mor₁)
      (((derivedExternalProduct X Y).obj A).map T.mor₂) h ∈
        distTriang (DerivedCategory (X.prod Y).Modules) :=
  ⟨_, ((derivedExternalProduct X Y).obj A).map_distinguished T hT⟩

/-- The cohomology of the external product of a sheaf and an object is the external product of the
sheaf and the cohomology. -/
theorem nonempty_homology_derivedExternalProduct_iso (M : X.Modules)
    (B : DerivedCategory Y.Modules) (n : ℤ) :
    Nonempty ((DerivedCategory.homologyFunctor (X.prod Y).Modules n).obj
        (((derivedExternalProduct X Y).obj
          ((DerivedCategory.singleFunctor X.Modules 0).obj M)).obj B) ≅
      ((externalProduct X Y).obj M).obj
        ((DerivedCategory.homologyFunctor Y.Modules n).obj B)) := by
  let F := (externalProduct X Y).obj M
  let L := DerivedCategory.Q.objPreimage B
  let e : DerivedCategory.Q.obj L ≅ B := DerivedCategory.Q.objObjPreimageIso B
  let H := DerivedCategory.homologyFunctor (X.prod Y).Modules n
  exact ⟨H.mapIso ((derivedExternalProductObjSingleIso M).app B ≪≫
      F.mapDerivedCategory.mapIso e.symm ≪≫ F.mapDerivedCategoryFactors.app L) ≪≫
    (DerivedCategory.homologyFunctorFactors (X.prod Y).Modules n).app _ ≪≫
    (L.sc n).mapHomologyIso F ≪≫
    F.mapIso (((DerivedCategory.homologyFunctorFactors Y.Modules n).app L).symm ≪≫
      (DerivedCategory.homologyFunctor Y.Modules n).mapIso e)⟩

/-- The external product of a sheaf in degree `i` and one in degree `j` is their external product
in degree `i + j`. -/
theorem nonempty_derivedExternalProduct_singles_iso (M : X.Modules) (N : Y.Modules) (i j : ℤ) :
    Nonempty (((derivedExternalProduct X Y).obj
        ((DerivedCategory.singleFunctor X.Modules i).obj M)).obj
        ((DerivedCategory.singleFunctor Y.Modules j).obj N) ≅
      (DerivedCategory.singleFunctor (X.prod Y).Modules (i + j)).obj
        (((externalProduct X Y).obj M).obj N)) := by
  let S := (DerivedCategory.singleFunctors X.Modules).shiftIso (-i) i 0 (neg_add_cancel i)
  let T := (DerivedCategory.singleFunctors Y.Modules).shiftIso (-j) j 0 (neg_add_cancel j)
  let R := (DerivedCategory.singleFunctors (X.prod Y).Modules).shiftIso (-i) i 0
    (neg_add_cancel i)
  let R' := (DerivedCategory.singleFunctors (X.prod Y).Modules).shiftIso (-j) (i + j) i (by omega)
  exact ⟨((derivedExternalProduct X Y).mapIso (S.app M).symm).app _ ≪≫
    ((derivedExternalProduct X Y).obj _).mapIso (T.app N).symm ≪≫
    (nonempty_derivedExternalProduct_shift_iso _ _ (-j)).2.some ≪≫
    (shiftFunctor _ (-j)).mapIso
      ((nonempty_derivedExternalProduct_shift_iso _ _ (-i)).1.some ≪≫
        (shiftFunctor _ (-i)).mapIso (nonempty_derivedExternalProduct_single M N).some ≪≫
        R.app _) ≪≫ R'.app _⟩

/-- The derived external product of free sheaves in degree zero is free in degree zero. -/
theorem nonempty_derivedExternalProduct_free_iso (U : P) (a : ℤ) (V : Q) (b : ℤ) :
    Nonempty (((derivedExternalProduct X Y).obj
        ((DerivedCategory.singleFunctor X.Modules 0).obj (freeModule ⟨U, a⟩))).obj
        ((DerivedCategory.singleFunctor Y.Modules 0).obj (freeModule ⟨V, b⟩)) ≅
      (DerivedCategory.singleFunctor (X.prod Y).Modules 0).obj
        (freeModule (⟨(U, V), a + b⟩ : (X.prod Y).Site))) :=
  ⟨(nonempty_derivedExternalProduct_single _ _).some ≪≫
    (DerivedCategory.singleFunctor (X.prod Y).Modules 0).mapIso
      (externalFreeIso ⟨U, a⟩ ⟨V, b⟩).symm⟩

/-- Along the diagonal the bimodule at `((U, U), w)` is free at `(U, w)`. -/
def diagonalBimoduleIso (U : P) (w : ℤ) :
    (Map.diagonal X).bimodule.obj (op (⟨(U, U), w⟩ : (X.prod X).Site)) ≅
      freeModule (⟨U, w⟩ : X.Site) :=
  ObjectProperty.isoMk _ <| NatIso.ofComponents
    (fun B => LinearEquiv.toModuleIso
      { toFun := fun f => (⟨f.1, f.2.1, fun hn => f.2.2 fun h => hn h.1⟩ :
          (⟨U, w⟩ : X.Site) ⟶ B)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun f => ⟨f.1, f.2.1, fun hn => f.2.2 fun h => hn ⟨h, h⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl })
    fun {B B'} g => ModuleCat.hom_ext <| LinearMap.ext fun f => Subtype.ext <| by
      show Map.resMul g f.1 = Site.compVal (⟨U, w⟩ : X.Site) f.1 g.1
      by_cases h : B.pos ≤ B'.pos
      · rw [Map.resMul_apply g h,
          Site.compVal_eq (fun hn => f.2.2 fun h' => hn h'.1) _ h]
      · rw [Map.resMul, dif_neg h, Site.compVal_of_not_le _ g h]
        rfl

/-- **The derived tensor product of free sheaves on one open** is free there, in the sum of the
weights and in degree zero. -/
theorem nonempty_derivedTensor_free_iso (U : P) (a b : ℤ) :
    Nonempty (((derivedTensor X).obj
        ((DerivedCategory.singleFunctor X.Modules 0).obj (freeModule ⟨U, a⟩))).obj
        ((DerivedCategory.singleFunctor X.Modules 0).obj (freeModule ⟨U, b⟩)) ≅
      (DerivedCategory.singleFunctor X.Modules 0).obj (freeModule (⟨U, a + b⟩ : X.Site))) :=
  ⟨(derivedPullback (Map.diagonal X)).mapIso
      (nonempty_derivedExternalProduct_free_iso U a U b).some ≪≫
    RightModule.derivedFreeIso (Map.diagonal X).bimodule ⟨(U, U), a + b⟩ ≪≫
    (DerivedCategory.singleFunctor X.Modules 0).mapIso (diagonalBimoduleIso U (a + b))⟩

/-- The structure sheaf of an open is a unit for free sheaves on it. -/
theorem nonempty_derivedTensor_unit_iso (U : P) (a : ℤ) :
    Nonempty (((derivedTensor X).obj
        ((DerivedCategory.singleFunctor X.Modules 0).obj (freeModule ⟨U, 0⟩))).obj
        ((DerivedCategory.singleFunctor X.Modules 0).obj (freeModule ⟨U, a⟩)) ≅
      (DerivedCategory.singleFunctor X.Modules 0).obj (freeModule (⟨U, a⟩ : X.Site))) :=
  ⟨(nonempty_derivedTensor_free_iso U 0 a).some ≪≫ eqToIso (by rw [zero_add])⟩

/-! ### Laws -/

/-- **The structure sheaf is a unit**, for every object of the derived category. -/
theorem nonempty_derivedTensor_unitSheaf_iso :
    Nonempty ((derivedTensor X).obj
        ((DerivedCategory.singleFunctor X.Modules 0).obj (unitSheaf X)) ≅
      𝟭 (DerivedCategory X.Modules)) :=
  ⟨derivedTensorUnitIso X⟩

/-- The derived tensor product is symmetric, naturally in both variables. -/
theorem nonempty_derivedTensor_iso_flip : Nonempty (derivedTensor X ≅ (derivedTensor X).flip) :=
  ⟨derivedTensorSymmetry X⟩

/-- The derived tensor product is associative, naturally in the three variables. -/
theorem nonempty_derivedTensor_assoc_iso :
    Nonempty (bifunctorComp₁₂ (derivedTensor X) (derivedTensor X) ≅
      bifunctorComp₂₃ (derivedTensor X) (derivedTensor X)) :=
  ⟨derivedTensorAssoc X⟩

/-- **On an open the cohomology is `Tor` over the functions there**: that of a flat resolution of
the sections of the first sheaf, tensored with the sections of the second. -/
theorem nonempty_derivedTensor_sections_iso (M N : X.Modules) (U : P)
    {F : CochainComplex (ModuleCat.{0} (X.ring U)) ℤ} [F.IsStrictlyLE 0]
    (hF : ∀ p, Module.Flat (X.ring U) (F.X p))
    (π : F ⟶ (HomologicalComplex.single _ (up ℤ) 0).obj ((totFunctor U).obj M)) [QuasiIso π]
    (n : ℤ) :
    Nonempty ((totFunctor U).obj ((DerivedCategory.homologyFunctor X.Modules n).obj
        (((derivedTensor X).obj ((DerivedCategory.singleFunctor X.Modules 0).obj M)).obj
          ((DerivedCategory.singleFunctor X.Modules 0).obj N))) ≅
      (((MonoidalCategory.tensorRight ((totFunctor U).obj N)).mapHomologicalComplex
        (up ℤ)).obj F).homology n) := by
  obtain ⟨e⟩ := DerivedTensorOpen.nonempty_derivedTensor_single_iso M N
  obtain ⟨f⟩ := DerivedTensorOpen.nonempty_homology_diagonal_bar_iso M N U hF π n
  let s := DerivedCategory.singleFunctorIsoCompQ X.Modules 0
  exact ⟨(totFunctor U).mapIso ((DerivedCategory.homologyFunctor X.Modules n).mapIso
      (((derivedTensor X).mapIso (s.app M)).app _ ≪≫ ((derivedTensor X).obj _).mapIso (s.app N) ≪≫
        e) ≪≫ (DerivedCategory.homologyFunctorFactors X.Modules n).app _) ≪≫
    ((HomologicalComplex.sc _ n).mapHomologyIso (totFunctor U)).symm ≪≫ f⟩

/-! ### Points -/

/-- On a point a free module is a line of pure weight. -/
theorem nontrivial_free_point_iff (i : ℤ) (A : point.Site) :
    Nontrivial ((freeModule (⟨PUnit.unit, i⟩ : point.Site)).obj.obj A) ↔ A.wt = i := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨y, hy⟩ : ∃ y : (⟨PUnit.unit, i⟩ : point.Site) ⟶ A, y ≠ 0 := @exists_ne _ h 0
    exact hy (Subtype.ext (pointScalar_eq_zero (Ne.symm hne) y))
  · rintro rfl
    exact nontrivial_of_ne (𝟙 A : A ⟶ A) 0 fun e =>
      one_ne_zero (α := ℂ) (congrArg Subtype.val e)

/-- The degree `n` cohomology of the tensor product of two lines on a point. -/
abbrev linesTensor (a b n : ℤ) : point.Modules :=
  (DerivedCategory.homologyFunctor point.Modules n).obj
    (((derivedTensor point).obj
        ((DerivedCategory.singleFunctor point.Modules 0).obj (freeModule ⟨PUnit.unit, a⟩))).obj
      ((DerivedCategory.singleFunctor point.Modules 0).obj (freeModule ⟨PUnit.unit, b⟩)))

/-- Lines of weights `a` and `b` give a line of weight `a + b` in degree zero. -/
theorem nontrivial_linesTensor_iff (a b : ℤ) (A : point.Site) :
    Nontrivial ((linesTensor a b 0).obj.obj A) ↔ A.wt = a + b :=
  (((ObjectProperty.ι _ ⋙ (evaluation _ _).obj A).mapIso
    ((DerivedCategory.homologyFunctor point.Modules 0).mapIso
        (nonempty_derivedTensor_free_iso (X := point) PUnit.unit a b).some ≪≫
      (DerivedCategory.nonempty_homology_singleFunctor_iso _ 0 0).some ≪≫
      HomologicalComplex.singleObjHomologySelfIso _ 0 _)).toLinearEquiv.toEquiv.nontrivial_congr
    ).trans (nontrivial_free_point_iff (a + b) A)

/-- And nothing in the other degrees. -/
theorem isZero_linesTensor (a b n : ℤ) (hn : n ≠ 0) : IsZero (linesTensor a b n) :=
  (HomologicalComplex.isZero_single_obj_homology (up ℤ) 0 _ n hn).of_iso
    ((DerivedCategory.homologyFunctor point.Modules n).mapIso
        (nonempty_derivedTensor_free_iso (X := point) PUnit.unit a b).some ≪≫
      (DerivedCategory.nonempty_homology_singleFunctor_iso _ 0 n).some)

/-- The degree `n` cohomology of the external product of two lines on two points. -/
abbrev linesExternal (a b n : ℤ) : (point.prod point).Modules :=
  (DerivedCategory.homologyFunctor (point.prod point).Modules n).obj
    (((derivedExternalProduct point point).obj
        ((DerivedCategory.singleFunctor point.Modules 0).obj (freeModule ⟨PUnit.unit, a⟩))).obj
      ((DerivedCategory.singleFunctor point.Modules 0).obj (freeModule ⟨PUnit.unit, b⟩)))

/-- The weight spaces of a point. -/
theorem mem_piece_point_iff {e : ℤ} {r : ℂ} :
    r ∈ point.piece PUnit.unit e ↔
      Algebra.ofId ℂ ℂ[T;T⁻¹] r = LaurentPolynomial.C r * T e :=
  Iff.rfl

/-- The functions of a point have weight zero. -/
theorem mem_piece_point (r : ℂ) : (r : ℂ) ∈ point.piece PUnit.unit 0 := by
  refine mem_piece_point_iff.2 ?_
  simp [Algebra.ofId_apply, LaurentPolynomial.algebraMap_apply]

/-- A function of the product of two points has weight zero. -/
theorem eq_zero_of_mem_piece_prod_point {d : ℤ} (hd : d ≠ 0)
    {r : (point.prod point).ring (PUnit.unit, PUnit.unit)}
    (hr : r ∈ (point.prod point).piece (PUnit.unit, PUnit.unit) d) : r = 0 := by
  have h0 : r ∈ (point.prod point).piece (PUnit.unit, PUnit.unit) 0 := by
    clear hr
    induction r using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | tmul a b =>
      exact (mem_piece _).2 (prodCoaction_tmul (i := 0) (j := 0)
        (mem_piece_point a) (mem_piece_point b))
    | add s t hs ht => exact add_mem hs ht
  have h := congrArg (fun p => p.coeff d) (((mem_piece _).1 hr).symm.trans ((mem_piece _).1 h0))
  simpa [coeff_C_mul_T, hd, Ne.symm hd] using h

/-- The external product of lines lives in weight `a + b`. -/
theorem nontrivial_linesExternal_iff (a b : ℤ) (A : (point.prod point).Site) :
    Nontrivial ((linesExternal a b 0).obj.obj A) ↔ A.wt = a + b := by
  refine (((ObjectProperty.ι _ ⋙ (evaluation _ _).obj A).mapIso
    ((DerivedCategory.homologyFunctor (point.prod point).Modules 0).mapIso
        (nonempty_derivedExternalProduct_free_iso (X := point) (Y := point) PUnit.unit a
          PUnit.unit b).some ≪≫
      (DerivedCategory.nonempty_homology_singleFunctor_iso _ 0 0).some ≪≫
      HomologicalComplex.singleObjHomologySelfIso _ 0 _)).toLinearEquiv.toEquiv.nontrivial_congr
    ).trans ?_
  obtain ⟨⟨u, v⟩, k⟩ := A
  constructor
  · intro h
    by_contra hne
    obtain ⟨y, hy⟩ : ∃ y : (⟨(PUnit.unit, PUnit.unit), a + b⟩ : (point.prod point).Site) ⟶
      ⟨(u, v), k⟩, y ≠ 0 := @exists_ne _ h 0
    exact hy (Subtype.ext (eq_zero_of_mem_piece_prod_point (sub_ne_zero.2 hne) y.2.1))
  · rintro rfl
    refine nontrivial_of_ne
      (𝟙 (⟨(u, v), a + b⟩ : (point.prod point).Site)) 0 fun e => ?_
    have h := congrArg (TensorProduct.lid ℂ ℂ) (congrArg Subtype.val e)
    exact one_ne_zero (α := ℂ) ((TensorProduct.lid_tmul (1 : ℂ) (1 : ℂ)).trans (mul_one 1)
      |>.symm.trans (h.trans (map_zero _)))

/-! ### The origin of the line -/

section Origin

open Pretriangulated DerivedCategory

/-- The free module in weight `a` on the line, in degree zero. -/
abbrev lineFree (a : ℤ) : DerivedCategory weightOneLine.Modules :=
  (singleFunctor weightOneLine.Modules 0).obj (freeModule (lineAt a))

/-- The sheaf of the origin, in degree zero. -/
abbrev lineOrigin : DerivedCategory weightOneLine.Modules :=
  (singleFunctor weightOneLine.Modules 0).obj originSheaf

/-- The part of weight one of the cohomology in degree `n`. -/
abbrev weightOnePart (n : ℤ) : DerivedCategory weightOneLine.Modules ⥤ ModuleCat.{0} ℂ :=
  homologyFunctor weightOneLine.Modules n ⋙ RightModule.valueAt ℂ (lineAt 1)

/-- Tensored on the right, the sequence of the origin gives a triangle. -/
theorem exists_triangle_tensor_right (B : DerivedCategory weightOneLine.Modules) :
    ∃ T ∈ distTriang (DerivedCategory weightOneLine.Modules),
      Nonempty (T.obj₁ ≅ ((derivedTensor weightOneLine).obj (lineFree 1)).obj B) ∧
      Nonempty (T.obj₂ ≅ ((derivedTensor weightOneLine).obj (lineFree 0)).obj B) ∧
      Nonempty (T.obj₃ ≅ ((derivedTensor weightOneLine).obj lineOrigin).obj B) := by
  let e := derivedExternalProductRightIso weightOneLine weightOneLine B
  exact ⟨_, (derivedPullback (Map.diagonal weightOneLine)).map_distinguished _
      ((HomologicalComplex₂.derivedTotalisation _
        (isInvertedBy_externalRight _ _ _)).map_distinguished
          _ shortExact_originSheaf.singleTriangle_distinguished),
    ⟨(derivedPullback _).mapIso (e.app _)⟩, ⟨(derivedPullback _).mapIso (e.app _)⟩,
    ⟨(derivedPullback _).mapIso (e.app _)⟩⟩

/-- Tensored on the left, the sequence of the origin gives a triangle. -/
theorem exists_triangle_tensor_left (A : DerivedCategory weightOneLine.Modules) :
    ∃ T ∈ distTriang (DerivedCategory weightOneLine.Modules),
      Nonempty (T.obj₁ ≅ ((derivedTensor weightOneLine).obj A).obj (lineFree 1)) ∧
      Nonempty (T.obj₂ ≅ ((derivedTensor weightOneLine).obj A).obj (lineFree 0)) ∧
      Nonempty (T.obj₃ ≅ ((derivedTensor weightOneLine).obj A).obj lineOrigin) := by
  let e := derivedExternalProductLeftIso weightOneLine weightOneLine A
  exact ⟨_, (derivedPullback (Map.diagonal weightOneLine)).map_distinguished _
      ((HomologicalComplex₂.derivedTotalisation _
        (isInvertedBy_externalLeft _ _ _)).map_distinguished
          _ shortExact_originSheaf.singleTriangle_distinguished),
    ⟨(derivedPullback _).mapIso (e.app _)⟩, ⟨(derivedPullback _).mapIso (e.app _)⟩,
    ⟨(derivedPullback _).mapIso (e.app _)⟩⟩

/-- A free module has cohomology in degree zero only. -/
theorem isZero_weightOnePart_free (a n : ℤ) (h : n ≠ 0) :
    IsZero ((weightOnePart n).obj (lineFree a)) :=
  (RightModule.valueAt ℂ (lineAt 1)).map_isZero
    ((HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℤ) 0 _ n h).of_iso
      (nonempty_homology_singleFunctor_iso _ 0 n).some)

/-- In degree zero it has the morphisms of weights. -/
theorem nonempty_weightOnePart_free_iso (a : ℤ) :
    Nonempty ((weightOnePart 0).obj (lineFree a) ≅ ModuleCat.of ℂ (lineAt a ⟶ lineAt 1)) :=
  ⟨(RightModule.valueAt ℂ (lineAt 1)).mapIso
    ((nonempty_homology_singleFunctor_iso _ 0 0).some ≪≫
      HomologicalComplex.singleObjHomologySelfIso _ 0 _)⟩

/-- The functions of weight `1 - a` on the line form a line for `a ≤ 1`. -/
theorem nonempty_lineHom_equiv (a : ℤ) (ha : a ≤ 1) :
    Nonempty ((lineAt a ⟶ lineAt 1) ≃ₗ[ℂ] ℂ) :=
  ⟨{ toFun := fun f => (show Polynomial ℂ from f.1).coeff (1 - a).toNat
     map_add' := fun _ _ => Polynomial.coeff_add _ _ _
     map_smul' := fun c f => Polynomial.coeff_smul c (show Polynomial ℂ from f.1) _
     invFun := fun r => ⟨Polynomial.monomial (1 - a).toNat r,
       mem_piece_weightOneLine.2 (by
         rw [if_pos (show (0 : ℤ) ≤ 1 - a by omega)]
         simp),
       fun hn => absurd le_rfl hn⟩
     left_inv := fun f => Subtype.ext (by
       have h := mem_piece_weightOneLine.1 f.2.1
       rw [if_pos (show (0 : ℤ) ≤ 1 - a by omega)] at h
       exact h.symm)
     right_inv := fun r => by simp }⟩

/-- **Two origins of the line meet in excess: weight one appears in degree `-1`.** -/
theorem not_isZero_originTensor_neg_one :
    ¬ IsZero ((weightOnePart (-1)).obj
      (((derivedTensor weightOneLine).obj lineOrigin).obj lineOrigin)) := fun hz => by
  have free (a b : ℤ) :=
    (nonempty_derivedTensor_free_iso (X := weightOneLine) PUnit.unit a b).some
  have h01 : (-1 : ℤ) + 1 = 0 := rfl
  let V := RightModule.valueAt ℂ (lineAt 1)
  obtain ⟨R, hR, ⟨r₁⟩, ⟨r₂⟩, ⟨r₃⟩⟩ := exists_triangle_tensor_right (lineFree 1)
  obtain ⟨S, hS, ⟨s₁⟩, ⟨s₂⟩, ⟨s₃⟩⟩ := exists_triangle_tensor_right (lineFree 0)
  obtain ⟨T, hT, ⟨t₁⟩, ⟨t₂⟩, ⟨t₃⟩⟩ := exists_triangle_tensor_left lineOrigin
  have two : IsZero ((weightOnePart 0).obj R.obj₁) :=
    (ModuleCat.isZero_iff_subsingleton.2 ⟨fun f g => Subtype.ext (by
      have hf (f : lineAt (1 + 1) ⟶ lineAt 1) : (f.1 : Polynomial ℂ) = 0 := by
        rw [mem_piece_weightOneLine.1 f.2.1, if_neg (by show ¬ (0 : ℤ) ≤ 1 - (1 + 1); omega)]
      exact (hf f).trans (hf g).symm)⟩).of_iso
      ((weightOnePart 0).mapIso (r₁ ≪≫ free 1 1) ≪≫ (nonempty_weightOnePart_free_iso _).some)
  have r0 : IsZero ((weightOnePart (-1)).obj R.obj₃) :=
    ((HomologySequence.exact₃ R hR (-1) 0 h01).map V).isZero_of_both_zeros
      (((isZero_weightOnePart_free _ (-1) (by decide)).of_iso
        ((weightOnePart (-1)).mapIso (r₂ ≪≫ free 0 1))).eq_of_src _ _)
      (two.eq_of_tgt _ _)
  have r1 : ¬ IsZero ((weightOnePart 0).obj R.obj₃) := fun h => by
    have h2 : IsZero ((weightOnePart 0).obj R.obj₂) :=
      ((HomologySequence.exact₂ R hR 0).map V).isZero_of_both_zeros
        (two.eq_of_src _ _) (h.eq_of_tgt _ _)
    have := ModuleCat.isZero_iff_subsingleton.1 (h2.of_iso
      ((weightOnePart 0).mapIso (r₂ ≪≫ free 0 1) ≪≫
        (nonempty_weightOnePart_free_iso _).some ≪≫
        (nonempty_lineHom_equiv (0 + 1) (by omega)).some.toModuleIso).symm)
    exact one_ne_zero (α := ℂ) (Subsingleton.elim (1 : ℂ) 0)
  have t0 : IsZero ((weightOnePart (-1)).obj S.obj₃) :=
    (((HomologySequence.exact₂ T hT (-1)).map V).isZero_of_both_zeros
      ((r0.of_iso ((weightOnePart (-1)).mapIso (t₁ ≪≫ r₃.symm))).eq_of_src _ _)
      ((hz.of_iso ((weightOnePart (-1)).mapIso t₃)).eq_of_tgt _ _)).of_iso
      ((weightOnePart (-1)).mapIso (s₃ ≪≫ t₂.symm))
  let g := (weightOnePart 0).map S.mor₁
  have hg : Mono g :=
    ((HomologySequence.exact₁ S hS (-1) 0 h01).map V).mono_g (t0.eq_of_src _ _)
  have hb : Function.Bijective g.hom := by
    have line (a : ℤ) (ha : a + 0 ≤ 1) {Z : DerivedCategory weightOneLine.Modules}
        (e : Z ≅ lineFree (a + 0)) : Nonempty ((weightOnePart 0).obj Z ≅ ModuleCat.of ℂ ℂ) :=
      ⟨(weightOnePart 0).mapIso e ≪≫ (nonempty_weightOnePart_free_iso _).some ≪≫
        (nonempty_lineHom_equiv _ ha).some.toModuleIso⟩
    obtain ⟨i₁⟩ := line 1 (by decide) (s₁ ≪≫ free 1 0)
    obtain ⟨i₂⟩ := line 0 (by decide) (s₂ ≪≫ free 0 0)
    let f : ℂ →ₗ[ℂ] ℂ := (i₁.inv ≫ g ≫ i₂.hom).hom
    have hf : Function.Injective f := (ModuleCat.mono_iff_injective _).1 inferInstance
    have hs := LinearMap.injective_iff_surjective.1 hf
    exact ⟨(ModuleCat.mono_iff_injective _).1 hg, fun y => by
      obtain ⟨x, hx⟩ := hs (i₂.hom.hom y)
      exact ⟨i₁.inv.hom x, i₂.toLinearEquiv.injective hx⟩⟩
  have he : Epi g := (ModuleCat.epi_iff_surjective _).2 hb.2
  have s0 : IsZero ((weightOnePart 0).obj S.obj₃) :=
    ((HomologySequence.exact₃ S hS 0 1 rfl).map V).isZero_of_both_zeros
      ((cancel_epi g).1 (Eq.trans (((weightOnePart 0).map_comp _ _).symm.trans
        (by rw [comp_distTriang_mor_zero₁₂ _ hS, Functor.map_zero])) comp_zero.symm))
      (((isZero_weightOnePart_free _ 1 (by decide)).of_iso
        ((weightOnePart 1).mapIso (s₁ ≪≫ free 1 0))).eq_of_tgt _ _)
  refine r1 ((((HomologySequence.exact₁ T hT (-1) 0 h01).map V).isZero_of_both_zeros
    ((hz.of_iso ((weightOnePart (-1)).mapIso t₃)).eq_of_src _ _)
    ((s0.of_iso ((weightOnePart 0).mapIso (t₂ ≪≫ s₃.symm))).eq_of_tgt _ _)).of_iso
      ((weightOnePart 0).mapIso (r₃ ≪≫ t₁.symm)))

end Origin

end AlgebraicGeometry.GradedRingDiagram.EquivariantDerivedTensorSanity

end
