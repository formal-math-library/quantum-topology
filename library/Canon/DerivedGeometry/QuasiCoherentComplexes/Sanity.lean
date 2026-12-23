import Canon.DerivedGeometry.QuasiCoherentComplexes
import Canon.Lemmas.Algebra.Homology.KFlatTotal
import Canon.Lemmas.AlgebraicGeometry.KFlatExamples
import Canon.Lemmas.ClassicalLanglands.KFlatFamily.Family
import Canon.Lemmas.ClassicalLanglands.KFlatFamily.Transports
import Canon.Lemmas.FurtherNotions.KFlatTuples.AllModules
import Canon.Lemmas.FurtherNotions.KFlatTuples.Closure
import Canon.Lemmas.FurtherNotions.KFlatTuples.Doubling
import Canon.Lemmas.FurtherNotions.KFlatTuples.FunctionProduct
import Canon.Lemmas.FurtherNotions.KFlatTuples.Interchange
import Canon.Lemmas.FurtherNotions.KFlatTuples.Operators
import Canon.Lemmas.FurtherNotions.KFlatTuples.PowerFibres

/-!
# Tests for K-flat complexes of quasi-coherent sheaves and their category of operators

The structure sheaf in any degree is K-flat.  On `Spec ℤ` the sheaf of the point `Spec 𝔽₂` is
quasi-coherent and not K-flat, a complex with K-flat sections need not consist of quasi-coherent
sheaves, and on `Spec ℤ/4` an acyclic complex of free sheaves is not K-flat.

A sheaf is K-flat exactly if it is quasi-coherent and flat, and complexes of such sheaves that are
bounded above are K-flat.  Shifts, cones, tensor products and inverse images of K-flat complexes are
K-flat.  K-flatness may be tested on stalks, and it says that tensoring preserves all acyclic
complexes of sheaves of modules.

The tuples on one scheme are families of K-flat complexes, and their morphisms over identities are
families of chain maps.  With all their morphisms over the identity of the scheme they are the
category of operators of a coloured operad.  Tuples have derived tensor products, units and
pullbacks, entries may be forgotten, and exchanging two complexes before a bilinear map gives the
Koszul sign `(-1)^(pq)`.
-/

noncomputable section

namespace AlgebraicGeometry.Scheme.QuasiCoherentComplexesSanity

universe u

open CategoryTheory Limits Opposite HomologicalComplex AlgebraicGeometry.KFlatExamples
open InfinityCat FurtherNotions.KFlatTuples

/-- The functor of sections over an open, in modules over the functions on it. -/
def sectionsFunctor {X : Scheme.{u}} (U : X.Opens) : X.Modules ⥤ ModuleCat.{u} Γ(X, U) :=
  Modules.toPresheafOfModules X ⋙ PresheafOfModules.evaluation _ (op U)

instance additive_sectionsFunctor {X : Scheme.{u}} (U : X.Opens) :
    (sectionsFunctor U).Additive where
  map_add := rfl

/-- The structure sheaf in any degree is a K-flat complex of quasi-coherent sheaves. -/
theorem functions_isKFlat (X : Scheme.{u}) (m : ℤ) :
    isKFlatQuasicoherent X
      ((single X.Modules (ComplexShape.up ℤ) m).obj (SheafOfModules.unit X.ringCatSheaf)) := by
  refine ⟨fun n => ?_, fun U _ => ?_⟩
  · by_cases h : n = m
    · subst h
      exact (Modules.qcProp X).prop_of_iso (singleObjXSelf _ n _).symm
        Modules.isQuasicoherent_functionsModule
    · exact (Modules.qcProp X).prop_of_isZero (isZero_single_obj_X _ _ _ _ h)
  · have h₀ : CochainComplex.IsKFlat
        (HomologicalComplex.tensorUnit (ModuleCat.{u} Γ(X, U)) (ComplexShape.up ℤ)) :=
      fun L _ hL n => (hL n).of_iso (HomologicalComplex.leftUnitor L).symm
    exact ((h₀.shift (-m)).of_iso
      (((CochainComplex.singleFunctors (ModuleCat.{u} Γ(X, U))).shiftIso (-m) m 0
        (neg_add_cancel m)).app _)).of_iso
      (((singleMapHomologicalComplex (sectionsFunctor U) (ComplexShape.up ℤ) m).app
        (SheafOfModules.unit X.ringCatSheaf)).symm)

/-- The cone of the identity of the structure sheaf is one too, with two non-zero terms. -/
theorem functions_cone (X : Scheme.{u}) :
    isKFlatQuasicoherent X (CochainComplex.mappingCone (𝟙 (functionsIn X 0))) := by
  refine ⟨fun n => ?_, fun U _ => ?_⟩
  · exact (Modules.qcProp X).prop_of_iso
      (homotopyCofiber.XIsoBiprod (𝟙 (functionsIn X 0)) n (n + 1) rfl).symm
      ((Modules.qcProp X).prop_of_iso (biprod.isoProd _ _).symm
        (ObjectProperty.prop_prod (Modules.qcProp X) _ _
          ((functions_isKFlat X 0).1 (n + 1)) ((functions_isKFlat X 0).1 n)))
  · refine CochainComplex.IsKFlat.of_iso ?_ (CochainComplex.mappingCone.mapHomologicalComplexIso _
      (sectionsFunctor U)).symm
    rw [CategoryTheory.Functor.map_id]
    exact CochainComplex.IsKFlat.cone_id _

/-- The sheaf of the point `Spec 𝔽₂` of `Spec ℤ` is quasi-coherent in degree zero and is not
K-flat. -/
theorem point_not_isKFlatQuasicoherent :
    ¬ isKFlatQuasicoherent base ((single base.Modules (ComplexShape.up ℤ) 0).obj pointSheaf) :=
  fun h => not_isKFlat_pointSections (h.2 ⊤ (isAffineOpen_top _))

/-- A complex may have K-flat sections everywhere without being one of quasi-coherent sheaves. -/
theorem cone_not_isKFlatQuasicoherent : ¬ isKFlatQuasicoherent base towerCone :=
  fun h => not_isQuasicoherent_cone h.1

/-- **Flat terms are not enough.**  On `Spec ℤ/4` the unbounded complex of structure sheaves with
all differentials multiplication by two consists of flat quasi-coherent sheaves, is exact on
sections over every open, and is not K-flat. -/
theorem exists_flat_not_isKFlatQuasicoherent :
    ∃ K : CochainComplex (Spec (CommRingCat.of (ZMod 4))).Modules ℤ,
      (∀ n, SheafOfModules.IsQuasicoherent (R := (Spec _).ringCatSheaf) (K.X n)) ∧
        (∀ U n, Module.Flat Γ(Spec _, U) ((sectionsComplex K U).X n)) ∧
          (∀ U, (sectionsComplex K U).Acyclic) ∧ ¬ isKFlatQuasicoherent _ K :=
  ⟨doubling, isQuasicoherent_doubling, flat_doubling, acyclic_doubling,
    not_isKFlatQuasicoherent_doubling⟩

section Closure

variable {X Y : Scheme.{u}} {K L : CochainComplex X.Modules ℤ}

/-- **One sheaf.**  A sheaf in one degree is K-flat exactly if it is quasi-coherent and flat. -/
theorem single_isKFlat_iff (F : X.Modules) (m : ℤ) :
    isKFlatQuasicoherent X ((single X.Modules (ComplexShape.up ℤ) m).obj F) ↔
      F.IsQuasicoherent ∧ ∀ U : X.Opens, IsAffineOpen U → Module.Flat Γ(X, U) Γ(F, U) :=
  isKFlatQuasicoherent_single_iff F m

/-- **Stalks.**  A complex of quasi-coherent sheaves is K-flat exactly if its stalks are K-flat
complexes of modules over the local rings. -/
theorem isKFlat_iff_stalks
    (hK : ∀ n, SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) (K.X n)) :
    isKFlatQuasicoherent X K ↔
      ∀ x, CochainComplex.IsKFlat (((stalkModule x).mapHomologicalComplex _).obj K) :=
  isKFlatQuasicoherent_iff_stalks hK

/-- **All sheaves of modules.**  A complex of quasi-coherent sheaves is K-flat exactly if tensoring
with it preserves every acyclic complex of sheaves of modules, quasi-coherent or not. -/
theorem isKFlat_iff_forall_acyclic
    (hK : ∀ n, SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) (K.X n)) :
    isKFlatQuasicoherent X K ↔
      ∀ L : CochainComplex X.Modules ℤ, L.Acyclic → (Modules.tensorComplex K L).Acyclic :=
  isKFlatQuasicoherent_iff_forall_acyclic hK

/-- **Complexes bounded above.**  A complex of flat quasi-coherent sheaves that vanishes in large
degrees is K-flat. -/
theorem boundedAbove_isKFlat (b : ℤ) (hb : ∀ n, b < n → IsZero (K.X n))
    (hK : ∀ n, SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) (K.X n))
    (hflat : ∀ U : X.Opens, IsAffineOpen U → ∀ n, Module.Flat Γ(X, U) ((sectionsComplex K U).X n)) :
    isKFlatQuasicoherent X K :=
  isKFlatQuasicoherent_of_flat b hb hK hflat

/-- Shifts of K-flat complexes are K-flat. -/
theorem shift_isKFlat (hK : isKFlatQuasicoherent X K) (a : ℤ) : isKFlatQuasicoherent X (K⟦a⟧) :=
  isKFlatQuasicoherent_shift hK a

/-- Cones of morphisms of K-flat complexes are K-flat. -/
theorem mappingCone_isKFlat (hK : isKFlatQuasicoherent X K) (hL : isKFlatQuasicoherent X L)
    (φ : K ⟶ L) : isKFlatQuasicoherent X (CochainComplex.mappingCone φ) :=
  isKFlatQuasicoherent_mappingCone hK hL φ

/-- Tensor products of K-flat complexes are K-flat. -/
theorem tensor_isKFlat (hK : isKFlatQuasicoherent X K) (hL : isKFlatQuasicoherent X L) :
    isKFlatQuasicoherent X (Modules.tensorComplex K L) :=
  isKFlatQuasicoherent_tensorComplex hK hL

/-- Inverse images of K-flat complexes are K-flat. -/
theorem pullback_isKFlat (f : Y ⟶ X) (hK : isKFlatQuasicoherent X K) :
    isKFlatQuasicoherent Y (((Modules.pullback f).mapHomologicalComplex _).obj K) :=
  isKFlatQuasicoherent_pullback f hK

/-- **The use of K-flat complexes.**  Tensoring with one preserves every quasi-isomorphism of
complexes of quasi-coherent sheaves. -/
theorem tensor_quasiIso {G : CochainComplex X.Modules ℤ} (hG : isKFlatQuasicoherent X G)
    (hK : ∀ n, SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) (K.X n))
    (hL : ∀ n, SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) (L.X n)) (φ : K ⟶ L)
    [QuasiIso φ] : QuasiIso (Modules.tensorComplexMap (𝟙 G) φ) :=
  quasiIso_tensorComplexMap_left hG hK hL φ

end Closure

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)}

/-- Every K-flat complex, bounded or not, occurs in a tuple. -/
theorem exists_entry (Y : P.FullSubcategory)
    (K : (isKFlatQuasicoherent Y.obj.left).FullSubcategory) :
    ∃ (A : KFlatTuple P) (i : Fin A.arity), A.base = Y ∧ HEq (A.complex i) K :=
  ⟨⟨Y, 1, fun _ => K⟩, (0 : Fin 1), rfl, HEq.rfl⟩

/-- A sheaf that occurs in a tuple, in any degree, is flat. -/
theorem entry_flat (A : KFlatTuple P) (i : Fin A.arity) (F : A.base.obj.left.Modules) (m : ℤ)
    (h : (A.complex i).obj = (single _ (ComplexShape.up ℤ) m).obj F) (U : A.base.obj.left.Opens)
    (hU : IsAffineOpen U) : Module.Flat Γ(A.base.obj.left, U) Γ(F, U) :=
  ((isKFlatQuasicoherent_single_iff F m).1 (h ▸ (A.complex i).property)).2 U hU

/-- The entries of a tuple on an affine scheme have K-flat global sections. -/
theorem entry_sections_isKFlat (A : KFlatTuple P) [IsAffine A.base.obj.left] (i : Fin A.arity) :
    (sectionsComplex (A.complex i).obj ⊤).IsKFlat :=
  (A.complex i).property.2 ⊤ (isAffineOpen_top _)

/-- **Fibres.**  The tuples of `n` complexes on one scheme, with their morphisms over identities,
are the `n`-fold power of the category of K-flat complexes and chain maps. -/
theorem exists_fibre_equivalence (Y : P.FullSubcategory) (n : ℕ) :
    ∃ F : (Fin n → (isKFlatQuasicoherent Y.obj.left).FullSubcategory) ⥤
        (KFlatTuple.proj.{u} (P := P)).Fiber ((op Y, FinPtd.of n) : _ × FinPtd.{u + 1}),
      F.IsEquivalence ∧ ∀ K, (F.obj K).1 = ⟨Y, n, K⟩ :=
  ⟨powerFibre Y n, inferInstance, fun _ => rfl⟩

/-- **One scheme.**  The tuples on one scheme, with their morphisms over its identity, are the
category of operators of a coloured operad.  Its colours are the K-flat complexes and its operations
the multilinear maps, and it has the same projection to pointed finite sets. -/
theorem exists_coloredOperad (Y : P.FullSubcategory) :
    ∃ (O : ColoredOperad.{u + 1, u})
      (c : O.Color ≃ (isKFlatQuasicoherent Y.obj.left).FullSubcategory)
      (F : ColoredOperad.Tensor O ⥤
        (KFlatTuple.proj.{u} (P := P) ⋙ CategoryTheory.Prod.fst _ _).Fiber (op Y)),
      F.IsEquivalence ∧ (∀ A, (F.obj A).1 = ⟨Y, A.len, c ∘ A.color⟩) ∧
        F ⋙ Functor.Fiber.fiberInclusion ⋙ KFlatTuple.proj ⋙ CategoryTheory.Prod.snd _ _ =
          ColoredOperad.Tensor.forget ⋙ FinPtd.ofFinPointed.{u + 1} ∧
        ∀ (I : Type) [Fintype I] [LinearOrder I] (K : I → O.Color) (L : O.Color),
          Nonempty (O.Mul I K L ≃
            ComplexMultilinearMap (𝟙 Y.obj.left) (fun i => (c (K i)).obj) (c L).obj) :=
  ⟨colouredOperad Y.obj.left, .refl _, operatorFunctor Y, inferInstance, fun _ => rfl, rfl,
    fun _ _ _ K L => ⟨Operation.equivMultilinear (K := fun i => (K i).obj) (L := L.obj)⟩⟩

/-- **Entries.**  The morphism that keeps the complex `K j` of a tuple and discards the others is
coCartesian, over the map that sends all the other points to the base point. -/
theorem exists_entry_cocartesian (Y : P.FullSubcategory) (n : ℕ)
    (K : Fin n → (isKFlatQuasicoherent Y.obj.left).FullSubcategory) (j : Fin n) :
    ∃ φ : (⟨Y, n, K⟩ : KFlatTuple P) ⟶ ⟨Y, 1, fun _ => K j⟩,
      (KFlatTuple.proj.{u} (P := P)).IsStronglyCocartesian
        ((𝟙 (op Y), fun i => if i = j then some (0 : Fin 1) else none) :
          ((op Y, FinPtd.of n) : _ × FinPtd.{u + 1}) ⟶ (op Y, FinPtd.of 1)) φ :=
  ⟨KFlatTuple.slot K j, KFlatTuple.isStronglyCocartesian_slot K j⟩

/-- **Derived pullbacks and tensor products.**  Every morphism of schemes with a map of pointed
finite sets has a coCartesian lift with a given source: its entries are the tensor products of the
pullbacks of the complexes with the same image. -/
theorem exists_cocartesianLift (A : KFlatTuple P)
    {i : P.FullSubcategoryᵒᵖ × InfinityCat.FinPtd.{u + 1}}
    (f : (KFlatTuple.proj.{u} (P := P)).obj A ⟶ i) :
    ∃ (B : KFlatTuple P) (φ : A ⟶ B),
      (KFlatTuple.proj.{u} (P := P)).IsStronglyCocartesian f φ :=
  A.exists_isStronglyCocartesian f

/-- **Tensor products.**  A pair of complexes has a coCartesian morphism to its tensor product, over
the map that sends two points to one. -/
theorem exists_tensor_cocartesian (Y : P.FullSubcategory)
    (K : Fin 2 → (isKFlatQuasicoherent Y.obj.left).FullSubcategory) :
    ∃ φ : (⟨Y, 2, K⟩ : KFlatTuple P) ⟶ ⟨Y, 1, fun _ =>
        ⟨Modules.tensorComplex (K 0).obj (K 1).obj, tensor_isKFlat (K 0).property (K 1).property⟩⟩,
      (KFlatTuple.proj.{u} (P := P)).IsStronglyCocartesian
        ((𝟙 (op Y), fun _ => some (0 : Fin 1)) :
          ((op Y, FinPtd.of 2) : _ × FinPtd.{u + 1}) ⟶ (op Y, FinPtd.of 1)) φ :=
  ⟨KFlatTuple.tensorHom K, KFlatTuple.isStronglyCocartesian_tensorHom K⟩

/-- **Inverse images.**  A complex has a coCartesian morphism to its inverse image. -/
theorem exists_pullback_cocartesian {Y Z : P.FullSubcategory} (f : Z ⟶ Y)
    (K : (isKFlatQuasicoherent Y.obj.left).FullSubcategory) :
    ∃ φ : (⟨Y, 1, fun _ => K⟩ : KFlatTuple P) ⟶ ⟨Z, 1, fun _ =>
        ⟨((Modules.pullback f.hom.left).mapHomologicalComplex _).obj K.obj,
          pullback_isKFlat f.hom.left K.property⟩⟩,
      (KFlatTuple.proj.{u} (P := P)).IsStronglyCocartesian
        ((f.op, 𝟙 (FinPtd.of 1)) :
          ((op Y, FinPtd.of 1) : _ × FinPtd.{u + 1}) ⟶ (op Z, FinPtd.of 1)) φ :=
  ⟨KFlatTuple.pullbackHom f K, KFlatTuple.isStronglyCocartesian_pullbackHom f K⟩

/-- **The unit.**  The empty tuple has a coCartesian morphism to the structure sheaf. -/
theorem exists_unit_cocartesian (Y : P.FullSubcategory) :
    ∃ φ : (⟨Y, 0, Fin.elim0⟩ : KFlatTuple P) ⟶
        ⟨Y, 1, fun _ => ⟨functionsIn _ 0, functions_isKFlat _ 0⟩⟩,
      (KFlatTuple.proj.{u} (P := P)).IsStronglyCocartesian
        ((𝟙 (op Y), Fin.elim0) :
          ((op Y, FinPtd.of 0) : _ × FinPtd.{u + 1}) ⟶ (op Y, FinPtd.of 1)) φ := by
  let φ : (⟨Y, 0, Fin.elim0⟩ : KFlatTuple P) ⟶
      ⟨Y, 1, fun _ => ⟨functionsIn _ 0, functions_isKFlat _ 0⟩⟩ :=
    ⟨𝟙 Y.obj, Fin.elim0, fun _ => ComplexMultilinearMap.toUnit _ _⟩
  have h := KFlatTuple.isStronglyCocartesian_of_isUniversal φ fun _ =>
    ComplexMultilinearMap.isUniversal_toUnit _ _
  exact ⟨φ, h⟩

/-- Every tuple has a morphism to the empty tuple on its scheme, and it sends every index to the
base point. -/
theorem exists_forget (A : KFlatTuple P) :
    ∃ f : A ⟶ (⟨A.base, 0, Fin.elim0⟩ : KFlatTuple P), ∀ i, f.index i = none :=
  ⟨{ base := 𝟙 A.base.obj, index := fun _ => none, map := fun j => Fin.elim0 j }, fun _ => rfl⟩

/-- **The Koszul sign.**  Two complexes on a scheme can be exchanged, and a bilinear map `φ` after
the exchange takes sections `x₀`, `x₁` of degrees `p`, `q` to `(-1)^(pq) φ(x₁, x₀)`. -/
theorem exists_exchange (Y : P.FullSubcategory)
    (K : Fin 2 → (isKFlatQuasicoherent Y.obj.left).FullSubcategory) :
    ∃ σ : (⟨Y, 2, K⟩ : KFlatTuple P) ⟶ ⟨Y, 2, fun i => K i.rev⟩,
      σ.base = 𝟙 Y.obj ∧ (∀ i : Fin 2, σ.index i = some i.rev) ∧
        ∀ (B : KFlatTuple P) (φ : (⟨Y, 2, fun i => K i.rev⟩ : KFlatTuple P) ⟶ B)
          (j : Fin B.arity), (∀ i, φ.index i = some j) →
            ∀ (U : Y.obj.left.Opens) (x : ∀ i, GradedSection (K i).obj U) (n : ℤ),
              HEq (((σ ≫ φ).map j).app U (fun a => x a.1) n)
                (((x 0).1 * (x 1).1).negOnePow •
                  (φ.map j).app U (fun a => x (Fin.rev (n := 2) a.1)) n) :=
  ⟨interchange Y K, rfl, fun _ => rfl, fun _ φ j hφ U x n =>
    heq_of_eq (interchange_comp Y K φ j hφ U x n)⟩

/-- **Multiplication of functions.**  Functions placed in degrees `d 0` and `d 1` multiply to
functions in degree `d 0 + d 1`, by a bilinear morphism of tuples. -/
theorem exists_multiplication (Y : P.FullSubcategory) (d : Fin 2 → ℤ) :
    ∃ φ : (⟨Y, 2, fun i => ⟨functionsIn _ (d i), functions_isKFlat _ (d i)⟩⟩ : KFlatTuple P) ⟶
        ⟨Y, 1, fun _ => ⟨functionsIn _ (d 0 + d 1), functions_isKFlat _ _⟩⟩,
      (∀ i, φ.index i = some (0 : Fin 1)) ∧
        ∀ (U : Y.obj.left.Opens) (r : Fin 2 → Γ(Y.obj.left, U)),
          HEq ((φ.map (0 : Fin 1)).app U (fun a => ofFunction (d a.1) (r a.1)) (d 0 + d 1))
            (ofFunction (d 0 + d 1) (r 0 * r 1)).2 := by
  let e (j : Fin 1) : Fin 2 ≃ {i : Fin 2 // some (0 : Fin 1) = some j} :=
    (Equiv.subtypeUnivEquiv fun _ => congrArg some (Subsingleton.elim 0 j)).symm
  have hd : ∀ j, ∑ a : {i : Fin 2 // some (0 : Fin 1) = some j}, d a.1 = d 0 + d 1 := fun j =>
    ((e j).sum_comp _).symm.trans (Fin.sum_univ_two _)
  refine ⟨{
    base := 𝟙 Y.obj
    index := fun _ => some (0 : Fin 1)
    map := fun (j : Fin 1) => functionProduct (X := Y.obj.left) (Y := Y.obj.left)
      (fun a : {i : Fin 2 // some (0 : Fin 1) = some j} => d a.1) (𝟙 Y.obj.left) (d 0 + d 1)
      (hd j) }, fun _ => rfl, fun U r => heq_of_eq ?_⟩
  refine (functionProduct_value (X := Y.obj.left) (Y := Y.obj.left)
    (fun a : {i : Fin 2 // some (0 : Fin 1) = some (0 : Fin 1)} => d a.1) (𝟙 Y.obj.left)
    (d 0 + d 1) (hd 0) U fun a => r a.1).trans ?_
  have key : ∀ {s t : Γ(Y.obj.left, U)}, s = t →
      (ofFunction (d 0 + d 1) s).2 = (ofFunction (d 0 + d 1) t).2 := by
    rintro _ _ rfl
    rfl
  exact key (Eq.trans (b := ∏ a : {i : Fin 2 // some (0 : Fin 1) = some (0 : Fin 1)}, r a.1) rfl
    (((e 0).prod_comp fun a => r a.1).symm.trans (Fin.prod_univ_two _)))

/-! ### Both by values -/

/-- The value of the `j`-th multilinear map of a morphism of tuples on homogeneous sections. -/
def value {A B : KFlatTuple P} (φ : A ⟶ B) (j : Fin B.arity) (U : A.base.obj.left.Opens)
    (x : ∀ i, GradedSection (A.complex i).obj U) (n : ℤ) :
    Γ((B.complex j).obj.X n, φ.base.left ⁻¹ᵁ U) :=
  (φ.map j).app U (fun a => x a.1) n

/-- After the exchange `σ` of two complexes a bilinear map `φ` has the value `(-1)^(pq) φ(x₁, x₀)`
at sections `x₀`, `x₁` of degrees `p`, `q`. -/
theorem exists_exchange_value (Y : P.FullSubcategory)
    (K : Fin 2 → (isKFlatQuasicoherent Y.obj.left).FullSubcategory) :
    ∃ σ : (⟨Y, 2, K⟩ : KFlatTuple P) ⟶ ⟨Y, 2, fun i => K i.rev⟩,
      (∀ i : Fin 2, σ.index i = some i.rev) ∧
        ∀ (B : KFlatTuple P) (φ : (⟨Y, 2, fun i => K i.rev⟩ : KFlatTuple P) ⟶ B)
          (j : Fin B.arity), (∀ i : Fin 2, φ.index i = some j) →
            ∀ (U : Y.obj.left.Opens) (x : ∀ i, GradedSection (K i).obj U) (n : ℤ),
              HEq (value (σ ≫ φ) j U x n)
                (((x 0).1 * (x 1).1).negOnePow • value φ j U (fun i : Fin 2 => x i.rev) n) :=
  (exists_exchange Y K).imp fun _ h => h.2

/-- The functions on a scheme, in each of the degrees `d i`, as a tuple. -/
abbrev functions (Y : P.FullSubcategory) {n : ℕ} (d : Fin n → ℤ) : KFlatTuple P :=
  ⟨Y, n, fun i => ⟨functionsIn _ (d i), functions_isKFlat _ (d i)⟩⟩

/-- A bilinear map of functions has the product `r₀ r₁` as its value at `r₀` and `r₁`. -/
theorem exists_multiplication_value (Y : P.FullSubcategory) (d : Fin 2 → ℤ) :
    ∃ φ : functions Y d ⟶ functions Y fun _ : Fin 1 => d 0 + d 1,
      (∀ i : Fin 2, φ.index i = some (0 : Fin 1)) ∧
        ∀ (U : Y.obj.left.Opens) (r : Fin 2 → Γ(Y.obj.left, U)),
          HEq (value φ (0 : Fin 1) U (fun i : Fin 2 => ofFunction (d i) (r i)) (d 0 + d 1))
            (ofFunction (d 0 + d 1) (r 0 * r 1)).2 :=
  exists_multiplication Y d

end AlgebraicGeometry.Scheme.QuasiCoherentComplexesSanity

end
