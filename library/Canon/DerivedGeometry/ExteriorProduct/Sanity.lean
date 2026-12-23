import Canon.DerivedGeometry.CechPrestack
import Canon.DerivedGeometry.DGCategory.Sanity
import Canon.DerivedGeometry.ExteriorProduct
import Canon.DerivedGeometry.Prestack.Sanity
import Canon.DerivedGeometry.QCoh.Sanity
import Canon.DerivedGeometry.SheafModule.Sanity
import Canon.InfinityCat.ModuleTensorProduct.Sanity
import Canon.Lemmas.DerivedGeometry.AffineProduct.SpecProduct
import Canon.Lemmas.DerivedGeometry.AnimatedDG.GroundInitial
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyLifts
import Canon.Lemmas.DerivedGeometry.DiscretePiZero
import Canon.Lemmas.DerivedGeometry.EmptyQCohTensor
import Canon.Lemmas.DerivedGeometry.TwoPointSheaf
import Canon.Lemmas.DerivedGeometry.ZeroSheafPoint
import Canon.Lemmas.FurtherTheory.ZeroTensor
import Canon.Lemmas.FoundationalLemmas.UnitAndTensor
import Canon.Lemmas.InfinityCat.CoCartesianFamiliesFibration
import Canon.Lemmas.InfinityCat.ModuleExteriorProduct.Ends
import Canon.Lemmas.InfinityCat.ModuleUnit.SelfDomain
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues
import Canon.Lemmas.InfinityCat.UniversalArrowEdges
import Canon.Lemmas.FurtherNotions.AffineSheaves.Modules
import Canon.Lemmas.FurtherNotions.ModuleUnit.EmptySheaves
import Canon.Lemmas.FurtherNotions.ModuleUnit.ExteriorProduct
import Canon.Lemmas.FurtherNotions.ModuleUnit.ZeroTensor
import Canon.Lemmas.FurtherNotions.PrestackProduct.Pointwise
import Canon.Lemmas.FurtherNotions.SelfModule.Sheaves
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence
import Canon.Lemmas.InfinityCat.Operators.TensorFunctorial
import Canon.InfinityCat.ModuleExteriorProduct.Sanity

/-!
# Tests for products of prestacks and modules of sheaves

Maps of affine prestacks go against maps of algebras: the two form the same spaces.  Products of
prestacks are taken point by point; those of affine prestacks are the spectra of the tensor
products, and two points are not their own square.

The sheaves on `Spec R` are the DG category of modules over `R`, which is unique, and the sheaves on
the point, with their tensor product, are the complexes.  This fails for a prestack without points,
all of whose sheaves are zero.

The projections of every product have an exterior product, and only one.  It sends `F` and `G` to
`p^* F ⊗ q^* G`, so `F` and the structure sheaf to `p^* F`, and it knows the projections.

Complexes are a unit for the tensor product over complexes, and zero times anything is zero.  This
product is unique, and it has pullbacks to all stacks with maps to the two factors.  So the sheaves
on two points are not the tensor product of themselves with themselves, and zero is not that of the
complexes.
-/

namespace DerivedGeometry.ExteriorProductSanity

universe u

open CategoryTheory Simplicial Opposite InfinityCat Limits
open MonoidalCategory CartesianMonoidalCategory

variable {k : Type u} [CommRing k]

/-! ### Maps of affine prestacks -/

/-- The points of the space of maps `Spec A ⟶ Spec B` are the maps. -/
theorem specHom_points (A B : (animatedAlgebras k) _⦋0⦌) :
    ↥(Prestack.SpecHom A B) = (Prestack.Spec A ⟶ Prestack.Spec B) :=
  rfl

/-- The space of maps `Spec A ⟶ Spec B` is the space of maps of algebras from `B` to `A`. -/
theorem exists_trivialFibration_specHom (A B : (animatedAlgebras k) _⦋0⦌) :
    ∃ φ : (show SSet.{u + 1} from Prestack.SpecHom A B) ⟶ SSet.mapSpace (animatedAlgebras k) B A,
      SSet.trivialFibrations φ := by
  have e : (show SSet.{u + 1} from Prestack.SpecHom A B) ≅
      SimplicialCategory.sHom (Prestack.Spec A) (Prestack.Spec B) :=
    (Functor.isoCopyObj _ _ _).symm
  obtain ⟨φ, hφ⟩ := PrestackSanity.exists_trivialFibration_mapSpace A B
  exact ⟨e.hom ≫ φ, SSet.trivialFibrations_comp (SSet.trivialFibrations_of_isIso e.hom) hφ⟩

/-- **Yoneda's lemma.** The value at the identity is a trivial fibration from the space of maps
`Spec A ⟶ Spec B` to the space of points of `Spec B` over `A`. -/
theorem exists_trivialFibration_specHom_eval (A B : (animatedAlgebras k) _⦋0⦌) :
    ∃ φ : (show SSet.{u + 1} from Prestack.SpecHom A B) ⟶
        pullback (Prestack.Spec B).proj (SSet.const A : Δ[0] ⟶ animatedAlgebras k),
      SSet.trivialFibrations φ ∧ ∀ f : Prestack.Spec A ⟶ Prestack.Spec B,
        (φ ≫ pullback.fst _ _).app (op ⦋0⦌) f =
          (Prestack.Hom.points f).app _ (Prestack.Spec.identityPoint A) := by
  let e : (show SSet.{u + 1} from Prestack.SpecHom A B) ≅
      SimplicialCategory.sHom (Prestack.Spec A) (Prestack.Spec B) :=
    (Functor.isoCopyObj _ _ _).symm
  let θ := SSet.overSHomIsoMapOver (Over.mk (SSet.const A : Δ[0] ⟶ animatedAlgebras k))
    (Prestack.Spec B).obj ≪≫ mapOver.pointIso (Prestack.Spec B).proj A
  refine ⟨e.hom ≫ SSet.overSHomPrecomp (PrestackSanity.identityPointOver A) (Prestack.Spec B).obj ≫
    θ.hom, SSet.trivialFibrations_comp (SSet.trivialFibrations_of_isIso e.hom)
      (SSet.trivialFibrations_comp (PrestackSanity.trivialFibrations_spec_eval A (Prestack.Spec B))
        (SSet.trivialFibrations_of_isIso θ.hom)), fun f => ?_⟩
  have h : θ.hom ≫ pullback.fst _ _ = (SSet.overSHomIsoMapOver _ _).hom ≫
      lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ mapOver.ev _ _ :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))
  rw [Category.assoc, Category.assoc, h]
  rfl

/-- There is a map `Spec A ⟶ Spec B` exactly if there is a map of algebras from `B` to `A`. -/
theorem nonempty_specHom_iff {A B : (animatedAlgebras k) _⦋0⦌} :
    Nonempty (Prestack.SpecHom A B) ↔ Nonempty (SSet.Edge B A) := by
  obtain ⟨φ, hφ⟩ := exists_trivialFibration_specHom A B
  refine ⟨fun ⟨f⟩ => ⟨MapSpace.vertexEdge (φ.app _ f)⟩, fun ⟨e⟩ => ?_⟩
  obtain ⟨v, -⟩ := MapSpace.exists_vertexEdge_eq e
  have := hφ (initial.to (Δ[0] : SSet.{u + 1})) (.infer_property _)
  have sq : CommSq (initial.to _) (initial.to (Δ[0] : SSet.{u + 1})) φ (SSet.yonedaEquiv.symm v) :=
    ⟨initial.hom_ext _ _⟩
  exact ⟨SSet.yonedaEquiv sq.lift⟩

/-- There is no map from the spectrum of `k` to that of the zero algebra. -/
theorem isEmpty_specHom_zero [Nontrivial k] :
    IsEmpty (Prestack.SpecHom
      ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (CommAlgCat.of k k)))
      ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (CommAlgCat.of k PUnit.{u + 1})))) := by
  refine ⟨fun f => ?_⟩
  obtain ⟨e⟩ := nonempty_specHom_iff.1 ⟨f⟩
  obtain ⟨g⟩ := nonempty_hom_piZero e
  have g : CommAlgCat.of k PUnit.{u + 1} ⟶ CommAlgCat.of k k :=
    (piZeroOfAlgebraIso _).inv ≫ g ≫ (piZeroOfAlgebraIso _).hom
  exact one_ne_zero (α := k) ((map_one g.hom).symm.trans
    ((congrArg g.hom (Subsingleton.elim (1 : PUnit.{u + 1}) 0)).trans (map_zero g.hom)))

/-! ### Products of prestacks -/

/-- The point is a unit for products of prestacks. -/
theorem isProduct_toPoint (Y : Prestack k) :
    Prestack.IsProduct (Prestack.toPoint Y) (𝟙 Y) :=
  FurtherNotions.isProduct_toPoint Y

/-- The point is its own square. -/
theorem isProduct_point :
    Prestack.IsProduct (𝟙 (Prestack.point k)) (𝟙 (Prestack.point k)) :=
  isProduct_toPoint (Prestack.point k)

/-- A prestack without points is not the square of the point. -/
theorem not_isProduct_empty (Y : Prestack k) (hY : IsEmpty (Y.points _⦋0⦌))
    (p q : Y ⟶ Prestack.point k) : ¬ Prestack.IsProduct p q := by
  rintro ⟨-, -, G, -, -⟩
  let A : (animatedAlgebras k) _⦋0⦌ := animatedAlgebras.ofAlgebra (k := k) k
  exact hY.false (G.app _ ((pullback.lift (SSet.const A) (SSet.const A) rfl :
    Δ[0] ⟶ _).app _ (SSet.stdSimplex.obj₀Equiv.symm 0)))

/-- Products are taken pointwise: over every animated algebra the points of a product are the
pairs of points of the factors. -/
theorem isProduct_iff_pointwise {X Y Z : Prestack k} (p : Z ⟶ X) (q : Z ⟶ Y) :
    Prestack.IsProduct p q ↔ ∀ A : (animatedAlgebras k) _⦋0⦌,
      IsEquivalence (lift (fibreMap (Prestack.Hom.points p) (Prestack.Hom.points_proj p) A)
        (fibreMap (Prestack.Hom.points q) (Prestack.Hom.points_proj q) A)) :=
  FurtherNotions.isProduct_iff_forall_isEquivalence p q

/-- The prestack of pairs of points over one algebra is a product. -/
theorem isProduct_prod (X Y : Prestack k) :
    Prestack.IsProduct (Prestack.prod.fst X Y) (Prestack.prod.snd X Y) :=
  FurtherNotions.isProduct_prod X Y

/-- Products are symmetric. -/
theorem isProduct_symm {X Y Z : Prestack k} {p : Z ⟶ X} {q : Z ⟶ Y}
    (h : Prestack.IsProduct p q) : Prestack.IsProduct q p :=
  FurtherNotions.IsProduct.symm h

/-- A prestack over a product is a product too exactly if it is equivalent to it. -/
theorem isProduct_comp_iff {X Y Z W : Prestack k} {p : Z ⟶ X} {q : Z ⟶ Y}
    (h : Prestack.IsProduct p q) (r : W ⟶ Z) :
    Prestack.IsProduct (r ≫ p) (r ≫ q) ↔ IsEquivalence (Prestack.Hom.points r) :=
  FurtherNotions.IsProduct.comp_iff h r

open FurtherTheory.IntegralKernel (twoPoints atPoint swap bitOf bitOf_map)

/-- The ends of an edge of points are the same one of the two. -/
theorem bitOf_eq {a b : (twoPoints k).points _⦋0⦌} (s : SSet.Edge a b) : bitOf a.2 = bitOf b.2 := by
  obtain ⟨s, rfl, rfl⟩ := s
  exact (bitOf_map _ _).trans (bitOf_map _ _).symm

/-- Two points are not their own square, which has four. -/
theorem not_isProduct_twoPoints :
    ¬ Prestack.IsProduct (𝟙 (twoPoints k)) (𝟙 (twoPoints k)) := by
  rintro ⟨-, -, G, -, h⟩
  let A : Δ[0] ⟶ (Prestack.point k).points := SSet.const (animatedAlgebras.ofAlgebra (k := k) k)
  let z : Δ[0] ⟶ pullback (twoPoints k).proj (twoPoints k).proj :=
    pullback.lift (A ≫ Prestack.Hom.points (atPoint k false))
      (A ≫ Prestack.Hom.points (atPoint k true))
      (by simp only [Category.assoc, Prestack.Hom.points_proj])
  have h₁ := (h.comp_right (pullback.fst _ _)).comp_left z
  have h₂ := (h.comp_right (pullback.snd _ _)).comp_left z
  simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, Category.id_comp, z] at h₁ h₂
  obtain ⟨e₁, -⟩ := h₁.exists_edge (SSet.stdSimplex.obj₀Equiv.symm 0)
  obtain ⟨e₂, -⟩ := h₂.exists_edge (SSet.stdSimplex.obj₀Equiv.symm 0)
  exact Bool.false_ne_true ((bitOf_eq e₁).symm.trans (bitOf_eq e₂))

variable [Algebra ℚ k]

/-- The product of two affine prestacks is the spectrum of the tensor product of their algebras. -/
theorem exists_isProduct_spec (R S : (DGAlgebra k) _⦋0⦌) :
    ∃ (T : (DGAlgebra k) _⦋0⦌)
      (p : Prestack.Spec ((toAnimated k).app _ T) ⟶ Prestack.Spec ((toAnimated k).app _ R))
      (q : Prestack.Spec ((toAnimated k).app _ T) ⟶ Prestack.Spec ((toAnimated k).app _ S)),
      IsTensorModel R S T ∧ Prestack.IsProduct p q :=
  Prestack.exists_isTensorModel_isProduct
    (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) R S

/-! ### Modules over an algebra, and complexes -/

/-- The affine prestack `Spec R` of a dg algebra `R`. -/
noncomputable abbrev affine (R : (DGAlgebra k) _⦋0⦌) : Prestack k :=
  Prestack.Spec ((toAnimated k).app _ R)

/-- The finite sets with a marked point and the complexes, under the sheaves on `Y`. -/
noncomputable abbrev complexesAndBase (Y : Prestack k) :
    Prestack.sheafModule Y ⟶ NMarked.{u + 1} Unit ⊗ (Vect k : SSet.{u + 1}) :=
  lift (Prestack.sheafBase Y)
    (Prestack.sheafScalars Y ≫ Prestack.evaluation (Prestack.point k) (Prestack.groundPoint k))

/-- **The sheaves on `Spec R` are the modules over `R`.** -/
theorem isModulesAtIdentity (R : (DGAlgebra k) _⦋0⦌) : Prestack.IsModulesAtIdentity R :=
  FurtherNotions.isModulesAtIdentity_spec (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) R

/-- The sheaves on the point are the modules over the ground ring. -/
theorem isModulesAtIdentity_point :
    Prestack.IsModulesAtIdentity (algebraVertex (groundSemifree k)) (Prestack.point k) :=
  have := FurtherNotions.quasicategory_qcoh (Prestack.point k)
  FurtherNotions.isDGCategoryByBaseChange_sheaves
    (FurtherNotions.isPerfectStack_point k).2.1.isPresentable FurtherNotions.isStronglyInitial_groundPoint

/-- **The DG category of modules over `R` is unique**: presentable sheaves on a prestack `Y` are it
exactly if they are equivalent to those on `Spec R` as modules over complexes. -/
theorem isModulesAtIdentity_iff {Y : Prestack k} (R : (DGAlgebra k) _⦋0⦌)
    [SSet.Quasicategory (Prestack.QCoh Y : SSet.{u + 1})]
    (hY : InfinityCat.IsPresentable.{u} (Prestack.QCoh Y : SSet.{u + 1})) :
    Prestack.IsModulesAtIdentity R Y ↔
      ∃ E : Prestack.sheafModule Y ⟶ Prestack.sheafModule (affine R), IsEquivalenceOver
        (complexesAndBase Y) (complexesAndBase (affine R)) E :=
  DGCategorySanity.isDGCategoryByBaseChange_iff_exists_isEquivalenceOver (isModulesAtIdentity R)
    (by simpa using FurtherNotions.isDGCategory_sheafModule hY)

/-- If the sheaves on `Y` are the DG category of modules over `R`, then they form the
infinity-category of modules over `R`. -/
theorem exists_isEquivalence_modules {Y : Prestack k}
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (h : Prestack.IsModulesAtIdentity (algebraVertex R) Y) :
    ∃ E : (Prestack.QCoh Y : SSet.{u + 1}) ⟶ moduleCategory R, IsEquivalence E := by
  obtain ⟨h₁, h₂, G, hG, hG'⟩ := SheafModuleSanity.isEquivalence_sheaves Y
  have h := DGCategorySanity.exists_isEquivalence_underlying h
  simp only [Over.mk_hom] at h
  obtain ⟨E, hE⟩ := h
  exact ⟨G ≫ E, (show IsEquivalence G from ⟨h₂, h₁, _, hG'.symm, hG.symm⟩).comp hE⟩

/-- A symmetric monoidal infinity-category that is `Vect` consists of the complexes. -/
theorem exists_isEquivalence_complexes {C : Over NFin.{u + 1}} (hC : IsSymmetricMonoidal C.hom)
    (h : Prestack.IsVectAtGround k C) :
    ∃ E : (underlying C.hom : SSet.{u + 1}) ⟶ moduleCategory (groundSemifree k),
      IsEquivalence E := by
  obtain ⟨F, hF, hE⟩ := h
  have hk := isSymmetricMonoidal_modProj (groundSemifree k)
  have := hC.isCoCartesianFibration.1
  have := hk.isCoCartesianFibration.1
  exact ⟨_, (hE.isEquivalenceOver hC.isCoCartesianFibration
    hk.isCoCartesianFibration hF.1).isEquivalence_fibreMap (NFin.pt 1)⟩

/-- The tensor product of such a category is that of the complexes. -/
theorem exists_isEquivalence_tensor {C : SymmetricMonoidalInfinityCategory.{u + 1}}
    (h : Prestack.IsVectAtGround k (.mk C.proj)) :
    ∃ E : (underlying C.proj : SSet.{u + 1}) ⟶ underlying (vectProj k), IsEquivalence E ∧
      ∀ S T, C.IsTensorProduct S → SymmetricMonoidalInfinityCategory.IsTensorProduct
          ⟨Vect k, vectProj k, isSymmetricMonoidal_modProj _⟩ T →
        AreNaturallyEquivalent (S ≫ E) ((E ⊗ₘ E) ≫ T) := by
  obtain ⟨F, hF, hE⟩ := h
  let D : SymmetricMonoidalInfinityCategory := ⟨_, vectProj k, isSymmetricMonoidal_modProj _⟩
  have hC := C.isSymmetricMonoidal.isCoCartesianFibration
  have hD := D.isSymmetricMonoidal.isCoCartesianFibration
  have := hC.1
  have := hD.1
  refine ⟨(SymmetricMonoidalInfinityCategory.underlyingFunctor (D := D) hF).hom,
    (hE.isEquivalenceOver hC hD hF.1).isEquivalence_fibreMap (NFin.pt 1), fun S T hS hT => ?_⟩
  simpa using (Operators.areNaturallyEquivalent_lift_comp_tensor (D := D) hF hS hT
    (fst _ _) (snd _ _)).symm

/-- **The sheaves on the point are `Vect`.** -/
theorem isVectAtGround : Prestack.IsVectAtGround k :=
  FurtherNotions.isVectAtGround_point k

/-- So are the complexes themselves. -/
theorem isVectAtGround_vect : Prestack.IsVectAtGround k (.mk (vectProj k)) := by
  have := Operators.quasicategory_total
    ⟨Vect k, vectProj k, isSymmetricMonoidal_modProj (groundSemifree k)⟩
  exact ⟨𝟙 _, ⟨Category.id_comp _, fun _ h => h⟩, isEquivalence_of_isIso (𝟙 (Vect k : SSet))⟩

/-- Over a field of characteristic zero a symmetric monoidal infinity-category that is `Vect` is the
derived infinity-category of vector spaces. -/
theorem exists_isEquivalence_derivedInfinityCategory (K : Type u) [Field K] [CharZero K]
    {C : Over NFin.{u + 1}} (hC : IsSymmetricMonoidal C.hom) (h : Prestack.IsVectAtGround K C) :
    ∃ E : (underlying C.hom : SSet.{u + 1}) ⟶ derivedInfinityCategory (ModuleCat.{u} K),
      IsEquivalence E :=
  have ⟨_, hE⟩ := exists_isEquivalence_complexes hC h
  have ⟨_, hE'⟩ := DGCategorySanity.exists_isEquivalence_derivedInfinityCategory K
  ⟨_, hE.comp hE'⟩

/-- An equivalence keeps the infinity-categories in which all objects are zero. -/
theorem isZero_iff_of_isEquivalence {C D : SSet.{u}} {E : C ⟶ D} (hE : IsEquivalence E) :
    (∀ x : SSet.hoFunctor.obj C, IsZero x) ↔ ∀ y : SSet.hoFunctor.obj D, IsZero y := by
  have := isEquivalence_hoFunctor_map hE
  let F := (SSet.hoFunctor.map E).toFunctor
  exact ⟨fun h y => .of_full_of_faithful_of_isZero F.inv y (h _),
    fun h x => .of_full_of_faithful_of_isZero F x (h _)⟩

/-- All sheaves on a prestack without points are zero. -/
theorem isZero_of_isEmpty {E : Prestack k} (hE : ∀ n, IsEmpty (E.points _⦋n⦌))
    (F : SSet.hoFunctor.obj (Prestack.QCoh E : SSet.{u + 1})) : IsZero F := by
  have := Prestack.isIso_qcohProj_of_isEmpty fun d => hE d.unop.len
  exact isZero_hoObj (isZeroVertex_of_isTerminal
    (FurtherTheory.ZeroTensor.isTerminalFibre (Prestack.qcohProj E) (NFin.pt 1)) _)

/-- Not all complexes are zero. -/
theorem not_forall_isZero_complexes [Nontrivial k] :
    ¬ ∀ M : SSet.hoFunctor.obj (moduleCategory (groundSemifree k)), IsZero M := fun h => by
  have h₁ := isZero_modules_iff.1 h
  obtain ⟨b, -, hb⟩ := Ideal.Quotient.eq_zero_iff_mem.1 (h₁.elim 1 0)
  exact zero_ne_one (α := k) hb

/-- The sheaves on a prestack without points are not the modules over the ground ring. -/
theorem not_isModulesAtIdentity_of_isEmpty [Nontrivial k] {E : Prestack k}
    (hE : ∀ n, IsEmpty (E.points _⦋n⦌)) :
    ¬ Prestack.IsModulesAtIdentity (algebraVertex (groundSemifree k)) E := fun h => by
  obtain ⟨G, hG⟩ := exists_isEquivalence_modules h
  exact not_forall_isZero_complexes ((isZero_iff_of_isEquivalence hG).1 (isZero_of_isEmpty hE))

/-- Nor are they `Vect`. -/
theorem not_isVectAtGround_of_isEmpty [Nontrivial k] {E : Prestack k}
    (hE : ∀ n, IsEmpty (E.points _⦋n⦌)) :
    ¬ Prestack.IsVectAtGround k (.mk (Prestack.qcohProj E)) := fun h => by
  have := quasicategory_dgAlgebra k
  obtain ⟨G, hG⟩ := exists_isEquivalence_complexes
    (Prestack.isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) E) h
  exact not_forall_isZero_complexes ((isZero_iff_of_isEquivalence hG).1 (isZero_of_isEmpty hE))

/-- The finite pointed sets with one point and with two are not isomorphic. -/
theorem isEmpty_iso_pt : IsEmpty (SSet.hoObj (NFin.pt.{u} 0) ≅ SSet.hoObj (NFin.pt.{u} 1)) := by
  refine ⟨fun i => ?_⟩
  have h₀ : IsZero (FinPtd.of.{u} 0) := ⟨fun _ => ⟨⟨⟨Fin.elim0⟩, fun _ => funext fun i => i.elim0⟩⟩,
    fun _ => ⟨⟨⟨fun _ => none⟩, fun _ => funext fun _ => Subsingleton.elim _ _⟩⟩⟩
  have h₁ : IsZero (FinPtd.of.{u} 1) := (SSet.isZeroVertex_nerve_iff_isZero _).1
    (isZeroVertex_of_iso i ((SSet.isZeroVertex_nerve_iff_isZero _).2 h₀))
  exact Option.some_ne_none (0 : Fin 1) (congrFun (h₁.eq_of_src (𝟙 _) fun _ => none) 0)

/-- The tensor product is part of `Vect`: complexes over one finite set are not `Vect`. -/
theorem not_isVectAtGround_const : ¬ Prestack.IsVectAtGround k
    (.mk (SSet.const (NFin.pt 0) : (Vect k : SSet.{u + 1}) ⟶ NFin.{u + 1})) := by
  rintro ⟨F, ⟨hF, -⟩, -, -, G, -, hG⟩
  obtain ⟨i⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent (hG.comp_right (vectProj k))
    (vectUnit k).1
  rw [Category.assoc, hF] at i
  exact isEmpty_iso_pt.false i

/-! ### Exterior products -/

open SheafModuleSanity (value fstSheaves sndSheaves pairs)

variable {X Y Z : Prestack k} {p : Z ⟶ X} {q : Z ⟶ Y}

/-- Every product of prestacks has an exterior product of sheaves. -/
theorem exists_isExteriorProduct (h : Prestack.IsProduct p q) :
    ∃ P, Prestack.IsExteriorProduct p q P :=
  (SheafModuleSanity.exists_exteriorProduct p q).imp fun _ hP => ⟨h, hP⟩

variable {P P' : Prestack.sheafPairs X Y ⟶ Prestack.sheafModule Z}

/-- The exterior product sends sheaves `F` and `G` to `p^* F ⊗ q^* G`. -/
theorem isExteriorProduct_eq_tensor (hP : Prestack.IsExteriorProduct p q P)
    {T : (Prestack.QCoh Z : SSet.{u + 1}) ⊗ (Prestack.QCoh Z : SSet.{u + 1}) ⟶ Prestack.QCoh Z}
    (hT : (FurtherNotions.sheafTensor Z).IsTensorProduct T) :
    AreNaturallyEquivalent (value hP.2.comp_toBase)
      (lift (fstSheaves X Y 0 ≫ Prestack.underlyingPullback p)
        (sndSheaves X Y 0 ≫ Prestack.underlyingPullback q) ≫ T) :=
  SheafModuleSanity.exteriorProduct_eq_tensor hP.2 hT

/-- **The exterior product is unique**, as a functor on the pairs of sheaves. -/
theorem areNaturallyEquivalent_of_isExteriorProduct (hP : Prestack.IsExteriorProduct p q P)
    (hP' : Prestack.IsExteriorProduct p q P') :
    AreNaturallyEquivalent (value hP.2.comp_toBase) (value hP'.2.comp_toBase) := by
  have := (FurtherNotions.sheafTensor Z).isSymmetricMonoidal.isCoCartesianFibration.1
  obtain ⟨T, hT⟩ := FoundationalLemmas.exists_isTensorProduct (FurtherNotions.sheafTensor Z)
  exact (isExteriorProduct_eq_tensor hP hT).trans (isExteriorProduct_eq_tensor hP' hT).symm

/-- **Its bilinear structure is unique too**: the exterior products are the functors naturally
equivalent to one of them over the marked sets and the complexes that act. -/
theorem isExteriorProduct_iff (hP : Prestack.IsExteriorProduct p q P) :
    Prestack.IsExteriorProduct p q P' ↔
      AreNaturallyEquivalentOver hP.2.isCommutativeModule_functorModule.toAlgebraOver P P' :=
  ⟨fun hP' => hP.2.areNaturallyEquivalentOver hP'.2,
    fun h => ⟨hP.1, hP.2.of_areNaturallyEquivalentOver h⟩⟩

section MonoidalFunctors

open _root_.FurtherTheory (associativeFunctor)
open ModuleExteriorProductSanity (barPairs HasValues HasBarValues)

/-- The exterior product `E` of the monoidal functors `p^*` and `q^*`, a map out of their bar
construction over the complexes, is the exterior product of sheaves: on families of sheaves `F` and
`G` the two are naturally equivalent. -/
theorem areNaturallyEquivalent_monoidal (hP : Prestack.IsExteriorProduct p q P)
    {E : barPairs (Prestack.pullback_proj (Prestack.toPoint X))
        (Prestack.pullback_proj (Prestack.toPoint Y)) ⟶
      (deltaUnderlying 1 (associativeMonoidal (Prestack.qcohProj Z)) : SSet.{u + 1})}
    (hE : IsExteriorProduct _ _ _ _ _ (associativeFunctor _ (Prestack.pullback_proj p))
      (associativeFunctor _ (Prestack.pullback_proj q)) (associativeMonoidal _) E)
    {K : SSet.{u + 1}} {F : K ⟶ (Prestack.QCoh X : SSet.{u + 1})}
    {G : K ⟶ (Prestack.QCoh Y : SSet.{u + 1})} {H H' : K ⟶ (Prestack.QCoh Z : SSet.{u + 1})}
    (h : HasValues P F G H) (h' : HasBarValues E F G H') : AreNaturallyEquivalent H H' :=
  ModuleExteriorProductSanity.areNaturallyEquivalent_exteriorProduct hP.2 _ _ hE h h'

end MonoidalFunctors

/-- A functor keeps isomorphic objects isomorphic. -/
theorem nonempty_iso_app {C D : SSet.{u}} (F : C ⟶ D) {x y : C _⦋0⦌}
    (e : Nonempty (SSet.hoObj x ≅ SSet.hoObj y)) :
    Nonempty (SSet.hoObj (F.app _ x) ≅ SSet.hoObj (F.app _ y)) :=
  e.map (SSet.hoFunctor.map F).toFunctor.mapIso

/-- So does a functor of two variables. -/
theorem nonempty_iso_app_pair {C D E : SSet.{u}} (T : C ⊗ D ⟶ E) {x x' : C _⦋0⦌} {y y' : D _⦋0⦌}
    (e : Nonempty (SSet.hoObj x ≅ SSet.hoObj x')) (e' : Nonempty (SSet.hoObj y ≅ SSet.hoObj y')) :
    Nonempty (SSet.hoObj (T.app _ (x, y)) ≅ SSet.hoObj (T.app _ (x', y'))) := by
  obtain ⟨i⟩ := nonempty_iso_app (lift (SSet.const x) (𝟙 _) ≫ T) e'
  obtain ⟨j⟩ := nonempty_iso_app (lift (𝟙 _) (SSet.const y') ≫ T) e
  have h (z) : (lift (SSet.const x) (𝟙 _) ≫ T).app _ z = T.app _ (x, z) :=
    congrArg (fun a => T.app _ (a, z)) (InfinityCat.const_app_vertex x z)
  have h' (z) : (lift (𝟙 _) (SSet.const y') ≫ T).app _ z = T.app _ (z, y') :=
    congrArg (fun b => T.app _ (z, b)) (InfinityCat.const_app_vertex y' z)
  rw [h, h] at i
  rw [h', h'] at j
  exact ⟨i ≪≫ j⟩

/-- For any maps `p` and `q` the tensor product of `p^* F` and the pullback of the structure sheaf
is `p^* F`. -/
theorem exterior_structureSheaf_right (hP : SheafModuleSanity.IsExterior p q P)
    {x : (pairs X Y 0) _⦋0⦌} (hx : Nonempty (SSet.hoObj ((sndSheaves X Y 0).app _ x) ≅
      SSet.hoObj (Prestack.structureSheaf Y))) :
    Nonempty (SSet.hoObj ((value hP.comp_toBase).app _ x) ≅
      SSet.hoObj ((Prestack.underlyingPullback p).app _ ((fstSheaves X Y 0).app _ x))) := by
  have := (FurtherNotions.sheafTensor Z).isSymmetricMonoidal.isCoCartesianFibration.1
  obtain ⟨T, hT⟩ := FoundationalLemmas.exists_isTensorProduct (FurtherNotions.sheafTensor Z)
  obtain ⟨i⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent
    (SheafModuleSanity.exteriorProduct_eq_tensor hP hT) x
  have e := nonempty_iso_app (Prestack.underlyingPullback q) hx
  rw [show (Prestack.underlyingPullback q).app _ (Prestack.structureSheaf Y) =
    Prestack.structureSheaf Z from Subtype.ext (Prestack.pullback_structureSheaf q)] at e
  obtain ⟨j⟩ := nonempty_iso_app_pair T
    ⟨Iso.refl (SSet.hoObj ((Prestack.underlyingPullback p).app _ ((fstSheaves X Y 0).app _ x)))⟩ e
  obtain ⟨l⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent
    (FoundationalLemmas.areNaturallyEquivalent_tensor_const hT
      ((Prestack.isUnitVertex_structureSheaf Z).isUnitObject _)) _
  exact ⟨i ≪≫ j ≪≫ l⟩

/-- That of the pullback of the structure sheaf and `q^* G` is `q^* G`. -/
theorem exterior_structureSheaf_left (hP : SheafModuleSanity.IsExterior p q P)
    {x : (pairs X Y 0) _⦋0⦌} (hx : Nonempty (SSet.hoObj ((fstSheaves X Y 0).app _ x) ≅
      SSet.hoObj (Prestack.structureSheaf X))) :
    Nonempty (SSet.hoObj ((value hP.comp_toBase).app _ x) ≅
      SSet.hoObj ((Prestack.underlyingPullback q).app _ ((sndSheaves X Y 0).app _ x))) := by
  have := (FurtherNotions.sheafTensor Z).isSymmetricMonoidal.isCoCartesianFibration.1
  obtain ⟨T, hT⟩ := FoundationalLemmas.exists_isTensorProduct (FurtherNotions.sheafTensor Z)
  obtain ⟨i⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent
    (SheafModuleSanity.exteriorProduct_eq_tensor hP hT) x
  have e := nonempty_iso_app (Prestack.underlyingPullback p) hx
  rw [show (Prestack.underlyingPullback p).app _ (Prestack.structureSheaf X) =
    Prestack.structureSheaf Z from Subtype.ext (Prestack.pullback_structureSheaf p)] at e
  obtain ⟨j⟩ := nonempty_iso_app_pair T e
    ⟨Iso.refl (SSet.hoObj ((Prestack.underlyingPullback q).app _ ((sndSheaves X Y 0).app _ x)))⟩
  obtain ⟨l⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent
    (FoundationalLemmas.areNaturallyEquivalent_const_tensor hT
      ((Prestack.isUnitVertex_structureSheaf Z).isUnitObject _)) _
  exact ⟨i ≪≫ j ≪≫ l⟩

/-- The exterior product of a sheaf `F` and the structure sheaf is `p^* F`. -/
theorem exteriorProduct_structureSheaf (hP : Prestack.IsExteriorProduct p q P)
    {x : (pairs X Y 0) _⦋0⦌} (hx : Nonempty (SSet.hoObj ((sndSheaves X Y 0).app _ x) ≅
      SSet.hoObj (Prestack.structureSheaf Y))) :
    Nonempty (SSet.hoObj ((value hP.2.comp_toBase).app _ x) ≅
      SSet.hoObj ((Prestack.underlyingPullback p).app _ ((fstSheaves X Y 0).app _ x))) :=
  exterior_structureSheaf_right hP.2 hx

/-- **The exterior product knows the projections.**  Two points with the identity and the map to the
point are the product of two points and the point, and so they are with the exchange of the two.
The exterior products differ on a sheaf that is the structure sheaf at one point and zero at the
other. -/
theorem not_isExteriorProduct_swap [Nontrivial k]
    {P : Prestack.sheafPairs (twoPoints k) (Prestack.point k) ⟶
      Prestack.sheafModule (twoPoints k)}
    (hP : Prestack.IsExteriorProduct (𝟙 _) (Prestack.toPoint _) P) :
    ¬ Prestack.IsExteriorProduct (swap k) (Prestack.toPoint _) P := by
  intro hP'
  obtain ⟨F, hF, hF'⟩ := Prestack.exists_sheaf_twoPoints k
  obtain ⟨-, -, G, -, hG⟩ := SheafModuleSanity.isEquivalence_pairs
    (twoPoints k) (Prestack.point k)
  have := (SheafModuleSanity.isEquivalence_sheaves (twoPoints k)).2.1
  have := (SheafModuleSanity.isEquivalence_sheaves (Prestack.point k)).2.1
  let x := G.app _ (F, Prestack.structureSheaf _)
  obtain ⟨a⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent (hG.comp_right (fst _ _))
    (F, Prestack.structureSheaf _)
  have b := nonempty_hoObj_iso_of_areNaturallyEquivalent (hG.comp_right (snd _ _))
    (F, Prestack.structureSheaf _)
  obtain ⟨c⟩ := exteriorProduct_structureSheaf hP (x := x) b
  obtain ⟨c'⟩ := exteriorProduct_structureSheaf hP' (x := x) b
  have comp (f : twoPoints k ⟶ _)
      (A : (Prestack.QCoh (twoPoints k) : SSet.{u + 1}) _⦋0⦌) :
      (Prestack.underlyingPullback (atPoint k true)).app _
          ((Prestack.underlyingPullback f).app _ A) =
        (Prestack.underlyingPullback (atPoint k true ≫ f)).app _ A :=
    Subtype.ext (congrArg (fun g => g.app (op ⦋0⦌) A.1)
      (Prestack.pullback_comp (atPoint k true) f)).symm
  obtain ⟨d⟩ := nonempty_iso_app (Prestack.underlyingPullback (atPoint k true)) ⟨c.symm ≪≫ c'⟩
  obtain ⟨e⟩ := nonempty_iso_app (Prestack.underlyingPullback (atPoint k true)) ⟨a⟩
  obtain ⟨e'⟩ := nonempty_iso_app (Prestack.underlyingPullback (atPoint k false)) ⟨a⟩
  rw [comp, comp, Category.comp_id, FurtherTheory.IntegralKernel.atPoint_swap] at d
  have i : SSet.hoObj (Prestack.structureSheaf (Prestack.point k)) ≅ SSet.hoObj _ :=
    eqToIso (congrArg SSet.hoObj hF).symm ≪≫ e.symm ≪≫ d ≪≫ e' ≪≫ eqToIso (congrArg SSet.hoObj hF')
  exact Prestack.ZeroOnPoint.not_isTensorOf_empty_of_iso i
    (Prestack.ZeroOnPoint.isTensorOf_empty_of_isUnitVertex (Prestack.isUnitVertex_structureSheaf _))

/-- The tensor product of sheaves on two points is no exterior product: two points are not their
own square. -/
theorem not_isExteriorProduct_id
    (P : Prestack.sheafPairs (twoPoints k) (twoPoints k) ⟶ Prestack.sheafModule (twoPoints k)) :
    ¬ Prestack.IsExteriorProduct (𝟙 (twoPoints k)) (𝟙 (twoPoints k)) P :=
  fun h => not_isProduct_twoPoints h.1

/-- The exterior product is linear over complexes and preserves colimits in each variable. -/
theorem isBilinear_of_isExteriorProduct (hP : Prestack.IsExteriorProduct p q P) :
    SheafModuleSanity.IsBilinear P :=
  SheafModuleSanity.isBilinear_exteriorProduct hP.2

/-- On the product `Y` of the point and `Y` the exterior product is not `(V, F) ↦ F`. -/
theorem not_isExteriorProduct_sndVar (Y : Prestack k) :
    ¬ Prestack.IsExteriorProduct (Prestack.toPoint Y) (𝟙 Y) (bilinearDomain.sndVar _ _ _ _) :=
  fun h => SheafModuleSanity.not_isBilinear_sndVar _ _ (isBilinear_of_isExteriorProduct h)

/-! ### Tensor products over complexes -/

/-- Complexes are a unit: on a perfect stack `Y` the exterior product `(V, F) ↦ V ⊗ F` exhibits the
sheaves on `Y` as the tensor product over complexes of the complexes and themselves. -/
theorem exists_isTensorProductOverVect_point {Y : Prestack k} (hY : Prestack.IsPerfectStack Y) :
    ∃ P : Prestack.sheafPairs (Prestack.point k) Y ⟶ Prestack.sheafModule Y,
      Prestack.IsExteriorProduct (Prestack.toPoint Y) (𝟙 Y) P ∧
        Prestack.IsTensorProductOverVect P :=
  FurtherNotions.exists_isExteriorProduct_isTensorProductOverVect hY

/-- For example this holds for the modules over an algebra. -/
theorem exists_isTensorProductOverVect_spec (A : (animatedAlgebras k) _⦋0⦌) :
    ∃ P : Prestack.sheafPairs (Prestack.point k) (Prestack.Spec A) ⟶
        Prestack.sheafModule (Prestack.Spec A), Prestack.IsTensorProductOverVect P :=
  (exists_isTensorProductOverVect_point (FurtherNotions.isPerfectStack_spec A)).imp fun _ h => h.2

/-- The zero sheaves, all those on a prestack without points, are a module in presentable
infinity-categories over complexes, and every object of it is initial. -/
theorem isPresentableCommutativeModule_of_isEmpty {E : Prestack k}
    (hE : ∀ n, IsEmpty (E.points _⦋n⦌)) :
    IsPresentableCommutativeModule.{u} (Prestack.qcohProj (Prestack.point k))
        (Prestack.sheafBase E) (Prestack.sheafScalars E) ∧
      ∀ z, SSet.IsHomInitial (fibre (Prestack.sheafBase E) (NMarked.pt 0) : SSet.{u + 1}) z := by
  have := Prestack.isIso_qcohProj_of_isEmpty fun d => hE d.unop.len
  obtain ⟨_, h⟩ := FurtherTheory.ZeroTensor.exists_isPresentable_of_isTerminal.{u}
    (FurtherTheory.ZeroTensor.isTerminalFibre (Prestack.qcohProj E) (NFin.pt 1))
  have hM := FurtherNotions.isPresentableCommutativeModule_sheafModule h
  obtain ⟨-, o, ho⟩ := hM.exists_isHomInitial
  have h₀ := isEquivalence_toPoint_zeroModule hM.1.isSymmetricMonoidal
    (FurtherNotions.isPullback_sheafModule_of_isEmpty fun d => hE d.unop.len)
  have := h₀.1
  refine ⟨hM, fun z => (FurtherTheory.isStronglyInitial_app_of_areNaturallyEquivalent
    (areNaturallyEquivalent_of_isEquivalence_toPoint h₀ (SSet.const o) (𝟙 _)) (k := z)
    ?_).isHomInitial⟩
  rw [InfinityCat.const_app_vertex]
  exact isStronglyInitial_of_isHomInitial ho

/-- **Zero times anything is zero**: if `E` has no points, then the exterior product exhibits the
sheaves on the product of `E` and a perfect stack `Y`, which are zero, as the tensor product over
complexes of those on `E` and those on `Y`. -/
theorem exists_isTensorProductOverVect_of_isEmpty (E : Prestack k)
    (hE : ∀ n, IsEmpty (E.points _⦋n⦌)) {Y : Prestack k} (hY : Prestack.IsPerfectStack Y) :
    ∃ P, Prestack.IsExteriorProduct (Prestack.prod.fst E Y) (Prestack.prod.snd E Y) P ∧
      Prestack.IsTensorProductOverVect P := by
  obtain ⟨P, hP⟩ := exists_isExteriorProduct (isProduct_prod E Y)
  have := FurtherNotions.quasicategory_qcoh Y
  have := FurtherNotions.quasicategory_qcoh (Prestack.point k)
  obtain ⟨hN, hN₀⟩ := isPresentableCommutativeModule_of_isEmpty hE
  obtain ⟨hT, hT₀⟩ := isPresentableCommutativeModule_of_isEmpty fun n =>
    ⟨fun z => (hE n).false ((Prestack.Hom.points (Prestack.prod.fst E Y)).app _ z)⟩
  have hM := FurtherNotions.isPresentableCommutativeModule_sheafModule hY.2.1.isPresentable
  have hB := isBilinear_of_isExteriorProduct hP
  exact ⟨P, hP, ModuleTensorProductSanity.isModuleTensorProduct_of_zero
    ⟨_, FurtherNotions.isPresentablySymmetricMonoidal_sheaves
      (FurtherNotions.isPerfectStack_point k).2.1.isPresentable⟩ hN hM hT hN₀ hT₀ hB.1 hB.2.choose
        hB.2.choose_spec.1, (isUniversalBilinear_of_zero hN hM hT hN₀ hT₀ hB).2.2.2.2⟩

/-- Tensor products over complexes are unique: if the sheaves on `Z` and those on `W` are both the
tensor product of the sheaves on `X` and those on `Y`, they are equivalent. -/
theorem exists_isEquivalence_of_isTensorProductOverVect {X Y Z W : Prestack k}
    {P : Prestack.sheafPairs X Y ⟶ Prestack.sheafModule Z}
    {Q : Prestack.sheafPairs X Y ⟶ Prestack.sheafModule W}
    (hP : Prestack.IsTensorProductOverVect P) (hQ : Prestack.IsTensorProductOverVect Q) :
    ∃ F : (Prestack.QCoh Z : SSet.{u + 1}) ⟶ Prestack.QCoh W, IsEquivalence F := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have e : ∀ V : Prestack k, IsEquivalence (FurtherNotions.functorModuleFamily (Prestack.qcohProj V)
      (Prestack.pullback (Prestack.toPoint V)) 0) := fun V =>
    FurtherNotions.isEquivalence_functorModuleFamily_zero (Prestack.isSymmetricMonoidal_qcohProj hq _)
      (Prestack.isSymmetricMonoidal_qcohProj hq V) (Prestack.isSymMonFunctor_pullback hq _)
  obtain ⟨F, _, -, hF⟩ := hP.isUniversalBilinear.exists_isEquivalence_underlying
    hQ.isUniversalBilinear
  obtain ⟨h₁, h₂, G, hG₁, hG₂⟩ := e Z
  exact ⟨_, (show IsEquivalence G from ⟨h₂, h₁, _, hG₂.symm, hG₁.symm⟩).comp (hF.comp (e W))⟩

/-- The functor of a tensor product over complexes is linear over complexes and preserves colimits
in each variable. -/
theorem isBilinear_of_isTensorProductOverVect (hP : Prestack.IsTensorProductOverVect P) :
    SheafModuleSanity.IsBilinear P :=
  hP.isUniversalBilinear.2.2.2.1

/-- So the sheaves on `Y` with the functor `(F, G) ↦ G` are not the tensor product of those on `X`
and themselves. -/
theorem not_isTensorProductOverVect_sndVar (X Y : Prestack k) :
    ¬ Prestack.IsTensorProductOverVect (SheafModuleSanity.sndVar X Y) := fun h =>
  SheafModuleSanity.not_isBilinear_sndVar X Y (isBilinear_of_isTensorProductOverVect h)

/-- **A tensor product over complexes has pullbacks** to every perfect stack `W` with maps `f` and
`g` to `X` and `Y`, as the sheaves on the product have: the value on `F` and `G` goes to
`f^* F ⊗ g^* G`. -/
theorem exists_pullback_of_isTensorProductOverVect {W : Prestack k}
    (hP : Prestack.IsTensorProductOverVect P) (h : P ≫ SheafModuleSanity.base Z =
      SheafModuleSanity.pairBase X Y ≫ NMarked.relabel NMarked.keepBoth)
    (hW : Prestack.IsPerfectStack W) {f : W ⟶ X} {g : W ⟶ Y}
    {Q : Prestack.sheafPairs X Y ⟶ Prestack.sheafModule W}
    (hQ : SheafModuleSanity.IsExterior f g Q) :
    ∃ L : (Prestack.QCoh Z : SSet.{u + 1}) ⟶ Prestack.QCoh W,
      SSet.PreservesSmallColimits.{u} L ∧
        AreNaturallyEquivalent (value h ≫ L) (value hQ.comp_toBase) := by
  let sW := SheafModuleSanity.base W
  have := FurtherNotions.quasicategory_qcoh W
  have hk := FurtherNotions.isPresentableCommutativeModule_sheafModule hW.2.1.isPresentable
  have hB := hP.isUniversalBilinear
  obtain ⟨L, ⟨hLr, hLs, -, hLc⟩, hPL⟩ := hB.exists_factor hk
    (SheafModuleSanity.isBilinear_exteriorProduct hQ)
  have := hk.1.innerFibration_lift
  have := hk.1.isCoCartesianFibration.1
  have hs : lift sW (SheafModuleSanity.complexes W) ≫ fst _ _ = sW := lift_fst _ _
  have : SSet.InnerFibration (lift sW (SheafModuleSanity.complexes W) ≫ fst _ _) := by rwa [hs]
  have hPQ := (AreEquivalentSections.areNaturallyEquivalentOver (by
    rw [comp_lift, Category.assoc, Category.assoc, hLr, hLs, hB.2.2.2.1.1, h]
    rfl) hPL).comp_base (b := fst _ _)
  rw [hs] at hPQ
  obtain ⟨h₁, h₂, E, hE, hE'⟩ := SheafModuleSanity.isEquivalence_sheaves Z
  let L₀ := fibreMap L hLs (NMarked.pt 0) ≫ SheafModuleSanity.sheaves W 0
  refine ⟨E ≫ L₀, PresentableObj.preservesSmallColimits_comp
    (show IsEquivalence E from ⟨h₂, h₁, _, hE'.symm, hE.symm⟩).preservesSmallColimits
    (PresentableObj.preservesSmallColimits_comp hLc
      (SheafModuleSanity.isEquivalence_sheaves W).preservesSmallColimits), ?_⟩
  let s := SheafModuleSanity.pairBase X Y ≫ NMarked.relabel NMarked.keepBoth
  exact ((hE.comp_left (fibreMapOver (NMarked.relabel NMarked.keepBoth) P h
    (NMarked.pt 0))).comp_right L₀).symm.trans (((AreNaturallyEquivalentOver.fibreMap (p := s)
      (hF := by rw [Category.assoc, hLs, h]) (hG := hQ.comp_toBase) hPQ (NMarked.pt 0)).comp_left
        (fibreMapOver (NMarked.relabel NMarked.keepBoth) (𝟙 (Prestack.sheafPairs X Y))
          (Category.id_comp s) (NMarked.pt 0))).comp_right (SheafModuleSanity.sheaves W 0))

/-- So if the sheaves on `X`, with their tensor product, are the tensor product over complexes of
themselves with themselves, then a sheaf has one value at all points of `X`. -/
theorem nonempty_iso_of_isTensorProductOverVect
    {P : Prestack.sheafPairs X X ⟶ Prestack.sheafModule X}
    (hP : SheafModuleSanity.IsExterior (𝟙 X) (𝟙 X) P) (h : Prestack.IsTensorProductOverVect P)
    (f g : Prestack.point k ⟶ X) (F : (Prestack.QCoh X : SSet.{u + 1}) _⦋0⦌) :
    Nonempty (SSet.hoObj ((Prestack.underlyingPullback f).app _ F) ≅
      SSet.hoObj ((Prestack.underlyingPullback g).app _ F)) := by
  have := (SheafModuleSanity.isEquivalence_sheaves X).2.1
  have := (SheafModuleSanity.isEquivalence_sheaves (Prestack.point k)).2.1
  obtain ⟨Q, hQ⟩ := SheafModuleSanity.exists_exteriorProduct f g
  obtain ⟨L, -, hL⟩ := exists_pullback_of_isTensorProductOverVect h hP.comp_toBase
    (FurtherNotions.isPerfectStack_point k) hQ
  obtain ⟨-, -, G, -, hG⟩ := SheafModuleSanity.isEquivalence_pairs X X
  let O := Prestack.structureSheaf X
  have hid (A : (Prestack.QCoh X : SSet.{u + 1}) _⦋0⦌) :
      (Prestack.underlyingPullback (𝟙 X)).app _ A = A :=
    Subtype.ext (congrArg (fun φ => φ.app (op ⦋0⦌) A.1) (Prestack.pullback_id X))
  have a := nonempty_hoObj_iso_of_areNaturallyEquivalent (hG.comp_right (fst _ _))
  have b := nonempty_hoObj_iso_of_areNaturallyEquivalent (hG.comp_right (snd _ _))
  obtain ⟨i⟩ := exterior_structureSheaf_right hP (x := G.app _ (F, O)) (b (F, O))
  obtain ⟨i'⟩ := exterior_structureSheaf_left hP (x := G.app _ (O, F)) (a (O, F))
  obtain ⟨j⟩ := exterior_structureSheaf_right hQ (x := G.app _ (F, O)) (b (F, O))
  obtain ⟨j'⟩ := exterior_structureSheaf_left hQ (x := G.app _ (O, F)) (a (O, F))
  rw [hid] at i i'
  obtain ⟨m⟩ := a (F, O)
  obtain ⟨m'⟩ := b (O, F)
  obtain ⟨n⟩ := nonempty_iso_app (Prestack.underlyingPullback f) ⟨m⟩
  obtain ⟨n'⟩ := nonempty_iso_app (Prestack.underlyingPullback g) ⟨m'⟩
  obtain ⟨l⟩ := nonempty_iso_app L ⟨i ≪≫ m ≪≫ m'.symm ≪≫ i'.symm⟩
  obtain ⟨c⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent hL (G.app _ (F, O))
  obtain ⟨c'⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent hL (G.app _ (O, F))
  exact ⟨n.symm ≪≫ j.symm ≪≫ c.symm ≪≫ l ≪≫ c' ≪≫ j' ≪≫ n'⟩

/-- On two points this fails: their sheaves are not the tensor product of themselves with
themselves. -/
theorem not_isTensorProductOverVect_twoPoints [Nontrivial k]
    {P : Prestack.sheafPairs (twoPoints k) (twoPoints k) ⟶ Prestack.sheafModule (twoPoints k)}
    (hP : SheafModuleSanity.IsExterior (𝟙 _) (𝟙 _) P) : ¬ Prestack.IsTensorProductOverVect P := by
  intro h
  obtain ⟨F, hF, hF'⟩ := Prestack.exists_sheaf_twoPoints k
  obtain ⟨i⟩ := nonempty_iso_of_isTensorProductOverVect hP h (atPoint k true) (atPoint k false) F
  rw [hF, hF'] at i
  exact Prestack.ZeroOnPoint.not_isTensorOf_empty_of_iso i
    (Prestack.ZeroOnPoint.isTensorOf_empty_of_isUnitVertex (Prestack.isUnitVertex_structureSheaf _))

/-- The zero sheaves, all those on a prestack without points, are not the tensor product of the
complexes with themselves. -/
theorem not_isTensorProductOverVect_of_isEmpty [Nontrivial k] (E : Prestack k)
    (hE : ∀ n, IsEmpty (E.points _⦋n⦌))
    (P : Prestack.sheafPairs (Prestack.point k) (Prestack.point k) ⟶ Prestack.sheafModule E) :
    ¬ Prestack.IsTensorProductOverVect P :=
  FurtherNotions.not_isTensorProductOverVect_of_isEmpty (fun d => hE d.unop.len) P

end DerivedGeometry.ExteriorProductSanity
