/-
Tests for the 3-category of fusion categories.
-/
import Canon.HigherFusion.GappedBoundary.Fus
import Canon.CategoryTheory.Monoidal.Fusion.Bimodule.Basic.Sanity
import Canon.HigherCat.DwyerKan.Witnesses.SegalEquivalentObj
import Canon.HigherCat.FullyDualizablePart.Sanity
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.HigherFusion.GappedBoundary.Fus.Witnesses.FusCells
import Canon.HigherFusion.GappedBoundary.Fus.Witnesses.FusLabels
import Canon.Lemmas.DrinfeldCenter.CharZeroSeparable
import Canon.Lemmas.FurtherTheory.AbsorbingAdjoints
import Canon.Lemmas.FurtherTheory.FdPartExamples
import Canon.Lemmas.HigherCat.CodiscreteNerve
import Canon.Lemmas.HigherCat.ConstDiscreteObj
import Canon.Lemmas.HigherCat.DiscreteFibre
import Canon.Lemmas.HigherCat.EquivalentObj
import Canon.Lemmas.HigherCat.EvaluationInvertible
import Canon.Lemmas.HigherCat.GammaMonoidComplete
import Canon.Lemmas.HigherCat.HomSpaceKan
import Canon.Lemmas.HigherCat.IdentityCompletion
import Canon.Lemmas.HigherCat.KanEdge
import Canon.Lemmas.HigherCat.ToConstGamma
import Canon.Lemmas.HigherFusion.GappedBoundary.FinToAlgCatC.Cells
import Canon.Lemmas.HigherFusion.GappedBoundary.FusEmbeddingPoint
import Canon.Lemmas.HigherFusion.GappedBoundary.ProductUnit
import Canon.Lemmas.HigherFusion.GappedBoundary.RegularModule
import Canon.Lemmas.PrTensor.UnitValue
import Canon.Lemmas.TensorCat.CommModules.Cells
import Canon.Lemmas.TensorCat.Dual.ProductExistence
import Canon.Lemmas.TensorCat.Dual.SemisimpleComposite
import Canon.Lemmas.TensorCat.Dual.SeparableMop
import Canon.Lemmas.TensorCat.RelativeDeligneUnit
import Canon.Lemmas.TensorCat.RightModuleMop
import Canon.Lemmas.TensorCat.RigidBilinear
import Canon.Lemmas.TensorCat.SubcategoryModels
import Canon.Lemmas.TensorCat.TCSep.ProductSeparable
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Lemmas.TensorCat.VecG.CenterSemisimple
import Canon.Lemmas.TensorCat.ZeroBimodule
import Canon.Lemmas.TensorCat.ZeroTensorCat
import Canon.TensorCat.Basic.Sanity
import Canon.TensorCat.TC.Cells.Sanity
import Canon.TensorCat.TC.Presentation.Sanity
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.SingleObj

/-!
# Tests for `Fus`

* The sub-functor on classes of objects and of 1-morphisms: its objects and 1-morphisms lie in the
  classes, on all classes it is everything, and a class without objects leaves nothing over `⟨1⟩`.
* Vector spaces are a fusion category, and so are two copies of them and the vector spaces
  graded by a finite group, with any 3-cocycle; the zero category and, in characteristic two, the
  representations of the group of order two are none. The fusion categories of `TensorCat.IsFusion`
  are those whose unit has no endomorphisms but the scalars.
* Regular modules are unique up to equivalence; two copies of vector spaces are not the regular
  module of vector spaces.
* In every presentation every fusion category is an object of `Fus`, and every object of `Fus`
  is a fusion category with its unit, every 1-morphism a semisimple bimodule category.
* For labellings that tell them apart, only fusion categories label objects and only semisimple
  bimodule categories label 1-morphisms; both classes are closed under equivalence.
* Images keep their labels apart, and a regular module is acted on faithfully: neither the zero
  category nor an equivalent category with a collapsed action is one.
* The natural numbers have a proper fully dualizable part, zero, and the integers are their own;
  parts are unique; the even integers and the point are full sub-3-categories of the integers, and
  the integers are none of the point.
* Parts ask for adjoints of 1- and of 2-morphisms and for none of 3-morphisms: with the natural
  numbers as cells of one dimension and one cell below it, a part has only zero in dimensions 1
  and 2 and all 3-morphisms in dimension 3. Functors from 3-categories with duals factor through
  parts: monomorphisms, functors through a sub-3-category with duals, every functor into a
  3-category with duals or into these examples.
* Every semisimple bimodule category between fusion categories is a 1-morphism of `Fus`, the
  regular module of two copies of vector spaces one of them; all higher cells are kept.
* The value of vector spaces is the unit of `C`.
* The objects of `Fus` are exactly the fusion categories, the 1-morphisms the semisimple bimodule
  categories.
* `Fus` is closed under products, opposites and composites.
* The point has no embedding of `Fus`.
* The value of a category or of a bimodule category is unique up to equivalence.
* The cells of `Fus` in each dimension are those of the source inside the Morita 3-category, for
  every presentation, so two presentations give the same cells; the endomorphisms of the unit are
  the semisimple categories.
* An embedding labels objects: values are closed under equivalence in `C`, and the zero category,
  not equivalent to any fusion category, has none, and its bimodule categories no arrow value.
-/

namespace HigherFusion.FusTests

open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace TensorCat

open scoped MonoidalRightAction

open TensorCat.TCPresentation (homSpaceArrow)

open FurtherTheory.FdPartExamples (cells zeroCell)

universe w

section Sub

variable {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1))
  (p : Set (A.obj (1 : ℕ)).Obj) (q : Set ((A.obj (1 : ℕ)).curry _⦋1⦌).Obj)

/-- The objects of the sub-functor lie in the class of objects. -/
theorem objMap_ι_mem (x : ((subGamma A p q).obj (1 : ℕ)).Obj) :
    objMap ((subGamma.ι A p q).app (1 : ℕ)) x ∈ p := by
  have h := (x.2 (𝟙 _) (𝟙 _)).1 (𝟙 _)
  simp at h
  exact h

/-- The 1-morphisms of the sub-functor lie in the class of 1-morphisms. -/
theorem arrow_ι_mem (f : (((subGamma A p q).obj (1 : ℕ)).curry _⦋1⦌).Obj) :
    objMap ((curryMap ((subGamma.ι A p q).app (1 : ℕ))).app (op ⦋1⦌)) f ∈ q := by
  have h := (f.2 (𝟙 _) (𝟙 _)).2 (𝟙 _)
  simp at h
  exact h

/-- On all objects and all 1-morphisms the sub-functor is everything, in all dimensions. -/
theorem mem_univ (m : SegalGamma) (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
    (s : ((A.obj m).obj K).obj L) :
    s ∈ (subGammaLevel A Set.univ Set.univ m K).obj L :=
  fun _ _ => ⟨fun _ => trivial, fun _ => trivial⟩

/-- The sub-functor keeps every higher cell: a point is in it as soon as all its objects and
1-morphisms are. -/
theorem mem_of_faces (m : SegalGamma)
    (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) (s : ((A.obj m).obj K) _⦋0⦌)
    (h₀ : ∀ φ : K ⟶ op (zeroIndex (n + 1)),
      ((A.obj m).map φ).app (op ⦋0⦌) s ∈ (subGammaLevel A p q m _).obj (op ⦋0⦌))
    (h₁ : ∀ φ : K ⟶ op ((consFunctor n).obj (⦋1⦌, zeroIndex n)),
      ((A.obj m).map φ).app (op ⦋0⦌) s ∈ (subGammaLevel A p q m _).obj (op ⦋0⦌)) :
    s ∈ (subGammaLevel A p q m K).obj (op ⦋0⦌) := by
  intro g v
  refine ⟨fun φ => ?_, fun φ => ?_⟩
  · simpa [NatTrans.naturality_apply] using (h₀ φ g v).1 (𝟙 _)
  · simpa [NatTrans.naturality_apply] using (h₁ φ g v).2 (𝟙 _)

/-- Without objects the sub-functor has no cells. -/
theorem isEmpty_obj_of_empty : IsEmpty ((subGamma A ∅ q).obj (1 : ℕ)).Obj :=
  ⟨fun x => objMap_ι_mem A ∅ q x⟩

end Sub

/-- Vector spaces are a fusion category. -/
theorem isFusionCat_vect : IsFusionCat (FinTensorCat.vect ℂ) :=
  ⟨fgModuleCat_isMultifusion, TensorCat.Witnesses.fgModuleCat_not_isZero_unit⟩

/-- A fusion category may have a unit that is not simple: the finitely generated modules over
`ℂ × ℂ`, two copies of vector spaces, are one, and their unit has more endomorphisms than the
scalars. -/
theorem isFusionCat_prod : IsFusionCat (CommModules.commAlg ℂ (ℂ × ℂ)) ∧
    ¬ Function.Surjective (algebraMap ℂ (End (𝟙_ (CommModules.commAlg ℂ (ℂ × ℂ)).carrier))) := by
  have hfin := (CommModules.commAlg ℂ (ℂ × ℂ)).isFiniteAbelian
  have hss : IsSemisimple (FGModuleCat.{0} (ℂ × ℂ)) :=
    FiniteModules.isSemisimple_iff_isSemisimpleRing.2 inferInstance
  have hmf : IsMultifusion ℂ (FGModuleCat.{0} (ℂ × ℂ)) :=
    { toIsLocallyFinite := hfin.toIsLocallyFinite
      rigid := CommModules.nonempty_rigidCategory (ℂ × ℂ)
      monoidalPreadditiveB := inferInstance
      monoidalLinear := CommModules.monoidalLinear ℂ (ℂ × ℂ)
      isSemisimpleObject := hss.isSemisimpleObject
      enoughProjectives := hfin.enoughProjectives
      finite_simples := hfin.finite_simples }
  refine ⟨⟨hmf, show ¬ IsZero (𝟙_ (FGModuleCat.{0} (ℂ × ℂ))) from fun hz => ?_⟩,
    show ¬ Function.Surjective (algebraMap ℂ (End (𝟙_ (FGModuleCat.{0} (ℂ × ℂ))))) from
      fun hs => ?_⟩
  · have h := congrArg (fun f => f.hom.hom (1 : ℂ × ℂ))
      (hz.eq_of_src (𝟙 (𝟙_ (FGModuleCat.{0} (ℂ × ℂ)))) 0)
    exact one_ne_zero (α := ℂ × ℂ) h
  · obtain ⟨z, hz⟩ := hs (((1, 0) : ℂ × ℂ) • 𝟙 (𝟙_ (FGModuleCat.{0} (ℂ × ℂ))))
    have h := congrArg (fun f : 𝟙_ (FGModuleCat.{0} (ℂ × ℂ)) ⟶ _ => f.hom.hom (1 : ℂ × ℂ))
      ((Algebra.algebraMap_eq_smul_one (A := End (𝟙_ (FGModuleCat.{0} (ℂ × ℂ)))) z).symm.trans hz)
    have h' : z • (1 : ℂ × ℂ) = ((1, 0) : ℂ × ℂ) • (1 : ℂ × ℂ) := h
    have h1 := congrArg Prod.fst h'
    have h2 := congrArg Prod.snd h'
    simp at h1 h2
    simp [h1] at h2

/-- Link. The fusion categories in the sense of `TensorCat.IsFusion` are the present ones whose unit
has no endomorphisms but the scalars. -/
theorem isFusion_iff_isFusionCat {k : Type w} [Field k] (Φ : FinTensorCat k) :
    IsFusion k Φ.carrier ↔
      IsFusionCat Φ ∧ Function.Surjective (algebraMap k (End (𝟙_ Φ.carrier))) := by
  constructor
  · exact fun h => ⟨⟨h.toIsMultifusion, fun hz => one_ne_zero (h.unit_end.1 (hz.eq_of_src _ _))⟩,
      h.unit_end.2⟩
  · rintro ⟨⟨hm, h0⟩, hs⟩
    have : Nontrivial (End (𝟙_ Φ.carrier)) :=
      ⟨𝟙 _, 0, fun h => h0 ((IsZero.iff_id_eq_zero _).2 h)⟩
    exact { hm with unit_end := ⟨(algebraMap k (End (𝟙_ Φ.carrier))).injective, hs⟩ }

/-- Fusion categories in the strict sense, `CategoryTheory.IsFusionCategory`, are the fusion
categories whose unit has no endomorphisms but the scalars. -/
theorem isFusionCategory_iff_isFusionCat {k : Type w} [Field k] {C : Type*} [Category.{w} C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] (hC : TensorCat.IsFiniteAbelian k C)
    (hT : IsRightExactBilinear k (curriedTensor C)) :
    IsFusionCategory k C ↔
      IsFusionCat (k := k)
          { carrier := C, isFiniteAbelian := hC, tensor_bilinear := hT, rigid := ⟨‹_›⟩ } ∧
        Function.Surjective (algebraMap k (End (𝟙_ C))) :=
  isFusionCategory_iff_isFusion.trans (isFusion_iff_isFusionCat
    { carrier := C, isFiniteAbelian := hC, tensor_bilinear := hT, rigid := ⟨‹_›⟩ })

/-- The vector spaces graded by a finite group, abelian or not, with the associator given by any
3-cocycle, are a fusion category. -/
theorem isFusionCat_twistedVecG {G : Type} [Group G] [Finite G]
    (ω : groupCohomology.mulCocycles₃ G ℂˣ) : IsFusionCat (FinTensorCat.vecG ℂ ω) := by
  have h : IsFusion ℂ (FinTensorCat.vecG ℂ ω).carrier := VecG.isFusion (k := ℂ) (ω := ω)
  exact ⟨h.toIsMultifusion, fun hz => one_ne_zero (h.unit_end.1 (hz.eq_of_src _ _))⟩

/-- The vector spaces graded by the group of order two are a fusion category. -/
theorem isFusionCat_vecG : IsFusionCat
    (FinTensorCat.vecG ℂ (1 : groupCohomology.mulCocycles₃ ℤˣ ℂˣ)) :=
  isFusionCat_twistedVecG 1

/-- The zero category is not a fusion category. -/
theorem not_isFusionCat_zero : ¬ IsFusionCat (FinTensorCat.zero ℂ) :=
  fun h => h.2 (FinTensorCat.isZero_zero ℂ _)

/-- **Non-example**: over a field of characteristic two the representations of the group of order
two are a nonzero finite tensor category that is no fusion category, not being semisimple. -/
theorem exists_finTensorCat_not_isFusionCat (k : Type) [Field k] [CharP k 2] :
    ∃ Φ : FinTensorCat.{0, 0, 1} k, ¬ IsZero (𝟙_ Φ.carrier) ∧ ¬ IsFusionCat Φ := by
  have hT := BasicSanity.isTensor_fdRep k (Multiplicative (ZMod 2))
  have hrig := hT.rigid
  refine ⟨{ carrier := FDRep k (Multiplicative (ZMod 2))
            isFiniteAbelian := BasicSanity.isFiniteAbelian_fdRep_cyclicTwo k
            tensor_bilinear := isRightExactBilinear_curriedTensor_of_rigid k _ hrig
            rigid := hrig }, fun h => ?_,
    fun h => BasicSanity.not_isSemisimple_fdRep_cyclicTwo k h.1.toIsSemisimple⟩
  exact one_ne_zero (hT.unit_end.1 (h.eq_of_src (_ : 𝟙_ (FDRep k (Multiplicative (ZMod 2))) ⟶ _) _))

section Presentation

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation ℂ A)

/-- Every object of `Fus` is a nonzero semisimple finite tensor category. -/
theorem exists_fusionCat_of_obj (x : ((fusGamma P).obj (1 : ℕ)).Obj) :
    ∃ Φ : FinTensorCat.{0, 0, 1} ℂ, IsSemisimple Φ.carrier ∧ ¬ IsZero (𝟙_ Φ.carrier) ∧
      IsEquivalentObj (A.obj (1 : ℕ)) (P.obj Φ) (objMap ((fusGamma.ι P).app (1 : ℕ)) x) := by
  obtain ⟨Φ, hΦ, h⟩ := objMap_ι_mem A _ _ x
  exact ⟨Φ, hΦ.1.toIsSemisimple, hΦ.2, h⟩

/-- Every 1-morphism of `Fus` is a semisimple bimodule category between fusion categories. -/
theorem exists_bimodule_of_arrow (f : (((fusGamma P).obj (1 : ℕ)).curry _⦋1⦌).Obj) :
    ∃ (Φ Ψ : FinTensorCat.{0, 0, 1} ℂ) (M : FinBimodCat ℂ Φ Ψ),
      IsSemisimple Φ.carrier ∧ IsSemisimple Ψ.carrier ∧ IsSemisimple M.carrier ∧
      IsEquivalentObj ((A.obj (1 : ℕ)).curry _⦋1⦌)
        (objMap (homSpaceArrow _ (P.obj Φ) (P.obj Ψ)) (P.one M))
        (objMap ((curryMap ((fusGamma.ι P).app (1 : ℕ))).app (op ⦋1⦌)) f) := by
  obtain ⟨Φ, Ψ, M, hΦ, hΨ, hM, h⟩ := arrow_ι_mem A _ _ f
  exact ⟨Φ, Ψ, M, hΦ.1.toIsSemisimple, hΨ.1.toIsSemisimple, hM, h⟩

/-- The identity arrow of an object is its degenerate 1-morphism. -/
theorem map_toZero_eq_idArrow (X : NUpleSimplicialSpace.{0} 3) (x : X.Obj) :
    (X.map (toZero ((consFunctor 2).obj (⦋1⦌, zeroIndex 2))).op).app (op ⦋0⦌) x =
      X.idArrow x := by
  have h : toZero ((consFunctor 2).obj (⦋1⦌, zeroIndex 2)) =
      (consFunctor 2).map ((SimplexCategory.σ 0, 𝟙 _) :
        (⦋1⦌, zeroIndex 2) ⟶ (⦋0⦌, zeroIndex 2)) ≫ toZero _ :=
    funext fun _ => Subsingleton.elim _ _
  rw [h, op_comp, Functor.map_comp]
  unfold idArrow
  symm
  refine (congrArg SSet.yonedaEquiv (SSet.const_comp _ _)).trans ?_
  exact SSet.yonedaEquiv_const _

/-- Objects in one path component have equivalent identity arrows. -/
theorem isEquivalentObj_degenerate {x y : (A.obj (1 : ℕ)).Obj}
    (hc : IsCompleteNFoldSegal (A.obj (1 : ℕ))) (h : SSet.π₀.mk x = SSet.π₀.mk y)
    (φ : op (zeroIndex 3) ⟶ op ((consFunctor 2).obj (⦋1⦌, zeroIndex 2))) :
    IsEquivalentObj ((A.obj (1 : ℕ)).curry _⦋1⦌)
      (((A.obj (1 : ℕ)).map φ).app (op ⦋0⦌) x) (((A.obj (1 : ℕ)).map φ).app (op ⦋0⦌) y) :=
  (isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_arrows hc) _ _).2
    (congrArg (SSet.mapπ₀ ((A.obj (1 : ℕ)).map φ)) h)

/-- A nonzero finite tensor category is not equivalent to the zero category in a presentation:
every bimodule category over the zero category is zero, so none inverts to the identity. -/
theorem not_isEquivalentObj_zero {Ψ : FinTensorCat.{0, 0, 1} ℂ} (hΨ : ¬ IsZero (𝟙_ Ψ.carrier)) :
    ¬ IsEquivalentObj (A.obj (1 : ℕ)) (P.obj Ψ) (P.obj (FinTensorCat.zero ℂ)) := fun h => by
  obtain ⟨M, N, ⟨c⟩, -⟩ := P.obj_equiv_iff.1 h
  have hM : ∀ m : M.carrier, IsZero m := fun m => by
    have := (M.rightAction_bilinear.2 m).1
    exact (((MonoidalRightAction.curriedAction _ M.carrier).flip.obj m).map_isZero
      (FinTensorCat.isZero_zero ℂ (𝟙_ _))).of_iso
        (MonoidalRightAction.actionUnitIso m).symm
  obtain ⟨e, -, -⟩ := IsRelativeDeligneProduct.exists_equivalence c.isRelativeDeligneProduct
    (FinBimodCat.isRelativeDeligneProduct_zeroBalanced M N (Or.inl hM))
  exact hΨ ((e.inverse.map_isZero (FinBimodCat.zero_isZero (e.functor.obj _))).of_iso
    (e.unitIso.app (𝟙_ Ψ.carrier)))

/-- The image of any cell of `A⟨1⟩` under a morphism that factors through `⟨0⟩` lies in the
component of the degenerate cell on the unit object. -/
theorem π₀_mk_map_eq_vect (g : @Quiver.Hom SegalGamma _ (1 : ℕ) (1 : ℕ))
    (h : ∃ t : @Quiver.Hom SegalGamma _ (1 : ℕ) (0 : ℕ), t ≫ SegalGamma.unitHom (1 : ℕ) = g)
    (K : Fin 3 → SimplexCategory) (s : ((A.obj (1 : ℕ)).obj (op K)) _⦋0⦌) :
    SSet.π₀.mk (((A.map g).app (op K)).app (op ⦋0⦌) s) =
      SSet.π₀.mk (((A.obj (1 : ℕ)).map (toZero K).op).app (op ⦋0⦌)
        (P.obj (FinTensorCat.vect ℂ))) := by
  obtain ⟨hA, e, he⟩ := P.obj_vect
  obtain ⟨t, rfl⟩ := h
  have h0 : SSet.π₀.mk (((A.map t).app (op K)).app (op ⦋0⦌) s) =
      SSet.π₀.mk (((A.obj (0 : ℕ)).map (toZero K).op).app (op ⦋0⦌) e) := by
    refine (hA.2 0 (op K)).bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    exact congrArg SSet.π₀.mk (SSet.yonedaEquiv.symm.injective (Pi.hom_ext _ _ fun β => β.elim0))
  have h1 := congrArg (SSet.mapπ₀ ((A.map (SegalGamma.unitHom (1 : ℕ))).app (op K))) h0
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h1
  rw [A.map_comp]
  refine h1.trans ?_
  have hn := congrArg (fun u => u.app (op ⦋0⦌) e)
    ((A.map (SegalGamma.unitHom (1 : ℕ))).naturality (toZero K).op)
  refine (congrArg SSet.π₀.mk hn).trans ?_
  exact congrArg (SSet.mapπ₀ ((A.obj (1 : ℕ)).map (toZero K).op))
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal P.complete _ _).1 he)

/-- An endomorphism of `⟨1⟩` is the identity or factors through `⟨0⟩`. -/
theorem eq_id_or_factors (g : @Quiver.Hom SegalGamma _ (1 : ℕ) (1 : ℕ)) :
    g = 𝟙 _ ∨ ∃ t : @Quiver.Hom SegalGamma _ (1 : ℕ) (0 : ℕ),
      t ≫ SegalGamma.unitHom (1 : ℕ) = g := by
  rcases (show ∀ a : Fin 2, a = 0 ∨ a = 1 by decide) (g.hom.toFun 1) with hg | hg
  · refine Or.inr
      ⟨InducedCategory.homMk { toFun := fun _ : Fin 2 => (0 : Fin 1), map_point := rfl }, ?_⟩
    apply InducedCategory.hom_ext
    apply Pointed.Hom.ext
    funext j
    fin_cases j
    · exact g.hom.map_point.symm
    · exact hg.symm
  · refine Or.inl ?_
    apply InducedCategory.hom_ext
    apply Pointed.Hom.ext
    funext j
    fin_cases j
    · exact g.hom.map_point
    · exact hg

/-- The identity of an object in the component of a fusion category is a 1-morphism of `Fus`. -/
theorem degenerate_mem_fusArrows {Φ : FinTensorCat.{0, 0, 1} ℂ} (hΦ : IsFusionCat Φ)
    {x : (A.obj (1 : ℕ)).Obj} (hx : SSet.π₀.mk x = SSet.π₀.mk (P.obj Φ))
    (φ : op (zeroIndex 3) ⟶ op ((consFunctor 2).obj (⦋1⦌, zeroIndex 2))) :
    ((A.obj (1 : ℕ)).map φ).app (op ⦋0⦌) x ∈ fusArrows P := by
  refine ⟨_, _, FinBimodCat.regular _, hΦ, hΦ, hΦ.1.toIsSemisimple,
    isEquivalentObj_trans_of_isCompleteNFoldSegal (isCompleteNFoldSegal_arrows P.complete) ?_
      (isEquivalentObj_degenerate P.complete hx.symm φ)⟩
  rw [show φ = (toZero _).op from Quiver.Hom.unop_inj (funext fun _ => Subsingleton.elim _ _),
    map_toZero_eq_idArrow, ← objMap_homSpaceArrow_idHom]
  exact IsEquivalentObj.map _ (P.one_regular _)

/-- An object whose images under all endomorphisms of `⟨1⟩` lie in components of fusion
categories is an object of `Fus`. -/
theorem mem_fusGamma_of_forall (x : (A.obj (1 : ℕ)).Obj)
    (h : ∀ g : @Quiver.Hom SegalGamma _ (1 : ℕ) (1 : ℕ), ∃ Φ, IsFusionCat Φ ∧
      SSet.π₀.mk (objMap (A.map g) x) = SSet.π₀.mk (P.obj Φ)) :
    x ∈ (subGammaLevel A {x | ∃ Φ, IsFusionCat Φ ∧ IsEquivalentObj (A.obj (1 : ℕ)) (P.obj Φ) x}
      (fusArrows P) (1 : ℕ) (op (zeroIndex 3))).obj (op ⦋0⦌) := by
  intro g v
  obtain ⟨Φ, hΦ, hg⟩ := h g
  obtain rfl : v = 𝟙 _ := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  refine ⟨fun φ => ?_, fun φ => ?_⟩
  · obtain rfl : φ = 𝟙 _ := Quiver.Hom.unop_inj (funext fun _ => Subsingleton.elim _ _)
    refine ⟨_, hΦ, (isEquivalentObj_iff_of_isCompleteNFoldSegal P.complete _ _).2 ?_⟩
    simpa using hg.symm
  · have h₂ := degenerate_mem_fusArrows P hΦ hg φ
    have hn := congrArg (fun t => t.app (op ⦋0⦌) x) ((A.map g).naturality φ)
    simp only [NatTrans.comp_app, types_comp_apply] at hn
    simpa [hn] using h₂

/-- Every fusion category, its unit simple or not, is an object of `Fus`. -/
theorem exists_obj_of_isFusionCat {Φ : FinTensorCat.{0, 0, 1} ℂ} (hΦ : IsFusionCat Φ) :
    ∃ x : ((fusGamma P).obj (1 : ℕ)).Obj,
      objMap ((fusGamma.ι P).app (1 : ℕ)) x = P.obj Φ := by
  refine ⟨⟨P.obj Φ, mem_fusGamma_of_forall P _ fun g => ?_⟩, rfl⟩
  rcases eq_id_or_factors g with rfl | hg
  · exact ⟨Φ, hΦ, congrArg (fun t => SSet.π₀.mk (objMap t (P.obj Φ))) (A.map_id _)⟩
  · refine ⟨_, isFusionCat_vect, (π₀_mk_map_eq_vect P g hg _ _).trans ?_⟩
    rw [show toZero (zeroIndex 3) = 𝟙 _ from funext fun _ => Subsingleton.elim _ _, op_id,
      CategoryTheory.Functor.map_id]
    rfl

/-- Two copies of vector spaces are an object of `Fus` in every presentation. -/
theorem exists_obj_prod : ∃ x : ((fusGamma P).obj (1 : ℕ)).Obj,
    objMap ((fusGamma.ι P).app (1 : ℕ)) x = P.obj (CommModules.commAlg ℂ (ℂ × ℂ)) :=
  exists_obj_of_isFusionCat P isFusionCat_prod.1

/-- **Non-example**: no object of `Fus` is the zero category. -/
theorem not_isEquivalentObj_obj_zero (x : ((fusGamma P).obj (1 : ℕ)).Obj) :
    ¬ IsEquivalentObj (A.obj (1 : ℕ)) (P.obj (FinTensorCat.zero ℂ))
      (objMap ((fusGamma.ι P).app (1 : ℕ)) x) := fun h => by
  obtain ⟨Φ, -, hΦ, e⟩ := exists_fusionCat_of_obj P x
  exact not_isEquivalentObj_zero P hΦ
    (isEquivalentObj_trans_of_isCompleteNFoldSegal P.complete e (isEquivalentObj_symm h))

/-- In every presentation vector spaces are an object of `Fus`. -/
theorem exists_obj_vect : ∃ x : ((fusGamma P).obj (1 : ℕ)).Obj,
    IsEquivalentObj (A.obj (1 : ℕ)) (P.obj (FinTensorCat.vect ℂ))
      (objMap ((fusGamma.ι P).app (1 : ℕ)) x) := by
  obtain ⟨x, hx⟩ := exists_obj_of_isFusionCat P isFusionCat_vect
  exact ⟨x, hx ▸ IsEquivalentObj.refl _ _⟩

/-- If `Fus` has duals it is, by the identity, contained fully in its fully dualizable part. -/
noncomputable def selfEmbedding (h : IsFullyDualizableCategory (fusGamma P)) :
    FusEmbedding (fusGamma P) where
  tc := A
  pres := P
  part := fusGamma P
  partι := 𝟙 _
  isPart := (isFullyDualizablePart_id_iff _).2 h
  embedding :=
    { model := fusGamma P
      model_complete := h.1
      toBase := 𝟙 _
      toBase_weakEquivalence := fun m k => isWeakEquivalence_id (((fusGamma P).obj m).obj k)
      incl := 𝟙 _
      fullyFaithful := fun x y => by
        rw [NatTrans.id_app, homSpaceMap_id]
        exact isDwyerKanEquivalence_id_hom _ }

/-- In the embedding of `Fus` into itself vector spaces have a value, and the value is again
vector spaces. -/
theorem exists_isObjValue_vect (h : IsFullyDualizableCategory (fusGamma P)) :
    ∃ x, (selfEmbedding P h).IsObjValue (FinTensorCat.vect ℂ) x ∧
      IsEquivalentObj (A.obj (1 : ℕ)) (P.obj (FinTensorCat.vect ℂ))
        (objMap ((fusGamma.ι P).app (1 : ℕ)) x) := by
  obtain ⟨x, hx⟩ := exists_obj_vect P
  exact ⟨x, ⟨x, isEquivalentObj_symm hx, IsEquivalentObj.refl _ x⟩, hx⟩

end Presentation

section Embedding

variable {B D : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3} (F : FullEmbedding B D)

/-- The model of an embedded 3-category is symmetric monoidal. -/
theorem isSymmetricMonoidal_model : IsSymmetricMonoidal F.model :=
  F.model_complete.1

/-- The model has the same classes of objects as the embedded 3-category. -/
theorem bijective_mapπ₀_toBase (m : SegalGamma) :
    Function.Bijective (SSet.mapπ₀ ((F.toBase.app m).app (op (zeroIndex 3)))) :=
  (F.toBase_weakEquivalence m _).bijective_mapπ₀

/-- Fullness: a 1-morphism between images comes from one between the objects. -/
theorem nonempty_hom_of_nonempty_hom (x y : (F.model.obj (1 : ℕ)).Obj)
    (h : Nonempty ((D.obj (1 : ℕ)).homSpace (objMap (F.incl.app (1 : ℕ)) x)
      (objMap (F.incl.app (1 : ℕ)) y)).Obj) :
    Nonempty ((F.model.obj (1 : ℕ)).homSpace x y).Obj :=
  h.elim fun g => ⟨((F.fullyFaithful x y).1 g).choose⟩

/-- Fully faithful: between two objects the map is a bijection on the classes of 1-morphisms,
between two of those on the classes of 2-morphisms, and between two of those on the classes of
3-morphisms, so parallel morphisms of any dimension with equivalent images are equivalent. -/
theorem bijective_hom_classes (hD : IsCompleteNFoldSegal (D.obj (1 : ℕ)))
    (x y : (F.model.obj (1 : ℕ)).Obj) :
    Function.Bijective (Quot.map (objMap (homSpaceMap (F.incl.app (1 : ℕ)) x y)) fun _ _ h =>
        IsEquivalentObj.map (homSpaceMap (F.incl.app (1 : ℕ)) x y) h) ∧
      ∀ f g : ((F.model.obj (1 : ℕ)).homSpace x y).Obj,
        Function.Bijective (Quot.map (objMap (homSpaceMap (homSpaceMap (F.incl.app (1 : ℕ)) x y) f g))
          fun _ _ h =>
            IsEquivalentObj.map (homSpaceMap (homSpaceMap (F.incl.app (1 : ℕ)) x y) f g) h) ∧
        ∀ u v : (((F.model.obj (1 : ℕ)).homSpace x y).homSpace f g).Obj,
          Function.Bijective (SSet.mapπ₀
            ((homSpaceMap (homSpaceMap (homSpaceMap (F.incl.app (1 : ℕ)) x y) f g) u v).app
              (op (zeroIndex 0)))) := by
  have hM := isCompleteNFoldSegal_homSpace (F.model_complete.2 (1 : ℕ)) x y
  have hN := isCompleteNFoldSegal_homSpace hD (objMap (F.incl.app (1 : ℕ)) x)
    (objMap (F.incl.app (1 : ℕ)) y)
  have hom : ∀ {n : ℕ} {X Y : NUpleSimplicialSpace.{w} (n + 1)} {φ : X ⟶ Y},
      IsDwyerKanEquivalence φ → ∀ a b, IsDwyerKanEquivalence (homSpaceMap φ a b) :=
    fun h a b => h.2 a b
  refine ⟨(F.fullyFaithful x y).bijective_quot_map hM.1 hN.1, fun f g => ?_⟩
  have h2 := hom (n := 1) (F.fullyFaithful x y) f g
  exact ⟨h2.bijective_quot_map (isCompleteNFoldSegal_homSpace hM f g).1
    (isCompleteNFoldSegal_homSpace hN _ _).1, fun u v => (hom (n := 0) h2 u v).bijective_mapπ₀⟩

/-- A symmetric monoidal 3-category is a full sub-3-category of itself. -/
noncomputable def idEmbedding (h : IsSymmetricMonoidalComplete B) : FullEmbedding B B where
  model := B
  model_complete := h
  toBase := 𝟙 _
  toBase_weakEquivalence m k := isWeakEquivalence_id ((B.obj m).obj k)
  incl := 𝟙 _
  fullyFaithful x y := by
    rw [NatTrans.id_app, homSpaceMap_id]
    exact isDwyerKanEquivalence_id_hom _

/-- A part makes its ambient 3-category symmetric monoidal and complete, and has duals. -/
theorem isSymmetricMonoidalComplete_and_hasDuals (Q : FdPart D) :
    IsSymmetricMonoidalComplete D ∧ IsFullyDualizableCategory Q.part :=
  ⟨Q.isPart.1, Q.isPart.2.1.2⟩

/-- The natural numbers have a fully dualizable part, and in every one of them each object is
zero: the part is proper. -/
theorem fdPart_nat :
    Nonempty (FdPart ((gammaConst 3).obj (AddCommMonCat.of ℕ))) ∧
      ∀ (Q : FdPart ((gammaConst 3).obj (AddCommMonCat.of ℕ))) (x : (Q.part.obj (1 : ℕ)).Obj),
        gammaConst.toElement (((Q.partι.app (1 : ℕ)).app (op (zeroIndex 3))).app (op ⦋0⦌) x) = 0 :=
  ⟨⟨⟨_, _, isFullyDualizablePart_gammaConst_zero_nat⟩⟩, fun Q x =>
    isAddUnit_iff_eq_zero.1 (Q.isPart.2.1.isAddUnit_toElement x)⟩

/-- The integers are their own fully dualizable part: every object is in it. -/
theorem exists_fdPart_int : ∃ Q : FdPart ((gammaConst 3).obj (AddCommMonCat.of ℤ)),
    ∀ y, ∃ x : (Q.part.obj (1 : ℕ)).Obj,
      ((Q.partι.app (1 : ℕ)).app (op (zeroIndex 3))).app (op ⦋0⦌) x = y :=
  ⟨⟨_, _, isFullyDualizablePart_id_gammaConst_int⟩, fun y => ⟨y, rfl⟩⟩

/-- The objects of a part are exactly the invertible elements: of any commutative monoid, with only
identity morphisms, there is a part, and in every part the objects go onto the elements with an
inverse, which are its 3-dualizable objects. -/
theorem fdPart_monoid (M : Type w) [AddCommMonoid M] :
    Nonempty (FdPart ((gammaConst 3).obj (AddCommMonCat.of M))) ∧
      ∀ (Q : FdPart ((gammaConst 3).obj (AddCommMonCat.of M))) (y : M),
        (∃ x : (Q.part.obj (1 : ℕ)).Obj,
          gammaConst.toElement (((Q.partι.app (1 : ℕ)).app (op (zeroIndex 3))).app (op ⦋0⦌) x) =
            y) ↔ IsAddUnit y := by
  refine ⟨⟨⟨_, _, isFullyDualizablePart_gammaConst_map_coeHom M⟩⟩, fun Q y => ⟨?_, fun hy => ?_⟩⟩
  · rintro ⟨x, rfl⟩
    exact Q.isPart.2.1.isAddUnit_toElement x
  · obtain ⟨κ, hκ⟩ := Q.isPart.2.2 _ _ (isFullyDualizablePart_gammaConst_map_coeHom M).2.1
    exact ⟨((κ.app (1 : ℕ)).app (op (zeroIndex 3))).app (op ⦋0⦌)
      (gammaConst.ofElement 3 (op (zeroIndex 3)) hy.addUnit),
      congrArg (fun F : (gammaConst 3).obj (AddCommMonCat.of (AddUnits M)) ⟶ _ =>
        gammaConst.toElement (((F.app (1 : ℕ)).app (op (zeroIndex 3))).app (op ⦋0⦌)
          (gammaConst.ofElement 3 (op (zeroIndex 3)) hy.addUnit))) hκ⟩

/-- The objects of a part are 3-dualizable, and each object of a fully dualizable
sub-3-category is an object of every part. -/
theorem exists_obj_fdPart_iff {D : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3} (Q : FdPart D)
    (x : (D.obj (1 : ℕ)).Obj) :
    ((∃ d : (Q.part.obj (1 : ℕ)).Obj, objMap (Q.partι.app (1 : ℕ)) d = x) →
        IsKDualizableObject 3 D x) ∧
      ((∃ d : (Q.part.obj (1 : ℕ)).Obj, objMap (Q.partι.app (1 : ℕ)) d = x) ↔
        ∃ (D' : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3) (ι' : D' ⟶ D)
          (d' : (D'.obj (1 : ℕ)).Obj), IsFullyDualizablePart.IsSubcategory ι' ∧
            objMap (ι'.app (1 : ℕ)) d' = x) :=
  ⟨fun ⟨d, h⟩ => h ▸ Q.isPart.2.1.isKDualizableObject d, Q.isPart.exists_obj_iff x⟩

/-- A 3-category with an embedding of `Fus` is symmetric monoidal and complete. -/
theorem isSymmetricMonoidalComplete_of_fusEmbedding {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (E : FusEmbedding C) : IsSymmetricMonoidalComplete C :=
  (isSymmetricMonoidalComplete_and_hasDuals E.toFdPart).1

/-- The fully dualizable part is unique up to an isomorphism over the 3-category. -/
theorem exists_iso_fdPart {D : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3} (Q Q' : FdPart D) :
    ∃ e : Q.part ≅ Q'.part, e.hom ≫ Q'.partι = Q.partι :=
  Q.isPart.exists_iso Q'.isPart

/-- The part asks for adjoints of 1-morphisms. The 3-category with one object, the natural numbers
as 1-morphisms and only identities above has duals for its object and adjoints for its 2-morphisms,
and still its part is proper: it has a part, and every part has only the identity 1-morphism, the
zero simplices. -/
theorem fdPart_oneMorphisms :
    (AdmitsAdjoints 1 ((delooping (cells 1 (by decide))).obj (1 : ℕ)) ∧
      AdmitsAdjoints 2 ((cells 1 (by decide)).obj (1 : ℕ))) ∧
    (∃ c, c ≠ zeroCell (h := (by decide : 1 ≤ 3)) (1 : ℕ)
      (op ((cellIndexFunctor 1 3).obj (⦋1⦌, ⦋0⦌))) (op ⦋0⦌)) ∧
    Nonempty (FdPart (cells 1 (by decide))) ∧
    ∀ (Q : FdPart (cells 1 (by decide))) (m : SegalGamma)
      (K : (Fin 3 → SimplexCategory)ᵒᵖ) (Δ : SimplexCategoryᵒᵖ) (s),
      ((Q.partι.app m).app K).app Δ s = zeroCell m K Δ :=
  ⟨⟨FurtherTheory.FdPartExamples.admitsAdjoints_delooping_cells one_pos _,
      FurtherTheory.FdPartExamples.admitsAdjoints_two_cells_one _⟩,
    FurtherTheory.FdPartExamples.exists_ne_zeroCell one_pos _,
    ⟨⟨_, _, FurtherTheory.FdPartExamples.isFullyDualizablePart_zero one_pos (by decide) _⟩⟩,
    fun Q m K Δ s => congrArg (fun T => ((T.app m).app K).app Δ s)
      (FurtherTheory.FdPartExamples.eq_zeroTrans_of_admitsAdjoints one_pos _
        (Q.isPart.2.1.2.2.2 1 one_pos (by decide)) Q.partι)⟩

/-- The part asks for adjoints of 2-morphisms. The 3-category with one object, one 1-morphism, the
natural numbers as 2-morphisms and only identities above has duals for its object and adjoints for
its 1-morphism, and still every part of it has only the identity 2-morphism. -/
theorem fdPart_twoMorphisms :
    (AdmitsAdjoints 1 ((delooping (cells 2 (by decide))).obj (1 : ℕ)) ∧
      AdmitsAdjoints 1 ((cells 2 (by decide)).obj (1 : ℕ))) ∧
    (∃ c, c ≠ zeroCell (h := (by decide : 2 ≤ 3)) (1 : ℕ)
      (op ((cellIndexFunctor 2 3).obj (⦋1⦌, ⦋0⦌))) (op ⦋0⦌)) ∧
    Nonempty (FdPart (cells 2 (by decide))) ∧
    ∀ (Q : FdPart (cells 2 (by decide))) (m : SegalGamma)
      (K : (Fin 3 → SimplexCategory)ᵒᵖ) (Δ : SimplexCategoryᵒᵖ) (s),
      ((Q.partι.app m).app K).app Δ s = zeroCell m K Δ :=
  ⟨⟨FurtherTheory.FdPartExamples.admitsAdjoints_delooping_cells two_pos _,
      FurtherTheory.FdPartExamples.admitsAdjoints_one_cells one_lt_two _⟩,
    FurtherTheory.FdPartExamples.exists_ne_zeroCell two_pos _,
    ⟨⟨_, _, FurtherTheory.FdPartExamples.isFullyDualizablePart_zero two_pos (by decide) _⟩⟩,
    fun Q m K Δ s => congrArg (fun T => ((T.app m).app K).app Δ s)
      (FurtherTheory.FdPartExamples.eq_zeroTrans_of_admitsAdjoints two_pos _
        (Q.isPart.2.1.2.2.2 2 two_pos (by decide)) Q.partι)⟩

/-- The part asks nothing of 3-morphisms: with one cell in each dimension below 3 and the natural
numbers as 3-morphisms, some 3-morphism has no adjoint and still every part has all the
simplices. -/
theorem fdPart_threeMorphisms :
    ¬ AdmitsAdjoints 3 ((cells 3 le_rfl).obj (1 : ℕ)) ∧
    Nonempty (FdPart (cells 3 le_rfl)) ∧
    ∀ (Q : FdPart (cells 3 le_rfl)) (m : SegalGamma)
      (K : (Fin 3 → SimplexCategory)ᵒᵖ) (Δ : SimplexCategoryᵒᵖ) (y),
      ∃ s, ((Q.partι.app m).app K).app Δ s = y := by
  have hd := FurtherTheory.FdPartExamples.isFullyDualizableCategory_cells_three
  refine ⟨fun hA => ?_, ⟨⟨_, 𝟙 _, (isFullyDualizablePart_id_iff _).2 hd⟩⟩, fun Q m K Δ y => ?_⟩
  · obtain ⟨c, hc⟩ := FurtherTheory.FdPartExamples.exists_ne_zeroCell three_pos (le_refl 3)
    obtain ⟨r, hr⟩ := (hA c).2
    exact hc (FurtherTheory.FdPartExamples.eq_zero_of_isAdjointPair three_pos le_rfl hr)
  · obtain ⟨κ, hκ⟩ := Q.isPart.2.2 _ (𝟙 _) (IsFullyDualizablePart.isSubcategory_id hd)
    exact ⟨((κ.app m).app K).app Δ y, congrArg (fun T => ((T.app m).app K).app Δ y) hκ⟩

/-- The part keeps morphisms that have adjoints and no inverse. In the 3-category with one object,
a unit and a zero in every dimension, every 1-morphism and every 2-morphism has adjoints, so it is
its own part: every part has all the simplices, among them the zero 1-morphism and the zero
2-morphism, no composite with which is an identity. -/
theorem fdPart_adjoints_not_inverses :
    Nonempty (FdPart (FurtherTheory.AbsorbingCells.gamma 3 (WithTop PUnit.{1}))) ∧
    (∀ (Q : FdPart (FurtherTheory.AbsorbingCells.gamma 3 (WithTop PUnit.{1}))) (m : SegalGamma)
      (K : (Fin 3 → SimplexCategory)ᵒᵖ) (Δ : SimplexCategoryᵒᵖ) (y),
      ∃ s, ((Q.partι.app m).app K).app Δ s = y) ∧
    ∀ j : ℕ, j = 1 ∨ j = 2 → ∃ f,
      ((∃ l, AdmitsAdjoints.IsAdjointPair
          (((FurtherTheory.AbsorbingCells.gamma 3 (WithTop PUnit.{1})).obj (1 : ℕ)).cells j) l f) ∧
        ∃ r, AdmitsAdjoints.IsAdjointPair
          (((FurtherTheory.AbsorbingCells.gamma 3 (WithTop PUnit.{1})).obj (1 : ℕ)).cells j) f r) ∧
      ∀ (t : (((((FurtherTheory.AbsorbingCells.gamma 3 (WithTop PUnit.{1})).obj (1 : ℕ)).cells
          j) _⦋2⦌) _⦋0⦌) _⦋0⦌) (x),
        ((((((FurtherTheory.AbsorbingCells.gamma 3 (WithTop PUnit.{1})).obj (1 : ℕ)).cells j).δ
          2).app (op ⦋0⦌)).app (op ⦋0⦌)) t = f →
        ((((((FurtherTheory.AbsorbingCells.gamma 3 (WithTop PUnit.{1})).obj (1 : ℕ)).cells j).δ
          1).app (op ⦋0⦌)).app (op ⦋0⦌)) t ≠ degenerateSimplex
            (((FurtherTheory.AbsorbingCells.gamma 3 (WithTop PUnit.{1})).obj (1 : ℕ)).cells j)
            1 x := by
  have hM : ∀ x : WithTop PUnit.{1}, x + x = x := fun x => by cases x <;> rfl
  have hd := FurtherTheory.AbsorbingCells.isFullyDualizableCategory_gamma hM
  refine ⟨⟨⟨_, 𝟙 _, (isFullyDualizablePart_id_iff _).2 hd⟩⟩, fun Q m K Δ y => ?_,
    FurtherTheory.AbsorbingCells.exists_adjoints_no_inverse hM (a := ⊤) (by simp)⟩
  obtain ⟨κ, hκ⟩ := Q.isPart.2.2 _ (𝟙 _) (IsFullyDualizablePart.isSubcategory_id hd)
  exact ⟨((κ.app m).app K).app Δ y, congrArg (fun T => ((T.app m).app K).app Δ y) hκ⟩

/-- A functor from a 3-category with duals factors in one way only through every part when it
includes a sub-3-category, when it factors through some fully dualizable sub-3-category, and when
the target has duals, the part then being all of the target. -/
theorem fdPart_factor {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3} (Q : FdPart C)
    {D : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3} (hD : IsFullyDualizableCategory D) (T : D ⟶ C) :
    ((∀ m K, CobordismLurie.IsPathComponentInclusion ((T.app m).app K)) →
      ∃! κ, κ ≫ Q.partι = T) ∧
    (∀ (S : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3) (ι : S ⟶ C),
      IsFullyDualizablePart.IsSubcategory ι → ∀ t, t ≫ ι = T → ∃! κ, κ ≫ Q.partι = T) ∧
    (IsFullyDualizableCategory C → IsIso Q.partι ∧ ∃! κ, κ ≫ Q.partι = T) := by
  have := Q.isPart.2.1.mono
  have uniq : ∀ κ, κ ≫ Q.partι = T → ∃! κ, κ ≫ Q.partι = T := fun κ hκ =>
    ⟨κ, hκ, fun κ' hκ' => (cancel_mono Q.partι).1 (hκ'.trans hκ.symm)⟩
  refine ⟨fun hT => ?_, fun S ι hι t ht => ?_, fun hC => ?_⟩
  · obtain ⟨κ, hκ⟩ := Q.isPart.2.2 D T ⟨hT, hD⟩
    exact uniq κ hκ
  · obtain ⟨κ, hκ⟩ := Q.isPart.2.2 S ι hι
    exact uniq (t ≫ κ) (by rw [Category.assoc, hκ, ht])
  · have := Q.isPart.isIso_of_hasDuals hC
    exact ⟨this, uniq (T ≫ inv Q.partι)
      (by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id])⟩

/-- Every functor, injective or not, from a 3-category with duals into the examples with natural
numbers as 1- or as 2-morphisms factors in one way only through every part. -/
theorem fdPart_factor_cells {j : ℕ} (hj : 0 < j) (hj' : j < 3) (h : j ≤ 3) (Q : FdPart (cells j h))
    {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hD : IsFullyDualizableCategory D)
    (T : D ⟶ cells j h) : ∃! κ, κ ≫ Q.partι = T := by
  obtain ⟨t, ht, -⟩ := FurtherTheory.FdPartExamples.existsUnique_comp_zeroCells hj hj' h hD T
  exact (fdPart_factor Q hD T).2.1 _ _
    (FurtherTheory.FdPartExamples.isFullyDualizablePart_zero hj hj' h).2.1 t ht

/-- An injective homomorphism of commutative monoids, with only identity morphisms, makes the one a
full sub-3-category of the other. -/
theorem nonempty_fullEmbedding_gammaConst {M N : Type} [AddCommMonoid M] [AddCommMonoid N]
    (φ : M →+ N) (hφ : Function.Injective φ) : Nonempty (FullEmbedding
      ((gammaConst 3).obj (AddCommMonCat.of M)) ((gammaConst 3).obj (AddCommMonCat.of N))) := by
  refine ⟨{ model := _
            model_complete := isSymmetricMonoidalComplete_gammaConst 3 M
            toBase := 𝟙 _
            toBase_weakEquivalence := fun m k => isWeakEquivalence_id _
            incl := (gammaConst 3).map (AddCommMonCat.ofHom φ)
            fullyFaithful := fun x y => ?_ }⟩
  refine isDwyerKanEquivalence_of_forall_isWeakEquivalence _
    (kanComplex_homSpace_obj (fun _ => discrete_kanComplex _) _ _)
    (kanComplex_homSpace_obj (fun _ => discrete_kanComplex _) _ _) fun K => ?_
  dsimp only [homSpaceMap, hoPullbackFunctor.map]
  refine (isWeakEquivalence_hoPullback_map_discrete_iff (A := Fin 1 → M)
    (A' := Fin 1 → N)
    ((hasConstantPaths_discrete _).tensor (hasConstantPaths_discrete _))
    ((hasConstantPaths_discrete _).tensor (hasConstantPaths_discrete _))
    (fun u β => φ (u β)) _ _ _).2 ⟨fun a b h => Subtype.ext (funext fun β =>
      hφ (congrFun (congrArg Subtype.val h) β)), fun s => ?_⟩
  have h1 : s.val = fun β => φ (x β) := congrArg Prod.fst s.2
  have h2 : s.val = fun β => φ (y β) := congrArg Prod.snd s.2
  exact ⟨⟨x, Prod.ext rfl (funext fun β => hφ (congrFun (h1.symm.trans h2) β))⟩,
    Subtype.ext h1.symm⟩

/-- The even integers are a full sub-3-category of the integers, and so is the point, through
zero. -/
theorem nonempty_fullEmbedding_int :
    Nonempty (FullEmbedding ((gammaConst 3).obj (AddCommMonCat.of (AddSubgroup.zmultiples (2 : ℤ))))
        ((gammaConst 3).obj (AddCommMonCat.of ℤ))) ∧
      Nonempty (FullEmbedding ((gammaConst 3).obj (AddCommMonCat.of PUnit.{1}))
        ((gammaConst 3).obj (AddCommMonCat.of ℤ))) :=
  ⟨nonempty_fullEmbedding_gammaConst (AddSubgroup.zmultiples (2 : ℤ)).subtype
      Subtype.val_injective,
    nonempty_fullEmbedding_gammaConst 0 fun _ _ _ => rfl⟩

/-- **Non-example**: the integers, with only identity morphisms, are not a full sub-3-category of
the point: two different integers have no arrow between them and their images have one. -/
theorem isEmpty_fullEmbedding_int_point : IsEmpty (FullEmbedding
    ((gammaConst 3).obj (AddCommMonCat.of ℤ))
    ((gammaConst 3).obj (AddCommMonCat.of PUnit.{1}))) := by
  refine ⟨fun G => ?_⟩
  have key : ∀ a : ℤ, ∃ y : (G.model.obj (1 : ℕ)).Obj,
      objMap (G.toBase.app (1 : ℕ)) y = gammaConst.ofElement 3 (op (zeroIndex 3)) a := fun a => by
    obtain ⟨c, hc⟩ := (bijective_mapπ₀_toBase G (1 : ℕ)).2
      (SSet.π₀.mk (gammaConst.ofElement 3 (op (zeroIndex 3)) a))
    induction c with
    | _ y => exact ⟨y, congrArg (π₀DiscreteEquiv (Fin 1 → ℤ)) hc⟩
  obtain ⟨y₀, h₀⟩ := key 0
  obtain ⟨y₁, h₁⟩ := key 1
  obtain ⟨u, -⟩ := IsEquivalentObj.refl (((gammaConst 3).obj (AddCommMonCat.of PUnit.{1})).obj
    (1 : ℕ)) (objMap (G.incl.app (1 : ℕ)) y₀)
  obtain ⟨u, -⟩ := Quot.exists_rep u
  have hy : objMap (G.incl.app (1 : ℕ)) y₀ = objMap (G.incl.app (1 : ℕ)) y₁ :=
    funext fun _ => Subsingleton.elim (α := PUnit.{1}) _ _
  obtain ⟨v⟩ := nonempty_hom_of_nonempty_hom G y₀ y₁ (hy ▸ ⟨u⟩)
  have e : objMap (G.toBase.app (1 : ℕ)) y₀ = objMap (G.toBase.app (1 : ℕ)) y₁ :=
    eq_of_homSpace_const_discrete (S := Fin 1 → ℤ)
      (objMap (homSpaceMap (G.toBase.app (1 : ℕ)) y₀ y₁) v)
  rw [h₀, h₁] at e
  exact zero_ne_one (α := ℤ) (congrFun e 0)

/-- **Non-example**: the integers are no full sub-3-category of their zero part, though they are
one of themselves: an embedding into a part is not one into the ambient 3-category. -/
theorem isEmpty_fullEmbeddingInto_zero :
    IsEmpty (FullEmbeddingInto
      ((gammaConst.{0} 3).map (AddCommMonCat.ofHom (0 : PUnit.{1} →+ ℤ)))
      ((gammaConst.{0} 3).obj (AddCommMonCat.of ℤ))) :=
  isEmpty_fullEmbedding_int_point

/-- **Non-example**: the constant functor at two points is no symmetric monoidal 3-category, over
`⟨0⟩` it has two objects, and so is a full sub-3-category of none. -/
theorem isEmpty_fullEmbedding_bool (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) :
    IsEmpty (FullEmbedding
      ((Functor.const _).obj ((Functor.const _).obj (discrete.obj Bool))) D) := by
  refine ⟨fun G => ?_⟩
  have h0 : ∀ a b : (G.model.obj (0 : ℕ)).Obj, SSet.π₀.mk a = SSet.π₀.mk b := fun a b => by
    refine (G.model_complete.1.2 0 (op (zeroIndex 3))).bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    exact congrArg SSet.π₀.mk (SSet.yonedaEquiv.symm.injective (Pi.hom_ext _ _ fun β => β.elim0))
  obtain ⟨c, hc⟩ := (bijective_mapπ₀_toBase G (0 : ℕ)).2
    (SSet.π₀.mk (X := discrete.obj Bool) true)
  obtain ⟨c', hc'⟩ := (bijective_mapπ₀_toBase G (0 : ℕ)).2
    (SSet.π₀.mk (X := discrete.obj Bool) false)
  induction c with | _ a
  induction c' with | _ b
  rw [h0 a b] at hc
  exact Bool.noConfusion ((π₀DiscreteEquiv Bool).apply_eq_iff_eq.2 (hc.symm.trans hc'))

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- Only labels equivalent to fusion categories have values, and values are closed under
equivalence in `C`. -/
theorem exists_fusionCat_of_isObjValue {Φ : FinTensorCat.{0, 0, 1} ℂ} {x x' : (C.obj (1 : ℕ)).Obj}
    (h : E.IsObjValue Φ x) (e : IsEquivalentObj (C.obj (1 : ℕ)) x x') :
    E.IsObjValue Φ x' ∧ ∃ Ψ : FinTensorCat.{0, 0, 1} ℂ, IsSemisimple Ψ.carrier ∧
      ¬ IsZero (𝟙_ Ψ.carrier) ∧
        IsEquivalentObj (E.tc.obj (1 : ℕ)) (E.pres.obj Ψ) (E.pres.obj Φ) := by
  obtain ⟨y, hy, hx⟩ := h
  refine ⟨⟨y, hy, isEquivalentObj_trans_of_isCompleteNFoldSegal (E.isPart.1.2 _) hx e⟩, ?_⟩
  obtain ⟨Ψ, h₁, h₂, h₃⟩ :=
    exists_fusionCat_of_obj E.pres (objMap (E.toFus.app (1 : ℕ)) y)
  exact ⟨Ψ, h₁, h₂, isEquivalentObj_trans_of_isCompleteNFoldSegal E.pres.complete h₃ hy⟩

/-- Only labels equivalent to semisimple bimodule categories between fusion categories have
values, and values are closed under equivalence in `C`. -/
theorem exists_bimodule_of_isArrowValue {Φ Ψ : FinTensorCat.{0, 0, 1} ℂ}
    {M : FinBimodCat ℂ Φ Ψ} {f f' : ((C.obj (1 : ℕ)).curry _⦋1⦌).Obj} (h : E.IsArrowValue M f)
    (e : IsEquivalentObj ((C.obj (1 : ℕ)).curry _⦋1⦌) f f') :
    E.IsArrowValue M f' ∧ ∃ (Φ' Ψ' : FinTensorCat.{0, 0, 1} ℂ) (M' : FinBimodCat ℂ Φ' Ψ'),
      IsSemisimple M'.carrier ∧ IsEquivalentObj ((E.tc.obj (1 : ℕ)).curry _⦋1⦌)
        (objMap (homSpaceArrow _ (E.pres.obj Φ') (E.pres.obj Ψ')) (E.pres.one M'))
        (objMap (homSpaceArrow _ (E.pres.obj Φ) (E.pres.obj Ψ)) (E.pres.one M)) := by
  obtain ⟨a, ha, hf⟩ := h
  refine ⟨⟨a, ha, isEquivalentObj_trans_of_isCompleteNFoldSegal
    (isCompleteNFoldSegal_arrows (E.isPart.1.2 _)) hf e⟩, ?_⟩
  obtain ⟨Φ', Ψ', M', -, -, h₁, h₂⟩ :=
    exists_bimodule_of_arrow E.pres (objMap ((curryMap (E.toFus.app (1 : ℕ))).app (op ⦋1⦌)) a)
  exact ⟨Φ', Ψ', M', h₁, isEquivalentObj_trans_of_isCompleteNFoldSegal
    (isCompleteNFoldSegal_arrows E.pres.complete) h₂ ha⟩

/-- In every embedding every fusion category has a value, and the identity arrow of that value
is the value of its regular bimodule category. -/
theorem exists_isObjValue_and_isArrowValue_regular {Φ : FinTensorCat.{0, 0, 1} ℂ}
    (hΦ : IsFusionCat Φ) : ∃ x : (C.obj (1 : ℕ)).Obj,
      E.IsObjValue Φ x ∧ E.IsArrowValue (FinBimodCat.regular Φ) ((C.obj (1 : ℕ)).idArrow x) := by
  obtain ⟨z, hz⟩ := exists_obj_of_isFusionCat E.pres hΦ
  obtain ⟨c, hc⟩ := (bijective_mapπ₀_toBase E.embedding (1 : ℕ)).2 (SSet.π₀.mk z)
  induction c with
  | _ y =>
    have hy : SSet.π₀.mk (objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) y) =
        SSet.π₀.mk (E.pres.obj Φ) :=
      (congrArg (SSet.mapπ₀ (((fusGamma.ι E.pres).app (1 : ℕ)).app (op (zeroIndex 3)))) hc).trans
        (congrArg SSet.π₀.mk hz)
    refine ⟨objMap ((E.incl ≫ E.partι).app (1 : ℕ)) y, ⟨y, ?_, IsEquivalentObj.refl _ _⟩,
      ⟨((E.model.obj (1 : ℕ)).map (toZero ((consFunctor 2).obj (⦋1⦌, zeroIndex 2))).op).app
        (op ⦋0⦌) y, ?_, ?_⟩⟩
    · exact (isEquivalentObj_iff_of_isCompleteNFoldSegal E.pres.complete _ _).2 hy
    · refine isEquivalentObj_trans_of_isCompleteNFoldSegal
        (isCompleteNFoldSegal_arrows E.pres.complete) (y := ((E.tc.obj (1 : ℕ)).map
          (toZero ((consFunctor 2).obj (⦋1⦌, zeroIndex 2))).op).app (op ⦋0⦌) (E.pres.obj Φ)) ?_ ?_
      · have hn := congrArg (fun t => t.app (op ⦋0⦌) y)
          (((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)).naturality
            (toZero ((consFunctor 2).obj (⦋1⦌, zeroIndex 2))).op)
        exact Eq.mpr (congrArg (fun t => IsEquivalentObj ((E.tc.obj (1 : ℕ)).curry _⦋1⦌) t _) hn)
          (isEquivalentObj_degenerate E.pres.complete hy _)
      · rw [map_toZero_eq_idArrow, ← objMap_homSpaceArrow_idHom]
        exact IsEquivalentObj.map _ (isEquivalentObj_symm (E.pres.one_regular _))
    · rw [← map_toZero_eq_idArrow]
      have hn := congrArg (fun t => t.app (op ⦋0⦌) y)
        (((E.incl ≫ E.partι).app (1 : ℕ)).naturality
          (toZero ((consFunctor 2).obj (⦋1⦌, zeroIndex 2))).op)
      exact Eq.mpr (congrArg (fun t => IsEquivalentObj ((C.obj (1 : ℕ)).curry _⦋1⦌) t _) hn)
        (IsEquivalentObj.refl _ _)

/-- **Non-example**: the zero category has no value in any embedding. -/
theorem not_isObjValue_zero (x : (C.obj (1 : ℕ)).Obj) :
    ¬ E.IsObjValue (FinTensorCat.zero ℂ) x := fun h => by
  obtain ⟨-, Ψ, -, hΨ, e⟩ := exists_fusionCat_of_isObjValue E h (IsEquivalentObj.refl _ x)
  exact not_isEquivalentObj_zero E.pres hΨ e

end Embedding

/-- Vector spaces as a bimodule category over themselves are their regular module. -/
theorem isRegularModule_regular_vect :
    IsRegularModule (FinBimodCat.regular (FinTensorCat.vect ℂ)) :=
  ⟨𝟭 _, (BimoduleFunctor.id ℂ (FinTensorCat.vect ℂ).carrier (FinTensorCat.vect ℂ).carrier
      (FinBimodCat.regular (FinTensorCat.vect ℂ)).carrier).rightLinear, inferInstanceAs (𝟭 _ : FGModuleCat.{0} ℂ ⥤ FGModuleCat.{0} ℂ).IsEquivalence,
    isRightExactLinear_id⟩

/-- A regular module of a fusion category is not the zero category. -/
theorem exists_not_isZero_of_isRegularModule {Φ : FinTensorCat.{0, 0, 1} ℂ}
    (hΦ : IsFusionCat Φ) {M : FinBimodCat ℂ (FinTensorCat.vect ℂ) Φ} (h : IsRegularModule M) :
    ∃ m : M.carrier, ¬ IsZero m := by
  obtain ⟨e, _, he, -⟩ := h
  refine ⟨e.inv.obj (𝟙_ Φ.carrier), fun hz => hΦ.2 ?_⟩
  exact IsZero.of_iso (e.map_isZero hz) (e.asEquivalence.counitIso.app (𝟙_ Φ.carrier)).symm

/-- In the set `{true, false}` the object `false` is not the image of the label `true`. -/
theorem not_isImageAlong_bool :
    ¬ IsImageAlong (𝟙 (NUpleSimplicialSpace.const.{0} 2 (discrete.obj Bool))) (𝟙 _)
      (true : Bool) (false : Bool) := fun ⟨_, h₁, h₂⟩ =>
  absurd ((eq_of_isEquivalentObj_const_discrete h₁).symm.trans
    (eq_of_isEquivalentObj_const_discrete h₂)) (show ¬ (true : Bool) = false by decide)

/-- Labels and images are taken up to equivalence. In a space with two equivalent objects, along the
constant map at the first, the second is the image of itself as a label, though the constant map
sends nothing to it. -/
theorem isImageAlong_of_isEquivalentObj : ∃ (X : NUpleSimplicialSpace.{0} 2) (c : X ⟶ X)
    (x : X.Obj), IsImageAlong c c x x ∧ ∀ y, objMap c y ≠ x := by
  have := kanComplex_nerve_codiscrete Bool
  let X := NUpleSimplicialSpace.const.{0} 2 (nerve (Codiscrete Bool))
  let t (b : Bool) : X.Obj := nerveEquiv.symm (Codiscrete.mk b)
  let c : X ⟶ X := (Functor.const _).map (nerveMap (Codiscrete.functorOfFun fun _ => true))
  have hX : IsCompleteNFoldSegal X := isCompleteNFoldSegal_const_of_kanComplex 2 _
  have h (y z : X.Obj) : IsEquivalentObj X y z :=
    (isEquivalentObj_iff_of_isCompleteNFoldSegal hX _ _).2 (π₀_mk_eq_nerve_codiscrete Bool _ _)
  refine ⟨X, c, t false, ⟨t true, h _ _, h _ _⟩, fun y hy => ?_⟩
  have h' : true = (nerveEquiv (t false)).as := congrArg (fun z => (nerveEquiv z).as) hy
  simp [t] at h'

/-- The zero bimodule category is not the regular module of vector spaces. -/
theorem not_isRegularModule_zero :
    ¬ IsRegularModule (FinBimodCat.zero (FinTensorCat.vect ℂ) (FinTensorCat.vect ℂ)) := fun h =>
  let ⟨m, hm⟩ := exists_not_isZero_of_isRegularModule isFusionCat_vect h
  hm (FinBimodCat.zero_isZero m)

/-- The pairs of scalars as an algebra over themselves through `(a, b) ↦ (a, a)`. -/
@[instance_reducible]
def collapsedAlgebra : Algebra (ℂ × ℂ) (ℂ × ℂ) :=
  ((RingHom.fst ℂ ℂ).prod (RingHom.fst ℂ ℂ)).toAlgebra

/-- The finitely generated modules over `ℂ × ℂ`, acted on by two copies of vector spaces through
the projection `(a, b) ↦ (a, a)`. -/
noncomputable def collapsedModule :
    FinBimodCat ℂ (FinTensorCat.vect ℂ) (CommModules.commAlg ℂ (ℂ × ℂ)) :=
  @CommModules.commBimod ℂ _ ℂ _ _ _ _ (ℂ × ℂ) _ _ _ _ (ℂ × ℂ) _ _ _ _ _
    collapsedAlgebra (letI := collapsedAlgebra; IsScalarTower.of_algebraMap_eq fun _ => rfl)

/-- On a regular module the category acts faithfully on endomorphisms of its unit object. -/
theorem eq_zero_of_isRegularModule {Φ : FinTensorCat.{0, 0, 1} ℂ}
    {M : FinBimodCat ℂ (FinTensorCat.vect ℂ) Φ} (h : IsRegularModule M)
    (p : 𝟙_ Φ.carrier ⟶ 𝟙_ Φ.carrier) (hp : ∀ m : M.carrier, m ⊴ᵣ p = 0) : p = 0 := by
  obtain ⟨e, _, he, -⟩ := h
  let i : e.obj (e.inv.obj (𝟙_ Φ.carrier)) ≅ 𝟙_ Φ.carrier :=
    e.asEquivalence.counitIso.app _
  have h1 : e.obj (e.inv.obj (𝟙_ Φ.carrier)) ◁ p = 0 := by
    have h := Functor.LaxRightLinear.μᵣ_naturality_right e (e.inv.obj (𝟙_ Φ.carrier)) p
    rw [hp, Functor.map_zero, comp_zero] at h
    exact (cancel_mono (Functor.LaxRightLinear.μᵣ e _ _)).1 (h.trans zero_comp.symm)
  have h2 : 𝟙_ Φ.carrier ◁ p = 0 := by
    have h := whisker_exchange i.hom p
    rw [h1, zero_comp] at h
    exact (cancel_epi (i.hom ▷ 𝟙_ Φ.carrier)).1 (h.symm.trans comp_zero.symm)
  have h3 := leftUnitor_naturality p
  rw [h2, zero_comp] at h3
  exact (cancel_epi (λ_ (𝟙_ Φ.carrier)).hom).1 (h3.symm.trans comp_zero.symm)

/-- **Non-example**: through the projection the same category is no regular module: the second
idempotent of the unit object acts as zero. -/
theorem not_isRegularModule_collapsed : ¬ IsRegularModule collapsedModule := fun h => by
  have hp := eq_zero_of_isRegularModule h
    (show 𝟙_ (FGModuleCat.{0} (ℂ × ℂ)) ⟶ 𝟙_ (FGModuleCat.{0} (ℂ × ℂ)) from
      ((0, 1) : ℂ × ℂ) • 𝟙 _) fun m => by
    refine @CommModules.actObj_hom_ext (ℂ × ℂ) _ (ℂ × ℂ) _ collapsedAlgebra m
      (𝟙_ (FGModuleCat.{0} (ℂ × ℂ))) _ _ _ fun a x => ?_
    let := collapsedAlgebra
    let := CommModules.moduleOfAlgebraModule (ℂ × ℂ) (A := ℂ × ℂ) m.obj
    change a ⊗ₜ[ℂ × ℂ] ((((0, 1) : ℂ × ℂ)) • x) = 0
    rw [← TensorProduct.smul_tmul]
    change ((((0 : ℂ), (0 : ℂ)) : ℂ × ℂ) • a) ⊗ₜ[ℂ × ℂ] x = 0
    rw [Prod.mk_zero_zero, zero_smul, TensorProduct.zero_tmul]
  have hq := congrArg (fun f : 𝟙_ (FGModuleCat.{0} (ℂ × ℂ)) ⟶ _ => f.hom.hom (1 : ℂ × ℂ)) hp
  have hq' : (((0, 1) : ℂ × ℂ) • (1 : ℂ × ℂ)) = 0 := hq
  simpa using congrArg Prod.snd hq'

section Witnesses

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation ℂ A)

/-- A self-map of the multi-index of 1-morphisms that is not the identity factors through that of
objects. -/
theorem exists_factors_of_ne_id
    (f : (consFunctor 2).obj (⦋1⦌, zeroIndex 2) ⟶ (consFunctor 2).obj (⦋1⦌, zeroIndex 2))
    (hf : f ≠ 𝟙 _) : ∃ ψ : zeroIndex 3 ⟶ (consFunctor 2).obj (⦋1⦌, zeroIndex 2),
      f = toZero _ ≫ ψ := by
  have hm : (f 0).toOrderHom (0 : Fin 2) ≤ (f 0).toOrderHom (1 : Fin 2) :=
    (f 0).toOrderHom.monotone (Fin.zero_le _)
  by_cases h : (f 0).toOrderHom (0 : Fin 2) = (f 0).toOrderHom (1 : Fin 2)
  · refine ⟨fun j => Fin.cases (motive := fun j => (zeroIndex 3 j ⟶ (consFunctor 2).obj
        (⦋1⦌, zeroIndex 2) j)) (SimplexCategory.const ⦋0⦌ ⦋1⦌ ((f 0).toOrderHom (0 : Fin 2)))
        (fun _ => 𝟙 ⦋0⦌) j, funext fun j => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) j
    · refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
      fin_cases i
      · rfl
      · exact h.symm
    · exact Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _
  · refine absurd (funext fun j => ?_) hf
    refine Fin.cases ?_ (fun j => ?_) j
    · refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
      have hlt : ((f 0).toOrderHom (0 : Fin 2)).val < ((f 0).toOrderHom (1 : Fin 2)).val :=
        lt_of_le_of_ne hm fun h' => h (Fin.ext h')
      have hb : ((f 0).toOrderHom (1 : Fin 2)).val < 2 := ((f 0).toOrderHom (1 : Fin 2)).isLt
      fin_cases i
      · exact Fin.ext (show ((f 0).toOrderHom (0 : Fin 2)).val = 0 by omega)
      · exact Fin.ext (show ((f 0).toOrderHom (1 : Fin 2)).val = 1 by omega)
    · exact Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _

/-- A vertex of the multi-index of 1-morphisms in the first direction: the source for `0`, the
target for `1`. -/
def endMap (i : Fin 2) : zeroIndex 3 ⟶ (consFunctor 2).obj (⦋1⦌, zeroIndex 2) :=
  Fin.cases (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) fun _ => 𝟙 ⦋0⦌

/-- The source of a 1-morphism from `x` to `y` lies in the component of `x`, the target in that of
`y`. -/
theorem π₀_mk_map_endMap {x y : (A.obj (1 : ℕ)).Obj} (f : ((A.obj (1 : ℕ)).homSpace x y).Obj)
    (i : Fin 2) :
    SSet.π₀.mk (((A.obj (1 : ℕ)).map (endMap i).op).app (op ⦋0⦌)
      (objMap (homSpaceArrow _ x y) f)) = SSet.π₀.mk (![x, y] i) := by
  let t : zeroIndex 3 ⟶ (consFunctor 2).obj (⦋0⦌, zeroIndex 2) :=
    Fin.cases (𝟙 ⦋0⦌) fun _ => 𝟙 ⦋0⦌
  have key : ∀ (i : Fin 2) (z : (A.obj (1 : ℕ)).Obj),
      SSet.π₀.mk (((A.obj (1 : ℕ)).map ((consFunctor 2).map
          ((SimplexCategory.const ⦋0⦌ ⦋1⦌ i, 𝟙 _) :
            (⦋0⦌, zeroIndex 2) ⟶ (⦋1⦌, zeroIndex 2))).op).app (op ⦋0⦌)
        (((A.obj (1 : ℕ)).homSpaceFst x y (zeroIndex 2)).app (op ⦋0⦌) f)) =
        SSet.π₀.mk (((A.obj (1 : ℕ)).map (toZero _).op).app (op ⦋0⦌) z) →
      SSet.π₀.mk (((A.obj (1 : ℕ)).map (endMap i).op).app (op ⦋0⦌)
        (objMap (homSpaceArrow _ x y) f)) = SSet.π₀.mk z := fun i z h => by
    have h' := congrArg (SSet.mapπ₀ ((A.obj (1 : ℕ)).map t.op)) h
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h'
    have hz : ((A.obj (1 : ℕ)).map t.op).app (op ⦋0⦌)
        (((A.obj (1 : ℕ)).map (toZero _).op).app (op ⦋0⦌) z) = z :=
      ((ConcreteCategory.congr_hom (NatTrans.congr_app ((A.obj (1 : ℕ)).map_comp _ _)
        (op ⦋0⦌)) z).symm.trans (by
          rw [← op_comp, show t ≫ toZero _ = 𝟙 (zeroIndex 3) from
            funext fun _ => Subsingleton.elim _ _, op_id, CategoryTheory.Functor.map_id]
          rfl))
    rw [hz] at h'
    refine Eq.trans (congrArg SSet.π₀.mk ?_) h'
    rw [show endMap i = t ≫ (consFunctor 2).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ i, 𝟙 _) :
        (⦋0⦌, zeroIndex 2) ⟶ (⦋1⦌, zeroIndex 2)) from funext fun j =>
      Fin.cases (Category.id_comp _).symm (fun _ => Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _) j,
      op_comp, Functor.map_comp]
    rfl
  fin_cases i
  · exact key 0 x (π₀_mk_source_homSpaceFst (X := A.obj (1 : ℕ)) (x := x) (y := y) (zeroIndex 2) f)
  · exact key 1 y (π₀_mk_target_homSpaceFst (X := A.obj (1 : ℕ)) (x := x) (y := y) (zeroIndex 2) f)

/-- The objects under a 1-morphism from `x` to `y` lie in the component of `x` or of `y`. -/
theorem π₀_mk_map_end {x y : (A.obj (1 : ℕ)).Obj} (f : ((A.obj (1 : ℕ)).homSpace x y).Obj)
    (ψ : zeroIndex 3 ⟶ (consFunctor 2).obj (⦋1⦌, zeroIndex 2)) :
    SSet.π₀.mk (((A.obj (1 : ℕ)).map ψ.op).app (op ⦋0⦌) (objMap (homSpaceArrow _ x y) f)) =
        SSet.π₀.mk x ∨
      SSet.π₀.mk (((A.obj (1 : ℕ)).map ψ.op).app (op ⦋0⦌) (objMap (homSpaceArrow _ x y) f)) =
        SSet.π₀.mk y := by
  have hψ : ∀ i : Fin 2, (ψ 0).toOrderHom (0 : Fin 1) = i → ψ = endMap i := fun i h =>
    funext fun j => Fin.cases ((SimplexCategory.eq_const_of_zero (ψ 0)).trans
      (congrArg (SimplexCategory.const _ _) h))
      (fun _ => Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _) j
  rcases Fin.exists_fin_two.1 ⟨(ψ 0).toOrderHom (0 : Fin 1), rfl⟩ with h | h
  · exact Or.inl (hψ 0 h ▸ π₀_mk_map_endMap f 0)
  · exact Or.inr (hψ 1 h ▸ π₀_mk_map_endMap f 1)

/-- Every semisimple bimodule category between fusion categories, invertible or not, is a
1-morphism of `Fus`. -/
theorem exists_arrow_of_isSemisimple {Φ Ψ : FinTensorCat.{0, 0, 1} ℂ} (hΦ : IsFusionCat Φ)
    (hΨ : IsFusionCat Ψ) (M : FinBimodCat ℂ Φ Ψ) (hM : IsSemisimple M.carrier) :
    ∃ f : (((fusGamma P).obj (1 : ℕ)).curry _⦋1⦌).Obj,
      objMap ((curryMap ((fusGamma.ι P).app (1 : ℕ))).app (op ⦋1⦌)) f =
        objMap (homSpaceArrow _ (P.obj Φ) (P.obj Ψ)) (P.one M) := by
  refine ⟨⟨objMap (homSpaceArrow _ (P.obj Φ) (P.obj Ψ)) (P.one M), fun g v => ?_⟩, rfl⟩
  obtain rfl : v = 𝟙 _ := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  simp only [CategoryTheory.Functor.map_id]
  rcases eq_id_or_factors g with rfl | hg
  · simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, types_id_apply]
    have hend : ∀ ψ : zeroIndex 3 ⟶ (consFunctor 2).obj (⦋1⦌, zeroIndex 2), ∃ Θ, IsFusionCat Θ ∧
        SSet.π₀.mk (((A.obj (1 : ℕ)).map ψ.op).app (op ⦋0⦌)
          (objMap (homSpaceArrow _ (P.obj Φ) (P.obj Ψ)) (P.one M))) = SSet.π₀.mk (P.obj Θ) :=
      fun ψ => (π₀_mk_map_end (P.one M) ψ).elim (fun h => ⟨Φ, hΦ, h⟩) fun h => ⟨Ψ, hΨ, h⟩
    refine ⟨fun φ => ?_, fun φ => ?_⟩
    · obtain ⟨Θ, hΘ, h⟩ := hend φ.unop
      exact ⟨Θ, hΘ, (isEquivalentObj_iff_of_isCompleteNFoldSegal P.complete _ _).2 h.symm⟩
    · rcases Classical.em (φ = 𝟙 _) with rfl | hne
      · rw [CategoryTheory.Functor.map_id]
        exact ⟨Φ, Ψ, M, hΦ, hΨ, hM, IsEquivalentObj.refl _ _⟩
      · obtain ⟨ψ, hψ⟩ := exists_factors_of_ne_id φ.unop fun h => hne (Quiver.Hom.unop_inj h)
        obtain ⟨Θ, hΘ, h⟩ := hend ψ
        rw [show φ = ψ.op ≫ (toZero _).op from Quiver.Hom.unop_inj hψ, Functor.map_comp]
        exact degenerate_mem_fusArrows P hΘ h _
  · refine ⟨fun φ => ⟨_, isFusionCat_vect,
        (isEquivalentObj_iff_of_isCompleteNFoldSegal P.complete _ _).2 ?_⟩, fun φ => ?_⟩
    · refine Eq.symm ((π₀_mk_map_eq_vect P g hg _ _).trans ?_)
      rw [show toZero (zeroIndex 3) = 𝟙 _ from funext fun _ => Subsingleton.elim _ _, op_id,
        CategoryTheory.Functor.map_id]
      rfl
    · obtain ⟨Φ', Ψ', M', h₁, h₂, h₃, he⟩ :=
        degenerate_mem_fusArrows P isFusionCat_vect (rfl : SSet.π₀.mk (P.obj _) = _)
          (toZero ((consFunctor 2).obj (⦋1⦌, zeroIndex 2))).op
      exact ⟨Φ', Ψ', M', h₁, h₂, h₃, (isEquivalentObj_iff_of_isCompleteNFoldSegal
        (isCompleteNFoldSegal_arrows P.complete) _ _).2
          (((isEquivalentObj_iff_of_isCompleteNFoldSegal
            (isCompleteNFoldSegal_arrows P.complete) _ _).1 he).trans
              (π₀_mk_map_eq_vect P g hg _ _).symm)⟩

/-- All 2- and 3-morphisms are kept, invertible or not: a cell of any level of a presentation
whose objects and 1-morphisms are those of `Fus` is a cell of `Fus`. -/
theorem exists_cell_of_forall_faces (m : SegalGamma) (K : (Fin 3 → SimplexCategory)ᵒᵖ)
    (s : ((A.obj m).obj K) _⦋0⦌)
    (h₀ : ∀ φ : K ⟶ op (zeroIndex 3), ∃ x : (((fusGamma P).obj m).obj (op (zeroIndex 3))) _⦋0⦌,
      (((fusGamma.ι P).app m).app _).app (op ⦋0⦌) x = ((A.obj m).map φ).app (op ⦋0⦌) s)
    (h₁ : ∀ φ : K ⟶ op ((consFunctor 2).obj (⦋1⦌, zeroIndex 2)),
      ∃ f : (((fusGamma P).obj m).obj (op ((consFunctor 2).obj (⦋1⦌, zeroIndex 2)))) _⦋0⦌,
        (((fusGamma.ι P).app m).app _).app (op ⦋0⦌) f = ((A.obj m).map φ).app (op ⦋0⦌) s) :
    ∃ c : (((fusGamma P).obj m).obj K) _⦋0⦌,
      (((fusGamma.ι P).app m).app K).app (op ⦋0⦌) c = s :=
  ⟨⟨s, mem_of_faces A _ _ m K s (fun φ => (h₀ φ).choose_spec ▸ (h₀ φ).choose.2)
    fun φ => (h₁ φ).choose_spec ▸ (h₁ φ).choose.2⟩, rfl⟩

/-- Every finite tensor category, vector spaces on the left, is its own regular module. -/
theorem isRegularModule_regularFromVect (Φ : FinTensorCat.{0, 0, 1} ℂ) :
    IsRegularModule (regularFromVect Φ) :=
  ⟨𝟭 _, (BimoduleFunctor.id ℂ Φ.carrier Φ.carrier (FinBimodCat.regular Φ).carrier).rightLinear,
    inferInstanceAs (𝟭 Φ.carrier).IsEquivalence, isRightExactLinear_id⟩

/-- Two copies of vector spaces are their own regular module, and it is a 1-morphism of `Fus`
from vector spaces. -/
theorem exists_arrow_regular_prod :
    IsRegularModule (regularFromVect (CommModules.commAlg ℂ (ℂ × ℂ))) ∧
    ∃ f : (((fusGamma P).obj (1 : ℕ)).curry _⦋1⦌).Obj,
      objMap ((curryMap ((fusGamma.ι P).app (1 : ℕ))).app (op ⦋1⦌)) f =
        objMap (homSpaceArrow _ (P.obj (FinTensorCat.vect ℂ))
            (P.obj (CommModules.commAlg ℂ (ℂ × ℂ))))
          (P.one (regularFromVect (CommModules.commAlg ℂ (ℂ × ℂ)))) :=
  ⟨isRegularModule_regularFromVect _, exists_arrow_of_isSemisimple P isFusionCat_vect
    isFusionCat_prod.1 _ isFusionCat_prod.1.1.toIsSemisimple⟩

/-- The value of vector spaces is the unit object of `C`: the image of any object under an
endomorphism of `⟨1⟩` through `⟨0⟩`. -/
theorem isObjValue_vect_unit {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)
    (t : @Quiver.Hom SegalGamma _ (1 : ℕ) (0 : ℕ)) (x : (C.obj (1 : ℕ)).Obj) :
    E.IsObjValue (FinTensorCat.vect ℂ)
      (objMap (C.map (t ≫ SegalGamma.unitHom (1 : ℕ))) x) := by
  obtain ⟨x₀, ⟨y, -, -⟩, -⟩ := exists_isObjValue_and_isArrowValue_regular E isFusionCat_vect
  refine ⟨objMap (E.model.map (t ≫ SegalGamma.unitHom (1 : ℕ))) y,
    (isEquivalentObj_iff_of_isCompleteNFoldSegal E.pres.complete _ _).2 ?_,
    (isEquivalentObj_iff_of_isCompleteNFoldSegal (E.isPart.1.2 _) _ _).2 ?_⟩
  · have hn := congrArg (fun u => (u.app (op (zeroIndex 3))).app (op ⦋0⦌) y)
      ((E.toFus ≫ fusGamma.ι E.pres).naturality (t ≫ SegalGamma.unitHom (1 : ℕ)))
    refine (congrArg SSet.π₀.mk hn).trans
      ((π₀_mk_map_eq_vect E.pres _ ⟨t, rfl⟩ _ _).trans ?_)
    rw [show toZero (zeroIndex 3) = 𝟙 _ from funext fun _ => Subsingleton.elim _ _, op_id,
      CategoryTheory.Functor.map_id]
    rfl
  · have hn := congrArg (fun u => (u.app (op (zeroIndex 3))).app (op ⦋0⦌) y)
      ((E.incl ≫ E.partι).naturality (t ≫ SegalGamma.unitHom (1 : ℕ)))
    refine (congrArg SSet.π₀.mk hn).trans ?_
    have h0 : ∀ a b : (C.obj (0 : ℕ)).Obj, SSet.π₀.mk a = SSet.π₀.mk b := fun a b => by
      refine (E.isPart.1.1.2 0 (op (zeroIndex 3))).bijective_mapπ₀.1 ?_
      rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
      exact congrArg SSet.π₀.mk
        (SSet.yonedaEquiv.symm.injective (Pi.hom_ext _ _ fun β => β.elim0))
    rw [C.map_comp]
    exact congrArg (SSet.mapπ₀ ((C.map (SegalGamma.unitHom (1 : ℕ))).app (op (zeroIndex 3))))
      (h0 _ (objMap (C.map t) x))

/-- **Non-example**: no bimodule category between zero categories has a value in an embedding:
the ends of a 1-morphism of `Fus` are fusion categories. -/
theorem not_isArrowValue_zero {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)
    (M : FinBimodCat ℂ (FinTensorCat.zero ℂ) (FinTensorCat.zero ℂ))
    (f : ((C.obj (1 : ℕ)).curry _⦋1⦌).Obj) : ¬ E.IsArrowValue M f := by
  rintro ⟨a, ha, -⟩
  obtain ⟨Φ, Ψ, M', hΦ, hΨ, -, h⟩ :=
    arrow_ι_mem E.tc _ _ (objMap ((curryMap (E.toFus.app (1 : ℕ))).app (op ⦋1⦌)) a)
  have hπ := (isEquivalentObj_iff_of_isCompleteNFoldSegal
    (isCompleteNFoldSegal_arrows E.pres.complete) _ _).1
      (isEquivalentObj_trans_of_isCompleteNFoldSegal
        (isCompleteNFoldSegal_arrows E.pres.complete) h ha)
  let ψ : zeroIndex 3 ⟶ (consFunctor 2).obj (⦋1⦌, zeroIndex 2) :=
    Fin.cases (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) fun _ => 𝟙 ⦋0⦌
  have h' : SSet.π₀.mk (((E.tc.obj (1 : ℕ)).map ψ.op).app (op ⦋0⦌)
        (objMap (homSpaceArrow _ (E.pres.obj Φ) (E.pres.obj Ψ)) (E.pres.one M'))) =
      SSet.π₀.mk (((E.tc.obj (1 : ℕ)).map ψ.op).app (op ⦋0⦌)
        (objMap (homSpaceArrow _ (E.pres.obj (FinTensorCat.zero ℂ))
          (E.pres.obj (FinTensorCat.zero ℂ))) (E.pres.one M))) :=
    congrArg (SSet.mapπ₀ ((E.tc.obj (1 : ℕ)).map ψ.op)) hπ
  rcases π₀_mk_map_end (A := E.tc) (E.pres.one M) ψ with hz | hz <;>
    rcases π₀_mk_map_end (A := E.tc) (E.pres.one M') ψ with hv | hv <;>
    first
      | exact not_isEquivalentObj_zero E.pres hΦ.2
          ((isEquivalentObj_iff_of_isCompleteNFoldSegal E.pres.complete _ _).2
            (hv.symm.trans (h'.trans hz)))
      | exact not_isEquivalentObj_zero E.pres hΨ.2
          ((isEquivalentObj_iff_of_isCompleteNFoldSegal E.pres.complete _ _).2
            (hv.symm.trans (h'.trans hz)))

end Witnesses

/-- A bimodule category linearly equivalent to a regular module is one. -/
theorem isRegularModule_of_equivalence {Φ : FinTensorCat.{0, 0, 1} ℂ}
    {M M' : FinBimodCat ℂ (FinTensorCat.vect ℂ) Φ} (G : M'.carrier ⥤ M.carrier)
    [G.RightLinear Φ.carrier] [G.IsEquivalence] (hG : IsRightExactLinear ℂ G)
    (h : IsRegularModule M) : IsRegularModule M' := by
  obtain ⟨e, _, he, hr⟩ := h
  exact ⟨G ⋙ e, inferInstance, inferInstance, hG.comp hr⟩

/-- The vector spaces graded by a finite group, with the associator given by any 3-cocycle, are an
object of `Fus` in every presentation. -/
theorem exists_obj_twistedVecG {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (P : TCPresentation ℂ A) {G : Type} [Group G] [Finite G]
    (ω : groupCohomology.mulCocycles₃ G ℂˣ) :
    ∃ x : ((fusGamma P).obj (1 : ℕ)).Obj,
      objMap ((fusGamma.ι P).app (1 : ℕ)) x = P.obj (FinTensorCat.vecG ℂ ω) :=
  exists_obj_of_isFusionCat P (isFusionCat_twistedVecG ω)

/-- The vector spaces graded by the group of order two are an object of `Fus` in every
presentation, and their regular module is a 1-morphism of `Fus` from vector spaces. -/
theorem exists_obj_vecG {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation ℂ A) :
    (∃ x : ((fusGamma P).obj (1 : ℕ)).Obj, objMap ((fusGamma.ι P).app (1 : ℕ)) x =
        P.obj (FinTensorCat.vecG ℂ (1 : groupCohomology.mulCocycles₃ ℤˣ ℂˣ))) ∧
      ∃ f : (((fusGamma P).obj (1 : ℕ)).curry _⦋1⦌).Obj,
        objMap ((curryMap ((fusGamma.ι P).app (1 : ℕ))).app (op ⦋1⦌)) f =
          objMap (homSpaceArrow _ (P.obj (FinTensorCat.vect ℂ))
              (P.obj (FinTensorCat.vecG ℂ (1 : groupCohomology.mulCocycles₃ ℤˣ ℂˣ))))
            (P.one (regularFromVect (FinTensorCat.vecG ℂ
              (1 : groupCohomology.mulCocycles₃ ℤˣ ℂˣ)))) :=
  ⟨exists_obj_of_isFusionCat P isFusionCat_vecG, exists_arrow_of_isSemisimple P isFusionCat_vect
    isFusionCat_vecG _ isFusionCat_vecG.1.toIsSemisimple⟩

/-- `Fus` is closed under the tensor product and the duality of objects: two fusion categories
have a Deligne product, every product of them is a fusion category, so is the monoidal opposite,
and both are objects of `Fus`. -/
theorem exists_obj_product_mop {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (P : TCPresentation ℂ A) {Φ Ψ : FinTensorCat.{0, 0, 1} ℂ} (hΦ : IsFusionCat Φ)
    (hΨ : IsFusionCat Ψ) :
    (∃ E, Nonempty (FinTensorCat.Product Φ Ψ E)) ∧
      (∀ E, Nonempty (FinTensorCat.Product Φ Ψ E) → IsFusionCat E ∧
        ∃ x : ((fusGamma P).obj (1 : ℕ)).Obj,
          objMap ((fusGamma.ι P).app (1 : ℕ)) x = P.obj E) ∧
      ∃ x : ((fusGamma P).obj (1 : ℕ)).Obj,
        objMap ((fusGamma.ι P).app (1 : ℕ)) x = P.obj Φ.mop := by
  have := hΦ.1.toIsSemisimple
  have := hΨ.1.toIsSemisimple
  have sep := fun {X : FinTensorCat.{0, 0, 1} ℂ} (h : IsFusionCat X) =>
    IsMultifusion.isSeparable_of_charZero ℂ X.carrier (h := h.1)
  refine ⟨FinTensorCat.exists_product_of_isSemisimple Φ Ψ, fun E ⟨T⟩ => ?_,
    exists_obj_of_isFusionCat P ⟨(FinTensorCat.isSeparable_mop Φ (sep hΦ)).2.1,
      FinTensorCat.not_isZero_unit_mop hΦ.2⟩⟩
  have hE : IsFusionCat E := ⟨(T.isSeparable (sep hΦ) (sep hΨ)).2.1,
    FinTensorCat.not_isZero_unit_product T hΦ.2 hΨ.2⟩
  exact ⟨hE, exists_obj_of_isFusionCat P hE⟩

/-- `Fus` is closed under composition: a composite of semisimple bimodule categories over a fusion
category is one of its 1-morphisms. -/
theorem exists_arrow_composite {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (P : TCPresentation ℂ A) {Φ Ψ Ξ : FinTensorCat.{0, 0, 1} ℂ} (hΦ : IsFusionCat Φ)
    (hΨ : IsFusionCat Ψ) (hΞ : IsFusionCat Ξ) {M : FinBimodCat ℂ Φ Ψ} {N : FinBimodCat ℂ Ψ Ξ}
    {Q : FinBimodCat ℂ Φ Ξ} (c : FinBimodCat.Composite M N Q) (hM : IsSemisimple M.carrier)
    (hN : IsSemisimple N.carrier) :
    ∃ f : (((fusGamma P).obj (1 : ℕ)).curry _⦋1⦌).Obj,
      objMap ((curryMap ((fusGamma.ι P).app (1 : ℕ))).app (op ⦋1⦌)) f =
        objMap (homSpaceArrow _ (P.obj Φ) (P.obj Ξ)) (P.one Q) :=
  exists_arrow_of_isSemisimple P hΦ hΞ Q
    (c.isSemisimple_of_isSeparable_middle
      (IsMultifusion.isSeparable_of_charZero ℂ Ψ.carrier (h := hΨ.1)))

/-- In every embedding every semisimple bimodule category between fusion categories, the regular
left module of each among them, has a value, whose source and target are values of its two
categories. -/
theorem exists_isArrowValue {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)
    {Φ Ψ : FinTensorCat.{0, 0, 1} ℂ} (hΦ : IsFusionCat Φ) (hΨ : IsFusionCat Ψ)
    (M : FinBimodCat ℂ Φ Ψ) (hM : IsSemisimple M.carrier) :
    ∃ f, E.IsArrowValue M f ∧ ∀ i : Fin 2,
      E.IsObjValue (![Φ, Ψ] i) (((C.obj (1 : ℕ)).map (endMap i).op).app (op ⦋0⦌) f) := by
  obtain ⟨z, hz⟩ := exists_arrow_of_isSemisimple E.pres hΦ hΨ M hM
  obtain ⟨c, hc⟩ := ((E.toFus_weakEquivalence (1 : ℕ)
    (op ((consFunctor 2).obj (⦋1⦌, zeroIndex 2)))).bijective_mapπ₀).2 (SSet.π₀.mk z)
  induction c with
  | _ a =>
    have ha : SSet.π₀.mk
          (objMap ((curryMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ))).app (op ⦋1⦌)) a) =
        SSet.π₀.mk (objMap (homSpaceArrow _ (E.pres.obj Φ) (E.pres.obj Ψ)) (E.pres.one M)) :=
      (congrArg (SSet.mapπ₀ (((fusGamma.ι E.pres).app (1 : ℕ)).app
        (op ((consFunctor 2).obj (⦋1⦌, zeroIndex 2))))) hc).trans (congrArg SSet.π₀.mk hz)
    refine ⟨_, ⟨a, (isEquivalentObj_iff_of_isCompleteNFoldSegal
        (isCompleteNFoldSegal_arrows E.pres.complete) _ _).2 ha, IsEquivalentObj.refl _ _⟩,
      fun i => ⟨((E.model.obj (1 : ℕ)).map (endMap i).op).app (op ⦋0⦌) a, ?_, ?_⟩⟩
    · refine (isEquivalentObj_iff_of_isCompleteNFoldSegal E.pres.complete _ _).2 ?_
      refine (congrArg SSet.π₀.mk (congrArg (fun t => t.app (op ⦋0⦌) a)
        (((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)).naturality (endMap i).op))).trans ?_
      refine (congrArg (SSet.mapπ₀ ((E.tc.obj (1 : ℕ)).map (endMap i).op)) ha).trans ?_
      refine (π₀_mk_map_endMap (A := E.tc) (E.pres.one M) i).trans ?_
      fin_cases i <;> rfl
    · have hn := congrArg (fun t => t.app (op ⦋0⦌) a)
        (((E.incl ≫ E.partι).app (1 : ℕ)).naturality (endMap i).op)
      exact Eq.mpr (congrArg (fun t => IsEquivalentObj (C.obj (1 : ℕ)) t _) hn)
        (IsEquivalentObj.refl _ _)

/-- The values of `Fus`: a finite tensor category is an object exactly when it is a fusion category,
and a bimodule category between fusion categories, so also an endomorphism of `Vect`, is a 1-morphism
exactly when it is semisimple. -/
theorem exists_obj_iff_isFusionCat_and_exists_arrow_iff {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (P : TCPresentation ℂ A) :
    (∀ Φ : FinTensorCat.{0, 0, 1} ℂ, (∃ x : ((fusGamma P).obj (1 : ℕ)).Obj,
        objMap ((fusGamma.ι P).app (1 : ℕ)) x = P.obj Φ) ↔ IsFusionCat Φ) ∧
      ∀ {Φ Ψ : FinTensorCat.{0, 0, 1} ℂ}, IsFusionCat Φ → IsFusionCat Ψ →
        ∀ M : FinBimodCat ℂ Φ Ψ, (∃ f : (((fusGamma P).obj (1 : ℕ)).curry _⦋1⦌).Obj,
          objMap ((curryMap ((fusGamma.ι P).app (1 : ℕ))).app (op ⦋1⦌)) f =
            objMap (homSpaceArrow _ (P.obj Φ) (P.obj Ψ)) (P.one M)) ↔ IsSemisimple M.carrier :=
  ⟨fun Φ => ⟨fun ⟨x, hx⟩ => (mem_fusLabelObjects_obj_iff P Φ).1 (hx ▸ objMap_ι_mem A _ _ x),
      exists_obj_of_isFusionCat P⟩,
    fun hΦ hΨ M => ⟨fun ⟨f, hf⟩ => (mem_fusArrows_homSpaceArrow_iff P hΦ hΨ M).1
      (hf ▸ arrow_ι_mem A _ _ f), exists_arrow_of_isSemisimple P hΦ hΨ M⟩⟩

/-- **Non-example**: two copies of vector spaces as a module category over vector spaces are
not the regular module. -/
theorem not_isRegularModule_two_copies :
    ¬ IsRegularModule (Φ := FinTensorCat.vect ℂ)
      (FinBimodCat.fgModuleCat ℂ (ℂ × ℂ)) := fun ⟨e, _, he, hr⟩ => by
  have := hr.1
  have := hr.2.1
  let R : FGModuleCat.{0} (ℂ × ℂ) := FGModuleCat.of (ℂ × ℂ) (ℂ × ℂ)
  let e' : FGModuleCat.{0} (ℂ × ℂ) ⥤ FGModuleCat.{0} ℂ := e
  have : e'.IsEquivalence := he
  have : e'.Additive := hr.1
  have : e'.Linear ℂ := hr.2.1
  let L : (R ⟶ R) ≃ₗ[ℂ] (e'.obj R ⟶ e'.obj R) :=
    LinearEquiv.ofBijective (e'.mapLinearMap ℂ) ⟨e'.map_injective, e'.map_surjective⟩
  let L₁ : (e'.obj R ⟶ e'.obj R) ≃ₗ[ℂ] ((e'.obj R).obj →ₗ[ℂ] (e'.obj R).obj) :=
    { toFun := fun f => f.hom.hom
      invFun := fun f => FGModuleCat.ofHom f
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let L₀ : (R ⟶ R) ≃ₗ[ℂ] ℂ × ℂ :=
    { toFun := fun f => f.hom.hom (1 : ℂ × ℂ)
      invFun := fun x => FGModuleCat.ofHom (LinearMap.toSpanSingleton (ℂ × ℂ) (ℂ × ℂ) x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun f => FGModuleCat.hom_ext (LinearMap.ext_ring (one_smul _ _))
      right_inv := fun x => one_smul _ x }
  have h := ((L₀.symm.trans L).trans L₁).finrank_eq
  rw [Module.finrank_prod, Module.finrank_self, Module.finrank_linearMap] at h
  rcases Nat.lt_or_ge (Module.finrank ℂ (e'.obj R).obj) 2 with h2 | h2
  · interval_cases Module.finrank ℂ (e'.obj R).obj <;> omega
  · nlinarith

/-- Regular modules of one category are equivalent module categories. -/
theorem exists_equivalence_of_isRegularModule {Φ : FinTensorCat.{0, 0, 1} ℂ}
    {M M' : FinBimodCat ℂ (FinTensorCat.vect ℂ) Φ} (h : IsRegularModule M)
    (h' : IsRegularModule M') :
    ∃ (G : M.carrier ⥤ M'.carrier) (_ : G.RightLinear Φ.carrier),
      G.IsEquivalence ∧ IsRightExactLinear ℂ G := by
  obtain ⟨e, _, he, hr⟩ := h
  obtain ⟨e', _, he', hr'⟩ := h'
  have : e'.asEquivalence.functor.RightLinear Φ.carrier := ‹e'.RightLinear Φ.carrier›
  have := inverseRightLinear (A := Φ.carrier) e'.asEquivalence
  refine ⟨e ⋙ e'.asEquivalence.inverse, inferInstance, inferInstance, hr.comp ?_⟩
  have : e'.asEquivalence.functor.Additive := hr'.1
  have : e'.asEquivalence.functor.Linear ℂ := hr'.2.1
  exact ⟨inferInstance, inferInstance, inferInstance⟩

section Uniqueness

/-- The sub-functor is injective on path components in every level: a path between two of its
points lies in it. -/
theorem π₀_mk_subGamma_eq {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1))
    (p : Set (A.obj (1 : ℕ)).Obj) (q : Set ((A.obj (1 : ℕ)).curry _⦋1⦌).Obj) (m : SegalGamma)
    (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) (hK : SSet.KanComplex ((A.obj m).obj K))
    {y y' : (((subGamma A p q).obj m).obj K) _⦋0⦌}
    (h : SSet.π₀.mk ((((subGamma.ι A p q).app m).app K).app (op ⦋0⦌) y) =
      SSet.π₀.mk ((((subGamma.ι A p q).app m).app K).app (op ⦋0⦌) y')) :
    SSet.π₀.mk y = SSet.π₀.mk y' := by
  obtain ⟨E⟩ := nonempty_edge_of_π₀_mk_eq (K := (A.obj m).obj K) h
  have hv : ∀ i : Fin 2, ∃ t : (((subGamma A p q).obj m).obj K) _⦋0⦌,
      ((A.obj m).obj K).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op E.edge = t.1 := fun i => by
    rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
    · refine ⟨y, Eq.trans ?_ E.src_eq⟩
      exact congrArg (fun f : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ => ((A.obj m).obj K).map f.op E.edge)
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => by fin_cases j; rfl)))
    · refine ⟨y', Eq.trans ?_ E.tgt_eq⟩
      exact congrArg (fun f : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ => ((A.obj m).obj K).map f.op E.edge)
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => by fin_cases j; rfl)))
  refine SSet.π₀.sound (SSet.Edge.mk ⟨E.edge, fun g v => ?_⟩ (Subtype.ext E.src_eq)
    (Subtype.ext E.tgt_eq))
  obtain ⟨t, ht⟩ := hv ((v.unop).toOrderHom (0 : Fin 1))
  rw [show v = (SimplexCategory.const ⦋0⦌ ⦋1⦌ ((v.unop).toOrderHom (0 : Fin 1))).op from
    Quiver.Hom.unop_inj (SimplexCategory.eq_const_of_zero v.unop), ht]
  have := t.2 g (𝟙 _)
  simpa only [CategoryTheory.Functor.map_id, types_id_apply] using this

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- In an embedding the value of a category is unique: two values of one category are equivalent
objects of `C`. -/
theorem isEquivalentObj_of_isObjValue {Φ : FinTensorCat.{0, 0, 1} ℂ}
    {x x' : (C.obj (1 : ℕ)).Obj} (h : E.IsObjValue Φ x) (h' : E.IsObjValue Φ x') :
    IsEquivalentObj (C.obj (1 : ℕ)) x x' := by
  obtain ⟨y, hy, hx⟩ := h
  obtain ⟨y', hy', hx'⟩ := h'
  have hi := isEquivalentObj_iff_of_isCompleteNFoldSegal E.pres.complete
  have e : SSet.π₀.mk y = SSet.π₀.mk y' :=
    (bijective_mapπ₀_toBase E.embedding (1 : ℕ)).1 (π₀_mk_subGamma_eq E.tc _ _ (1 : ℕ)
      (op (zeroIndex 3)) ((E.pres.monoidal.2 (1 : ℕ)).2.1 (zeroIndex 3))
      (((hi _ _).1 hy).trans ((hi _ _).1 hy').symm))
  have hc := isEquivalentObj_iff_of_isCompleteNFoldSegal (E.isPart.1.2 (1 : ℕ))
  exact (hc _ _).2 (((hc _ _).1 hx).symm.trans ((congrArg
    (SSet.mapπ₀ (((E.incl ≫ E.partι).app (1 : ℕ)).app (op (zeroIndex 3)))) e).trans
      ((hc _ _).1 hx')))

/-- In an embedding the value of a bimodule category is unique: two values of one bimodule
category are equivalent 1-morphisms of `C`. -/
theorem isEquivalentObj_of_isArrowValue {Φ Ψ : FinTensorCat.{0, 0, 1} ℂ}
    {M : FinBimodCat ℂ Φ Ψ} {f f' : ((C.obj (1 : ℕ)).curry _⦋1⦌).Obj}
    (h : E.IsArrowValue M f) (h' : E.IsArrowValue M f') :
    IsEquivalentObj ((C.obj (1 : ℕ)).curry _⦋1⦌) f f' := by
  obtain ⟨a, ha, hf⟩ := h
  obtain ⟨a', ha', hf'⟩ := h'
  have hi := isEquivalentObj_iff_of_isCompleteNFoldSegal
    (isCompleteNFoldSegal_arrows E.pres.complete)
  have e : SSet.π₀.mk a = SSet.π₀.mk a' :=
    ((E.toFus_weakEquivalence (1 : ℕ)
        (op ((consFunctor 2).obj (⦋1⦌, zeroIndex 2)))).bijective_mapπ₀).1
      (π₀_mk_subGamma_eq E.tc _ _ (1 : ℕ) (op ((consFunctor 2).obj (⦋1⦌, zeroIndex 2)))
        ((E.pres.monoidal.2 (1 : ℕ)).2.1 _) (((hi _ _).1 ha).trans ((hi _ _).1 ha').symm))
  have hc := isEquivalentObj_iff_of_isCompleteNFoldSegal
    (isCompleteNFoldSegal_arrows (E.isPart.1.2 (1 : ℕ)))
  exact (hc _ _).2 (((hc _ _).1 hf).symm.trans ((congrArg
    (SSet.mapπ₀ (((E.incl ≫ E.partι).app (1 : ℕ)).app
      (op ((consFunctor 2).obj (⦋1⦌, zeroIndex 2))))) e).trans ((hc _ _).1 hf')))

/-- Values lie in the fully dualizable part: the value of a category is a 3-dualizable object of
`C`. -/
theorem isKDualizableObject_of_isObjValue {Φ : FinTensorCat.{0, 0, 1} ℂ}
    {x : (C.obj (1 : ℕ)).Obj} (h : E.IsObjValue Φ x) : IsKDualizableObject 3 C x := by
  obtain ⟨y, -, hx⟩ := h
  exact ⟨E.part, E.partι, objMap (E.incl.app (1 : ℕ)) y, E.isPart.2.1.mono, E.isPart.2.1.2.1.1,
    (isThreeDualizableCategory_iff_isKDualizable E.part).1
      (IsFullyDualizablePart.HasDuals.isThreeDualizableCategory E.isPart.2.1.2), hx⟩

/-- The levels of `Fus` are unions of components of those of `A`, all higher cells and paths
between cells of the classes kept. -/
theorem isComponentInclusion_fusGamma_ι {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (P : TCPresentation ℂ A) (m : SegalGamma) (K : (Fin 3 → SimplexCategory)ᵒᵖ) :
    CobordismLow.DualLink.IsComponentInclusion (((fusGamma.ι P).app m).app K) :=
  FullSub.isComponentInclusion_ι A (fusLabelObjects P.obj) (fusArrows P)
    (fun _ _ hab ⟨Φ, hΦ, e⟩ => ⟨Φ, hΦ, (isEquivalentObj_iff_of_isCompleteNFoldSegal P.complete _ _).2
      (((isEquivalentObj_iff_of_isCompleteNFoldSegal P.complete _ _).1 e).trans hab)⟩)
    (fun _ _ hab ⟨Φ, Ψ, M, h₁, h₂, h₃, e⟩ => ⟨Φ, Ψ, M, h₁, h₂, h₃,
      (isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_arrows P.complete) _ _).2
        (((isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_arrows P.complete)
          _ _).1 e).trans hab)⟩) m K

/-- **Non-example**: the point has no embedding of `Fus`: fullness would make the regular and the
zero bimodule category of vector spaces equivalent. -/
theorem isEmpty_fusEmbedding_point :
    IsEmpty (FusEmbedding ((gammaConst.{0} 3).obj (AddCommMonCat.of PUnit.{1}))) := by
  refine ⟨fun E => ?_⟩
  have hι := isComponentInclusion_fusGamma_ι E.pres (1 : ℕ)
  obtain ⟨x, hx⟩ := exists_obj_of_isFusionCat E.pres isFusionCat_vect
  obtain ⟨c, -⟩ := (bijective_mapπ₀_toBase E.embedding (1 : ℕ)).2 (SSet.π₀.mk x)
  obtain ⟨y, -⟩ := SSet.π₀.mk_surjective c
  obtain ⟨e⟩ := E.nonempty_equivalence_of_isTerminal_part
    (FdPart.isTerminal_part_of_point E.toFdPart (objMap (E.incl.app (1 : ℕ)) y)) hι hx hx
    (exists_arrow_of_isSemisimple E.pres isFusionCat_vect isFusionCat_vect
      (FinBimodCat.regular _) isFusionCat_vect.1.toIsSemisimple)
    (exists_arrow_of_isSemisimple E.pres isFusionCat_vect isFusionCat_vect
      (FinBimodCat.zero _ _) ⟨fun X => IsSemisimpleObject.of_isZero (FinBimodCat.zero_isZero X)⟩)
  exact (isEmpty_equivalence_regular_zero isFusionCat_vect.2).elim e

/-- **Non-example**: `Fus` is no full sub-3-category of the point: the map to it is full and
essentially surjective on 1-morphisms, and identifies the regular and the zero bimodule category. -/
theorem isEmpty_fullEmbedding_fus_point {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (P : TCPresentation ℂ A) : IsEmpty (FullEmbedding (fusGamma P)
      ((gammaConst.{0} 3).obj (AddCommMonCat.of PUnit.{1}))) :=
  ⟨fun F => isEmpty_fusEmbedding_point.elim
    { part := _
      partι := 𝟙 _
      isPart := (isFullyDualizablePart_id_gammaConst_iff PUnit.{1}).2 fun x =>
        (Subsingleton.elim 0 x) ▸ isAddUnit_zero
      tc := A
      pres := P
      embedding := F }⟩

end Uniqueness

section Labels

/-- The nerve of the integers in the first direction, with discrete levels. -/
noncomputable def toySpace : NUpleSimplicialSpace.{0} 3 :=
  (Pi.eval (fun _ : Fin 3 => SimplexCategory) 0).op ⋙ nerve (SingleObj (Multiplicative ℤ)) ⋙
    discrete

/-- The point of the space of arrows over an integer. -/
noncomputable def toyArrow (x : toySpace.Obj) (a : (toySpace.curry _⦋1⦌).Obj) :
    (toySpace.homSpace x x).Obj :=
  SSet.yonedaEquiv (hoPullback.lift
    (a := SSet.yonedaEquiv.symm a) (b := 𝟙 Δ[0]) (by
      apply SSet.yonedaEquiv.injective
      have : Subsingleton (nerve (SingleObj (Multiplicative ℤ)) _⦋0⦌) :=
        ⟨fun u v => ComposableArrows.ext₀ (Subsingleton.elim (α := Unit) _ _)⟩
      exact Prod.ext (Subsingleton.elim (α := nerve (SingleObj (Multiplicative ℤ)) _⦋0⦌) _ _)
        (Subsingleton.elim (α := nerve (SingleObj (Multiplicative ℤ)) _⦋0⦌) _ _)))

/-- The point over an integer has that integer as its arrow. -/
theorem objMap_toyArrow (x : toySpace.Obj) (a : (toySpace.curry _⦋1⦌).Obj) :
    objMap (homSpaceArrow _ x x) (toyArrow x a) = a :=
  ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
    (hoPullback.lift_fst _))).trans (SSet.yonedaEquiv.apply_symm_apply a)

/-- Equivalent 1-morphisms of the nerve are equal. -/
theorem eq_of_isEquivalentObj_toy {a b : (toySpace.curry _⦋1⦌).Obj}
    (h : IsEquivalentObj (toySpace.curry _⦋1⦌) a b) : a = b :=
  eq_of_isEquivalentObj_const_discrete (n := 2)
    (S := nerve (SingleObj (Multiplicative ℤ)) _⦋1⦌) h

/-- The 1-morphisms of `Fus` are cut out by semisimplicity: for a labelling that tells the
semisimple bimodule categories from the others, the label of a bimodule category between fusion
categories is one of them only if it is semisimple. -/
theorem exists_fusLabelArrows_iff : ∃ (X : NUpleSimplicialSpace.{0} 3)
    (obj : FinTensorCat.{0, 0, 1} ℂ → X.Obj)
    (one : ∀ {Φ Ψ}, FinBimodCat ℂ Φ Ψ → (oneHom X (obj Φ) (obj Ψ)).Obj),
    ∀ {Φ Ψ : FinTensorCat.{0, 0, 1} ℂ} (M : FinBimodCat ℂ Φ Ψ), IsFusionCat Φ → IsFusionCat Ψ →
      (objMap (homSpaceArrow _ (obj Φ) (obj Ψ)) (one M) ∈ fusLabelArrows one ↔
        IsSemisimple M.carrier) := by
  classical
  let pt : toySpace.Obj := ComposableArrows.mk₀ (SingleObj.star (Multiplicative ℤ))
  let arr : ℤ → (toySpace.curry _⦋1⦌).Obj := fun z => ComposableArrows.mk₁
    (show SingleObj.star (Multiplicative ℤ) ⟶ SingleObj.star (Multiplicative ℤ) from
      Multiplicative.ofAdd z)
  refine ⟨toySpace, fun _ => pt,
    fun {_ _} M => toyArrow pt (if IsSemisimple M.carrier then arr 0 else arr 1),
    fun {Φ Ψ} M hΦ hΨ => ⟨fun h => ?_, fun h => ⟨Φ, Ψ, M, hΦ, hΨ, h, IsEquivalentObj.refl _ _⟩⟩⟩
  obtain ⟨Φ', Ψ', M', -, -, h', e⟩ := h
  rw [objMap_toyArrow, objMap_toyArrow] at e
  have e' := eq_of_isEquivalentObj_toy e
  rw [if_pos h'] at e'
  by_contra hM
  rw [if_neg hM] at e'
  have h1 : (Multiplicative.ofAdd (0 : ℤ)) = Multiplicative.ofAdd 1 :=
    congrArg (fun u : ComposableArrows (SingleObj (Multiplicative ℤ)) 1 =>
      (show Multiplicative ℤ from u.hom)) e'
  exact absurd (Multiplicative.ofAdd.injective h1) zero_ne_one

/-- The objects of `Fus` are cut out by being fusion: for a labelling that tells fusion categories
from the others, the label of a category is one of them only if it is fusion. -/
theorem exists_fusLabelObjects_iff : ∃ (X : NUpleSimplicialSpace.{0} 3)
    (obj : FinTensorCat.{0, 0, 1} ℂ → X.Obj), ∀ Φ, obj Φ ∈ fusLabelObjects obj ↔ IsFusionCat Φ := by
  classical
  refine ⟨NUpleSimplicialSpace.const 3 (discrete.obj Bool), fun Φ => decide (IsFusionCat Φ),
    fun Φ => ⟨fun h => ?_, fun h => ⟨Φ, h, IsEquivalentObj.refl _ _⟩⟩⟩
  obtain ⟨Φ', hΦ', e⟩ := h
  have e' : decide (IsFusionCat Φ') = decide (IsFusionCat Φ) :=
    eq_of_isEquivalentObj_const_discrete e
  simpa [hΦ'] using e'.symm

/-- The classes of objects and of 1-morphisms of `Fus` are closed under equivalence: an object or
1-morphism that labels nothing is in the class when it is equivalent to the label of a fusion
category, or of a semisimple bimodule category between fusion categories. -/
theorem exists_mem_fusLabelObjects_ne : ∃ (X : NUpleSimplicialSpace.{0} 3)
    (obj : FinTensorCat.{0, 0, 1} ℂ → X.Obj)
    (one : ∀ {Φ Ψ}, FinBimodCat ℂ Φ Ψ → (oneHom X (obj Φ) (obj Ψ)).Obj),
    (∃ x ∈ fusLabelObjects obj, ∀ Φ, obj Φ ≠ x) ∧
      ∃ f ∈ fusLabelArrows (obj := obj) one, ∀ (Φ Ψ) (M : FinBimodCat ℂ Φ Ψ),
        objMap (homSpaceArrow _ (obj Φ) (obj Ψ)) (one M) ≠ f := by
  have := kanComplex_nerve_codiscrete Bool
  let X := NUpleSimplicialSpace.const.{0} 3 (nerve (Codiscrete Bool))
  let t (b : Bool) : X.Obj := nerveEquiv.symm (Codiscrete.mk b)
  have ht : t true ≠ t false := fun h => by
    simpa using congrArg Codiscrete.as (nerveEquiv.symm.injective h)
  have hX : IsCompleteNFoldSegal X := isCompleteNFoldSegal_const_of_kanComplex 3 _
  refine ⟨X, fun _ => t true, fun _ => X.idHom (t true),
    ⟨t false, ⟨FinTensorCat.vect ℂ, isFusionCat_vect,
      (isEquivalentObj_iff_of_isCompleteNFoldSegal hX _ _).2
        (π₀_mk_eq_nerve_codiscrete Bool _ _)⟩, fun _ => ht⟩, t false, ?_, ?_⟩
  · exact ⟨_, _, .regular (FinTensorCat.vect ℂ), isFusionCat_vect, isFusionCat_vect,
      isFusionCat_vect.1.toIsSemisimple,
      (isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_arrows hX) _ _).2
        (π₀_mk_eq_nerve_codiscrete Bool _ _)⟩
  · exact fun _ _ _ h => ht ((map_toZero_eq_idArrow X (t true)).trans
      ((objMap_homSpaceArrow_idHom X (t true)).symm.trans h))

end Labels

section Cells

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation ℂ A)
  {Φ Ψ : FinTensorCat.{0, 0, 1} ℂ} {x y : ((fusGamma P).obj (1 : ℕ)).Obj}
  (hx : objMap ((fusGamma.ι P).app (1 : ℕ)) x = P.obj Φ)
  (hy : objMap ((fusGamma.ι P).app (1 : ℕ)) y = P.obj Ψ)

include hx hy in
/-- Two objects of `Fus` lie in one component exactly when their fusion categories are Morita
equivalent. -/
theorem π₀_mk_obj_eq_iff : SSet.π₀.mk x = SSet.π₀.mk y ↔
    ∃ (M : FinBimodCat ℂ Φ Ψ) (N : FinBimodCat ℂ Ψ Φ),
      Nonempty (FinBimodCat.Composite M N (.regular Φ)) ∧
        Nonempty (FinBimodCat.Composite N M (.regular Ψ)) := by
  rw [← P.obj_equiv_iff, isEquivalentObj_iff_of_isCompleteNFoldSegal P.complete, ← hx, ← hy]
  exact ⟨fun h => congrArg (SSet.mapπ₀ (((fusGamma.ι P).app (1 : ℕ)).app (op (zeroIndex 3)))) h,
    π₀_mk_subGamma_eq A _ _ (1 : ℕ) (op (zeroIndex 3))
      ((P.monoidal.2 (1 : ℕ)).2.1 (zeroIndex 3))⟩

/-- The spaces of 1-morphisms of `Fus` are unions of components of those of the presentation. -/
theorem isComponentInclusion_hom (K : (Fin 2 → SimplexCategory)ᵒᵖ) :
    CobordismLow.DualLink.IsComponentInclusion
      ((homSpaceMapOfEq ((fusGamma.ι P).app (1 : ℕ)) hx hy).app K) :=
  FullSub.isComponentInclusion_homSpaceMapOfEq _ hx hy (isComponentInclusion_fusGamma_ι P _) K

/-- The 1-morphisms of `Fus` between two fusion categories are exactly their semisimple bimodule
categories. -/
theorem exists_hom_label_iff (hΦ : IsFusionCat Φ) (hΨ : IsFusionCat Ψ) (M : FinBimodCat ℂ Φ Ψ) :
    (∃ k, objMap (homSpaceMapOfEq ((fusGamma.ι P).app (1 : ℕ)) hx hy) k = P.one M) ↔
      IsSemisimple M.carrier := by
  refine ⟨fun ⟨k, hk⟩ => (mem_fusArrows_homSpaceArrow_iff P hΦ hΨ M).1 ?_, fun hM => ?_⟩
  · have h : objMap ((curryMap ((fusGamma.ι P).app (1 : ℕ))).app (op ⦋1⦌))
        (objMap (homSpaceArrow _ x y) k) =
          objMap (homSpaceArrow _ (P.obj Φ) (P.obj Ψ)) (P.one M) := by
      rw [← hk]
      exact (congrArg (fun r => objMap r k)
        (homSpaceMapOfEq_comp_fst ((fusGamma.ι P).app (1 : ℕ)) hx hy)).symm
    exact h ▸ arrow_ι_mem A _ _ _
  · obtain ⟨f, hf⟩ := exists_arrow_of_isSemisimple P hΦ hΨ M hM
    exact exists_homSpaceMapOfEq_eq _ hx hy (isComponentInclusion_fusGamma_ι P _) _ ⟨f, hf⟩

/-- Every 1-morphism of `Fus` between two fusion categories is, up to a path, one of a semisimple
bimodule category. -/
theorem exists_semisimple_label (hΦ : IsFusionCat Φ) (hΨ : IsFusionCat Ψ)
    (k : (((fusGamma P).obj (1 : ℕ)).homSpace x y).Obj) :
    ∃ (M : FinBimodCat ℂ Φ Ψ) (k' : (((fusGamma P).obj (1 : ℕ)).homSpace x y).Obj),
      IsSemisimple M.carrier ∧
        objMap (homSpaceMapOfEq ((fusGamma.ι P).app (1 : ℕ)) hx hy) k' = P.one M ∧
          SSet.π₀.mk k' = SSet.π₀.mk k := by
  obtain ⟨M, hM⟩ := P.one_essSurj (objMap (homSpaceMapOfEq ((fusGamma.ι P).app (1 : ℕ)) hx hy) k)
  have hπ := (isEquivalentObj_iff_of_isCompleteNFoldSegal
    (isCompleteNFoldSegal_homSpace P.complete _ _) _ _).1 hM
  obtain ⟨k', hk'⟩ := ((isComponentInclusion_hom P hx hy _).mem_range_of_π₀_eq hπ).2 ⟨k, rfl⟩
  have : SSet.KanComplex ((oneHom (A.obj (1 : ℕ)) (P.obj Φ) (P.obj Ψ)).obj (op (zeroIndex 2))) :=
    kanComplex_homSpace_obj (fun K => P.complete.2.1 K.unop) _ _ _
  exact ⟨M, k', (exists_hom_label_iff P hx hy hΦ hΨ M).1 ⟨k', hk'⟩, hk',
    FusCells.injective_mapπ₀ (isComponentInclusion_hom P hx hy _)
      ((congrArg SSet.π₀.mk hk').trans hπ)⟩

variable {M N : FinBimodCat ℂ Φ Ψ} {k l : (((fusGamma P).obj (1 : ℕ)).homSpace x y).Obj}
  (hk : objMap (homSpaceMapOfEq ((fusGamma.ι P).app (1 : ℕ)) hx hy) k = P.one M)
  (hl : objMap (homSpaceMapOfEq ((fusGamma.ι P).app (1 : ℕ)) hx hy) l = P.one N)

include hk hl in
/-- Two 1-morphisms of `Fus` lie in one component exactly when their bimodule categories are
equivalent. -/
theorem π₀_mk_hom_eq_iff :
    SSet.π₀.mk k = SSet.π₀.mk l ↔ Nonempty (Bicategory.Equivalence M N) := by
  rw [← P.one_equiv_iff,
    isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace P.complete _ _),
    ← hk, ← hl]
  have : SSet.KanComplex ((oneHom (A.obj (1 : ℕ)) (P.obj Φ) (P.obj Ψ)).obj (op (zeroIndex 2))) :=
    kanComplex_homSpace_obj (fun K => P.complete.2.1 K.unop) _ _ _
  exact ⟨fun h => congrArg (SSet.mapπ₀ ((homSpaceMapOfEq ((fusGamma.ι P).app (1 : ℕ)) hx hy).app
    (op (zeroIndex 2)))) h, fun h => FusCells.injective_mapπ₀ (isComponentInclusion_hom P hx hy _) h⟩

/-- Between two 1-morphisms `Fus` has the 2-morphisms and 3-morphisms of the presentation. -/
theorem isWeakEquivalence_twoHom (K : (Fin 1 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((homSpaceMapOfEq
      (homSpaceMapOfEq ((fusGamma.ι P).app (1 : ℕ)) hx hy) hk hl).app K) :=
  FullSub.isWeakEquivalence_ι_twoHom A (fusLabelObjects P.obj) (fusArrows P)
    (fun _ _ hab ⟨Θ, hΘ, e⟩ => ⟨Θ, hΘ, (isEquivalentObj_iff_of_isCompleteNFoldSegal P.complete _ _).2
      (((isEquivalentObj_iff_of_isCompleteNFoldSegal P.complete _ _).1 e).trans hab)⟩)
    (fun _ _ hab ⟨Θ, Θ', Q, h₁, h₂, h₃, e⟩ => ⟨Θ, Θ', Q, h₁, h₂, h₃,
      (isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_arrows P.complete) _ _).2
        (((isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_arrows P.complete)
          _ _).1 e).trans hab)⟩)
    hx hy hk hl K

/-- The spaces of 2-morphisms of `Fus` are Kan complexes. -/
theorem kanComplex_twoHom (K : (Fin 1 → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex (((((fusGamma P).obj (1 : ℕ)).homSpace x y).homSpace k l).obj K) :=
  kanComplex_homSpace_obj (kanComplex_homSpace_obj (fun J =>
    have : SSet.KanComplex ((A.obj (1 : ℕ)).obj J) := P.complete.2.1 J.unop
    (isComponentInclusion_fusGamma_ι P (1 : ℕ) J).kanComplex) x y) k l K

/-- Every bimodule functor between semisimple bimodule categories is a 2-morphism of `Fus`. -/
theorem exists_twoHom_label (g : M ⟶ N) :
    ∃ u, objMap (homSpaceMapOfEq (homSpaceMapOfEq ((fusGamma.ι P).app (1 : ℕ)) hx hy) hk hl) u =
      P.two g :=
  FusCells.exists_vertex_eq
    (FullSub.isComponentInclusion_homSpaceMapOfEq _ hk hl (isComponentInclusion_hom P hx hy) _)
    (isWeakEquivalence_twoHom P hx hy hk hl _).bijective_mapπ₀.2 _

/-- Every 2-morphism of `Fus` is, up to a path, a bimodule functor. -/
theorem exists_functor_label (u : ((((fusGamma P).obj (1 : ℕ)).homSpace x y).homSpace k l).Obj) :
    ∃ (g : M ⟶ N) (u' : ((((fusGamma P).obj (1 : ℕ)).homSpace x y).homSpace k l).Obj),
      objMap (homSpaceMapOfEq (homSpaceMapOfEq ((fusGamma.ι P).app (1 : ℕ)) hx hy) hk hl) u' =
          P.two g ∧ SSet.π₀.mk u' = SSet.π₀.mk u := by
  obtain ⟨g, hg⟩ := P.two_essSurj
    (objMap (homSpaceMapOfEq (homSpaceMapOfEq ((fusGamma.ι P).app (1 : ℕ)) hx hy) hk hl) u)
  obtain ⟨u', hu'⟩ := exists_twoHom_label P hx hy hk hl g
  refine ⟨g, u', hu', (isWeakEquivalence_twoHom P hx hy hk hl _).bijective_mapπ₀.1 ?_⟩
  exact (congrArg SSet.π₀.mk hu').trans ((isEquivalentObj_iff_of_isCompleteNFoldSegal
    (isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace P.complete _ _) _ _) _ _).1 hg)

variable {g g' : M ⟶ N}
  {u v : ((((fusGamma P).obj (1 : ℕ)).homSpace x y).homSpace k l).Obj}
  (hu : objMap (homSpaceMapOfEq (homSpaceMapOfEq ((fusGamma.ι P).app (1 : ℕ)) hx hy) hk hl) u =
    P.two g)
  (hv : objMap (homSpaceMapOfEq (homSpaceMapOfEq ((fusGamma.ι P).app (1 : ℕ)) hx hy) hk hl) v =
    P.two g')

include hu hv in
/-- Two 2-morphisms of `Fus` lie in one component exactly when their functors are isomorphic. -/
theorem π₀_mk_twoHom_eq_iff : SSet.π₀.mk u = SSet.π₀.mk v ↔ Nonempty (g ≅ g') := by
  rw [← P.two_equiv_iff, isEquivalentObj_iff_of_isCompleteNFoldSegal
    (isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace P.complete _ _) _ _), ← hu, ← hv]
  exact ⟨fun h => congrArg (SSet.mapπ₀ ((homSpaceMapOfEq
      (homSpaceMapOfEq ((fusGamma.ι P).app (1 : ℕ)) hx hy) hk hl).app (op (zeroIndex 1)))) h,
    fun h => (isWeakEquivalence_twoHom P hx hy hk hl _).bijective_mapπ₀.1 h⟩

/-- The 3-morphisms of `Fus` are the natural transformations of bimodule functors, one component
for each. -/
theorem exists_threeHom_equiv : ∃ e : SSet.π₀ ((((((fusGamma P).obj (1 : ℕ)).homSpace x y).homSpace
    k l).homSpace u v).obj (op (zeroIndex 0))) ≃ (g ⟶ g'),
      ∀ η w, objMap (homSpaceMapOfEq (homSpaceMapOfEq
          (homSpaceMapOfEq ((fusGamma.ι P).app (1 : ℕ)) hx hy) hk hl) hu hv) w = P.three η →
        e (SSet.π₀.mk w) = η := by
  let a := SSet.mapπ₀ ((homSpaceMapOfEq (homSpaceMapOfEq
    (homSpaceMapOfEq ((fusGamma.ι P).app (1 : ℕ)) hx hy) hk hl) hu hv).app (op (zeroIndex 0)))
  let b : (g ⟶ g') → SSet.π₀ (((twoHom (A.obj (1 : ℕ)) (P.one M) (P.one N)).homSpace
      (P.two g) (P.two g')).obj (op (zeroIndex 0))) := fun η => SSet.π₀.mk (P.three η)
  have ha : Function.Bijective a :=
    (isWeakEquivalence_homSpaceMapOfEq_app _ hu hv (kanComplex_twoHom P)
      (kanComplex_homSpace_obj (kanComplex_homSpace_obj (fun K => P.complete.2.1 K.unop) _ _) _ _)
      (isWeakEquivalence_twoHom P hx hy hk hl) _).bijective_mapπ₀
  have hb : Function.Bijective b := ⟨fun η θ h => P.three_injective η θ h, fun c => by
    obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective c
    obtain ⟨η, hη⟩ := P.three_surjective z
    exact ⟨η, hη⟩⟩
  refine ⟨(Equiv.ofBijective a ha).trans (Equiv.ofBijective b hb).symm, fun η w hw => ?_⟩
  have h : a (SSet.π₀.mk w) = b η := (SSet.mapπ₀_mk _ w).trans (congrArg SSet.π₀.mk hw)
  rw [Equiv.trans_apply, Equiv.ofBijective_apply, Equiv.symm_apply_eq, Equiv.ofBijective_apply, h]

end Cells

/-- The choice of the presentation is harmless, cell by cell: two presentations give the same
classes of objects, of 1-morphisms, of 2-morphisms and of 3-morphisms of `Fus`, by bijections
over fusion categories, semisimple bimodule categories, bimodule functors and transformations. -/
theorem exists_equiv_cells_of_presentations {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (P : TCPresentation ℂ A) (P' : TCPresentation ℂ A') :
    (∃ e : SSet.π₀ (((fusGamma P).obj (1 : ℕ)).obj (op (zeroIndex 3))) ≃
        SSet.π₀ (((fusGamma P').obj (1 : ℕ)).obj (op (zeroIndex 3))),
      ∀ Φ x x', objMap ((fusGamma.ι P).app (1 : ℕ)) x = P.obj Φ →
        objMap ((fusGamma.ι P').app (1 : ℕ)) x' = P'.obj Φ →
          e (SSet.π₀.mk x) = SSet.π₀.mk x') ∧
    ∀ {Φ Ψ : FinTensorCat.{0, 0, 1} ℂ} (_ : IsFusionCat Φ) (_ : IsFusionCat Ψ)
      {x y : ((fusGamma P).obj (1 : ℕ)).Obj} {x' y' : ((fusGamma P').obj (1 : ℕ)).Obj}
      (hx : objMap ((fusGamma.ι P).app (1 : ℕ)) x = P.obj Φ)
      (hy : objMap ((fusGamma.ι P).app (1 : ℕ)) y = P.obj Ψ)
      (hx' : objMap ((fusGamma.ι P').app (1 : ℕ)) x' = P'.obj Φ)
      (hy' : objMap ((fusGamma.ι P').app (1 : ℕ)) y' = P'.obj Ψ),
      (∃ e : SSet.π₀ ((((fusGamma P).obj (1 : ℕ)).homSpace x y).obj (op (zeroIndex 2))) ≃
          SSet.π₀ ((((fusGamma P').obj (1 : ℕ)).homSpace x' y').obj (op (zeroIndex 2))),
        ∀ M k k', objMap (homSpaceMapOfEq ((fusGamma.ι P).app (1 : ℕ)) hx hy) k = P.one M →
          objMap (homSpaceMapOfEq ((fusGamma.ι P').app (1 : ℕ)) hx' hy') k' = P'.one M →
            e (SSet.π₀.mk k) = SSet.π₀.mk k') ∧
      ∀ {M N : FinBimodCat ℂ Φ Ψ} {k l : (((fusGamma P).obj (1 : ℕ)).homSpace x y).Obj}
        {k' l' : (((fusGamma P').obj (1 : ℕ)).homSpace x' y').Obj}
        (hk : objMap (homSpaceMapOfEq ((fusGamma.ι P).app (1 : ℕ)) hx hy) k = P.one M)
        (hl : objMap (homSpaceMapOfEq ((fusGamma.ι P).app (1 : ℕ)) hx hy) l = P.one N)
        (hk' : objMap (homSpaceMapOfEq ((fusGamma.ι P').app (1 : ℕ)) hx' hy') k' = P'.one M)
        (hl' : objMap (homSpaceMapOfEq ((fusGamma.ι P').app (1 : ℕ)) hx' hy') l' = P'.one N),
        (∃ e : SSet.π₀ (((((fusGamma P).obj (1 : ℕ)).homSpace x y).homSpace k l).obj
              (op (zeroIndex 1))) ≃
            SSet.π₀ (((((fusGamma P').obj (1 : ℕ)).homSpace x' y').homSpace k' l').obj
              (op (zeroIndex 1))),
          ∀ g u u', objMap (homSpaceMapOfEq
                (homSpaceMapOfEq ((fusGamma.ι P).app (1 : ℕ)) hx hy) hk hl) u = P.two g →
            objMap (homSpaceMapOfEq
                (homSpaceMapOfEq ((fusGamma.ι P').app (1 : ℕ)) hx' hy') hk' hl') u' = P'.two g →
              e (SSet.π₀.mk u) = SSet.π₀.mk u') ∧
        ∀ {g h : M ⟶ N} {u v : ((((fusGamma P).obj (1 : ℕ)).homSpace x y).homSpace k l).Obj}
          {u' v' : ((((fusGamma P').obj (1 : ℕ)).homSpace x' y').homSpace k' l').Obj}
          (hu : objMap (homSpaceMapOfEq
            (homSpaceMapOfEq ((fusGamma.ι P).app (1 : ℕ)) hx hy) hk hl) u = P.two g)
          (hv : objMap (homSpaceMapOfEq
            (homSpaceMapOfEq ((fusGamma.ι P).app (1 : ℕ)) hx hy) hk hl) v = P.two h)
          (hu' : objMap (homSpaceMapOfEq
            (homSpaceMapOfEq ((fusGamma.ι P').app (1 : ℕ)) hx' hy') hk' hl') u' = P'.two g)
          (hv' : objMap (homSpaceMapOfEq
            (homSpaceMapOfEq ((fusGamma.ι P').app (1 : ℕ)) hx' hy') hk' hl') v' = P'.two h),
          ∃ e : SSet.π₀ ((((((fusGamma P).obj (1 : ℕ)).homSpace x y).homSpace k l).homSpace
                u v).obj (op (zeroIndex 0))) ≃
              SSet.π₀ ((((((fusGamma P').obj (1 : ℕ)).homSpace x' y').homSpace k' l').homSpace
                u' v').obj (op (zeroIndex 0))),
            ∀ η w w', objMap (homSpaceMapOfEq (homSpaceMapOfEq
                  (homSpaceMapOfEq ((fusGamma.ι P).app (1 : ℕ)) hx hy) hk hl) hu hv) w =
                P.three η →
              objMap (homSpaceMapOfEq (homSpaceMapOfEq
                  (homSpaceMapOfEq ((fusGamma.ι P').app (1 : ℕ)) hx' hy') hk' hl') hu' hv') w' =
                P'.three η → e (SSet.π₀.mk w) = SSet.π₀.mk w' := by
  refine ⟨?_, fun {Φ Ψ} hΦ hΨ {x y x' y'} hx hy hx' hy' => ⟨?_,
    fun {M N k l k' l'} hk hl hk' hl' => ⟨?_, fun {g h u v u' v'} hu hv hu' hv' => ?_⟩⟩⟩
  · have ha := fun t : {Θ : FinTensorCat.{0, 0, 1} ℂ // IsFusionCat Θ} =>
      exists_obj_of_isFusionCat P t.2
    have ha' := fun t : {Θ : FinTensorCat.{0, 0, 1} ℂ // IsFusionCat Θ} =>
      exists_obj_of_isFusionCat P' t.2
    choose a ha using ha
    choose a' ha' using ha'
    have hsurj : ∀ {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation ℂ A)
        (a : {Θ : FinTensorCat.{0, 0, 1} ℂ // IsFusionCat Θ} → ((fusGamma P).obj (1 : ℕ)).Obj),
        (∀ t, objMap ((fusGamma.ι P).app (1 : ℕ)) (a t) = P.obj t.1) →
          Function.Surjective (fun t => SSet.π₀.mk (a t)) := fun {A} P a ha c => by
      obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective c
      obtain ⟨Θ, hΘ, e⟩ := objMap_ι_mem A _ _ z
      refine ⟨⟨Θ, hΘ⟩, π₀_mk_subGamma_eq A _ _ (1 : ℕ) (op (zeroIndex 3))
        ((P.monoidal.2 (1 : ℕ)).2.1 (zeroIndex 3)) ?_⟩
      exact (congrArg SSet.π₀.mk (ha ⟨Θ, hΘ⟩)).trans
        ((isEquivalentObj_iff_of_isCompleteNFoldSegal P.complete _ _).1 e)
    obtain ⟨e, he⟩ := FusCells.exists_equiv_of_labels (fun t => SSet.π₀.mk (a t))
      (fun t => SSet.π₀.mk (a' t)) (hsurj P a ha) (hsurj P' a' ha') fun s t =>
      (π₀_mk_obj_eq_iff P (ha s) (ha t)).trans (π₀_mk_obj_eq_iff P' (ha' s) (ha' t)).symm
    refine ⟨e, fun Φ x x' hx hx' => ?_⟩
    have hΦ := (mem_fusLabelObjects_obj_iff P Φ).1 (hx ▸ objMap_ι_mem A _ _ x)
    have h : ∀ {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation ℂ A) (z z'),
        objMap ((fusGamma.ι P).app (1 : ℕ)) z = P.obj Φ →
        objMap ((fusGamma.ι P).app (1 : ℕ)) z' = P.obj Φ → SSet.π₀.mk z = SSet.π₀.mk z' :=
      fun {A} P z z' hz hz' => π₀_mk_subGamma_eq A _ _ (1 : ℕ) (op (zeroIndex 3))
        ((P.monoidal.2 (1 : ℕ)).2.1 (zeroIndex 3)) (congrArg SSet.π₀.mk (hz.trans hz'.symm))
    rw [h P x _ hx (ha ⟨Φ, hΦ⟩), h P' x' _ hx' (ha' ⟨Φ, hΦ⟩)]
    exact he _
  · have ha := fun t : {M : FinBimodCat ℂ Φ Ψ // IsSemisimple M.carrier} =>
      (exists_hom_label_iff P hx hy hΦ hΨ t.1).2 t.2
    have ha' := fun t : {M : FinBimodCat ℂ Φ Ψ // IsSemisimple M.carrier} =>
      (exists_hom_label_iff P' hx' hy' hΦ hΨ t.1).2 t.2
    choose a ha using ha
    choose a' ha' using ha'
    obtain ⟨e, he⟩ := FusCells.exists_equiv_of_labels (fun t => SSet.π₀.mk (a t))
      (fun t => SSet.π₀.mk (a' t))
      (fun c => by
        obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective c
        obtain ⟨M, z', hM, hz', e⟩ := exists_semisimple_label P hx hy hΦ hΨ z
        exact ⟨⟨M, hM⟩, ((π₀_mk_hom_eq_iff P hx hy (ha ⟨M, hM⟩) hz').2
          ⟨Bicategory.Equivalence.id M⟩).trans e⟩)
      (fun c => by
        obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective c
        obtain ⟨M, z', hM, hz', e⟩ := exists_semisimple_label P' hx' hy' hΦ hΨ z
        exact ⟨⟨M, hM⟩, ((π₀_mk_hom_eq_iff P' hx' hy' (ha' ⟨M, hM⟩) hz').2
          ⟨Bicategory.Equivalence.id M⟩).trans e⟩)
      fun s t => (π₀_mk_hom_eq_iff P hx hy (ha s) (ha t)).trans
        (π₀_mk_hom_eq_iff P' hx' hy' (ha' s) (ha' t)).symm
    refine ⟨e, fun M k k' hk hk' => ?_⟩
    have hM := (exists_hom_label_iff P hx hy hΦ hΨ M).1 ⟨k, hk⟩
    rw [(π₀_mk_hom_eq_iff P hx hy hk (ha ⟨M, hM⟩)).2 ⟨Bicategory.Equivalence.id M⟩,
      (π₀_mk_hom_eq_iff P' hx' hy' hk' (ha' ⟨M, hM⟩)).2 ⟨Bicategory.Equivalence.id M⟩]
    exact he _
  · choose a ha using exists_twoHom_label P hx hy hk hl
    choose a' ha' using exists_twoHom_label P' hx' hy' hk' hl'
    obtain ⟨e, he⟩ := FusCells.exists_equiv_of_labels (fun g => SSet.π₀.mk (a g))
      (fun g => SSet.π₀.mk (a' g))
      (fun c => by
        obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective c
        obtain ⟨g, z', hz', e⟩ := exists_functor_label P hx hy hk hl z
        exact ⟨g, ((π₀_mk_twoHom_eq_iff P hx hy hk hl (ha g) hz').2 ⟨Iso.refl g⟩).trans e⟩)
      (fun c => by
        obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective c
        obtain ⟨g, z', hz', e⟩ := exists_functor_label P' hx' hy' hk' hl' z
        exact ⟨g, ((π₀_mk_twoHom_eq_iff P' hx' hy' hk' hl' (ha' g) hz').2 ⟨Iso.refl g⟩).trans e⟩)
      fun s t => (π₀_mk_twoHom_eq_iff P hx hy hk hl (ha s) (ha t)).trans
        (π₀_mk_twoHom_eq_iff P' hx' hy' hk' hl' (ha' s) (ha' t)).symm
    refine ⟨e, fun g u u' hu hu' => ?_⟩
    rw [(π₀_mk_twoHom_eq_iff P hx hy hk hl hu (ha g)).2 ⟨Iso.refl g⟩,
      (π₀_mk_twoHom_eq_iff P' hx' hy' hk' hl' hu' (ha' g)).2 ⟨Iso.refl g⟩]
    exact he _
  · obtain ⟨e, he⟩ := exists_threeHom_equiv P hx hy hk hl hu hv
    obtain ⟨e', he'⟩ := exists_threeHom_equiv P' hx' hy' hk' hl' hu' hv'
    refine ⟨e.trans e'.symm, fun η w w' hw hw' => ?_⟩
    rw [Equiv.trans_apply, he η w hw, Equiv.symm_apply_eq]
    exact (he' η w' hw').symm

/-- `Fus` is the sub-3-category of `Alg₁(Cat_ℂ)` of the source: its labels are the tensor
categories of `Alg₁(Cat_ℂ)` that are multifusion and nonzero, the finite semisimple bimodule
categories between them, and all 2-morphisms of `Alg₁(Cat_ℂ)` between these. -/
theorem exists_algCatC_labels :
    (∀ T : TensorCatC ℂ, IsMultifusion ℂ T.carrier → ¬ IsZero (𝟙_ T.carrier) →
      ∃ Φ : FinTensorCat.{0, 0, 1} ℂ, IsFusionCat Φ ∧ finToCatC Φ = T) ∧
    (∀ (Φ Ψ : FinTensorCat.{0, 0, 1} ℂ) (B : BimodCatC ℂ (finToCatC Ψ) (finToCatC Φ)),
      IsFiniteAbelian ℂ B.carrier → ∃ M : FinBimodCat ℂ Φ Ψ, finBimodToCatC M = B) ∧
    ∀ {Φ Ψ : FinTensorCat.{0, 0, 1} ℂ} (M N : FinBimodCat ℂ Φ Ψ),
      Function.Bijective (fun g : M ⟶ N => finHomToCatC g) := by
  refine ⟨fun T h hz => ?_, fun Φ Ψ B hB => ?_, fun M N => Function.bijective_id⟩
  · exact ⟨{ carrier := T.carrier
             isFiniteAbelian := inferInstance
             tensor_bilinear := T.tensor_bilinear
             rigid := h.rigid }, ⟨h, hz⟩, rfl⟩
  · exact ⟨{ carrier := B.carrier
             leftAction := B.leftAction
             rightAction := B.rightAction
             bimodule := B.bimodule
             isFiniteAbelian := hB
             leftAction_bilinear := B.leftAction_bilinear
             rightAction_bilinear := B.rightAction_bilinear }, rfl⟩

/-- The endomorphisms of the unit of `Fus` are the semisimple categories, as bimodule categories
over vector spaces: the unit object is in `Fus`, its endomorphisms are, one component for each
class, those bimodule categories, the identity that of vector spaces, and bimodule functors and
transformations are all the higher cells. -/
theorem exists_unit_loop_cells {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (P : TCPresentation ℂ A) :
    ∃ (x : ((fusGamma P).obj (1 : ℕ)).Obj)
      (hx : objMap ((fusGamma.ι P).app (1 : ℕ)) x = P.obj (FinTensorCat.vect ℂ)),
      IsUnitObj A (objMap ((fusGamma.ι P).app (1 : ℕ)) x) ∧
      (∀ M, (∃ k, objMap (homSpaceMapOfEq ((fusGamma.ι P).app (1 : ℕ)) hx hx) k = P.one M) ↔
        IsSemisimple M.carrier) ∧
      (∀ k, ∃ M k', IsSemisimple M.carrier ∧
        objMap (homSpaceMapOfEq ((fusGamma.ι P).app (1 : ℕ)) hx hx) k' = P.one M ∧
          SSet.π₀.mk k' = SSet.π₀.mk k) ∧
      ∀ {M N k l} (hk : objMap (homSpaceMapOfEq ((fusGamma.ι P).app (1 : ℕ)) hx hx) k = P.one M)
        (hl : objMap (homSpaceMapOfEq ((fusGamma.ι P).app (1 : ℕ)) hx hx) l = P.one N),
        (SSet.π₀.mk k = SSet.π₀.mk l ↔ Nonempty (Bicategory.Equivalence M N)) ∧
          ∀ g : M ⟶ N, ∃ u, objMap (homSpaceMapOfEq
            (homSpaceMapOfEq ((fusGamma.ι P).app (1 : ℕ)) hx hx) hk hl) u = P.two g := by
  obtain ⟨x, hx⟩ := exists_obj_of_isFusionCat P isFusionCat_vect
  exact ⟨x, hx, hx ▸ P.obj_vect, exists_hom_label_iff P hx hx isFusionCat_vect isFusionCat_vect,
    exists_semisimple_label P hx hx isFusionCat_vect isFusionCat_vect,
    fun hk hl => ⟨π₀_mk_hom_eq_iff P hx hx hk hl, exists_twoHom_label P hx hx hk hl⟩⟩

end HigherFusion.FusTests
