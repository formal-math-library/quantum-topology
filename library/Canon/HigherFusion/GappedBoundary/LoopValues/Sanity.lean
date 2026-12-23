/-
Tests for the categories read off the fully dualizable part.
-/
import Canon.HigherCat.ArrowSpace.Sanity
import Canon.HigherCat.FullyDualizablePart.Sanity
import Canon.HigherCat.DwyerKan.Sanity
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.CobordismProgram.UnitSourceArrows
import Canon.HigherFusion.GappedBoundary.Fus.Sanity
import Canon.HigherFusion.GappedBoundary.LoopCategory.Sanity
import Canon.HigherFusion.GappedBoundary.LoopValues
import Canon.Lemmas.CategoryTheory.Bicategory.WhiskerAdjunction
import Canon.Lemmas.HigherFusion.GappedBoundary.Chains.EndExists
import Canon.Lemmas.HigherFusion.GappedBoundary.Chains.LoopUnique
import Canon.Lemmas.HigherFusion.GappedBoundary.DirectedUnit
import Canon.HigherFusion.GappedBoundary.Scalars.Sanity
import Canon.Lemmas.HigherFusion.GappedBoundary.LoopCategory.SelfBraiding
import Canon.Lemmas.HigherFusion.GappedBoundary.LoopPush
import Canon.Lemmas.HigherFusion.GappedBoundary.NotCentre
import Canon.Lemmas.HigherFusion.GappedBoundary.PointModels
import Canon.Lemmas.HigherFusion.GappedBoundary.ReadingFunctor
import Canon.Lemmas.HigherFusion.GappedBoundary.SplitPoints
import Canon.Lemmas.HigherFusion.GappedBoundary.CentreNondegenerate
import Canon.Lemmas.TensorCat.SurfaceDefectModels
import Canon.Lemmas.TensorCat.VecG.ExternalToric
import Canon.Lemmas.HigherCat.ConstDiscreteObj
import Canon.Lemmas.HigherCat.EquivalentObj
import Canon.Lemmas.HigherCat.EvaluationInvertible
import Canon.Lemmas.HigherCat.HoCat
import Canon.Lemmas.HigherCat.HoCatSegalSpace
import Canon.Lemmas.HigherCat.LoopActionUnit
import Canon.Lemmas.HigherCat.PointCompletion
import Canon.Lemmas.FurtherTheory.FusionLoops.CentreValue
import Canon.Lemmas.FurtherTheory.FusionLoops.Reading.LabelBicat
import Canon.Lemmas.FurtherTheory.FusionLoops.RegularEndValue
import Canon.Lemmas.FurtherTheory.GappedBoundary.EndTransposition
import Canon.Lemmas.FurtherTheory.GappedBoundary.InternalPoints
import Canon.Lemmas.FurtherNotions.CentreOrientation
import Canon.Lemmas.FurtherNotions.CircleModels.Double
import Canon.Lemmas.FurtherNotions.EndAlgebra.Category
import Canon.Lemmas.PrTensor.UnitValue
import Canon.Lemmas.TensorCat.Functor

/-!
# Tests for categories read off the fully dualizable part

* The Drinfeld centre of `Φ` is the centre of `Φ`, being the centre passes along braided
  equivalences, and the semion category, a modular category, is the centre of no fusion category.
* Vector spaces are their own centre and the toric code is the centre of vector spaces graded by
  `ℤ/2`; with the symmetric braiding the same tensor category is the centre of no fusion category.
* The spaces of morphisms of a centre are finite-dimensional over the complex numbers.
* The centre with the reversed braiding need not be the centre; that of a fusion category with a
  non-degenerate braiding is the Deligne product of the category and its reverse.
* An object and an arrow of the part lie over their images, everything lying over one cell of `C`
  there is equivalent, and a value of a fusion category has an object over it.
* Lying over a cell is invariant under equivalence. Over the point the endomorphisms and the
  double loops form the trivial category, which underlies the identity, and a category with two
  non-isomorphic objects is none of these; without a unit nothing has an underlying category.
* At the ends of an interval objects and identities lie over each other; two points of a discrete
  space, or two points joined in the second direction only, do not.
* The double loops of a bicharacter, braiding forgotten, are also endomorphisms of an identity.
* The elements of a monoid are the endomorphisms of the object of its category with one object,
  the first factor composed last, and those of no commutative monoid when it is not commutative.
* The double loops of the double delooping of a bicharacter form the braided category of the
  transposed bicharacter; for multiplication of integers no braiding in which the generator has
  another self-braiding than `1` occurs with the same reading, so the inverse braiding does not.
* Where the unit has an endomorphism with a 2-morphism to the identity and none back, the category
  underlying it is empty: the morphisms are those from the identity.
* The endomorphisms of a fusion category as a module category over itself form that fusion
  category, and up to linear tensor equivalence no other category; the double loops at a fusion
  category form its centre, and no other category.
* Categories of endomorphisms are closed under tensor equivalences, those of double loops under
  braided ones; equivalent 1-morphisms of `C` have the same underlying categories.
* In a complete 2-fold Segal space every object has a category of endomorphisms, so every
  1-morphism of the part has one, and it is unique up to tensor equivalence; categories of double
  loops at one object, and categories read at one `w`, are linearly equivalent.
* A category of endomorphisms of `f` is sent by transposition along any right adjoint of `f` in
  the homotopy 2-category onto the 2-morphisms from the identity to the composite of `f` and the
  adjoint, classes to single ones, the unit to the unit and `⊗` to the product of the counit. The
  identity is its own adjoint, and every 1-morphism of the part has both adjoints by cells.
* So a category of endomorphisms of `f` is, classwise, the monoid of points of the internal
  endomorphism algebra `EndR(f)` of the homotopy 2-category.
* In a complete space composition with `f` is one functor. It sends the identity to `f` and acts on
  classes as composition in the homotopy category; composition with an identity changes nothing.
* The maps from a point to the functions from `S` to `S` are the self-maps of `S`, the first factor
  applied last; a category with too many or too few classes of objects will not do.
* Composition with a right adjoint `f^R` of `f` is right adjoint to composition with `f`. A category
  of endomorphisms of `f` is the algebra `f^R ∘ f`, which determines its objects up to isomorphism
  and their products.
* An object of `C` that is not 3-dualizable has nothing over it, nor has a 1-morphism out of one.
* The unit of a category of endomorphisms is the identity, so a category in which all parallel
  morphisms agree is none as soon as the identity has two endomorphisms.
-/

namespace HigherFusion.LoopValuesTests

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  TensorCat

open TensorCat.TCPresentation (homSpaceArrow)

open FurtherNotions.EndAlgebra

section Centre

/-- The Drinfeld centre of `Φ` is the centre of `Φ`. -/
theorem isCentreOf_drinfeldCenter (Φ : FinTensorCat.{0, 0, 1} ℂ) :
    IsCentreOf (DrinfeldCenter Φ.carrier) Φ :=
  IsBraidedEquivalent.refl ℂ _

/-- Being the centre passes along braided equivalences. -/
theorem isCentreOf_of_isBraidedEquivalent {B B' : Type 1} [Category.{0} B] [Preadditive B]
    [Linear ℂ B] [MonoidalCategory B] [BraidedCategory B] [Category.{0} B'] [Preadditive B']
    [Linear ℂ B'] [MonoidalCategory B'] [BraidedCategory B'] {Φ : FinTensorCat.{0, 0, 1} ℂ}
    (e : IsBraidedEquivalent ℂ B' B) (h : IsCentreOf B Φ) : IsCentreOf B' Φ :=
  e.trans h

/-- The spaces of morphisms of a centre are finite-dimensional: complex scalars go to complex
scalars. -/
theorem finite_hom_of_isCentreOf {B : Type 1} [Category.{0} B] [Preadditive B] [Linear ℂ B]
    [MonoidalCategory B] [BraidedCategory B] {Φ : FinTensorCat.{0, 0, 1} ℂ} (h : IsCentreOf B Φ)
    (X Y : B) : Module.Finite ℂ (X ⟶ Y) := by
  obtain ⟨F, _, ⟨_, _, _, -, -⟩, -⟩ := h
  let G : B ⥤ Φ.carrier := F ⋙ DrinfeldCenter.forget Φ.carrier
  have : Module.Finite ℂ (G.obj X ⟶ G.obj Y) := IsLocallyFinite.finite_hom _ _
  exact Module.Finite.of_injective (G.mapLinearMap ℂ) G.map_injective

open TensorCat.VecG groupCohomology groupCohomology.mulAbelianCocycles₃ in
/-- The semion category is the centre of no fusion category. -/
theorem not_isCentreOf_semion (Φ : FinTensorCat.{0, 0, 1} ℂ) (hΦ : IsFusionCat Φ) :
    ¬ IsCentreOf (VecG ℂ (toCocycle semion)) Φ :=
  have := hΦ.1
  not_isBraidedEquivalent_drinfeldCenter_semion Φ.carrier

/-- Vector spaces with their symmetry are the centre of vector spaces. -/
theorem isCentreOf_vect :
    IsCentreOf (FinTensorCat.vect ℂ).carrier (FinTensorCat.vect ℂ) :=
  IsBraidedEquivalent.symm ⟨DrinfeldCenter.forget _, inferInstance,
    ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩, inferInstance⟩

open TensorCat.VecG groupCohomology in
/-- The toric code, graded vector spaces over `ℤ/2 × ℤ/2` with the braiding given by the pairing
of the two factors, is the centre of vector spaces graded by `ℤ/2`. -/
theorem isCentreOf_toricCode :
    IsCentreOf (VecG ℂ (mulAbelianCocycles₃.toCocycle centerToricCocycle))
      (FinTensorCat.vecG ℂ (1 : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)) :=
  isBraidedEquivalent_centerToric

open TensorCat.VecG groupCohomology in
/-- Vector spaces graded by `ℤ/2 × ℤ/2` with the symmetric braiding, as a tensor category the
toric code, are the centre of no fusion category. -/
theorem not_isCentreOf_symmetric (Φ : FinTensorCat.{0, 0, 1} ℂ) (hΦ : IsFusionCat Φ) :
    ¬ IsCentreOf (VecG ℂ (mulAbelianCocycles₃.toCocycle
      (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2 × ZMod 2)) ℂˣ))) Φ := fun h => by
  let g : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (1, 0)
  let X : VecG ℂ (mulAbelianCocycles₃.toCocycle
      (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2 × ZMod 2)) ℂˣ)) := single ℂ _ g
  obtain ⟨f, hf⟩ := h.exists_ne_zero_of_transparent hΦ X (single_simple g) fun Y _ => by
    rw [Centralize, braiding_hom_eq, braiding_hom_eq, mono_comp_mono, id_eq_mono]
    exact mono_congr (fun _ => rfl) fun _ => one_mul _
  exact hf (single_hom_eq_zero (show g ≠ 1 by decide) f)

open FurtherNotions.CentreOrientation in
/-- The braiding of a centre has an orientation: for some fusion category, graded vector spaces of
the group with three elements with a 3-cocycle, the centre with the reversed braiding is not the
centre. -/
theorem exists_not_isCentreOf_reverseBraiding : ∃ Φ : FinTensorCat.{0, 0, 1} ℂ, IsFusionCat Φ ∧
    ¬ @IsCentreOf (DrinfeldCenter Φ.carrier) _ _ _ _ (reverseBraiding _) Φ := by
  have hζ := (Complex.isPrimitiveRoot_exp (3 * 3) (by decide)).isUnit_unit (by decide)
  exact ⟨FinTensorCat.vecG ℂ _, FusTests.isFusionCat_twistedVecG _,
    not_isBraidedEquivalent_reverse hζ.pow_eq_one
      (hζ.pow_ne_one_of_pos_of_lt (by decide) (by decide))
      (hζ.pow_ne_one_of_pos_of_lt (by decide) (by decide))⟩

/-- The centre of a fusion category with a non-degenerate braiding is the Deligne product of that
category and its reverse, as a braided category. -/
theorem exists_isDeligneProduct_of_isCentreOf {B : Type 1} [Category.{0} B] [Preadditive B]
    [Linear ℂ B] [MonoidalCategory B] [BraidedCategory B] {Φ : FinTensorCat.{0, 0, 1} ℂ}
    [BraidedCategory Φ.carrier] [IsFusion ℂ Φ.carrier] (hΦ : HasTrivialMugerCenter Φ.carrier)
    (h : IsCentreOf B Φ) :
    ∃ (T : Φ.carrier × RevBraided Φ.carrier ⥤ B) (_ : T.Monoidal),
      IsDeligneProduct ℂ T ∧ IsProdBraided T :=
  FurtherNotions.CircleModels.exists_isDeligneProduct_of_drinfeldCenter hΦ h.symm

end Centre

section Models

universe v w

variable {C D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (ι : D ⟶ C)

/-- An object lies over the image of every equivalent object. -/
theorem liesOver_objMap_of_isEquivalentObj {x y : (D.obj (1 : ℕ)).Obj}
    (h : IsEquivalentObj (D.obj (1 : ℕ)) x y) : LiesOver ι x (objMap (ι.app (1 : ℕ)) y) :=
  isEquivalentObj_objMap _ h

/-- A 1-morphism lies over the image of every 1-morphism equivalent to it in the space of all
1-morphisms, whatever its ends. -/
theorem arrowLiesOver_objMap_of_isEquivalentObj {a b a' b' : (D.obj (1 : ℕ)).Obj}
    (w : ((D.obj (1 : ℕ)).homSpace a b).Obj) (w' : ((D.obj (1 : ℕ)).homSpace a' b').Obj)
    (h : IsEquivalentObj ((D.obj (1 : ℕ)).curry _⦋1⦌) (objMap (homSpaceArrow _ a b) w)
      (objMap (homSpaceArrow _ a' b') w')) :
    ArrowLiesOver ι w (objMap ((curryMap (ι.app (1 : ℕ))).app (op ⦋1⦌))
      (objMap (homSpaceArrow _ a' b') w')) :=
  isEquivalentObj_objMap _ h

variable (B : Type w) [Category.{v} B]

/-- A model of endomorphisms has a linear equivalence that takes the identity to the unit. -/
theorem exists_linear_equivalence_of_isEndModel [MonoidalCategory B]
    (Y : NUpleSimplicialSpace.{0} 2) (y : Y.Obj)
    (L : (hoCat (Y.homSpace y y) ⥤ B) → Prop) (h : IsEndModel B Y y L) :
    ∃ G, L G ∧ G.IsEquivalence ∧ Nonempty (G.obj (hoCat.mk (Y.idHom y)) ≅ 𝟙_ B) := by
  obtain ⟨c, hc⟩ := h
  have e := (c.unitIso.app (hoCat.mk (idChain _ y ⦋0⦌))).symm
  dsimp only [edgeFunctor, Functor.comp_obj, Functor.const_obj_obj] at e
  rw [hoCat.map_obj_mk, objMap_chainEdge_idChain] at e
  exact ⟨c.realize, hc, c.isEquivalence, ⟨e⟩⟩

/-- Where no equivalence is linear there is no model of double loops. -/
theorem not_isLoopModel_of_forall_not_linear [MonoidalCategory B] [BraidedCategory B]
    (X : NUpleSimplicialSpace.{0} 3) (x : X.Obj)
    (L : (hoCat ((X.homSpace x x).homSpace (X.idHom x) (X.idHom x)) ⥤ B) → Prop)
    (h : ∀ G, G.IsEquivalence → ¬ L G) : ¬ IsLoopModel B X x L :=
  fun ⟨c, hc⟩ => h _ c.isEquivalence hc

/-- Without a symmetric monoidal structure, so without units, nothing has an underlying
category. -/
theorem not_isUnderlyingModel_of_not_isSymmetricMonoidal (h : ¬ IsSymmetricMonoidal D)
    (L : ∀ {x y : (D.obj (1 : ℕ)).Obj} {f f' : ((D.obj (1 : ℕ)).homSpace x y).Obj},
      (hoCat (((D.obj (1 : ℕ)).homSpace x y).homSpace f f') ⥤ B) → Prop)
    (p : ((C.obj (1 : ℕ)).curry _⦋1⦌).Obj) : ¬ IsUnderlyingModel ι B L p :=
  fun ⟨_, _, hu, _⟩ => h hu.1

end Models

section Point

/-- At the point the endomorphisms form the trivial category. -/
theorem isEndModel_trivial (Y : NUpleSimplicialSpace.{0} 2) (y : Y.Obj)
    (hY : ∀ K, Nonempty (Limits.IsTerminal (Y.obj K))) :
    IsEndModel PointModels.Trivial Y y fun _ => True :=
  ⟨PointModels.endComparisons Y y hY, trivial⟩

/-- In a complete 2-fold Segal space every object has a category of endomorphisms. -/
theorem exists_isEndModel (Y : NUpleSimplicialSpace.{0} 2) (hY : IsCompleteNFoldSegal Y)
    (y : Y.Obj) : ∃ (B : Type) (_ : Category.{0} B) (_ : MonoidalCategory B),
      IsEndModel B Y y fun _ => True :=
  have ⟨B, i, j, ⟨c⟩⟩ := exists_endComparisons y hY
  ⟨B, i, j, c, trivial⟩

/-- At the point the double loops form the trivial braided category. -/
theorem isLoopModel_trivial (X : NUpleSimplicialSpace.{0} 3) (x : X.Obj)
    (hX : ∀ K, Nonempty (Limits.IsTerminal (X.obj K))) :
    IsLoopModel PointModels.Trivial X x fun _ => True :=
  ⟨PointModels.loopComparisons X x hX, trivial⟩

/-- At the point two different invertible objects form no category of endomorphisms. -/
theorem not_isEndModel_zmod_two (Y : NUpleSimplicialSpace.{0} 2) (y : Y.Obj)
    (hY : ∀ K, Nonempty (Limits.IsTerminal (Y.obj K))) :
    ¬ IsEndModel (Discrete (Multiplicative (Fin 2))) Y y fun _ => True := by
  rintro ⟨c, -⟩
  have := c.isEquivalence
  have := hoCat.subsingleton_of_isTerminal _ (nonempty_isTerminal_homSpace_obj Y hY y y)
  obtain ⟨a, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage (F := c.realize) ⟨Multiplicative.ofAdd 0⟩
  obtain ⟨b, ⟨j⟩⟩ := Functor.EssSurj.mem_essImage (F := c.realize) ⟨Multiplicative.ofAdd 1⟩
  obtain rfl : a = b := Subsingleton.elim _ _
  exact absurd (congrArg Multiplicative.toAdd (Discrete.eq_of_hom (i.inv ≫ j.hom))) (by decide)

/-- Over the point the trivial category underlies the identity of the unit. -/
theorem isUnderlyingModel_point
    (x : (((Functor.const SegalGamma).obj (NUpleSimplicialSpace.const 3 Δ[0])).obj (1 : ℕ)).Obj) :
    IsUnderlyingModel (𝟙 ((Functor.const SegalGamma).obj (NUpleSimplicialSpace.const 3 Δ[0])))
      PointModels.Trivial (fun _ => True) (objMap (homSpaceArrow _ x x)
        ((((Functor.const SegalGamma).obj (NUpleSimplicialSpace.const 3 Δ[0])).obj (1 : ℕ)).idHom
          x)) :=
  have hA : ∀ K, Nonempty (Limits.IsTerminal ((NUpleSimplicialSpace.const 3
      (Δ[0] : SSet.{0})).obj K)) := fun _ => ⟨SSet.stdSimplex.isTerminalObj₀⟩
  ⟨x, _, isUnitObj_of_isTerminal _ (isSymmetricMonoidal_const_stdSimplex 3) (fun _ => hA) x,
    IsEquivalentObj.refl _ _, _, PointModels.isEquivalence_toTrivial _
      (nonempty_isTerminal_homSpace_obj _ (nonempty_isTerminal_homSpace_obj _ hA x x) _ _),
    trivial⟩

/-- Over the point a category with two non-isomorphic objects underlies nothing. -/
theorem not_isUnderlyingModel_point_bool
    (p : ((((Functor.const SegalGamma).obj (NUpleSimplicialSpace.const 3 Δ[0])).obj
      (1 : ℕ)).curry _⦋1⦌).Obj) :
    ¬ IsUnderlyingModel (𝟙 ((Functor.const SegalGamma).obj (NUpleSimplicialSpace.const 3 Δ[0])))
      (Discrete Bool) (fun _ => True) p := by
  rintro ⟨u, w, -, -, G, hG, -⟩
  have hA : ∀ K, Nonempty (Limits.IsTerminal ((NUpleSimplicialSpace.const 3
      (Δ[0] : SSet.{0})).obj K)) := fun _ => ⟨SSet.stdSimplex.isTerminalObj₀⟩
  have hs := hoCat.subsingleton_of_isTerminal _
    (nonempty_isTerminal_homSpace_obj _ (nonempty_isTerminal_homSpace_obj _ hA u u)
      ((((Functor.const SegalGamma).obj (NUpleSimplicialSpace.const 3 (Δ[0] : SSet.{0}))).obj
        (1 : ℕ)).idHom u) w)
  obtain ⟨a, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage (F := G) ⟨true⟩
  obtain ⟨b, ⟨j⟩⟩ := Functor.EssSurj.mem_essImage (F := G) ⟨false⟩
  obtain rfl : a = b := hs.elim _ _
  exact absurd (Discrete.eq_of_hom (i.inv ≫ j.hom)) Bool.noConfusion

end Point

section Lying

/-- Of two points joined only in the second direction neither lies over the other. -/
theorem not_liesOver_splitPoint :
    ¬ LiesOver (𝟙 PointModels.splitGamma) (PointModels.splitPoint true)
      (PointModels.splitPoint false) :=
  fun h => Bool.noConfusion (congrFun (PointModels.eq_of_isEquivalentObj_splitPoints h) 0)

/-- At the interval one end lies over the other. -/
theorem liesOver_interval :
    LiesOver (𝟙 (constSSetGamma 3 (Δ[1] : SSet.{0}))) (SSet.stdSimplex.obj₀Equiv.symm 0)
      (SSet.stdSimplex.obj₀Equiv.symm 1) :=
  isEquivalentObj_of_nonempty_edge _ ⟨SSet.Edge.mk (SSet.stdSimplex.edge 1 0 1 (by decide))
    (by apply SSet.stdSimplex.obj₀Equiv.injective; decide)
    (by apply SSet.stdSimplex.obj₀Equiv.injective; decide)⟩

/-- The identity of a point of a discrete space does not lie over that of another point. -/
theorem not_arrowLiesOver_discrete_bool :
    ¬ ArrowLiesOver (𝟙 (constSSetGamma 3 (discrete.obj Bool)))
      (((constSSetGamma 3 (discrete.obj Bool)).obj (1 : ℕ)).idHom (show Bool from true))
      (objMap (homSpaceArrow ((constSSetGamma 3 (discrete.obj Bool)).obj (1 : ℕ))
          (show Bool from false) (show Bool from false))
        (((constSSetGamma 3 (discrete.obj Bool)).obj (1 : ℕ)).idHom
          (show Bool from false))) := fun h => by
  have := eq_of_isEquivalentObj_const_discrete (S := Bool) (n := 2) h
  rw [objMap_homSpaceArrow_idHom, objMap_homSpaceArrow_idHom] at this
  exact Bool.noConfusion this

/-- At the interval the identity of one end lies over that of the other. -/
theorem arrowLiesOver_interval :
    ArrowLiesOver (𝟙 (constSSetGamma 3 (Δ[1] : SSet.{0})))
      (((constSSetGamma 3 (Δ[1] : SSet.{0})).obj (1 : ℕ)).idHom
        (SSet.stdSimplex.obj₀Equiv.symm 0))
      (objMap (homSpaceArrow ((constSSetGamma 3 (Δ[1] : SSet.{0})).obj (1 : ℕ))
          (SSet.stdSimplex.obj₀Equiv.symm 1) (SSet.stdSimplex.obj₀Equiv.symm 1))
        (((constSSetGamma 3 (Δ[1] : SSet.{0})).obj (1 : ℕ)).idHom
          (SSet.stdSimplex.obj₀Equiv.symm 1))) := by
  unfold ArrowLiesOver
  rw [objMap_homSpaceArrow_idHom, objMap_homSpaceArrow_idHom]
  exact isEquivalentObj_of_nonempty_edge _ ⟨SSet.Edge.mk (SSet.stdSimplex.edge 1 0 1 (by decide))
    (by apply SSet.stdSimplex.obj₀Equiv.injective; decide)
    (by apply SSet.stdSimplex.obj₀Equiv.injective; decide)⟩

end Lying

section Algebra

/-- The elements of a monoid, read as themselves, are the category of endomorphisms of the object
of its category with one object. -/
theorem isEndModel_monoid (M : Type) [Monoid M] :
    IsEndModel (Discrete M) (MonoidEndomorphisms.space M) (MonoidEndomorphisms.point M)
      fun G => G = MonoidEndomorphisms.realizeEndomorphisms M :=
  MonoidEndomorphisms.exists_endComparisons M

/-- The endomorphisms of the object of a noncommutative monoid are no commutative monoid. -/
theorem not_isEndModel_commMonoid {M N : Type} [Monoid M] [CommMonoid N] {m m' : M}
    (h : m * m' ≠ m' * m)
    (L : (hoCat ((MonoidEndomorphisms.space M).homSpace (MonoidEndomorphisms.point M)
      (MonoidEndomorphisms.point M)) ⥤ Discrete N) → Prop) :
    ¬ IsEndModel (Discrete N) (MonoidEndomorphisms.space M) (MonoidEndomorphisms.point M) L :=
  fun ⟨c, _⟩ => (MonoidEndomorphisms.isEmpty_endComparisons_comm (N := N) h).false c

/-- No model of the endomorphisms of the object of a nontrivial monoid sends all of them to the
unit. -/
theorem not_isEndModel_monoid_one (M : Type) [Monoid M] [Nontrivial M] :
    ¬ IsEndModel (Discrete M) (MonoidEndomorphisms.space M) (MonoidEndomorphisms.point M)
      fun G => ∀ S, (G.obj S).as = 1 := by
  rintro ⟨c, hc⟩
  obtain ⟨m, hm⟩ := exists_ne (1 : M)
  have := c.isEquivalence
  obtain ⟨S, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := c.realize) (⟨m⟩ : Discrete M)
  exact hm ((Discrete.eq_of_hom e.hom).symm.trans (hc S))

open BicharacterLoops

/-- The double loops of the double delooping of a bicharacter are the braided category of the
transposed bicharacter. -/
theorem isLoopModel_bicharacter {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (c : A →+ A →+ B) :
    IsLoopModel (Labelled c.flip) (BicharacterLoops.space c) (BicharacterLoops.point c)
      fun G => G = realizeLoops c.flip :=
  ⟨BicharacterLoops.loopComparisons c, rfl⟩

/-- Read by degree, the double loops of the double delooping of multiplication of integers carry
no braiding in which the generator has a self-braiding other than `1`. -/
theorem not_isLoopModel_intMul (b : ℤ →+ ℤ →+ ℤ) (hb : b 1 1 ≠ 1) :
    ¬ IsLoopModel (Labelled b) (BicharacterLoops.space Bicharacter.intMul)
      (BicharacterLoops.point Bicharacter.intMul) fun G => G = realizeLoops b := fun ⟨c, hc⟩ => by
  obtain ⟨P, Q, hP, hQ, h⟩ := label_braiding_one_one c hc
  exact hb (by simpa [hP, hQ] using h)

/-- The double loops of the double delooping of a bicharacter, read by degree, are also the
endomorphisms of the identity 1-morphism, composition being the addition of degrees. -/
theorem isEndModel_bicharacter {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (c : A →+ A →+ B) :
    IsEndModel (Labelled c.flip) ((BicharacterLoops.space c).homSpace (BicharacterLoops.point c)
      (BicharacterLoops.point c)) ((BicharacterLoops.space c).idHom (BicharacterLoops.point c))
      fun G => G = realizeLoops c.flip :=
  ⟨(BicharacterLoops.comparisons c).toEndComparisons, rfl⟩

/-- No model of the double loops of the double delooping of a bicharacter sends all of them to
degree zero. -/
theorem not_isLoopModel_bicharacter_zero {A B : Type} [AddCommGroup A] [AddCommGroup B]
    [Nontrivial A] (c : A →+ A →+ B) :
    ¬ IsLoopModel (Labelled c.flip) (BicharacterLoops.space c) (BicharacterLoops.point c)
      fun G => ∀ S, (G.obj S).deg = 0 := by
  rintro ⟨C, hC⟩
  obtain ⟨g, hg⟩ := exists_ne (0 : A)
  have := C.isEquivalence
  obtain ⟨S, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := C.realize) (⟨g⟩ : Labelled c.flip)
  exact hg (e.hom.2.symm.trans (hC S))

end Algebra

section Directed

/-- Where there is a 2-morphism from an endomorphism of the unit to the identity and none back,
the category underlying the endomorphism is empty. -/
theorem isUnderlyingModel_idempotent :
    IsUnderlyingModel (𝟙 DirectedUnit.gamma) (Discrete PEmpty.{1}) (fun _ => True)
      (objMap (homSpaceArrow DirectedUnit.space DirectedUnit.unit DirectedUnit.unit)
        DirectedUnit.idempotent) := by
  have hE := DirectedUnit.isEmpty_hoCat_idempotent
  have self : ∀ {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {a b : (D.obj (1 : ℕ)).Obj}
      (w : ((D.obj (1 : ℕ)).homSpace a b).Obj),
      ArrowLiesOver (𝟙 D) w (objMap (homSpaceArrow _ a b) w) :=
    fun {_ _ _} _ => isEquivalentObj_self _ _
  exact ⟨_, DirectedUnit.idempotent, DirectedUnit.isUnitObj_unit, self DirectedUnit.idempotent,
    { obj := fun z => hE.elim z, map := fun {z _} _ => hE.elim z,
      map_id := fun z => hE.elim z, map_comp := fun {z _ _} _ _ => hE.elim z },
    { faithful := ⟨fun {z _} => hE.elim z⟩
      full := ⟨fun {z _} => hE.elim z⟩
      essSurj := ⟨fun Y => Y.as.elim⟩ }, trivial⟩

end Directed

section AlgebraObject

universe v w

section Composition

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 2)} (hX : IsCompleteNFoldSegal X)

include hX

/-- In a complete space composition with `f` is one functor up to isomorphism. -/
theorem exists_isPostcomposition_iff (z : X.Obj) {a b : X.Obj} (f : (X.homSpace a b).Obj) :
    ∃ L : hoCat (X.homSpace z a) ⥤ hoCat (X.homSpace z b),
      ∀ L', IsPostcomposition X z f L' ↔ Nonempty (L ≅ L') :=
  ⟨_, fun _ => exists_witnesses_iff hX f⟩

/-- Composition with `f` sends the identity to `f`. -/
theorem nonempty_obj_idHom_iso_of_isPostcomposition {a b : X.Obj} {f : (X.homSpace a b).Obj}
    {L : hoCat (X.homSpace a a) ⥤ hoCat (X.homSpace a b)} (h : IsPostcomposition X a f L) :
    Nonempty (L.obj (hoCat.mk (X.idHom a)) ≅ hoCat.mk f) := by
  obtain ⟨i⟩ := (exists_witnesses_iff hX f).1 h
  obtain ⟨u⟩ := FurtherTheory.FusionLoops.HigherFusion.nonempty_compFunctor_leftUnit hX (a := a)
    (b := b)
  exact ⟨i.symm.app _ ≪≫ u.app (hoCat.mk f)⟩

/-- Composition with an identity 1-morphism changes nothing. -/
theorem isPostcomposition_idHom (z a : X.Obj) : IsPostcomposition X z (X.idHom a) (𝟭 _) :=
  (exists_witnesses_iff hX _).2
    (FurtherTheory.FusionLoops.HigherFusion.nonempty_compFunctor_rightUnit hX)

/-- Composition with `f` is composition in the homotopy category: `g` first, then `f`. -/
theorem homMk_obj_of_isPostcomposition {z a b : X.Obj} {f : (X.homSpace a b).Obj}
    {L : hoCat (X.homSpace z a) ⥤ hoCat (X.homSpace z b)} (h : IsPostcomposition X z f L)
    (g : (X.homSpace z a).Obj) :
    hoCat.homMk (L.obj (hoCat.mk g)).as = hoCat.homMk g ≫ hoCat.homMk f := by
  obtain ⟨i⟩ := (exists_witnesses_iff hX f).1 h
  exact ((homMk_eq_iff hX).2 ⟨(i.app (hoCat.mk g)).symm⟩).trans
    (FurtherTheory.FusionLoops.HigherFusion.homMk_compFunctor_obj hX (hoCat.mk g) (hoCat.mk f))

end Composition

section Points

variable (B : Type w) [Category.{v} B] [MonoidalCategory B] {M : Type*} [Category* M] {N : Type*}
  [Category* N] {L : M ⥤ N} {R : N ⥤ M} (adj : L ⊣ R) (o : M)

/-- By transposition the maps from `o` to `R (L o)` are the endomorphisms of `L o`. -/
theorem isPointMonoid_iff : IsPointMonoid B adj o ↔ ∃ ψ : B → End (L.obj o),
    Function.Surjective ψ ∧ (∀ x y, ψ x = ψ y ↔ Nonempty (x ≅ y)) ∧ ψ (𝟙_ B) = 1 ∧
      ∀ x y, ψ (x ⊗ y) = ψ x * ψ y := by
  refine ⟨fun ⟨P, hs, hi, h₁, hm⟩ => ⟨fun x => (adj.homEquiv o _).symm (P x), ?_, ?_, ?_, ?_⟩,
    exists_points_of_endMap adj (Iso.refl _)⟩
  · exact (adj.homEquiv o _).symm.surjective.comp hs
  · exact fun x y => (adj.homEquiv o _).symm.injective.eq_iff.trans (hi x y)
  · exact (congrArg _ h₁).trans ((Equiv.symm_apply_eq _).2 (adj.homEquiv_id o).symm)
  · exact fun x y => (congrArg _ (hm x y)).trans ((adj.homEquiv_naturality_right_symm _ _).trans
      (congrArg _ (adj.homEquiv_counit _ _ _).symm))

/-- The endomorphisms of `L o`, under composition, are the maps from `o` to `R (L o)`. -/
theorem isPointMonoid_end : IsPointMonoid (Discrete (End (L.obj o))) adj o :=
  (isPointMonoid_iff _ adj o).2 ⟨Discrete.as, fun f => ⟨⟨f⟩, rfl⟩,
    fun _ _ => ⟨fun h => ⟨Discrete.eqToIso h⟩, fun ⟨i⟩ => Discrete.eq_of_hom i.hom⟩,
    rfl, fun _ _ => rfl⟩

/-- **The algebra of functions.** For the adjunction of `S × -` and `S → -` the maps from a point to
the functions from `S` to `S` are the self-maps of `S`. -/
theorem isPointMonoid_selfMaps (S : Type) :
    IsPointMonoid (Discrete (End S)) (ihom.adjunction S) (𝟙_ (Type)) :=
  (isPointMonoid_iff _ _ _).2 ⟨fun f => (ρ_ S).symm.conj f.as,
    (ρ_ S).symm.conj.surjective.comp fun f => ⟨⟨f⟩, rfl⟩,
    fun _ _ => (ρ_ S).symm.conj.injective.eq_iff.trans
      ⟨fun h => ⟨Discrete.eqToIso h⟩, fun ⟨i⟩ => Discrete.eq_of_hom i.hom⟩,
    map_one (ρ_ S).symm.conj, fun _ _ => map_mul (ρ_ S).symm.conj _ _⟩

/-- The self-maps of a set with two elements, composed in the other order, are not the maps from a
point to the functions from that set to itself. -/
theorem not_isPointMonoid_selfMaps_mop :
    ¬ IsPointMonoid (Discrete (End Bool)ᵐᵒᵖ) (ihom.adjunction Bool) (𝟙_ (Type)) := fun h => by
  obtain ⟨ψ, hs, -, -, hm⟩ := (isPointMonoid_iff _ _ _).1 h
  let c : End Bool := TypeCat.ofHom fun _ => true
  have hc : ∀ f, c * f = c := fun f => rfl
  have key : ∀ g, g * ψ ⟨.op c⟩ = ψ ⟨.op c⟩ := fun g => by
    obtain ⟨⟨f⟩, rfl⟩ := hs g
    exact (hm _ _).symm.trans (congrArg (fun t => ψ ⟨t⟩) (congrArg MulOpposite.op (hc f.unop)))
  let e := ρ_ Bool
  have h := key (e.hom ≫ TypeCat.ofHom not ≫ e.inv)
  have h' := congrArg (fun t : Bool ⊗ 𝟙_ (Type) ⟶ Bool ⊗ 𝟙_ (Type) => e.hom (t (e.inv true))) h
  exact Bool.not_ne_self _ h'

/-- For a set with one element two non-isomorphic objects are too many, for one with two elements
one object is too few. -/
theorem not_isPointMonoid_selfMaps :
    ¬ IsPointMonoid (Discrete (Multiplicative (Fin 2))) (ihom.adjunction PUnit) (𝟙_ (Type)) ∧
      ¬ IsPointMonoid PointModels.Trivial (ihom.adjunction Bool) (𝟙_ (Type)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨ψ, -, hi, -⟩ := (isPointMonoid_iff _ _ _).1 h
    obtain ⟨i⟩ := (hi ⟨Multiplicative.ofAdd 0⟩ ⟨Multiplicative.ofAdd 1⟩).1
      (ConcreteCategory.hom_ext _ _ fun _ => Subsingleton.elim (α := PUnit.{1} × PUnit.{1}) _ _)
    exact absurd (congrArg Multiplicative.toAdd (Discrete.eq_of_hom i.hom)) (by decide)
  · obtain ⟨ψ, hs, -⟩ := (isPointMonoid_iff _ _ _).1 h
    let e := ρ_ Bool
    have key : ∀ g : End (Bool ⊗ 𝟙_ (Type)), g = ψ ⟨1⟩ := fun g => by
      obtain ⟨x, rfl⟩ := hs g
      exact congrArg ψ (Subsingleton.elim _ _)
    have h := (key (𝟙 _)).trans (key (e.hom ≫ TypeCat.ofHom not ≫ e.inv)).symm
    have h' := congrArg (fun t : Bool ⊗ 𝟙_ (Type) ⟶ Bool ⊗ 𝟙_ (Type) => e.hom (t (e.inv true))) h
    exact Bool.noConfusion h'

end Points

section Algebra

section General

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 2)} (hX : IsCompleteNFoldSegal X) {a b : X.Obj}

open FurtherTheory.FusionLoops.BraidedDualizability.Reading in
/-- **The right internal hom.** Let `f` have the right adjoint `r` in a bicategory that receives the
cells of the space, such as its homotopy 2-category. Then composition with `r` is right adjoint to
composition with `f`. -/
theorem exists_adjunction_isPostcomposition {D : Type*} [Bicategory D] (K : Comparison hX D)
    (z : X.Obj) {f : (X.homSpace a b).Obj} {r : (X.homSpace b a).Obj}
    (A : Bicategory.Adjunction ((K.hom a b).obj (hoCat.mk f)) ((K.hom b a).obj (hoCat.mk r))) :
    ∃ (L : hoCat (X.homSpace z a) ⥤ hoCat (X.homSpace z b)) (R : hoCat (X.homSpace z b) ⥤ _),
      IsPostcomposition X z f L ∧ IsPostcomposition X z r R ∧ Nonempty (L ⊣ R) := by
  have := K.full
  have := K.faithful
  let post {c d : X.Obj} (k : hoCat (X.homSpace c d)) :
      K.hom z c ⋙ Bicategory.postcomp (K.obj z) ((K.hom c d).obj k) ≅
        (Prod.sectL (hoCat (X.homSpace z c)) k ⋙ compFunctor hX z c d) ⋙ K.hom z d :=
    NatIso.ofComponents (fun p => (K.compIso p k).symm) fun {p p'} φ => by
      have h := K.compIso_natural φ (𝟙 k)
      rw [CategoryTheory.Functor.map_id, Bicategory.whiskerLeft_id, Category.comp_id] at h
      exact (Iso.comp_inv_eq _).2
        (((Iso.eq_inv_comp _).2 h.symm).trans (Category.assoc _ _ _).symm)
  exact ⟨_, _, (exists_witnesses_iff hX f).2 ⟨Iso.refl _⟩,
    (exists_witnesses_iff hX r).2 ⟨Iso.refl _⟩,
    ⟨(A.postcompAdj (K.obj z)).restrictFullyFaithful (.ofFullyFaithful (K.hom z a))
      (.ofFullyFaithful (K.hom z b)) (post (hoCat.mk f)) (post (hoCat.mk r))⟩⟩

/-- Where composition with `f` has a right adjoint, the algebra of `f` determines the objects up to
isomorphism and their tensor products. -/
theorem exists_map_of_isEndAlgebra {B : Type*} [Category* B] [MonoidalCategory B] {B' : Type*}
    [Category* B'] [MonoidalCategory B'] {f : (X.homSpace a b).Obj} (h : IsEndAlgebra B X f)
    (h' : IsEndAlgebra B' X f) {L : hoCat (X.homSpace a a) ⥤ hoCat (X.homSpace a b)}
    {R : hoCat (X.homSpace a b) ⥤ hoCat (X.homSpace a a)} (adj : L ⊣ R)
    (hL : IsPostcomposition X a f L) :
    ∃ φ : B → B', (∀ y, ∃ x, Nonempty (φ x ≅ y)) ∧
      (∀ x y, Nonempty (φ x ≅ φ y) ↔ Nonempty (x ≅ y)) ∧ Nonempty (φ (𝟙_ B) ≅ 𝟙_ B') ∧
        ∀ x y, Nonempty (φ (x ⊗ y) ≅ φ x ⊗ φ y) := by
  obtain ⟨P, hs, hi, h₁, hm⟩ := h L R adj hL
  obtain ⟨P', hs', hi', h₁', hm'⟩ := h' L R adj hL
  choose φ hφ using fun x => hs' (P x)
  refine ⟨φ, fun y => ?_, fun x y => ?_, (hi' _ _).1 ?_, fun x y => (hi' _ _).1 ?_⟩
  · obtain ⟨x, hx⟩ := hs (P' y)
    exact ⟨x, (hi' _ _).1 ((hφ x).trans hx)⟩
  · rw [← hi', hφ, hφ, hi]
  · rw [hφ, h₁, h₁']
  · rw [hφ, hm, hm', hφ, hφ]

variable (B : Type w) [Category.{v} B] [MonoidalCategory B]

include hX in
/-- The algebra of an identity 1-morphism consists of its endomorphisms. -/
theorem isEndAlgebra_idHom_iff (a : X.Obj) :
    IsEndAlgebra B X (X.idHom a) ↔ IsPointMonoid B Adjunction.id (hoCat.mk (X.idHom a)) := by
  refine ⟨fun h => h _ _ _ (isPostcomposition_idHom hX a a), fun h L R adj hL => ?_⟩
  obtain ⟨i⟩ := nonempty_obj_idHom_iso_of_isPostcomposition hX hL
  exact exists_points_of_endMap adj i ((isPointMonoid_iff B _ _).1 h)

end General

variable (B : Type w) [Category.{v} B] [MonoidalCategory B]

/-- **Endomorphisms by transposition.** A category of endomorphisms of `f` is its algebra. -/
theorem isEndAlgebra_of_isEndModel {X : NUpleSimplicialSpace.{0} 3} (hX : IsCompleteNFoldSegal X)
    {a b : X.Obj} {f : (X.homSpace a b).Obj}
    {L : (hoCat ((X.homSpace a b).homSpace f f) ⥤ B) → Prop}
    (h : IsEndModel B (X.homSpace a b) f L) : IsEndAlgebra B X f :=
  have ⟨c, _⟩ := h
  fun _ _ adj hL => exists_points (n := 0) hX c adj hL

/-- Over the point the trivial category is the algebra of every 1-morphism, and a category with two
non-isomorphic objects is not that of an identity. -/
theorem isEndAlgebra_point (x y : (NUpleSimplicialSpace.const 2 (Δ[0] : SSet.{0})).Obj)
    (f : ((NUpleSimplicialSpace.const 2 (Δ[0] : SSet.{0})).homSpace x y).Obj) :
    IsEndAlgebra PointModels.Trivial (NUpleSimplicialSpace.const 2 Δ[0]) f ∧
      ¬ IsEndAlgebra (Discrete (Multiplicative (Fin 2))) (NUpleSimplicialSpace.const 2 Δ[0])
        (NUpleSimplicialSpace.idHom _ x) := by
  have hA : ∀ K, Nonempty (Limits.IsTerminal ((NUpleSimplicialSpace.const 2
      (Δ[0] : SSet.{0})).obj K)) := fun _ => ⟨SSet.stdSimplex.isTerminalObj₀⟩
  have hs := hoCat.subsingleton_hom_of_isTerminal _ (nonempty_isTerminal_homSpace_obj _ hA x x)
  refine ⟨fun L R adj _ => ⟨fun _ => adj.unit.app _, fun p => ⟨⟨1⟩, (hs _ _).elim _ _⟩,
    fun x y => ⟨fun _ => ⟨Discrete.eqToIso (Subsingleton.elim _ _)⟩, fun _ => rfl⟩, rfl,
    fun _ _ => (hs _ _).elim _ _⟩, fun h => ?_⟩
  obtain ⟨P, -, hi, -⟩ := (isEndAlgebra_idHom_iff (isCompleteNFoldSegal_const_point 2) _ x).1 h
  obtain ⟨i⟩ := (hi ⟨Multiplicative.ofAdd 0⟩ ⟨Multiplicative.ofAdd 1⟩).1 ((hs _ _).elim _ _)
  exact absurd (congrArg Multiplicative.toAdd (Discrete.eq_of_hom i.hom)) (by decide)

end Algebra

end AlgebraObject

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- An object of the part lies over its image. -/
theorem isObjLift_objMap (x : (E.part.obj (1 : ℕ)).Obj) :
    E.IsObjLift x (objMap (E.partι.app (1 : ℕ)) x) :=
  IsEquivalentObj.refl _ _

/-- Two objects of `C` under one object of the part are equivalent. -/
theorem isEquivalentObj_of_isObjLift {x : (E.part.obj (1 : ℕ)).Obj}
    {x' x'' : (C.obj (1 : ℕ)).Obj} (h : E.IsObjLift x x') (h' : E.IsObjLift x x'') :
    IsEquivalentObj (C.obj (1 : ℕ)) x' x'' :=
  isEquivalentObj_trans_of_isCompleteNFoldSegal (E.isPart.1.2 _) (isEquivalentObj_symm h) h'

/-- An object of `C` that is not 3-dualizable has no object of the part over it. -/
theorem not_isObjLift_of_not_isKDualizableObject {x : (E.part.obj (1 : ℕ)).Obj}
    {x' : (C.obj (1 : ℕ)).Obj} (hx : ¬ IsKDualizableObject 3 C x') : ¬ E.IsObjLift x x' :=
  fun h => hx ⟨E.part, E.partι, x, E.isPart.2.1.mono, E.isPart.2.1.2.1.1,
    (isThreeDualizableCategory_iff_isKDualizable E.part).1
      (IsFullyDualizablePart.HasDuals.isThreeDualizableCategory E.isPart.2.1.2), h⟩

/-- Every 1-morphism of the part has a monoidal category of endomorphisms. -/
theorem exists_isEndModel_part {a b : (E.part.obj (1 : ℕ)).Obj}
    (f : ((E.part.obj (1 : ℕ)).homSpace a b).Obj) :
    ∃ (B : Type) (_ : Category.{0} B) (_ : MonoidalCategory B),
      IsEndModel B ((E.part.obj (1 : ℕ)).homSpace a b) f fun _ => True :=
  exists_isEndModel _ (isCompleteNFoldSegal_homSpace (E.isPart.2.1.2.1.2 (1 : ℕ)) a b) f

/-- A value of a fusion category has an object of the part over it. -/
theorem exists_isObjLift_of_isObjValue {Φ : FinTensorCat.{0, 0, 1} ℂ} {x' : (C.obj (1 : ℕ)).Obj}
    (h : E.IsObjValue Φ x') : ∃ x, E.IsObjLift x x' :=
  have ⟨y, _, hy⟩ := h
  ⟨objMap (E.incl.app (1 : ℕ)) y, hy⟩

/-- An arrow of the part lies over its image. -/
theorem isArrowLift_objMap {a b : (E.part.obj (1 : ℕ)).Obj}
    (w : ((E.part.obj (1 : ℕ)).homSpace a b).Obj) :
    E.IsArrowLift w (objMap ((curryMap (E.partι.app (1 : ℕ))).app (op ⦋1⦌))
      (objMap (homSpaceArrow _ a b) w)) :=
  IsEquivalentObj.refl _ _

/-- Two 1-morphisms of `C` under one 1-morphism of the part are equivalent. -/
theorem isEquivalentObj_of_isArrowLift {a b : (E.part.obj (1 : ℕ)).Obj}
    {w : ((E.part.obj (1 : ℕ)).homSpace a b).Obj} {p p' : ((C.obj (1 : ℕ)).curry _⦋1⦌).Obj}
    (h : E.IsArrowLift w p) (h' : E.IsArrowLift w p') :
    IsEquivalentObj ((C.obj (1 : ℕ)).curry _⦋1⦌) p p' :=
  have hC := E.isPart.1.2 (1 : ℕ)
  isEquivalentObj_trans_of_isCompleteNFoldSegal
    (show IsCompleteNFoldSegal ((C.obj (1 : ℕ)).curry.obj (op ⦋1⦌)) from
      ⟨hC.1.curry_obj _, fun _ => hC.2.1 _, fun i => (hC.2.2 i.succ).curry_obj _⟩)
    (isEquivalentObj_symm h) h'

/-- A 1-morphism of `C` whose source is not 3-dualizable has no 1-morphism of the part over it. -/
theorem not_isArrowLift_of_not_isKDualizableObject {a b : (E.part.obj (1 : ℕ)).Obj}
    {w : ((E.part.obj (1 : ℕ)).homSpace a b).Obj} {p : ((C.obj (1 : ℕ)).curry _⦋1⦌).Obj}
    (hp : ¬ IsKDualizableObject 3 C (((C.obj (1 : ℕ)).map
      (CobordismProgram.sourceHom 2).op).app (op ⦋0⦌) p)) :
    ¬ E.IsArrowLift w p := fun h => by
  let s : zeroIndex 3 ⟶ (consFunctor 2).obj (⦋1⦌, zeroIndex 2) :=
    fun _ => SimplexCategory.const ⦋0⦌ _ 0
  let P := objMap (homSpaceArrow (E.part.obj (1 : ℕ)) a b) w
  have hC := E.isPart.1.2 (1 : ℕ)
  refine not_isObjLift_of_not_isKDualizableObject E (x := a) hp ?_
  refine (isEquivalentObj_iff_of_isCompleteNFoldSegal hC _ _).2 ?_
  have e₁ := congrArg (SSet.mapπ₀ ((C.obj (1 : ℕ)).map s.op))
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal
      (show IsCompleteNFoldSegal ((C.obj (1 : ℕ)).curry.obj (op ⦋1⦌)) from
        ⟨hC.1.curry_obj _, fun _ => hC.2.1 _, fun i => (hC.2.2 i.succ).curry_obj _⟩) _ _).1 h)
  refine Eq.trans ?_ ((SSet.mapπ₀_mk _ _).symm.trans (e₁.trans (SSet.mapπ₀_mk _ _)))
  have e₂ : SSet.π₀.mk (((E.part.obj (1 : ℕ)).map s.op).app (op ⦋0⦌) P) = SSet.π₀.mk a := by
    let t : zeroIndex 3 ⟶ (consFunctor 2).obj (⦋0⦌, zeroIndex 2) :=
      Fin.cases (𝟙 ⦋0⦌) fun _ => 𝟙 ⦋0⦌
    have h := congrArg (SSet.mapπ₀ ((E.part.obj (1 : ℕ)).map t.op))
      (π₀_mk_source_homSpaceFst (X := E.part.obj (1 : ℕ)) (x := a) (y := b) (zeroIndex 2) w)
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
    have hmap : ∀ {A B D : Fin 3 → SimplexCategory} (φ : A ⟶ B) (ψ : B ⟶ D)
        (z : ((E.part.obj (1 : ℕ)).obj (op D)) _⦋0⦌),
        ((E.part.obj (1 : ℕ)).map φ.op).app (op ⦋0⦌)
            (((E.part.obj (1 : ℕ)).map ψ.op).app (op ⦋0⦌) z) =
          ((E.part.obj (1 : ℕ)).map (φ ≫ ψ).op).app (op ⦋0⦌) z := fun φ ψ z =>
      (ConcreteCategory.congr_hom (NatTrans.congr_app
        ((E.part.obj (1 : ℕ)).map_comp ψ.op φ.op) (op ⦋0⦌)) z).symm
    rw [hmap, hmap, hom_zeroIndex_ext (t ≫ toZero _) (𝟙 (zeroIndex 3))] at h
    have hs : t ≫ (consFunctor 2).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ 0, 𝟙 (zeroIndex 2)) :
        ((⦋0⦌, zeroIndex 2) : SimplexCategory × (Fin 2 → SimplexCategory)) ⟶
          (⦋1⦌, zeroIndex 2)) = s :=
      funext fun i => (SimplexCategory.eq_const_of_zero _).trans (by fin_cases i <;> rfl)
    rw [hs] at h
    exact h.trans (congrArg SSet.π₀.mk (ConcreteCategory.congr_hom
      (NatTrans.congr_app ((E.part.obj (1 : ℕ)).map_id _) (op ⦋0⦌)) a))
  exact ((SSet.mapπ₀_mk _ _).symm.trans ((congrArg (SSet.mapπ₀
      ((E.partι.app (1 : ℕ)).app (op (zeroIndex 3)))) e₂.symm).trans (SSet.mapπ₀_mk _ _))).trans
    (congrArg SSet.π₀.mk (ConcreteCategory.congr_hom (NatTrans.congr_app
      ((E.partι.app (1 : ℕ)).naturality s.op) (op ⦋0⦌)) P))

universe v w

variable (B : Type w) [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]

/-- The unit of the category of endomorphisms corresponds to the identity. -/
theorem exists_realize_idHom_iso_unit [MonoidalPreadditive B] [MonoidalLinear ℂ B]
    {a b : (E.part.obj (1 : ℕ)).Obj}
    (f : ((E.part.obj (1 : ℕ)).homSpace a b).Obj) (h : E.IsEndCategory B f) :
    ∃ G : hoCat (((E.part.obj (1 : ℕ)).homSpace a b).homSpace f f) ⥤ B,
      G.IsEquivalence ∧ Nonempty (G.obj (hoCat.mk (((E.part.obj (1 : ℕ)).homSpace a b).idHom f)) ≅
        𝟙_ B) := by
  obtain ⟨-, c, -⟩ := h
  refine ⟨c.realize, c.isEquivalence, ⟨?_⟩⟩
  have e := (c.unitIso.app (hoCat.mk (idChain _ f ⦋0⦌))).symm
  dsimp only [edgeFunctor, Functor.comp_obj, Functor.const_obj_obj] at e
  rw [hoCat.map_obj_mk, objMap_chainEdge_idChain] at e
  exact e

/-- Being the category of endomorphisms passes along tensor equivalences. -/
theorem isEndCategory_of_isTensorEquivalent [MonoidalPreadditive B] [MonoidalLinear ℂ B]
    {B' : Type w} [Category.{v} B'] [Preadditive B'] [Linear ℂ B'] [MonoidalCategory B']
    [MonoidalPreadditive B'] [MonoidalLinear ℂ B'] (e : IsTensorEquivalent ℂ B B')
    {a b : (E.part.obj (1 : ℕ)).Obj} {f : ((E.part.obj (1 : ℕ)).homSpace a b).Obj}
    (h : E.IsEndCategory B f) : E.IsEndCategory B' f := by
  obtain ⟨H, _, ⟨_, _, -⟩, _⟩ := e
  obtain ⟨-, c, hc⟩ := h
  exact (isEndCategory_iff E).2 ⟨c.push H, fun z {g h} η θ hθ => by
    change H.map (c.realize.map θ) = z • H.map (c.realize.map η)
    rw [hc z η θ hθ, Functor.map_smul]⟩

/-- Being the category of double loops passes along braided tensor equivalences. -/
theorem isLoopCategory_of_isBraidedEquivalent [BraidedCategory B] {B' : Type w} [Category.{v} B']
    [Preadditive B'] [Linear ℂ B'] [MonoidalCategory B'] [BraidedCategory B']
    (e : IsBraidedEquivalent ℂ B B') {x : (E.part.obj (1 : ℕ)).Obj} (h : E.IsLoopCategory B x) :
    E.IsLoopCategory B' x := by
  obtain ⟨H, _, ⟨_, _, -⟩, _⟩ := e
  obtain ⟨c, hc⟩ := h
  exact ⟨c.push H, fun z {g h} η θ hθ => by
    change H.map (c.realize.map θ) = z • H.map (c.realize.map η)
    rw [hc z η θ hθ, Functor.map_smul]⟩

/-- A category in which all parallel morphisms agree is no category of endomorphisms of a
1-morphism whose identity has two endomorphisms. -/
theorem not_isEndCategory_of_subsingleton [MonoidalPreadditive B] [MonoidalLinear ℂ B]
    [∀ X Y : B, Subsingleton (X ⟶ Y)]
    {a b : (E.part.obj (1 : ℕ)).Obj} (f : ((E.part.obj (1 : ℕ)).homSpace a b).Obj)
    (hf : ∃ η : hoCat.mk (((E.part.obj (1 : ℕ)).homSpace a b).idHom f) ⟶
      hoCat.mk (((E.part.obj (1 : ℕ)).homSpace a b).idHom f), η ≠ 𝟙 _) :
    ¬ E.IsEndCategory B f := by
  rintro ⟨-, c, -⟩
  have := c.isEquivalence
  obtain ⟨η, hη⟩ := hf
  exact hη (c.realize.map_injective (Subsingleton.elim _ _))

/-- A category of double loops is in particular the category of endomorphisms of the identity. -/
theorem isEndCategory_idHom_of_isLoopCategory [MonoidalPreadditive B] [MonoidalLinear ℂ B]
    [BraidedCategory B]
    {x : (E.part.obj (1 : ℕ)).Obj} (h : E.IsLoopCategory B x) :
    E.IsEndCategory B ((E.part.obj (1 : ℕ)).idHom x) :=
  have ⟨c, hc⟩ := h
  (isEndCategory_iff E).2 ⟨c.toEndComparisons, hc⟩

/-- A category in which all parallel morphisms agree is no category of endomorphisms of an
identity that has two endomorphisms of its identity. -/
theorem not_isLoopCategory_of_subsingleton [BraidedCategory B] [∀ X Y : B, Subsingleton (X ⟶ Y)]
    (x : (E.part.obj (1 : ℕ)).Obj)
    (hx : ∃ η : hoCat.mk (((E.part.obj (1 : ℕ)).homSpace x x).idHom ((E.part.obj (1 : ℕ)).idHom x))
        ⟶ hoCat.mk (((E.part.obj (1 : ℕ)).homSpace x x).idHom ((E.part.obj (1 : ℕ)).idHom x)),
      η ≠ 𝟙 _) :
    ¬ E.IsLoopCategory B x := fun h => by
  have : MonoidalPreadditive B := ⟨fun {_ _ _} => Subsingleton.elim _ _,
    fun {_ _ _} => Subsingleton.elim _ _, fun {_ _ _} _ _ => Subsingleton.elim _ _,
    fun {_ _ _} _ _ => Subsingleton.elim _ _⟩
  have : MonoidalLinear ℂ B := ⟨fun _ {_ _} _ _ => Subsingleton.elim _ _,
    fun _ {_ _} _ _ => Subsingleton.elim _ _⟩
  exact not_isEndCategory_of_subsingleton E B _ hx (isEndCategory_idHom_of_isLoopCategory E B h)

omit [MonoidalCategory B] in
/-- A category linearly equivalent to one underlying a 1-morphism underlies it. -/
theorem isUnderlyingCategory_of_equivalence {p : ((C.obj (1 : ℕ)).curry _⦋1⦌).Obj}
    {B' : Type w} [Category.{v} B'] [Preadditive B'] [Linear ℂ B'] (F : B ⥤ B') [F.IsEquivalence]
    [F.Additive] [F.Linear ℂ] (h : E.IsUnderlyingCategory B p) : E.IsUnderlyingCategory B' p := by
  obtain ⟨u, w, hu, hw, G, hG, hlin⟩ := h
  exact ⟨u, w, hu, hw, G ⋙ F, inferInstance, fun z {g h} η θ hθ => by
    simp only [Functor.comp_map, hlin z η θ hθ, Functor.map_smul]⟩

omit [MonoidalCategory B] in
/-- The category underlying the image of an endomorphism of a unit is the category of morphisms
from the identity into it. -/
theorem isUnderlyingCategory_objMap {u : (E.part.obj (1 : ℕ)).Obj}
    (hu : IsUnitObj E.part u) (w : ((E.part.obj (1 : ℕ)).homSpace u u).Obj)
    (G : hoCat (((E.part.obj (1 : ℕ)).homSpace u u).homSpace ((E.part.obj (1 : ℕ)).idHom u) w) ⥤ B)
    [G.IsEquivalence] (hlin : E.PreservesScalarMultiples G) :
    E.IsUnderlyingCategory B (objMap ((curryMap (E.partι.app (1 : ℕ))).app (op ⦋1⦌))
      (objMap (homSpaceArrow _ u u) w)) :=
  ⟨u, w, hu, isArrowLift_objMap E w, G, inferInstance, hlin⟩

section Uniqueness

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)
  {B : Type w} [Category.{v} B] [Preadditive B] [Linear ℂ B]
  {B' : Type w} [Category.{v} B'] [Preadditive B'] [Linear ℂ B']

section Same

variable [MonoidalCategory B] [MonoidalCategory B'] [Limits.HasBinaryBiproducts B]

/-- A 1-morphism of the part has one category of endomorphisms up to tensor equivalence, among
those with biproducts, the chains of a complete fold Segal space being Segal. -/
theorem isTensorEquivalent_of_isEndCategory [MonoidalPreadditive B] [MonoidalLinear ℂ B]
    [MonoidalPreadditive B'] [MonoidalLinear ℂ B'] {a b : (E.part.obj (1 : ℕ)).Obj}
    {f : ((E.part.obj (1 : ℕ)).homSpace a b).Obj}
    (h : E.IsEndCategory B f) (h' : E.IsEndCategory B' f) : IsTensorEquivalent ℂ B B' := by
  have hS := isSegalChains f (isCompleteNFoldSegal_homSpace (E.isPart.2.1.2.1.2 (1 : ℕ)) a b)
  obtain ⟨-, c, hc⟩ := h
  obtain ⟨-, c', hc'⟩ := h'
  have : c.realize.IsEquivalence := c.isEquivalence
  have : c'.realize.IsEquivalence := c'.isEquivalence
  have : c.toReading.realize.IsEquivalence := c.isEquivalence
  obtain ⟨hadd, hlin⟩ := ScalarsTests.additive_and_linear_inv_comp E hc hc'
  have : (EndReading.functor c.toReading c'.toReading).IsEquivalence :=
    inferInstanceAs (c.realize.inv ⋙ c'.realize).IsEquivalence
  exact ⟨EndReading.functor c.toReading c'.toReading,
    EndReading.functorMonoidal c.toReading c'.toReading hS,
    ⟨hadd, hlin, inferInstance, inferInstance, inferInstance⟩, inferInstance⟩

/-- Two categories of double loops at one object are linearly equivalent, the unit to the unit. -/
theorem exists_linear_equivalence_of_isLoopCategory [BraidedCategory B] [BraidedCategory B']
    {x : (E.part.obj (1 : ℕ)).Obj} (h : E.IsLoopCategory B x) (h' : E.IsLoopCategory B' x) :
    ∃ H : B ⥤ B', H.IsEquivalence ∧ H.Additive ∧ Functor.Linear ℂ H := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  have : c.realize.IsEquivalence := c.isEquivalence
  have : c'.realize.IsEquivalence := c'.isEquivalence
  exact ⟨c.realize.inv ⋙ c'.realize, inferInstance,
    ScalarsTests.additive_and_linear_inv_comp E hc hc'⟩

/-- The category of double loops at an object is unique up to braided linear equivalence. -/
theorem isBraidedEquivalent_of_isLoopCategory [MonoidalPreadditive B] [MonoidalLinear ℂ B]
    [MonoidalPreadditive B'] [MonoidalLinear ℂ B'] [BraidedCategory B] [BraidedCategory B']
    {x : (E.part.obj (1 : ℕ)).Obj} (h : E.IsLoopCategory B x) (h' : E.IsLoopCategory B' x) :
    IsBraidedEquivalent ℂ B B' := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  obtain ⟨H, hHb, hHe, ⟨α⟩⟩ :=
    exists_braidedEquivalence_of_loopComparisons (E.isPart.2.1.2.1.2 (1 : ℕ)) x c c'
  have : c.realize.IsEquivalence := c.isEquivalence
  have : c'.realize.IsEquivalence := c'.isEquivalence
  obtain ⟨hadd, hlin⟩ := ScalarsTests.additive_and_linear_inv_comp E hc hc'
  let i : c.realize.inv ⋙ c'.realize ≅ H :=
    Functor.isoWhiskerLeft c.realize.inv α.symm ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight c.realize.asEquivalence.counitIso H ≪≫ H.leftUnitor
  have : H.Additive := Functor.additive_of_iso i
  have : Functor.Linear ℂ H := Functor.linear_of_iso (R := ℂ) i
  exact ⟨H, hHb, ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩, hHe⟩

end Same

/-- Categories read at one `w` are linearly equivalent. -/
theorem exists_linear_equivalence_of_hom [Limits.HasBinaryBiproducts B]
    {u : (E.part.obj (1 : ℕ)).Obj} {w : ((E.part.obj (1 : ℕ)).homSpace u u).Obj}
    {G : hoCat (((E.part.obj (1 : ℕ)).homSpace u u).homSpace ((E.part.obj (1 : ℕ)).idHom u) w) ⥤ B}
    {G' : hoCat (((E.part.obj (1 : ℕ)).homSpace u u).homSpace ((E.part.obj (1 : ℕ)).idHom u) w) ⥤
      B'}
    [G.IsEquivalence] [G'.IsEquivalence] (h : E.PreservesScalarMultiples G)
    (h' : E.PreservesScalarMultiples G') :
    ∃ H : B ⥤ B', H.IsEquivalence ∧ H.Additive ∧ Functor.Linear ℂ H :=
  ⟨G.inv ⋙ G', inferInstance, ScalarsTests.additive_and_linear_inv_comp E h h'⟩

/-- A category in which all parallel morphisms agree is the category of endomorphisms of no `f`
that has one in which the unit has two endomorphisms. -/
theorem not_isEndCategory_of_isEndCategory [MonoidalCategory B] [MonoidalCategory B']
    [MonoidalPreadditive B] [MonoidalLinear ℂ B] [MonoidalPreadditive B'] [MonoidalLinear ℂ B']
    [Nontrivial (End (𝟙_ B))] [∀ X Y : B', Subsingleton (X ⟶ Y)]
    {a b : (E.part.obj (1 : ℕ)).Obj} {f : ((E.part.obj (1 : ℕ)).homSpace a b).Obj}
    (h : E.IsEndCategory B f) : ¬ E.IsEndCategory B' f := by
  refine not_isEndCategory_of_subsingleton E B' f ?_
  obtain ⟨G, hG, ⟨e⟩⟩ := exists_realize_idHom_iso_unit E B f h
  obtain ⟨m, hm⟩ := exists_ne (1 : End (𝟙_ B))
  refine ⟨G.preimage (e.hom ≫ m ≫ e.inv), fun hη => hm ?_⟩
  have := congrArg G.map hη
  rw [G.map_preimage, G.map_id] at this
  have := congrArg (fun t => e.inv ≫ t ≫ e.hom) this
  simpa using this

end Uniqueness

/-- **The endomorphisms of a regular module category.** A fusion category `Φ`, as a module category
over itself, has a value and over it a 1-morphism of the part whose categories of endomorphisms are
those linearly tensor equivalent to `Φ`. -/
theorem exists_isEndCategory_regular_iff {Φ : FinTensorCat.{0, 0, 1} ℂ} (hΦ : IsFusionCat Φ) :
    ∃ p, E.IsArrowValue (regularFromVect Φ) p ∧
      ∃ (a b : (E.part.obj (1 : ℕ)).Obj) (f : ((E.part.obj (1 : ℕ)).homSpace a b).Obj),
        E.IsArrowLift f p ∧ ∀ (B : Type 1) [Category.{0} B] [Preadditive B] [Linear ℂ B]
          [MonoidalCategory B] [MonoidalPreadditive B] [MonoidalLinear ℂ B],
          E.IsEndCategory B f ↔ IsTensorEquivalent ℂ Φ.carrier B := by
  have := hΦ.1
  obtain ⟨p, hp, -⟩ := FusTests.exists_isArrowValue E FusTests.isFusionCat_vect hΦ
    (regularFromVect Φ) (inferInstanceAs (IsSemisimple Φ.carrier))
  obtain ⟨a, b, f, hf, c, hc⟩ := FurtherTheory.exists_linear_endComparisons_regular E
    (FusTests.isRegularModule_regularFromVect Φ) hp
  have h : E.IsEndCategory Φ.carrier f := (isEndCategory_iff E).2 ⟨c, hc⟩
  exact ⟨p, hp, a, b, f, hf, fun B => ⟨isTensorEquivalent_of_isEndCategory E h,
    fun e => isEndCategory_of_isTensorEquivalent E _ e h⟩⟩

/-- **The double loops at a fusion category.** Over every value of a fusion category `Φ` lies an
object of the part whose categories of double loops are the centres of `Φ`. -/
theorem exists_isLoopCategory_iff_isCentreOf {Φ : FinTensorCat.{0, 0, 1} ℂ} (hΦ : IsFusionCat Φ)
    {p : (C.obj (1 : ℕ)).Obj} (hp : E.IsObjValue Φ p) :
    ∃ x : (E.part.obj (1 : ℕ)).Obj, E.IsObjLift x p ∧ ∀ (B : Type 1) [Category.{0} B]
      [Preadditive B] [Linear ℂ B] [MonoidalCategory B] [MonoidalPreadditive B] [MonoidalLinear ℂ B]
      [BraidedCategory B], E.IsLoopCategory B x ↔ IsCentreOf B Φ := by
  have := hΦ.1
  have := Limits.HasFiniteBiproducts.of_hasFiniteProducts (C := Φ.carrier)
  have : Limits.HasFiniteBiproducts (DrinfeldCenter Φ.carrier) :=
    CenterBiproduct.hasFiniteBiproducts
  have := Limits.hasBinaryBiproducts_of_finite_biproducts (DrinfeldCenter Φ.carrier)
  obtain ⟨x, hx, h⟩ := FurtherTheory.exists_isLoopCategory_drinfeldCenter E hp
  exact ⟨x, hx, fun B => ⟨fun hB => (isBraidedEquivalent_of_isLoopCategory E h hB).symm,
    fun hB => isLoopCategory_of_isBraidedEquivalent E _ hB.symm h⟩⟩

/-- Scalars separate the endomorphisms of the identity of the unit: a category in which all parallel
morphisms agree is neither its category of endomorphisms nor the double loops at the unit. -/
theorem not_isEndCategory_unit_of_subsingleton [MonoidalPreadditive B] [MonoidalLinear ℂ B]
    [BraidedCategory B] [∀ X Y : B, Subsingleton (X ⟶ Y)] (e : (E.part.obj (0 : ℕ)).Obj) :
    ¬ E.IsEndCategory B ((E.part.obj (1 : ℕ)).idHom
        (objMap (E.part.map (SegalGamma.unitHom (1 : ℕ))) e)) ∧
      ¬ E.IsLoopCategory B (objMap (E.part.map (SegalGamma.unitHom (1 : ℕ))) e) := by
  have hne := fun (k : ((E.part.obj (1 : ℕ)).homSpace _ _).Obj)
      (v : hoCat
        (((E.part.obj (1 : ℕ)).homSpace (objMap (E.part.map (SegalGamma.unitHom (1 : ℕ))) e)
        (objMap (E.part.map (SegalGamma.unitHom (1 : ℕ))) e)).homSpace k k))
      (h : ¬ E.IsScalarMultiple 0 (𝟙 v) (𝟙 v)) => show ∃ η : v ⟶ v, η ≠ 𝟙 v from
    have ⟨η, hη⟩ := ScalarsTests.exists_isScalarMultiple E 0 (𝟙 v)
    ⟨η, fun he => h (Eq.mp (congrArg (E.IsScalarMultiple 0 (𝟙 v)) he) hη)⟩
  have h := hne _ _ (ScalarsTests.not_isScalarMultiple_self_unit E e (zero_ne_one (α := ℂ)))
  exact ⟨not_isEndCategory_of_subsingleton E B _ h, not_isLoopCategory_of_subsingleton E B _ h⟩

section Transposition

open CobordismLurie

open scoped CategoryTheory.Bicategory

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)
variable (B : Type w) [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [MonoidalPreadditive B] [MonoidalLinear ℂ B]

/-- Transposition along a right adjoint `r` of `f` identifies the classes of a category of
endomorphisms of `f` with the 2-morphisms from the identity to `f ≫ r`, the unit with the unit and
`⊗` with the product given by the counit, the first factor in the first slot. -/
theorem exists_transposition_of_isEndCategory
    {a b : HomotopyBicategory (E.part.obj (1 : ℕ)) (E.isPart.2.1.2.1.2 (1 : ℕ)).1}
    {f : ((E.part.obj (1 : ℕ)).homSpace a.obj b.obj).Obj} (h : E.IsEndCategory B f)
    {F : a ⟶ b} (hF : F = HomotopyBicategory.homMk f) {r : b ⟶ a}
    (adj : Bicategory.Adjunction F r) :
    ∃ T : B → (𝟙 a ⟶ F ≫ r),
      Function.Surjective T ∧ (∀ x y, T x = T y ↔ Nonempty (x ≅ y)) ∧
        T (𝟙_ B) = adj.unit ∧
        ∀ x y, T (x ⊗ y) = FurtherTheory.internalEndProduct adj (T x) (T y) := by
  subst hF
  obtain ⟨-, c, -⟩ := h
  exact FurtherTheory.exists_transposed adj
    (FurtherTheory.exists_twoCellMap (E.isPart.2.1.2.1.2 (1 : ℕ)) c)

open scoped MonObj in
/-- The classes of a category of endomorphisms of `f` are the points of the internal endomorphism
algebra `EndR(f)`, the composite of `f` and its right adjoint: the unit is the unit and `⊗` the
product of points. -/
theorem exists_points_rightInternalEnd_of_isEndCategory
    {a b : HomotopyBicategory (E.part.obj (1 : ℕ)) (E.isPart.2.1.2.1.2 (1 : ℕ)).1}
    {f : ((E.part.obj (1 : ℕ)).homSpace a.obj b.obj).Obj} (h : E.IsEndCategory B f)
    {F : a ⟶ b} (hF : F = HomotopyBicategory.homMk f) [(Bicategory.postcomp a F).IsLeftAdjoint] :
    ∃ T : B → (𝟙_ (a ⟶ a) ⟶ (Bicategory.rightInternalEnd F).X),
      Function.Surjective T ∧ (∀ x y, T x = T y ↔ Nonempty (x ≅ y)) ∧
        T (𝟙_ B) = η[(Bicategory.rightInternalEnd F).X] ∧
        ∀ x y, T (x ⊗ y) = (MonoidalCategory.leftUnitor (𝟙_ (a ⟶ a))).inv ≫ (T x ⊗ₘ T y) ≫
          μ[(Bicategory.rightInternalEnd F).X] := by
  subst hF
  obtain ⟨-, c, -⟩ := h
  exact FurtherTheory.exists_points_rightInternalEnd
    (FurtherTheory.exists_twoCellMap (E.isPart.2.1.2.1.2 (1 : ℕ)) c)

/-- The identity being its own adjoint, the endomorphisms of an identity are, classwise, the
2-morphisms from the identity to its square, the unit the inverse unitor. -/
theorem exists_transposition_idHom_of_isEndCategory
    {a : HomotopyBicategory (E.part.obj (1 : ℕ)) (E.isPart.2.1.2.1.2 (1 : ℕ)).1}
    (h : E.IsEndCategory B ((E.part.obj (1 : ℕ)).idHom a.obj)) :
    ∃ T : B → (𝟙 a ⟶ 𝟙 a ≫ 𝟙 a),
      Function.Surjective T ∧ (∀ x y, T x = T y ↔ Nonempty (x ≅ y)) ∧
        T (𝟙_ B) = (Bicategory.rightUnitor (𝟙 a)).inv :=
  have ⟨T, h₁, h₂, h₃, _⟩ := exists_transposition_of_isEndCategory E B h (F := 𝟙 a)
    (congrArg HomotopyBicategory.homMk (HomotopyBicategory.arrow_id a))
    (Bicategory.Adjunction.id a)
  ⟨T, h₁, h₂, h₃⟩

/-- Every 1-morphism of the part has a right and a left adjoint in the part. -/
theorem hasAdjointCells_part
    (w : OneMorphism (E.part.obj (1 : ℕ))) :
    HasRightAdjointCell (E.part.obj (1 : ℕ)) w ∧ HasLeftAdjointCell (E.part.obj (1 : ℕ)) w :=
  have h := E.isPart.2.1.2.2.2 1 one_pos (by norm_num) w
  ⟨h.2, h.1⟩

end Transposition

section Linked

/-- **Objects over objects.** One end of an interval lies over the other, and of two points joined
only in the second direction neither does; every object of the part lies over its image. -/
theorem liesOver_and_isObjLift :
    (LiesOver (𝟙 (constSSetGamma 3 (Δ[1] : SSet.{0}))) (SSet.stdSimplex.obj₀Equiv.symm 0)
        (SSet.stdSimplex.obj₀Equiv.symm 1) ∧
      ¬ LiesOver (𝟙 PointModels.splitGamma) (PointModels.splitPoint true)
        (PointModels.splitPoint false)) ∧
    ∀ {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)
      (x : (E.part.obj (1 : ℕ)).Obj), E.IsObjLift x (objMap (E.partι.app (1 : ℕ)) x) :=
  ⟨⟨liesOver_interval, not_liesOver_splitPoint⟩, fun E => isObjLift_objMap E⟩

/-- **1-morphisms over 1-morphisms.** The identity of one end of an interval lies over that of the
other, the identity of a point of a discrete space not over that of another point; every
1-morphism of the part lies over its image. -/
theorem arrowLiesOver_and_isArrowLift :
    (ArrowLiesOver (𝟙 (constSSetGamma 3 (Δ[1] : SSet.{0})))
        (((constSSetGamma 3 (Δ[1] : SSet.{0})).obj (1 : ℕ)).idHom
          (SSet.stdSimplex.obj₀Equiv.symm 0))
        (objMap (homSpaceArrow ((constSSetGamma 3 (Δ[1] : SSet.{0})).obj (1 : ℕ))
            (SSet.stdSimplex.obj₀Equiv.symm 1) (SSet.stdSimplex.obj₀Equiv.symm 1))
          (((constSSetGamma 3 (Δ[1] : SSet.{0})).obj (1 : ℕ)).idHom
            (SSet.stdSimplex.obj₀Equiv.symm 1))) ∧
      ¬ ArrowLiesOver (𝟙 (constSSetGamma 3 (discrete.obj Bool)))
        (((constSSetGamma 3 (discrete.obj Bool)).obj (1 : ℕ)).idHom (show Bool from true))
        (objMap (homSpaceArrow ((constSSetGamma 3 (discrete.obj Bool)).obj (1 : ℕ))
            (show Bool from false) (show Bool from false))
          (((constSSetGamma 3 (discrete.obj Bool)).obj (1 : ℕ)).idHom
            (show Bool from false)))) ∧
    ∀ {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)
      {a b : (E.part.obj (1 : ℕ)).Obj} (w : ((E.part.obj (1 : ℕ)).homSpace a b).Obj),
      E.IsArrowLift w (objMap ((curryMap (E.partι.app (1 : ℕ))).app (op ⦋1⦌))
        (objMap (homSpaceArrow _ a b) w)) :=
  ⟨⟨arrowLiesOver_interval, not_arrowLiesOver_discrete_bool⟩, fun E => isArrowLift_objMap E⟩

open BicharacterLoops in
/-- **Double loops.** Those of the double delooping of a bicharacter are the braided category of
the transposed bicharacter, read by degree; at an object of the part they are the endomorphisms of
its identity, the braiding forgotten. -/
theorem isLoopModel_and_isLoopCategory :
    (∀ {A B : Type} [AddCommGroup A] [AddCommGroup B] (c : A →+ A →+ B),
      IsLoopModel (Labelled c.flip) (BicharacterLoops.space c) (BicharacterLoops.point c)
        fun G => G = realizeLoops c.flip) ∧
    ∀ {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C) (B : Type)
      [Category.{0} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B] [MonoidalPreadditive B]
      [MonoidalLinear ℂ B] [BraidedCategory B] {x : (E.part.obj (1 : ℕ)).Obj},
      E.IsLoopCategory B x → E.IsEndCategory B ((E.part.obj (1 : ℕ)).idHom x) :=
  ⟨isLoopModel_bicharacter, fun E B => isEndCategory_idHom_of_isLoopCategory E B⟩

open BicharacterLoops in
/-- **Double loops are read linearly.** Where no functor counts as linear there is no model of
them; at an object of the part any two categories of double loops are linearly equivalent. -/
theorem not_isLoopModel_and_isLoopCategory :
    ¬ IsLoopModel (Labelled Bicharacter.intMul.flip) (BicharacterLoops.space Bicharacter.intMul)
        (BicharacterLoops.point Bicharacter.intMul) ⊥ ∧
    ∀ {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C) {B B' : Type}
      [Category.{0} B] [Preadditive B] [Linear ℂ B] [Category.{0} B'] [Preadditive B']
      [Linear ℂ B'] [MonoidalCategory B] [MonoidalCategory B'] [Limits.HasBinaryBiproducts B]
      [BraidedCategory B] [BraidedCategory B'] {x : (E.part.obj (1 : ℕ)).Obj},
      E.IsLoopCategory B x → E.IsLoopCategory B' x →
        ∃ H : B ⥤ B', H.IsEquivalence ∧ H.Additive ∧ Functor.Linear ℂ H :=
  ⟨fun ⟨_, h⟩ => h, fun E => exists_linear_equivalence_of_isLoopCategory E⟩

/-- **Underlying categories: the direction.** An endomorphism of the unit with a 2-morphism to the
identity and none back has an empty underlying category; equivalent 1-morphisms of `C` have the same
underlying categories. -/
theorem isUnderlyingModel_idempotent_and_isUnderlyingCategory :
    IsUnderlyingModel (𝟙 DirectedUnit.gamma) (Discrete PEmpty.{1}) (fun _ => True)
      (objMap (homSpaceArrow DirectedUnit.space DirectedUnit.unit DirectedUnit.unit)
        DirectedUnit.idempotent) ∧
    ∀ {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C) (B : Type)
      [Category.{0} B] [Preadditive B] [Linear ℂ B] {p p' : ((C.obj (1 : ℕ)).curry _⦋1⦌).Obj},
      IsEquivalentObj _ p p' → E.IsUnderlyingCategory B p → E.IsUnderlyingCategory B p' := by
  refine ⟨isUnderlyingModel_idempotent, fun {C} E B _ _ _ p p' e h => ?_⟩
  obtain ⟨u, w, hu, hw, h⟩ := h
  have hC := E.isPart.1.2 (1 : ℕ)
  exact ⟨u, w, hu, isEquivalentObj_trans_of_isCompleteNFoldSegal
    (show IsCompleteNFoldSegal ((C.obj (1 : ℕ)).curry.obj (op ⦋1⦌)) from
      ⟨hC.1.curry_obj _, fun _ => hC.2.1 _, fun i => (hC.2.2 i.succ).curry_obj _⟩) hw e, h⟩

/-- **Underlying categories: the equivalence.** Over the point a category with two non-isomorphic
objects underlies nothing; a category linearly equivalent to an underlying one is one. -/
theorem not_isUnderlyingModel_and_isUnderlyingCategory :
    (∀ p : (((constSSetGamma 3 (Δ[0] : SSet.{0})).obj (1 : ℕ)).curry _⦋1⦌).Obj,
      ¬ IsUnderlyingModel (𝟙 (constSSetGamma 3 (Δ[0] : SSet.{0}))) (Discrete Bool)
        (fun _ => True) p) ∧
    ∀ {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C) {B B' : Type}
      [Category.{0} B] [Preadditive B] [Linear ℂ B] [Category.{0} B'] [Preadditive B']
      [Linear ℂ B'] {p : ((C.obj (1 : ℕ)).curry _⦋1⦌).Obj} (F : B ⥤ B') [F.IsEquivalence]
      [F.Additive] [F.Linear ℂ], E.IsUnderlyingCategory B p → E.IsUnderlyingCategory B' p :=
  ⟨not_isUnderlyingModel_point_bool, fun E _ _ _ _ _ _ _ _ _ F =>
    isUnderlyingCategory_of_equivalence E _ F⟩

/-- **Underlying categories: the unit.** Where the functor has points for its values but is not
symmetric monoidal, nothing has an underlying category; what has one in `C` lies under an
endomorphism of a unit of the part. -/
theorem not_isUnderlyingModel_pairsGamma_and_isUnderlyingCategory :
    (∀ p : ((PointModels.pairsGamma.obj (1 : ℕ)).curry _⦋1⦌).Obj,
      ¬ IsUnderlyingModel (𝟙 PointModels.pairsGamma) PointModels.Trivial (fun _ => True) p) ∧
    ∀ {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C) (B : Type)
      [Category.{0} B] [Preadditive B] [Linear ℂ B] {p : ((C.obj (1 : ℕ)).curry _⦋1⦌).Obj},
      E.IsUnderlyingCategory B p → ∃ (u : (E.part.obj (1 : ℕ)).Obj)
        (w : ((E.part.obj (1 : ℕ)).homSpace u u).Obj), IsUnitObj E.part u ∧ E.IsArrowLift w p :=
  ⟨fun p => not_isUnderlyingModel_of_not_isSymmetricMonoidal _ _
    PointModels.not_isSymmetricMonoidal_pairsGamma (fun _ => True) p,
    fun _ _ _ _ _ _ ⟨u, w, hu, hw, _⟩ => ⟨u, w, hu, hw⟩⟩

end Linked

end HigherFusion.LoopValuesTests
