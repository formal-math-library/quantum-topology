import Canon.InfinityCat.UnitAndTensor
import Canon.InfinityCat.SymmetricMonoidalCategory.Sanity
import Canon.Lemmas.FoundationalLemmas.MonoidalTensor.MeetUnit
import Canon.Lemmas.FoundationalLemmas.MonoidalTensor.TensorObjectwise
import Canon.Lemmas.FoundationalLemmas.TensorPresentable.RationalVectorSpaces.UnitAndValues
import Canon.Lemmas.FoundationalLemmas.UnitAndTensor
import Canon.Lemmas.FoundationalLemmas.UnitAndTensor.TwoCocycles
import Canon.Lemmas.InfinityCat.CoCartesianTransport
import Canon.Lemmas.InfinityCat.Operators.TensorRight
import Canon.Lemmas.InfinityCat.SymmetricMonoidalOf
import Canon.Lemmas.InfinityCat.TruthValuesUnitTensor

/-!
# Tests of the unit object and the tensor product

* Every symmetric monoidal infinity-category has a unit object and a tensor product; a unit
  object is the target of a coCartesian edge over the map from `{*}` to `{*, 1}`.
* In every symmetric monoidal infinity-category unit objects are equivalent and closed under
  equivalence, tensor products are naturally equivalent, commutative, associative, and have each
  unit object as a neutral element on either side.
* The homotopy category of the underlying infinity-category is a symmetric monoidal category,
  with the unit object as unit and the tensor product as tensor product.
* In the truth values with disjunction the unit objects are exactly the false objects, and
  the tensor products are exactly the maps of two variables that are the disjunction; so the
  unit object is neutral for the tensor product, the true objects are not units and a
  projection of the product is not a tensor product.
* In the symmetric monoidal infinity-category of a commutative monoid the unit objects are
  exactly the objects of the unit element, and the tensor products are exactly the maps that
  multiply on objects.
* In a lattice with the meet the unit objects are the objects of the greatest element, to which
  every object has an edge.  For types with an involution some map has, object by object, values
  equivalent to those of a tensor product and is none: the values do not determine it.
* In a symmetric monoidal infinity-category with a non-trivial two-type some map induces on
  homotopy categories the functor of a tensor product and is none.
* For vector spaces over the rationals the unit objects are the lines, the plane is none, and
  every tensor product takes two spaces to their tensor product over the rationals.
-/

namespace InfinityCat

namespace SymmetricMonoidalInfinityCategory

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits

open SymmetricMonoidalInfinityCategorySanity (ofCommMonoid underlyingOfCommMonoidEquiv)

/-! ### Existence -/

/-- Every symmetric monoidal infinity-category has a unit object. -/
theorem exists_isUnitObject (C : SymmetricMonoidalInfinityCategory.{u}) :
    ∃ x, C.IsUnitObject x := by
  have := C.isSymmetricMonoidal
  obtain ⟨F, hF⟩ := C.isSymmetricMonoidal.isCoCartesianFibration.exists_isAssociatedFunctor
    (NFin.fold.{u} 0)
  obtain ⟨z, hz⟩ := SymmetricMonoidalSanity.exists_vertex_over_pt C.proj 0
  exact ⟨_, F, ⟨z, (vertex_mem_fibre_iff _ _ _).2 hz⟩, hF, rfl⟩

/-- A unit object is the target of a coCartesian edge over the edge from `{*}` to
`{*, 1}`. -/
theorem exists_isCoCartesianEdge_of_isUnitObject {C : SymmetricMonoidalInfinityCategory.{u}}
    {x : (underlying C.proj : SSet.{u}) _⦋0⦌} (hx : C.IsUnitObject x) :
    ∃ e : C.total _⦋1⦌, IsCoCartesianEdge C.proj e ∧ C.proj.app _ e = (NFin.fold.{u} 0).edge ∧
      C.total.δ 0 e = x.1 := by
  obtain ⟨F, z, hF, rfl⟩ := hx
  obtain ⟨e, -, h0, hp, he⟩ := hF.exists_isCoCartesianEdge z
  exact ⟨e, he, hp, h0⟩

/-- Every symmetric monoidal infinity-category has a tensor product: the functor associated
to the edge from `{*, 1, 2}` to `{*, 1}`, composed with an inverse of the equivalence of the
Segal condition. -/
theorem exists_isTensorProduct (C : SymmetricMonoidalInfinityCategory.{u}) :
    ∃ T, C.IsTensorProduct T := by
  obtain ⟨G, hG, -, -, s, hs, -⟩ := C.isSymmetricMonoidal.segal 2
  obtain ⟨F, hF⟩ := C.isSymmetricMonoidal.isCoCartesianFibration.exists_isAssociatedFunctor
    (NFin.fold.{u} 2)
  let U : SSet.{u} := (underlying C.proj : SSet.{u})
  let π : Fin 2 → (U ⊗ U ⟶ U) := ![fst U U, snd U U]
  have hπ : lift (G 0) (G 1) ≫ Pi.lift π = Pi.lift G := by
    refine Pi.hom_ext _ _ fun i => ?_
    rw [Category.assoc, Pi.lift_π, Pi.lift_π]
    fin_cases i
    · exact lift_fst _ _
    · exact lift_snd _ _
  refine ⟨Pi.lift π ≫ s ≫ F, F, G, hF, hG, ?_⟩
  have h := hs.comp_right F
  rw [Category.id_comp, ← hπ, Category.assoc, Category.assoc] at h
  exact h

/-! ### Uniqueness and the unit and commutativity laws -/

section Laws

variable {C : SymmetricMonoidalInfinityCategory.{u}}
  {T T' : (underlying C.proj : SSet.{u}) ⊗ (underlying C.proj : SSet.{u}) ⟶
    (underlying C.proj : SSet.{u})}

/-- Any two unit objects are isomorphic in the homotopy category. -/
theorem nonempty_iso_of_isUnitObject {x y : (underlying C.proj : SSet.{u}) _⦋0⦌}
    (hx : C.IsUnitObject x) (hy : C.IsUnitObject y) :
    Nonempty (Truncated.HomotopyCategory.mk
        (V := (truncation 2).obj (underlying C.proj : SSet.{u})) x ≅
      Truncated.HomotopyCategory.mk y) :=
  FoundationalLemmas.nonempty_iso_of_isUnitObject hx hy

/-- Any two tensor products are naturally equivalent. -/
theorem areNaturallyEquivalent_of_isTensorProduct_isTensorProduct
    (hT : C.IsTensorProduct T) (hT' : C.IsTensorProduct T') : AreNaturallyEquivalent T T' :=
  FoundationalLemmas.areNaturallyEquivalent_of_isTensorProduct hT hT'

/-- A map naturally equivalent to a tensor product is a tensor product. -/
theorem isTensorProduct_of_areNaturallyEquivalent (hT : C.IsTensorProduct T)
    (h : AreNaturallyEquivalent T T') : C.IsTensorProduct T' :=
  FoundationalLemmas.isTensorProduct_of_areNaturallyEquivalent hT h

/-- A tensor product is commutative up to natural equivalence. -/
theorem areNaturallyEquivalent_braiding_of_isTensorProduct (hT : C.IsTensorProduct T) :
    AreNaturallyEquivalent T ((β_ (underlying C.proj : SSet.{u})
      (underlying C.proj : SSet.{u})).hom ≫ T) := by
  have := FoundationalLemmas.quasicategory_underlying C
  have h : (β_ (underlying C.proj : SSet.{u}) (underlying C.proj : SSet.{u})).hom =
      lift (snd _ _) (fst _ _) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  rw [h]
  exact (FoundationalLemmas.areNaturallyEquivalent_braiding_tensor hT).symm

/-- A unit object is neutral for a tensor product, up to natural equivalence. -/
theorem areNaturallyEquivalent_lift_const_of_isUnitObject (hT : C.IsTensorProduct T)
    {x : (underlying C.proj : SSet.{u}) _⦋0⦌} (hx : C.IsUnitObject x) :
    AreNaturallyEquivalent (lift (SSet.const x) (𝟙 (underlying C.proj : SSet.{u})) ≫ T)
      (𝟙 (underlying C.proj : SSet.{u})) :=
  FoundationalLemmas.areNaturallyEquivalent_const_tensor hT hx

/-- A unit object is neutral for a tensor product on the right as well. -/
theorem areNaturallyEquivalent_lift_id_const_of_isUnitObject (hT : C.IsTensorProduct T)
    {x : (underlying C.proj : SSet.{u}) _⦋0⦌} (hx : C.IsUnitObject x) :
    AreNaturallyEquivalent (lift (𝟙 (underlying C.proj : SSet.{u})) (SSet.const x) ≫ T)
      (𝟙 (underlying C.proj : SSet.{u})) :=
  FoundationalLemmas.areNaturallyEquivalent_tensor_const hT hx

/-- An object with an invertible edge to a unit object is a unit object. -/
theorem isUnitObject_of_isInvertibleEdge_to {x y : (underlying C.proj : SSet.{u}) _⦋0⦌}
    (hx : C.IsUnitObject x) {f : Edge y x} (hf : IsInvertibleEdge f) : C.IsUnitObject y :=
  FoundationalLemmas.isUnitObject_of_isInvertibleEdge hx hf

/-- A tensor product is associative up to natural equivalence on every triple of diagrams. -/
theorem areNaturallyEquivalent_assoc_of_isTensorProduct (hT : C.IsTensorProduct T) {A : SSet.{u}}
    (P Q R : A ⟶ (underlying C.proj : SSet.{u})) :
    AreNaturallyEquivalent (lift (lift P Q ≫ T) R ≫ T) (lift P (lift Q R ≫ T) ≫ T) :=
  FoundationalLemmas.areNaturallyEquivalent_tensor_assoc hT P Q R

end Laws

open Operators in
/-- The unit object and the tensor products make the homotopy category of the underlying
infinity-category a symmetric monoidal category: it is equivalent to one in which the class of a
unit object is the unit and tensoring with the class of an object is induced by a tensor
product. -/
theorem exists_symmetricCategory_homotopyCategory (C : SymmetricMonoidalInfinityCategory.{u}) :
    ∃ (D : Type u) (_ : Category.{u} D) (_ : MonoidalCategory D) (_ : SymmetricCategory D)
      (U : ((truncation 2).obj (underlyingSSet C)).HomotopyCategory ⥤ D),
      U.IsEquivalence ∧
      (∀ x, C.IsUnitObject x → Nonempty (U.obj (Truncated.HomotopyCategory.mk x) ≅ 𝟙_ D)) ∧
      ∀ T, C.IsTensorProduct T → ∀ b : (underlyingSSet C) _⦋0⦌,
        Nonempty (U ⋙ tensorRight (U.obj (Truncated.HomotopyCategory.mk b)) ≅
          Truncated.mapHomotopyCategory ((truncation 2).map
            (lift (𝟙 (underlyingSSet C)) (SSet.const b) ≫ T)) ⋙ U) :=
  ⟨Colours (isOperatorCategory_homotopyIndex C), inferInstance, inferInstance, inferInstance,
    underlyingToColours C, isEquivalence_underlyingToColours C,
    fun _ hx => nonempty_objColour_iso_unit hx, fun _ hT b => nonempty_tensorRight_iso hT b⟩

/-! ### The truth values with disjunction -/

/-- In the truth values, with disjunction as tensor product, the unit objects are the false
objects. -/
theorem isUnitObject_truthValues_iff (x : (underlying PropFam.proj.{u} : SSet.{u}) _⦋0⦌) :
    (of PropFam.proj.{u}).IsUnitObject x ↔ ¬ PropFam.val x :=
  ⟨fun ⟨_, z, hF, hz⟩ => hz ▸ PropFam.not_val_app_of_isAssociatedFunctor_fold_zero hF z,
    PropFam.exists_isAssociatedFunctor_fold_zero_app_eq⟩

/-- In the truth values the tensor products are the maps of two variables that take the
disjunction of the two values. -/
theorem isTensorProduct_truthValues_iff
    (T : (underlying PropFam.proj.{u} : SSet.{u}) ⊗ (underlying PropFam.proj.{u} : SSet.{u}) ⟶
      (underlying PropFam.proj.{u} : SSet.{u})) :
    (of PropFam.proj.{u}).IsTensorProduct T ↔
      ∀ x y : (underlying PropFam.proj.{u} : SSet.{u}) _⦋0⦌,
        PropFam.val (T.app _ (x, y)) ↔ PropFam.val x ∨ PropFam.val y := by
  constructor
  · rintro ⟨F, G, hF, hG, h⟩
    exact (PropFam.areNaturallyEquivalent_lift_comp_iff hF hG T).1 h
  · intro h
    have hF := PropFam.isAssociatedFunctor_pushMap.{u} (FinPtd.fold 2)
    have hG : ∀ i, IsAssociatedFunctor PropFam.proj.{u} (NFin.rho 2 i)
        (PropFam.pushMap (FinPtd.rho 2 i)) :=
      fun i => PropFam.isAssociatedFunctor_pushMap.{u} (FinPtd.rho 2 i)
    exact ⟨_, _, hF, hG, (PropFam.areNaturallyEquivalent_lift_comp_iff hF hG T).2 h⟩

/-- In the truth values a unit object is neutral for every tensor product. -/
theorem val_app_iff_of_isTensorProduct_of_isUnitObject
    {T : (underlying PropFam.proj.{u} : SSet.{u}) ⊗ (underlying PropFam.proj.{u} : SSet.{u}) ⟶
      (underlying PropFam.proj.{u} : SSet.{u})}
    (hT : (of PropFam.proj.{u}).IsTensorProduct T)
    {e : (underlying PropFam.proj.{u} : SSet.{u}) _⦋0⦌} (he : (of PropFam.proj.{u}).IsUnitObject e)
    (x : (underlying PropFam.proj.{u} : SSet.{u}) _⦋0⦌) :
    PropFam.val (T.app _ (e, x)) ↔ PropFam.val x :=
  ((isTensorProduct_truthValues_iff T).1 hT e x).trans
    (or_iff_right ((isUnitObject_truthValues_iff e).1 he))

/-- The first projection of the product is not a tensor product of the truth values. -/
theorem not_isTensorProduct_fst :
    ¬ (of PropFam.proj.{u}).IsTensorProduct
      (fst (underlying PropFam.proj.{u} : SSet.{u}) (underlying PropFam.proj.{u} : SSet.{u})) := by
  intro h
  obtain ⟨x, hx⟩ := SymmetricMonoidalSanity.bijective_val.{u}.2 False
  obtain ⟨y, hy⟩ := SymmetricMonoidalSanity.bijective_val.{u}.2 True
  have h1 := ((isTensorProduct_truthValues_iff _).1 h x y).2 (Or.inr (hy ▸ trivial))
  exact hx ▸ h1

/-! ### Commutative monoids -/

section Monoid

variable (M : Type u) [CommMonoid M]

/-- In the symmetric monoidal infinity-category of a commutative monoid the unit objects are
the objects of the unit element. -/
theorem isUnitObject_ofCommMonoid_iff
    (x : (underlying (ofCommMonoid M).proj : SSet.{u}) _⦋0⦌) :
    (ofCommMonoid M).IsUnitObject x ↔ underlyingOfCommMonoidEquiv M _ x = 1 := by
  have key : ∀ a : Fin 0 → M, underlyingOfCommMonoidEquiv M (op ⦋0⦌)
      ((fibreElementsMap (SymmetricMonoidalSanity.monoidFunctor M) (FinPtd.fold.{u} 0)).app _
        ((fibreElementsEquiv (SymmetricMonoidalSanity.monoidFunctor M) (FinPtd.of 0) _).symm a)) =
      1 := fun a => by
    refine (congrArg (underlyingOfCommMonoidEquiv M (op ⦋0⦌))
      (fibreElementsMap_app_symm (SymmetricMonoidalSanity.monoidFunctor M) (FinPtd.fold 0) _
        a)).trans ?_
    refine (congrArg (Equiv.funUnique (Fin 1) M) (Equiv.apply_symm_apply
      (fibreElementsEquiv (SymmetricMonoidalSanity.monoidFunctor M) (FinPtd.of 1) _) _)).trans ?_
    change ∏ i : Fin 0 with FinPtd.fold.{u} 0 i = some (default : Fin 1), a i = 1
    exact Finset.prod_eq_one fun i _ => i.elim0
  constructor
  · rintro ⟨F, z, hF, rfl⟩
    obtain rfl := hF.eq_fibreElementsMap
    obtain ⟨a, rfl⟩ := (fibreElementsEquiv (SymmetricMonoidalSanity.monoidFunctor M)
      (FinPtd.of 0) _).symm.surjective z
    exact key a
  · intro hx
    exact ⟨_, _, isAssociatedFunctor_fibreElementsMap (SymmetricMonoidalSanity.monoidFunctor M)
      (FinPtd.fold.{u} 0), (underlyingOfCommMonoidEquiv M (op ⦋0⦌)).injective
        ((key fun a => a.elim0).trans hx.symm)⟩

/-- Every tensor product of the symmetric monoidal infinity-category of a commutative monoid
multiplies: it sends the objects of two elements to the object of their product. -/
theorem mul_of_isTensorProduct_ofCommMonoid
    {T : (underlying (ofCommMonoid M).proj : SSet.{u}) ⊗
      (underlying (ofCommMonoid M).proj : SSet.{u}) ⟶ (underlying (ofCommMonoid M).proj : SSet.{u})}
    (hT : (ofCommMonoid M).IsTensorProduct T)
    (x y : (underlying (ofCommMonoid M).proj : SSet.{u}) _⦋0⦌) :
    underlyingOfCommMonoidEquiv M _ (T.app _ (x, y)) =
      underlyingOfCommMonoidEquiv M _ x * underlyingOfCommMonoidEquiv M _ y := by
  obtain ⟨F, G, hF, hG, h⟩ := hT
  obtain rfl := hF.eq_fibreElementsMap
  let a : Fin 2 → M := ![underlyingOfCommMonoidEquiv M _ x, underlyingOfCommMonoidEquiv M _ y]
  let z := (fibreElementsEquiv (SymmetricMonoidalSanity.monoidFunctor M) (FinPtd.of 2)
    (op ⦋0⦌)).symm a
  have hGz : ∀ i, underlyingOfCommMonoidEquiv M (op ⦋0⦌) ((G i).app _ z) = a i := fun i => by
    rw [(hG i).eq_fibreElementsMap]
    refine (congrArg (underlyingOfCommMonoidEquiv M (op ⦋0⦌))
      (fibreElementsMap_app_symm (SymmetricMonoidalSanity.monoidFunctor M) (FinPtd.rho 2 i) _
        a)).trans ?_
    refine (congrArg (Equiv.funUnique (Fin 1) M) (Equiv.apply_symm_apply
      (fibreElementsEquiv (SymmetricMonoidalSanity.monoidFunctor M) (FinPtd.of 1) _) _)).trans ?_
    exact SymmetricMonoidalSanity.monoidFunctor_map_rho M 2 i a 0
  have h0 : (G 0).app _ z = x := (underlyingOfCommMonoidEquiv M (op ⦋0⦌)).injective (hGz 0)
  have h1 : (G 1).app _ z = y := (underlyingOfCommMonoidEquiv M (op ⦋0⦌)).injective (hGz 1)
  have hY : ∀ e : (underlying (ofCommMonoid M).proj : SSet.{u}) _⦋1⦌,
      (underlying (ofCommMonoid M).proj : SSet.{u}).δ 1 e =
        (underlying (ofCommMonoid M).proj : SSet.{u}).δ 0 e := fun e => by
    obtain ⟨b, rfl⟩ := (fibreElementsEquiv (SymmetricMonoidalSanity.monoidFunctor M) (FinPtd.of 1)
      (op ⦋1⦌)).symm.surjective e
    exact (map_fibreElementsEquiv_symm (SymmetricMonoidalSanity.monoidFunctor M) (FinPtd.of 1)
      (SimplexCategory.δ 1).op b).trans
      (map_fibreElementsEquiv_symm (SymmetricMonoidalSanity.monoidFunctor M) (FinPtd.of 1)
        (SimplexCategory.δ 0).op b).symm
  have hz := h.app_eq hY z
  have hxy : T.app _ (x, y) = (lift (G 0) (G 1) ≫ T).app _ z :=
    congrArg (T.app _) (Prod.ext h0.symm h1.symm)
  rw [hxy, ← hz]
  exact SymmetricMonoidalSanity.underlyingMonoidEquiv_fold M (op ⦋0⦌) a

/-- In the symmetric monoidal infinity-category of a commutative monoid a map is a tensor product
exactly when it sends the objects of two elements to the object of their product. -/
theorem isTensorProduct_ofCommMonoid_iff
    (T : (underlying (ofCommMonoid M).proj : SSet.{u}) ⊗
      (underlying (ofCommMonoid M).proj : SSet.{u}) ⟶
        (underlying (ofCommMonoid M).proj : SSet.{u})) :
    (ofCommMonoid M).IsTensorProduct T ↔
      ∀ x y : (underlying (ofCommMonoid M).proj : SSet.{u}) _⦋0⦌,
        underlyingOfCommMonoidEquiv M _ (T.app _ (x, y)) =
          underlyingOfCommMonoidEquiv M _ x * underlyingOfCommMonoidEquiv M _ y := by
  refine ⟨mul_of_isTensorProduct_ofCommMonoid M, fun h => ?_⟩
  obtain ⟨S, hS⟩ := exists_isTensorProduct (ofCommMonoid M)
  suffices T = S from this ▸ hS
  have hnat : ∀ {Δ : SimplexCategoryᵒᵖ} (f : Δ ⟶ op ⦋0⦌)
      (z : (underlying (ofCommMonoid M).proj : SSet.{u}).obj Δ),
      underlyingOfCommMonoidEquiv M _ ((underlying (ofCommMonoid M).proj : SSet.{u}).map f z) =
        underlyingOfCommMonoidEquiv M _ z := fun f z => by
    obtain ⟨a, rfl⟩ := (fibreElementsEquiv (SymmetricMonoidalSanity.monoidFunctor M) (FinPtd.of 1)
      _).symm.surjective z
    refine (congrArg (underlyingOfCommMonoidEquiv M _) (map_fibreElementsEquiv_symm
      (SymmetricMonoidalSanity.monoidFunctor M) (FinPtd.of 1) f a)).trans ?_
    exact (congrArg (Equiv.funUnique (Fin 1) M) (Equiv.apply_symm_apply
      (fibreElementsEquiv (SymmetricMonoidalSanity.monoidFunctor M) (FinPtd.of 1) _) a)).trans
      (congrArg (Equiv.funUnique (Fin 1) M) (Equiv.apply_symm_apply
        (fibreElementsEquiv (SymmetricMonoidalSanity.monoidFunctor M) (FinPtd.of 1) _) a)).symm
  refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun z => ?_)
  refine (underlyingOfCommMonoidEquiv M Δ).injective ?_
  let f : Δ ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ Δ.unop 0).op
  rw [← hnat f (T.app Δ z), ← hnat f (S.app Δ z), ← NatTrans.naturality_apply T f z,
    ← NatTrans.naturality_apply S f z]
  exact (h _ _).trans (mul_of_isTensorProduct_ofCommMonoid M hS _ _).symm

end Monoid

/-! ### A lattice with the meet, and types with an involution -/

section Meet

variable {L : Type u} [SemilatticeInf L] [OrderTop L]

/-- In a lattice with the meet as tensor product the unit objects are the objects of the greatest
element.  Every object has an edge to such an object, so it is not enough to have an edge to a
value of the transport functor. -/
theorem isUnitObject_meetFam_iff (x : (underlying (MeetFam.proj L) : SSet.{u}) _⦋0⦌) :
    (of (MeetFam.proj L)).IsUnitObject x ↔ MeetFam.val x = (⊤ : L) :=
  FoundationalLemmas.MonoidalTensor.isUnitObject_meetFam_iff x

end Meet

/-- Non-example: for the types with an involution without fixed point, with disjoint union, a map
has object by object values equivalent to those of a tensor product and is not a tensor
product. -/
theorem exists_invertibleEdges_not_isTensorProduct :
    ∃ (C : SymmetricMonoidalInfinityCategory.{1})
      (T T' : (underlying C.proj : SSet.{1}) ⊗ (underlying C.proj : SSet.{1}) ⟶
        (underlying C.proj : SSet.{1})),
      C.IsTensorProduct T ∧
        (∀ x, ∃ e : Edge (T.app (op ⦋0⦌) x) (T'.app (op ⦋0⦌) x), IsInvertibleEdge e) ∧
        ¬ C.IsTensorProduct T' :=
  FoundationalLemmas.MonoidalTensor.exists_invertibleEdges_not_isTensorProduct

/-- Non-example with a non-trivial two-type: some map induces on homotopy categories a functor
isomorphic to that of a tensor product and is no tensor product. -/
theorem exists_iso_hoFunctor_not_isTensorProduct :
    ∃ (C : SymmetricMonoidalInfinityCategory.{0})
      (T T' : (underlying C.proj : SSet.{0}) ⊗ (underlying C.proj : SSet.{0}) ⟶
        (underlying C.proj : SSet.{0})),
      C.IsTensorProduct T ∧
        Nonempty ((SSet.hoFunctor.map T).toFunctor ≅ (SSet.hoFunctor.map T').toFunctor) ∧
        ¬ C.IsTensorProduct T' := by
  have := FoundationalLemmas.TwoCocycles.isSymmetricMonoidal_proj
  let C := of FoundationalLemmas.TwoCocycles.proj
  obtain ⟨T, hT⟩ := exists_isTensorProduct C
  obtain ⟨x, hx⟩ := exists_isUnitObject C
  refine ⟨C, T, SSet.const x, hT, FoundationalLemmas.TwoCocycles.nonempty_iso_hoFunctor_map _ _,
    fun h => FoundationalLemmas.TwoCocycles.not_areNaturallyEquivalent_const_id x ?_⟩
  have e := areNaturallyEquivalent_lift_const_of_isUnitObject h hx
  rwa [comp_const] at e

/-! ### Vector spaces over the rationals -/

open FoundationalLemmas.TensorPresentable in
/-- The unit objects of vector spaces over the rationals are the spaces isomorphic to `ℚ`, so the
plane is none. -/
theorem isUnitObject_ratVect_iff :
    (∀ W : RatVect.Vect,
      RatVect.vectTensor.IsUnitObject (RatVect.obj W) ↔ Nonempty (W ≅ ModuleCat.of ℚ ℚ)) ∧
      ¬ RatVect.vectTensor.IsUnitObject (RatVect.obj (ModuleCat.of ℚ (ℚ × ℚ))) :=
  ⟨RatVect.isUnitObject_iff, RatVect.not_isUnitObject_of_finrank_ne_one _ (by simp)⟩

open FoundationalLemmas.TensorPresentable TensorProduct in
/-- Every tensor product of vector spaces over the rationals takes a pair of spaces to their tensor
product over `ℚ`. -/
theorem nonempty_iso_tensor_ratVect
    {T : (underlying RatVect.proj : SSet.{1}) ⊗ underlying RatVect.proj ⟶
      (underlying RatVect.proj : SSet.{1})}
    (hT : RatVect.vectTensor.IsTensorProduct T) (W W' : RatVect.Vect) :
    Nonempty (nerveEquiv (RatVect.underlyingIso.inv.app _
        (T.app (op ⦋0⦌) (RatVect.obj W, RatVect.obj W'))) ≅
      ModuleCat.of ℚ (TensorProduct ℚ W W')) :=
  RatVect.nonempty_iso_of_isTensorProduct hT W W'

end SymmetricMonoidalInfinityCategory

end InfinityCat
