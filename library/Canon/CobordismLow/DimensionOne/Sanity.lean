import Canon.CobordismLow.DimensionOne
import Canon.HigherCat.GammaComplete.Sanity
import Canon.HigherCat.DualizableCore
import Canon.HigherCat.HoCat.Witnesses.IsoEquivalent
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.CategoryTheory.TensorInverse
import Canon.Lemmas.CobordismLow.DimensionOne.Dualizable
import Canon.Lemmas.CobordismLow.DimensionOne.FullyDualizable
import Canon.Lemmas.CobordismLow.DimensionOne.OrderedMonoid
import Canon.Lemmas.HigherCat.CodiscreteNerve
import Canon.Lemmas.HigherCat.DualizableExamples
import Canon.Lemmas.HigherCat.HoMonoidalBraided
import Canon.Lemmas.HigherCat.KanEdge
import Canon.Models.CobordismLow.DimensionOne.Vect
import Mathlib.Algebra.Field.ULift

/-!
# Tests of dualizable objects and of their space

* Being dualizable does not depend on the monoidal structure chosen on the homotopy category,
  nor on left or right, is kept by symmetric monoidal functors and is constant on path
  components.
* The space of dualizable objects is the union of the components of the dualizable objects.
* Dualizable agrees with fully dualizable, the notion of the general cobordism hypothesis.
* Examples: all ordered integers under addition are dualizable, and among the natural numbers
  only zero is; the space of dualizable objects keeps the paths between dualizable objects.
  A vector space is dualizable exactly when it is finite-dimensional.
-/


namespace CobordismLow

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat NUpleSimplicialSpace

section Segal

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1} (hC : IsSymmetricMonoidal C)

/-- A symmetric monoidal functor takes dualizable objects to dualizable objects. -/
theorem isDualizable_objMap {D : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1}
    (hD : IsSymmetricMonoidal D) (F : D ⟶ C) {d : (D.obj (1 : ℕ)).Obj}
    (h : IsDualizable hD d) : IsDualizable hC (objMap (F.app (1 : ℕ)) d) := by
  let := (hoSymmMonoidal hD).1
  let := (hoSymmMonoidal hD).2
  let := (hoSymmMonoidal hC).1
  let := (hoSymmMonoidal hC).2
  obtain ⟨b⟩ := InducedComparisons.nonempty_braided_map (hoSymmMonoidal_nonempty_comparisons hD)
    hD (hoSymmMonoidal_nonempty_comparisons hC) F
  obtain ⟨e⟩ := h
  let _ := b.toMonoidal
  let _ := e.exact
  let q : ExactPairing ((hoCat.map (F.app (1 : ℕ))).obj (hoCat.mk d))
      ((hoCat.map (F.app (1 : ℕ))).obj e.rightDual) :=
    Functor.Monoidal.mapExactPairing _ (hoCat.mk d) e.rightDual
  exact ⟨{ rightDual := (hoCat.map (F.app (1 : ℕ))).obj e.rightDual, exact := q }⟩

/-- Being dualizable does not depend on the choice of the monoidal structure: for every
structure read off `C` it is having a right dual for that structure. -/
theorem isDualizable_iff_of_comparisons
    [m : MonoidalCategory (hoCat (C.obj (1 : ℕ)))] [s : SymmetricCategory (hoCat (C.obj (1 : ℕ)))]
    (h : Nonempty (InducedComparisons C)) (x : (C.obj (1 : ℕ)).Obj) :
    IsDualizable hC x ↔ Nonempty (HasRightDual (hoCat.mk x)) := by
  constructor
  · rintro ⟨e⟩
    let m₀ := (hoSymmMonoidal hC).1
    let s₀ := (hoSymmMonoidal hC).2
    obtain ⟨b⟩ := @InducedComparisons.nonempty_braided_map C C m₀ s₀
      (hoSymmMonoidal_nonempty_comparisons hC) hC m s h (𝟙 C)
    let _ := b.toMonoidal
    let _ := e.exact
    let q := @Functor.Monoidal.mapExactPairing _ _ m₀ _ _ m (hoCat.map ((𝟙 C : C ⟶ C).app (1 : ℕ)))
      b.toMonoidal (hoCat.mk x) e.rightDual e.exact
    exact ⟨@HasRightDual.mk _ _ m (hoCat.mk x) _ q⟩
  · rintro ⟨e⟩
    let m₀ := (hoSymmMonoidal hC).1
    let s₀ := (hoSymmMonoidal hC).2
    obtain ⟨b⟩ := @InducedComparisons.nonempty_braided_map C C m s h hC m₀ s₀
      (hoSymmMonoidal_nonempty_comparisons hC) (𝟙 C)
    let q := @Functor.Monoidal.mapExactPairing _ _ m _ _ m₀ (hoCat.map ((𝟙 C : C ⟶ C).app (1 : ℕ)))
      b.toMonoidal (hoCat.mk x) e.rightDual e.exact
    exact ⟨@HasRightDual.mk _ _ m₀ (hoCat.mk x) _ q⟩

/-- The duals are two-sided: an object is dualizable exactly when it has a left dual in the
homotopy category. -/
theorem isDualizable_iff_hasLeftDual (x : (C.obj (1 : ℕ)).Obj) :
    IsDualizable hC x ↔
      (let _ := (hoSymmMonoidal hC).1; Nonempty (HasLeftDual (hoCat.mk x))) :=
  let _ := (hoSymmMonoidal hC).1
  let _ := (hoSymmMonoidal hC).2
  nonempty_hasRightDual_iff_hasLeftDual _

/-- An object isomorphic in the homotopy category to a dualizable object is dualizable. -/
theorem isDualizable_congr {x y : (C.obj (1 : ℕ)).Obj} (e : hoCat.mk x ≅ hoCat.mk y) :
    IsDualizable hC x ↔ IsDualizable hC y :=
  let _ := (hoSymmMonoidal hC).1
  nonempty_hasRightDual_congr e

/-- An object isomorphic to the unit is dualizable. -/
theorem isDualizable_of_iso_unit (x : (C.obj (1 : ℕ)).Obj)
    (e : let _ := (hoSymmMonoidal hC).1; Nonempty (hoCat.mk x ≅ 𝟙_ (hoCat (C.obj (1 : ℕ))))) :
    IsDualizable hC x :=
  let _ := (hoSymmMonoidal hC).1
  e.elim fun e => (nonempty_hasRightDual_congr e).2 ⟨inferInstance⟩

/-- An invertible object is dualizable: an inverse for the product in the homotopy category, up to
isomorphism, is a dual. -/
theorem isDualizable_of_tensor_iso_unit (x y : (C.obj (1 : ℕ)).Obj)
    (e : let _ := (hoSymmMonoidal hC).1
      Nonempty (hoCat.mk x ⊗ hoCat.mk y ≅ 𝟙_ (hoCat (C.obj (1 : ℕ))))) :
    IsDualizable hC x :=
  let _ := (hoSymmMonoidal hC).1
  let _ := (hoSymmMonoidal hC).2
  e.elim fun e =>
    let ⟨p, _, _⟩ := ExactPairing.exists_of_tensorIso e.symm ((β_ _ _).symm ≪≫ e)
    ⟨{ rightDual := hoCat.mk y, exact := p }⟩

/-- The dual of a dualizable object is dualizable. -/
theorem isDualizable_dual {x : (C.obj (1 : ℕ)).Obj} (h : IsDualizable hC x) :
    ∃ y : (C.obj (1 : ℕ)).Obj, IsDualizable hC y ∧
      (let _ := (hoSymmMonoidal hC).1; Nonempty (ExactPairing (hoCat.mk x) (hoCat.mk y))) := by
  let _ := (hoSymmMonoidal hC).1
  let _ := (hoSymmMonoidal hC).2
  obtain ⟨e⟩ := h
  obtain ⟨y, hy⟩ := hoCat.mk_bijective.2 e.rightDual
  have p : ExactPairing (hoCat.mk x) (hoCat.mk y) := hy ▸ e.exact
  let _ := p
  exact ⟨y, ⟨{ rightDual := hoCat.mk x, exact := BraidedCategory.exactPairing_swap _ _ }⟩, ⟨p⟩⟩

/-- An object isomorphic to the product of two dualizable objects is dualizable. -/
theorem isDualizable_tensor {x y z : (C.obj (1 : ℕ)).Obj} (hx : IsDualizable hC x)
    (hy : IsDualizable hC y)
    (e : let _ := (hoSymmMonoidal hC).1; Nonempty (hoCat.mk z ≅ hoCat.mk x ⊗ hoCat.mk y)) :
    IsDualizable hC z :=
  let _ := (hoSymmMonoidal hC).1
  let _ := (hoSymmMonoidal hC).2
  hx.elim fun a => hy.elim fun b => e.elim fun i =>
    have := a.exact
    have := b.exact
    (nonempty_hasRightDual_congr i).2 ⟨hasRightDualTensor⟩

/-- Duals are unique: an object with a dual is dualizable, and two of its duals are isomorphic in
the homotopy category. -/
theorem nonempty_iso_of_exactPairing {x y y' : (C.obj (1 : ℕ)).Obj}
    (h : let _ := (hoSymmMonoidal hC).1; Nonempty (ExactPairing (hoCat.mk x) (hoCat.mk y)))
    (h' : let _ := (hoSymmMonoidal hC).1; Nonempty (ExactPairing (hoCat.mk x) (hoCat.mk y'))) :
    IsDualizable hC x ∧ Nonempty (hoCat.mk y ≅ hoCat.mk y') :=
  let _ := (hoSymmMonoidal hC).1
  h.elim fun p => h'.elim fun p' =>
    ⟨⟨{ rightDual := hoCat.mk y, exact := p }⟩, ⟨rightDualIso p p'⟩⟩

/-- The image of an object over `⟨0⟩`, a unit, is dualizable. -/
theorem isDualizable_unitHom (t : (C.obj (0 : ℕ)).Obj) :
    IsDualizable hC (objMap (C.map (SegalGamma.unitHom (1 : ℕ))) t) :=
  DualLink.isDualizable_unitHom hC t

/-- Every symmetric monoidal target has a dualizable object. -/
theorem exists_isDualizable : ∃ x, IsDualizable hC x := by
  let _ := (hoSymmMonoidal hC).1
  obtain ⟨x, hx⟩ := hoCat.mk_bijective.2 (𝟙_ (hoCat (C.obj (1 : ℕ))))
  exact ⟨x, show Nonempty _ from hx ▸ ⟨hasRightDualUnit⟩⟩

/-- The image under the fold of an object over `⟨2⟩` with dualizable components, their product,
is dualizable. -/
theorem isDualizable_fold (t : (C.obj (2 : ℕ)).Obj)
    (h₀ : IsDualizable hC (objMap (C.map (SegalGamma.segalMorphism 2 0)) t))
    (h₁ : IsDualizable hC (objMap (C.map (SegalGamma.segalMorphism 2 1)) t)) :
    IsDualizable hC (objMap (C.map (SegalGamma.ofFun (m' := 1) ![1, 1])) t) :=
  DualLink.isDualizable_fold hC t h₀ h₁

/-- Where all morphisms are invertible, a dualizable object is invertible. -/
theorem exists_tensor_iso_unit_of_isDualizable
    (hg : ∀ {p q : hoCat (C.obj (1 : ℕ))} (f : p ⟶ q), IsIso f)
    {x : (C.obj (1 : ℕ)).Obj} (h : IsDualizable hC x) :
    ∃ y, let _ := (hoSymmMonoidal hC).1;
      Nonempty (hoCat.mk x ⊗ hoCat.mk y ≅ 𝟙_ (hoCat (C.obj (1 : ℕ)))) := by
  let _ := (hoSymmMonoidal hC).1
  obtain ⟨y, -, ⟨p⟩⟩ := isDualizable_dual hC h
  have := hg p.coevaluation'
  exact ⟨y, ⟨(asIso p.coevaluation').symm⟩⟩

/-- The dualizable objects are the fully dualizable ones of the general cobordism hypothesis. -/
theorem isDualizable_iff_isFullyDualizable (x : (C.obj (1 : ℕ)).Obj) :
    IsDualizable hC x ↔ IsFullyDualizable C x :=
  DualLink.isDualizable_iff_isFullyDualizable hC x

end Segal

section Complete

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1} (hC : IsSymmetricMonoidalComplete C)

/-- The vertices of the space of dualizable objects are the dualizable objects. -/
theorem mem_dualizableCore_vertex_iff (x : (C.obj (1 : ℕ)).Obj) :
    x ∈ (dualizableCore hC).obj (op ⦋0⦌) ↔ IsDualizable hC.1 x := by
  constructor
  · intro h
    have h' := h (𝟙 _)
    rwa [op_id, CategoryTheory.Functor.map_id] at h'
  · intro h v
    obtain rfl : v = 𝟙 _ := Subsingleton.elim _ _
    rwa [op_id, CategoryTheory.Functor.map_id]

/-- Of two objects in one path component of the space of objects, both are dualizable or
neither is. -/
theorem isDualizable_iff_of_π₀_mk_eq {x y : (C.obj (1 : ℕ)).Obj}
    (h : SSet.π₀.mk x = SSet.π₀.mk y) : IsDualizable hC.1 x ↔ IsDualizable hC.1 y :=
  nonempty_hasRightDual_hoSymmMonoidal_iff hC.1 h

/-- The space of dualizable objects is a union of path components: a simplex of the space of
objects belongs to it as soon as one of its vertices is dualizable. -/
theorem mem_dualizableCore_iff_vertex {Δ : SimplexCategory}
    (s : (C.obj (1 : ℕ)).core.obj (op Δ)) (i : Fin (Δ.len + 1)) :
    s ∈ (dualizableCore hC).obj (op Δ) ↔ IsDualizable hC.1 (vertex s i) := by
  constructor
  · intro h
    exact h (SimplexCategory.const ⦋0⦌ Δ i)
  · intro h v
    obtain ⟨j, rfl⟩ : ∃ j, v = SimplexCategory.const ⦋0⦌ Δ j :=
      ⟨v.toOrderHom 0, SimplexCategory.Hom.ext_zero_left _ _ rfl⟩
    exact (isDualizable_iff_of_π₀_mk_eq hC (π₀_mk_vertex_eq s j i)).2 h

/-- The components that make up the space of dualizable objects are the classes of isomorphic
dualizable objects of the homotopy category: two dualizable objects are in one component of it
exactly when they are isomorphic there. -/
theorem exists_mem_edge_iff_iso {x y : (C.obj (1 : ℕ)).Obj} (hx : IsDualizable hC.1 x) :
    (∃ e : SSet.Edge (X := (C.obj (1 : ℕ)).core) x y,
        e.edge ∈ (dualizableCore hC).obj (op ⦋1⦌)) ↔ Nonempty (hoCat.mk x ≅ hoCat.mk y) := by
  refine ⟨fun ⟨e, _⟩ => hoCat.nonempty_iso_of_edge e, fun h => ?_⟩
  have : SSet.KanComplex (C.obj (1 : ℕ)).core := (hC.2 _).2.1 (zeroIndex 1)
  obtain ⟨i⟩ := h
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq (C.obj (1 : ℕ)).core
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal (hC.2 _) x y).1
      (isEquivalentObj_of_hoCat_iso (hC.2 _) i))
  refine ⟨e, (mem_dualizableCore_iff_vertex hC e.edge (0 : Fin 2)).2 ?_⟩
  convert hx using 1
  refine Eq.trans ?_ e.src_eq
  exact congrArg (fun g => (C.obj (1 : ℕ)).core.map (Quiver.Hom.op g) e.edge)
    (SimplexCategory.Hom.ext_zero_left _ _ rfl)

/-- A map into the space of objects factors, in exactly one way, through the space of
dualizable objects exactly when all its values at vertices are dualizable. -/
theorem existsUnique_comp_ι_eq_iff {K : SSet.{u}} (f : K ⟶ (C.obj (1 : ℕ)).core) :
    (∃! φ : K ⟶ (dualizableCore hC : SSet.{u}), φ ≫ (dualizableCore hC).ι = f) ↔
      ∀ x : K _⦋0⦌, IsDualizable hC.1 (f.app (op ⦋0⦌) x) := by
  constructor
  · rintro ⟨φ, rfl, -⟩ x
    exact (mem_dualizableCore_vertex_iff hC _).1 (φ.app (op ⦋0⦌) x).2
  · intro h
    have hf : SSet.Subcomplex.range f ≤ dualizableCore hC := by
      rintro Δ _ ⟨s, rfl⟩ v
      have h' := h (K.map v.op s)
      rwa [NatTrans.naturality_apply] at h'
    exact ⟨SSet.Subcomplex.lift f hf, SSet.Subcomplex.lift_ι f hf, fun ψ hψ =>
      (cancel_mono (dualizableCore hC).ι).1 (hψ.trans (SSet.Subcomplex.lift_ι f hf).symm)⟩

/-- The space of dualizable objects is everything exactly when all objects have duals, the
setting of the source's theorem. -/
theorem dualizableCore_eq_top_iff :
    dualizableCore hC = ⊤ ↔ ∀ x : (C.obj (1 : ℕ)).Obj, IsDualizable hC.1 x := by
  constructor
  · intro h x
    rw [← mem_dualizableCore_vertex_iff hC, h]
    trivial
  · intro h
    refine top_le_iff.1 ?_
    rintro Δ s - v
    exact h _

/-- The space of dualizable objects is never empty. -/
theorem dualizableCore_nonempty : ((dualizableCore hC).obj (op ⦋0⦌)).Nonempty :=
  (exists_isDualizable hC.1).imp fun _ h => (mem_dualizableCore_vertex_iff hC _).2 h

/-- The space of dualizable objects is the space of fully dualizable objects of the general
cobordism hypothesis, in dimension one. -/
theorem dualizableCore_eq_fullyDualizableCore :
    dualizableCore hC = fullyDualizableCore C hC :=
  DualLink.dualizableCore_eq_fullyDualizableCore hC

end Complete

section Ordered

variable {M : Type u} [CommMonoid M] [PartialOrder M] [MulLeftMono M]

/-- In a partially ordered commutative monoid the dualizable elements are the units. -/
theorem isDualizable_orderedGamma_iff (x : M) :
    IsDualizable (isSymmetricMonoidal_orderedGamma M) (orderedGamma.object x) ↔ IsUnit x :=
  let _ := (hoSymmMonoidal (isSymmetricMonoidal_orderedGamma M)).1
  let _ := (hoSymmMonoidal (isSymmetricMonoidal_orderedGamma M)).2
  nonempty_hasRightDual_orderedGamma_partialOrder_iff
    (hoSymmMonoidal_nonempty_comparisons _) x

/-- Every integer is dualizable in the ordered group of integers under addition. -/
theorem dualizableCore_orderedGamma_int :
    dualizableCore (isSymmetricMonoidalComplete_orderedGamma_partialOrder (Multiplicative ℤ)) =
      ⊤ := by
  refine (dualizableCore_eq_top_iff _).2 fun c => ?_
  rw [← orderedGamma.object_element c]
  exact (isDualizable_orderedGamma_iff _).2 (Group.isUnit _)

/-- In the ordered natural numbers under addition only zero is dualizable. -/
theorem isDualizable_orderedGamma_nat_iff (m : ℕ) :
    IsDualizable (isSymmetricMonoidal_orderedGamma (Multiplicative ℕ))
      (orderedGamma.object (Multiplicative.ofAdd m)) ↔ m = 0 := by
  rw [isDualizable_orderedGamma_iff, isUnit_iff_eq_one, ofAdd_eq_one]

/-- The natural number `1` has no dual: the space of dualizable objects of the ordered natural
numbers is not the whole space of objects. -/
theorem dualizableCore_orderedGamma_nat_ne_top :
    dualizableCore (isSymmetricMonoidalComplete_orderedGamma_partialOrder (Multiplicative ℕ)) ≠
      ⊤ := fun h =>
  one_ne_zero ((isDualizable_orderedGamma_nat_iff 1).1 ((dualizableCore_eq_top_iff _).1 h _))

end Ordered

section Vect

variable (K : Type u) [Field K]

/-- The example of the source: a vector space is dualizable exactly when it is
finite-dimensional. -/
theorem isDualizable_vectGamma_iff (x : ((vectGamma K).obj (1 : ℕ)).Obj) :
    IsDualizable (isSymmetricMonoidal_vectGamma K) x ↔ Module.Finite K (vectGamma.space K x) :=
  let _ := (hoSymmMonoidal (isSymmetricMonoidal_vectGamma K)).1
  let _ := (hoSymmMonoidal (isSymmetricMonoidal_vectGamma K)).2
  nonempty_hasRightDual_vectGamma_iff (hoSymmMonoidal_nonempty_comparisons _) x

/-- The coordinate spaces are dualizable, so more objects are dualizable than the invertible
ones, the lines. -/
theorem isDualizable_vectGamma_object_pi (m : ℕ) :
    IsDualizable (isSymmetricMonoidal_vectGamma K)
      (vectGamma.object K (ModuleCat.of K (Fin m → K))) :=
  (isDualizable_vectGamma_iff K _).2
    (Module.Finite.equiv (vectGamma.spaceObjectEquiv K (ModuleCat.of K (Fin m → K))).symm)

/-- The space of polynomials is not dualizable, although it has maps to and from the line. -/
theorem not_isDualizable_vectGamma_object_polynomial :
    ¬ IsDualizable (isSymmetricMonoidal_vectGamma K)
      (vectGamma.object K (ModuleCat.of K (Polynomial K))) := fun h =>
  have := (isDualizable_vectGamma_iff K _).1 h
  Polynomial.not_finite
    (Module.Finite.equiv (vectGamma.spaceObjectEquiv K (ModuleCat.of K (Polynomial K))))

/-- The zigzag identities are not automatic: the polynomials have maps that could serve as
coevaluation and evaluation and are not dualizable. -/
theorem exists_coev_ev_not_isDualizable :
    ∃ (C : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 1) (hC : IsSymmetricMonoidal C)
      (x y : (C.obj (1 : ℕ)).Obj),
      (let _ := (hoSymmMonoidal hC).1;
        Nonempty (𝟙_ (hoCat (C.obj (1 : ℕ))) ⟶ hoCat.mk x ⊗ hoCat.mk y) ∧
          Nonempty (hoCat.mk y ⊗ hoCat.mk x ⟶ 𝟙_ (hoCat (C.obj (1 : ℕ))))) ∧
        ¬ IsDualizable hC x :=
  let K := ULift.{u} ℚ
  let _ := (hoSymmMonoidal (isSymmetricMonoidal_vectGamma K)).1
  ⟨vectGamma K, isSymmetricMonoidal_vectGamma K,
    vectGamma.object K (ModuleCat.of K (Polynomial K)),
    vectGamma.object K (ModuleCat.of K (Polynomial K)),
    ⟨⟨(vectSpace K).preimage 0⟩, ⟨(vectSpace K).preimage 0⟩⟩,
    not_isDualizable_vectGamma_object_polynomial K⟩

/-- The vector spaces form a symmetric monoidal complete Segal space whose space of dualizable
objects is neither empty nor everything. -/
theorem dualizableCore_vectGamma_ne :
    dualizableCore (GammaCompleteSanity.isSymmetricMonoidalComplete_vectGamma K) ≠ ⊤ ∧
      vectGamma.object K (ModuleCat.of K (Fin 2 → K)) ∈
        (dualizableCore (GammaCompleteSanity.isSymmetricMonoidalComplete_vectGamma K)).obj
          (op ⦋0⦌) :=
  ⟨fun h => not_isDualizable_vectGamma_object_polynomial K
    ((dualizableCore_eq_top_iff _).1 h _),
    (mem_dualizableCore_vertex_iff _ _).2 (isDualizable_vectGamma_object_pi K 2)⟩

end Vect

section Codiscrete

/-- The space of dualizable objects contains the paths between them: for the constant functor on
the contractible nerve with two vertices it is the whole nerve. -/
theorem dualizableCore_const_nerve_codiscrete :
    dualizableCore (isSymmetricMonoidalComplete_const_nerve_codiscrete.{u} 1) = ⊤ := by
  refine (dualizableCore_eq_top_iff _).2 fun x => ?_
  refine isDualizable_of_iso_unit _ x ?_
  let _ := (hoSymmMonoidal (isSymmetricMonoidalComplete_const_nerve_codiscrete.{u} 1).1).1
  obtain ⟨y, hy⟩ := hoCat.mk_bijective.2
    (𝟙_ (hoCat ((((Functor.const SegalGamma).obj
      (NUpleSimplicialSpace.const 1 (nerve (Codiscrete (ULift.{u} Bool))))).obj (1 : ℕ)))))
  exact (nonempty_hoCat_iso_of_π₀_mk_eq (π₀_mk_eq_nerve_codiscrete _ x y)).map
    (· ≪≫ eqToIso hy)

end Codiscrete

end CobordismLow
