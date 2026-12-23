import Canon.InfinityCat.EZeroAlgebra
import Canon.InfinityCat.UnitAndTensor.Sanity
import Canon.InfinityCat.UnitVertex
import Canon.Lemmas.InfinityCat.JoinFamiliesUnit
import Canon.Lemmas.InfinityCat.UnitObjects
import Canon.Lemmas.InfinityCat.UnitVertexMap
import Canon.Lemmas.InfinityCat.UnitVertexObject
import Canon.Lemmas.InfinityCat.UnitVertexUnique

/-!
# Tests for unit vertices

* A unit vertex lies over `{*, 1}`; every symmetric monoidal infinity-category has one, its unit
  vertices are exactly its unit objects, and an `E₀`-algebra is an object with an edge from a unit
  vertex.
* Unit vertices are determined up to equivalence, and symmetric monoidal functors preserve them.
* In a partial order with finite joins the unit vertices are exactly the least element, and in
  the truth values the false proposition is one.
* For rational vector spaces with the tensor product they are the spaces isomorphic to `ℚ`, and for
  a commutative monoid the objects of the unit element.
-/

namespace InfinityCat.UnitVertexSanity

universe w u

open CategoryTheory SSet Simplicial Opposite

variable {C : SSet.{u}}

/-- A unit vertex is an object of the underlying infinity-category. -/
theorem mem_underlying {p : C ⟶ NFin.{u}} {x : C _⦋0⦌} (h : IsUnitVertex p x) :
    x ∈ (underlying p).obj (op ⦋0⦌) := by
  obtain ⟨e, he, -, rfl⟩ := h
  exact (vertex_mem_fibre_iff p _ _).2 (by rw [δ_naturality_apply, he, (NFin.fold 0).tgt_eq])

/-- A unit object of a symmetric monoidal infinity-category is a unit vertex. -/
theorem isUnitVertex_of_isUnitObject {M : SymmetricMonoidalInfinityCategory.{u}}
    {x : (underlying M.proj : SSet.{u}) _⦋0⦌} (h : M.IsUnitObject x) :
    IsUnitVertex M.proj x.1 := by
  obtain ⟨e, hc, he, h0⟩ :=
    SymmetricMonoidalInfinityCategory.exists_isCoCartesianEdge_of_isUnitObject h
  exact ⟨e, he, hc, h0⟩

/-- The unit vertices of a symmetric monoidal infinity-category are exactly its unit objects, the
values of a functor of coCartesian transport along the map from `{*}` to `{*, 1}`. -/
theorem isUnitVertex_iff_isUnitObject {M : SymmetricMonoidalInfinityCategory.{u}}
    {x : (underlying M.proj : SSet.{u}) _⦋0⦌} : IsUnitVertex M.proj x.1 ↔ M.IsUnitObject x :=
  ⟨fun h => h.isUnitObject M.isSymmetricMonoidal, isUnitVertex_of_isUnitObject⟩

/-- Unit vertices are determined up to equivalence: an object is one exactly when an invertible edge
of the underlying infinity-category leads from it to a given unit vertex. -/
theorem isUnitVertex_iff_exists_isInvertibleEdge {p : C ⟶ NFin.{u}} (hp : IsSymmetricMonoidal p)
    {x y : (underlying p : SSet.{u}) _⦋0⦌} (hx : IsUnitVertex p x.1) :
    IsUnitVertex p y.1 ↔ ∃ f : Edge y x, IsInvertibleEdge f := by
  have := hp.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory (underlying p : SSet.{u}) := quasicategory_fibre p _
  refine ⟨fun hy => ?_, fun ⟨f, hf⟩ => hx.of_isInvertibleEdge inferInstance hf⟩
  obtain ⟨i⟩ := hy.nonempty_iso hp hx
  obtain ⟨f, hf⟩ := TwoCells.exists_homMk_eq i.hom
  obtain ⟨I⟩ := nonempty_invStruct_of_isIso_homMk f (hf ▸ i.isIso_hom)
  exact ⟨f, I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

/-- Symmetric monoidal functors preserve unit vertices. -/
theorem isUnitVertex_app {D : SSet.{u}} {p : C ⟶ NFin.{u}} {q : D ⟶ NFin.{u}} {F : C ⟶ D}
    (hF : IsSymMonFunctor p q F) {x : C _⦋0⦌} (h : IsUnitVertex p x) :
    IsUnitVertex q (F.app _ x) :=
  h.map hF

/-- Every symmetric monoidal infinity-category has a unit vertex. -/
theorem exists_isUnitVertex (M : SymmetricMonoidalInfinityCategory.{u}) :
    ∃ x, IsUnitVertex M.proj x := by
  obtain ⟨x, hx⟩ := SymmetricMonoidalInfinityCategory.exists_isUnitObject M
  exact ⟨_, isUnitVertex_of_isUnitObject hx⟩

/-- An `E₀`-algebra is an object with an edge of the underlying infinity-category to it from a
unit vertex. -/
theorem isEZeroAlgebra_iff (q : C ⟶ NFin.{u}) (A : C _⦋0⦌) (η : C _⦋1⦌) :
    IsEZeroAlgebra q A η ↔ IsSymmetricMonoidal q ∧ η ∈ (underlying q).obj _ ∧ C.δ 0 η = A ∧
      IsUnitVertex q (C.δ 1 η) :=
  Iff.rfl

/-- In a partial order with finite joins the only unit vertex with one member is the least
element. -/
theorem isUnitVertex_joinFam_iff {L : Type w} [SemilatticeSup L] [OrderBot L] (b : L) :
    IsUnitVertex (JoinFam.proj L) (ComposableArrows.mk₀ (JoinFam.point b)) ↔ b = ⊥ := by
  constructor
  · rintro ⟨e, he, hc, h0⟩
    exact JoinFam.mk₀_point_eq_iff.1
      (h0.symm.trans (JoinFam.δ_zero_eq_point_bot_of_isCoCartesianEdge e he hc))
  · rintro rfl
    exact ⟨_, JoinFam.proj_app_mk₁_emptyHom _, JoinFam.isCoCartesianEdge_emptyHom_point_bot,
      JoinFam.δ_zero_mk₁ _⟩

/-- In the ordered set `{0 < 1}` with the maximum, `1` is not a unit vertex. -/
theorem not_isUnitVertex_fin_two_one :
    ¬ IsUnitVertex (JoinFam.proj (Fin 2)) (ComposableArrows.mk₀ (JoinFam.point (1 : Fin 2))) :=
  fun h => absurd ((isUnitVertex_joinFam_iff _).1 h) (by decide)

/-- In the truth values with disjunction some initial object is a unit vertex. -/
theorem exists_isUnitVertex_propFam :
    ∃ x : (underlying PropFam.proj.{u} : SSet.{u}) _⦋0⦌,
      IsUnitVertex PropFam.proj.{u} x.1 ∧ IsStronglyInitial x := by
  obtain ⟨e, x, he, hc, h0, hi⟩ := PropFam.exists_unit
  exact ⟨x, ⟨e, he, hc, h0⟩, hi⟩

open FoundationalLemmas.TensorPresentable in
/-- In rational vector spaces with the tensor product a space is a unit vertex exactly when it is
isomorphic to `ℚ`; the plane is none. -/
theorem isUnitVertex_ratVect_iff :
    (∀ W : RatVect.Vect,
      IsUnitVertex RatVect.vectTensor.proj (RatVect.obj W).1 ↔ Nonempty (W ≅ ModuleCat.of ℚ ℚ)) ∧
      ¬ IsUnitVertex RatVect.vectTensor.proj (RatVect.obj (ModuleCat.of ℚ (ℚ × ℚ))).1 :=
  ⟨fun W => isUnitVertex_iff_isUnitObject.trans
      (SymmetricMonoidalInfinityCategory.isUnitObject_ratVect_iff.1 W),
    fun h => SymmetricMonoidalInfinityCategory.isUnitObject_ratVect_iff.2
      (isUnitVertex_iff_isUnitObject.1 h)⟩

open SymmetricMonoidalInfinityCategorySanity in
/-- In the symmetric monoidal infinity-category of a commutative monoid the unit vertices are the
objects of the unit element. -/
theorem isUnitVertex_ofCommMonoid_iff {M : Type u} [CommMonoid M]
    (x : (underlying (ofCommMonoid M).proj : SSet.{u}) _⦋0⦌) :
    IsUnitVertex (ofCommMonoid M).proj x.1 ↔ underlyingOfCommMonoidEquiv M _ x = 1 :=
  isUnitVertex_iff_isUnitObject.trans
    (SymmetricMonoidalInfinityCategory.isUnitObject_ofCommMonoid_iff M x)

end InfinityCat.UnitVertexSanity
