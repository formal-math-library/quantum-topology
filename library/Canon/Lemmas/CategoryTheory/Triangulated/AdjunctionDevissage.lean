import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# Dévissage along finitely many localisations

Let `L i : C ⥤ D i`, `i` in a finite type, be triangulated functors with fully faithful right
adjoints `R i`. Suppose that `L j (R i (L i X))` vanishes whenever `L j X` does, and that an object
killed by all `L i` is zero. Then every object of `C` is built by finitely many triangles from
objects `R i Y`.

The case to have in mind is the derived category of quasi-coherent sheaves on a quasi-compact
separated scheme, with `L i` the restrictions to the members of a finite affine open cover: it
turns a statement about all complexes into one about pushforwards from affine opens.

## Main results

* `CategoryTheory.Triangulated.prop_of_jointly_zero_detecting`: a triangulated-closed property
  true of all `R i Y` is true of everything.
* `CategoryTheory.Triangulated.isIso_app_of_jointly_zero_detecting`: a natural transformation of
  triangulated functors that is invertible on all `R i Y` is invertible.
-/

universe v

namespace CategoryTheory

open Limits Pretriangulated ZeroObject

namespace Triangulated

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {ι : Type*} {D : ι → Type*} [∀ i, Category.{v} (D i)] [∀ i, HasZeroObject (D i)]
  [∀ i, HasShift (D i) ℤ] [∀ i, Preadditive (D i)]
  [∀ i (n : ℤ), (shiftFunctor (D i) n).Additive] [∀ i, Pretriangulated (D i)]
  {L : ∀ i, C ⥤ D i} {R : ∀ i, D i ⥤ C} (adj : ∀ i, L i ⊣ R i)
  [∀ i, (L i).CommShift ℤ] [∀ i, (L i).IsTriangulated]
  [∀ i, (R i).Full] [∀ i, (R i).Faithful]

include adj in
/-- The cone of the unit `X ⟶ R i (L i X)` is killed by `L i`, and by every `L j` that kills `X`,
provided `L j` then kills `R i (L i X)`. -/
lemma exists_unit_triangle
    (hker : ∀ i j X, IsZero ((L j).obj X) → IsZero ((L j).obj ((R i).obj ((L i).obj X))))
    (i : ι) (X : C) :
    ∃ (Z : C) (g : (R i).obj ((L i).obj X) ⟶ Z) (h : Z ⟶ X⟦(1 : ℤ)⟧),
      Triangle.mk ((adj i).unit.app X) g h ∈ distTriang C ∧ IsZero ((L i).obj Z) ∧
        ∀ j, IsZero ((L j).obj X) → IsZero ((L j).obj Z) := by
  obtain ⟨Z, g, h, hT⟩ := Pretriangulated.distinguished_cocone_triangle ((adj i).unit.app X)
  refine ⟨Z, g, h, hT, ?_, fun j hj ↦ ?_⟩
  · have hT' := (L i).map_distinguished _ hT
    exact (Triangle.isZero₃_iff_isIso₁ _ hT').2
      (inferInstanceAs (IsIso ((L i).map ((adj i).unit.app X))))
  · exact Triangle.isZero₃_of_isZero₁₂ _ ((L j).map_distinguished _ hT) hj (hker i j X hj)

include adj in
/-- **Dévissage.** A property closed under isomorphisms and triangles, true of all `R i Y`, is
true of every object, if finitely many `L i` jointly detect zero. -/
theorem prop_of_jointly_zero_detecting [Finite ι]
    (hker : ∀ i j X, IsZero ((L j).obj X) → IsZero ((L j).obj ((R i).obj ((L i).obj X))))
    (hzero : ∀ X : C, (∀ i, IsZero ((L i).obj X)) → IsZero X)
    (P : ObjectProperty C) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (hR : ∀ i Y, P ((R i).obj Y)) (X : C) : P X := by
  classical
  have := Fintype.ofFinite ι
  suffices ∀ (s : Finset ι) (X : C), (∀ i, i ∉ s → IsZero ((L i).obj X)) → P X from
    this Finset.univ X (by simp)
  intro s
  induction s using Finset.induction with
  | empty =>
    intro X hX
    exact P.prop_of_isZero (hzero X fun i ↦ hX i (Finset.notMem_empty i))
  | insert i s _ ih =>
    intro X hX
    obtain ⟨Z, g, h, hT, hi, hother⟩ := exists_unit_triangle adj hker i X
    have hZ : P Z := ih Z fun j hj ↦ by
      by_cases hij : j = i
      · subst hij; exact hi
      · exact hother j (hX j (by simp [hij, hj]))
    exact P.ext_of_isTriangulatedClosed₁ _ hT (hR i _) hZ

section NatTrans

variable {E : Type*} [Category* E] [HasZeroObject E] [HasShift E ℤ] [Preadditive E]
  [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E]
  {F G : C ⥤ E} [F.CommShift ℤ] [G.CommShift ℤ] [F.IsTriangulated] [G.IsTriangulated]
  (τ : F ⟶ G) [NatTrans.CommShift τ ℤ]

/-- The objects at which a natural transformation is invertible. -/
def invertibleAt : ObjectProperty C := fun X ↦ IsIso (τ.app X)

instance : (invertibleAt τ).IsClosedUnderIsomorphisms where
  of_iso e h := (NatTrans.isIso_app_iff_of_iso τ e).1 h

instance : (invertibleAt τ).IsTriangulated where
  exists_zero :=
    ⟨0, isZero_zero C,
      ⟨0, (F.map_isZero (isZero_zero C)).eq_of_src _ _, (G.map_isZero (isZero_zero C)).eq_of_src _ _⟩⟩
  isStableUnderShiftBy n :=
    { le_shift := fun X (_ : IsIso (τ.app X)) ↦
        show IsIso (τ.app (X⟦n⟧)) by
          rw [NatTrans.app_shift τ n X]
          infer_instance }
  ext₂' T hT (h₁ : IsIso (τ.app T.obj₁)) (h₃ : IsIso (τ.app T.obj₃)) := by
    let φ : F.mapTriangle.obj T ⟶ G.mapTriangle.obj T :=
      Triangle.homMk _ _ (τ.app T.obj₁) (τ.app T.obj₂) (τ.app T.obj₃)
        (τ.naturality _) (τ.naturality _)
        (show (F.map T.mor₃ ≫ (F.commShiftIso (1 : ℤ)).hom.app T.obj₁) ≫ (τ.app T.obj₁)⟦(1 : ℤ)⟧' =
            τ.app T.obj₃ ≫ G.map T.mor₃ ≫ (G.commShiftIso (1 : ℤ)).hom.app T.obj₁ by
          rw [Category.assoc, NatTrans.shift_app_comm τ (1 : ℤ) T.obj₁, ← Category.assoc,
            τ.naturality, Category.assoc])
    exact ObjectProperty.le_isoClosure _ _ <| isIso₂_of_isIso₁₃ φ
      (F.map_distinguished _ hT) (G.map_distinguished _ hT) h₁ h₃

include adj in
/-- A natural transformation of triangulated functors invertible on all `R i Y` is invertible. -/
theorem isIso_app_of_jointly_zero_detecting [Finite ι]
    (hker : ∀ i j X, IsZero ((L j).obj X) → IsZero ((L j).obj ((R i).obj ((L i).obj X))))
    (hzero : ∀ X : C, (∀ i, IsZero ((L i).obj X)) → IsZero X)
    (hR : ∀ i Y, IsIso (τ.app ((R i).obj Y))) (X : C) : IsIso (τ.app X) :=
  prop_of_jointly_zero_detecting adj hker hzero (invertibleAt τ) hR X

end NatTrans

end Triangulated

end CategoryTheory
