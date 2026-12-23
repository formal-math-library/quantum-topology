/-
Tests for maximal categories of boundary conditions.
-/
import Canon.Frobenius.OpenClosed.BoundaryTheory.Sanity
import Canon.Lemmas.FurtherNotions.Agreement.MaximalBoundary
import Canon.Lemmas.FurtherNotions.Agreement.OpenClosedAlgebra
import Canon.Lemmas.FurtherNotions.Agreement.VectorSpaces
import Canon.FurtherNotions.Agreement.MaximalBoundary
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for maximal categories of boundary conditions

* The notion agrees with `OpenClosed.BoundaryTheory.IsMaximal` and with
  `OpenClosedAlgebra.IsMaximal`.
* A maximal category has finite direct sums and images of idempotents, but a category with these
  need not be maximal: the vector spaces at one of two points can be enlarged by those at the other.
* Inside a maximal category, a full subcategory is maximal exactly when it contains every object up
  to isomorphism. The vector spaces at one point are maximal; their full subcategories are maximal
  when they contain a space of every dimension.
* An enlargement contains the old category as a full subcategory: over a field with two elements the
  functor `V ↦ V³` preserves the traces, but it does not make the vector spaces a larger category.
-/

noncomputable section

namespace FurtherNotions.MaximalBoundarySanity

open CategoryTheory Limits OpenClosed OpenClosed.BoundaryTheorySanity

universe u v u₁ w

section General

variable {k : Type u₁} [Field k] {C : CommFrobeniusAlgebra.{u₁, w} k} {B : Type u} [Category.{v} B]
  [Preadditive B] [Linear k B] (T : BoundaryTheory C B)

/-- A maximal category of boundary conditions has a zero object, finite direct sums and split
idempotents; these need not be asked for. -/
theorem isMaximal_iff : T.IsMaximal ↔ IsMaximalBoundary T :=
  isMaximal_iff_isMaximalBoundary T

/-- A maximal category of boundary conditions has finite direct sums. -/
theorem hasFiniteBiproducts (h : IsMaximalBoundary T) : HasFiniteBiproducts B :=
  ((isMaximal_iff T).2 h).hasFiniteBiproducts

/-- A maximal category of boundary conditions has images of idempotents. -/
theorem isIdempotentComplete (h : IsMaximalBoundary T) : IsIdempotentComplete B :=
  ((isMaximal_iff T).2 h).isIdempotentComplete

/-- Inside a maximal category, a full subcategory is maximal exactly when it contains every object
up to isomorphism. -/
theorem isMaximalBoundary_iff_of_isRestriction {B' : Type u} [Category.{v} B'] [Preadditive B']
    [Linear k B'] (T' : BoundaryTheory C B') (h' : IsMaximalBoundary T') (F : B ⥤ B') [F.Additive]
    [F.Linear k] [F.Full] [F.Faithful] (hF : T.IsRestriction T' F) :
    IsMaximalBoundary T ↔ ∀ b' : B', ∃ b : B, Nonempty (F.obj b ≅ b') := by
  refine ⟨fun h => h B' T' F hF, fun hs B'' _ _ _ T'' G _ _ _ _ hG b'' => ?_⟩
  have : F.EssSurj := ⟨hs⟩
  have : F.IsEquivalence := {}
  let E := F.asEquivalence
  have : E.functor.Additive := ‹F.Additive›
  have : E.functor.Linear k := ‹F.Linear k›
  have : F.inv.Additive := E.inverse_additive
  have : F.inv.Linear k := E.inverseLinear (R := k)
  let i (b' : B') : F.obj (F.inv.obj b') ≅ b' := E.counitIso.app b'
  have hi {b' c' : B'} (ψ : b' ⟶ c') : F.map (F.inv.map ψ) = (i b').hom ≫ ψ ≫ (i c').inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact E.counitIso.hom.naturality ψ
  have hr : T'.IsRestriction T'' (F.inv ⋙ G) := by
    refine ⟨fun b' ψ => (hG.1 _ _).trans ((hF.1 _ _).symm.trans ?_), fun b' c =>
      (hG.2 _ _).trans (congrArg G.map (F.map_injective ?_))⟩
    · rw [hi, T'.boundaryTrace_comm, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    · refine (hF.2 _ _).symm.trans (Eq.trans ?_ (hi (T'.toEnd b' c)).symm)
      rw [← Category.assoc, Iso.eq_comp_inv, T'.central]
  obtain ⟨b', e⟩ := h' B'' T'' (F.inv ⋙ G) hr b''
  exact ⟨F.inv.obj b', e⟩

end General

section Algebra

variable {k : Type u₁} [Field k] {C : CommFrobeniusAlgebra.{u₁, v} k} {B : Type u} [Category.{v} B]
  [Preadditive B] [Linear k B] (T : BoundaryTheory C B)

/-- The category of boundary conditions is maximal exactly when its open and closed algebra is. -/
theorem toOpenClosedAlgebra_isMaximal_iff :
    (toOpenClosedAlgebra T).IsMaximal ↔ IsMaximalBoundary T := by
  refine ⟨fun h B' _ _ _ T' F _ _ _ _ hF =>
    (essSurj_of_toOpenClosedAlgebra_isMaximal T h B' T' F hF).mem_essImage, fun h E => ?_⟩
  let G : B ⥤ Conditions E.𝒯' :=
    { obj := fun a => E.F.obj a
      map := fun {a b} f => E.F.map (X := b) (Y := a) f
      map_id := fun a => E.F.map_id a
      map_comp := fun {a b c} f g => E.F.map_comp (X := c) (Y := b) (Z := a) g f }
  have := E.full
  have := E.faithful
  have hfull : G.Full := ⟨fun f => E.F.map_surjective f⟩
  have hfaith : G.Faithful := ⟨fun h => E.F.map_injective h⟩
  have hG := E.trace_map
  have := additive_of_boundaryTrace T (conditionsTheory E.𝒯') (F := G) hG
  have := linear_of_boundaryTrace T (conditionsTheory E.𝒯') (F := G) hG
  refine ⟨fun b => ?_⟩
  obtain ⟨a, ⟨i⟩⟩ := h (Conditions E.𝒯') (conditionsTheory E.𝒯') G
    ⟨hG, fun a c => (E.closedToOpen_map a c).symm⟩ b
  exact ⟨a, ⟨⟨i.inv, i.hom, i.hom_inv_id, i.inv_hom_id⟩⟩⟩

end Algebra

section VectorSpaces

variable (s : ℂ) (hs : s ≠ 0)

/-- The vector spaces at one point are maximal. -/
theorem vect_isMaximalBoundary : IsMaximalBoundary (vect s hs) :=
  (isMaximal_iff _).1 (vect_isMaximal s hs)

/-- A full subcategory of the vector spaces at one point is maximal exactly when it contains a space
of every dimension. -/
theorem pullback_isMaximalBoundary_iff (P : ObjectProperty (FGModuleCat.{0} ℂ)) :
    IsMaximalBoundary (pullback (C := point s hs) (vect s hs) P.ι) ↔
      ∀ n : ℕ, ∃ V, P V ∧ Module.finrank ℂ V = n := by
  rw [isMaximalBoundary_iff_of_isRestriction _ _ (vect_isMaximalBoundary s hs) P.ι
    (isRestriction_pullback _ _)]
  refine ⟨fun h n => ?_, fun h V => ?_⟩
  · obtain ⟨V, ⟨e⟩⟩ := h (FGModuleCat.of ℂ (Fin n → ℂ))
    exact ⟨V.1, V.2, (FGModuleCat.isoToLinearEquiv e).finrank_eq.trans
      (Module.finrank_fin_fun (R := ℂ))⟩
  · obtain ⟨W, hW, e⟩ := h (Module.finrank ℂ V)
    exact ⟨⟨W, hW⟩, ⟨(LinearEquiv.ofFinrankEq W V e).toFGModuleCatIso⟩⟩

/-- A category of boundary conditions with finite direct sums and images of idempotents need not be
maximal: to the vector spaces at one of two points those at the other can be added. -/
theorem exists_complete_not_isMaximalBoundary : ∃ (C : CommFrobeniusAlgebra.{0, 0} ℂ) (B : Type 1)
    (_ : Category.{0} B) (_ : Preadditive B) (_ : Linear ℂ B) (T : BoundaryTheory C B),
    HasFiniteBiproducts B ∧ IsIdempotentComplete B ∧ ¬ IsMaximalBoundary T :=
  ⟨two, FGModuleCat.{0} ℂ, _, _, _, vectAt 0, .of_hasFiniteProducts, inferInstance,
    fun h => vectAt_not_isMaximal ((isMaximal_iff _).2 h)⟩

/-- The vector spaces over any field are maximal for the traces of matrices. -/
theorem vectorSpaces_isMaximalBoundary (k : Type) [Field k] :
    IsMaximalBoundary (vectorSpaces k) := by
  have : HasFiniteBiproducts (FGModuleCat.{0} k) := .of_hasFiniteProducts
  have h : (vectorSpaces k).adjoint (FGModuleCat.of k k) (𝟙 _) = (1 : k) :=
    (LinearMap.trace_id k k).trans (by rw [Module.finrank_self, Nat.cast_one])
  exact (isMaximal_iff _).1 (isMaximal_of_isUnit (vectorSpaces k) (FGModuleCat.of k k)
    (h ▸ isUnit_one (M := k)))

/-- An enlargement has to contain the category as a full subcategory. Over the field with two
elements `V ↦ V³` preserves the traces and is faithful, and the line is not among its values. -/
theorem vectorSpaces_isMaximalBoundary_of_not_full : IsMaximalBoundary (vectorSpaces (ZMod 2)) ∧
    ∃ (F : FGModuleCat.{0} (ZMod 2) ⥤ FGModuleCat.{0} (ZMod 2)) (_ : F.Additive)
      (_ : F.Linear (ZMod 2)) (_ : F.Faithful),
      (vectorSpaces (ZMod 2)).IsRestriction (vectorSpaces (ZMod 2)) F ∧ ¬ F.EssSurj :=
  ⟨vectorSpaces_isMaximalBoundary _, tripled _, inferInstance, inferInstance, inferInstance,
    isRestriction_tripled, not_essSurj_tripled⟩

end VectorSpaces

end FurtherNotions.MaximalBoundarySanity

end
