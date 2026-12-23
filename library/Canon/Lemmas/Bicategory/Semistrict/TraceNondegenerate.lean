import Canon.Lemmas.Bicategory.PlanarTraceCyclic
import Canon.Lemmas.Bicategory.Presemisimple.SimpleFactor
import Canon.Lemmas.Bicategory.Semistrict.FoldEquivalence
import Canon.Lemmas.CategoryTheory.Bicategory.SameComponent
import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-!
# The trace pairing of a prefusion 2-category is nondegenerate

In a prefusion 2-category with a pivotal structure over an algebraically closed field the
dimension of a simple 1-morphism is not zero, so neither is the dimension of a simple object,
and the trace pairing of the 2-morphisms `f ⟹ g` and `g ⟹ f` is a perfect pairing.  The
2-morphisms into and out of a 1-morphism are detected on simple 1-morphisms, so it is enough to
treat a simple one; bending carries it to a simple 1-morphism into the unit object, and there
the unit and the counit that make up the planar trace both span lines of 2-morphisms.

## Main results

* `CategoryTheory.Bicategory.SemistrictMonoidal.IsPrefusion.dim_ne_zero`,
  `CategoryTheory.Bicategory.SemistrictMonoidal.IsPrefusion.objDim_ne_zero`: dimensions of
  simple 1-morphisms and objects.
* `CategoryTheory.Bicategory.SemistrictMonoidal.IsPrefusion.eq_zero_of_tracePairing_left`,
  `CategoryTheory.Bicategory.SemistrictMonoidal.IsPrefusion.isPerfPair_tracePairing`: the
  pairing is perfect.
-/

namespace CategoryTheory

open Limits

universe w' w v u

namespace Bicategory.SemistrictMonoidal

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {k : Type w'} [Field k]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] {M : SemistrictMonoidal B}
  (h : M.IsPrefusion k) {P : M.PlanarPivotal} (V : Pivotal P) [IsAlgClosed k]

namespace IsPrefusion

include h

/-- Every 2-endomorphism of a simple 1-morphism of a prefusion 2-category is a scalar. -/
theorem exists_eq_smul_id {A X : B} (f : A ⟶ X) [Simple f] (φ : f ⟶ f) :
    ∃ c : k, φ = c • 𝟙 f := by
  have := (h.isFiniteSemisimpleCategory A X).toIsSemisimpleCategory
  have : Module.Finite k (End f) :=
    (h.isFiniteSemisimpleCategory A X).finiteDimensional_hom _ _
  obtain ⟨c, hc⟩ := (bijective_algebraMap_end_of_simple k f).2 φ
  exact ⟨c, hc.symm.trans (Algebra.algebraMap_eq_smul_one c)⟩

omit [IsAlgClosed k] in
/-- The right planar trace of the identity of a 1-morphism into the unit object whose
2-endomorphisms are the scalars, and which is not zero, is not zero. -/
theorem rightTrace_id_ne_zero {Y : B} (g : Y ⟶ M.tensorUnit)
    (hg : ∀ φ : g ⟶ g, ∃ c : k, φ = c • 𝟙 g) (hg0 : ¬IsZero g) :
    P.rightTrace (𝟙 g) ≠ 0 := by
  have := h.locallyLinear
  have := h.isPresemisimple.isLocallySemisimple
  have := (h.isFiniteSemisimpleCategory M.tensorUnit M.tensorUnit).toIsSemisimpleCategory
  have : Simple (𝟙 M.tensorUnit) := h.isPresemisimple.simple_id_of_isSimple h.isSimple_tensorUnit
  have hg0' : ¬IsZero (P.dual g) := (P.adj g).not_isZero_right hg0
  let η : 𝟙 M.tensorUnit ⟶ P.dual g ≫ g :=
    (P.adj (P.dual g)).unit ≫ eqToHom (congrArg (P.dual g ≫ ·) (P.dual_dual g))
  have hη : η ≠ 0 := fun h0 => (P.adj (P.dual g)).unit_ne_zero hg0' (by
    simpa [η] using congrArg
      (· ≫ eqToHom (congrArg (P.dual g ≫ ·) (P.dual_dual g)).symm) h0)
  obtain ⟨S, hS, p, hp⟩ := CategoryTheory.IsPresemisimple.exists_comp_simple_ne_zero hη
  have := CategoryTheory.IsPresemisimple.isIso_of_simple hp
  -- a left inverse of `η`
  let y : P.dual g ≫ g ⟶ 𝟙 M.tensorUnit := p ≫ inv (η ≫ p)
  have hy : η ≫ y = 𝟙 _ := by rw [← Category.assoc, IsIso.hom_inv_id]
  -- the adjunction makes the space of `y` a line, spanned by the counit
  let e := (P.adj g).homEquiv₁ (g := g) (h := 𝟙 M.tensorUnit)
  have hsmul : ∀ (c : k) β, e.symm (c • β) = c • e.symm β := fun c β => by
    simp [e, Adjunction.homEquiv₁_symm_apply, LocallyLinear.whiskerLeft_smul, Linear.comp_smul]
  obtain ⟨a, ha⟩ := hg (e.symm y ≫ (ρ_ g).hom)
  obtain ⟨b, hb⟩ := hg (e.symm (P.adj g).counit ≫ (ρ_ g).hom)
  have hb0 : b ≠ 0 := by
    rintro rfl
    refine (P.adj g).counit_ne_zero hg0 (e.symm.injective ?_)
    rw [zero_smul] at hb
    have := congrArg (· ≫ (ρ_ g).inv) hb
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, zero_comp] at this
    rw [this, ← zero_smul k (P.adj g).counit, hsmul, zero_smul]
  have hline : y = (a / b) • (P.adj g).counit := e.symm.injective <| by
    rw [hsmul, ← cancel_mono (ρ_ g).hom, Linear.smul_comp, ha, hb, smul_smul,
      div_mul_cancel₀ a hb0]
  intro h0
  have hε : η ≫ (P.adj g).counit = 0 := by
    simpa [PlanarPivotal.rightTrace, η] using h0
  exact id_nonzero (𝟙 M.tensorUnit) (by rw [← hy, hline, Linear.comp_smul, hε, smul_zero])

/-- The dimension of a simple 1-morphism of a prefusion 2-category is not zero. -/
theorem dim_ne_zero {A X : B} (f : A ⟶ X) [Simple f] : h.dim V f ≠ 0 := by
  have := h.locallyLinear
  have := h.isPresemisimple.isLocallySemisimple
  let F : (A ⟶ X) ⥤ (M.tensorObj A (V.dualObj X) ⟶ M.tensorUnit) :=
    M.tensorRight (V.dualObj X) ⋙ postcomp _ (V.ev X)
  have : F.IsEquivalence := V.isEquivalence_bend M A X
  have hsmul : ∀ c : k, F.map (c • 𝟙 f) = c • 𝟙 (F.obj f) := fun c => by
    rw [← F.map_id]
    change (M.tensorRight _).map (c • 𝟙 f) ▷ V.ev X = c • ((M.tensorRight _).map (𝟙 f) ▷ V.ev X)
    rw [h.tensorRight_map_smul, LocallyLinear.smul_whiskerRight]
  have hend : ∀ φ : F.obj f ⟶ F.obj f, ∃ c : k, φ = c • 𝟙 (F.obj f) := fun φ => by
    obtain ⟨c, hc⟩ := h.exists_eq_smul_id f (F.preimage φ)
    exact ⟨c, by rw [← F.map_preimage φ, hc, hsmul]⟩
  have hne : ¬IsZero (F.obj f) := fun hz => by
    refine id_nonzero f (F.map_injective ?_)
    exact hz.eq_of_src _ _
  intro h0
  refine h.rightTrace_id_ne_zero (P := P) (F.obj f) hend hne ?_
  have h1 : V.backTrace (𝟙 f) = 0 := h.endUnitEquiv.injective (h0.trans (map_zero _).symm)
  rw [← F.map_id]
  exact h1

/-- The dimension of a simple object of a prefusion 2-category is not zero. -/
theorem objDim_ne_zero {A : B} (hA : IsSimple A) : h.objDim V A ≠ 0 := by
  have := h.locallyLinear
  have := h.isPresemisimple.simple_id_of_isSimple hA
  exact h.dim_ne_zero V (𝟙 A)

/-- A 2-morphism that pairs to zero with every 2-morphism in the opposite direction is zero. -/
theorem eq_zero_of_tracePairing_left {A X : B} (f g : A ⟶ X) (α : f ⟶ g)
    (hα : ∀ β : g ⟶ f, h.tracePairing V f g α β = 0) : α = 0 := by
  have := (h.isFiniteSemisimpleCategory A X).toIsSemisimpleCategory
  by_contra hne
  obtain ⟨S, hS, ι, hι⟩ := CategoryTheory.IsPresemisimple.exists_simple_comp_ne_zero hne
  obtain ⟨T, hT, p, hp⟩ := CategoryTheory.IsPresemisimple.exists_comp_simple_ne_zero hι
  have := CategoryTheory.IsPresemisimple.isIso_of_simple hp
  refine h.dim_ne_zero V S ?_
  have h1 := hα (p ≫ inv ((ι ≫ α) ≫ p) ≫ ι)
  rw [h.tracePairing_comm V] at h1
  change h.endUnitEquiv (V.backTrace (α ≫ p ≫ inv ((ι ≫ α) ≫ p) ≫ ι)) = 0 at h1
  rw [← Category.assoc p, ← Category.assoc α, V.backTrace_comp_comm _ ι] at h1
  change h.endUnitEquiv (V.backTrace (𝟙 S)) = 0
  rw [← IsIso.hom_inv_id ((ι ≫ α) ≫ p)]
  simpa only [Category.assoc] using h1

/-- The trace pairing of a prefusion 2-category is perfect. -/
theorem isPerfPair_tracePairing {A X : B} (f g : A ⟶ X) :
    (h.tracePairing V f g).IsPerfPair := by
  have : FiniteDimensional k (f ⟶ g) :=
    (h.isFiniteSemisimpleCategory A X).finiteDimensional_hom _ _
  refine LinearMap.IsPerfPair.of_injective ?_ ?_
  · rw [injective_iff_map_eq_zero]
    exact fun α hα => h.eq_zero_of_tracePairing_left V f g α fun β => by rw [hα]; rfl
  · rw [injective_iff_map_eq_zero]
    exact fun β hβ => h.eq_zero_of_tracePairing_left V g f β fun α => by
      rw [h.tracePairing_comm V]
      exact LinearMap.congr_fun hβ α

end IsPrefusion

end Bicategory.SemistrictMonoidal

end CategoryTheory
