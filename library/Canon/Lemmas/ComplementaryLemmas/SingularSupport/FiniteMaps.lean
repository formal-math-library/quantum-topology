import Canon.Lemmas.Algebra.Homology.DerivedCategory.NoetherianHomology
import Canon.Lemmas.MainEquivalence.FieldPoints.FiniteMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Hypercohomology
import Mathlib.Algebra.DirectSum.Module
import Mathlib.CategoryTheory.Shift.ShiftedHom

/-!
# Maps between compact complexes of modules over a noetherian ring

Over a commutative noetherian ring, the maps from a compact complex to all shifts of a compact
complex form together a finitely generated module.

## Main results

* `ComplementaryLemmas.finite_directSum_shiftedHom`
-/

universe w v u

open CategoryTheory Limits Pretriangulated CategoryTheory.Triangulated.CompactThick
open SatakeTheory.MainEquivalence (noetherianMapsTo)
open scoped ZeroObject DirectSum

noncomputable section

namespace ComplementaryLemmas

section General

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]

/-- The objects with nonzero maps to finitely many shifts of `N` only. -/
def boundedMapsToShifts (N : C) : ObjectProperty C := fun X =>
  ∃ b : ℤ, ∀ n : ℤ, b < |n| → ∀ f : X ⟶ N⟦n⟧, f = 0

instance (N : C) : (boundedMapsToShifts N).IsStableUnderRetracts where
  of_retract r := fun ⟨b, hb⟩ => ⟨b, fun n hn f => by
    rw [← Category.id_comp f, ← r.retract, Category.assoc, hb n hn (r.r ≫ f), comp_zero]⟩

instance [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (N : C) :
    (boundedMapsToShifts N).IsTriangulated where
  exists_zero := ⟨0, isZero_zero C, 0, fun _ _ _ => (isZero_zero C).eq_of_src _ _⟩
  isStableUnderShiftBy m := ⟨fun X ⟨b, hb⟩ => ⟨b + |m|, fun n hn f => by
    let i : (N⟦n - m⟧)⟦m⟧ ≅ N⟦n⟧ :=
      (shiftFunctorAdd' C (n - m) m n (sub_add_cancel n m)).symm.app N
    obtain ⟨g, hg⟩ := (shiftFunctor C m).map_surjective (f ≫ i.inv)
    have hb' : b < |n - m| := by
      have := abs_sub_abs_le_abs_sub n m
      omega
    rw [← cancel_mono i.inv, ← hg, hb _ hb' g, Functor.map_zero, zero_comp]⟩⟩
  ext₂' T hT := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    refine ObjectProperty.le_isoClosure _ _ ⟨max a b, fun n hn f => ?_⟩
    obtain ⟨g, rfl⟩ := Triangle.yoneda_exact₂ T hT f (ha n (lt_of_le_of_lt (le_max_left _ _) hn) _)
    rw [hb n (lt_of_le_of_lt (le_max_right _ _) hn) g, comp_zero]

end General

variable {R : Type u} [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- The maps from the free module of rank one to a complex embed into its homology. -/
def homFreeToHomology (X : DerivedCategory (ModuleCat.{u} R)) :
    ((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of R R) ⟶ X) →ₗ[R]
      (DerivedCategory.homologyFunctor (ModuleCat.{u} R) 0).obj X :=
  have := StatementNotions.WebsterWilliamson.linear_homologyFunctor (R := R) (C := ModuleCat.{u} R) 0
  { toFun f := ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) 0).map f).hom
      ((DerivedCategory.singleHomologyIso (ModuleCat.of R R)).inv.hom (1 : R))
    map_add' f g := by rw [Functor.map_add]; rfl
    map_smul' a f := by rw [Functor.map_smul]; rfl }

theorem homFreeToHomology_injective (X : DerivedCategory (ModuleCat.{u} R)) :
    Function.Injective (homFreeToHomology X) := by
  intro f g h
  obtain ⟨e, -, he⟩ := DerivedCategory.existsUnique_map_homologyFunctor (P := ModuleCat.of R R)
    ((DerivedCategory.singleHomologyIso (ModuleCat.of R R)).inv ≫
      (DerivedCategory.homologyFunctor (ModuleCat.{u} R) 0).map g)
  refine (he f ?_).trans (he g rfl).symm
  ext
  exact h

/-- The maps from the free module of rank one to the shifts of a compact complex over a noetherian
ring form noetherian modules, and vanish for all but finitely many shifts. -/
theorem noetherianMapsTo_free [IsNoetherianRing R] {N : DerivedCategory (ModuleCat.{u} R)}
    (hN : factorsFiniteSums.{u} _ N) :
    noetherianMapsTo R N ((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of R R)) ∧
      boundedMapsToShifts N ((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of R R)) := by
  obtain ⟨hfin, b, hb⟩ := DerivedCategory.noetherianHomology_of_factorsFiniteSums hN
  let H := DerivedCategory.homologyFunctor (ModuleCat.{u} R) 0
  let e (n : ℤ) : H.obj (N⟦n⟧) ≅ (DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj N :=
    (H.shiftIso n 0 n (add_zero n)).app N
  refine ⟨fun n => ?_, b, fun n hn f => homFreeToHomology_injective _ ?_⟩
  · have := hfin n
    have : IsNoetherian R (H.obj (N⟦n⟧)) := isNoetherian_of_linearEquiv (e n).symm.toLinearEquiv
    exact isNoetherian_of_injective _ (homFreeToHomology_injective (N⟦n⟧))
  · have := ModuleCat.subsingleton_of_isZero ((hb n hn).of_iso (e n))
    exact Subsingleton.elim (α := H.obj (N⟦n⟧)) _ _

/-- **The maps between two compact complexes**, of all degrees together, form a finitely generated
module over a noetherian ring. -/
theorem finite_directSum_shiftedHom [IsNoetherianRing R] {M N : DerivedCategory (ModuleCat.{u} R)}
    (hM : factorsFiniteSums.{u} _ M) (hN : factorsFiniteSums.{u} _ N) :
    Module.Finite R (⨁ n : ℤ, ShiftedHom M N n) := by
  have h (P : ObjectProperty (DerivedCategory (ModuleCat.{u} R))) [P.IsTriangulated]
      [P.IsStableUnderRetracts]
      (hP : P ((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of R R))) : P M :=
    prop_of_factorsFiniteSums.{u} (fun _ : PUnit.{u + 1} => _) P
      (fun _ => DerivedCategory.factorsFiniteSums_free) (fun _ => hP)
      (fun X hX => DerivedCategory.isZero_of_free_shift (hX .unit)) hM
  have hfin := h _ (noetherianMapsTo_free hN).1
  obtain ⟨b, hb⟩ := h _ (noetherianMapsTo_free hN).2
  have hfin' (n : ℤ) : Module.Finite R (ShiftedHom M N n) := by
    have := hfin n
    exact inferInstanceAs (Module.Finite R (M ⟶ N⟦n⟧))
  let s : Finset ℤ := Finset.Icc (-b) b
  let L : ((n : s) → ShiftedHom M N (n : ℤ)) →ₗ[R] ⨁ n : ℤ, ShiftedHom M N n :=
    ∑ n : s, (DirectSum.lof R ℤ (fun n : ℤ => ShiftedHom M N n) n).comp (LinearMap.proj n)
  refine Module.Finite.of_surjective L (LinearMap.range_eq_top.1 (eq_top_iff.2 fun x _ => ?_))
  induction x using DirectSum.induction_on with
  | zero => exact zero_mem _
  | of n f =>
    by_cases hn : n ∈ s
    · refine ⟨Pi.single ⟨n, hn⟩ f, ?_⟩
      simp only [L, LinearMap.sum_apply]
      rw [Finset.sum_eq_single ⟨n, hn⟩ (fun m _ hm => by
        rw [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_of_ne hm, map_zero]) (by simp)]
      rw [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_same, DirectSum.lof_eq_of]
    · have hf : f = 0 := hb n (by
        simp only [s, Finset.mem_Icc, not_and_or, not_le] at hn
        rcases hn with hn | hn
        · exact lt_of_lt_of_le (by omega) (neg_le_abs n)
        · exact lt_of_lt_of_le hn (le_abs_self n)) f
      rw [hf, map_zero]
      exact zero_mem _
  | add x y hx hy => exact add_mem (hx trivial) (hy trivial)

end ComplementaryLemmas
