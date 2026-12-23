/-
Tori with a vanishing period for a subspace of the first cohomology, and the disjoint union.
-/
import Canon.Lemmas.CGP.TorusCylinder
import Mathlib.NumberTheory.Real.Irrational

/-!
# Tori with a vanishing period for a Lagrangian subspace

A subspace `L` of the first real cohomology of a space `X` *has a torus with a vanishing period*
when there is a continuous map `g` from the torus `ℝ² / ℤ²` to `X` such that the period along
the lower side of the unit square of the pull-back `g^* v` vanishes for every class `v` of `L`,
but not for every class of `X`.  For the Lagrangian subspace of a decorated surface this is a
property of the decorated surface read from its Lagrangian subspace alone.  A disjoint union has
it exactly when one of the two surfaces has it, a surface without points does not have it, and
among the tori with a Lagrangian line it tells the line of the second winding class from the
line of the first winding class plus `√2` times the second, although the cylinder over the torus
is a decorated cobordism between the two.

## Main definitions

* `Manifold.FlatTorus.HasVanishingPeriod`: the property.

## Main results

* `Manifold.FlatTorus.hasVanishingPeriod_comap_inf_comap`,
  `CGP.DecoratedSurface.hasVanishingPeriod_lagrangian_sum`: the disjoint union.
* `Manifold.FlatTorus.not_hasVanishingPeriod_of_isEmpty`: a space without points.
* `CGP.hasVanishingPeriod_lagrangian_lineTorus_windingClassTwo`,
  `CGP.not_hasVanishingPeriod_lagrangian_lineTorus_irrational`: the two tori.
-/

open AlgebraicTopology BordismB Manifold

namespace Manifold.FlatTorus

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The subspace `L` of the first real cohomology of the space `X` **has a torus with a vanishing
period**: there is a continuous map `g` from the torus `ℝ² / ℤ²` to `X` such that the first
period of `g^* v` vanishes for every class `v` of `L`, and does not vanish for some class of
`X`. -/
def HasVanishingPeriod (L : Submodule ℝ (singularCohomologyB ℝ X ℝ 1)) : Prop :=
  ∃ g : C(FlatTorus 2, X),
    (∃ y : singularCohomologyB ℝ X ℝ 1, periodOne ℝ (singularCohomologyB.map ℝ ℝ 1 g y) ≠ 0) ∧
    ∀ v ∈ L, periodOne ℝ (singularCohomologyB.map ℝ ℝ 1 g v) = 0

/-- In a space without points no subspace has a torus with a vanishing period. -/
theorem not_hasVanishingPeriod_of_isEmpty [IsEmpty X]
    (L : Submodule ℝ (singularCohomologyB ℝ X ℝ 1)) : ¬ HasVanishingPeriod L :=
  fun ⟨g, _⟩ => isEmptyElim (g 0)

/-- A continuous map from the torus to a disjoint union goes through one of the two pieces. -/
theorem exists_comp_sumInl_or_comp_sumInr (g : C(FlatTorus 2, X ⊕ Y)) :
    (∃ g' : C(FlatTorus 2, X), g = ContinuousMap.sumInl.comp g') ∨
      ∃ g' : C(FlatTorus 2, Y), g = ContinuousMap.sumInr.comp g' := by
  have : ConnectedSpace (FlatTorus 2) := (inferInstance : ConnectedSpace (UnitAddTorus (Fin 2)))
  rcases Sum.isPreconnected_iff.1 (isPreconnected_range g.continuous) with ⟨t, -, ht⟩ | ⟨t, -, ht⟩
  · obtain ⟨a, -, ha⟩ : g 0 ∈ Sum.inl '' t := ht ▸ Set.mem_range_self 0
    refine Or.inl ⟨(⟨Sum.elim id fun _ => a, continuous_id.sumElim continuous_const⟩ :
      C(X ⊕ Y, X)).comp g, ContinuousMap.ext fun z => ?_⟩
    obtain ⟨b, -, hb⟩ : g z ∈ Sum.inl '' t := ht ▸ Set.mem_range_self z
    change g z = Sum.inl (Sum.elim id (fun _ => a) (g z))
    rw [← hb]
    rfl
  · obtain ⟨a, -, ha⟩ : g 0 ∈ Sum.inr '' t := ht ▸ Set.mem_range_self 0
    refine Or.inr ⟨(⟨Sum.elim (fun _ => a) id, continuous_const.sumElim continuous_id⟩ :
      C(X ⊕ Y, Y)).comp g, ContinuousMap.ext fun z => ?_⟩
    obtain ⟨b, -, hb⟩ : g z ∈ Sum.inr '' t := ht ▸ Set.mem_range_self z
    change g z = Sum.inr (Sum.elim (fun _ => a) id (g z))
    rw [← hb]
    rfl

/-- The direct sum of two subspaces has a torus with a vanishing period exactly when one of the
two subspaces has one. -/
theorem hasVanishingPeriod_comap_inf_comap (L : Submodule ℝ (singularCohomologyB ℝ X ℝ 1))
    (L' : Submodule ℝ (singularCohomologyB ℝ Y ℝ 1)) :
    HasVanishingPeriod (L.comap (singularCohomologyB.map ℝ ℝ 1
        (ContinuousMap.sumInl : C(X, X ⊕ Y))) ⊓
      L'.comap (singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.sumInr : C(Y, X ⊕ Y)))) ↔
      HasVanishingPeriod L ∨ HasVanishingPeriod L' := by
  have hcomp : ∀ {Z : Type} [TopologicalSpace Z] (f : C(Z, X ⊕ Y)) (g : C(FlatTorus 2, Z))
      (b : singularCohomologyB ℝ (X ⊕ Y) ℝ 1),
      singularCohomologyB.map ℝ ℝ 1 (f.comp g) b =
        singularCohomologyB.map ℝ ℝ 1 g (singularCohomologyB.map ℝ ℝ 1 f b) := fun f g b =>
    LinearMap.congr_fun (singularCohomologyB.map_comp ℝ ℝ 1 f g) b
  constructor
  · rintro ⟨g, ⟨y, hy⟩, hv⟩
    rcases exists_comp_sumInl_or_comp_sumInr g with ⟨g', rfl⟩ | ⟨g', rfl⟩
    · refine Or.inl ⟨g', ⟨_, (hcomp _ g' y) ▸ hy⟩, fun v hv' => ?_⟩
      obtain ⟨b, hb, hb'⟩ := singularCohomologyB.exists_map_inl_eq_and_map_inr_eq_zero
        (R := ℝ) (A := ℝ) (Y := Y) 1 v
      have h := hv b (Submodule.mem_inf.2 ⟨Submodule.mem_comap.2 (hb ▸ hv'),
        Submodule.mem_comap.2 (hb' ▸ L'.zero_mem)⟩)
      rwa [hcomp, hb] at h
    · refine Or.inr ⟨g', ⟨_, (hcomp _ g' y) ▸ hy⟩, fun v hv' => ?_⟩
      obtain ⟨b, hb, hb'⟩ := singularCohomologyB.exists_map_inr_eq_and_map_inl_eq_zero
        (R := ℝ) (A := ℝ) (X := X) 1 v
      have h := hv b (Submodule.mem_inf.2 ⟨Submodule.mem_comap.2 (hb' ▸ L.zero_mem),
        Submodule.mem_comap.2 (hb ▸ hv')⟩)
      rwa [hcomp, hb] at h
  · rintro (⟨g, ⟨y, hy⟩, hv⟩ | ⟨g, ⟨y, hy⟩, hv⟩)
    · obtain ⟨b, hb, -⟩ := singularCohomologyB.exists_map_inl_eq_and_map_inr_eq_zero
        (R := ℝ) (A := ℝ) (Y := Y) 1 y
      refine ⟨ContinuousMap.sumInl.comp g, ⟨b, ?_⟩, fun v hv' => ?_⟩
      · rwa [hcomp, hb]
      · rw [hcomp]
        exact hv _ (Submodule.mem_inf.1 hv').1
    · obtain ⟨b, hb, -⟩ := singularCohomologyB.exists_map_inr_eq_and_map_inl_eq_zero
        (R := ℝ) (A := ℝ) (X := X) 1 y
      refine ⟨ContinuousMap.sumInr.comp g, ⟨b, ?_⟩, fun v hv' => ?_⟩
      · rwa [hcomp, hb]
      · rw [hcomp]
        exact hv _ (Submodule.mem_inf.1 hv').2

/-- The first period of the pull-back of the first winding class along a continuous map of the
torus is an integer. -/
theorem exists_int_periodOne_map_windingClassOne (g : C(FlatTorus 2, FlatTorus 2)) :
    ∃ k : ℤ, periodOne ℝ (singularCohomologyB.map ℝ ℝ 1 g (windingClassOne ℝ)) = k := by
  rw [windingClassOne, singularCohomologyB.map_mk, periodOne_mk]
  exact ⟨_, rfl⟩

/-- The first period of the pull-back of the second winding class along a continuous map of the
torus is an integer. -/
theorem exists_int_periodOne_map_windingClassTwo (g : C(FlatTorus 2, FlatTorus 2)) :
    ∃ k : ℤ, periodOne ℝ (singularCohomologyB.map ℝ ℝ 1 g (windingClassTwo ℝ)) = k := by
  rw [windingClassTwo, singularCohomologyB.map_mk, periodOne_mk]
  exact ⟨_, rfl⟩

/-- The line of the second winding class has a torus with a vanishing period: the torus
itself. -/
theorem hasVanishingPeriod_span_windingClassTwo :
    HasVanishingPeriod (Submodule.span ℝ {windingClassTwo ℝ}) := by
  refine ⟨ContinuousMap.id _, ⟨windingClassOne ℝ, ?_⟩, fun v hv => ?_⟩
  · rw [singularCohomologyB.map_id, LinearMap.id_apply, periodOne_windingClassOne]
    exact one_ne_zero
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
    rw [singularCohomologyB.map_id, LinearMap.id_apply, map_smul, periodOne_windingClassTwo,
      smul_zero]

/-- The first winding class plus `√2` times the second is not zero. -/
theorem windingClassOne_add_sqrt_two_smul_ne_zero :
    windingClassOne ℝ + √2 • windingClassTwo ℝ ≠ 0 := fun h => by
  have h1 := congrArg (periodOne ℝ) h
  rw [map_add, map_smul, periodOne_windingClassOne, periodOne_windingClassTwo, smul_zero,
    add_zero, map_zero] at h1
  exact one_ne_zero h1

/-- The line of the first winding class plus `√2` times the second has no torus with a vanishing
period: the periods of the pull-backs of the two winding classes are integers, and `√2` is
irrational. -/
theorem not_hasVanishingPeriod_span_irrational :
    ¬ HasVanishingPeriod (Submodule.span ℝ {windingClassOne ℝ + √2 • windingClassTwo ℝ}) := by
  rintro ⟨g, ⟨y, hy⟩, hv⟩
  obtain ⟨k, hk⟩ := exists_int_periodOne_map_windingClassOne g
  obtain ⟨l, hl⟩ := exists_int_periodOne_map_windingClassTwo g
  have h := hv _ (Submodule.mem_span_singleton_self _)
  rw [map_add, map_smul, map_add, map_smul, hk, hl, smul_eq_mul] at h
  have hl0 : l = 0 := by
    by_contra hne
    exact (irrational_sqrt_two.mul_intCast hne).ne_int (-k) (by push_cast; linarith)
  have hk0 : k = 0 := by
    rw [hl0, Int.cast_zero, mul_zero, add_zero] at h
    exact_mod_cast h
  apply hy
  have e := congrArg (fun z => periodOne ℝ (singularCohomologyB.map ℝ ℝ 1 g z))
    (eq_periodOne_smul_add_periodTwo_smul ℝ y)
  simp only [map_add, map_smul, hk, hl, hk0, hl0, Int.cast_zero, smul_zero, add_zero] at e
  exact e

end Manifold.FlatTorus

namespace CGP

variable {r : ℕ}

/-- The Lagrangian subspace of a disjoint union of two decorated surfaces has a torus with a
vanishing period exactly when that of one of the two has one. -/
theorem DecoratedSurface.hasVanishingPeriod_lagrangian_sum (S T : DecoratedSurface r) :
    FlatTorus.HasVanishingPeriod (S.sum T).lagrangian ↔
      FlatTorus.HasVanishingPeriod S.lagrangian ∨ FlatTorus.HasVanishingPeriod T.lagrangian :=
  FlatTorus.hasVanishingPeriod_comap_inf_comap S.lagrangian T.lagrangian

/-- The Lagrangian line of the torus with the line of the second winding class has a torus with
a vanishing period. -/
theorem hasVanishingPeriod_lagrangian_lineTorus_windingClassTwo (r : ℕ) :
    FlatTorus.HasVanishingPeriod (lineTorus r (FlatTorus.windingClassTwo ℝ)
      (FlatTorus.windingClassTwo_ne_zero ℝ)).lagrangian :=
  FlatTorus.hasVanishingPeriod_span_windingClassTwo

/-- The Lagrangian line of the torus with the line of the first winding class plus `√2` times
the second has no torus with a vanishing period. -/
theorem not_hasVanishingPeriod_lagrangian_lineTorus_irrational (r : ℕ) :
    ¬ FlatTorus.HasVanishingPeriod
      (lineTorus r (FlatTorus.windingClassOne ℝ + √2 • FlatTorus.windingClassTwo ℝ)
        FlatTorus.windingClassOne_add_sqrt_two_smul_ne_zero).lagrangian :=
  FlatTorus.not_hasVanishingPeriod_span_irrational

end CGP
