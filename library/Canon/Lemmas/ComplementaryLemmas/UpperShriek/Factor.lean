import Canon.Lemmas.ComplementaryLemmas.UpperShriek.Existence
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.QuasiFinite

/-!
# Quasi-finite ring maps are étale over finite ones

By Zariski's main theorem a quasi-finite ring map of finite type is the composition of a finite map
and an étale map (`exists_finite_etale`).
-/

universe u

namespace ComplementaryLemmas.UpperShriek

open CategoryTheory

section

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

/-- A conductor lies in a finite subalgebra. -/
theorem IsConductor.exists_subalgebra {J : Submodule A B} (hJ : IsConductor A B J) :
    ∃ S : Subalgebra A B, Module.Finite A S ∧ ∀ x ∈ J, x ∈ S := by
  let S : Subalgebra A B := (1 ⊔ J).toSubalgebra (le_sup_left (a := (1 : Submodule A B))
    (Submodule.one_le.1 le_rfl)) fun x y hx hy => by
      have : (1 ⊔ J) * (1 ⊔ J) ≤ 1 ⊔ J := by
        rw [Submodule.sup_mul, one_mul, Submodule.mul_sup, mul_one]
        exact sup_le le_rfl (sup_le le_sup_right (hJ.mul_le.trans le_sup_right))
      exact this (Submodule.mul_mem_mul hx hy)
  have hSfg : S.toSubmodule.FG := by
    rw [Submodule.toSubalgebra_toSubmodule]
    exact Submodule.FG.sup ⟨{1}, by simp [Submodule.one_eq_span]⟩ hJ.fg
  exact ⟨S, ⟨(Submodule.fg_top _).2 hSfg⟩, fun x hx => le_sup_right (α := Submodule A B) hx⟩

/-- A subalgebra that contains a conductor agrees with the algebra away from each element of the
conductor. -/
theorem IsConductor.isLocalization_away {J : Submodule A B} (hJ : IsConductor A B J)
    {S : Subalgebra A B} (hS : ∀ x ∈ J, x ∈ S) {x : B} (hx : x ∈ J) :
    IsLocalization.Away (⟨x, hS x hx⟩ : S) (Localization.Away x) where
  map_units y := by
    obtain ⟨_, n, rfl⟩ := y
    rw [IsScalarTower.algebraMap_apply S B]
    exact IsLocalization.map_units _ (⟨x ^ n, n, rfl⟩ : Submonoid.powers x)
  surj z := by
    obtain ⟨n, b, h⟩ := IsLocalization.Away.surj x z
    obtain ⟨m, hm⟩ := hJ.exists_mul_mem b
    refine ⟨⟨⟨b * x ^ (m + 1), hS _ (hm _ (Submodule.pow_mem_pow J hx _))⟩,
      ⟨_, n + (m + 1), rfl⟩⟩, ?_⟩
    rw [IsScalarTower.algebraMap_apply S B (Localization.Away x),
      IsScalarTower.algebraMap_apply S B (Localization.Away x)]
    change z * algebraMap B _ (x ^ (n + (m + 1))) = algebraMap B _ (b * x ^ (m + 1))
    rw [pow_add, map_mul, map_mul, ← mul_assoc, map_pow, h]
  exists_of_eq {a a'} h := by
    rw [IsScalarTower.algebraMap_apply S B (Localization.Away x),
      IsScalarTower.algebraMap_apply S B (Localization.Away x)] at h
    obtain ⟨⟨_, n, rfl⟩, h⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers x) h
    exact ⟨⟨_, n, rfl⟩, Subtype.ext h⟩

/-- An algebra is étale over a subalgebra that contains a conductor. -/
theorem IsConductor.etale {J : Submodule A B} (hJ : IsConductor A B J) {S : Subalgebra A B}
    (hS : ∀ x ∈ J, x ∈ S) : (algebraMap S B).Etale :=
  RingHom.Etale.ofLocalizationSpanTarget _ _ hJ.span_eq_top fun x => by
    have := hJ.isLocalization_away hS x.2
    have : Algebra.Etale S (Localization.Away (x : B)) := .of_isLocalizationAway ⟨x, hS x x.2⟩
    exact (RingHom.etale_algebraMap (R := S) (S := Localization.Away (x : B))).2 this

end

variable {A B : CommRingCat.{u}}

/-- **Zariski's main theorem**: a quasi-finite ring map of finite type is finite followed by
étale. -/
theorem exists_finite_etale (f : A ⟶ B) (hq : f.hom.QuasiFinite) (ht : f.hom.FiniteType) :
    ∃ (C : CommRingCat.{u}) (g : A ⟶ C) (h : C ⟶ B), g.hom.Finite ∧ h.hom.Etale ∧ g ≫ h = f := by
  let := f.hom.toAlgebra
  have : Algebra.QuasiFinite A B := hq
  have : Algebra.FiniteType A B := ht
  obtain ⟨J, hJ⟩ := exists_isConductor (A := A) (B := B)
  obtain ⟨S, hfin, hS⟩ := hJ.exists_subalgebra
  exact ⟨.of S, CommRingCat.ofHom (algebraMap A S), CommRingCat.ofHom (algebraMap S B), hfin,
    hJ.etale hS, rfl⟩

end ComplementaryLemmas.UpperShriek
