import Canon.AlgebraicTopology.Chromatic.PerfectSpaces
import Canon.AlgebraicTopology.StableHomotopy.ExtendedSupercohomology.Sanity
import Canon.Lemmas.ComplementaryLemmas.PeriodicHomology.Periodic
import Mathlib.CategoryTheory.Retract
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Tests for perfect spaces

For periodic homology with coefficients in a field, a discrete space is perfect exactly when it is
finite, and for the same homology shifted by one degree no space with a point is.
-/

namespace ComplementaryLemmas.IsPerfectFor

open CategoryTheory Limits

section

universe v

variable {𝒮 : Type*} [Category* 𝒮] {R : Type*} [Ring R] {h : ℤ → 𝒮 ⥤ ModuleCat.{v} R}

/-- A retract of a perfect object is perfect. -/
theorem of_retract {X Y : 𝒮} (r : Retract X Y) (hY : IsPerfectFor h Y) : IsPerfectFor h X := by
  have hr (k : ℤ) : Function.Surjective ((h k).map r.r) := fun x ↦
    ⟨(h k).map r.i x, by rw [← ModuleCat.comp_apply, ← Functor.map_comp, r.retract,
      CategoryTheory.Functor.map_id, ModuleCat.id_apply]⟩
  have := hY.1
  refine ⟨Module.Finite.of_surjective ((h 0).map r.r).hom (hr 0), fun k hk ↦ ?_⟩
  have := hY.2 k hk
  exact (hr k).subsingleton

/-- Perfect objects are closed under isomorphisms. -/
theorem iff_of_iso {X Y : 𝒮} (e : X ≅ Y) : IsPerfectFor h X ↔ IsPerfectFor h Y :=
  ⟨of_retract ⟨e.inv, e.hom, e.inv_hom_id⟩, of_retract ⟨e.hom, e.inv, e.hom_inv_id⟩⟩

end

section

universe u

open PeriodicHomology

variable (k : Type u) [Field k]

/-- For homology with coefficients in `k[t, 1/t]`, a discrete space is perfect exactly when it is
finite. -/
theorem discrete_iff (T : Type u) :
    IsPerfectFor (fun i : ℤ ↦ periodicHomology k i) (discreteSpace.obj T) ↔ Finite T := by
  let e : (T →₀ k) ≃ₗ[k] (periodicHomology k ((0 : ℤ) : ZMod 2)).obj (discreteSpace.obj T) :=
    Int.cast_zero (R := ZMod 2) ▸ ((periodicDiscreteIso k).app T).toLinearEquiv
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨Module.Finite.equiv e, fun i hi ↦ ?_⟩⟩
  · have := h.1
    have := Module.Finite.equiv e.symm
    exact Module.Finite.finite_basis (Finsupp.basisSingleOne (R := k) (ι := T))
  · have := isZero_periodicHomology_discrete k T
    rw [← hi.intCast_zmod_two] at this
    exact ModuleCat.subsingleton_of_isZero this

/-- Homology with coefficients in `k[t, 1/t]`, shifted by one degree: a space with a point is not
perfect, as its homology in odd degrees is not zero. -/
theorem not_shift (T : Type u) [Nonempty T] :
    ¬ IsPerfectFor (fun i : ℤ ↦ periodicHomology k (i + 1)) (discreteSpace.obj T) := fun h ↦ by
  have h₁ : Subsingleton
      ((periodicHomology k (((1 : ℤ) : ZMod 2) + 1)).obj (discreteSpace.obj T)) := h.2 1 odd_one
  rw [show ((1 : ℤ) : ZMod 2) + 1 = 0 by decide] at h₁
  exact not_subsingleton (T →₀ k)
    (@Equiv.subsingleton _ _ ((periodicDiscreteIso k).app T).toLinearEquiv.toEquiv h₁)

end

end ComplementaryLemmas.IsPerfectFor

namespace LubinTateSpectrum.MoravaK

universe u v

open ComplementaryLemmas ComplementaryLemmas.MoravaCoefficients CategoryTheory ExtendedSupercohomology
  IsLocalRing Limits MonoidalCategory Opposite Pretriangulated SequentialSpectrum

variable {C : Type*} [Category.{v} C] [Preadditive C] [HasShift C ℤ] [MonoidalCategory C]
  [MonoidalPreadditive C] {D : Type*} [Category* D] [MonoidalCategory D] [Preadditive D]
  [MonoidalPreadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {P : Operad.EInfinityPair.{u}} {U : D ⥤ C} [U.LaxMonoidal]
  [U.Additive]

section Discrete

variable {T : Type u} [TopologicalSpace T] [DiscreteTopology T]

open Classical in
/-- The based map that sends one point to the point and the others to the base point. -/
noncomputable def toPointMap (t : T) : C(T ⊕ PUnit.{u + 1}, PUnit.{u + 1} ⊕ PUnit.{u + 1}) :=
  ⟨Sum.elim (fun s ↦ if s = t then Sum.inl PUnit.unit else Sum.inr PUnit.unit) Sum.inr,
    continuous_of_discreteTopology⟩

/-- The projection of the suspension spectrum of a discrete space to the summand of a point. -/
noncomputable def toPoint (t : T) :
    suspensionPlus.obj (TopCat.of T) ⟶ suspensionPlus.obj (TopCat.of PUnit.{u + 1}) :=
  toHomotopyCategory.map (suspensionSpectrumMap (toPointMap t) rfl)

/-- The projection to the summand of a point is the identity on this summand. -/
theorem map_toPoint_self (t : T) :
    suspensionPlus.map (TopCat.ofHom (.const PUnit.{u + 1} t)) ≫ toPoint t = 𝟙 _ := by
  refine (toHomotopyCategory.map_comp _ _).symm.trans
    ((congrArg toHomotopyCategory.map ?_).trans (toHomotopyCategory.map_id _))
  ext n z
  induction z using Quotient.inductionOn with
  | _ q =>
    obtain ⟨v, x | x⟩ := q
    · exact congrArg (fun w ↦ Quotient.mk _ (v, w)) (if_pos rfl)
    · rfl

/-- The projection to the summand of a point is zero on the other summands. -/
theorem map_toPoint_of_ne {s t : T} (h : s ≠ t) :
    suspensionPlus.map (TopCat.ofHom (.const PUnit.{u + 1} s)) ≫ toPoint t = 0 := by
  refine (toHomotopyCategory.map_comp _ _).symm.trans
    ((congrArg toHomotopyCategory.map ?_).trans (toHomotopyCategory.map_zero _ _))
  ext n z
  induction z using Quotient.inductionOn with
  | _ q =>
    obtain ⟨v, x | x⟩ := q
    · exact Quotient.sound (Or.inr ⟨Or.inr (if_neg h), Or.inr rfl⟩)
    · exact Quotient.sound (Or.inr ⟨Or.inr rfl, Or.inr rfl⟩)

/-- A Noetherian module has only finitely many copies of a nonzero module as summands with
orthogonal projections. -/
theorem finite_of_projections {ι R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Nontrivial M] [IsNoetherian R N] (e : ι → M →ₗ[R] N)
    (c : ι → N →ₗ[R] M) (h₁ : ∀ t y, c t (e t y) = y) (h₂ : ∀ s t, s ≠ t → ∀ y, c t (e s y) = 0) :
    Finite ι := by
  refine WellFoundedGT.finite_of_iSupIndep (t := fun t ↦ LinearMap.range (e t)) (fun t ↦ ?_)
    fun t ht ↦ ?_
  · rw [Submodule.disjoint_def]
    rintro _ ⟨y, rfl⟩ hy
    have h₃ : ⨆ (s) (_ : s ≠ t), LinearMap.range (e s) ≤ LinearMap.ker (c t) :=
      iSup₂_le fun s hs ↦ by rintro _ ⟨z, rfl⟩; exact h₂ s t hs z
    rw [← h₁ t y, LinearMap.mem_ker.1 (h₃ hy), map_zero]
  · obtain ⟨y, hy⟩ := exists_ne (0 : M)
    exact hy (by rw [← h₁ t y, LinearMap.range_eq_bot.1 ht, LinearMap.zero_apply, map_zero])

end Discrete

end LubinTateSpectrum.MoravaK
