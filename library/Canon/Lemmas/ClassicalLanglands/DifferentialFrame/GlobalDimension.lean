import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.ExtVanishing
import Mathlib.CategoryTheory.Abelian.Projective.Dimension

/-!
# Finite projective dimension over a differential frame

Over a coordinate frame with regular symbol algebra of equidimension `2 n`, the syzygies of a
finitely generated module are projective from place `n` on. So every finitely generated module
has finite projective dimension.

## Main results

* `DifferentialFrame.hasProjectiveDimensionLT`
-/

open CategoryTheory MvPolynomial FilteredAlgebra

universe v u

noncomputable section

namespace FilteredAlgebra.SymbolRing

variable {D : Type v} {S : Type u} [Ring D] [CommRing S] [IsNoetherianRing S]
  (F : SymbolRing D S) {n : ℕ}

/-- A stage after the first is isomorphic to the relations of the one before. -/
theorem nonempty_linearEquiv_stage_sub (t : Stage D) (m : ℕ) :
    Nonempty (F.stageModule t (m + 1) ≃ₗ[D] (F.stage t m).sub) := by
  have hinj : Function.Injective (F.stageInclusion t m).hom :=
    (ModuleCat.mono_iff_injective _).1 (F.shortExact_stageSequence t m).mono_f
  refine ⟨(LinearEquiv.ofInjective _ hinj).trans (LinearEquiv.ofEq _ _ ?_)⟩
  refine (Submodule.range_liftQ _ _ _).trans ?_
  exact (F.isSymbolBasis_differential t m).range_vecMulLinear

/-- The presented modules have finite projective dimension. -/
theorem hasProjectiveDimensionLT_stageModule (weak : F.op.HasHeightBound n)
    (hreg : ∀ (P : Ideal S) [P.IsPrime], IsRegularLocalRing (Localization.AtPrime P))
    {N : ℕ} (hN : ∀ P : Ideal S, P.IsPrime → P.height ≤ N) (t : Stage D) :
    HasProjectiveDimensionLT (F.stageModule t 0) (n + 2) := by
  suffices key : ∀ j m : ℕ, n ≤ m + 1 + j → HasProjectiveDimensionLT (F.stageModule t m) (j + 2)
    from key n 0 (by omega)
  intro j
  induction j with
  | zero =>
    intro m hm
    have := F.projective_stage_sub weak hreg hN t (i := m) hm
    obtain ⟨e⟩ := F.nonempty_linearEquiv_stage_sub t m
    have : Projective (F.stageSequence t m).X₁ :=
      (IsProjective.iff_projective _).1 (Module.Projective.of_equiv e.symm)
    have : Projective (F.stageSequence t m).X₂ :=
      (IsProjective.iff_projective _).1 inferInstance
    exact (F.shortExact_stageSequence t m).hasProjectiveDimensionLT_X₃ 1 inferInstance inferInstance
  | succ j ih =>
    intro m hm
    have : Projective (F.stageSequence t m).X₂ :=
      (IsProjective.iff_projective _).1 inferInstance
    exact (F.shortExact_stageSequence t m).hasProjectiveDimensionLT_X₃ (j + 2)
      (ih (m + 1) (by omega)) inferInstance

end FilteredAlgebra.SymbolRing

namespace DifferentialFrame

variable {R : Type u} {D : Type v} [CommRing R] [Ring D] {n : ℕ} {Φ : DifferentialFrame R D n}
  [IsNoetherianRing R] {k : Type u} [Field k] [CharZero k] [Algebra k R] [Algebra.FiniteType k R]

/-- **Finite global dimension.** Every finitely generated module over a coordinate frame with
regular symbol algebra of equidimension `2 n` has projective dimension at most `n + 1`. -/
theorem hasProjectiveDimensionLT (hΦ : Φ.IsCoordinate k)
    (hreg : ∀ (P : Ideal (MvPolynomial (Fin n) R)) [P.IsPrime],
      IsRegularLocalRing (Localization.AtPrime P))
    (hdim : ∀ (P : Ideal (MvPolynomial (Fin n) R)) [P.IsPrime],
      (P.height : WithBot ℕ∞) + ringKrullDim (MvPolynomial (Fin n) R ⧸ P) = (n + n : ℕ))
    (M : ModuleCat.{v} D) [Module.Finite D M] : HasProjectiveDimensionLT M (n + 2) := by
  obtain ⟨t, ⟨f⟩⟩ := exists_stageModule_iso (Φ := Φ) M
  have := Φ.symbolRing.hasProjectiveDimensionLT_stageModule (Φ.hasHeightBound_op hΦ hdim) hreg
    (fun P hP => height_le_add_self hdim P) t
  exact hasProjectiveDimensionLT_of_iso f (n + 2)

end DifferentialFrame
