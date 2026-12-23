import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.PolynomialAlgebra
import Canon.AlgebraicGeometry.Perverse.Semismall.Sanity


universe u
open CategoryTheory Limits TopologicalSpace Polynomial

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

theorem semismallDefect_coe_add_topologicalKrullDim :
    (f.semismallDefect : WithBot ℕ∞) + topologicalKrullDim X =
      topologicalKrullDim ↥(pullback f f : Scheme.{u}) := by
  have hle : topologicalKrullDim X ≤ topologicalKrullDim ↥(pullback f f : Scheme.{u}) :=
    (pullback.diagonal f).isEmbedding.isInducing.topologicalKrullDim_le
  unfold semismallDefect
  rcases isEmpty_or_nonempty X with hX | hX
  · have : IsEmpty ↥(pullback f f : Scheme.{u}) := ⟨fun p => isEmptyElim (pullback.fst f f p)⟩
    simp [AlgebraicGeometry_Perverse_Semismall_Sanity.dim_eq_bot]
  · obtain ⟨b, hb⟩ := WithBot.ne_bot_iff_exists.mp
      (AlgebraicGeometry_Perverse_Semismall_Sanity.dim_ne_bot (T := X))
    obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_le_ne_bot
      (AlgebraicGeometry_Perverse_Semismall_Sanity.dim_ne_bot (T := X)) hle)
    rw [← ha, ← hb] at hle ⊢
    rw [WithBot.unbotD_coe, WithBot.unbotD_coe, ← WithBot.coe_add,
      tsub_add_cancel_of_le (WithBot.coe_le_coe.mp hle)]

theorem semismallDefect_eq_natCast_sub {m n : ℕ} (hX : topologicalKrullDim X = n)
    (hP : topologicalKrullDim ↥(pullback f f : Scheme.{u}) = m) :
    n ≤ m ∧ f.semismallDefect = ((m - n : ℕ) : ℕ∞) := by
  have hle : topologicalKrullDim X ≤ topologicalKrullDim ↥(pullback f f : Scheme.{u}) :=
    (pullback.diagonal f).isEmbedding.isInducing.topologicalKrullDim_le
  rw [hX, hP] at hle
  have hnm : n ≤ m := by exact_mod_cast hle
  refine ⟨hnm, ?_⟩
  unfold semismallDefect
  rw [hX, hP]
  change ((m : ℕ∞) : WithBot ℕ∞).unbotD 0 - ((n : ℕ∞) : WithBot ℕ∞).unbotD 0 = _
  rw [WithBot.unbotD_coe, WithBot.unbotD_coe, ENat.natCast_sub]

theorem semismallDefect_of_topologicalKrullDim_eq_top (h : topologicalKrullDim X = ⊤) :
    f.semismallDefect = 0 := by
  have hle : topologicalKrullDim X ≤ topologicalKrullDim ↥(pullback f f : Scheme.{u}) :=
    (pullback.diagonal f).isEmbedding.isInducing.topologicalKrullDim_le
  rw [h, top_le_iff] at hle
  unfold semismallDefect
  rw [h, hle]
  rfl

theorem semismallDefect_affineLine (K : Type u) [Field K] :
    (Spec.map (CommRingCat.ofHom (C : K →+* K[X]))).semismallDefect = 1 := by
  have hC : (C : K →+* K[X]) = algebraMap K K[X] := rfl
  have hP : topologicalKrullDim ↥(pullback (Spec.map (CommRingCat.ofHom (C : K →+* K[X])))
      (Spec.map (CommRingCat.ofHom (C : K →+* K[X]))) : Scheme.{u}) = ((2 : ℕ) : WithBot ℕ∞) := by
    rw [hC, IsHomeomorph.topologicalKrullDim_eq _
      (pullbackSpecIso K K[X] K[X]).hom.homeomorph.isHomeomorph]
    refine (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans ?_
    rw [← ringKrullDim_eq_of_ringEquiv (polyEquivTensor K K[X]).toRingEquiv,
      Polynomial.ringKrullDim_of_isNoetherianRing, Polynomial.ringKrullDim_of_isNoetherianRing,
      ringKrullDim_eq_zero_of_field]
    rfl
  have hX : topologicalKrullDim ↥(Spec (.of K[X])) = ((1 : ℕ) : WithBot ℕ∞) := by
    refine (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans ?_
    rw [Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
    rfl
  rw [(semismallDefect_eq_natCast_sub _ hX hP).2]
  rfl

end AlgebraicGeometry.Scheme.Hom
