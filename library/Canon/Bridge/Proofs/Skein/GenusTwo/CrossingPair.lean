/-
Two simple closed curves of a surface crossing once: the cubic relation and the twist.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.OnePoint
import Canon.Other.Proofs.Lemmas.Skein.Curve.CrossingTorus
import Canon.Other.Proofs.Lemmas.Skein.Torus.HandleTwist
import Canon.Other.Proofs.Lemmas.Skein.Torus.PuncturedSymmetry

/-!
# The skeins of two curves crossing once

Two simple closed curves of an oriented surface crossing transversely in one point are the
longitude and the meridian of an embedded punctured torus. So their skeins `x`, `y` satisfy
`x²y - (A² + A⁻²) xyx + yx² = -(A² - A⁻²)² y`, and a twist along a positive band about the first
curve fixes `x` and carries `(A² - A⁻²) y` to `A xy - A⁻¹ yx` or `A yx - A⁻¹ xy`, by the sign of
the turn.

## Main results

* `Canon.Skein.Torus.exists_embedding_of_ncard_eq_one`: the embedded punctured torus;
* `Canon.SimpleClosedCurve.qSerre_of_crossing`: the cubic relation;
* `Canon.SimpleClosedCurve.inducedMap_twist_of_crossing`: the twist.
-/

noncomputable section

open scoped Manifold ContDiff
open Set Function
open Canon.Skein.Torus (planeManifoldOrientation)

namespace Canon

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] (o : ManifoldOrientation (𝓡 2) F)
  {a b : SimpleClosedCurve (𝓡 2) F}

namespace Skein.Torus

/-- Two simple closed curves crossing transversely in one point are the images of the standard
curves of an embedded punctured torus. -/
theorem exists_embedding_of_ncard_eq_one (ht : a.IsTransverse b)
    (h1 : (a.range ∩ b.range).ncard = 1) :
    ∃ (ι : punctured → F) (_ : ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞ ι) (_ : Injective ι)
      (_ : IsOrientationPreserving puncturedOrientation o ι),
      ι '' x₁.range = a.range ∧ ι '' x₂.range = b.range := by
  obtain ⟨a', b', hra, hrb, h0, ht', h1'⟩ := exists_shift_crossing ht h1
  obtain ⟨ι, hι, hi, ho, ha, hb⟩ :=
    exists_embedding_of_transverse o h0 ht' fun s t h => (h1' s t h).1
  refine ⟨ι, hι, hi, ho, ?_, ?_⟩
  · rw [← hra, SimpleClosedCurve.range, SimpleClosedCurve.range, ← range_comp]
    exact congrArg range (funext ha)
  · rw [← hrb, SimpleClosedCurve.range, SimpleClosedCurve.range, ← range_comp]
    rcases hb with hb | hb
    · exact congrArg range (funext hb)
    · rw [show ι ∘ x₂.toFun = b'.toFun ∘ (Equiv.neg ℝ) from funext hb]
      exact (Equiv.neg ℝ).surjective.range_comp _

end Skein.Torus

namespace SimpleClosedCurve

open Skein.Torus

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- **The cubic relation of two curves crossing once.** -/
theorem qSerre_of_crossing (ht : a.IsTransverse b) (h1 : (a.range ∩ b.range).ncard = 1) :
    SkeinAlgebra.mk o R A a.flatLift * SkeinAlgebra.mk o R A a.flatLift *
          SkeinAlgebra.mk o R A b.flatLift -
        ((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • (SkeinAlgebra.mk o R A a.flatLift *
          SkeinAlgebra.mk o R A b.flatLift * SkeinAlgebra.mk o R A a.flatLift) +
        SkeinAlgebra.mk o R A b.flatLift * SkeinAlgebra.mk o R A a.flatLift *
          SkeinAlgebra.mk o R A a.flatLift =
      -((A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) ^ 2 • SkeinAlgebra.mk o R A b.flatLift := by
  obtain ⟨ι, hι, hi, ho, ha, hb⟩ := exists_embedding_of_ncard_eq_one o ht h1
  rw [← SkeinAlgebra.map_mk_flatLift_of_range_eq A hι hi ho x₁ a ha,
    ← SkeinAlgebra.map_mk_flatLift_of_range_eq A hι hi ho x₂ b hb]
  change (SkeinAlgebra.inducedMap R A hι hi ho) (puncturedClass A x₁) *
      (SkeinAlgebra.inducedMap R A hι hi ho) (puncturedClass A x₁) *
      (SkeinAlgebra.inducedMap R A hι hi ho) (puncturedClass A x₂) - _ + _ = _
  obtain ⟨h12, -, h31⟩ := commutator_relations (R := R) A
  simp only [← map_mul, ← map_smul, ← map_sub, ← map_add]
  refine congrArg _ ?_
  set d := (A : R) ^ 2 - (↑A⁻¹ : R) ^ 2
  set x := puncturedClass (R := R) A x₁
  set y := puncturedClass (R := R) A x₂
  have key : d • d • y = (A : R) • ((d • puncturedClass A x₃) * x) -
      (↑A⁻¹ : R) • (x * (d • puncturedClass A x₃)) := by
    rw [← h31, smul_sub, smul_comm d, smul_comm d, smul_mul_assoc, mul_smul_comm]
  rw [← h12, smul_smul] at key
  show x * x * y - ((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • (x * y * x) + y * x * x = -d ^ 2 • y
  rw [neg_smul, sq d, key]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul, ← mul_assoc,
    Units.mul_inv, Units.inv_mul, one_smul, ← sq, add_smul]
  abel

/-- **The twist about a curve crossing another once.** A turn along a positive band about `a`
fixes the skein of `a` and carries `(A² - A⁻²) b` to the deformed commutator of the two. -/
theorem inducedMap_twist_of_crossing (ht : a.IsTransverse b)
    (h1 : (a.range ∩ b.range).ncard = 1) {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e)
    (hp : IsOrientationPreserving planeManifoldOrientation o e)
    (hc : Set.range (fun x => e (x, 0)) = a.range) {n : ℤ} (hn : n = 1 ∨ n = -1) :
    SkeinAlgebra.inducedMap R A (Band.contMDiff_twist he n) (Band.twistHomeomorph he n).injective
        (Band.isOrientationPreserving_twist o he n) (SkeinAlgebra.mk o R A a.flatLift) =
      SkeinAlgebra.mk o R A a.flatLift ∧
    ((A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) •
        SkeinAlgebra.inducedMap R A (Band.contMDiff_twist he n) (Band.twistHomeomorph he n).injective
          (Band.isOrientationPreserving_twist o he n) (SkeinAlgebra.mk o R A b.flatLift) =
      if n = 1 then
        (A : R) • (SkeinAlgebra.mk o R A a.flatLift * SkeinAlgebra.mk o R A b.flatLift) -
          (↑A⁻¹ : R) • (SkeinAlgebra.mk o R A b.flatLift * SkeinAlgebra.mk o R A a.flatLift)
      else
        (A : R) • (SkeinAlgebra.mk o R A b.flatLift * SkeinAlgebra.mk o R A a.flatLift) -
          (↑A⁻¹ : R) • (SkeinAlgebra.mk o R A a.flatLift * SkeinAlgebra.mk o R A b.flatLift) := by
  obtain ⟨ι, hι, hi, ho, ha, hb⟩ := exists_embedding_of_ncard_eq_one o ht h1
  obtain ⟨hfix, hmove⟩ := inducedMap_twist A hι hi ho he hp (hc.trans ha.symm) n
  rw [← SkeinAlgebra.map_mk_flatLift_of_range_eq A hι hi ho x₁ a ha,
    ← SkeinAlgebra.map_mk_flatLift_of_range_eq A hι hi ho x₂ b hb]
  change _ = (SkeinAlgebra.inducedMap R A hι hi ho) (puncturedClass A x₁) ∧ _
  refine ⟨hfix, ?_⟩
  change ((A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) • (SkeinAlgebra.inducedMap R A _ _ _)
    ((SkeinAlgebra.inducedMap R A hι hi ho) (puncturedClass A x₂)) = _
  rw [hmove, ← map_smul]
  rcases hn with rfl | rfl
  · rw [if_pos rfl]
    simp only [← map_mul, ← map_smul, ← map_sub]
    refine congrArg _ ?_
    change _ = (A : R) • (puncturedClass A x₁ * puncturedClass A x₂) -
      (↑A⁻¹ : R) • (puncturedClass A x₂ * puncturedClass A x₁)
    rw [(commutator_relations A).1, puncturedClass_x₃]
  · rw [if_neg (by norm_num)]
    simp only [← map_mul, ← map_smul, ← map_sub]
    refine congrArg _ ?_
    change _ = (A : R) • (puncturedClass A x₂ * puncturedClass A x₁) -
      (↑A⁻¹ : R) • (puncturedClass A x₁ * puncturedClass A x₂)
    have hz : slopeClass (R := R) A (isCoprime_one_right (x := -1)) =
        puncturedClass A otherResolution := by
      rw [puncturedClass_otherResolution]
      exact (slopeClass_congr A _ (isCoprime_one_left (x := -1)).neg_neg rfl (neg_neg 1).symm).trans
        (slopeClass_neg A isCoprime_one_left _)
    rw [hz, x₁_mul_x₂, x₂_mul_x₁, ← otherResolution]
    simp only [smul_add, smul_smul, Units.mul_inv, Units.inv_mul, ← sq, sub_smul]
    abel

end SimpleClosedCurve

end Canon

end
