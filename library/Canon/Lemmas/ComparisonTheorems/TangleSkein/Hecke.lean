/-
The Hecke algebra in the skein algebra of oriented tangles over a ring.
-/
import Canon.Lemmas.ComparisonTheorems.TangleSkein.Basic
import Canon.Lemmas.ComparisonTheorems.TangleSkein.Generator
import Canon.Lemmas.Homfly.SkeinCategory.HeckeEnd

/-!
# From the Hecke algebra to the skein algebra of tangles

The crossings of neighbouring strands satisfy the relations of the Hecke algebra, so there is a
homomorphism from it to the skein algebra of oriented `n`-tangles.

## Main results

* `ComparisonTheorems.TangleSkein.ofBraid_crossing`: the crossing relation for the braid generators.
* `ComparisonTheorems.TangleSkein.heckeHom`: the homomorphism.
-/

open CategoryTheory MonoidalCategory TangleB BraidRep MixedLemmas.Homfly

universe w

noncomputable section

namespace ComparisonTheorems.TangleSkein

variable {R : Type w} [CommRing R] (x v : Rˣ) (z : R) {n : ℕ}

/-- The crossing relation for two neighbouring strands of a braid. -/
theorem ofBraid_crossing (i : Fin (n - 1)) :
    (↑x⁻¹ : R) • MixedLemmas.Homfly.TangleAlgebra.ofBraid x v z (Braid.BraidGroup.σ i) -
        (x : R) • MixedLemmas.Homfly.TangleAlgebra.ofBraid x v z (Braid.BraidGroup.σ i)⁻¹ =
      z • (1 : MixedLemmas.Homfly.TangleAlgebra R x v z n) := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    obtain ⟨p, q, e, h, h'⟩ := exists_gen_eq up n i
    have key := MixedLemmas.Homfly.TangleAlgebra.ofTangle_crossing x v z e.hom e.inv
    rw [← h, ← h', e.hom_inv_id] at key
    have e₁ : MixedLemmas.Homfly.TangleAlgebra.ofBraid x v z (Braid.BraidGroup.σ (n := n + 1) i) =
        MixedLemmas.Homfly.TangleAlgebra.ofTangle x v z (gen up n i).hom :=
      congrArg (fun g : Aut (upRow (n + 1)) => MixedLemmas.Homfly.TangleAlgebra.ofTangle x v z g.hom)
        (rep_σ up n i)
    have e₂ : MixedLemmas.Homfly.TangleAlgebra.ofBraid x v z (Braid.BraidGroup.σ (n := n + 1) i)⁻¹ =
        MixedLemmas.Homfly.TangleAlgebra.ofTangle x v z (gen up n i).inv :=
      congrArg (fun g : Aut (upRow (n + 1)) => MixedLemmas.Homfly.TangleAlgebra.ofTangle x v z g.hom)
        ((map_inv (rep up (n + 1)) _).trans (congrArg _ (rep_σ up n i)))
    rw [e₁, e₂]
    exact key.trans (congrArg (z • ·) (map_one (MixedLemmas.Homfly.TangleAlgebra.ofTangle x v z)))

/-- The quadratic relation of the crossings, scaled by `x⁻¹`. -/
theorem quadratic (i : Fin (n - 1)) :
    ((↑x⁻¹ : R) • MixedLemmas.Homfly.TangleAlgebra.ofBraid x v z (Braid.BraidGroup.σ i)) *
        ((↑x⁻¹ : R) • MixedLemmas.Homfly.TangleAlgebra.ofBraid x v z (Braid.BraidGroup.σ i)) =
      z • ((↑x⁻¹ : R) • MixedLemmas.Homfly.TangleAlgebra.ofBraid x v z (Braid.BraidGroup.σ i)) +
        algebraMap R (MixedLemmas.Homfly.TangleAlgebra R x v z n) 1 := by
  have h := sub_eq_iff_eq_add.1 (ofBraid_crossing x v z i)
  nth_rw 2 [h]
  rw [mul_add, mul_smul_comm, mul_one, smul_mul_smul_comm, map_one, Units.inv_mul, one_smul,
    ← map_mul, mul_inv_cancel, map_one]

/-- The homomorphism from the Hecke algebra with `T² = z T + 1` to the skein algebra of tangles. -/
def heckeHom (n : ℕ) : HeckeAlgebraB R z 1 n →ₐ[R] MixedLemmas.Homfly.TangleAlgebra R x v z n :=
  HeckeAlgebraB.lift z 1
    (fun i => (↑x⁻¹ : R) • MixedLemmas.Homfly.TangleAlgebra.ofBraid x v z (Braid.BraidGroup.σ i))
    (quadratic x v z)
    (fun i j h => by
      simp only [smul_mul_smul_comm, ← map_mul]
      rw [Braid.BraidGroup.σ_braid h.symm])
    (fun i j h => by
      simp only [smul_mul_smul_comm, ← map_mul]
      rw [Braid.BraidGroup.σ_comm h])

/-- The image of a generator. -/
theorem heckeHom_T (i : Fin (n - 1)) : heckeHom x v z n (HeckeAlgebraB.T z 1 i) =
    (↑x⁻¹ : R) • MixedLemmas.Homfly.TangleAlgebra.ofBraid x v z (Braid.BraidGroup.σ i) :=
  HeckeAlgebraB.lift_T _ _ _ _ _ _ i

/-- The braids are in the image. -/
theorem heckeHom_crossingHom (b : Braid.BraidGroup n) :
    heckeHom x v z n (Homfly.crossingHom x z n b) =
      MixedLemmas.Homfly.TangleAlgebra.ofBraid x v z b := by
  have h : ((heckeHom x v z n :
      HeckeAlgebraB R z 1 n →* MixedLemmas.Homfly.TangleAlgebra R x v z n).comp
      (Homfly.crossingHom x z n)).toHomUnits =
      (MixedLemmas.Homfly.TangleAlgebra.ofBraid x v z).toHomUnits := by
    refine Braid.BraidGroup.hom_ext fun i => Units.ext ?_
    change heckeHom x v z n (Homfly.crossingHom x z n (Braid.BraidGroup.σ i)) = _
    rw [Homfly.crossingHom_σ, map_smul, heckeHom_T, smul_smul, Units.mul_inv, one_smul]
    rfl
  exact congrArg Units.val (DFunLike.congr_fun h b)

end ComparisonTheorems.TangleSkein

end
