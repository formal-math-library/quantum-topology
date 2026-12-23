import Canon.Lemmas.Lie.Cabling.Series
import Canon.Lemmas.PowerSeries.EqBelow

/-!
# The pentagon relation of a twist

The twist of a series `Φ` of the third tensor power of the universal enveloping algebra by an
invertible series `F` of the tensor square, both with invariant coefficients, satisfies the
pentagon relation as soon as `Φ` does.

The five terms of the relation are images of the twist under cabling maps into the fourth tensor
power, so each of them is a product of five factors: images of `F` and of its inverse around an
image of `Φ`.  The relation for the twist then follows from the one for `Φ` by eight commutation
relations, all instances of the sliding of a series with invariant coefficients past a series
cabled onto one factor, and by cancelling images of `F` against images of its inverse.  The
bookkeeping is done once, in a monoid, in `pentagon_of_expansions`.
-/

open scoped TensorProduct

namespace UniversalEnvelopingAlgebra

universe u v

variable (k : Type u) [CommRing k] (g : Type v) [LieRing g] [LieAlgebra k g]

section TwistPentagon

/-- The pentagon relation of a twist, for series of the fourth tensor power in place of the
images of the twisting series `F`, of its inverse, of the twisted series `Φ` and of the twist
under the cabling maps: the relation follows from the expansions of the five images of the
twist, from eight commutation relations, from the cancellation of the images of `F` and of its
inverse under one cabling map, and from the pentagon relation of `Φ`. -/
private theorem pentagon_of_expansions {M : Type*} [Monoid M]
    (a b : (Fin 4 → Option (Fin 2)) → M) (p q : (Fin 4 → Option (Fin 3)) → M)
    (hA : q ![none, some 0, some 1, some 2] =
      a ![none, none, some 0, some 1] * a ![none, some 0, some 1, some 1] *
        p ![none, some 0, some 1, some 2] * b ![none, some 0, some 0, some 1] *
        b ![none, some 0, some 1, none])
    (hB : q ![some 0, some 1, some 1, some 2] =
      a ![none, some 0, some 0, some 1] * a ![some 0, some 1, some 1, some 1] *
        p ![some 0, some 1, some 1, some 2] * b ![some 0, some 0, some 0, some 1] *
        b ![some 0, some 1, some 1, none])
    (hC : q ![some 0, some 1, some 2, none] =
      a ![none, some 0, some 1, none] * a ![some 0, some 1, some 1, none] *
        p ![some 0, some 1, some 2, none] * b ![some 0, some 0, some 1, none] *
        b ![some 0, some 1, none, none])
    (hD : q ![some 0, some 1, some 2, some 2] =
      a ![none, some 0, some 1, some 1] * a ![some 0, some 1, some 1, some 1] *
        p ![some 0, some 1, some 2, some 2] * b ![some 0, some 0, some 1, some 1] *
        b ![some 0, some 1, none, none])
    (hE : q ![some 0, some 0, some 1, some 2] =
      a ![none, none, some 0, some 1] * a ![some 0, some 0, some 1, some 1] *
        p ![some 0, some 0, some 1, some 2] * b ![some 0, some 0, some 0, some 1] *
        b ![some 0, some 0, some 1, none])
    (c1 : Commute (b ![none, some 0, some 1, none]) (q ![some 0, some 1, some 1, some 2]))
    (c2 : Commute (p ![none, some 0, some 1, some 2]) (a ![some 0, some 1, some 1, some 1]))
    (c3 : Commute (b ![some 0, some 0, some 0, some 1]) (p ![some 0, some 1, some 2, none]))
    (c4 : Commute (q ![some 0, some 1, some 2, some 2]) (a ![none, none, some 0, some 1]))
    (c5 : Commute (b ![some 0, some 1, none, none]) (a ![some 0, some 0, some 1, some 1]))
    (c6 : Commute (b ![some 0, some 1, none, none]) (p ![some 0, some 0, some 1, some 2]))
    (c7 : Commute (b ![some 0, some 1, none, none]) (b ![some 0, some 0, some 0, some 1]))
    (c8 : Commute (b ![some 0, some 1, none, none]) (b ![some 0, some 0, some 1, none]))
    (hba : ∀ e z, b e * (a e * z) = z)
    (hp : p ![none, some 0, some 1, some 2] * p ![some 0, some 1, some 1, some 2] *
        p ![some 0, some 1, some 2, none] =
      p ![some 0, some 1, some 2, some 2] * p ![some 0, some 0, some 1, some 2]) :
    q ![none, some 0, some 1, some 2] * q ![some 0, some 1, some 1, some 2] *
        q ![some 0, some 1, some 2, none] =
      q ![some 0, some 1, some 2, some 2] * q ![some 0, some 0, some 1, some 2] := by
  have hp' : ∀ z, p ![none, some 0, some 1, some 2] * (p ![some 0, some 1, some 1, some 2] *
      (p ![some 0, some 1, some 2, none] * z)) =
      p ![some 0, some 1, some 2, some 2] * (p ![some 0, some 0, some 1, some 2] * z) :=
    fun z => by rw [← mul_assoc, ← mul_assoc, hp, mul_assoc]
  have hL : q ![none, some 0, some 1, some 2] * q ![some 0, some 1, some 1, some 2] *
        q ![some 0, some 1, some 2, none] =
      a ![none, none, some 0, some 1] * (a ![none, some 0, some 1, some 1] *
        (a ![some 0, some 1, some 1, some 1] * (p ![some 0, some 1, some 2, some 2] *
          (p ![some 0, some 0, some 1, some 2] * (b ![some 0, some 0, some 0, some 1] *
            (b ![some 0, some 0, some 1, none] * b ![some 0, some 1, none, none])))))) := by
    rw [hA, hC]
    simp only [mul_assoc]
    rw [c1.left_comm, hba, hB]
    simp only [mul_assoc]
    rw [hba, hba, c2.left_comm, c3.left_comm, hp']
  have hR : q ![some 0, some 1, some 2, some 2] * q ![some 0, some 0, some 1, some 2] =
      a ![none, none, some 0, some 1] * (a ![none, some 0, some 1, some 1] *
        (a ![some 0, some 1, some 1, some 1] * (p ![some 0, some 1, some 2, some 2] *
          (p ![some 0, some 0, some 1, some 2] * (b ![some 0, some 0, some 0, some 1] *
            (b ![some 0, some 0, some 1, none] * b ![some 0, some 1, none, none])))))) := by
    rw [hE]
    simp only [mul_assoc]
    rw [c4.left_comm, hD]
    simp only [mul_assoc]
    rw [c5.left_comm, c6.left_comm, c7.left_comm, c8.eq, hba]
  rw [hL, hR]

/-- The twist, by an invertible series with invariant coefficients, of a series with invariant
coefficients that satisfies the pentagon relation satisfies the pentagon relation. -/
theorem pentagon_twistedAssociator
    (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (hinv : ∀ n, PowerSeries.coeff n
      (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) ∈ invariants k g 2)
    {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (hΦinv : ∀ n, PowerSeries.coeff n Φ ∈ invariants k g 3)
    (hΦ : PowerSeries.map (legs k g (Fin.succEmb 3)).toRingHom Φ *
        PowerSeries.map (comulAt k g 1).toRingHom Φ *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom Φ =
      PowerSeries.map (comulAt k g 2).toRingHom Φ *
        PowerSeries.map (comulAt k g 0).toRingHom Φ) :
    PowerSeries.map (legs k g (Fin.succEmb 3)).toRingHom (twistedAssociator k g F⁻¹ Φ) *
        PowerSeries.map (comulAt k g 1).toRingHom (twistedAssociator k g F⁻¹ Φ) *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (twistedAssociator k g F⁻¹ Φ) =
      PowerSeries.map (comulAt k g 2).toRingHom (twistedAssociator k g F⁻¹ Φ) *
        PowerSeries.map (comulAt k g 0).toRingHom (twistedAssociator k g F⁻¹ Φ) := by
  have hFi : ∀ n, PowerSeries.coeff n
      ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
        PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) ∈
      invariantsOn k g (Fin 2) := coeff_inv_mem_invariantsOn k g hinv
  rw [legs_succEmb_three, comulAt_one_three, legs_castSuccEmb_three, comulAt_two_three,
    comulAt_zero_three] at hΦ ⊢
  exact pentagon_of_expansions
    (fun e => PowerSeries.map (pull k g e).toRingHom
      (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)))
    (fun e => PowerSeries.map (pull k g e).toRingHom
      ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
        PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)))
    (fun e => PowerSeries.map (pull k g e).toRingHom Φ)
    (fun e => PowerSeries.map (pull k g e).toRingHom (twistedAssociator k g F⁻¹ Φ))
    (map_pull_twistedAssociator k g _ F Φ (by decide) (by decide) (by decide) (by decide))
    (map_pull_twistedAssociator k g _ F Φ (by decide) (by decide) (by decide) (by decide))
    (map_pull_twistedAssociator k g _ F Φ (by decide) (by decide) (by decide) (by decide))
    (map_pull_twistedAssociator k g _ F Φ (by decide) (by decide) (by decide) (by decide))
    (map_pull_twistedAssociator k g _ F Φ (by decide) (by decide) (by decide) (by decide))
    (commute_map_pull_map_pull_of_fibre k g _ _ (1 : Fin 3) (by decide) _ hFi).symm
    (commute_map_pull_map_pull_of_fibre k g _ _ (1 : Fin 2) (by decide) _ hΦinv).symm
    (commute_map_pull_map_pull_of_fibre k g _ _ (0 : Fin 2) (by decide) _ hΦinv)
    (commute_map_pull_map_pull_of_fibre k g _ _ (2 : Fin 3) (by decide) _ hinv)
    (commute_map_pull_map_pull_of_fibre k g _ _ (0 : Fin 2) (by decide) _ hFi).symm
    (commute_map_pull_map_pull_of_fibre k g _ _ (0 : Fin 3) (by decide) _ hFi).symm
    (commute_map_pull_map_pull_of_fibre k g _ _ (0 : Fin 2) (by decide) _ hFi).symm
    (commute_map_pull_map_pull_of_fibre k g _ _ (0 : Fin 2) (by decide) _ hFi).symm
    (fun e z => PowerSeries.map_inv_mul_map_mul (pull k g e).toRingHom F z) hΦ

end TwistPentagon

end UniversalEnvelopingAlgebra
