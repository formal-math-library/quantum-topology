/-
The conjugators of the figure-eight braid word and its longitude.
-/
import Canon.Lemmas.Braid.ConjugatorProduct
import Canon.Lemmas.Braid.FigureEightLongitude

/-!
# The conjugators of the figure-eight braid word

The word `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` on three strands permutes the strands in the cycle `0 ↦ 1 ↦ 2 ↦ 0` and
acts on the free group by `w(x_k) = U_k * x_{k+1} * U_k⁻¹` with `U₀ = x₀ x₂ x₀⁻¹ x₂⁻¹`, `U₁ = x₀`
and `U₂ = x₂⁻¹ x₁⁻¹ x₂`. The product `U₀ U₁ U₂` is `Braid.figureEightLongitude`; it has exponent
sum zero and commutes with `x₀` in the group presented by the Artin relators. By the general
statement on products of conjugators, every conjugator of `x₀` to its image under the third power
of the automorphism is this longitude up to a power of `x₀`.

* `Braid.figureEightConjugator`: the words `U₀`, `U₁`, `U₂`.
* `Braid.artinWordEquiv_figureEightWord_of`: `w(x_k) = U_k * x_{k+1} * U_k⁻¹`.
* `Braid.figureEight_mk_conjugator`: a conjugator of `x₀` to its image under the third power of
  the automorphism is a power of `x₀` times the longitude.
* `Braid.commute_of_zero_figureEightLongitude`: the longitude commutes with `x₀`.
* `Braid.exists_hom_figureEight_exponentSum`: the exponent sum, which is zero on the longitude.
* `Braid.zpowers_abelianization_of_zero_figureEight`: the class of `x₀` generates the
  abelianisation of the group.
-/

namespace Braid

/-- The words `U₀ = x₀ x₂ x₀⁻¹ x₂⁻¹`, `U₁ = x₀`, `U₂ = x₂⁻¹ x₁⁻¹ x₂` of the free group on
`x₀, x₁, x₂` that conjugate `x₁`, `x₂`, `x₀` to the images of `x₀`, `x₁`, `x₂` under the word
`σ₀ σ₁⁻¹ σ₀ σ₁⁻¹`. -/
def figureEightConjugator : Fin 3 → FreeGroup (Fin 3) :=
  ![FreeGroup.of 0 * FreeGroup.of 2 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 2)⁻¹, FreeGroup.of 0,
    (FreeGroup.of 2)⁻¹ * (FreeGroup.of 1)⁻¹ * FreeGroup.of 2]

/-- The word `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` sends the generator `x_k` to the conjugate by
`figureEightConjugator k` of the generator of the end point of the strand from `k`. -/
theorem artinWordEquiv_figureEightWord_of (k : Fin 3) :
    artinWordEquiv figureEightWord (FreeGroup.of k) =
      figureEightConjugator k * FreeGroup.of (strandPerm figureEightWord k) *
        (figureEightConjugator k)⁻¹ := by
  revert k
  decide

/-- The product of the three conjugators along the cycle of strands from `0` is the longitude
word `figureEightLongitude`. -/
theorem mk_prod_figureEightConjugator :
    PresentedGroup.mk (Set.range (artinRelator figureEightWord))
        ((List.range 3).map fun i =>
          figureEightConjugator ((strandPerm figureEightWord)^[i] 0)).prod =
      figureEightLongitude := by
  have h : ((List.range 3).map fun i =>
      figureEightConjugator ((strandPerm figureEightWord)^[i] 0)).prod =
      FreeGroup.of 0 * FreeGroup.of 2 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 2)⁻¹ *
        FreeGroup.of 0 * (FreeGroup.of 2)⁻¹ * (FreeGroup.of 1)⁻¹ * FreeGroup.of 2 := by
    decide
  rw [h]
  simp only [map_mul, map_inv]
  rfl

/-- **A conjugator of `x₀` to its image under the third power of the figure-eight automorphism
is the longitude up to a power of `x₀`.** The third power of the automorphism of the word
`σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` brings the strand from `0` back to `0`; if it sends `x₀` to `b * x₀ * b⁻¹`,
then in the group presented by the Artin relators the class of `b` is a power of `x₀` times
`figureEightLongitude`. -/
theorem figureEight_mk_conjugator (b : FreeGroup (Fin 3))
    (hb : (artinWordEquiv figureEightWord)^[3] (FreeGroup.of 0) =
      b * FreeGroup.of 0 * b⁻¹) :
    ∃ j : ℤ, PresentedGroup.mk (Set.range (artinRelator figureEightWord)) b =
      PresentedGroup.of 0 ^ j * figureEightLongitude := by
  obtain ⟨j, hj⟩ := exists_zpow_mul_mk_prod_eq_of_iterate figureEightWord
    (σ := strandPerm figureEightWord) artinWordEquiv_figureEightWord_of (k := 0) (N := 3)
    (by decide) hb
  rw [mk_prod_figureEightConjugator] at hj
  exact ⟨j, hj⟩

/-- The generator `x₀` commutes with the longitude word of the figure-eight braid in the group
presented by the Artin relators. -/
theorem commute_of_zero_figureEightLongitude :
    Commute (PresentedGroup.of 0 : PresentedGroup (Set.range (artinRelator figureEightWord)))
      figureEightLongitude := by
  have h := Commute.list_prod_map_iterate
    (g := fun k => (PresentedGroup.of k :
      PresentedGroup (Set.range (artinRelator figureEightWord))))
    (u := fun k => PresentedGroup.mk (Set.range (artinRelator figureEightWord))
      (figureEightConjugator k)) (σ := strandPerm figureEightWord)
    (fun k => semiconjBy_mk_of_artinWordEquiv_of_eq figureEightWord
      (artinWordEquiv_figureEightWord_of k)) (k := 0) (N := 3) (by decide)
  rw [← mk_prod_figureEightConjugator, map_list_prod, List.map_map]
  exact h.symm

/-- The exponent sum on the group presented by the Artin relators of the figure-eight braid
word sends every generator to `1` and the longitude word to `0`. -/
theorem exists_hom_figureEight_exponentSum :
    ∃ χ : PresentedGroup (Set.range (artinRelator figureEightWord)) →* Multiplicative ℤ,
      (∀ k, χ (PresentedGroup.of k) = Multiplicative.ofAdd 1) ∧ χ figureEightLongitude = 1 := by
  refine ⟨artinExponentSum figureEightWord, artinExponentSum_of figureEightWord, ?_⟩
  simp only [figureEightLongitude, map_mul, map_inv, artinExponentSum_of]
  decide

/-- The class of the generator `x₀` generates the abelianisation of the group presented by the
Artin relators of the figure-eight braid word. -/
theorem zpowers_abelianization_of_zero_figureEight :
    Subgroup.zpowers (Abelianization.of
      (PresentedGroup.of 0 : PresentedGroup (Set.range (artinRelator figureEightWord)))) = ⊤ :=
  zpowers_abelianization_of_eq_top figureEightWord (k := 0) (by decide)

end Braid
