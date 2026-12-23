/-
The theorem of Morton and Traczyk over a commutative ring.
-/
import Canon.Lemmas.ComparisonTheorems.TangleSkein.Coefficients
import Canon.Lemmas.ComparisonTheorems.TangleSkein.Field
import Canon.Lemmas.ComparisonTheorems.TangleSkein.Parameters
import Canon.Lemmas.ComparisonTheorems.TangleSkein.Spanning
import Canon.Lemmas.FurtherTheory.HomflySkein.Faithful

/-!
# The theorem of Morton and Traczyk over a commutative ring

Over a commutative ring in which `z` is invertible, the skein algebra of oriented `n`-tangles is the
Hecke algebra.  Braids span it; that they satisfy no other relations is true over fields with
`z = s - s⁻¹`, so over the ring of Laurent polynomials in `x`, `v`, `z`, and every other ring is a
specialisation of this one.

## Main results

* `ComparisonTheorems.TangleSkein.heckeHom_injective`, `ComparisonTheorems.TangleSkein.heckeHom_surjective`.
* `ComparisonTheorems.TangleSkein.heckeEquiv`: the isomorphism.
-/

open CategoryTheory MonoidalCategory TangleB MixedLemmas.Homfly

universe w

noncomputable section

namespace ComparisonTheorems.TangleSkein

/-- Over a field with `z = s - s⁻¹` braids satisfy only the relations of the Hecke algebra. -/
theorem heckeHom_injective_of_field {K : Type} [Field K] (x v s : Kˣ) {z : K}
    (hz : z = (s : K) - (↑s⁻¹ : K)) (hz0 : z ≠ 0) (n : ℕ) :
    Function.Injective (heckeHom x v z n) := by
  let e := FurtherTheory.HomflySkein.heckeEquiv x v s hz hz0 (mul_div_cancel₀ _ hz0) n
  have h : (fieldHom x v hz0 n).comp (heckeHom x v z n) = e.toAlgHom :=
    HeckeAlgebraB.algHom_ext _ _ fun i => by
      change fieldHom x v hz0 n (heckeHom x v z n _) = e _
      rw [heckeHom_T, map_smul]
      exact (congrArg _ (fieldEquiv_ofBraid x v hz0 n _)).trans
        (FurtherTheory.HomflySkein.heckeEquiv_T x v s hz hz0 _ n i).symm
  have he : ⇑(fieldHom x v hz0 n) ∘ heckeHom x v z n = e := congrArg DFunLike.coe h
  exact Function.Injective.of_comp (f := fieldHom x v hz0 n) (he ▸ e.injective)

/-- An injective change of the coefficients is injective on the Hecke algebras. -/
theorem heckeMap_injective {R : Type w} [CommRing R] {K : Type*} [Field K] {φ : R →+* K}
    (hφ : Function.Injective φ) (z : R) (n : ℕ) : Function.Injective (Homfly.heckeMap φ z n) := by
  have hid (a : HeckeAlgebraB R z 1 n) : Homfly.heckeMap (RingHom.id R) z n a = a := by
    induction a using HeckeAlgebraB.induction_on with
    | scalar r => rw [Algebra.algebraMap_eq_smul_one, Homfly.heckeMap_smul, map_one]; rfl
    | gen i => exact Homfly.heckeMap_T _ z n i
    | add a b ha hb => exact (map_add _ a b).trans (congrArg₂ _ ha hb)
    | mul a b ha hb => exact (map_mul _ a b).trans (congrArg₂ _ ha hb)
  refine (injective_iff_map_eq_zero _).2 fun a ha => (hid a).symm.trans ?_
  exact Homfly.heckeMap_eq_zero (fun _ : Unit => φ) (RingHom.id R)
    (fun r hr => (map_eq_zero_iff φ hφ).1 (hr ())) fun _ => ha

/-- Over the universal parameters braids satisfy only the relations of the Hecke algebra. -/
theorem heckeHom_injective_parameters (n : ℕ) :
    Function.Injective (heckeHom (laurentMonomial (1, 0, 0)) (laurentMonomial (0, 1, 0))
      (laurentMonomial (0, 0, 1) : Parameters) n) := by
  let K := AlgebraicClosure (FractionRing Parameters)
  let φ : Parameters →+* K := (algebraMap (FractionRing Parameters) K).comp
    (algebraMap Parameters (FractionRing Parameters))
  have hφ : Function.Injective φ :=
    (algebraMap (FractionRing Parameters) K).injective.comp (IsFractionRing.injective _ _)
  obtain ⟨s, hs⟩ := exists_sub_inv_eq (φ (laurentMonomial (0, 0, 1)))
  have h0 : φ (laurentMonomial (0, 0, 1)) ≠ 0 := ((laurentMonomial (0, 0, 1)).isUnit.map φ).ne_zero
  refine Function.Injective.of_comp (f := coefficientMap φ _ _ _ n) ?_
  have h : ⇑(coefficientMap φ (laurentMonomial (1, 0, 0)) (laurentMonomial (0, 1, 0))
      (laurentMonomial (0, 0, 1) : Parameters) n) ∘ heckeHom _ _ _ n =
        heckeHom _ _ _ n ∘ Homfly.heckeMap φ _ n := funext (coefficientMap_heckeHom φ _ _ _)
  exact h ▸ (heckeHom_injective_of_field _ _ s hs h0 n).comp (heckeMap_injective hφ _ n)

variable {R : Type w} [CommRing R] (x v : Rˣ) {z : R}

/-- For invertible `z` braids span the skein algebra. -/
theorem heckeHom_surjective (hz : IsUnit z) (n : ℕ) : Function.Surjective (heckeHom x v z n) := by
  refine (LinearMap.range_eq_top (f := (heckeHom x v z n).toLinearMap)).1 (top_unique ?_)
  rw [← span_ofBraid (x := x) (v := v) hz n, Submodule.span_le]
  rintro _ ⟨b, rfl⟩
  exact ⟨_, heckeHom_crossingHom x v z b⟩

/-- For invertible `z` braids satisfy only the relations of the Hecke algebra. -/
theorem heckeHom_injective (hz : IsUnit z) (n : ℕ) : Function.Injective (heckeHom x v z n) := by
  obtain ⟨u, rfl⟩ := hz
  obtain ⟨φ, rfl, rfl, rfl⟩ := exists_parameters x v u
  let X := laurentMonomial (1, 0, 0)
  let V := laurentMonomial (0, 1, 0)
  let Z := laurentMonomial (0, 0, 1)
  let e : HeckeAlgebraB Parameters (Z : Parameters) 1 n ≃ₐ[Parameters]
      MixedLemmas.Homfly.TangleAlgebra Parameters X V Z n :=
    .ofBijective (heckeHom X V Z n)
      ⟨heckeHom_injective_parameters n, heckeHom_surjective X V Z.isUnit n⟩
  let g : MixedLemmas.Homfly.TangleAlgebra Parameters X V Z n →+* HeckeAlgebraB R (φ Z) 1 n :=
    (Homfly.heckeMap φ Z n).comp e.symm
  have hg (r : Parameters) (a : MixedLemmas.Homfly.TangleAlgebra Parameters X V Z n) :
      g (r • a) = φ r • g a :=
    (congrArg _ (map_smul e.symm r a)).trans (Homfly.heckeMap_smul φ _ n r _)
  let ψ : MixedLemmas.Homfly.TangleAlgebra R
      (Units.map φ.toMonoidHom X) (Units.map φ.toMonoidHom V)
      (Units.map φ.toMonoidHom Z : Rˣ) n →ₐ[R] HeckeAlgebraB R (φ Z) 1 n :=
    TangleAlgebra.lift (g.toMonoidHom.comp (MixedLemmas.Homfly.TangleAlgebra.ofTangle X V Z))
      (fun a b => by
        have h := congrArg g (TangleAlgebra.ofTangle_crossing X V Z a b)
        rw [map_sub, hg, hg, hg] at h
        exact h)
      (fun a b => by
        have h := congrArg g (TangleAlgebra.ofTangle_kink X V Z a b)
        rw [hg, map_mul] at h
        exact h)
      (fun a b => by
        have h := congrArg g (TangleAlgebra.ofTangle_circle X V Z a b)
        rw [hg, hg, map_sub] at h
        exact h)
  have hσ (i : Fin (n - 1)) :
      ψ (MixedLemmas.Homfly.TangleAlgebra.ofBraid _ _ _ (Braid.BraidGroup.σ i)) =
      φ X • HeckeAlgebraB.T (φ Z) 1 i := by
    have he : e ((X : Parameters) • HeckeAlgebraB.T (Z : Parameters) 1 i) =
        MixedLemmas.Homfly.TangleAlgebra.ofBraid X V Z (Braid.BraidGroup.σ i) := by
      refine (map_smul e _ _).trans ((congrArg _ (heckeHom_T X V (Z : Parameters) i)).trans ?_)
      rw [smul_smul, Units.mul_inv, one_smul]
    refine (TangleAlgebra.lift_ofTangle _ _ _ _ _).trans ?_
    refine (congrArg (Homfly.heckeMap φ Z n) ((AlgEquiv.symm_apply_eq e).2 he.symm)).trans ?_
    rw [Homfly.heckeMap_smul, Homfly.heckeMap_T]
  have hψ : ψ.comp (heckeHom _ _ _ n) = AlgHom.id R _ := HeckeAlgebraB.algHom_ext _ _ fun i => by
    change ψ (heckeHom _ _ _ n _) = _
    rw [heckeHom_T, map_smul, hσ, smul_smul]
    exact (congrArg (· • _) (Units.inv_mul (Units.map φ.toMonoidHom X))).trans (one_smul _ _)
  exact Function.LeftInverse.injective (g := ψ) (DFunLike.congr_fun hψ)

/-- **The theorem of Morton and Traczyk over a commutative ring**: for invertible `z` the skein
algebra of oriented `n`-tangles is the Hecke algebra with `T² = z T + 1`. -/
def heckeEquiv (hz : IsUnit z) (n : ℕ) :
    HeckeAlgebraB R z 1 n ≃ₐ[R] MixedLemmas.Homfly.TangleAlgebra R x v z n :=
  .ofBijective (heckeHom x v z n) ⟨heckeHom_injective x v hz n, heckeHom_surjective x v hz n⟩

/-- The image of a generator. -/
theorem heckeEquiv_T (hz : IsUnit z) (n : ℕ) (i : Fin (n - 1)) :
    heckeEquiv x v hz n (HeckeAlgebraB.T z 1 i) =
      (↑x⁻¹ : R) • MixedLemmas.Homfly.TangleAlgebra.ofBraid x v z (Braid.BraidGroup.σ i) :=
  heckeHom_T x v z i

/-- The skein algebra over a domain with invertible `z` lies in the one over any field that contains
the domain. -/
theorem coefficientMap_injective {K : Type*} [Field K] {φ : R →+* K} (hφ : Function.Injective φ)
    (hz : IsUnit z) (n : ℕ) : Function.Injective (coefficientMap φ x v z n) := by
  refine Function.Injective.of_comp_right ?_ (heckeHom_surjective x v hz n)
  have h : ⇑(coefficientMap φ x v z n) ∘ heckeHom x v z n =
      heckeHom _ _ _ n ∘ Homfly.heckeMap φ z n := funext (coefficientMap_heckeHom φ x v z)
  exact h ▸ (heckeHom_injective _ _ (hz.map φ) n).comp (heckeMap_injective hφ z n)

end ComparisonTheorems.TangleSkein

end
