import Canon.Lemmas.Cuntz.IzumiGraded
import Canon.Lemmas.Cuntz.IzumiIntertwiner
import Canon.Lemmas.Cuntz.KMS
import Canon.Lemmas.Cuntz.LeftInverse
import Canon.Lemmas.Cuntz.Lift

/-!
# Izumi's endomorphisms of the Cuntz algebra

On the Cuntz algebra `Cuntz.Alg Haagerup.Letter` of the alphabet `s, t g` (`g ∈ ZMod 3`) the
substitutions `Haagerup.rhoFam` and `Haagerup.alphaFam g` of the generators extend to
star-endomorphisms `Haagerup.rho` and `Haagerup.alpha g`. This file proves for all elements the
identities that hold on the generators: `α` is an action of `ZMod 3` with `α_g ρ = ρ α_{-g}`, both
keep degrees and the KMS functional, and `s`, `t g` are intertwiners, `ρ²(x) s = s x` and
`ρ²(x) t_g = t_g α_g(ρ(x))`.

An intertwining relation passes from the generators to the whole Cuntz algebra
(`Cuntz.Alg.map_mul_eq_mul_map`): for the adjoint of a generator one expands the unit by the Cuntz
relation.
-/

open scoped ComplexConjugate ComplexOrder

namespace Cuntz

universe u

variable {ι : Type u}

/-- Induction on the elements of the Cuntz algebra: a property that holds for the generators,
their adjoints and the scalars and is kept by sums and products holds everywhere. -/
theorem Alg.induction_on {p : Alg ι → Prop} (hs : ∀ i, p (Alg.s i))
    (hstar : ∀ i, p (star (Alg.s i))) (hc : ∀ c : ℂ, p (algebraMap ℂ (Alg ι) c))
    (hadd : ∀ x y, p x → p y → p (x + y)) (hmul : ∀ x y, p x → p y → p (x * y)) (x : Alg ι) :
    p x := by
  have key : ∀ y, y ∈ Algebra.adjoin ℂ (Set.range (gen (ι := ι)) ∪ star (Set.range gen)) →
      y ∈ Alg ι := fun y hy => by
    rw [← StarAlgebra.adjoin_toSubalgebra] at hy
    exact hy
  obtain ⟨x, hx⟩ := x
  have hx' : x ∈ Algebra.adjoin ℂ (Set.range (gen (ι := ι)) ∪ star (Set.range gen)) := by
    rw [← StarAlgebra.adjoin_toSubalgebra]
    exact hx
  suffices h : ∀ y (_ : y ∈ Algebra.adjoin ℂ (Set.range (gen (ι := ι)) ∪ star (Set.range gen)))
      (hy' : y ∈ Alg ι), p ⟨y, hy'⟩ from h x hx' hx
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    intro hy'
    rcases hy with ⟨i, rfl⟩ | ⟨i, hi⟩
    · exact hs i
    · have h : y = star (gen i) := by rw [hi, star_star]
      subst h
      exact hstar i
  | algebraMap c => exact fun _ => hc c
  | add a b ha hb iha ihb => exact fun _ => hadd ⟨a, key a ha⟩ ⟨b, key b hb⟩ (iha _) (ihb _)
  | mul a b ha hb iha ihb => exact fun _ => hmul ⟨a, key a ha⟩ ⟨b, key b hb⟩ (iha _) (ihb _)

/-- An intertwining relation passes from the generators to the whole Cuntz algebra: if
`F (s i) * t = t * G (s i)` for all letters `i`, then `F x * t = t * G x` for all `x`. -/
theorem Alg.map_mul_eq_mul_map [Fintype ι] [DecidableEq ι] {B : Type*} [Ring B] [StarRing B]
    [Algebra ℂ B] [StarModule ℂ B] (F G : Alg ι →⋆ₐ[ℂ] B) (t : B)
    (h : ∀ i, F (Alg.s i) * t = t * G (Alg.s i)) (x : Alg ι) : F x * t = t * G x := by
  induction x using Alg.induction_on with
  | hs i => exact h i
  | hstar i =>
    have h1 : F (star (Alg.s i)) * t =
        F (star (Alg.s i)) * t * G (∑ j, Alg.s j * star (Alg.s j)) := by
      rw [Alg.isCuntzFamily_s.sum_mul_star, map_one, mul_one]
    have h2 : ∀ j, F (star (Alg.s i)) * t * G (Alg.s j * star (Alg.s j)) =
        if i = j then t * G (star (Alg.s j)) else 0 := by
      intro j
      rw [map_mul, ← mul_assoc, mul_assoc (F _), ← h j, ← mul_assoc, ← map_mul,
        Alg.isCuntzFamily_s.star_mul]
      split_ifs <;> simp
    rw [h1, map_sum, Finset.mul_sum, Finset.sum_congr rfl fun j _ => h2 j]
    simp
  | hc c => rw [AlgHomClass.commutes, AlgHomClass.commutes, Algebra.commutes]
  | hadd x y hx hy => rw [map_add, map_add, add_mul, mul_add, hx, hy]
  | hmul x y hx hy => rw [map_mul, map_mul, mul_assoc, hy, ← mul_assoc, hx, mul_assoc]

end Cuntz

namespace Haagerup

open Cuntz

/-- The generator `s` of the Cuntz algebra on Izumi's alphabet. -/
noncomputable abbrev S : Alg Letter := Alg.s none

/-- The generators `t g`. -/
noncomputable abbrev T (g : ZMod 3) : Alg Letter := Alg.s (some g)

/-- Izumi's endomorphism `ρ` of the Cuntz algebra. -/
noncomputable def rho : Alg Letter →⋆ₐ[ℂ] Alg Letter :=
  Alg.lift (rhoFam Alg.s) (isCuntzFamily_rhoFam Alg.isCuntzFamily_s)

/-- The automorphisms `α_g` of the Cuntz algebra. -/
noncomputable def alpha (g : ZMod 3) : Alg Letter →⋆ₐ[ℂ] Alg Letter :=
  Alg.lift (alphaFam g Alg.s) (isCuntzFamily_alphaFam g Alg.isCuntzFamily_s)

/-- On a generator, `rho` takes the value prescribed by the family `rhoFam Alg.s`. -/
theorem rho_s (i : Letter) : rho (Alg.s i) = rhoFam Alg.s i :=
  Alg.lift_s _ _ i

/-- On a generator, `alpha g` takes the value prescribed by the family `alphaFam g Alg.s`. -/
theorem alpha_s (g : ZMod 3) (i : Letter) : alpha g (Alg.s i) = alphaFam g Alg.s i :=
  Alg.lift_s _ _ i

/-- The automorphism `alpha g` fixes the generator `S`. -/
theorem alpha_S (g : ZMod 3) : alpha g S = S :=
  alpha_s g none

/-- The automorphism `alpha g` sends the generator `T h` to `T (h - g)`. -/
theorem alpha_T (g h : ZMod 3) : alpha g (T h) = T (h - g) :=
  alpha_s g (some h)

/-- `rho` composed with the generators is the family `rhoFam Alg.s`. -/
theorem rho_comp_s : (rho : Alg Letter → Alg Letter) ∘ Alg.s = rhoFam Alg.s :=
  funext rho_s

/-- `alpha g` composed with the generators is the family `alphaFam g Alg.s`. -/
theorem alpha_comp_s (g : ZMod 3) :
    (alpha g : Alg Letter → Alg Letter) ∘ Alg.s = alphaFam g Alg.s :=
  funext (alpha_s g)

/-- `alpha 0` is the identity. -/
theorem alpha_zero (x : Alg Letter) : alpha 0 x = x := by
  have h : alpha 0 = StarAlgHom.id ℂ (Alg Letter) := by
    refine Alg.starAlgHom_ext fun i => ?_
    rw [alpha_s]
    cases i <;> simp
  rw [h]
  rfl

/-- `alpha` is additive in the group element: `alpha (g + h)` is `alpha g` after `alpha h`. -/
theorem alpha_add (g h : ZMod 3) (x : Alg Letter) : alpha (g + h) x = alpha g (alpha h x) := by
  have e : alpha (g + h) = (alpha g).comp (alpha h) := by
    refine Alg.starAlgHom_ext fun i => ?_
    rw [StarAlgHom.comp_apply, alpha_s, alpha_s]
    cases i with
    | none => rw [alphaFam_none, alphaFam_none, alpha_S]
    | some k => rw [alphaFam_some, alphaFam_some, alpha_T, sub_sub, add_comm g h]
  rw [e]
  rfl

/-- The relation `alpha g ∘ rho = rho ∘ alpha (-g)` between the two endomorphisms. -/
theorem alpha_rho (g : ZMod 3) (x : Alg Letter) : alpha g (rho x) = rho (alpha (-g) x) := by
  have e : (alpha g).comp rho = rho.comp (alpha (-g)) := by
    refine Alg.starAlgHom_ext fun i => ?_
    rw [StarAlgHom.comp_apply, StarAlgHom.comp_apply, rho_s, alpha_s, map_rhoFam, map_alphaFam,
      alpha_comp_s, rho_comp_s, alphaFam_rhoFam, neg_neg]
  exact DFunLike.congr_fun e x

/-- `rho` preserves each graded piece for the letter weights. -/
theorem rho_mem_graded {k : ℤ} {x : Alg Letter} (hx : x ∈ Alg.graded letterWeight k) :
    rho x ∈ Alg.graded letterWeight k :=
  Alg.starAlgHom_mem_graded rho (fun i => by rw [rho_s]; exact rhoFam_mem_graded Alg.s i) hx

/-- `alpha g` preserves each graded piece for the letter weights. -/
theorem alpha_mem_graded (g : ZMod 3) {k : ℤ} {x : Alg Letter}
    (hx : x ∈ Alg.graded letterWeight k) : alpha g x ∈ Alg.graded letterWeight k :=
  Alg.starAlgHom_mem_graded (alpha g)
    (fun i => by rw [alpha_s]; exact alphaFam_mem_graded g Alg.s i) hx

/-- The square of `rho` on a generator, as a member of the family `rhoFam (rhoFam Alg.s)`. -/
theorem rho_rho_s (i : Letter) : rho (rho (Alg.s i)) = rhoFam (rhoFam Alg.s) i := by
  rw [rho_s, map_rhoFam, rho_comp_s]

/-- `alpha g` after `rho` on a generator, as a member of the family `rhoFam (alphaFam g Alg.s)`. -/
theorem alpha_rho_s (g : ZMod 3) (i : Letter) :
    alpha g (rho (Alg.s i)) = rhoFam (alphaFam g Alg.s) i := by
  rw [rho_s, map_rhoFam, alpha_comp_s]

/-- `s ∈ (id, ρ²)`. -/
theorem rho_rho_mul_S (x : Alg Letter) : rho (rho x) * S = S * x :=
  Alg.map_mul_eq_mul_map (rho.comp rho) (StarAlgHom.id ℂ (Alg Letter)) S
    (fun i => by
      rw [StarAlgHom.comp_apply, rho_rho_s]
      exact rhoFam_rhoFam_mul_s Alg.isCuntzFamily_s i) x

/-- `t_g ∈ (α_g ρ, ρ²)`. -/
theorem rho_rho_mul_T (g : ZMod 3) (x : Alg Letter) :
    rho (rho x) * T g = T g * alpha g (rho x) :=
  Alg.map_mul_eq_mul_map (rho.comp rho) ((alpha g).comp rho) (T g)
    (fun i => by
      rw [StarAlgHom.comp_apply, StarAlgHom.comp_apply, rho_rho_s, alpha_rho_s]
      exact rhoFam_rhoFam_mul_t Alg.isCuntzFamily_s g i) x

/-- The powers of `d⁻¹` with the letter weights as exponents sum to one. -/
theorem d_inv_sum : ∑ i : Letter, (d⁻¹ : ℝ) ^ letterWeight i = 1 := by
  have hd : d ≠ 0 := d_pos.ne'
  have h := d_sq
  rw [Fintype.sum_option]
  simp only [letterWeight, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  field_simp
  push_cast
  linarith

/-- The functional `Alg.kms letterWeight d⁻¹` is invariant under `rho`. -/
theorem kms_rho (x : Alg Letter) : Alg.kms letterWeight d⁻¹ (rho x) = Alg.kms letterWeight d⁻¹ x :=
  Alg.kms_starAlgHom (inv_pos.2 d_pos) d_inv_sum (fun i => by cases i <;> simp [letterWeight]) rho
    (fun i => by rw [rho_s]; exact rhoFam_mem_graded Alg.s i) x

/-- The functional `Alg.kms letterWeight d⁻¹` is invariant under each `alpha g`. -/
theorem kms_alpha (g : ZMod 3) (x : Alg Letter) :
    Alg.kms letterWeight d⁻¹ (alpha g x) = Alg.kms letterWeight d⁻¹ x :=
  Alg.kms_starAlgHom (inv_pos.2 d_pos) d_inv_sum (fun i => by cases i <;> simp [letterWeight])
    (alpha g)
    (fun i => by rw [alpha_s]; exact alphaFam_mem_graded g Alg.s i) x

end Haagerup
