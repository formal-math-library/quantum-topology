import Canon.Braid.ArtinEndomorphism
import Canon.Braid.ArtinRepresentation
import Canon.Braid.Perm
import Canon.Lemmas.ComplementaryLemmas.Braid.ArtinImage
import Canon.Lemmas.Braid.ArtinEndomorphism
import Canon.Lemmas.Braid.ArtinType
import Canon.Lemmas.Braid.Combing.Artin
import Canon.Lemmas.Braid.Perm
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Tests of Artin's representation

The values on the generators and their inverses, the order in which a product acts, the fixed
product of all free generators, the conjugates of the free generators that a braid permutes, the
automorphisms that come from braids, the full twist, faithfulness, also modulo powers of the free
generators, uniqueness, the series of such representations to which it belongs, and the agreement with
the library's endomorphisms and with the other two actions in its lemmas.
-/

noncomputable section

namespace Braid.ArtinRepresentationSanity

open Function
open FreeGroup (of artinHom artinFun lift_apply_of)

variable {n : ℕ}

/-- The generators act by Artin's endomorphisms. -/
theorem artinRepresentation_σ (i : Fin (n - 1)) (x : FreeGroup (Fin n)) :
    artinRepresentation n (BraidGroup.σ i) x = artinEndomorphism i x := by
  rw [artinRepresentation, BraidGroup.lift_σ]
  rfl

/-- On three strands the first crossing conjugates the second letter by the first. -/
theorem apply_first :
    artinRepresentation 3 (BraidGroup.σ 0) (of 0) = of 0 * of 1 * (of 0)⁻¹ ∧
      artinRepresentation 3 (BraidGroup.σ 0) (of 1) = of 0 ∧
      artinRepresentation 3 (BraidGroup.σ 0) (of 2) = of 2 := by
  simp only [artinRepresentation_σ]
  refine ⟨?_, ?_, ?_⟩ <;> simp [artinEndomorphism, artinHom, artinFun]

/-- An inverse crossing undoes the conjugation. -/
theorem apply_inv :
    artinRepresentation 2 (BraidGroup.σ 0)⁻¹ (of 0) = of 1 := by
  rw [map_inv, MulAut.inv_apply, MulEquiv.symm_apply_eq, artinRepresentation_σ]
  simp [artinEndomorphism, artinHom, artinFun]

/-- A product of braids acts with the right factor first. -/
theorem apply_mul :
    artinRepresentation 3 (BraidGroup.σ 0 * BraidGroup.σ 1) (of 2) = of 0 := by
  rw [map_mul, MulAut.mul_apply, artinRepresentation_σ, artinRepresentation_σ]
  simp [artinEndomorphism, artinHom, artinFun]

/-- A full twist of two strands is not the identity. -/
theorem apply_sq_ne :
    artinRepresentation 2 (BraidGroup.σ 0 * BraidGroup.σ 0) (of 1) ≠ of 1 := by
  rw [map_mul, MulAut.mul_apply, artinRepresentation_σ, artinRepresentation_σ]
  simp [artinEndomorphism, artinHom, artinFun]
  decide

/-- A property of braids that holds for the generators, for products and for inverses. -/
private theorem induction {p : BraidGroup n → Prop} (one : p 1) (gen : ∀ i, p (BraidGroup.σ i))
    (mul : ∀ β γ, p β → p γ → p (β * γ)) (inv : ∀ β, p β → p β⁻¹) (β : BraidGroup n) : p β := by
  have hβ : β ∈ Subgroup.closure (Set.range (BraidGroup.σ (n := n))) :=
    (BraidGroup.closure_range_σ n).symm ▸ Subgroup.mem_top β
  induction hβ using Subgroup.closure_induction with
  | mem β hβ => exact hβ.choose_spec ▸ gen _
  | one => exact one
  | mul β γ _ _ hβ hγ => exact mul β γ hβ hγ
  | inv β _ hβ => exact inv β hβ

/-- Every braid fixes the product of the free generators in their order. -/
theorem product_fixed (β : BraidGroup n) :
    artinRepresentation n β (List.ofFn of).prod = (List.ofFn of).prod := by
  induction β using induction with
  | one => simp
  | gen i =>
    have step k (hk : k < n) : ((List.ofFn (of (α := Fin n))).take (k + 1)).prod =
        ((List.ofFn of).take k).prod * of ⟨k, hk⟩ := by
      rw [List.prod_take_succ _ _ (by simpa using hk), List.getElem_ofFn]
    suffices key : ∀ k ≤ n, k ≠ i + 1 → artinRepresentation n (BraidGroup.σ i)
        ((List.ofFn of).take k).prod = ((List.ofFn of).take k).prod by
      have h := key n le_rfl (by omega)
      rwa [List.take_of_length_le (by simp)] at h
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    intro hk hi
    obtain _ | k := k
    · simp
    by_cases h : k = i + 1
    · subst h
      rw [step _ (by omega), step _ (by omega), map_mul, map_mul, ih i (by omega) (by omega)
        (by omega), artinRepresentation_σ, artinRepresentation_σ]
      simp [artinEndomorphism, artinHom, artinFun, mul_assoc]
    · rw [step _ (by omega), map_mul, ih k (by omega) (by omega) h, artinRepresentation_σ]
      simp [artinEndomorphism, artinHom, artinFun, h, show k ≠ i by omega]
  | mul β γ hβ hγ => rw [map_mul, MulAut.mul_apply, hγ, hβ]
  | inv β hβ => rw [map_inv, MulAut.inv_apply, MulEquiv.symm_apply_eq, hβ]

/-- Every braid sends the free generators to conjugates of free generators, which it permutes by
its permutation. -/
theorem exists_conj (β : BraidGroup n) (i : Fin n) :
    ∃ w, artinRepresentation n β (of i) = w * of (BraidGroup.toPerm n β i) * w⁻¹ := by
  induction β using induction generalizing i with
  | one => exact ⟨1, by simp⟩
  | gen j =>
    rw [artinRepresentation_σ, BraidGroup.toPerm_σ_eq_swap]
    simp only [artinEndomorphism, artinHom, lift_apply_of, artinFun]
    split_ifs with h1 h2
    · exact ⟨of ⟨j, by omega⟩, by simp [h1]⟩
    · exact ⟨1, by simp [h2]⟩
    · exact ⟨1, by rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; simp⟩
  | mul β γ hβ hγ =>
    obtain ⟨w, hw⟩ := hγ i
    obtain ⟨v, hv⟩ := hβ (BraidGroup.toPerm n γ i)
    exact ⟨artinRepresentation n β w * v, by
      rw [map_mul, MulAut.mul_apply, hw, map_mul, map_mul, map_inv, hv, map_mul,
        Equiv.Perm.mul_apply]
      group⟩
  | inv β hβ =>
    obtain ⟨w, hw⟩ := hβ (BraidGroup.toPerm n β⁻¹ i)
    rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply] at hw
    refine ⟨((artinRepresentation n β)⁻¹ w)⁻¹, ?_⟩
    rw [map_inv, MulAut.inv_apply, MulAut.inv_apply, MulEquiv.symm_apply_eq, map_mul, map_mul, hw]
    simp [mul_assoc]

/-- **Artin's theorem.**  An automorphism of the free group is the action of a braid exactly when it
sends every free generator to a conjugate of a free generator and fixes their product in order. -/
theorem mem_range_iff (φ : MulAut (FreeGroup (Fin n))) :
    φ ∈ (artinRepresentation n).range ↔ (∀ i, ∃ w j, φ (of i) = w * of j * w⁻¹) ∧
      φ (List.ofFn of).prod = (List.ofFn of).prod := by
  constructor
  · rintro ⟨β, rfl⟩
    exact ⟨fun i => (exists_conj β i).imp fun _ h => ⟨_, h⟩, product_fixed β⟩
  · rintro ⟨h, hp⟩
    obtain ⟨β, hβ⟩ := ComplementaryLemmas.exists_artinRepresentation_eq φ.toMonoidHom h hp
    exact ⟨β, MulEquiv.ext hβ⟩

/-- The full twist of two strands is conjugation by the product of the free generators. -/
theorem apply_sq (x : FreeGroup (Fin 2)) :
    artinRepresentation 2 (BraidGroup.σ 0 ^ 2) x = of 0 * of 1 * x * (of 0 * of 1)⁻¹ := by
  refine DFunLike.congr_fun (f := (artinRepresentation 2 (BraidGroup.σ 0 ^ 2)).toMonoidHom)
    (g := (MulAut.conj (of 0 * of 1)).toMonoidHom) (FreeGroup.ext_hom _ _ fun i => ?_) x
  fin_cases i <;>
    simp [pow_two, artinRepresentation_σ, artinEndomorphism, artinHom, artinFun, mul_assoc]

/-- Seen through the inversion of every free generator, a generator acts by
`x_i ↦ x_i⁻¹ x_{i+1} x_i` and `x_{i+1} ↦ x_i`, the other common normalisation. -/
theorem apply_inverted :
    let ι : FreeGroup (Fin 2) →* FreeGroup (Fin 2) := FreeGroup.lift fun k => (of k)⁻¹
    ι (artinRepresentation 2 (BraidGroup.σ 0) (ι (of 0))) = (of 0)⁻¹ * of 1 * of 0 ∧
      ι (artinRepresentation 2 (BraidGroup.σ 0) (ι (of 1))) = of 0 := by
  simp [artinRepresentation_σ, artinEndomorphism, artinHom, artinFun, mul_assoc]

/-- Artin's representation is faithful. -/
theorem injective (n : ℕ) : Injective (artinRepresentation n) :=
  artinRepresentation_injective artinRepresentation_σ

/-- It is the one representation with Artin's endomorphisms at the generators. -/
theorem eq_of_σ {ρ : BraidGroup n →* MulAut (FreeGroup (Fin n))}
    (hρ : ∀ i x, ρ (BraidGroup.σ i) x = artinEndomorphism i x) :
    ρ = artinRepresentation n := by
  refine PresentedGroup.ext fun i => ?_
  ext x : 1
  exact (hρ i x).trans (artinRepresentation_σ i x).symm

/-- The generators act with the exponent `k`, by `x_i ↦ x_i ^ k * x_{i+1} * x_i ^ (-k)` and
`x_{i+1} ↦ x_i`, as in the source's series (1). -/
def HasExponent (k : ℤ) (ρ : BraidGroup n →* MulAut (FreeGroup (Fin n))) : Prop :=
  ∀ i : Fin (n - 1),
    ρ (BraidGroup.σ i) (of ⟨i, by omega⟩) =
      of ⟨i, by omega⟩ ^ k * of ⟨i + 1, by omega⟩ * of ⟨i, by omega⟩ ^ (-k) ∧
    ρ (BraidGroup.σ i) (of ⟨i + 1, by omega⟩) = of ⟨i, by omega⟩ ∧
    ∀ j : Fin n, j.val ≠ i → j.val ≠ i + 1 → ρ (BraidGroup.σ i) (of j) = of j

/-- For every exponent `k ≠ 0` the braid group acts faithfully on the free group, and Artin's
representation is the member `k = 1` of this series. -/
theorem exists_series (n : ℕ) {k : ℤ} (hk : k ≠ 0) :
    ∃ ρ : BraidGroup n →* MulAut (FreeGroup (Fin n)), Injective ρ ∧ HasExponent k ρ ∧
      (k = 1 → ρ = artinRepresentation n) := by
  obtain ⟨ρ, h, hρ⟩ := BraidGroup.exists_artinPower n hk
  refine ⟨ρ, h, hρ, fun h1 => eq_of_σ fun i x => ?_⟩
  refine DFunLike.congr_fun (f := (ρ (BraidGroup.σ i)).toMonoidHom) (g := artinEndomorphism i)
    (FreeGroup.ext_hom _ _ fun j => ?_) x
  obtain ⟨ha, hb, hc⟩ := hρ i
  simp only [artinEndomorphism, artinHom, lift_apply_of, artinFun]
  split_ifs with h2 h3
  · subst h1 h2
    simpa using ha
  · subst h3
    exact hb
  · exact hc j (fun h => h2 (Fin.ext h)) fun h => h3 (Fin.ext h)

/-- The actions with the exponents `k` and `-k` are conjugate, by the automorphism that inverts every
free generator. -/
theorem HasExponent.apply_inverted {k : ℤ} {ρ ρ' : BraidGroup n →* MulAut (FreeGroup (Fin n))}
    (hρ : HasExponent k ρ) (hρ' : HasExponent (-k) ρ') (β : BraidGroup n) (x : FreeGroup (Fin n)) :
    ρ' β (FreeGroup.lift (fun j => (of j)⁻¹) x) = FreeGroup.lift (fun j => (of j)⁻¹) (ρ β x) := by
  induction β using induction generalizing x with
  | one => simp
  | gen i =>
    refine DFunLike.congr_fun (f := (ρ' (BraidGroup.σ i)).toMonoidHom.comp (FreeGroup.lift _))
      (g := (FreeGroup.lift _).comp (ρ (BraidGroup.σ i)).toMonoidHom)
      (FreeGroup.ext_hom _ _ fun ⟨j, hj⟩ => ?_) x
    obtain ⟨ha, hb, hc⟩ := hρ i
    obtain ⟨ha', hb', hc'⟩ := hρ' i
    by_cases h : j = i
    · subst h
      simp [ha, ha', mul_assoc]
    by_cases h' : j = i + 1
    · subst h'
      simp [hb, hb']
    simp [hc ⟨j, hj⟩ h h', hc' ⟨j, hj⟩ h h']
  | mul β γ hβ hγ => rw [map_mul, map_mul, MulAut.mul_apply, MulAut.mul_apply, hγ, hβ]
  | inv β hβ =>
    rw [map_inv, map_inv, MulAut.inv_apply, MulEquiv.symm_apply_eq, hβ, MulAut.apply_inv_self]

/-- The representation passes to the quotient of the free group by the normal closure of the `m`-th
powers of the free generators, and stays faithful there for `m ≠ 1`. -/
theorem exists_quotient (n : ℕ) {m : ℕ} (hm : m ≠ 1) :
    ∃ ρ : BraidGroup n →*
        MulAut (FreeGroup (Fin n) ⧸ Subgroup.normalClosure (Set.range fun j : Fin n => of j ^ m)),
      Injective ρ ∧ ∀ β (x : FreeGroup (Fin n)), ρ β x = artinRepresentation n β x :=
  BraidGroup.exists_artinQuotient n hm

/-- It is the restriction of the action on the free group on countably many letters. -/
theorem map_val (β : BraidGroup n) (x : FreeGroup (Fin n)) :
    FreeGroup.map Fin.val (artinRepresentation n β x) =
      BraidGroup.artinAction n β (FreeGroup.map Fin.val x) :=
  map_val_artinRepresentation artinRepresentation_σ β x

/-- On a generator it is inverse to the action that conjugates by the right letter. -/
theorem artin_σ_eq_inv (i : Fin (n - 1)) :
    BraidGroup.artin n (BraidGroup.σ i) = (artinRepresentation n (BraidGroup.σ i))⁻¹ := by
  refine eq_inv_of_mul_eq_one_left (Combing.mulAut_ext fun c => ?_)
  have hne : (⟨i.val, by omega⟩ : Fin n) ≠ ⟨i.val + 1, by omega⟩ := by simp [Fin.ext_iff]
  rw [BraidGroup.artin_σ, MulAut.mul_apply, MulAut.one_apply, artinRepresentation_σ,
    Combing.swapAut_apply hne]
  simp only [artinEndomorphism, artinHom, lift_apply_of, artinFun]
  split_ifs with h1 h2
  · subst h1
    simp only [map_mul, map_inv, Combing.swapHom_of, Combing.swapFun, if_true, if_neg hne.symm]
    group
  · subst h2
    simp [Combing.swapHom_of, Combing.swapFun]
  · simp [Combing.swapHom_of, Combing.swapFun, h1, h2]

end Braid.ArtinRepresentationSanity

end
