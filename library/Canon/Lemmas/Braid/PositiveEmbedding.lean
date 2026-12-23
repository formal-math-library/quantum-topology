import Canon.Braid.Positive
import Canon.Lemmas.Braid.Basic
import Canon.Lemmas.Garside.ArtinEmbedding

/-!
# Garside's embedding theorem for the positive braid monoid

The positive braid monoid `B_n⁺`, presented by Artin's relations, is left and right
cancellative, and every monoid homomorphism `B_n⁺ → B_n` that sends generators to generators is
injective. Consequently two positive words represent the same braid exactly when they represent
the same element of `B_n⁺`.

The proofs combine Garside's cancellation argument for complemented presentations
(`Canon.Lemmas.Monoid.Complemented`, `Canon.Lemmas.Garside.ArtinCube`), the half twist
(`Canon.Lemmas.Garside.ArtinDelta`) and Ore's theorem (`Canon.Lemmas.Garside.Ore`).
-/

namespace Braid

namespace PositiveBraidMonoid

variable {n : ℕ}

/-- The relations of the positive braid monoid are Artin's braid relations on `n - 1` letters,
in the form used by the lemma library on complemented presentations. -/
theorem isArtinRel (n : ℕ) : Garside.IsArtinRel (n - 1) (artinMonoidRel n) := by
  intro x y
  unfold artinMonoidRel
  constructor
  · rintro (⟨i, j, h, hx, hy⟩ | ⟨i, j, h, hx, hy⟩)
    · exact Or.inl ⟨i, j, h, hx, hy⟩
    · exact Or.inr ⟨i, j, h, hx, hy⟩
  · rintro (⟨i, j, h, hx, hy⟩ | ⟨i, j, h, hx, hy⟩)
    · exact Or.inl ⟨i, j, h, hx, hy⟩
    · exact Or.inr ⟨i, j, h, hx, hy⟩

/-- Far commutation in the positive braid monoid. -/
theorem σ_mul_σ_of_add_two_le {i j : Fin (n - 1)} (h : i.val + 2 ≤ j.val) :
    (σ i : PositiveBraidMonoid n) * σ j = σ j * σ i :=
  PresentedMonoid.mk_eq_mk_iff.2 ((isArtinRel n).rel_comm h)

/-- The braid relation in the positive braid monoid. -/
theorem σ_mul_σ_mul_σ {i j : Fin (n - 1)} (h : i.val + 1 = j.val) :
    (σ i : PositiveBraidMonoid n) * σ j * σ i = σ j * σ i * σ j :=
  PresentedMonoid.mk_eq_mk_iff.2 ((isArtinRel n).rel_braid h)

/-- The positive braid monoid is left cancellative. -/
theorem left_cancel (a b c : PositiveBraidMonoid n) (h : a * b = a * c) : b = c :=
  (isArtinRel n).mul_left_cancel a b c h

/-- The positive braid monoid is right cancellative. -/
theorem right_cancel (a b c : PositiveBraidMonoid n) (h : a * c = b * c) : a = b :=
  (isArtinRel n).mul_right_cancel a b c h

/-- Any two elements of the positive braid monoid have a common right multiple. -/
theorem exists_common_right_mul (x y : PositiveBraidMonoid n) : ∃ c d, x * c = y * d :=
  (isArtinRel n).exists_common_right_mul x y

/-- Any two elements of the positive braid monoid have a common left multiple. -/
theorem exists_common_left_mul (x y : PositiveBraidMonoid n) : ∃ c d, c * x = d * y :=
  (isArtinRel n).exists_common_left_mul x y

/-- Two homomorphisms from the positive braid monoid that agree on the generators are equal. -/
theorem hom_ext_σ {M : Type*} [Monoid M] {φ ψ : PositiveBraidMonoid n →* M}
    (h : ∀ i : Fin (n - 1), φ (σ i) = ψ (σ i)) : φ = ψ :=
  PresentedMonoid.ext (artinMonoidRel n) h

/-- The braid group has the universal property of the group completion of the positive braid
monoid: every homomorphism from the positive braid monoid to a group factors through any
homomorphism to the braid group that sends generators to generators. -/
theorem exists_hom_comp_eq (φ : PositiveBraidMonoid n →* BraidGroup n)
    (hφ : ∀ i : Fin (n - 1), φ (σ i) = BraidGroup.σ i) {H : Type*} [Group H]
    (ι : PositiveBraidMonoid n →* H) : ∃ ψ : BraidGroup n →* H, ∀ x, ψ (φ x) = ι x := by
  have hcomm : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val →
      ι (σ i) * ι (σ j) = ι (σ j) * ι (σ i) := by
    intro i j hij
    rw [← map_mul, ← map_mul, σ_mul_σ_of_add_two_le hij]
  have hbraid : ∀ i j : Fin (n - 1), i.val + 1 = j.val →
      ι (σ i) * ι (σ j) * ι (σ i) = ι (σ j) * ι (σ i) * ι (σ j) := by
    intro i j hij
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, σ_mul_σ_mul_σ hij]
  refine ⟨BraidGroup.lift (fun i => ι (σ i)) hcomm hbraid, fun x => ?_⟩
  have key : (BraidGroup.lift (fun i => ι (σ i)) hcomm hbraid).comp φ = ι :=
    hom_ext_σ fun i => by simp [hφ]
  exact DFunLike.congr_fun key x

/-- **Garside's embedding theorem.** A monoid homomorphism from the positive braid monoid to
the braid group that sends every generator `σ i` to the Artin generator `σ i` is injective. -/
theorem injective_of_map_σ (φ : PositiveBraidMonoid n →* BraidGroup n)
    (hφ : ∀ i : Fin (n - 1), φ (σ i) = BraidGroup.σ i) : Function.Injective φ :=
  (isArtinRel n).injective_of_universal (G := BraidGroup n) φ
    fun _ _ ι => exists_hom_comp_eq φ hφ ι

/-- The value of a positive word on the Artin generators of the braid group satisfies the
relations of the positive braid monoid. -/
theorem lift_σ_eq_of_rel (u v : FreeMonoid (Fin (n - 1))) (h : artinMonoidRel n u v) :
    FreeMonoid.lift (BraidGroup.σ : Fin (n - 1) → BraidGroup n) u =
      FreeMonoid.lift BraidGroup.σ v := by
  rcases h with ⟨i, j, hij, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩
  · simpa using BraidGroup.σ_comm hij
  · simpa using BraidGroup.σ_braid hij

/-- There is an injective monoid homomorphism from the positive braid monoid to the braid group
sending generators to generators. -/
theorem exists_injective_hom (n : ℕ) :
    ∃ φ : PositiveBraidMonoid n →* BraidGroup n,
      (∀ i : Fin (n - 1), φ (σ i) = BraidGroup.σ i) ∧ Function.Injective φ := by
  let φ : PositiveBraidMonoid n →* BraidGroup n :=
    PresentedMonoid.lift (BraidGroup.σ : Fin (n - 1) → BraidGroup n) lift_σ_eq_of_rel
  have hφ : ∀ i : Fin (n - 1), φ (σ i) = BraidGroup.σ i := fun i => rfl
  exact ⟨φ, hφ, injective_of_map_σ φ hφ⟩

/-- The value of a positive word on the generators of the positive braid monoid is the element
that the word represents. -/
theorem lift_σ_eq_mk (u : FreeMonoid (Fin (n - 1))) :
    FreeMonoid.lift (σ : Fin (n - 1) → PositiveBraidMonoid n) u = mk n u := by
  have h : FreeMonoid.lift (σ : Fin (n - 1) → PositiveBraidMonoid n) = mk n :=
    FreeMonoid.hom_eq fun i => by simp [σ]
  rw [h]

/-- Two positive words represent the same braid exactly when they represent the same element
of the positive braid monoid. -/
theorem lift_σ_eq_lift_σ_iff (u v : FreeMonoid (Fin (n - 1))) :
    FreeMonoid.lift (BraidGroup.σ : Fin (n - 1) → BraidGroup n) u =
        FreeMonoid.lift BraidGroup.σ v ↔
      FreeMonoid.lift (σ : Fin (n - 1) → PositiveBraidMonoid n) u = FreeMonoid.lift σ v := by
  obtain ⟨φ, hφ, hinj⟩ := exists_injective_hom n
  have h : ∀ w : FreeMonoid (Fin (n - 1)),
      FreeMonoid.lift (BraidGroup.σ : Fin (n - 1) → BraidGroup n) w =
        φ (FreeMonoid.lift (σ : Fin (n - 1) → PositiveBraidMonoid n) w) := by
    intro w
    have h' : FreeMonoid.lift (BraidGroup.σ : Fin (n - 1) → BraidGroup n) =
        φ.comp (FreeMonoid.lift (σ : Fin (n - 1) → PositiveBraidMonoid n)) :=
      FreeMonoid.hom_eq fun i => by simp [hφ]
    rw [h']
    rfl
  rw [h u, h v]
  exact ⟨fun huv => hinj huv, fun huv => congrArg φ huv⟩

end PositiveBraidMonoid

end Braid
