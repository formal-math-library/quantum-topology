import Canon.Lemmas.Braid.Band
import Canon.Lemmas.Braid.BandFamily
import Canon.Lemmas.Garside.Ore

/-!
# The monoid of positive band words embeds in the braid group

Birman, Ko and Lee prove that the monoid presented by the band generators and their relations
embeds in the braid group. This file reduces that statement to cancellation in the monoid:

* any two elements of `Braid.BandMonoid n` have a common right multiple
  (`Braid.BandMonoid.exists_common_right_mul`), because every element divides a power of `δ`;
* every homomorphism from `Braid.BandMonoid n` to a group factors through the comparison
  homomorphism to the braid group (`Braid.BandMonoid.exists_hom_comp_eq`);
* hence, by Ore's theorem, the comparison homomorphism is injective as soon as the monoid is
  left and right cancellative (`Braid.BandMonoid.toBraidGroup_injective_of_cancel`).
-/

namespace ArtinFamily

variable {G H : Type*} [Group G] [Group H]

/-- A homomorphism maps descending products to descending products. -/
lemma map_descProd (f : G →* H) (s : ℕ → G) (k : ℕ) :
    f (descProd s k) = descProd (fun i => f (s i)) k := by
  induction k with
  | zero => simp
  | succ k ih => rw [descProd_succ, map_mul, ih, descProd_succ]

/-- A homomorphism maps band generators to band generators. -/
lemma map_band (f : G →* H) (s : ℕ → G) (r k : ℕ) :
    f (band s r k) = band (fun i => f (s i)) r k := by
  simp only [band_def, map_mul, map_inv, map_descProd]
  rfl

/-- A descending product depends only on the members that occur in it. -/
lemma descProd_congr {s s' : ℕ → G} {k : ℕ} (h : ∀ i, i < k → s i = s' i) :
    descProd s k = descProd s' k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [descProd_succ, descProd_succ, h k (by omega), ih fun i hi => h i (by omega)]

/-- A band generator depends only on the members of the family between its two strands. -/
lemma band_congr {s s' : ℕ → G} {r k : ℕ} (hk : 0 < k)
    (h : ∀ i, r ≤ i → i < r + k → s i = s' i) : band s r k = band s' r k := by
  have e : descProd (shift r s) k = descProd (shift r s') k :=
    descProd_congr fun i hi => h (r + i) (by omega) (by omega)
  rw [band_def, band_def, e, h r le_rfl (by omega)]

end ArtinFamily

namespace BandFamily

variable {M N : Type*} [Monoid M] [Monoid N]

/-- The band relations are preserved by homomorphisms. -/
lemma Rel.map {a : ℕ → ℕ → M} {m : ℕ} (h : Rel a m) (f : M →* N) :
    Rel (fun t s => f (a t s)) m where
  comm_lt t s r q h1 h2 h3 h4 := by
    rw [← map_mul, ← map_mul, h.comm_lt t s r q h1 h2 h3 h4]
  comm_nested t s r q h1 h2 h3 h4 := by
    rw [← map_mul, ← map_mul, h.comm_nested t s r q h1 h2 h3 h4]
  tri t s r h1 h2 h3 := by
    rw [← map_mul, ← map_mul, h.tri t s r h1 h2 h3]
  tri' t s r h1 h2 h3 := by
    rw [← map_mul, ← map_mul, h.tri' t s r h1 h2 h3]

end BandFamily

namespace Braid

namespace BandMonoid

open BraidGroup

variable {n : ℕ}

/-- The generators of the monoid of positive band words as a family indexed by pairs of natural
numbers: `aNat n t s` is `a t s` when both indices are less than `n`, and `1` otherwise. -/
def aNat (n : ℕ) (t s : ℕ) : BandMonoid n :=
  if h : t < n ∧ s < n then a ⟨t, h.1⟩ ⟨s, h.2⟩ else 1

/-- The member of the extended family at two indices less than `n` is a generator. -/
lemma aNat_of_lt {t s : ℕ} (ht : t < n) (hs : s < n) : aNat n t s = a ⟨t, ht⟩ ⟨s, hs⟩ :=
  dif_pos ⟨ht, hs⟩

/-- The extended family restricts to the generators. -/
@[simp] lemma aNat_val (t s : Fin n) : aNat n t.val s.val = a t s :=
  dif_pos ⟨t.isLt, s.isLt⟩

/-- The extended family of generators satisfies the band relations on the strands
`0, …, n - 1`. -/
lemma aNat_rel (n : ℕ) : BandFamily.Rel (aNat n) (n - 1) where
  comm_lt t s r q h1 h2 h3 h4 := by
    rw [aNat_of_lt (show t < n by omega) (show s < n by omega),
      aNat_of_lt (show r < n by omega) (show q < n by omega)]
    apply a_mul_a_comm (Fin.mk_lt_mk.2 h1) (Fin.mk_lt_mk.2 h3)
    have e1 : ((t : ℤ) - r) < 0 := by omega
    have e2 : ((t : ℤ) - q) < 0 := by omega
    have e3 : ((s : ℤ) - r) < 0 := by omega
    have e4 : ((s : ℤ) - q) < 0 := by omega
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg e1 e2) e3) e4
  comm_nested t s r q h1 h2 h3 h4 := by
    rw [aNat_of_lt (show t < n by omega) (show s < n by omega),
      aNat_of_lt (show r < n by omega) (show q < n by omega)]
    apply a_mul_a_comm (Fin.mk_lt_mk.2 h2) (Fin.mk_lt_mk.2 (by omega))
    have e1 : ((t : ℤ) - r) < 0 := by omega
    have e2 : 0 < ((t : ℤ) - q) := by omega
    have e3 : ((s : ℤ) - r) < 0 := by omega
    have e4 : 0 < ((s : ℤ) - q) := by omega
    exact mul_pos (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos e1 e2) e3) e4
  tri t s r h1 h2 h3 := by
    rw [aNat_of_lt (show t < n by omega) (show s < n by omega),
      aNat_of_lt (show s < n by omega) (show r < n by omega),
      aNat_of_lt (show t < n by omega) (show r < n by omega)]
    exact a_mul_a (Fin.mk_lt_mk.2 h1) (Fin.mk_lt_mk.2 h2)
  tri' t s r h1 h2 h3 := by
    rw [aNat_of_lt (show t < n by omega) (show s < n by omega),
      aNat_of_lt (show s < n by omega) (show r < n by omega),
      aNat_of_lt (show t < n by omega) (show r < n by omega)]
    exact a_mul_a' (Fin.mk_lt_mk.2 h1) (Fin.mk_lt_mk.2 h2)

/-- Every element of the monoid of positive band words is a product of members of the extended
family of generators. -/
lemma mem_closure_gens (x : BandMonoid n) :
    x ∈ Submonoid.closure (BandFamily.gens (aNat n) (n - 1)) := by
  have h : Submonoid.closure {x : BandMonoid n | ∃ t s : Fin n, s < t ∧ x = a t s}
      ≤ Submonoid.closure (BandFamily.gens (aNat n) (n - 1)) := by
    apply Submonoid.closure_mono
    rintro _ ⟨t, s, hst, rfl⟩
    have ht := t.isLt
    exact ⟨t.val, s.val, hst, by omega, (aNat_val t s).symm⟩
  exact h (by rw [closure_a]; exact Submonoid.mem_top x)

/-- The element `δ` of the monoid of positive band words: the product
`a (n-1) (n-2) * ⋯ * a 2 1 * a 1 0`. -/
def delta (n : ℕ) : BandMonoid n :=
  BandFamily.desc (aNat n) 0 (n - 1)

/-- Every positive band word is a left divisor of a power of `δ`. -/
theorem exists_mul_eq_delta_pow (x : BandMonoid n) : ∃ k : ℕ, ∃ y, x * y = delta n ^ k := by
  obtain ⟨k, y, -, e⟩ := (aNat_rel n).exists_mul_eq_delta_pow (mem_closure_gens x)
  exact ⟨k, y, e⟩

/-- Any two elements of the monoid of positive band words have a common right multiple. -/
theorem exists_common_right_mul (x y : BandMonoid n) : ∃ c d : BandMonoid n, x * c = y * d := by
  obtain ⟨c, -, d, -, e⟩ :=
    (aNat_rel n).exists_common_right_mul (mem_closure_gens x) (mem_closure_gens y)
  exact ⟨c, d, e⟩

/-- Every homomorphism from the monoid of positive band words to a group factors through the
comparison homomorphism to the braid group. -/
theorem exists_hom_comp_eq {H : Type*} [Group H] (ι : BandMonoid n →* H) :
    ∃ ψ : BraidGroup n →* H, ∀ x, ψ (toBraidGroup n x) = ι x := by
  have hb : BandFamily.Rel (fun t s => ι (aNat n t s)) (n - 1) := (aNat_rel n).map ι
  have hA := hb.artinRel
  let ψ : BraidGroup n →* H := BraidGroup.lift (fun i : Fin (n - 1) => ι (aNat n (i.val + 1) i.val))
    (fun i j hij => hA.comm i.val j.val hij j.isLt)
    (fun i j hij => by
      have h := hA.braid i.val (by have := j.isLt; omega)
      rw [← hij]
      exact h)
  refine ⟨ψ, fun x => ?_⟩
  have key : ψ.comp (toBraidGroup n) = ι := by
    apply hom_ext
    intro t s hst
    have hlt : s.val < t.val := hst
    have ht := t.isLt
    have hψ : ∀ i, i < n - 1 → ψ (σNat n i) = ι (aNat n (i + 1) i) := by
      intro i hi
      rw [σNat_of_lt hi]
      exact BraidGroup.lift_σ _ _ _ ⟨i, hi⟩
    rw [MonoidHom.comp_apply, toBraidGroup_a, band_eq_artinBand hst, ArtinFamily.map_band,
      ArtinFamily.band_congr (s' := fun i => ι (aNat n (i + 1) i)) (by omega)
        (fun i _ hi => hψ i (by omega)),
      hb.band_eq (by omega) (by omega)]
    have e : s.val + (t.val - s.val) = t.val := by omega
    rw [e, aNat_val]
  rw [← key]; rfl

/-- **The embedding theorem of Birman, Ko and Lee, given cancellation.** If the monoid of
positive band words is left and right cancellative, then the comparison homomorphism to the
braid group is injective. -/
theorem toBraidGroup_injective_of_cancel
    (hl : ∀ x y z : BandMonoid n, x * y = x * z → y = z)
    (hr : ∀ x y z : BandMonoid n, x * z = y * z → x = y) :
    Function.Injective (toBraidGroup n) :=
  Garside.injective_of_common_right_mul (toBraidGroup n) hl hr exists_common_right_mul
    (fun _ _ ι => exists_hom_comp_eq ι)

end BandMonoid

end Braid
