/-
The action of full twists on the free group.
-/
import Canon.Braid.ArtinRepresentation
import Canon.Lemmas.Braid.ArtinEndomorphism
import Canon.Lemmas.Braid.MarkovConj
import Canon.Lemmas.Braid.Perm
import Canon.Lemmas.Braid.ShuffleFullTwist

/-!
# Full twists on the free group

The full twist of neighbouring strands acts on the free group like conjugation by the product of
their letters.

## Main definitions

* `Braid.letter n i`: the free generators as a family indexed by the natural numbers.

## Main results

* `Braid.artinRepresentation_fullTwist`: the letters of the strands are conjugated by their product.
* `Braid.toPerm_fullTwist`: all strands keep their places.
* `Braid.artinRepresentation_inclSucc`, `Braid.inclSucc_fullTwist`: one more strand.
-/

namespace Braid

open BraidGroup Garside

noncomputable section

variable {n : ℕ}

/-- The free generators as a family indexed by the natural numbers. -/
def letter (n i : ℕ) : FreeGroup (Fin n) :=
  if h : i < n then FreeGroup.of ⟨i, h⟩ else 1

@[simp]
theorem letter_val (i : Fin n) : letter n i = FreeGroup.of i :=
  dif_pos i.isLt

theorem artinRepresentation_σNat_left {i : ℕ} (hi : i + 1 < n) :
    artinRepresentation n (σNat n i) (letter n i) =
      letter n i * letter n (i + 1) * (letter n i)⁻¹ := by
  rw [σNat_of_lt (by omega), artinRepresentation, lift_σ, letter, letter, dif_pos hi,
    dif_pos (by omega)]
  exact FreeGroup.artinHom_of_left

theorem artinRepresentation_σNat_right {i : ℕ} (hi : i + 1 < n) :
    artinRepresentation n (σNat n i) (letter n (i + 1)) = letter n i := by
  rw [σNat_of_lt (by omega), artinRepresentation, lift_σ, letter, letter, dif_pos hi,
    dif_pos (by omega)]
  exact FreeGroup.artinHom_of_right (by simp [Fin.ext_iff])

theorem artinRepresentation_σNat_of_ne {i j : ℕ} (h₁ : j ≠ i) (h₂ : j ≠ i + 1) :
    artinRepresentation n (σNat n i) (letter n j) = letter n j := by
  by_cases hi : i < n - 1
  · rw [σNat_of_lt hi, artinRepresentation, lift_σ, letter]
    split_ifs
    · exact FreeGroup.artinHom_of_ne (by simpa [Fin.ext_iff]) (by simpa [Fin.ext_iff])
    · exact map_one _
  · rw [σNat_of_le (by omega), map_one, MulAut.one_apply]

/-- The strand `a + k` goes once around the `k` strands on its left: the action on the letters. -/
theorem artinRepresentation_jucysMurphy {a k : ℕ} (h : a + k < n) :
    let y := ascRun (letter n) a k * letter n (a + k) * (ascRun (letter n) a k)⁻¹
    artinRepresentation n (jucysMurphy (σNat n) a k) (letter n (a + k)) = y ∧
      (∀ i, a ≤ i → i < a + k → artinRepresentation n (jucysMurphy (σNat n) a k) (letter n i) =
        y * letter n i * y⁻¹) ∧
      ∀ i, i < a ∨ a + k < i →
        artinRepresentation n (jucysMurphy (σNat n) a k) (letter n i) = letter n i := by
  induction k with
  | zero =>
    refine ⟨by simp [jucysMurphy], fun i h₁ h₂ => by omega, fun i _ => by simp [jucysMurphy]⟩
  | succ k ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih (by omega)
    have hs (x) : artinRepresentation n (jucysMurphy (σNat n) a (k + 1)) x =
        artinRepresentation n (σNat n (a + k)) (artinRepresentation n (jucysMurphy (σNat n) a k)
          (artinRepresentation n (σNat n (a + k)) x)) := by
      simp only [jucysMurphy, ascRun_succ, descRun_succ, map_mul, MulAut.mul_apply]
    have hu : artinRepresentation n (σNat n (a + k)) (ascRun (letter n) a k) =
        ascRun (letter n) a k := by
      refine (map_ascRun (artinRepresentation n (σNat n (a + k))).toMonoidHom _ _ _).trans
        (ascRun_congr fun i _ _ => ?_)
      exact artinRepresentation_σNat_of_ne (by omega) (by omega)
    have hy : artinRepresentation n (σNat n (a + k)) (ascRun (letter n) a k * letter n (a + k) *
        (ascRun (letter n) a k)⁻¹) = ascRun (letter n) a (k + 1) * letter n (a + (k + 1)) *
          (ascRun (letter n) a (k + 1))⁻¹ := by
      rw [map_mul, map_mul, map_inv, hu, artinRepresentation_σNat_left (by omega), ascRun_succ]
      simp only [mul_assoc, mul_inv_rev, add_assoc]
    generalize ascRun (letter n) a k * letter n (a + k) * (ascRun (letter n) a k)⁻¹ = y at h₁ h₂ hy
    rw [← hy]
    refine ⟨?_, fun i hi hi' => ?_, fun i hi => ?_⟩
    · rw [hs, ← add_assoc, artinRepresentation_σNat_right (by omega), h₁]
    · rw [hs]
      rcases eq_or_ne i (a + k) with rfl | hne
      · simp only [artinRepresentation_σNat_left (show a + k + 1 < n by omega), map_mul, map_inv,
          h₁, h₃ (a + k + 1) (by omega),
          artinRepresentation_σNat_right (show a + k + 1 < n by omega)]
      · simp only [artinRepresentation_σNat_of_ne hne (show i ≠ a + k + 1 by omega),
          h₂ i hi (by omega), map_mul, map_inv]
    · rw [hs, artinRepresentation_σNat_of_ne (by omega) (by omega), h₃ i (by omega),
        artinRepresentation_σNat_of_ne (by omega) (by omega)]

/-- **Full twists on the free group.**  The full twist of the strands `a, …, a + k` conjugates their
letters by their product and fixes the other ones. -/
theorem artinRepresentation_fullTwist {a k : ℕ} (h : a + k < n) :
    (∀ i, a ≤ i → i ≤ a + k → artinRepresentation n (fullTwist (σNat n) a k) (letter n i) =
      ascRun (letter n) a (k + 1) * letter n i * (ascRun (letter n) a (k + 1))⁻¹) ∧
      ∀ i, i < a ∨ a + k < i →
        artinRepresentation n (fullTwist (σNat n) a k) (letter n i) = letter n i := by
  induction k with
  | zero =>
    refine ⟨fun i h₁ h₂ => ?_, fun i _ => by simp⟩
    obtain rfl : i = a := by omega
    simp [ascRun_succ]
  | succ k ih =>
    obtain ⟨h₁, h₂⟩ := ih (by omega)
    obtain ⟨g₁, g₂, g₃⟩ := artinRepresentation_jucysMurphy (n := n) (a := a) (k := k + 1) h
    have hw : artinRepresentation n (fullTwist (σNat n) a k) (ascRun (letter n) a (k + 1)) =
        ascRun (letter n) a (k + 1) := by
      refine (map_ascRun (artinRepresentation n (fullTwist (σNat n) a k)).toMonoidHom _ _ _).trans
        ((ascRun_congr fun i hi hi' => h₁ i hi (by omega)).trans ?_)
      exact (map_ascRun (MulAut.conj (ascRun (letter n) a (k + 1))).toMonoidHom _ _ _).symm.trans
        (mul_inv_cancel_right _ _)
    simp only [(artinFamily_σNat n).fullTwist_succ (show a + k + 1 ≤ n - 1 by omega), map_mul,
      MulAut.mul_apply]
    refine ⟨fun i hi hi' => ?_, fun i hi => ?_⟩
    · rcases eq_or_ne i (a + (k + 1)) with rfl | hne
      · rw [g₁, map_mul, map_mul, map_inv, hw, h₂ _ (by omega), ascRun_succ (letter n) a (k + 1)]
        group
      · rw [g₂ i hi (by omega)]
        simp only [map_mul, map_inv, hw, h₂ _ (show a + (k + 1) < a ∨ a + k < a + (k + 1) by omega)]
        rw [h₁ i hi (by omega), ascRun_succ (letter n) a (k + 1)]
        group
    · rw [g₃ i hi, h₂ i (by omega)]

theorem toPerm_jucysMurphy (a k : ℕ) : toPerm n (jucysMurphy (σNat n) a k) = 1 := by
  induction k with
  | zero => simp [jucysMurphy]
  | succ k ih =>
    have hs : toPerm n (σNat n (a + k)) * toPerm n (σNat n (a + k)) = 1 := by
      by_cases h : a + k < n - 1
      · rw [σNat_of_lt h, toPerm_σ_eq_swap, Equiv.swap_mul_self]
      · rw [σNat_of_le (by omega), map_one, one_mul]
    rw [jucysMurphy, map_mul] at ih
    rw [jucysMurphy, ascRun_succ, descRun_succ, map_mul, map_mul, map_mul, ← mul_assoc,
      mul_assoc (toPerm n (σNat n (a + k))), ih, mul_one, hs]

/-- The strands of a full twist keep their places. -/
theorem toPerm_fullTwist {a k : ℕ} (h : a + k < n) : toPerm n (fullTwist (σNat n) a k) = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [(artinFamily_σNat n).fullTwist_succ (by omega), map_mul, ih (by omega), toPerm_jucysMurphy,
      one_mul]

/-- The action of a braid with one more straight strand on the letters of the other strands. -/
theorem artinRepresentation_inclSucc (β : BraidGroup n) (x : FreeGroup (Fin n)) :
    artinRepresentation (n + 1) (inclSucc n β) (FreeGroup.map Fin.castSucc x) =
      FreeGroup.map Fin.castSucc (artinRepresentation n β x) := by
  have h : (artinAction (n + 1)).comp (inclSucc n) = artinAction n := by
    ext i : 1
    rw [MonoidHom.comp_apply, inclSucc_σ, artinAction_σ, artinAction_σ]
  have hv (y : FreeGroup (Fin n)) :
      FreeGroup.map Fin.val (FreeGroup.map Fin.castSucc y) = FreeGroup.map Fin.val y :=
    FreeGroup.map.comp _ _ _
  refine FreeGroup.map_injective Fin.val_injective ?_
  rw [map_val_artinRepresentation fun _ _ => by rw [artinRepresentation, lift_σ]; rfl, hv, hv,
    map_val_artinRepresentation fun _ _ => by rw [artinRepresentation, lift_σ]; rfl, ← h]
  rfl

theorem artinRepresentation_inclSucc_last (β : BraidGroup n) :
    artinRepresentation (n + 1) (inclSucc n β) (FreeGroup.of (Fin.last n)) =
      FreeGroup.of (Fin.last n) := by
  have h : Subgroup.closure (Set.range (σ (n := n))) ≤
      (MulAction.stabilizer (MulAut (FreeGroup (Fin (n + 1)))) (FreeGroup.of (Fin.last n))).comap
        ((artinRepresentation (n + 1)).comp (inclSucc n)) := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    change artinRepresentation (n + 1) (inclSucc n (σ i)) _ = _
    rw [← σNat_val, inclSucc_σNat i.isLt, ← letter_val]
    exact artinRepresentation_σNat_of_ne (by simp; omega) (by simp; omega)
  rw [closure_range_σ] at h
  exact h (Subgroup.mem_top β)

/-- A full twist remains one if there is one more strand. -/
theorem inclSucc_fullTwist {a k : ℕ} (h : a + k < n) :
    inclSucc n (fullTwist (σNat n) a k) = fullTwist (σNat (n + 1)) a k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [(artinFamily_σNat n).fullTwist_succ (by omega), map_mul, ih (by omega), jucysMurphy,
      map_mul, inclSucc_descRun (by omega), inclSucc_ascRun (by omega),
      (artinFamily_σNat (n + 1)).fullTwist_succ (by omega), jucysMurphy]

end

end Braid
