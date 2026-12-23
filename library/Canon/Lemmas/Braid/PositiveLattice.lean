/-
The positive braids as a Garside braid system: lattice of left divisibility.
-/
import Canon.Lemmas.Braid.PositiveEmbedding
import Canon.Lemmas.Braid.Positive
import Canon.Lemmas.Braid.Garside
import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.Braid.Perm
import Canon.Lemmas.Garside.NormalForm
import Canon.Lemmas.Garside.PermBraid
import Canon.Lemmas.Monoid.ComplementedPresented

/-!
# The lattice of positive braids

The submonoid of positive braids of the braid group on `m + 1` strands, with the Artin
generators, the exponent sum as length and the permutation of a braid, is a Garside braid system
in the sense of `Canon.Lemmas.Garside.NormalForm`: it is cancellative and two positive braids
with a common right multiple have a least one. Its fundamental element is the Garside element.

* `Braid.PositiveBraidMonoid.exists_lcm`: conditional least common right multiples in the
  presented monoid.
* `Braid.positiveEquiv`: the presented monoid is isomorphic to the submonoid of positive braids.
* `Braid.garsideSystem_positive`: the submonoid of positive braids is a Garside braid system.
* `Braid.fundamental_posGen`: its fundamental element is the Garside element.
-/

open Garside.Perm

namespace Braid

/-- Two elements of the positive braid monoid with a common right multiple have a least common
right multiple. -/
theorem PositiveBraidMonoid.exists_lcm {n : ℕ} (x y : PositiveBraidMonoid n)
    (h : ∃ z, x ∣ z ∧ y ∣ z) : ∃ l, x ∣ l ∧ y ∣ l ∧ ∀ z, x ∣ z → y ∣ z → l ∣ z :=
  Complemented.presented_exists_lcm (f := Garside.artinCompl (n - 1))
    (rels := artinMonoidRel n) (PositiveBraidMonoid.isArtinRel n).equiv_of_rel
    (fun a b => by
      simpa [FreeMonoid.ofList_cons] using (PositiveBraidMonoid.isArtinRel n).rel_compl a b)
    (Garside.slCompl_self _) (Garside.slCompl_length _ (Garside.finAdj_symm _))
    (Garside.slCompl_cube _ (Garside.finAdj_symm _) (Garside.finAdj_triangle _)) x y h

/-- The positive braid monoid given by Artin's presentation is isomorphic to the submonoid of
positive braids of the braid group, by the map that sends generators to generators. -/
noncomputable def positiveEquiv (n : ℕ) : PositiveBraidMonoid n ≃* positiveSubmonoid n :=
  (MulEquiv.ofBijective (PositiveBraidMonoid.toBraidGroup n).mrangeRestrict
    ⟨fun _ _ hab => PositiveBraidMonoid.injective_of_map_σ (PositiveBraidMonoid.toBraidGroup n)
        PositiveBraidMonoid.toBraidGroup_σ (congrArg Subtype.val hab),
      MonoidHom.mrangeRestrict_surjective _⟩).trans
    (MulEquiv.submonoidCongr (mrange_toBraidGroup n))

/-- Two positive braids with a common right multiple among positive braids have a least common
right multiple. -/
theorem positiveSubmonoid_exists_lcm {n : ℕ} (a b c : positiveSubmonoid n) (hac : a ∣ c)
    (hbc : b ∣ c) : ∃ l : positiveSubmonoid n, IsLcm a b l := by
  obtain ⟨l, hal, hbl, hl⟩ := PositiveBraidMonoid.exists_lcm ((positiveEquiv n).symm a)
    ((positiveEquiv n).symm b) ⟨(positiveEquiv n).symm c, map_dvd _ hac, map_dvd _ hbc⟩
  refine ⟨positiveEquiv n l, ?_, ?_, fun x hax hbx => ?_⟩
  · simpa using map_dvd (positiveEquiv n) hal
  · simpa using map_dvd (positiveEquiv n) hbl
  · simpa using map_dvd (positiveEquiv n)
      (hl ((positiveEquiv n).symm x) (map_dvd _ hax) (map_dvd _ hbx))

/-- The exponent sum of a positive braid is not negative. -/
theorem exponentSum_nonneg {n : ℕ} {b : BraidGroup n} (hb : b ∈ positiveSubmonoid n) :
    0 ≤ Multiplicative.toAdd (BraidGroup.exponentSum n b) := by
  induction hb using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [BraidGroup.toAdd_exponentSum_σ]
    exact zero_le_one
  | one => simp
  | mul x y _ _ hx hy =>
    rw [BraidGroup.toAdd_exponentSum_mul]
    exact add_nonneg hx hy

variable (m : ℕ)

/-- The Artin generators, as elements of the submonoid of positive braids on `m + 1` strands. -/
def posGen (i : Fin m) : positiveSubmonoid (m + 1) :=
  ⟨BraidGroup.σ (n := m + 1) i, σ_mem_positiveSubmonoid (n := m + 1) i⟩

/-- The length of a positive braid: its exponent sum, as a natural number. -/
def posLen (x : positiveSubmonoid (m + 1)) : ℕ :=
  (Multiplicative.toAdd (BraidGroup.exponentSum (m + 1) (x : BraidGroup (m + 1)))).toNat

/-- The permutation of a positive braid. -/
def posPerm : positiveSubmonoid (m + 1) →* Equiv.Perm (Fin (m + 1)) :=
  (BraidGroup.toPerm (m + 1)).comp (positiveSubmonoid (m + 1)).subtype

/-- Every positive braid is the product of a word in the Artin generators. -/
theorem exists_prod_posGen (x : positiveSubmonoid (m + 1)) :
    ∃ w : List (Fin m), (w.map (posGen m)).prod = x := by
  obtain ⟨b, hb⟩ := x
  induction hb using Submonoid.closure_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact ⟨[i], by simp [posGen]⟩
  | one => exact ⟨[], by simp; rfl⟩
  | mul y z hy hz ihy ihz =>
    obtain ⟨u, hu⟩ := ihy
    obtain ⟨v, hv⟩ := ihz
    refine ⟨u ++ v, ?_⟩
    rw [List.map_append, List.prod_append, hu, hv]
    rfl

/-- The submonoid of positive braids on `m + 1` strands is a Garside braid system: it is
generated by the Artin generators, which satisfy the braid relations; the exponent sum is a
length function; it is left cancellative and has conditional least common right multiples. -/
theorem garsideSystem_positive : GarsideSystem (posGen m) (posLen m) (posPerm m) where
  comm i j h := Subtype.ext (BraidGroup.σ_comm (n := m + 1) (i := i) (j := j) h)
  braid i j h := Subtype.ext (BraidGroup.σ_braid (n := m + 1) (i := i) (j := j) h)
  gen := exists_prod_posGen m
  len_one := by simp [posLen]
  len_mul x y := by
    unfold posLen
    rw [Submonoid.coe_mul, BraidGroup.toAdd_exponentSum_mul,
      Int.toNat_add (exponentSum_nonneg x.2) (exponentSum_nonneg y.2)]
  len_gen i := by
    change (Multiplicative.toAdd (BraidGroup.exponentSum (m + 1)
      (BraidGroup.σ (n := m + 1) i))).toNat = 1
    rw [BraidGroup.toAdd_exponentSum_σ]
    rfl
  perm_gen i := by
    change BraidGroup.toPerm (m + 1) (BraidGroup.σ (n := m + 1) i) = _
    rw [BraidGroup.toPerm_σ]
    rfl
  cancel a b c h := mul_left_cancel h
  lcm a b c hac hbc := positiveSubmonoid_exists_lcm a b c hac hbc

/-- The Garside element of the braid group on `m + 1` strands is the fundamental element of the
Garside braid system of positive braids. -/
theorem fundamental_posGen :
    ((fundamental (posGen m) : positiveSubmonoid (m + 1)) : BraidGroup (m + 1)) =
      garside (m + 1) := by
  let s : ℕ → positiveSubmonoid (m + 1) := fun i => if h : i < m then posGen m ⟨i, h⟩ else 1
  have hs : ∀ (i : ℕ) (hi : i < m), s i = posGen m ⟨i, hi⟩ := fun i hi => dif_pos hi
  rw [← (garsideSystem_positive m).toBraidSystem.halfTwist_eq_fundamental hs, garside_eq_halfTwist]
  have h1 := map_halfTwist (positiveSubmonoid (m + 1)).subtype s m
  have h2 : (fun i => (positiveSubmonoid (m + 1)).subtype (s i)) = BraidGroup.σNat (m + 1) := by
    funext i
    by_cases hi : i < m
    · simp only [s, dif_pos hi]
      exact (BraidGroup.σNat_of_lt (n := m + 1) hi).symm
    · simp only [s, dif_neg hi]
      have h3 : BraidGroup.σNat (m + 1) i = 1 := dif_neg hi
      rw [h3]
      rfl
  rw [h2] at h1
  exact h1

end Braid
