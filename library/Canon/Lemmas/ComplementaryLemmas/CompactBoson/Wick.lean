import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

/-!
# Sums over pairings

For a symmetric kernel `G` and a one-body term `P`, the sum over all ways to pair off some of the
elements of a finite set, of the product of `G` over the pairs and of `P` over the elements left.
-/

noncomputable section

namespace ComplementaryLemmas.CompactBoson

variable {ι R : Type*} [DecidableEq ι] [CommRing R]

/-- The sum over pairings of the elements of a finite set, one element being taken out at a time. -/
def wick (G : ι → ι → R) (P : ι → R) (X : Finset ι) : R :=
  if h : X.Nonempty then
    P h.choose * wick G P (X.erase h.choose) +
      ∑ a ∈ X.erase h.choose, G h.choose a * wick G P ((X.erase h.choose).erase a)
  else 1
termination_by X.card
decreasing_by
  · exact Finset.card_erase_lt_of_mem h.choose_spec
  · exact (Finset.card_le_card (Finset.erase_subset _ _)).trans_lt
      (Finset.card_erase_lt_of_mem h.choose_spec)

variable {G : ι → ι → R} {P : ι → R} {X : Finset ι} {z : ι}

@[simp]
theorem wick_empty : wick G P ∅ = 1 := by
  rw [wick, dif_neg Finset.not_nonempty_empty]

/-- The order of two sums over different elements of a set may be exchanged. -/
theorem sum_erase_comm (Y : Finset ι) (f : ι → ι → R) :
    ∑ a ∈ Y, ∑ b ∈ Y.erase a, f a b = ∑ b ∈ Y, ∑ a ∈ Y.erase b, f a b :=
  Finset.sum_comm' fun a b => by
    simp only [Finset.mem_erase]
    exact ⟨fun h => ⟨⟨h.2.1.symm, h.1⟩, h.2.2⟩, fun h => ⟨h.1.2, h.1.1.symm, h.2⟩⟩

/-- Any element may be taken out first. -/
theorem wick_eq (hG : ∀ a b, G a b = G b a) (hz : z ∈ X) :
    wick G P X = P z * wick G P (X.erase z) +
      ∑ a ∈ X.erase z, G z a * wick G P ((X.erase z).erase a) := by
  induction X using Finset.strongInduction generalizing z with
  | H X ih =>
    have hX : X.Nonempty := ⟨z, hz⟩
    have h := wick.eq_def G P X
    rw [dif_pos hX] at h
    obtain ⟨m, hm, hm'⟩ : ∃ m ∈ X, hX.choose = m := ⟨_, hX.choose_spec, rfl⟩
    rw [hm'] at h
    rcases eq_or_ne m z with rfl | hmz
    · exact h
    have hzm : z ∈ X.erase m := Finset.mem_erase.2 ⟨hmz.symm, hz⟩
    have hmz' : m ∈ X.erase z := Finset.mem_erase.2 ⟨hmz, hm⟩
    have h1 : ∀ {u v}, u ∈ X → v ∈ X.erase u → ∀ a ∈ (X.erase u).erase v,
        wick G P ((X.erase u).erase a) = P v * wick G P (((X.erase u).erase v).erase a) +
          ∑ b ∈ ((X.erase u).erase v).erase a,
            G v b * wick G P ((((X.erase u).erase v).erase a).erase b) := fun {u v} hu hv a ha => by
      rw [ih _ ((Finset.erase_subset a _).trans_ssubset (Finset.erase_ssubset hu))
        (Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase ha).symm, hv⟩),
        Finset.erase_right_comm (a := a)]
    rw [h, ← Finset.add_sum_erase _ _ hzm, ← Finset.add_sum_erase _ _ hmz',
      ih _ (Finset.erase_ssubset hm) hzm, ih _ (Finset.erase_ssubset hz) hmz',
      Finset.sum_congr rfl fun a ha => congrArg (G m a * ·) (h1 hm hzm a ha),
      Finset.sum_congr rfl fun a ha => congrArg (G z a * ·) (h1 hz hmz' a ha),
      Finset.erase_right_comm (a := m) (b := z), hG z m]
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    have h2 : ∀ (Y : Finset ι) (u v : ι), ∑ i ∈ Y, P u * (G v i * wick G P (Y.erase i)) =
        ∑ i ∈ Y, G v i * (P u * wick G P (Y.erase i)) := fun Y u v =>
      Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
    have h3 : ∀ Y : Finset ι,
        ∑ a ∈ Y, ∑ b ∈ Y.erase a, G m a * (G z b * wick G P ((Y.erase a).erase b)) =
          ∑ a ∈ Y, ∑ b ∈ Y.erase a, G z a * (G m b * wick G P ((Y.erase a).erase b)) := fun Y => by
      rw [sum_erase_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.erase_right_comm, mul_left_comm]
    rw [h2, h2, h3]
    ring

/-- **The recursion for a new element**, which is left alone or paired with one of the others. -/
theorem wick_insert (hG : ∀ a b, G a b = G b a) (hz : z ∉ X) :
    wick G P (insert z X) = P z * wick G P X + ∑ a ∈ X, G z a * wick G P (X.erase a) := by
  rw [wick_eq hG (Finset.mem_insert_self z X), Finset.erase_insert hz]

/-- Factors belonging to the elements come out. -/
theorem wick_of_eq_mul {κ : Type*} [DecidableEq κ] {G' : κ → κ → R} {P' : κ → R} {f : ι → κ}
    {c : ι → R} (hG : ∀ a b, G a b = G b a) (hG' : ∀ a b, G' a b = G' b a) (hf : Set.InjOn f X)
    (h1 : ∀ a ∈ X, P' (f a) = c a * P a)
    (h2 : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → G' (f a) (f b) = c a * c b * G a b) :
    wick G' P' (X.image f) = (∏ a ∈ X, c a) * wick G P X := by
  induction X using Finset.strongInduction with
  | H X ih =>
    rcases X.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
    · simp
    obtain ⟨Y, hzY, rfl⟩ : ∃ Y, z ∉ Y ∧ insert z Y = X :=
      ⟨X.erase z, Finset.notMem_erase z X, Finset.insert_erase hz⟩
    have h3 : ∀ Z ⊆ Y, wick G' P' (Z.image f) = (∏ a ∈ Z, c a) * wick G P Z := fun Z hZ =>
      ih Z (hZ.trans_ssubset (Finset.ssubset_insert hzY))
        (hf.mono (Finset.coe_subset.2 (hZ.trans (Finset.subset_insert z Y))))
        (fun a ha => h1 a (Finset.mem_insert_of_mem (hZ ha)))
        fun a ha b hb =>
          h2 a (Finset.mem_insert_of_mem (hZ ha)) b (Finset.mem_insert_of_mem (hZ hb))
    have h4 : f z ∉ Y.image f := fun h => by
      obtain ⟨a, ha, haz⟩ := Finset.mem_image.1 h
      exact hzY (hf (Finset.mem_coe.2 (Finset.mem_insert_of_mem ha)) (Finset.mem_coe.2 hz) haz ▸ ha)
    have h5 : Set.InjOn f Y := hf.mono (Finset.coe_subset.2 (Finset.subset_insert z Y))
    have h6 : ∀ a ∈ Y, G' (f z) (f a) * wick G' P' ((Y.image f).erase (f a)) =
        (∏ a ∈ insert z Y, c a) * (G z a * wick G P (Y.erase a)) := fun a ha => by
      rw [Finset.erase_eq, ← Finset.image_singleton f a,
        ← Finset.image_sdiff_of_injOn h5 (Finset.singleton_subset_iff.2 ha), ← Finset.erase_eq,
        h3 _ (Finset.erase_subset a Y), h2 z hz a (Finset.mem_insert_of_mem ha)
          fun h => hzY (h ▸ ha), Finset.prod_insert hzY, ← Finset.mul_prod_erase Y c ha]
      ring
    rw [Finset.image_insert, wick_insert hG' h4, wick_insert hG hzY, h1 z hz, h3 Y subset_rfl,
      Finset.sum_image h5, Finset.sum_congr rfl h6, ← Finset.mul_sum, Finset.prod_insert hzY]
    ring

end ComplementaryLemmas.CompactBoson
