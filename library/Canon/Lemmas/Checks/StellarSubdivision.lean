/-
Stellar subdivision as the exchange of two balls.
-/
import Canon.Lemmas.SimplicialComplex.SingularManifold
import Canon.SimplicialComplex.Stellar

/-!
# Stellar subdivision exchanges two balls

The cone on the star of a simplex is a ball with one more dimension, whose boundary consists of the
star and of a second ball.  Stellar subdivision on the simplex replaces the star by this second
ball.

## Main results

* `Checks.StellarSubdivision.isConeBoundary_iff`: the two parts of the boundary.
* `Checks.StellarSubdivision.mem_stellarSubdivision_iff`: a simplex of dimension `n` of the
  subdivision of a closed complex lies either in the complex or in the boundary of the cone, but not
  in both.
* `Checks.StellarSubdivision.mem_stellarSubdivision_iff_of_isSingularManifold`: three-manifolds.
-/

open Finset PreAbstractSimplicialComplex

namespace Checks.StellarSubdivision

variable {V : Type*} [DecidableEq V] {K : PreAbstractSimplicialComplex V} {s t : Finset V} {a : V}
  {n : ℕ}

/-- `t` lies in exactly one simplex of dimension `n + 1` of the cone with apex `a` on the star of
`s`. -/
def IsConeBoundary (K : PreAbstractSimplicialComplex V) (s : Finset V) (a : V) (n : ℕ)
    (t : Finset V) : Prop :=
  ∃! u, t ⊆ u ∧ u.card = n + 2 ∧ u.erase a ∪ s ∈ K.faces

/-- In the boundary of the cone there are the simplices of the star and the new simplices. -/
theorem isConeBoundary_iff (hn : ∀ t ∈ K.faces, t.card ≤ n + 1)
    (hb : ∀ t ∈ K.faces, t.card = n → ¬ ∃! v, v ∉ t ∧ insert v t ∈ K.faces)
    (ha : a ∉ K.vertices) (hs : s ∈ K.faces) (ht : t.card = n + 1) :
    IsConeBoundary K s a n t ↔ (t ∈ K.faces ∧ s ⊆ t) ∨
      (a ∈ t ∧ t ∈ (K.stellarSubdivisionB s a).faces) := by
  have hne : s.Nonempty := (K.isRelLowerSet_faces hs).1
  have hK {u : Finset V} (hu : u ∈ K.faces) : a ∉ u := fun h =>
    ha ((K.isRelLowerSet_faces hu).2 (singleton_subset_iff.2 h) (singleton_nonempty a))
  -- a simplex of the cone with `n + 2` vertices is the join of `a` and of a simplex at `s`
  have key {u : Finset V} (hu : u.card = n + 2) (hus : u.erase a ∪ s ∈ K.faces) :
      a ∈ u ∧ (u.erase a).card = n + 1 ∧ s ⊆ u.erase a := by
    have h := (card_le_card subset_union_left).trans (hn _ hus)
    have hau : a ∈ u := by
      by_contra hau
      rw [erase_eq_of_notMem hau] at h
      omega
    have hc : (u.erase a).card = n + 1 := by rw [card_erase_of_mem hau, hu]; rfl
    refine ⟨hau, hc, ?_⟩
    rw [← union_eq_left]
    exact (eq_of_subset_of_card_le subset_union_left (hc.symm ▸ hn _ hus)).symm
  by_cases hat : a ∈ t
  · have hr : (t.erase a).card = n := by rw [card_erase_of_mem hat, ht]; rfl
    rw [or_iff_right fun h => hK h.1 hat, and_iff_right hat]
    change _ ↔ (t ∈ K.faces ∧ _) ∨ (a ∈ t ∧ _)
    rw [or_iff_right fun h => hK h.1 hat, and_iff_right hat]
    constructor
    · rintro ⟨u, ⟨htu, hu, hus⟩, huniq⟩
      refine ⟨fun hst => ?_, (K.isRelLowerSet_faces hus).2
        (union_subset_union_left (erase_subset_erase a htu)) (hne.mono subset_union_right)⟩
      obtain ⟨-, hc, hsu⟩ := key hu hus
      rw [union_eq_left.2 hsu] at hus
      have hrK : t.erase a ∈ K.faces :=
        (K.isRelLowerSet_faces hus).2 (erase_subset_erase a htu) (hne.mono hst)
      obtain ⟨v, hv⟩ := card_eq_one.1 (show (u.erase a \ t.erase a).card = 1 by
        rw [card_sdiff_of_subset (erase_subset_erase a htu)]
        omega)
      have hv' := mem_sdiff.1 (hv.symm.subset (mem_singleton_self v))
      refine hb _ hrK hr ⟨v, ⟨hv'.2, (K.isRelLowerSet_faces hus).2
        (insert_subset hv'.1 (erase_subset_erase a htu)) (insert_nonempty _ _)⟩,
        fun w ⟨hw, hwK⟩ => ?_⟩
      have hwa : w ≠ a := by
        rintro rfl
        exact hK hwK (mem_insert_self _ _)
      have hwt : w ∉ t := fun h => hw (mem_erase.2 ⟨hwa, h⟩)
      have hwu := huniq (insert w t) ⟨subset_insert _ _, by rw [card_insert_of_notMem hwt, ht], by
        rwa [erase_insert_of_ne hwa, union_eq_left.2 (hst.trans (subset_insert _ _))]⟩
      exact mem_singleton.1 (hv.subset (mem_sdiff.2
        ⟨mem_erase.2 ⟨hwa, hwu ▸ mem_insert_self w t⟩, hw⟩))
    · rintro ⟨hst, hrs⟩
      have hc : (t.erase a ∪ s).card = n + 1 := by
        have := card_lt_card (ssubset_of_subset_of_ne subset_union_left fun h =>
          hst (h.symm ▸ subset_union_right) : t.erase a ⊂ t.erase a ∪ s)
        have := hn _ hrs
        omega
      refine ⟨insert a (t.erase a ∪ s), ⟨?_, by rw [card_insert_of_notMem (hK hrs), hc], ?_⟩,
        fun u ⟨htu, hu, hus⟩ => ?_⟩
      · exact (insert_erase hat).symm.subset.trans (insert_subset_insert a subset_union_left)
      · rwa [erase_insert (hK hrs), union_assoc, union_self]
      · obtain ⟨hau, hc', hsu⟩ := key hu hus
        rw [eq_of_subset_of_card_le (union_subset (erase_subset_erase a htu) hsu) (by omega),
          insert_erase hau]
  · rw [or_iff_left fun h => hat h.1]
    constructor
    · rintro ⟨u, ⟨htu, hu, hus⟩, -⟩
      obtain ⟨-, hc, hsu⟩ := key hu hus
      have h : t = u.erase a := eq_of_subset_of_card_le (subset_erase.2 ⟨htu, hat⟩) (by omega)
      rw [union_eq_left.2 hsu, ← h] at hus
      exact ⟨hus, h ▸ hsu⟩
    · rintro ⟨htK, hst⟩
      refine ⟨insert a t, ⟨subset_insert a t, by rw [card_insert_of_notMem hat, ht], ?_⟩,
        fun u ⟨htu, hu, hus⟩ => ?_⟩
      · rwa [erase_insert hat, union_eq_left.2 hst]
      · obtain ⟨hau, hc, -⟩ := key hu hus
        rw [eq_of_subset_of_card_le (subset_erase.2 ⟨htu, hat⟩) (by omega), insert_erase hau]

/-- The simplices of dimension `n` of a subdivision are those of the complex and those of the
boundary of the cone without the common ones, which form the star. -/
theorem mem_stellarSubdivision_iff (hn : ∀ t ∈ K.faces, t.card ≤ n + 1)
    (hb : ∀ t ∈ K.faces, t.card = n → ¬ ∃! v, v ∉ t ∧ insert v t ∈ K.faces)
    (ha : a ∉ K.vertices) (hs : s ∈ K.faces) (ht : t.card = n + 1) :
    t ∈ (K.stellarSubdivisionB s a).faces ↔ Xor (t ∈ K.faces) (IsConeBoundary K s a n t) := by
  have hK {u : Finset V} (hu : u ∈ K.faces) : a ∉ u := fun h =>
    ha ((K.isRelLowerSet_faces hu).2 (singleton_subset_iff.2 h) (singleton_nonempty a))
  rw [isConeBoundary_iff hn hb ha hs ht]
  by_cases hat : a ∈ t
  · have h : t ∉ K.faces := fun h => hK h hat
    simp [Xor, hat, h]
  · have h : t ∈ (K.stellarSubdivisionB s a).faces ↔ t ∈ K.faces ∧ ¬ s ⊆ t :=
      or_iff_left fun h => hat h.1
    simp only [Xor, h, hat, false_and, or_false]
    tauto

/-- In a singular three-manifold, on a simplex of any dimension: the tetrahedra of a subdivision are
those of the manifold outside the star and those of the second ball. -/
theorem mem_stellarSubdivision_iff_of_isSingularManifold (hK : K.IsSingularManifold)
    (ha : a ∉ K.vertices) (hs : s ∈ K.faces) (ht : t.card = 4) :
    t ∈ (K.stellarSubdivisionB s a).faces ↔ Xor (t ∈ K.faces) (IsConeBoundary K s a 3 t) := by
  refine mem_stellarSubdivision_iff hK.2.1 (fun t ht h3 ⟨v, hv, huniq⟩ => ?_) ha hs ht
  obtain ⟨x, y, hxy, h⟩ := hK.exists_two_tetrahedra ht h3
  exact hxy ((huniq x ((h x).2 (.inl rfl))).trans (huniq y ((h y).2 (.inr rfl))).symm)

end Checks.StellarSubdivision
