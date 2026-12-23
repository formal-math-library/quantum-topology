/-
The two sides of a disc through an interior vertex.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.StarLink
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Rim

/-!
# The two sides of a disc through an interior vertex

Triangles around an interior vertex which close up there, two at each of their edges, cut the
tetrahedra at the vertex in at most two classes joined through the other triangles: the classes
with an odd number of tetrahedra at one of these triangles have one at each of them.

## Main results

* `Canon.TriangleSurface.IsInteriorStar.exists_two_classes`
-/

namespace Canon.TriangleSurface

open Finset

variable {α : Type*} [LinearOrder α] {R T : Finset (Finset α)} {a : α}

/-- Two tetrahedra share a triangle at the vertex outside the given ones. -/
def OffAdj (R T : Finset (Finset α)) (a : α) (q q' : Finset α) : Prop :=
  q ∈ R ∧ q' ∈ R ∧ ∃ t, t.card = 3 ∧ a ∈ t ∧ t ∉ T ∧ t ⊆ q ∧ t ⊆ q'

/-- A closed fan of triangles at an interior vertex has at most two sides. -/
theorem IsInteriorStar.exists_two_classes (h : IsInteriorStar R a) (hne : T.Nonempty)
    (hT : ∀ t ∈ T, t.card = 3 ∧ a ∈ t ∧ ∃ q ∈ R, t ⊆ q)
    (hdeg : ∀ e : Finset α, e.card = 2 → a ∈ e → (∃ t ∈ T, e ⊆ t) → (T.filter (e ⊆ ·)).card = 2)
    (hconn : ∀ t ∈ T, ∀ t' ∈ T, Relation.ReflTransGen (fun p p' => p ∈ T ∧ p' ∈ T ∧
      ∃ e : Finset α, e.card = 2 ∧ a ∈ e ∧ e ⊆ p ∧ e ⊆ p') t t') :
    ∃ q₁ ∈ R, ∃ q₂ ∈ R, ∀ q ∈ R, Relation.ReflTransGen (OffAdj R T a) q q₁ ∨
      Relation.ReflTransGen (OffAdj R T a) q q₂ := by
  classical
  obtain ⟨t₀, ht₀⟩ := hne
  obtain ⟨ht₀3, hat₀, hq₀⟩ := hT t₀ ht₀
  have h2 := h.degree_eq t₀ ht₀3 hat₀ hq₀
  rw [degree] at h2
  obtain ⟨q₁, q₂, -, hpair⟩ := card_eq_two.1 h2
  have hq₁ : q₁ ∈ R.filter (t₀ ⊆ ·) := hpair ▸ by simp
  have hq₂ : q₂ ∈ R.filter (t₀ ⊆ ·) := hpair ▸ by simp
  refine ⟨q₁, (mem_filter.1 hq₁).1, q₂, (mem_filter.1 hq₂).1, fun q hq => ?_⟩
  set X := R.filter fun p => Relation.ReflTransGen (OffAdj R T a) q p
  set f : Finset α → ℕ := fun t => (X.filter (t ⊆ ·)).card
  have hqX : q ∈ X := mem_filter.2 ⟨hq, .refl⟩
  -- at another triangle the class has both tetrahedra or none
  have hoff : ∀ t : Finset α, t.card = 3 → a ∈ t → t ∉ T → ∀ p ∈ X, t ⊆ p →
      ∀ p' ∈ R, t ⊆ p' → p' ∈ X := fun t ht hat htT p hp htp p' hp' htp' =>
    mem_filter.2 ⟨hp', (mem_filter.1 hp).2.tail
      ⟨(mem_filter.1 hp).1, hp', t, ht, hat, htT, htp, htp'⟩⟩
  have heven : ∀ t : Finset α, t.card = 3 → a ∈ t → t ∉ T → 2 ∣ f t := fun t ht hat htT => by
    by_cases hemp : X.filter (t ⊆ ·) = ∅
    · simp [f, hemp]
    obtain ⟨p, hp⟩ := nonempty_of_ne_empty hemp
    obtain ⟨hpX, htp⟩ := mem_filter.1 hp
    have heq : X.filter (t ⊆ ·) = R.filter (t ⊆ ·) := by
      ext p'
      simp only [mem_filter]
      exact ⟨fun h' => ⟨(mem_filter.1 h'.1).1, h'.2⟩,
        fun h' => ⟨hoff t ht hat htT p hpX htp p' h'.1 h'.2, h'.2⟩⟩
    simp only [f, heq]
    have := h.degree_eq t ht hat ⟨p, (mem_filter.1 hpX).1, htp⟩
    rw [degree] at this
    omega
  -- the parity is the same across an edge
  have hedge : ∀ e : Finset α, e.card = 2 → a ∈ e → ∀ p ∈ T, e ⊆ p → ∀ p' ∈ T, e ⊆ p' →
      f p % 2 = f p' % 2 := fun e he hae p hp hep p' hp' hep' => by
    rcases eq_or_ne p p' with rfl | hpp'
    · rfl
    have hTe : ({p, p'} : Finset (Finset α)) = T.filter (e ⊆ ·) :=
      eq_of_subset_of_card_le (by simp [insert_subset_iff, hp, hp', hep, hep'])
        (by rw [hdeg e he hae ⟨p, hp, hep⟩, card_pair hpp'])
    set U := ((R.biUnion (·.powersetCard 3)).filter (e ⊆ ·))
    have hmem : ∀ t ∈ T, e ⊆ t → t ∈ U := fun t ht het => by
      obtain ⟨ht3, -, r, hr, htr⟩ := hT t ht
      exact mem_filter.2 ⟨mem_biUnion.2 ⟨r, hr, mem_powersetCard.2 ⟨htr, ht3⟩⟩, het⟩
    have hsum := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (fun (t r : Finset α) => t ⊆ r) (s := U) (t := X)
    have hbelow : 2 ∣ ∑ r ∈ X, (bipartiteBelow (fun (t r : Finset α) => t ⊆ r) U r).card := by
      refine dvd_sum fun r hr => ?_
      by_cases her : e ⊆ r
      · have hr' := (mem_filter.1 hr).1
        rw [show bipartiteBelow (fun (t r : Finset α) => t ⊆ r) U r =
          (r.powersetCard 3).filter (e ⊆ ·) from by
            ext t
            simp only [mem_bipartiteBelow, U, mem_filter, mem_biUnion, mem_powersetCard]
            exact ⟨fun ⟨⟨⟨_, _, _, h3⟩, het⟩, htr⟩ => ⟨⟨htr, h3⟩, het⟩,
              fun ⟨⟨htr, h3⟩, het⟩ => ⟨⟨⟨r, hr', htr, h3⟩, het⟩, htr⟩⟩,
          card_triangles_at (h.card_eq r hr') he her]
      · rw [show bipartiteBelow (fun (t r : Finset α) => t ⊆ r) U r = ∅ from
          filter_eq_empty_iff.2 fun t ht htr => her ((mem_filter.1 ht).2.trans htr)]
        simp
    rw [← hsum, ← sum_sdiff (show ({p, p'} : Finset (Finset α)) ⊆ U by
      simp [insert_subset_iff, hmem p hp hep, hmem p' hp' hep']), sum_pair hpp'] at hbelow
    have hrest : 2 ∣ ∑ t ∈ U \ {p, p'},
        (bipartiteAbove (fun (t r : Finset α) => t ⊆ r) X t).card := by
      refine dvd_sum fun t ht => ?_
      obtain ⟨htU, htn⟩ := mem_sdiff.1 ht
      obtain ⟨htb, het⟩ := mem_filter.1 htU
      obtain ⟨r, -, htr⟩ := mem_biUnion.1 htb
      refine heven t (mem_powersetCard.1 htr).2 (het hae) fun htT => htn ?_
      rw [hTe]
      exact mem_filter.2 ⟨htT, het⟩
    change 2 ∣ _ + (f p + f p') at hbelow
    omega
  have hpar : ∀ t ∈ T, f t % 2 = f t₀ % 2 := fun t ht => by
    have := hconn t₀ ht₀ t ht
    clear ht
    induction this with
    | refl => rfl
    | tail _ h' ih =>
      obtain ⟨hp, hp', e, he, hae, hep, hep'⟩ := h'
      rw [← ih, hedge e he hae _ hp hep _ hp' hep']
  suffices q₁ ∈ X ∨ q₂ ∈ X by
    rcases this with h' | h'
    · exact .inl (mem_filter.1 h').2
    · exact .inr (mem_filter.1 h').2
  by_cases hodd : f t₀ % 2 = 1
  · obtain ⟨p, hp⟩ := card_pos.1 (show 0 < (X.filter (t₀ ⊆ ·)).card by
      change 0 < f t₀
      omega)
    obtain ⟨hpX, htp⟩ := mem_filter.1 hp
    have : p ∈ ({q₁, q₂} : Finset (Finset α)) := hpair ▸ mem_filter.2 ⟨(mem_filter.1 hpX).1, htp⟩
    rw [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl
    exacts [.inl hpX, .inr hpX]
  -- an even class contains all tetrahedra
  refine .inl ?_
  have hclosed : ∀ t : Finset α, t.card = 3 → a ∈ t → ∀ p ∈ X, t ⊆ p →
      ∀ p' ∈ R, t ⊆ p' → p' ∈ X := fun t ht hat p hp htp p' hp' htp' => by
    by_cases htT : t ∈ T
    · have heq : X.filter (t ⊆ ·) = R.filter (t ⊆ ·) := by
        refine eq_of_subset_of_card_le (filter_subset_filter _ (filter_subset _ _)) ?_
        have := h.degree_eq t ht hat ⟨p, (mem_filter.1 hp).1, htp⟩
        rw [degree] at this
        have hpos : 0 < f t := card_pos.2 ⟨p, mem_filter.2 ⟨hp, htp⟩⟩
        have := hpar t htT
        change _ ≤ f t
        omega
      exact (mem_filter.1 (heq.symm ▸ mem_filter.2 ⟨hp', htp'⟩)).1
    · exact hoff t ht hat htT p hp htp p' hp' htp'
  have := h.star_connected {a} (mem_singleton_self a) (by simp) q hq
    (singleton_subset_iff.2 (h.mem q hq)) q₁ (mem_filter.1 hq₁).1
    (singleton_subset_iff.2 (h.mem q₁ (mem_filter.1 hq₁).1))
  clear hq₁ hpair
  induction this with
  | refl => exact hqX
  | tail _ h' ih =>
    obtain ⟨-, hp', t, ht, hat, htp, htp'⟩ := h'
    exact hclosed t ht (singleton_subset_iff.1 hat) _ ih htp _ hp' htp'

end Canon.TriangleSurface
