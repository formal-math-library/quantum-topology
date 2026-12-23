/-
The doubling and the deletion of a strand of a chord diagram, spelled out on diagrams.
-/
import Canon.Lemmas.Checks.StrandDiagrams
import Canon.Lemmas.StrandChord.Completed

/-!
# Doubling and deleting a strand of a chord diagram

The operations `double` and `delete` on the completed algebra of chord diagrams come from the
liftings of a diagram along a map of strands.  Here they are written as in the source: the double of
a diagram is the sum, over the sets of end points on the strand `i` that go to the second of the two
new strands, of the diagrams obtained in this way, and a strand without end points is removed.

## Main results

* `Checks.StrandOperations.double_ofDiagram`: the double of a diagram as a sum over sets of end
  points.
* `Checks.StrandOperations.delete_ofDiagram`: the diagram that is left when a strand without end
  points is removed.
-/

open StrandChord StrandChord.Diagram StrandChord.CompletedChordAlgebra

namespace Checks.StrandOperations

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- `move D g` is the diagram in which the end point `x` of `D` lies on the strand `g x`; the end
points that come to one strand keep the order of their heights. -/
def move (D : Diagram ι) (g : ι × ℕ → κ) : Diagram κ :=
  ofRaw (D.chords.image (Sym2.map fun x => (g x, x.2)))

/-- Moving the end points of a set of chords to strands that lie over their strands gives a set of
chords over it. -/
theorem image_mem_rawLifts [Fintype κ] (f : κ → Option ι) {T : Finset (Sym2 (ι × ℕ))}
    {g : ι × ℕ → κ} (hg : ∀ x ∈ Raw.points T, f (g x) = some x.1) :
    T.image (Sym2.map fun x => (g x, x.2)) ∈ rawLifts f T := by
  have e : (T.image (Sym2.map fun x => (g x, x.2))).image (Sym2.map (Prod.map f id)) =
      T.image (Sym2.map (Prod.map some id)) := by
    rw [Raw.image_image_map]
    refine Finset.image_congr fun c hc => Sym2.map_congr fun x hx => ?_
    exact Prod.ext (hg x (Raw.mem_points.mpr ⟨c, hc, hx⟩)) rfl
  rw [mem_rawLifts]
  refine ⟨le_antisymm Finset.card_image_le ?_, e⟩
  rw [← Finset.card_image_of_injective T map_some_id_injective, ← e]
  exact Finset.card_image_le

/-- Summing over the sets of chords over a valid set of chords amounts to summing over all ways to
choose, for every end point, a strand over its strand, in whatever way these choices are listed. -/
theorem sum_rawLifts_eq_sum {M A : Type*} [AddCommMonoid M] [Fintype κ] (f : κ → Option ι)
    {T : Finset (Sym2 (ι × ℕ))} (s : Finset A) (g : A → ι × ℕ → κ)
    (hg : ∀ a ∈ s, ∀ x ∈ Raw.points T, f (g a x) = some x.1)
    (hinj : ∀ a ∈ s, ∀ b ∈ s, (∀ x ∈ Raw.points T, g a x = g b x) → a = b)
    (hcard : (rawLifts f T).card ≤ s.card) (F : Finset (Sym2 (κ × ℕ)) → M) :
    ∑ S ∈ rawLifts f T, F S = ∑ a ∈ s, F (T.image (Sym2.map fun x => (g a x, x.2))) := by
  have hmem : Set.MapsTo (fun a => T.image (Sym2.map fun x => (g a x, x.2))) (s : Set A)
      (rawLifts f T) := fun a ha => image_mem_rawLifts f (hg a ha)
  have hinjOn : Set.InjOn (fun a => T.image (Sym2.map fun x => (g a x, x.2))) (s : Set A) := by
    intro a ha b hb hab
    refine hinj a ha b hb fun x hx => ?_
    have h : (g a x, x.2) ∈ (Raw.points T).image fun x => (g b x, x.2) := by
      rw [← Raw.points_image, ← show T.image (Sym2.map fun x => (g a x, x.2)) =
        T.image (Sym2.map fun x => (g b x, x.2)) from hab, Raw.points_image]
      exact Finset.mem_image_of_mem _ hx
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hyx
    have h3 : some y.1 = some x.1 := by
      rw [← hg b hb y hy, ← hg a ha x hx]
      exact congrArg f h1
    have hyx' : y = x := Prod.ext (Option.some_injective _ h3) h2
    rw [← hyx'] at h1 ⊢
    exact h1.symm
  exact (Finset.sum_nbij _ hmem hinjOn (Finset.surjOn_of_injOn_of_card_le _ hmem hinjOn hcard)
    fun _ _ => rfl).symm

variable {n : ℕ}

/-- When the strand `i` is doubled, the end point `x` comes to the strand `copyOf i S x`: the
strands before `i` keep their number, those behind `i` move up by one, and an end point on `i` comes
to the second of the two new strands when it lies in `S`. -/
def copyOf (i : Fin n) (S : Finset (Fin n × ℕ)) (x : Fin n × ℕ) : Fin (n + 1) :=
  if x.1 < i ∨ x.1 = i ∧ x ∉ S then x.1.castSucc else x.1.succ

/-- The strand of a moved end point is a copy of its old strand. -/
theorem predAbove_copyOf (i : Fin n) (S : Finset (Fin n × ℕ)) (x : Fin n × ℕ) :
    i.predAbove (copyOf i S x) = x.1 := by
  unfold copyOf
  split_ifs with h
  · exact Fin.predAbove_castSucc_of_le _ _ (h.elim le_of_lt fun h => h.1.le)
  · exact Fin.predAbove_succ_of_le _ _ (not_lt.mp fun h' => h (Or.inl h'))

/-- The strands over the strand `j` when the strand `i` is doubled. -/
theorem predAbove_eq_iff (i j : Fin n) (a : Fin (n + 1)) :
    i.predAbove a = j ↔ a = j.castSucc ∧ j ≤ i ∨ a = j.succ ∧ i ≤ j := by
  rcases lt_or_ge i.castSucc a with h | h
  · have h' : (i : ℕ) < a := h
    rw [Fin.predAbove_of_castSucc_lt _ _ h]
    simp only [Fin.ext_iff, Fin.le_def, Fin.val_castSucc, Fin.val_succ, Fin.val_pred]
    omega
  · have h' : (a : ℕ) ≤ i := h
    rw [Fin.predAbove_of_le_castSucc _ _ h]
    simp only [Fin.ext_iff, Fin.le_def, Fin.val_castSucc, Fin.val_succ, Fin.coe_castPred]
    omega

/-- A doubled strand has two copies, and every other strand has one. -/
theorem card_filter_predAbove (i j : Fin n) :
    (Finset.univ.filter fun a => some (i.predAbove a) = some j).card = if j = i then 2 else 1 := by
  have e : (Finset.univ.filter fun a => some (i.predAbove a) = some j) =
      (if j ≤ i then {j.castSucc} else ∅) ∪ if i ≤ j then {j.succ} else ∅ := by
    ext a
    rw [Finset.mem_filter, Option.some_inj, predAbove_eq_iff, Finset.mem_union]
    split_ifs <;> simp [*]
  rw [e]
  rcases lt_trichotomy j i with h | h | h
  · rw [if_pos h.le, if_neg h.not_ge, if_neg h.ne, Finset.union_empty, Finset.card_singleton]
  · rw [if_pos h.le, if_pos h.ge, if_pos h]
    exact Finset.card_pair Fin.castSucc_lt_succ.ne
  · rw [if_neg h.not_ge, if_pos h.le, if_neg h.ne', Finset.empty_union, Finset.card_singleton]

/-- **Doubling a strand.** The operation that doubles the strand `i` sends a diagram to the sum,
over all ways to distribute its end points on the strand `i` to the two new strands, of the diagrams
obtained in this way. -/
theorem double_ofDiagram (R : Type*) [CommRing R] (i : Fin n) (D : Diagram (Fin n)) :
    double R i (ofDiagram R D) =
      ∑ S ∈ ((Raw.points D.chords).filter fun x => x.1 = i).powerset,
        ofDiagram R (move D (copyOf i S)) := by
  unfold double
  rw [pull_ofDiagram]
  unfold lifts move
  rw [Multiset.map_map]
  refine sum_rawLifts_eq_sum _ _ (copyOf i) (fun S _ x _ => congrArg some (predAbove_copyOf i S x))
    (fun S hS S' hS' h => ?_) ?_ fun A => ofDiagram R (ofRaw A)
  · rw [Finset.mem_powerset] at hS hS'
    have key : ∀ S₁ ⊆ (Raw.points D.chords).filter fun x => x.1 = i, ∀ x ∈ Raw.points D.chords,
        (x ∈ S₁ ↔ x.1 = i ∧ copyOf i S₁ x = i.succ) := by
      intro S₁ hS₁ x _
      unfold copyOf
      constructor
      · intro hx
        have hi := (Finset.mem_filter.mp (hS₁ hx)).2
        rw [if_neg (by simp [hi, hx]), hi]
        exact ⟨rfl, rfl⟩
      · rintro ⟨hi, hx⟩
        by_contra hn
        rw [if_pos (Or.inr ⟨hi, hn⟩), hi] at hx
        exact (Fin.castSucc_lt_succ).ne hx
    ext x
    by_cases hx : x ∈ Raw.points D.chords
    · rw [key S hS x hx, key S' hS' x hx, h x hx]
    · exact ⟨fun h' => absurd (Finset.mem_filter.mp (hS h')).1 hx,
        fun h' => absurd (Finset.mem_filter.mp (hS' h')).1 hx⟩
  · rw [StrandDiagrams.card_rawLifts _ D.isValid_chords, Finset.card_powerset]
    simp_rw [card_filter_predAbove]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

/-- The map of chords induced by the inclusion of the strands other than `i` is one-to-one. -/
theorem map_succAbove_injective (i : Fin (n + 1)) :
    Function.Injective (Sym2.map (Prod.map i.succAbove (id : ℕ → ℕ))) :=
  Sym2.map.injective (Fin.succAbove_right_injective.prodMap Function.injective_id)

/-- A diagram without end points on the strand `i` comes from a diagram on the other strands. -/
theorem exists_image_succAbove (i : Fin (n + 1)) {D : Diagram (Fin (n + 1))}
    (h : ∀ x ∈ Raw.points D.chords, x.1 ≠ i) :
    ∃ E : Diagram (Fin n), E.chords.image (Sym2.map (Prod.map i.succAbove id)) = D.chords := by
  have hinj := map_succAbove_injective i
  have hr : ∀ c ∈ D.chords, ∃ d, Sym2.map (Prod.map i.succAbove id) d = c := by
    intro c hc
    induction c using Sym2.ind with
    | _ u v =>
      obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq
        (h u (Raw.mem_points.mpr ⟨_, hc, Sym2.mem_mk_left u v⟩))
      obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq
        (h v (Raw.mem_points.mpr ⟨_, hc, Sym2.mem_mk_right u v⟩))
      exact ⟨s((a, u.2), (b, v.2)), by rw [Sym2.map_mk, Prod.map, Prod.map, ha, hb]; rfl⟩
  have hmem : ∀ {d}, d ∈ D.chords.preimage _ hinj.injOn ↔
      Sym2.map (Prod.map i.succAbove id) d ∈ D.chords := Finset.mem_preimage
  refine ⟨⟨D.chords.preimage _ hinj.injOn, ?_, ?_, ?_⟩, ?_⟩
  · intro c hc hd
    refine D.not_isDiag _ (hmem.mp hc) ?_
    induction c using Sym2.ind with
    | _ u v =>
      rw [Sym2.mk_isDiag_iff] at hd
      rw [hd, Sym2.map_mk, Sym2.mk_isDiag_iff]
  · intro c hc c' hc' hne
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact Finset.disjoint_left.mp
      (D.disjoint _ (hmem.mp hc) _ (hmem.mp hc') fun e => hne (hinj e))
      (Sym2.mem_toFinset.mpr (Sym2.mem_map.mpr ⟨x, Sym2.mem_toFinset.mp hx, rfl⟩))
      (Sym2.mem_toFinset.mpr (Sym2.mem_map.mpr ⟨x, Sym2.mem_toFinset.mp hx', rfl⟩))
  · intro c hc x hx k hk
    obtain ⟨c', hc', hk'⟩ := D.lower _ (hmem.mp hc) (Prod.map i.succAbove id x)
      (Sym2.mem_toFinset.mpr (Sym2.mem_map.mpr ⟨x, Sym2.mem_toFinset.mp hx, rfl⟩)) k hk
    obtain ⟨d, rfl⟩ := hr c' hc'
    obtain ⟨y, hy, hyk⟩ := Sym2.mem_map.mp hk'
    refine ⟨d, hmem.mpr hc', ?_⟩
    rwa [show (x.1, k) = y from Prod.ext
      (Fin.succAbove_right_injective (congrArg Prod.fst hyk)).symm (congrArg Prod.snd hyk).symm]
  · ext c
    rw [Finset.mem_image]
    refine ⟨fun ⟨d, hd, e⟩ => e ▸ hmem.mp hd, fun hc => ?_⟩
    obtain ⟨d, rfl⟩ := hr c hc
    exact ⟨d, hmem.mpr hc, rfl⟩

/-- **Deleting a strand.** The operation that deletes the strand `i` sends a diagram with an end
point on this strand to `0`; from any other diagram it removes the strand. -/
theorem delete_ofDiagram (R : Type*) [CommRing R] (i : Fin (n + 1)) (D : Diagram (Fin (n + 1))) :
    (∃ x ∈ Raw.points D.chords, x.1 = i) ∧ delete R i (ofDiagram R D) = 0 ∨
      ∃ E : Diagram (Fin n), E.chords.image (Sym2.map (Prod.map i.succAbove id)) = D.chords ∧
        delete R i (ofDiagram R D) = ofDiagram R E := by
  by_cases h : ∃ x ∈ Raw.points D.chords, x.1 = i
  · refine Or.inl ⟨h, delete_ofDiagram_of_count_ne_zero R i ?_⟩
    obtain ⟨x, hx, hi⟩ := h
    exact (Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hi⟩⟩).ne'
  · obtain ⟨E, hE⟩ := exists_image_succAbove i (D := D) fun x hx hi => h ⟨x, hx, hi⟩
    refine Or.inr ⟨E, hE, ?_⟩
    have e : rawLifts (fun a => some (i.succAbove a)) D.chords = {E.chords} := by
      have hinj : Function.Injective
          (Sym2.map (Prod.map (fun a => some (i.succAbove a)) (id : ℕ → ℕ))) :=
        Sym2.map.injective (((Option.some_injective _).comp
          Fin.succAbove_right_injective).prodMap Function.injective_id)
      have hD : D.chords.image (Sym2.map (Prod.map some id)) =
          E.chords.image (Sym2.map (Prod.map (fun a => some (i.succAbove a)) id)) := by
        rw [← hE, Raw.image_image_map]
        rfl
      ext S
      rw [mem_rawLifts, hD, Finset.mem_singleton, Finset.image_inj hinj]
      refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      rw [h, ← hE, Finset.card_image_of_injective _ (map_succAbove_injective i)]
    unfold delete
    rw [pull_ofDiagram]
    unfold lifts
    rw [e]
    simp [ofRaw_chords]

end Checks.StrandOperations
