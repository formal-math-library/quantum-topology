/-
Making chords isolated is a connected sum with isolated chords.
-/
import Canon.Lemmas.ChordDiagram.Deframing
import Canon.Lemmas.ChordDiagram.CoproductLaws

/-!
# Isolated chords on several circles

A chord with both feet on the circle `c` that is made isolated is a factor `Θ` of the connected
sum along the circle `c`.

## Main results

* `ChordDiagram.Space.connectedSum_theta_ofWords`: the connected sum with `Θ` puts an isolated
  chord anywhere on the circle.
* `ChordDiagram.Space.ofWords_isolate_union`: making the chords of a set of self chords of the
  circle `c` isolated is the connected sum with a power of `Θ` after taking these chords away.
-/

noncomputable section

namespace ChordDiagram

variable {k : ℕ} (R : Type*) [CommRing R]

/-- The connected sum with the diagram with one chord puts an isolated chord, named by a new
letter, at any place of the circle. -/
theorem Space.connectedSum_theta_ofWords {w : Fin k → List ℕ} {a : ℕ} (ha : a ∉ flat w)
    (hw : IsCode w) (c : Fin k) (P Q : List ℕ) (hc : w c = P ++ Q) :
    Space.connectedSum c (Space.of R (OnCircles.mk ![[0, 0]] (by decide))) (Space.ofWords R w)
      = Space.ofWords R (Function.update w c (P ++ a :: a :: Q)) := by
  rw [Space.ofWords_of_isCode R hw, Space.connectedSum_of_mk]
  have hswap := Space.ofWords_update_swap R w c [] P [a, a] Q (by simp)
  rw [show Function.update w c (P ++ a :: a :: Q)
      = Function.update w c ([] ++ P ++ [a, a] ++ Q) from by simp, hswap]
  set g : ℕ → ℕ := fun x => if x = a then 1 else 2 * x with hg
  have hinj : Function.Injective g := by
    intro x y h
    simp only [hg] at h
    split_ifs at h with hx hy <;> omega
  rw [← Space.ofWords_map R (Function.update w c ([] ++ [a, a] ++ P ++ Q)) g
    fun x _ y _ h => hinj h]
  congr 1
  funext d
  by_cases hd : d = c
  · subst hd
    rw [sumWords_self, Function.update_self, List.append_assoc, ← hc]
    simp only [hg, Matrix.cons_val_zero, List.nil_append, List.cons_append, List.map_cons,
      List.map_nil, if_true, Nat.mul_zero, Nat.zero_add]
    congr 2
    exact List.map_congr_left fun x hx =>
      (if_neg fun h : x = a => ha (mem_flat.mpr ⟨d, h ▸ hx⟩)).symm
  · rw [sumWords_of_ne _ _ _ hd, Function.update_of_ne hd]
    exact List.map_congr_left fun x hx =>
      (if_neg fun h : x = a => ha (mem_flat.mpr ⟨d, h ▸ hx⟩)).symm

/-- Keeping the letters other than `a` in a word without `a` changes nothing. -/
theorem filter_ne_of_notMem {l : List ℕ} {a : ℕ} (h : a ∉ l) : l.filter (· ≠ a) = l :=
  List.filter_eq_self.mpr fun x hx => by simpa using fun hxa : x = a => h (hxa ▸ hx)

/-- Making one more self chord of the circle `c` isolated: the connected sum along `c` of the
diagram with one chord and the class obtained when the chord is taken away. -/
theorem Space.ofWords_isolate_insert_self {w : Fin k → List ℕ} (hw : IsCode w) {c : Fin k}
    {a : ℕ} (ha : (w c).count a = 2) {S : Finset ℕ} (hS : S ⊆ selfLetters w) :
    Space.ofWords R (isolate w (insert a S))
      = Space.connectedSum c (Space.of R (OnCircles.mk ![[0, 0]] (by decide)))
          (Space.ofWords R (isolate (fun d => (w d).filter (· ≠ a)) (S.erase a))) := by
  obtain ⟨l₁, l₂, l₃, hl, h₁, h₂, h₃⟩ := exists_eq_append_cons_append_cons ha
  have h23 : a ∉ l₂ ++ l₃ := fun h => (List.mem_append.mp h).elim h₂ h₃
  have hle : ∀ b, (flat w).count b ≤ 2 := hw.count_flat_le
  have hother : ∀ d, d ≠ c → a ∉ w d := by
    intro d hd hmem
    have h1 := hle a
    rw [count_flat] at h1
    have h2 : ∑ e ∈ ({d, c} : Finset (Fin k)), (w e).count a ≤ ∑ e, (w e).count a :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    rw [Finset.sum_pair hd, ha] at h2
    have := List.count_pos_iff.mpr hmem
    omega
  set v : Fin k → List ℕ := fun d => (w d).filter (· ≠ a) with hv
  have hvc : v c = l₁ ++ (l₂ ++ l₃) := by
    simp only [hv]
    rw [hl, List.filter_append, List.filter_cons, if_neg (by simp), List.filter_append,
      List.filter_cons, if_neg (by simp), filter_ne_of_notMem h₁, filter_ne_of_notMem h₂,
      filter_ne_of_notMem h₃]
  have hvo : ∀ d, d ≠ c → v d = w d := fun d hd => filter_ne_of_notMem (hother d hd)
  have hva : ∀ d, a ∉ v d := fun d h => by simpa [hv] using List.of_mem_filter h
  have hsub : S.erase a ⊆ selfLetters v := by
    intro b hb
    obtain ⟨hba, hbS⟩ := Finset.mem_erase.mp hb
    obtain ⟨d, hd⟩ := mem_selfLetters.mp (hS hbS)
    refine mem_selfLetters.mpr ⟨d, ?_⟩
    simp only [hv]
    rw [List.count_filter (by simpa using hba), hd]
  have hcode : IsCode (isolate v (S.erase a)) := (hw.filterWords _).isolate hsub
  have hna : a ∉ flat (isolate v (S.erase a)) := fun h => by
    obtain ⟨d, hd⟩ := mem_flat.mp h
    rw [isolate_apply] at hd
    exact hva d (mem_isolateAux.mp hd).1
  have hiff : ∀ {x : ℕ}, x ≠ a → (x ∈ insert a S ↔ x ∈ S.erase a) := fun {x} hx => by
    rw [Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => ⟨hx, h.resolve_left hx⟩, fun h => Or.inr h.2⟩
  have hcong : ∀ (seen seen' : Finset ℕ) (l : List ℕ), a ∉ l →
      (∀ x ∈ l, x ∈ seen ↔ x ∈ seen') →
      isolateAux (insert a S) seen l = isolateAux (S.erase a) seen' l :=
    fun seen seen' l hl hs => isolateAux_congr (fun x hx => hiff fun h => hl (h ▸ hx))
      fun x hx _ => hs x hx
  have hsplit : isolate v (S.erase a) c
      = isolateAux (S.erase a) ∅ l₁ ++ isolateAux (S.erase a) (∅ ∪ l₁.toFinset) (l₂ ++ l₃) := by
    rw [isolate_apply, hvc, isolateAux_append]
  rw [Space.connectedSum_theta_ofWords R hna hcode c _ _ hsplit]
  congr 1
  funext d
  by_cases hd : d = c
  · subst hd
    rw [Function.update_self, isolate_apply, hl,
      isolateAux_append_cons_of_notMem (Finset.mem_insert_self a S) _ _
        (Finset.notMem_empty _) h₁,
      isolateAux_append_cons_of_mem (Finset.mem_insert_self a S) _ _
        (Or.inl (Finset.mem_insert_self _ _)),
      hcong ∅ ∅ l₁ h₁ fun _ _ => Iff.rfl,
      hcong _ (∅ ∪ l₁.toFinset) _ h23 fun x hx => by
        rw [Finset.mem_insert]
        exact or_iff_right fun h : x = a => h23 (h ▸ hx)]
  · rw [Function.update_of_ne hd, isolate_apply, isolate_apply, hvo d hd]
    exact hcong ∅ ∅ _ (hother d hd) fun _ _ => Iff.rfl

/-- Making isolated the chords of a set `J` of self chords of the circle `c` together with those
of a set `S` of other self chords: the connected sum along `c` of `Θ ^ |J|` and the class with
the chords of `J` taken away and those of `S` made isolated. -/
theorem Space.ofWords_isolate_union {w : Fin k → List ℕ} (hw : IsCode w) {c : Fin k}
    {J S : Finset ℕ} (hJ : ∀ a ∈ J, (w c).count a = 2) (hS : S ⊆ selfLetters w)
    (hd : Disjoint J S) :
    Space.ofWords R (isolate w (J ∪ S))
      = Space.connectedSum c (Space.of R (OnCircles.mk ![[0, 0]] (by decide)) ^ J.card)
          (Space.ofWords R (isolate (fun d => (w d).filter (· ∉ J)) S)) := by
  induction J using Finset.induction_on generalizing w with
  | empty =>
    rw [Finset.card_empty, pow_zero, Space.one_eq_of, Space.connectedSum_of_empty,
      Finset.empty_union]
    congr 2
    funext d
    exact (List.filter_eq_self.mpr fun x _ => by simp).symm
  | insert a J haJ ih =>
    rw [Finset.disjoint_insert_left] at hd
    have ha := hJ a (Finset.mem_insert_self a J)
    have hJS : J ∪ S ⊆ selfLetters w := Finset.union_subset
      (fun b hb => mem_selfLetters.mpr ⟨c, hJ b (Finset.mem_insert_of_mem hb)⟩) hS
    have haJS : a ∉ J ∪ S := fun h => (Finset.mem_union.mp h).elim haJ hd.1
    rw [Finset.insert_union, Space.ofWords_isolate_insert_self R hw ha hJS,
      Finset.erase_eq_of_notMem haJS, ih (hw.filterWords _) ?_ ?_ hd.2,
      Finset.card_insert_of_notMem haJ, pow_succ', Space.mul_eq_connectedSum,
      Space.connectedSum_assoc]
    · congr 4
      funext d
      rw [List.filter_filter]
      exact List.filter_congr fun x _ => by
        simp [not_or, Bool.and_comm]
    · intro b hb
      rw [List.count_filter (by simpa using fun h : b = a => haJ (h ▸ hb))]
      exact hJ b (Finset.mem_insert_of_mem hb)
    · intro b hb
      obtain ⟨d, hd'⟩ := mem_selfLetters.mp (hS hb)
      refine mem_selfLetters.mpr ⟨d, ?_⟩
      rw [List.count_filter (by simpa using fun h : b = a => hd.1 (h ▸ hb)), hd']

end ChordDiagram

end
