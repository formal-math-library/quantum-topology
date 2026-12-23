import Canon.Jacobi.TangleSpace

/-!
# The universal property of the spaces of Jacobi diagrams on a skeleton

A linear map out of `Jacobi.TangleSpace k κ` is given by a function on diagrams that respects the
identification of diagrams and the AS, IHX, STU and link relations. For the link relations it is
enough to take the chosen leg among the legs of the colour over which the sum is taken: a leg of
another colour can be moved to that colour without changing the relation.
-/

noncomputable section

namespace Jacobi

namespace TangleSpace

open Finsupp

variable {k : Type*} [CommRing k] {S : Type} {κ : S → SiteKind}

/-- Moving a leg to another site does not change the diagrams obtained by attaching it at other
legs: the link relator of a leg `ℓ` of `D` and a site `s` is the link relator, for the same site,
of a leg of `s` in the diagram in which `ℓ` has been moved to `s`. -/
theorem exists_link_eq (D : TangleDiagram S) (s : S) (ℓ : D.L) :
    ∃ (D' : TangleDiagram S) (ℓ' : D'.L), ℓ' ∈ D'.legs s ∧
      (∑ v : {v : D'.L // v ≠ ℓ'},
          if v.1 ∈ D'.legs s then single (D'.fuse v.1 ℓ' v.2) (1 : k) else 0) =
        ∑ v : {v : D.L // v ≠ ℓ},
          if v.1 ∈ D.legs s then single (D.fuse v.1 ℓ v.2) (1 : k) else 0 := by
  classical
  have hnd : ∀ t, ℓ ∉ (D.legs t).erase ℓ := fun t => (D.legs_nodup t).not_mem_erase
  have key : ∀ (r : S) (a : D.L), a ∈ (if r = s then [ℓ] else []) ++ (D.legs r).erase ℓ →
      (a = ℓ ∧ r = s) ∨ (a ≠ ℓ ∧ a ∈ D.legs r) := by
    intro r a hr
    rcases List.mem_append.mp hr with h | h
    · by_cases hrs : r = s
      · simp only [hrs, if_true, List.mem_singleton] at h
        exact Or.inl ⟨h, hrs⟩
      · simp [hrs] at h
    · refine Or.inr ⟨?_, List.mem_of_mem_erase h⟩
      rintro rfl
      exact hnd r h
  have herase : ∀ l : List D.L,
      (l.erase ℓ).filterMap
          (fun l => if h : l ≠ ℓ then some (⟨l, h⟩ : {l : D.L // l ≠ ℓ}) else none)
        = l.filterMap fun l => if h : l ≠ ℓ then some (⟨l, h⟩ : {l : D.L // l ≠ ℓ}) else none := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      by_cases h : a = ℓ
      · subst h
        simp
      · rw [List.erase_cons_tail (by simpa using h), List.filterMap_cons, List.filterMap_cons, ih]
  let D' : TangleDiagram S :=
    { D with
      legs := fun t => (if t = s then [ℓ] else []) ++ (D.legs t).erase ℓ
      legs_nodup := fun t => by
        have h1 : ((D.legs t).erase ℓ).Nodup := (D.legs_nodup t).erase ℓ
        by_cases ht : t = s
        · subst ht
          simpa using ⟨hnd t, h1⟩
        · simpa [ht] using h1
      legs_disjoint := fun t u htu a ha hb => by
        rcases key t a ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases key u a hb with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · exact htu (h2.trans h4.symm)
        · exact h3 h1
        · exact h1 h3
        · exact D.legs_disjoint t u htu h2 h4
      legs_cover := fun l => by
        by_cases hl : l = ℓ
        · exact ⟨s, by simp [hl]⟩
        · obtain ⟨t, ht⟩ := D.legs_cover l
          exact ⟨t, List.mem_append_right _ ((List.mem_erase_of_ne hl).mpr ht)⟩ }
  refine ⟨D', ℓ, by simp [D'], ?_⟩
  refine Finset.sum_congr rfl fun v _ => ?_
  have hmem : v.1 ∈ D'.legs s ↔ v.1 ∈ D.legs s := by
    simp [D', v.2, List.mem_erase_of_ne v.2]
  have hfuse : D'.fuse v.1 ℓ v.2 = D.fuse v.1 ℓ v.2 := by
    unfold TangleDiagram.fuse
    congr 1
    funext t
    show ((if t = s then [ℓ] else []) ++ (D.legs t).erase ℓ).filterMap _ = _
    rw [List.filterMap_append, herase]
    by_cases ht : t = s <;> simp [ht]
  simp only [hmem, hfuse]

variable {M : Type*} [AddCommGroup M] [Module k M]

/-- A linear map out of the space of diagrams is given by a function on diagrams that takes equal
values on identified diagrams and respects the AS, IHX, STU and link relations, the last for a
chosen leg of the colour over whose legs the sum is taken. -/
def lift (f : TangleDiagram S → M)
    (hiso : ∀ D E, TangleDiagram.Iso κ D E → f E = f D)
    (has : ∀ (D : TangleDiagram S) (v : D.V) (i j : Fin 3), i ≠ j →
      f (D.swapSlots v i j) = - f D)
    (hihx : ∀ (D : TangleDiagram S) (v w : D.V)
      (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)), v ≠ w →
      f D = f (D.ihxSwap v w 1 hD (by decide)) + f (D.ihxSwap v w 2 hD (by decide)))
    (hstu : ∀ (D : TangleDiagram S) (s : S) (l₁ l₂ : List D.L) (p q : D.L) (hpq : p ≠ q),
      (κ s = SiteKind.interval ∨ κ s = SiteKind.circle) → D.legs s = l₁ ++ p :: q :: l₂ →
      f (D.fuse p q hpq) = f D - f (D.permLegs (Equiv.swap p q)))
    (hlink : ∀ (D : TangleDiagram S) (s : S) (ℓ : D.L), κ s = SiteKind.circledAsterisk →
      ℓ ∈ D.legs s →
      ∑ v : {v : D.L // v ≠ ℓ}, (if v.1 ∈ D.legs s then f (D.fuse v.1 ℓ v.2) else 0) = 0) :
    TangleSpace k κ →ₗ[k] M :=
  Submodule.liftQ _ (Finsupp.lift M k (TangleDiagram S) f) <| by
    rw [Submodule.span_le]
    rintro x ((((⟨D, E, h, rfl⟩ | ⟨D, v, i, j, hij, rfl⟩) | ⟨D, v, w, hD, hvw, rfl⟩) |
      ⟨D, s, l₁, l₂, p, q, hpq, hs, hl, rfl⟩) | ⟨D, s, t, ℓ, hs, -, -, rfl⟩)
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, Finsupp.lift_apply,
        Finsupp.sum_single_index, zero_smul, one_smul, hiso D E h, sub_self]
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_add, Finsupp.lift_apply,
        Finsupp.sum_single_index, zero_smul, one_smul, has D v i j hij, neg_add_cancel]
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, Finsupp.lift_apply,
        Finsupp.sum_single_index, zero_smul, one_smul]
      rw [hihx D v w hD hvw, add_sub_cancel_left, sub_self]
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_add, Finsupp.lift_apply,
        Finsupp.sum_single_index, zero_smul, one_smul, hstu D s l₁ l₂ p q hpq hs hl]
      rw [sub_right_comm, sub_self, zero_sub, neg_add_cancel]
    · obtain ⟨D', ℓ', hℓ', h⟩ := exists_link_eq (k := k) D s ℓ
      rw [← h]
      simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sum]
      rw [← hlink D' s ℓ' hs hℓ']
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs
      · simp only [Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul, one_smul]
      · exact map_zero _

end TangleSpace

end Jacobi
