/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Orbifold.OrbifoldDatum
import Canon.Lemmas.SimplicialComplex.Deletion
import Canon.Lemmas.SimplicialComplex.FlipOrientation
import Canon.Lemmas.SimplicialComplex.JoinSphere
import Canon.Lemmas.SimplicialComplex.StellarEdge
import Canon.Lemmas.SimplicialComplex.StellarMove

/-!
# Complementary balls in the boundary of the 4-simplex as the two sides of a flip

For a set `T` of at least two facets the star subdivision of the boundary of the 4-simplex at
the simplex on `T`, with the new vertex `5`, is a singular manifold whose deletion of `5` is the
ball of the facets omitting a member of `T`, and whose flip away from `5` has as deletion the
complementary ball, with the opposite orientation.

## Main definitions

* `DefectTQFT.ComplementaryBalls.completedBall T`: the subdivision.
* `DefectTQFT.ComplementaryBalls.completedOrientation T ε`: its orientation.
-/

open Finset PreAbstractSimplicialComplex

noncomputable section

namespace DefectTQFT.ComplementaryBalls

variable {T : Finset (Fin 5)}

/-- The orderings of facets of the boundary of the 4-simplex with the sign `ε` of the simplex
that count as positive in the model: those negative in the induced orientation. -/
def negativeOrderings (ε : ℤˣ) : Set (Fin 4 → Fin 5) :=
  {v | Function.Injective v ∧
    (v ∈ PreAbstractSimplicialComplex.simplexBoundaryOrientation 4 ↔ ε = -1)}

theorem isOrientation_negativeOrderings (ε : ℤˣ) :
    (skeleton (Fin 5) 3).IsOrientation (negativeOrderings ε) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · have h := isOrientation_skeleton.map (Equiv.swap (0 : Fin 5) 1).injective
    rw [skeleton_map_equiv, image_simplexBoundaryOrientation_of_sign_eq_neg_one
      (Equiv.Perm.sign_swap (show (0 : Fin 5) ≠ 1 by decide))] at h
    convert h using 1
    ext v
    simp only [negativeOrderings, Set.mem_ofPred_eq,
      show ((1 : ℤˣ) = -1) = False by decide, iff_false]
  · convert isOrientation_skeleton using 1
    ext v
    simp only [negativeOrderings, Set.mem_ofPred_eq, iff_true]
    exact ⟨fun h => h.2, fun h => ⟨injective_of_mem_simplexBoundaryOrientation h, h⟩⟩

theorem comp_perm_mem_negativeOrderings {ε : ℤˣ} {v : Fin 4 → Fin 5} (hv : Function.Injective v)
    (τ : Equiv.Perm (Fin 5)) (hτ : Equiv.Perm.sign τ = -1) :
    (τ : Fin 5 → Fin 5) ∘ v ∈ negativeOrderings ε ↔ v ∉ negativeOrderings ε := by
  simp only [negativeOrderings, Set.mem_ofPred_eq, τ.injective.comp hv, hv, true_and,
    perm_comp_mem_simplexBoundaryOrientation hv τ, hτ, show ((-1 : ℤˣ) = 1) = False by decide,
    iff_false]
  tauto

theorem mem_negativeOrderings_neg {ε : ℤˣ} {v : Fin 4 → Fin 5} (hv : Function.Injective v) :
    v ∈ negativeOrderings (-ε) ↔ v ∉ negativeOrderings ε := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;>
    simp [negativeOrderings, hv]

/-- A listing of a facet is negative as the formula of the induced orientation says. -/
theorem mem_negativeOrderings_iff (ε : ℤˣ) {v : Fin 4 → Fin 5} (hv : Function.Injective v) :
    v ∈ negativeOrderings ε ↔
      DefectTQFT.simplexBoundaryOrientation 3 ε (List.ofFn v) = -1 := by
  have key : ∀ σ : Equiv.Perm (Fin 5), DefectTQFT.simplexBoundaryOrientation 3 1
      (List.ofFn fun m : Fin 4 => σ m.succ) = Equiv.Perm.sign σ := by decide +kernel
  obtain ⟨σ, rfl⟩ := Fin.exists_perm_comp_succ_eq hv
  have hk : DefectTQFT.simplexBoundaryOrientation 3 ε (List.ofFn (σ ∘ Fin.succ)) =
      ε * Equiv.Perm.sign σ := by
    rw [← key σ]
    simp [DefectTQFT.simplexBoundaryOrientation, Function.comp_def]
  rw [hk]
  simp only [negativeOrderings, Set.mem_ofPred_eq, hv, true_and,
    comp_succ_mem_simplexBoundaryOrientation]
  rcases Int.units_eq_one_or ε with rfl | rfl <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]

/-- The vertices of `T` as natural numbers. -/
abbrev natSet (T : Finset (Fin 5)) : Finset ℕ := T.image Fin.val

/-- The boundary of the 4-simplex on `0, …, 4` subdivided at the simplex on `T` with the new
vertex `5`. -/
def completedBall (T : Finset (Fin 5)) : PreAbstractSimplicialComplex ℕ :=
  ((skeleton (Fin 5) 3).map Fin.val).stellarSubdivisionB (natSet T) 5

/-- Its orientation. -/
def completedOrientation (T : Finset (Fin 5)) (ε : ℤˣ) : Set (Fin 4 → ℕ) :=
  stellarOrientation ((fun v => Fin.val ∘ v) '' negativeOrderings ε) (natSet T) 5

theorem five_notMem_image (s : Finset (Fin 5)) : 5 ∉ s.image Fin.val := by
  simp only [mem_image, not_exists, not_and]
  exact fun x _ h => x.isLt.ne h

theorem natSet_subset {s : Finset (Fin 5)} : natSet T ⊆ s.image Fin.val ↔ T ⊆ s :=
  image_subset_image_iff Fin.val_injective

theorem mem_map_skeleton {f : Finset ℕ} : f ∈ ((skeleton (Fin 5) 3).map Fin.val).faces ↔
    ∃ s : Finset (Fin 5), (s.Nonempty ∧ s.card ≤ 4) ∧ f = s.image Fin.val := by
  rw [mem_faces_map]
  exact exists_congr fun s => and_congr mem_faces_skeleton eq_comm

/-- The faces away from `5` are those of the ball. -/
theorem image_mem_completedBall {s : Finset (Fin 5)} :
    s.image Fin.val ∈ (completedBall T).faces ↔
      s ∈ (simplexBoundaryBall 3 T).faces := by
  constructor
  · rintro (⟨h, hA⟩ | ⟨h, -⟩)
    · obtain ⟨s', ⟨hne, -⟩, e⟩ := mem_map_skeleton.1 h
      obtain rfl := image_injective Fin.val_injective e
      obtain ⟨i, hi, his⟩ := not_subset.1 (mt natSet_subset.2 hA)
      exact ⟨hne, i, hi, his⟩
    · exact absurd h (five_notMem_image s)
  · rintro ⟨hne, i, hi, his⟩
    exact Or.inl ⟨mem_map_skeleton.2 ⟨s, ⟨hne, Nat.lt_succ_iff.1 (card_lt_card
      (ssubset_univ_iff.2 fun h : s = univ => his (h.symm ▸ mem_univ i)))⟩, rfl⟩,
      fun h => his (natSet_subset.1 h hi)⟩

/-- A face away from `5` is a set of the five vertices. -/
theorem exists_image_eq {f : Finset ℕ} (h : f ∈ (completedBall T).faces) (h5 : 5 ∉ f) :
    ∃ s ∈ (simplexBoundaryBall 3 T).faces, s.image Fin.val = f := by
  rcases h with ⟨h, hA⟩ | ⟨h, -⟩
  · obtain ⟨s, -, rfl⟩ := mem_map_skeleton.1 h
    exact ⟨s, image_mem_completedBall.1 (Or.inl ⟨mem_map_skeleton.2 ⟨s, by
      obtain ⟨s', hs', e⟩ := mem_map_skeleton.1 h
      rwa [image_injective Fin.val_injective e], rfl⟩, hA⟩), rfl⟩
  · exact absurd h h5

/-- A face at `5` is the cone over a face of both balls. -/
theorem insert_mem_completedBall {s : Finset (Fin 5)} (hs : s.Nonempty) :
    insert 5 (s.image Fin.val) ∈ (completedBall T).faces ↔
      s ∈ (simplexBoundaryBall 3 T).faces ∧ s ∈ (simplexBoundaryBall 3 Tᶜ).faces := by
  have he : (insert 5 (s.image Fin.val)).erase 5 = s.image Fin.val :=
    erase_insert (five_notMem_image s)
  constructor
  · rintro (⟨h, -⟩ | ⟨-, hA, h⟩)
    · obtain ⟨s', -, e⟩ := mem_map_skeleton.1 h
      exact absurd (e ▸ mem_insert_self 5 _) (five_notMem_image s')
    · rw [he] at hA h
      obtain ⟨i, hi, his⟩ := not_subset.1 (mt natSet_subset.2 hA)
      rw [natSet, ← image_union] at h
      obtain ⟨s', ⟨-, hc⟩, e⟩ := mem_map_skeleton.1 h
      obtain rfl := image_injective Fin.val_injective e
      obtain ⟨j, hj⟩ : ∃ j, j ∉ s ∪ T := by
        by_contra! h'
        rw [eq_univ_of_forall h'] at hc
        simp at hc
      rw [mem_union, not_or] at hj
      exact ⟨⟨hs, i, hi, his⟩, hs, j, mem_compl.2 hj.2, hj.1⟩
  · rintro ⟨⟨-, i, hi, his⟩, -, j, hj, hjs⟩
    refine Or.inr ⟨mem_insert_self _ _, ?_, ?_⟩
    · rw [he]
      exact fun h => his (natSet_subset.1 h hi)
    · rw [he, natSet, ← image_union]
      refine mem_map_skeleton.2 ⟨s ∪ T, ⟨hs.mono subset_union_left, Nat.lt_succ_iff.1
        (card_lt_card (ssubset_univ_iff.2 fun h => ?_))⟩, rfl⟩
      exact (mem_union.1 (h.symm ▸ mem_univ j : j ∈ s ∪ T)).elim hjs (mem_compl.1 hj)

theorem five_notMem_vertices : 5 ∉ ((skeleton (Fin 5) 3).map Fin.val).vertices := fun h => by
  obtain ⟨s, -, e⟩ := mem_map_skeleton.1 (show {5} ∈ _ from h)
  exact five_notMem_image s (e ▸ mem_singleton_self 5)

theorem natSet_mem (hT : T.Nonempty) (hT' : T ≠ univ) :
    natSet T ∈ ((skeleton (Fin 5) 3).map Fin.val) :=
  mem_map_skeleton.2 ⟨T, ⟨hT, Nat.lt_succ_iff.1 (card_lt_card (ssubset_univ_iff.2 hT'))⟩, rfl⟩

theorem isSingularManifold_completedBall (h2 : 2 ≤ T.card) (hT' : T ≠ univ) :
    (completedBall T).IsSingularManifold :=
  ((isSingularManifold_skeleton (by simp)).map Fin.val_injective).stellarSubdivision_of_two_le
    (natSet_mem (card_pos.1 (by omega)) hT')
    (by rwa [natSet, card_image_of_injective _ Fin.val_injective]) five_notMem_vertices

theorem isOrientation_completedOrientation (h2 : 2 ≤ T.card) (hT' : T ≠ univ) (ε : ℤˣ) :
    (completedBall T).IsOrientation (completedOrientation T ε) :=
  ((isOrientation_negativeOrderings ε).map Fin.val_injective).stellarOrientation_of_two_le
    ((isSingularManifold_skeleton (by simp)).map Fin.val_injective)
    (natSet_mem (card_pos.1 (by omega)) hT')
    (by rwa [natSet, card_image_of_injective _ Fin.val_injective]) five_notMem_vertices

theorem union_natSet (T : Finset (Fin 5)) : natSet Tᶜ ∪ natSet T = range 5 := by
  rw [natSet, natSet, ← image_union, union_comm, union_compl]
  decide

/-- The move that exchanges the two balls. -/
theorem flippable_completedBall (hT : T.Nonempty) (hT' : T ≠ univ) :
    (completedBall T).Flippable (natSet Tᶜ) (natSet T) := by
  obtain ⟨i₀, hi₀⟩ := hT
  have hQ : (Tᶜ : Finset (Fin 5)).Nonempty := by
    rw [nonempty_iff_ne_empty, Ne, compl_eq_empty_iff]
    exact hT'
  refine ⟨image_mem_completedBall.2 ⟨hQ, i₀, hi₀, by simpa using hi₀⟩,
    fun h => ?_, ⟨_, mem_image_of_mem _ hi₀⟩, ?_, fun g hg => ?_⟩
  · obtain ⟨-, i, hi, hi'⟩ := image_mem_completedBall.1 h
    exact hi' hi
  · exact (disjoint_image Fin.val_injective).2 disjoint_compl_left
  constructor
  · rintro ⟨hd, hm⟩
    by_cases h5 : 5 ∈ g ∪ natSet Tᶜ
    · exfalso
      obtain ⟨-, -, h⟩ := hm.resolve_left fun h => by
        obtain ⟨s, -, e⟩ := mem_map_skeleton.1 h.1
        exact five_notMem_image s (e ▸ h5)
      obtain ⟨s, ⟨-, hc⟩, e⟩ := mem_map_skeleton.1 h
      have hsub : range 5 ⊆ s.image Fin.val := by
        rw [← e, ← union_natSet T]
        refine union_subset_union (fun x hx => mem_erase.2 ⟨?_, mem_union_right _ hx⟩) subset_rfl
        rintro rfl
        exact five_notMem_image _ hx
      have := card_le_card hsub
      rw [card_range, card_image_of_injective _ Fin.val_injective] at this
      omega
    · obtain ⟨s, ⟨-, i, hi, his⟩, e⟩ := exists_image_eq hm h5
      have hgT : g ⊆ natSet T := fun x hx => by
        obtain ⟨y, -, rfl⟩ := mem_image.1 (e ▸ mem_union_left (natSet Tᶜ) hx)
        refine mem_image_of_mem _ (by_contra fun hy => ?_)
        exact disjoint_left.1 hd hx (mem_image_of_mem _ (mem_compl.2 hy))
      refine ⟨hgT, fun h => his ?_⟩
      have hi' : (i : ℕ) ∈ s.image Fin.val :=
        e ▸ mem_union_left _ (h (mem_image_of_mem _ hi))
      exact Fin.val_injective.mem_finset_image.1 hi'
  · intro hgT
    obtain ⟨x, hx, hxg⟩ := exists_of_ssubset hgT
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    obtain ⟨g₀, hg₀, rfl⟩ := subset_image_iff.1 hgT.subset
    refine ⟨(disjoint_image Fin.val_injective).2 (disjoint_compl_right.mono_left hg₀), ?_⟩
    rw [natSet, ← image_union]
    refine image_mem_completedBall.2 ⟨hQ.mono subset_union_right, i, hi, fun h => ?_⟩
    rcases mem_union.1 h with h | h
    · exact hxg (mem_image_of_mem _ h)
    · exact mem_compl.1 h hi

/-- After the move the faces away from `5` are those of the complementary ball. -/
theorem image_mem_flip {s : Finset (Fin 5)} :
    s.image Fin.val ∈ ((completedBall T).flip (natSet Tᶜ) (natSet T)).faces ↔
      s ∈ (simplexBoundaryBall 3 Tᶜ).faces := by
  constructor
  · rintro ⟨hQ, h⟩
    obtain ⟨i, hi, his⟩ := not_subset.1 (mt natSet_subset.2 hQ)
    refine ⟨?_, i, hi, his⟩
    rcases h with h | h
    · exact (image_mem_completedBall.1 h).1
    · exact h.1.of_image
  · rintro ⟨hne, i, hi, his⟩
    refine ⟨fun h => his (natSet_subset.1 h hi), Or.inr ⟨hne.image _, ?_⟩⟩
    rw [union_natSet]
    exact fun x hx => by
      obtain ⟨y, -, rfl⟩ := mem_image.1 hx
      exact mem_range.2 y.isLt

theorem exists_image_eq_flip {f : Finset ℕ}
    (h : f ∈ ((completedBall T).flip (natSet Tᶜ) (natSet T)).faces) (h5 : 5 ∉ f) :
    ∃ s ∈ (simplexBoundaryBall 3 Tᶜ).faces, s.image Fin.val = f := by
  obtain ⟨s, rfl⟩ : ∃ s : Finset (Fin 5), s.image Fin.val = f := by
    rcases h.2 with h' | ⟨-, h'⟩
    · obtain ⟨s, -, e⟩ := exists_image_eq h' h5
      exact ⟨s, e⟩
    · rw [union_natSet] at h'
      obtain ⟨s, -, e⟩ := subset_image_iff.1
        (show f ⊆ (univ : Finset (Fin 5)).image Fin.val from h'.trans (by decide))
      exact ⟨s, e⟩
  exact ⟨s, image_mem_flip.1 h, rfl⟩

/-- The orientation away from `5`. -/
theorem comp_mem_completedOrientation {ε : ℤˣ} {v : Fin 4 → Fin 5} :
    Fin.val ∘ v ∈ completedOrientation T ε ↔
      v ∈ negativeOrderings ε ∧ ¬T ⊆ univ.image v := by
  have himg : univ.image (Fin.val ∘ v) = (univ.image v).image Fin.val := image_image.symm
  constructor
  · rintro (⟨⟨v', hv', e⟩, hA⟩ | ⟨w, -, i, -, -, e⟩)
    · obtain rfl : v' = v := Fin.val_injective.comp_left e
      rw [himg, natSet_subset] at hA
      exact ⟨hv', hA⟩
    · have := congrFun e i
      rw [Function.update_self] at this
      exact absurd this (v i).isLt.ne
  · rintro ⟨hv, hA⟩
    exact Or.inl ⟨⟨v, hv, rfl⟩, by rwa [himg, natSet_subset]⟩

/-- The orientation after the move is the opposite one on the complementary ball. -/
theorem comp_mem_flipOrientation (hT : T.Nonempty) {ε : ℤˣ} {v : Fin 4 → Fin 5}
    (hv : Function.Injective v)
    (hm : univ.image v ∈ (simplexBoundaryBall 3 Tᶜ).faces) :
    Fin.val ∘ v ∈ flipOrientation (completedOrientation T ε) (natSet Tᶜ) (natSet T) ↔
      v ∈ negativeOrderings (-ε) := by
  obtain ⟨-, i, hi, hiv⟩ := hm
  have hcard : (univ.image v).card = 4 := by rw [card_image_of_injective _ hv]; rfl
  have hv' : univ.image v = univ.erase i := by
    refine eq_of_subset_of_card_le (fun x hx => mem_erase.2 ⟨?_, mem_univ x⟩) ?_
    · rintro rfl
      exact hiv hx
    · simp [hcard]
  have hTv : T ⊆ univ.image v := fun x hx => by
    rw [hv', mem_erase]
    exact ⟨fun h => mem_compl.1 hi (h ▸ hx), mem_univ x⟩
  rw [mem_negativeOrderings_neg hv]
  constructor
  · rintro (⟨h, -⟩ | ⟨w, hw, x, hx, y, hy, hQw, -, e⟩)
    · exact absurd hTv (comp_mem_completedOrientation.1 h).2
    · obtain ⟨x', hx', rfl⟩ := mem_image.1 hx
      obtain ⟨y', hy', rfl⟩ := mem_image.1 hy
      have hxy : x' ≠ y' := fun h => mem_compl.1 hx' (h ▸ hy')
      have hw' : w = Fin.val ∘ ((Equiv.swap x' y' : Equiv.Perm (Fin 5)) ∘ v) := by
        funext m
        have hm := congrFun e m
        simp only [Function.comp_apply] at hm ⊢
        rw [← Fin.val_injective.swap_apply, hm, Equiv.swap_apply_self]
      rw [hw'] at hw
      exact (comp_perm_mem_negativeOrderings hv _ (Equiv.Perm.sign_swap hxy)).1
        (comp_mem_completedOrientation.1 hw).1
  · intro hP
    obtain ⟨y, hy⟩ := hT
    have hiy : i ≠ y := fun h => mem_compl.1 hi (h ▸ hy)
    set u := (Equiv.swap i y : Equiv.Perm (Fin 5)) ∘ v with hu
    have hyu : y ∉ univ.image u := by
      simp only [hu, mem_image, mem_univ, true_and, Function.comp_apply, not_exists]
      intro m hm
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at hm
      exact hiv (hm ▸ mem_image_of_mem v (mem_univ m))
    refine Or.inr ⟨Fin.val ∘ u, comp_mem_completedOrientation.2
      ⟨(comp_perm_mem_negativeOrderings hv _ (Equiv.Perm.sign_swap hiy)).2 hP,
        fun h => hyu (h hy)⟩, i, mem_image_of_mem _ hi, y, mem_image_of_mem _ hy, ?_, ?_, ?_⟩
    · rw [← image_image, natSet, image_subset_image_iff Fin.val_injective]
      intro x hx
      have hxy : x ≠ y := fun h => mem_compl.1 hx (h ▸ hy)
      have hux : Equiv.swap i y x ∈ univ.image v := by
        rw [hv', mem_erase]
        exact ⟨fun h => hxy (by rw [← Equiv.swap_apply_self i y x, h, Equiv.swap_apply_left]),
          mem_univ _⟩
      obtain ⟨m, -, hm⟩ := mem_image.1 hux
      exact mem_image.2 ⟨m, mem_univ m, by simp [hu, hm]⟩
    · rw [← image_image, Fin.val_injective.mem_finset_image]
      exact hyu
    · funext m
      simp only [hu, Function.comp_apply, ← Fin.val_injective.swap_apply, Equiv.swap_apply_self]

end DefectTQFT.ComplementaryBalls

end
