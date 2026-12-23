/-
The families of basic intervals are fully faithful among the families of disks.
-/
import Canon.Lemmas.FactorizationHomology.AssocRL.InertFamilies

/-!
# Families of basic intervals among the families of disks

Disjoint non-empty intervals that are sent to one interval lie along `J` in a unique order, and this
order is a multimorphism of `AssocRL` between their colours.  So a morphism of families of basic
intervals is the same as a morphism of families of disks.

## Main results

* `ComparisonTheorems.IntervalAlgebra.isMultimorphism_colour`
* `ComparisonTheorems.IntervalAlgebra.fullyFaithfulToFam`
-/

universe u

open CategoryTheory Set
open FactorizationHomology FactorizationHomology.IntervalOp

noncomputable section

namespace ComparisonTheorems.IntervalAlgebra

open IntervalFam (colour toFam)

variable {J : Set ℝ}

/-- Basic intervals inside another one, listed along `J`, are a multimorphism of colours. -/
theorem isMultimorphism_colour {A : Type*} {I : A → Set ℝ} (hI : ∀ i, IsBasic J (I i)) {W : Set ℝ}
    (hW : IsBasic J W) {l : List A} (hl : l.Pairwise fun i i' => ∀ x ∈ I i, ∀ x' ∈ I i', x < x')
    (h : ∀ i ∈ l, I i ⊆ W) : AssocRL.IsMultimorphism (fun i => colour J (I i)) l (colour J W) := by
  intro i hi
  refine ⟨?_, fun hc => ?_, fun hc => ?_⟩
  · rcases colour_cases (colour J (I i)) with hc | hc | hc
    · exact .inl hc
    · obtain ⟨x, hx, hxJ⟩ := colour_eq_L_iff.1 hc
      exact .inr (hc.trans (colour_eq_L_iff.2 ⟨x, h i hi hx, hxJ⟩).symm)
    · obtain ⟨x, hx, hxJ⟩ := (colour_eq_R_iff (hI i)).1 hc
      exact .inr (hc.trans ((colour_eq_R_iff hW).2 ⟨x, h i hi hx, hxJ⟩).symm)
  · obtain ⟨x, hx, hxJ⟩ := colour_eq_L_iff.1 hc
    obtain _ | ⟨a, l⟩ := l
    · cases hi
    obtain rfl | hi := List.mem_cons.1 hi
    · rfl
    obtain ⟨y, hy⟩ := (hI a).2.1
    exact absurd ((List.pairwise_cons.1 hl).1 i hi y hy x hx) (hxJ.2 ((hI a).1 hy)).not_gt
  · obtain ⟨x, hx, hxJ⟩ := (colour_eq_R_iff (hI i)).1 hc
    obtain rfl | ⟨l, a, rfl⟩ := l.eq_nil_or_concat'
    · cases hi
    obtain hi | hi := List.mem_append.1 hi
    · obtain ⟨y, hy⟩ := (hI a).2.1
      exact absurd ((List.pairwise_append.1 hl).2.2 i hi a (List.mem_singleton_self a) x hx y hy)
        (hxJ.2 ((hI a).1 hy)).not_gt
    · rw [List.mem_singleton.1 hi, List.getLast?_concat]

variable {X Y : IntervalFam.{u} J}

/-- The members of a family of basic intervals are basic intervals. -/
theorem isBasic_mem (X : IntervalFam.{u} J) (i : Fin X.card) : IsBasic J (X.mem i) :=
  (X.down.2 i).2

/-- Disjoint intervals, in their order along `J`. -/
theorem exists_orderedFibre (X : IntervalFam.{u} J) {n : ℕ} {α : Fin X.card → Option (Fin n)}
    (hα : ∀ i i' j, α i = some j → α i' = some j → i ≠ i' → Disjoint (X.mem i) (X.mem i'))
    (j : Fin n) : ∃ l : List (Fin X.card), l.Nodup ∧ (∀ i, i ∈ l ↔ α i = some j) ∧
      l.Pairwise fun i i' => ∀ x ∈ X.mem i, ∀ x' ∈ X.mem i', x < x' := by
  choose p hp using fun i => (isBasic_mem X i).2.1
  let l := ((List.finRange X.card).filter fun i => α i = some j).mergeSort
    fun a b => decide (p a ≤ p b)
  have hmem : ∀ i, i ∈ l ↔ α i = some j := fun i => by
    simp only [l, List.mem_mergeSort, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq]
  have hnd : l.Nodup :=
    (List.mergeSort_perm _ _).nodup_iff.2 ((List.nodup_finRange _).filter _)
  have hs : l.Pairwise fun a b => decide (p a ≤ p b) = true :=
    List.pairwise_mergeSort
      (fun a b c hab hbc => by
        simp only [decide_eq_true_eq] at hab hbc ⊢
        exact hab.trans hbc)
      (fun a b => by
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact le_total _ _) _
  refine ⟨l, hnd, hmem, (hs.and hnd).imp_of_mem fun {a b} ha hb h x hx y hy => ?_⟩
  have hd : Disjoint (X.mem a) (X.mem b) := hα a b j ((hmem a).1 ha) ((hmem b).1 hb) h.2
  have hab : p a < p b := lt_of_le_of_ne (of_decide_eq_true h.1) fun hab =>
    Set.disjoint_left.1 hd (hp a) (hab ▸ hp b)
  by_contra! hyx
  rcases le_total y (p a) with hya | hay
  · exact Set.disjoint_left.1 hd (hp a) ((isBasic_mem X b).2.2.1.out hy (hp b) ⟨hya, hab.le⟩)
  · exact Set.disjoint_left.1 hd ((isBasic_mem X a).2.2.1.out (hp a) hx ⟨hay, hyx⟩) hy

/-- A morphism of families of disks between families of basic intervals, with the orders along
`J`. -/
theorem exists_toFam_map_eq (f : (toFam J).obj X ⟶ (toFam J).obj Y) :
    ∃ g : X ⟶ Y, (toFam J).map g = f := by
  choose l hl hl' hl'' using exists_orderedFibre X f.down.2.1
  exact ⟨⟨⟨(f.down.1, l), fun j => ⟨hl j, hl' j, isMultimorphism_colour (isBasic_mem X)
    (isBasic_mem Y j) (hl'' j) fun i hi => f.down.2.2 i j ((hl' j i).1 hi)⟩⟩, f.down.2.2, hl''⟩,
      rfl⟩

/-- A morphism of families of basic intervals is determined by its map of indices. -/
theorem toFam_map_injective {f g : X ⟶ Y} (h : (toFam J).map f = (toFam J).map g) : f = g := by
  have h' : f.1.map = g.1.map :=
    congrArg (fun k : (toFam J).obj X ⟶ (toFam J).obj Y => k.down.1) h
  refine Subtype.ext (AssocRL.Operators.Hom.ext h' (funext fun j => ?_))
  refine List.Perm.eq_of_pairwise (fun a b _ _ h h' => ?_) (f.2.2 j) (g.2.2 j)
    ((List.perm_ext_iff_of_nodup (f.1.nodup_fibre j) (g.1.nodup_fibre j)).2 fun i => ?_)
  · obtain ⟨x, hx⟩ := (isBasic_mem X a).2.1
    obtain ⟨y, hy⟩ := (isBasic_mem X b).2.1
    exact absurd ((h x hx y hy).trans (h' y hy x hx)) (lt_irrefl _)
  · rw [f.1.mem_fibre, g.1.mem_fibre, h']

variable (J) in
/-- **Families of basic intervals are fully faithful among families of disks.** -/
def fullyFaithfulToFam : (toFam.{u} J).FullyFaithful where
  preimage f := (exists_toFam_map_eq f).choose
  map_preimage f := (exists_toFam_map_eq f).choose_spec
  preimage_map f := toFam_map_injective (exists_toFam_map_eq ((toFam J).map f)).choose_spec

end ComparisonTheorems.IntervalAlgebra

end
