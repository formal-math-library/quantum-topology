import Canon.Lemmas.Blob.Oriented
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Abel

/-! # The prism of a map of vertices

A map `g` of the vertices gives a homotopy between the identity and the image under `g` of oriented
chains: the simplex `{v₀ < ⋯ < v_r}` goes to the alternating sum of the simplices
`{g v₀, …, g vⱼ, vⱼ, …, v_r}`.

## Main results

* `BlobComplex.exists_boundary_prism`: the prism is a homotopy between the identity and the image.
* `BlobComplex.prism_single_apply`: the sets on which it is supported.
-/

namespace BlobComplex

open Finsupp

variable {k β M : Type*} [CommRing k] [LinearOrder β] [AddCommGroup M] [Module k M]

variable (k M) in
/-- The prism on the simplex of an increasing list. -/
noncomputable def prismList (g : β → β) : List β → (M →ₗ[k] (Finset β →₀ M))
  | [] => 0
  | v :: l => (insertVertex k M (g v)).comp
      (Finsupp.lsingle (insert v l.toFinset) - prismList g l)

variable (k M) in
/-- The prism of a map of vertices. -/
noncomputable def prism (g : β → β) : (Finset β →₀ M) →ₗ[k] (Finset β →₀ M) :=
  Finsupp.lsum k fun W : Finset β ↦ prismList k M g (W.sort (· ≤ ·))

/-- Adjoining a vertex to a simplex gives a multiple of the larger simplex. -/
theorem exists_insertVertex_single (v : β) (W : Finset β) :
    ∃ e : k, ∀ x : M, insertVertex k M v (single W x) = single (insert v W) (e • x) := by
  by_cases h : v ∈ W
  · exact ⟨0, fun x ↦ by rw [insertVertex_single_of_mem h, zero_smul, Finsupp.single_zero]⟩
  · exact ⟨placeSign k W v, fun x ↦ insertVertex_single_of_notMem h x⟩

/-- The prism of a simplex with a new least vertex. -/
theorem prism_single_insert (g : β → β) {v : β} {W : Finset β} (h : ∀ b ∈ W, v < b) (x : M) :
    prism k M g (single (insert v W) x) =
      insertVertex k M (g v) (single (insert v W) x - prism k M g (single W x)) := by
  rw [prism, Finsupp.lsum_single, Finsupp.lsum_single,
    Finset.sort_insert _ (fun b hb ↦ (h b hb).le) fun hv ↦ (h v hv).false]
  simp [prismList]

/-- Adjoining a new least vertex has sign one. -/
theorem insertVertex_single_of_lt {v : β} {W : Finset β} (h : ∀ b ∈ W, v < b) (x : M) :
    insertVertex k M v (single W x) = single (insert v W) x := by
  rw [insertVertex_single_of_notMem fun hv ↦ (h v hv).false, placeSign,
    Finset.filter_false_of_mem fun b hb ↦ (h b hb).asymm, Finset.card_empty, pow_zero, one_smul]

/-- The prism joins a simplex to its image. -/
theorem exists_boundary_prism (g : β → β) (W : Finset β) :
    ∃ e : k, ∀ x : M, boundary k β M (prism k M g (single W x)) +
      prism k M g (boundary k β M (single W x)) = single W x - single (W.image g) (e • x) := by
  induction W using Finset.induction_on_min with
  | empty => exact ⟨1, fun x ↦ by simp [prism, prismList, boundary_single]⟩
  | insert v W hv ih =>
    obtain ⟨e, he⟩ := ih
    obtain ⟨e', he'⟩ := exists_insertVertex_single (k := k) (M := M) (g v) (W.image g)
    refine ⟨e' * e, fun x ↦ ?_⟩
    set R : Finset β →₀ M := single W x with hR
    have hins : single (insert v W) x = insertVertex k M v R :=
      (insertVertex_single_of_lt hv x).symm
    have hdins : boundary k β M (single (insert v W) x) =
        R - insertVertex k M v (boundary k β M R) := by
      rw [hins]
      exact eq_sub_of_add_eq (boundary_insertVertex v R)
    have hlow : prism k M g (insertVertex k M v (boundary k β M R)) =
        insertVertex k M (g v) (insertVertex k M v (boundary k β M R) -
          prism k M g (boundary k β M R)) := by
      simp only [hR, boundary_single, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hu : ∀ b ∈ W.erase u, v < b := fun b hb ↦ hv b (Finset.mem_of_mem_erase hb)
      rw [insertVertex_single_of_lt hu, prism_single_insert g hu]
    rw [hdins, map_sub, hlow, prism_single_insert g hv, ← hR,
      eq_sub_of_add_eq (boundary_insertVertex (g v) _), map_sub (boundary k β M), hdins,
      Finset.image_insert, mul_smul, ← he' (e • x)]
    have ih' : single (W.image g) (e • x) =
        R - (boundary k β M (prism k M g R) + prism k M g (boundary k β M R)) := by
      rw [hR, he, sub_sub_cancel]
    rw [ih']
    simp only [map_sub, map_add]
    abel

/-- The prism of a simplex is supported on the image of an initial part united with the rest,
meeting in one vertex, with multiples of its coefficient. -/
theorem prism_single_apply (g : β → β) (W T : Finset β) (x : M) :
    (∃ r : k, prism k M g (single W x) T = r • x) ∧ (prism k M g (single W x) T ≠ 0 →
      ∃ j ∈ W, T = (W.filter (· ≤ j)).image g ∪ W.filter (j ≤ ·)) := by
  induction W using Finset.induction_on_min generalizing T with
  | empty => exact ⟨⟨0, by simp [prism, prismList]⟩, by simp [prism, prismList]⟩
  | insert v W hv ih =>
    rw [prism_single_insert g hv, map_sub]
    obtain ⟨e, he⟩ := exists_insertVertex_single (k := k) (M := M) (g v) (insert v W)
    have hsum : insertVertex k M (g v) (prism k M g (single W x)) =
        ∑ U ∈ (prism k M g (single W x)).support,
          insertVertex k M (g v) (single U (prism k M g (single W x) U)) := by
      conv_lhs => rw [← Finsupp.sum_single (prism k M g (single W x)), Finsupp.sum, map_sum]
    constructor
    · suffices ∀ U, ∃ r : k, insertVertex k M (g v)
          (single U (prism k M g (single W x) U)) T = r • x by
        choose r hr using this
        refine ⟨(if insert (g v) (insert v W) = T then e else 0) -
          ∑ U ∈ (prism k M g (single W x)).support, r U, ?_⟩
        rw [Finsupp.sub_apply, he, Finsupp.single_apply, hsum, Finsupp.finsetSum_apply, sub_smul,
          Finset.sum_smul]
        simp only [hr]
        split_ifs <;> simp
      intro U
      obtain ⟨e', he'⟩ := exists_insertVertex_single (k := k) (M := M) (g v) U
      obtain ⟨r, hr⟩ := (ih U).1
      refine ⟨if insert (g v) U = T then e' * r else 0, ?_⟩
      rw [he', hr, Finsupp.single_apply, smul_smul]
      split_ifs <;> simp
    · intro hT
      by_cases h1 : insert (g v) (insert v W) = T
      · refine ⟨v, Finset.mem_insert_self v W, h1.symm.trans ?_⟩
        rw [Finset.filter_insert, Finset.filter_insert, if_pos le_rfl, if_pos le_rfl,
          Finset.filter_false_of_mem fun b hb ↦ (hv b hb).not_ge,
          Finset.filter_true_of_mem fun b hb ↦ (hv b hb).le, Finset.image_insert,
          Finset.image_empty, Finset.insert_empty, ← Finset.insert_eq]
      rw [Finsupp.sub_apply, he, Finsupp.single_eq_of_ne (Ne.symm h1), zero_sub, neg_ne_zero,
        hsum, Finsupp.finsetSum_apply] at hT
      obtain ⟨U, hU, hUT⟩ := Finset.exists_ne_zero_of_sum_ne_zero hT
      obtain ⟨e', he'⟩ := exists_insertVertex_single (k := k) (M := M) (g v) U
      rw [he', Finsupp.single_apply] at hUT
      split_ifs at hUT with hins
      swap
      · exact absurd rfl hUT
      obtain ⟨j, hj, hUj⟩ := (ih U).2 (Finsupp.mem_support_iff.1 hU)
      refine ⟨j, Finset.mem_insert_of_mem hj, ?_⟩
      rw [Finset.filter_insert, Finset.filter_insert, if_pos (hv j hj).le, if_neg (hv j hj).not_ge,
        Finset.image_insert, Finset.insert_union, ← hUj, hins]

end BlobComplex
