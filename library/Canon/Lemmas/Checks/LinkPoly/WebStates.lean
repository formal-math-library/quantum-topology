/-
The states of a plane web.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.FoamWeightsWeb

/-!
# States of plane webs

A colouring of a web drawn with segments is a state of the graph, one set of colours for each of
its edges. It splits the graph into closed curves with one colour each.

## Main results

* `Checks.WebStates.isColouring_iff_state`: colourings are given by conditions at the vertices.
* `Checks.WebStates.isColouring_iff_loops`: in a colouring the segments of one colour form disjoint
  simple closed curves.
-/

open GlFoam GlFoam.PlaneWeb

namespace Checks.WebStates

variable {Γ : PlaneWeb} {n : ℕ} {s : Fin Γ.numEdges → Finset (Fin n)}

/-- **Colourings are the states of the graph**: every segment has as many colours as its thickness,
consecutive segments of an edge have the same ones, and at a vertex those of the thickest segment
are divided among the two others. -/
theorem isColouring_iff_state : Γ.IsColouring s ↔ (∀ e, (s e).card = Γ.thickness e) ∧
    (∀ p e e', Γ.segmentsThrough p = {e, e'} → s e = s e') ∧
    ∀ p e₀ e₁ e₂, Γ.segmentsThrough p = {e₀, e₁, e₂} → e₁ ≠ e₂ →
      Γ.thickness e₀ = Γ.thickness e₁ + Γ.thickness e₂ → s e₁ ∩ s e₂ = ∅ ∧ s e₁ ∪ s e₂ = s e₀ := by
  refine ⟨fun h => ⟨h.1, fun p e e' hp => ?_, fun p e₀ e₁ e₂ hp hne ht => ?_⟩, fun h =>
    isColouring_of_local h.1 (fun p hc e he e' he' => ?_) fun p a b c hp _ hbc _ ht =>
      (h.2.2 p a b c hp hbc ht).2.symm⟩
  · obtain rfl | hne := eq_or_ne e e'
    · rfl
    · exact h.eq_of_card_two (p := p) (by simp [hp]) (by rw [hp, Finset.card_pair hne]) e
        (by simp [hp])
  · have h1 := Γ.thickness_pos e₁
    have h2 := Γ.thickness_pos e₂
    have h01 : e₀ ≠ e₁ := by
      rintro rfl
      omega
    have h02 : e₀ ≠ e₂ := by
      rintro rfl
      omega
    obtain ⟨a, b, c, hA, hab, hbc, hac, hor, hth⟩ := exists_split (Δ := Γ) (p := p) (by
      rw [hp, Finset.card_eq_three]
      exact ⟨_, _, _, h01, h02, hne, rfl⟩)
    have key : ∀ x, x = e₀ ∨ x = e₁ ∨ x = e₂ ↔ x = a ∨ x = b ∨ x = c := fun x => by
      simpa using Finset.ext_iff.1 (hp.symm.trans hA) x
    obtain rfl : e₀ = a := by
      by_contra hne
      have h3 := ((key e₀).1 (Or.inl rfl)).resolve_left hne
      have h4 := ((key a).2 (Or.inl rfl)).resolve_left (Ne.symm hne)
      rcases h3 with rfl | rfl <;> rcases h4 with rfl | rfl <;> omega
    have h3 := ((key e₁).1 (by simp)).resolve_left h01.symm
    have h4 := ((key e₂).1 (by simp)).resolve_left h02.symm
    have h5 := h.mem_thick_iff hp hne (by
      rcases h3 with rfl | rfl <;> rcases h4 with rfl | rfl <;> tauto)
    exact ⟨Finset.disjoint_iff_inter_eq_empty.1 (Finset.disjoint_left.2 fun i hi hi' =>
      (h5 i).2 ⟨hi, hi'⟩), Finset.ext fun i => by rw [Finset.mem_union, (h5 i).1]⟩
  · obtain ⟨x, hA, -⟩ := exists_opposite he hc
    rw [hA, Finset.mem_insert, Finset.mem_singleton] at he'
    obtain rfl | rfl := he'
    · rfl
    · exact h.2.1 p _ _ hA

/-- **A state splits the graph into simple closed curves**, each of one colour: from every segment
of a colour one goes on to the next, and no two of them end at the same point. -/
theorem isColouring_iff_loops : Γ.IsColouring s ↔ (∀ e, (s e).card = Γ.thickness e) ∧
    ∀ i, ∃ σ : Equiv.Perm {e // i ∈ s e}, (∀ e, Γ.tail (σ e) = Γ.head e) ∧
      Function.Injective fun e : {e // i ∈ s e} => Γ.head e := by
  refine ⟨fun h => ⟨h.1, fun i => ?_⟩, fun ⟨h1, h2⟩ => ⟨h1, fun e e' hne he => ?_,
    fun e e' hne he => ?_, fun p i => ?_⟩⟩
  · have hinj : Function.Injective fun e : {e // i ∈ s e} => Γ.head e := fun e e' he => by
      by_contra hne
      exact Finset.disjoint_left.1 (h.2.1 e e' (Subtype.coe_ne_coe.2 hne) he) e.2 e'.2
    have hex : ∀ e : {e // i ∈ s e}, ∃ e' : {e // i ∈ s e}, Γ.tail e' = Γ.head e := fun e =>
      let ⟨e', h1, h2⟩ := (h.2.2.2 _ i).1 ⟨e, rfl, e.2⟩
      ⟨⟨e', h2⟩, h1⟩
    choose f hf using hex
    exact ⟨.ofBijective f (Finite.injective_iff_bijective.1 fun e e' he => hinj (by
      simp only [← hf, he])), hf, hinj⟩
  · refine Finset.disjoint_left.2 fun i hi hi' => hne ?_
    exact congrArg Subtype.val ((h2 i).choose_spec.2 (a₁ := ⟨e, hi⟩) (a₂ := ⟨e', hi'⟩) he)
  · refine Finset.disjoint_left.2 fun i hi hi' => hne ?_
    obtain ⟨σ, h3, h4⟩ := h2 i
    refine congrArg Subtype.val (σ.symm.injective (a₁ := ⟨e, hi⟩) (a₂ := ⟨e', hi'⟩) (h4 ?_))
    simp only [← h3, σ.apply_symm_apply, he]
  · obtain ⟨σ, h3, h4⟩ := h2 i
    constructor
    · rintro ⟨e, rfl, hi⟩
      exact ⟨σ ⟨e, hi⟩, h3 _, (σ ⟨e, hi⟩).2⟩
    · rintro ⟨e, rfl, hi⟩
      exact ⟨σ.symm ⟨e, hi⟩, by rw [← h3, σ.apply_symm_apply], (σ.symm ⟨e, hi⟩).2⟩

end Checks.WebStates
