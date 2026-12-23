/-
The automorphisms of a free group by which braids act.
-/
import Canon.Braid.ArtinRepresentation
import Canon.Lemmas.GarsideBaxter.Artin.HurwitzMove
import Canon.Lemmas.GroupTheory.FreeGroup.HurwitzNormalForm
import Mathlib.Data.List.GetD

/-!
# The image of Artin's representation

Artin's theorem: an endomorphism of the free group on `x_0, …, x_{n-1}` which sends every `x_i` to a
conjugate of some `x_j` and fixes the product `x_0 ⋯ x_{n-1}` is the action of a braid.

## Main results

* `ComplementaryLemmas.exists_artinRepresentation_eq`: the theorem.

## See more

* E. Artin, *Theory of braids*, Ann. of Math. 48 (1947).
-/

namespace ComplementaryLemmas

open Braid
open FreeGroup (of artinHom artinFun)

variable {G : Type*} [Group G]

/-- The homomorphism of the free group on `n` letters to the entries of a list. -/
def entries (n : ℕ) (l : List G) : FreeGroup (Fin n) →* G := FreeGroup.lift fun i => l.getD i.val 1

theorem entries_of {n : ℕ} (l : List G) (i : Fin n) : entries n l (of i) = l.getD i.val 1 :=
  FreeGroup.lift_apply_of

/-- A move of two neighbours in a list is the action of a generator. -/
theorem entries_σ {n : ℕ} (p q : List G) (a b : G) (hn : (p ++ a :: b :: q).length = n)
    (x : FreeGroup (Fin n)) :
    entries n (p ++ a :: b :: q) (artinRepresentation n (BraidGroup.σ ⟨p.length, by
      simp at hn; omega⟩) x) = entries n (p ++ (a * b * a⁻¹) :: a :: q) x := by
  have hp : p.length + 1 < n := by
    simp at hn
    omega
  rw [artinRepresentation, BraidGroup.lift_σ]
  refine DFunLike.congr_fun (f := (entries n (p ++ a :: b :: q)).comp
    (artinHom ⟨p.length, by omega⟩ ⟨p.length + 1, hp⟩)) (FreeGroup.ext_hom _ _ fun k => ?_) x
  rw [MonoidHom.comp_apply, artinHom, FreeGroup.lift_apply_of, artinFun, entries_of]
  split_ifs with h1 h2
  · subst h1
    simp [entries_of]
  · subst h2
    simp [entries_of]
  · rw [entries_of]
    rcases lt_trichotomy k.val p.length with h | h | h
    · rw [List.getD_append _ _ _ _ h, List.getD_append _ _ _ _ h]
    · exact absurd (Fin.ext h) h1
    · obtain ⟨m, hm⟩ : ∃ m, k.val = p.length + (m + 2) :=
        ⟨k - p.length - 2, by have := fun h => h2 (Fin.ext h); simp at this; omega⟩
      rw [hm, List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega),
        Nat.add_sub_cancel_left]
      rfl

/-- Lists of `n` group elements that reach each other by Hurwitz moves differ by the action of a braid on
`n` strands. -/
theorem exists_entries_artinRepresentation {n : ℕ} {l l' : List G} (h : HurwitzReach l l')
    (hl : l.length = n) : ∃ β : BraidGroup n, ∀ x : FreeGroup (Fin n),
      entries n l (artinRepresentation n β x) = entries n l' x := by
  refine GarsideBaxter.HurwitzReach.induction (h := h) (motive := fun l l' => l.length = n →
    ∃ β : BraidGroup n, ∀ x, entries n l (artinRepresentation n β x) = entries n l' x)
    (fun l _ => ⟨1, fun x => by rw [map_one]; rfl⟩) (fun p q a b hl => ⟨_, entries_σ p q a b hl⟩)
    (fun l l' hr h hl => ?_) (fun l l' l'' hr h h' hl => ?_) hl
  · obtain ⟨β, hβ⟩ := h (hr.length_eq.symm.trans hl)
    exact ⟨β⁻¹, fun x => by rw [← hβ, map_inv, MulAut.apply_inv_self]⟩
  · obtain ⟨β, hβ⟩ := h hl
    obtain ⟨γ, hγ⟩ := h' (hr.length_eq.trans hl)
    exact ⟨β * γ, fun x => by rw [map_mul, MulAut.mul_apply, hβ, hγ]⟩

/-- **Artin's theorem.** -/
theorem exists_artinRepresentation_eq {n : ℕ} (φ : FreeGroup (Fin n) →* FreeGroup (Fin n))
    (hφ : ∀ i, ∃ w j, φ (of i) = w * of j * w⁻¹)
    (hp : φ (List.ofFn of).prod = (List.ofFn of).prod) :
    ∃ β : BraidGroup n, ∀ x, artinRepresentation n β x = φ x := by
  have hL : List.ofFn of = (List.finRange n).map of := List.ofFn_eq_map
  have h1 : ∀ c ∈ List.ofFn fun i => φ (of i), FreeGroup.IsConjLetter c := fun c hc => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc
    obtain ⟨w, j, h⟩ := hφ i
    exact ⟨w, (j, true), h⟩
  have h2 : (List.ofFn fun i => φ (of i)).prod = ((List.finRange n).map of).prod := by
    rw [← hL, ← hp, map_list_prod, List.map_ofFn]
    rfl
  obtain ⟨Y, -, hY⟩ := FreeGroup.exists_hurwitzReach_of_prod_eq _ h1 _ h2
  have hY0 : Y = [] := by
    have hlen := hY.length_eq
    cases Y with
    | nil => rfl
    | cons y Y => simp at hlen
  subst hY0
  obtain ⟨β, hβ⟩ := exists_entries_artinRepresentation hY (n := n) (by simp)
  have h3 : entries n (List.ofFn fun i => φ (of i)) = φ := FreeGroup.ext_hom _ _ fun i => by
    rw [entries_of]
    simp
  have h4 : entries n ((List.finRange n).map of ++ [].flatMap fun y => [y, y⁻¹]) =
      MonoidHom.id (FreeGroup (Fin n)) := FreeGroup.ext_hom _ _ fun i => by
    rw [entries_of]
    simp
  refine ⟨β⁻¹, fun x => ?_⟩
  rw [h3, h4] at hβ
  have h5 := hβ (artinRepresentation n β⁻¹ x)
  rw [map_inv, MulAut.apply_inv_self] at h5
  rw [map_inv]
  exact h5.symm

end ComplementaryLemmas
