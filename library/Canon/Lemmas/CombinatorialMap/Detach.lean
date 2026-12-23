import Canon.Lemmas.CombinatorialMap.Surgery
import Canon.Lemmas.Diagram.Detach

/-!
# Face potentials after cutting a pair out of the edges

The operation `Diagram.detach α x y` on a pairing makes `x` and `y` partners and joins their
former partners.  When `y` follows `x` about a vertex of a combinatorial map with face
potentials, the map with the edges `Diagram.detach α x y`, or `Diagram.detach α y x`, and with
`x`, `y` taken out of the turn about their vertex has face potentials:
`CombinatorialMapB.HasPotentials.detach` and `CombinatorialMapB.HasPotentials.detach_symm`.
These are `CombinatorialMapB.HasPotentials.cut_pair` with the values of `Diagram.detach` filled
in.
-/

open Equiv

namespace CombinatorialMapB

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Cutting out two darts `x`, `y` that follow each other about a vertex, the edges of the new
map being `Diagram.detach α x y`. -/
theorem HasPotentials.detach {σ α α' : Perm D} (h : HasPotentials σ α)
    (hα : ∀ d, α (α d) = d) (hα' : ∀ d, α d ≠ d) {w x y : D} (hxy : x ≠ y) (hw : σ w = x)
    (hσ : σ x = y) (h' : ∀ d, α' d = Diagram.detach α x y d) :
    HasPotentials (σ * swap w y) α' := by
  have hinv : ∀ d, α' (α' d) = d := fun d => by rw [h', h', Diagram.detach_detach hα]
  have hx : α' x = y := by rw [h', Diagram.detach_left hα hα' hxy]
  have hy : α' y = x := by rw [h', Diagram.detach_right hα' hxy]
  have hpx : α' (α x) = α y := by rw [h', Diagram.detach_partner hα hα' hxy]
  have hpy : α' (α y) = α x := by rw [← hpx, hinv]
  refine h.cut_pair hα hα' hxy hw hσ hx hy (fun _ => hpx) (fun _ => hpy) fun d h1 h2 h3 h4 => ?_
  rw [h']
  exact Diagram.detach_of_pair hα rfl h1 (fun e => h3 (by rw [← e, hα])) h2
    (fun e => h4 (by rw [← e, hα]))

/-- Cutting out two darts `x`, `y` that follow each other about a vertex, the edges of the new
map being `Diagram.detach α y x`. -/
theorem HasPotentials.detach_symm {σ α α' : Perm D} (h : HasPotentials σ α)
    (hα : ∀ d, α (α d) = d) (hα' : ∀ d, α d ≠ d) {w x y : D} (hxy : x ≠ y) (hw : σ w = x)
    (hσ : σ x = y) (h' : ∀ d, α' d = Diagram.detach α y x d) :
    HasPotentials (σ * swap w y) α' := by
  have hinv : ∀ d, α' (α' d) = d := fun d => by rw [h', h', Diagram.detach_detach hα]
  have hx : α' x = y := by rw [h', Diagram.detach_right hα' hxy.symm]
  have hy : α' y = x := by rw [h', Diagram.detach_left hα hα' hxy.symm]
  have hpy : α' (α y) = α x := by rw [h', Diagram.detach_partner hα hα' hxy.symm]
  have hpx : α' (α x) = α y := by rw [← hpy, hinv]
  refine h.cut_pair hα hα' hxy hw hσ hx hy (fun _ => hpx) (fun _ => hpy) fun d h1 h2 h3 h4 => ?_
  rw [h']
  exact Diagram.detach_of_pair hα rfl h2 (fun e => h4 (by rw [← e, hα])) h1
    (fun e => h3 (by rw [← e, hα]))

end CombinatorialMapB
