/-
A code cut into slices is drawn from the bottom to the top.
-/
import Canon.Lemmas.Checks.PlanarTangleCode.Pieces
import Canon.Lemmas.FoamCategories.Sl2.Slicing

/-!
# Slices are drawn

A code cut into slices with one minimum, maximum or crossing each (`FoamCat.Slice`) is drawn by
putting the slices on top of each other.  Further strands run upwards on the right of the slices;
in the end they are joined with the last strands on the top line.

## Main results

* `Checks.PlanarTangleCode.isDrawn_of_slice`: slices with strands on their right.
* `Checks.PlanarTangleCode.IsDrawn.close`: strands are bent to the right and downwards.
-/

open Set TangleB

namespace Checks.PlanarTangleCode

variable {n : ℕ} {edge : Fin n × ZMod 4 → Fin n × ZMod 4} {out front : Fin n × ZMod 4 → Bool}
  {cs ds : List (Fin n)} {B X Y Z₁ Z₂ : List (Fin n × ZMod 4)}

/-- A piece is put on neighbouring strands. -/
theorem IsDrawn.put (hee : ∀ x, edge (edge x) = x) (hout : ∀ x, out (edge x) = !out x)
    (h : IsDrawn edge out front cs B (X ++ (Z₁ ++ Y)))
    (hp : IsDrawn edge out front ds (Z₁.map edge) Z₂) :
    IsDrawn edge out front (ds ++ cs) B (X ++ (Z₂ ++ Y)) := by
  have h' := (isDrawn_strands (front := front) hee hout X).beside
    (hp.beside (isDrawn_strands hee hout Y))
  rw [List.append_nil, List.nil_append] at h'
  exact h.stack hee hout (by simpa using h')

/-- **Slices are drawn**, with further strands on their right. -/
theorem isDrawn_of_slice {isOver : Fin n × ZMod 4 → Bool} {w : List (List Diagram.Elementary)}
    {M : List ((Fin n × ZMod 4) × Bool)} (hee : ∀ x, edge (edge x) = x)
    (hout : ∀ x, out (edge x) = !out x) (h : FoamCat.Slice edge isOver w cs M)
    (hopp : ∀ c ∈ cs, ∀ i, out (c, i + 2) = !out (c, i)) (V : List (Fin n × ZMod 4)) :
    IsDrawn edge out front cs (V.map edge) (M.map Prod.fst ++ V) := by
  induction h with
  | nil => exact isDrawn_strands hee hout V
  | strands _ ih => exact ih hopp
  | birth p _ ih =>
    have h' := ih hopp
    rw [List.map_append, List.append_assoc] at h'
    simpa using h'.put hee hout (Z₁ := []) (isDrawn_cup hee hout p)
  | death p b _ ih =>
    have h' := ih hopp
    rw [List.map_append, List.append_assoc] at h'
    have h'' := h'.put hee hout (Z₁ := [p, edge p])
      (by simpa [hee] using isDrawn_cap hee hout (edge p))
    simpa using h''
  | crossing c i b b' _ ih =>
    have h' := ih fun c hc => hopp c (List.mem_cons_of_mem _ hc)
    rw [List.map_append, List.append_assoc] at h'
    have h'' := h'.put hee hout (Z₁ := [(c, i), (c, i + 1)])
      (by simpa using isDrawn_crossing hee hout (hopp c List.mem_cons_self) i)
    simpa using h''

/-- Strands on the top line are bent to the right and downwards. -/
theorem IsDrawn.close (hee : ∀ x, edge (edge x) = x) (hout : ∀ x, out (edge x) = !out x)
    (U : List (Fin n × ZMod 4)) (h : IsDrawn edge out front cs B (X ++ (U.reverse ++ U.map edge))) :
    IsDrawn edge out front cs B X := by
  induction U with
  | nil => simpa using h
  | cons u U ih =>
    refine ih ?_
    have h' : IsDrawn edge out front cs B ((X ++ U.reverse) ++ ([u, edge u] ++ U.map edge)) := by
      simpa using h
    have h'' := h'.put hee hout (Z₂ := []) (by simpa [hee] using isDrawn_cap hee hout (edge u))
    simpa using h''

end Checks.PlanarTangleCode
