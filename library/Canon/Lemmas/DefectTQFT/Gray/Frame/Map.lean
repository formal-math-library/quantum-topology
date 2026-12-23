/-
Maps of space after frames.
-/
import Canon.Lemmas.DefectTQFT.Gray.Frame.Framed

/-!
# Maps of space after frames

A triangular map of space after a frame carries a normal form along: the picture, the part and
the places move with it, and the frame stays explicit.

## Main results

* `DefectTQFT.IsCellFrame.trans_planes`, `DefectTQFT.IsFrameNormal.map`.
-/

noncomputable section

open Set CategoryTheory

namespace DefectTQFT

universe u

variable {F Ψ : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} {lo hi lo' hi' : Fin 3 → ℝ}

/-- A triangular map that carries planes beyond a core to planes beyond another makes frames of
the one from frames of the other. -/
theorem IsCellFrame.trans_planes (h : IsCellFrame F lo hi) (hΨ : IsTriangular Ψ)
    (below : ∀ r i, r i < lo i → Ψ r i = Ψ (fun _ => r i) i ∧ Ψ r i < lo' i)
    (above : ∀ r i, hi i < r i → Ψ r i = Ψ (fun _ => r i) i ∧ hi' i < Ψ r i)
    (h' : ∀ i, lo' i < hi' i) : IsCellFrame (F.trans Ψ) lo' hi' where
  toIsTriangular := h.toIsTriangular.trans hΨ
  apply_zero q i hq := by
    show Ψ (F q) i = Ψ (F 0) i
    rw [(below _ i ((h.apply_zero q i hq).trans_lt (h.zero_lt i))).1,
      (below _ i (h.zero_lt i)).1, h.apply_zero q i hq]
  apply_one q i hq := by
    show Ψ (F q) i = Ψ (F 1) i
    rw [(above _ i ((h.lt_one i).trans_eq (h.apply_one q i hq).symm)).1,
      (above _ i (h.lt_one i)).1, h.apply_one q i hq]
  zero_lt i := (below _ i (h.zero_lt i)).2
  lt_one i := (above _ i (h.lt_one i)).2
  lo_lt := h'

variable {D : DefectData.{u} 3} {M N : DefectObj D} {f : M ⟶ N}
  {ψ : N.complex.Space → Fin 3 → ℝ} {ν : (Fin 3 → ℝ) → Mark D.Label}
  {G G' : (Fin 3 → ℝ) → Mark D.Label} {R R' : Set (Fin 3 → ℝ)}
  {π : M.complex.Space → Fin 3 → ℝ}

/-- A map of space after the frame carries a normal form along. -/
theorem IsFrameNormal.map (h : IsFrameNormal f ψ ν F lo hi G R π)
    (hF : IsCellFrame (F.trans Ψ) lo' hi') (hG : ∀ r, G' (Ψ r) = G r)
    (hR : ∀ r, Ψ r ∈ R' ↔ r ∈ R) :
    IsFrameNormal f ψ ν (F.trans Ψ) lo' hi' G' R' fun x => Ψ (π x) := by
  obtain ⟨δ, hn⟩ := h.normal
  refine ⟨hF, ⟨δ, ?_⟩, fun q hq => (hG (F q)).trans (h.boundary hq)⟩
  rw [show {q : Fin 3 → ℝ | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ (F.trans Ψ) q ∈ R'} =
      {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ F q ∈ R} from Set.ext fun q => and_congr_right' (hR (F q)),
    show (fun q => G' ((F.trans Ψ) q)) = fun q => G (F q) from funext fun q => hG (F q),
    show (fun x => (F.trans Ψ).symm (Ψ (π x))) = fun x => F.symm (π x) from funext fun x =>
      congrArg F.symm (Ψ.symm_apply_apply (π x))]
  exact hn

end DefectTQFT

end
