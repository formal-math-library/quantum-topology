import Canon.FoamCategories.Webster.Proofs.RedStrip.BlockReflection

/-!
# Crossings with a red strand turned upside down

Turned upside down, a black strand that passes a red one towards the left passes it towards the right,
and the triples at the bottom and at the top are exchanged.
-/

namespace FurtherNotions

open FloerLinks.Webster.RedStrip KLR

universe u

variable {I : Type u} {l : ℕ} {lam' : Fin l → I → ℕ} {ν : Multiset I} (lam'' : Fin l → I → ℕ)
  (m : Fin l) (s t : StendhalTriple lam' ν)

/-- A crossing towards the right turns into one towards the left. -/
theorem flipPiece_right : flipPiece lam'' (Sum.inl (StendhalDiagram.right m s t)) =
    Sum.inl (StendhalDiagram.left m (s.relabel lam'') (t.relabel lam'')) :=
  rfl

/-- A crossing towards the left turns into one towards the right. -/
theorem flipPiece_left : flipPiece lam'' (Sum.inl (StendhalDiagram.left m s t)) =
    Sum.inl (StendhalDiagram.right m (s.relabel lam'') (t.relabel lam'')) :=
  rfl

end FurtherNotions
