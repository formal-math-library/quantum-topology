/-
The triple of three families of circles on the surface of a pointed diagram.
-/
import Canon.Lemmas.FloerAnalysis.ISO.WitnessedSegments
import Canon.FloerAnalysis.MultiDiagram

/-!
# The triple of a move

Three families of circles of a pointed diagram that cross in pairs, with no point on all three,
form a triple diagram on its surface with its basepoints.

## Main results

* `FarFloer.Signs.moveTriple`: the triple.
-/

open Set Manifold3 HeegaardFloer FloerAnalysis FloerAnalysis.Isotopy

noncomputable section

namespace FarFloer.Signs

/-- **The triple of three families** on the surface of a pointed diagram. -/
abbrev moveTriple {D : PointedDiagram} {a b c : Fin D.d → Circle → D.Surface}
    (ha : IsDiagramFamily D a) (hb : IsDiagramFamily D b) (hc : IsDiagramFamily D c)
    (hab : CurveFamily.Crosses a b) (hbc : CurveFamily.Crosses b c)
    (hac : CurveFamily.Crosses a c)
    (h3 : circleSet a ∩ circleSet b ∩ circleSet c = ∅) : MultiDiagram 3 where
  two_le := by norm_num
  genus := D.genus
  k := D.k
  d := D.d
  d_add_one := D.d_add_one
  d_pos := D.d_pos
  Surface := D.Surface
  isOfType := D.isOfType
  curve := ![a, b, c]
  w := D.w
  curve_isSmoothEmbedding :=
    Fin.cases ha.isSmoothEmbedding
      (Fin.cases hb.isSmoothEmbedding (Fin.cases hc.isSmoothEmbedding nofun))
  curve_disjoint :=
    Fin.cases ha.disjoint (Fin.cases hb.disjoint (Fin.cases hc.disjoint nofun))
  transverse i j hij := by
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact hab
      | exact hbc
      | exact hac
      | exact crosses_swap hab
      | exact crosses_swap hbc
      | exact crosses_swap hac
  no_triple_point i j l hij hjl hil m m' m'' := by
    refine eq_empty_of_forall_notMem fun x ⟨⟨hi, hj⟩, hl⟩ => ?_
    have hall : ∀ r : Fin 3, x ∈ circleSet (![a, b, c] r) := fun r => by
      rcases (by omega : r = i ∨ r = j ∨ r = l) with rfl | rfl | rfl
      exacts [mem_iUnion.2 ⟨m, hi⟩, mem_iUnion.2 ⟨m', hj⟩, mem_iUnion.2 ⟨m'', hl⟩]
    exact h3.le ⟨⟨hall 0, hall 1⟩, hall 2⟩
  w_injective := D.w_injective
  w_notMem m :=
    Fin.cases (ha.w_notMem m) (Fin.cases (hb.w_notMem m) (Fin.cases (hc.w_notMem m) nofun))
  component := Fin.cases ha.component (Fin.cases hb.component (Fin.cases hc.component nofun))

end FarFloer.Signs

end
