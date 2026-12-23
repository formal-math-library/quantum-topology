/-
The code formed by some of the connected pieces of a diagram code.
-/
import Canon.Lemmas.Diagram.Raw.Flows

/-!
# Restriction of a code to some of its pieces

Let `e` number some of the crossings of a code `D`, and assume that the arcs leaving these
crossings end at these crossings.  Then the crossings numbered by `e`, with their arcs and their
overcrossings, form a code `D.restrictPieces e he`, without loops.  It is planar: a flow on it,
extended by zero, is a flow on `D`, and the restriction of a face potential of the extension is a
face potential.

* `Diagram.PD.restrictPieces`: the code formed by these crossings.
* `Diagram.PD.restrictDart_edge`: its arcs are the arcs of `D`.
-/

namespace Diagram

namespace PD

variable (D : PD) {k : ℕ} (e : Fin k ↪ D.Crossing)

/-- The dart of `D` with the position of a dart at a numbered crossing. -/
def restrictDart (d : Fin k × ZMod 4) : D.Dart := (e d.1, d.2)

/-- Different darts at the numbered crossings are different darts of the code. -/
theorem restrictDart_injective : Function.Injective (D.restrictDart e) := fun _ _ h =>
  Prod.ext (e.injective (congrArg Prod.fst h)) (congrArg Prod.snd h :)

/-- A dart at a numbered crossing is the position of a dart at a number. -/
theorem exists_restrictDart_iff (d : D.Dart) :
    (∃ d', D.restrictDart e d' = d) ↔ ∃ j, e j = d.1 :=
  ⟨fun ⟨d', h⟩ => ⟨d'.1, congrArg Prod.fst h⟩, fun ⟨j, h⟩ => ⟨(j, d.2), Prod.ext h rfl⟩⟩

variable (he : ∀ j i, ∃ j', e j' = (D.edge (e j, i)).1)

/-- The arcs at the numbered crossings, on their numbers. -/
noncomputable def restrictEdge (d : Fin k × ZMod 4) : Fin k × ZMod 4 :=
  ((he d.1 d.2).choose, (D.edge (e d.1, d.2)).2)

/-- The arcs of the restriction are the arcs of the code. -/
theorem restrictDart_restrictEdge (d : Fin k × ZMod 4) :
    D.restrictDart e (D.restrictEdge e he d) = D.edge (D.restrictDart e d) :=
  Prod.ext (he d.1 d.2).choose_spec rfl

/-- Following an arc at the numbered crossings twice returns to its first end. -/
theorem restrictEdge_restrictEdge (d : Fin k × ZMod 4) :
    D.restrictEdge e he (D.restrictEdge e he d) = d :=
  D.restrictDart_injective e
    (by rw [restrictDart_restrictEdge, restrictDart_restrictEdge, D.edge_edge])

/-- The two ends of an arc at the numbered crossings are different. -/
theorem restrictEdge_ne (d : Fin k × ZMod 4) : D.restrictEdge e he d ≠ d := fun h => by
  have h' := congrArg (D.restrictDart e) h
  rw [restrictDart_restrictEdge] at h'
  exact D.edge_ne _ h'

/-- The arcs at the numbered crossings satisfy Euler's formula for the sphere. -/
theorem isPlanarPairing_restrictEdge : IsPlanarPairing (D.restrictEdge e he) := by
  refine ⟨D.restrictEdge_restrictEdge e he,
    faceCount_eq_of_flows _ _ (D.restrictEdge_ne e he) fun z hz hc => ?_⟩
  classical
  have hinj := D.restrictDart_injective e
  have hmem : ∀ d : D.Dart, (∃ d', D.restrictDart e d' = D.edge d) →
      ∃ d', D.restrictDart e d' = d := by
    rintro d ⟨d', hd'⟩
    exact ⟨D.restrictEdge e he d', by rw [restrictDart_restrictEdge, hd', D.edge_edge]⟩
  let z' : D.Dart → ℤ := Function.extend (D.restrictDart e) z fun _ => 0
  have hz' : ∀ d, z' (D.edge d) = -z' d := by
    intro d
    by_cases h : ∃ d', D.restrictDart e d' = d
    · obtain ⟨d', rfl⟩ := h
      rw [← restrictDart_restrictEdge D e he]
      simp only [z', hinj.extend_apply]
      exact hz d'
    · simp only [z', Function.extend_apply' _ _ _ h,
        Function.extend_apply' _ _ _ fun h' => h (hmem d h'), neg_zero]
  have hc' : ∀ c, ∑ i : ZMod 4, z' (c, i) = 0 := by
    intro c
    by_cases h : ∃ j, e j = c
    · obtain ⟨j, rfl⟩ := h
      rw [← hc j]
      exact Finset.sum_congr rfl fun i _ => hinj.extend_apply z (fun _ => 0) (j, i)
    · exact Finset.sum_eq_zero fun i _ =>
        Function.extend_apply' z (fun _ => 0) (c, i) fun h' => h
          ((D.exists_restrictDart_iff e (c, i)).1 h')
  obtain ⟨g, hg, hzg⟩ := exists_flow_potential D.edge D.edge_edge D.edge_ne
    ((isPlanarPairing_iff D.edge_edge).1 D.planar.out) z' hz' hc'
  refine ⟨fun d => g (D.restrictDart e d), fun d => ?_, fun d => ?_⟩
  · have := hg (D.restrictDart e d)
    rw [← restrictDart_restrictEdge D e he] at this
    exact this
  · have := hzg (D.restrictDart e d)
    simp only [z', hinj.extend_apply] at this
    rw [this]
    simp only [restrictDart_restrictEdge]

/-- The code formed by the numbered crossings, whose arcs end at numbered crossings: it has their
arcs and their overcrossings and no component without crossings. -/
noncomputable def restrictPieces : PD where
  numCrossings := k
  edge := D.restrictEdge e he
  edge_edge := D.restrictEdge_restrictEdge e he
  edge_ne := D.restrictEdge_ne e he
  isOver d := D.isOver (D.restrictDart e d)
  isOver_rot c i := D.isOver_rot (e c) i
  loops := 0
  planar := ⟨D.isPlanarPairing_restrictEdge e he⟩

/-- An arc of the restriction, among the arcs of the code. -/
theorem restrictDart_edge (d : (D.restrictPieces e he).Dart) :
    D.restrictDart e ((D.restrictPieces e he).edge d) = D.edge (D.restrictDart e d) :=
  D.restrictDart_restrictEdge e he d

end PD

end Diagram
