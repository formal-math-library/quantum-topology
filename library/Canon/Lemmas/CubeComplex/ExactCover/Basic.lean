/-
Hyperplanes cutting a convex set of vertices.
-/
import Canon.Lemmas.CubeComplex.Filling.Convex

/-!
# Hyperplanes cutting a set

A hyperplane cuts a set of vertices when the set has vertices on both its sides. A hyperplane
cutting a convex set is dual to an edge inside it, and those cutting a half carrier are those
crossing its hyperplane.
-/

namespace CubeComplex.HalfspaceSystem

variable {V P : Type*} (X : HalfspaceSystem V P)

/-- A hyperplane cuts a set when the set has vertices on both its sides. -/
def CutsSet (Y : Set V) (p : P) : Prop :=
  ∃ v ∈ Y, ∃ w ∈ Y, X.side p v ≠ X.side p w

variable {X}

/-- An edge at a point of a convex set across a hyperplane cutting the set lies in the set. -/
theorem IsConvex.mem_of_step {Y : Set V} (hY : X.IsConvex Y) {v w : V} {p : P} (hv : v ∈ Y)
    (hp : X.CutsSet Y p) (h : X.Step v p w) : w ∈ Y := by
  obtain ⟨a, ha, b, hb, hab⟩ := hp
  obtain ⟨c, hc, hvc⟩ : ∃ c ∈ Y, X.side p v ≠ X.side p c := by
    by_cases hva : X.side p v = X.side p a
    · exact ⟨b, hb, hva ▸ hab⟩
    · exact ⟨a, ha, hva⟩
  exact hY v hv c hc w fun q hq => (h.side_eq fun e => hvc (e ▸ hq)).symm

/-- The hyperplane of an edge in a set cuts it. -/
theorem Step.cutsSet {Y : Set V} {v w : V} {p : P} (h : X.Step v p w) (hv : v ∈ Y) (hw : w ∈ Y) :
    X.CutsSet Y p :=
  ⟨v, hv, w, hw, h.side_ne⟩

/-- A hyperplane cutting a convex set is dual to an edge inside it. -/
theorem CutsSet.exists_step {Y : Set V} (hY : X.IsConvex Y) {p : P} (h : X.CutsSet Y p) :
    ∃ v ∈ Y, ∃ w ∈ Y, X.Step v p w := by
  obtain ⟨a, ha, b, hb, hab⟩ := h
  obtain ⟨l, hl, hnd⟩ := exists_geodesic (X := X) a b
  obtain ⟨m, m', rfl⟩ := List.append_of_mem (hl.mem_of_side_ne hab)
  obtain ⟨c, hm, hc⟩ := hl.split
  cases hc with
  | @cons _ d _ _ _ hcd hd =>
    have hc' := isConvex_iff.1 hY a ha b hb c m (p :: m') hm (IsPath.cons hcd hd) hnd
    exact ⟨c, hc', d, hY.mem_of_step hc' ⟨a, ha, b, hb, hab⟩ hcd, hcd⟩

/-- A hyperplane cutting a half carrier crosses its hyperplane. -/
theorem crosses_of_cutsSet_carrierSide {p q : P} {b : Bool}
    (h : X.CutsSet (X.carrierSide p b) q) : X.Crosses p q := by
  obtain ⟨v, ⟨hv, v', hv'⟩, w, ⟨hw, w', hw'⟩, hne⟩ := h
  obtain ⟨l, hl, hnd⟩ := exists_geodesic (X := X) v w
  exact crosses_of_carrier hv' hw' (hv.trans hw.symm) hl hnd (hl.mem_of_side_ne hne)

/-- A hyperplane crossing another one at a vertex of its half carrier cuts that half carrier. -/
theorem cutsSet_carrierSide_of_crosses {p q : P} {b : Bool} {v w : V}
    (hv : v ∈ X.carrierSide p b) (hvw : X.Step v q w) (hpq : X.Crosses p q) :
    X.CutsSet (X.carrierSide p b) q := by
  obtain ⟨hb, v', hv'⟩ := hv
  obtain ⟨x, -, hxw⟩ := exists_step_square hv'.symm hvw hpq
  exact ⟨v, ⟨hb, v', hv'⟩, w, ⟨(hvw.side_eq hpq.ne).symm.trans hb, x, hxw.symm⟩, hvw.side_ne⟩

end CubeComplex.HalfspaceSystem
