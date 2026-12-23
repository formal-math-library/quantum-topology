/-
Homeomorphisms of labelled complexes that are framed by the vertices and the bare lines.
-/
import Canon.Lemmas.DefectTQFT.Bord.Conical
import Canon.Lemmas.DefectTQFT.Bord.TopIso

/-!
# Homeomorphisms framed by vertices and bare lines

A homeomorphism of labelled complexes of dimension three is made piecewise linear near the vertices
and near the lines that meet no wall.  These are the notions for the first steps.

## Main definitions

* `DefectTQFT.StratifiedComplex.IsBareAt P x`: the point `x` lies in a line without walls.
* `DefectTQFT.StratifiedComplex.IsFramed h κ E`: the homeomorphism `h` respects the vertices and the
  edges without walls, and is linear near the vertices in `E`.
* `DefectTQFT.StratifiedComplex.IsStandardAt g v b v' b'`: the map `g` is linear on an edge and a
  cone near its midpoint.
-/

open Set Topology
open scoped unitInterval

universe u

namespace DefectTQFT.StratifiedComplex

/-- The point `x` lies in a line that meets no wall near `x`. -/
def IsBareAt {L : Fin 4 → Type u} {c : ℕ} (P : StratifiedComplex L c) (x : P.Space) : Prop :=
  ∃ y, P.labelAt x = some y ∧ (y.1 : ℕ) = 1 ∧
    ∀ t z, P.support x.1 ⊆ t → P.label t = some z → (z.1 : ℕ) ≠ 2

/-- The homeomorphism `h` takes the vertices to vertices by `κ`, the edges without walls to such
edges, and is linear on the simplices that meet `E`. -/
structure IsFramed {L : Fin 4 → Type u} {P Q : StratifiedComplex L 0} (h : P.Space ≃ₜ Q.Space)
    (κ : ℕ → ℕ) (E : Set ℕ) : Prop where
  labelAt_eq : ∀ x, Q.labelAt (h x) = P.labelAt x
  apply_vertex : ∀ x v, x.1 = Pi.single v 1 → (h x).1 = Pi.single (κ v) 1
  apply_edge : ∀ x, (P.support x.1).card = 2 → P.IsBareAt x →
    Q.support (h x).1 = (P.support x.1).image κ
  apply_star : ∀ x, (∃ v ∈ E, x.1 v ≠ 0) → (h x).1 = markPoint κ (P.support x.1) x.1

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P Q : StratifiedComplex L c}

/-- The map `g` takes the edge from `v` to `b` linearly to that from `v'` to `b'`, and near its
midpoint it is the cone from `v` on a map that is piecewise linear at `b`. -/
def IsStandardAt (g : P.Space → Q.Space) (v b v' b' : ℕ) : Prop :=
  ∃ φ : (P.link v).Space → (Q.link v').Space, ∀ z : (P.link v).Space, z.1 = Pi.single b 1 →
    (φ z).1 = Pi.single b' 1 ∧ IsPLAt φ z ∧ (∀ t, g (rayPoint z t) = rayPoint (φ z) t) ∧
      IsConicalNear g v v' φ z ⟨1 / 2, by norm_num, by norm_num⟩

end DefectTQFT.StratifiedComplex
