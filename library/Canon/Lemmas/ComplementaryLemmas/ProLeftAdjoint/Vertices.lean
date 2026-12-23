import Canon.Lemmas.InfinityCat.CommaCylinder
import Canon.Lemmas.InfinityCat.Limits.ConeSpace
import Canon.Lemmas.InfinityCat.MapEdges

/-!
# Vertices of comma objects and legs of cones

A vertex of a comma object `p ↓ q` over a pair `(e, f)` is an edge from `p e` to `q f`, and a cone
has an edge from its apex to each value of the diagram.

## Main results

* `ComplementaryLemmas.ProLeftAdjoint.exists_vertex_comma_iff`
* `ComplementaryLemmas.ProLeftAdjoint.nonempty_edge_coneApex`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace ComplementaryLemmas.ProLeftAdjoint

/-- There is a vertex of the comma object `p ↓ q` over `(e, f)` exactly if there is an edge from
`p e` to `q f`. -/
theorem exists_vertex_comma_iff {E F B : SSet.{u}} (p : E ⟶ B) (q : F ⟶ B) (e : E _⦋0⦌)
    (f : F _⦋0⦌) :
    (∃ v : (comma p q) _⦋0⦌, (comma.toProd p q).app _ v = (e, f)) ↔
      Nonempty (Edge (p.app _ e) (q.app _ f)) := by
  constructor
  · rintro ⟨v, hv⟩
    let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    let φ : (Δ[0] : SSet.{u}) ⟶ comma p q := SSet.const v
    have hφ : (comma.toProd p q).app _ (φ.app _ pt) = (e, f) :=
      (congrArg _ (SSet.const_app_vertex v pt)).trans hv
    have c := MapEdge.component (commaCylinder φ) (ι₀_commaCylinder φ)
      (ι₁_commaCylinder φ) pt
    exact ⟨c.ofEq (congrArg (fun z => p.app _ z.1) hφ) (congrArg (fun z => q.app _ z.2) hφ)⟩
  · rintro ⟨a⟩
    obtain ⟨φ, -, hφ⟩ := exists_commaCylinder_eq (p := p) (q := q) (T := Δ[0])
      (lift (SSet.const e) (SSet.const f)) (snd _ _ ≫ SSet.yonedaEquiv.symm a.edge)
      (by rw [ι₀_snd_yonedaEquiv_symm, a.src_eq, lift_fst_assoc, const_comp])
      (by rw [ι₁_snd_yonedaEquiv_symm, a.tgt_eq, lift_snd_assoc, const_comp])
    let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    exact ⟨φ.app _ pt, (congrArg (fun ψ => ψ.app _ pt) hφ).trans
      (Prod.ext (SSet.const_app_vertex e pt) (SSet.const_app_vertex f pt))⟩

/-- A cone has an edge from its apex to each value of the diagram. -/
theorem nonempty_edge_coneApex {K X : SSet.{u}} {p : K ⟶ X} (c : (coneSpace p) _⦋0⦌)
    (k : K _⦋0⦌) : Nonempty (Edge (coneApex c) (p.app _ k)) :=
  ⟨(MapEdge.component (coneCylinder c) (ι₀_coneCylinder c) (ι₁_coneCylinder c) k).ofEq
    (SSet.const_app_vertex _ _) rfl⟩

end ComplementaryLemmas.ProLeftAdjoint
