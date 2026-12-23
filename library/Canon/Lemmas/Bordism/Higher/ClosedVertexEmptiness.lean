/-
Emptiness of closed framed manifolds is constant on the path components of the framed bordisms.
-/
import Canon.Lemmas.Bordism.Higher.FramedEmptyBoundary
import Canon.Lemmas.Tangle.Higher.EmptyFibre

/-!
# Emptiness is constant along families of framed bordisms with empty boundary

A family of framed bordisms with empty boundary stays between its outer intervals, so it is
proper over the extended simplex and the parameters with a non-empty fibre are open and closed.
A family with one vertex of empty boundary has empty boundary throughout. Hence, in the path
component of a bordism with empty boundary, either every bordism is empty or none is.

## Main results

* `HigherBord.extendedFrGamma.graph_eq_empty_iff_of_map`: a family with empty boundary is empty
  exactly when a vertex of it is.
* `HigherBord.extendedFrGamma.hasEmptyBoundary_and_graph_eq_empty_iff`: having empty boundary and
  no points is constant on path components.
-/

universe w

open CategoryTheory Simplicial Opposite Bundle
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherBord.extendedFrGamma

variable {n m : ℕ} {M : (Fin (1 + n) → SimplexCategory)ᵒᵖ}

/-- An entry of a family with empty boundary is empty exactly when it is empty over a vertex. -/
theorem graph_eq_empty_iff_of_map {L : SimplexCategoryᵒᵖ}
    (p : (((extendedFrGamma.{w} n).obj m).obj M).obj L)
    (hp : HasEmptyBoundary n (extendedFrGamma.{w} n) m M L p) (v : L ⟶ op ⦋0⦌) (β : Fin m) :
    ((((extendedFrGamma.{w} n).obj m).obj M).map v p).down.1.2 β = ∅ ↔
      p.down.1.2 β = ∅ := by
  obtain ⟨r, hr⟩ := p.down.2.1
  obtain ⟨σ, hI, hG⟩ := hr β
  change GraphInf.map v.unop.toOrderHom ⁻¹' p.down.1.2 β = ∅ ↔ _
  refine ⟨fun h => ?_, fun h => by rw [h]; rfl⟩
  have hM : (σ.toPBordSimplex.spatial v.unop.toOrderHom).M = ∅ := by
    have e := (σ.spatial v.unop.toOrderHom).image_graphInf
    rw [σ.graphInf_spatial, hG, h, Set.image_empty] at e
    exact Set.image_eq_empty.1 e.symm
  have hout : ∀ x ∈ σ.M, ∀ i : Fin n, (σ.I i).b 0 x.2.2 ≤ x.2.1 i ∧
      x.2.1 i ≤ (σ.I i).a (Fin.last _) x.2.2 := by
    intro x hx i
    obtain ⟨z, hz, hzx⟩ : Total.toInf x ∈ (fun z : GraphInf (EuclideanSpace ℝ (Fin n))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n L.unop.len => z.1.1) ''
          p.down.1.2 β := by
      rw [← hG, σ.image_graphInf]
      exact ⟨x, hx, rfl⟩
    have h2 : z.1.1.2 = x.2 := congrArg Prod.snd hzx
    have hj := fun j => (hasEmptyBoundary_iff p).1 hp i j β z hz
    have hb := σ.subset_box x hx i
    rw [hI] at hb ⊢
    constructor
    · by_contra hlt
      exact hj 0 (by rw [h2]; exact ⟨hb.1, not_le.1 hlt⟩)
    · by_contra hlt
      exact hj (Fin.last _) (by rw [h2]; exact ⟨not_le.1 hlt, hb.2⟩)
  have hσ : σ.M = ∅ := σ.toPBordSimplex.M_eq_empty_of_forall_ne_of_between hout
    (ExtSimplex.map v.unop.toOrderHom (ExtSimplex.vertex 0)) fun x hx hxs => by
      have hmem : ((x.1, x.2.1, ExtSimplex.vertex 0) : Total r n _) ∈
          (σ.toPBordSimplex.spatial v.unop.toOrderHom).M := by
        change ((x.1, x.2.1, ExtSimplex.map v.unop.toOrderHom (ExtSimplex.vertex 0)) :
          Total r n _) ∈ σ.M
        rw [← hxs]
        exact hx
      rw [hM] at hmem
      exact hmem
  have e := σ.image_graphInf
  rw [hσ, Set.image_empty, Set.image_eq_empty, hG] at e
  exact e

/-- A family one of whose vertices has empty boundary has empty boundary. -/
theorem hasEmptyBoundary_of_map_vertex {L : SimplexCategory}
    (p : (((extendedFrGamma.{w} n).obj m).obj M) _⦋L.len⦌) (v : ⦋0⦌ ⟶ ⦋L.len⦌)
    (h : HasEmptyBoundary n (extendedFrGamma.{w} n) m M (op ⦋0⦌)
      ((((extendedFrGamma.{w} n).obj m).obj M).map v.op p)) :
    HasEmptyBoundary n (extendedFrGamma.{w} n) m M (op ⦋L.len⦌) p := by
  obtain ⟨⟨q, hq⟩, e⟩ :=
    (isComponentwiseMono_emptyBoundaryIncl (n := n) m M).2 ⦋L.len⦌ p v ⟨⟨_, h⟩, rfl⟩
  exact e ▸ hq

/-- Having empty boundary and no points is constant on the path components. -/
theorem hasEmptyBoundary_and_graph_eq_empty_iff
    {p q : (((extendedFrGamma.{w} n).obj m).obj M) _⦋0⦌} (h : SSet.π₀.mk p = SSet.π₀.mk q)
    (β : Fin m) :
    (HasEmptyBoundary n (extendedFrGamma.{w} n) m M (op ⦋0⦌) p ∧ p.down.1.2 β = ∅) ↔
      (HasEmptyBoundary n (extendedFrGamma.{w} n) m M (op ⦋0⦌) q ∧ q.down.1.2 β = ∅) := by
  have key : ∀ (s : (((extendedFrGamma.{w} n).obj m).obj M) _⦋1⦌) (v v' : ⦋0⦌ ⟶ ⦋1⦌),
      (HasEmptyBoundary n (extendedFrGamma.{w} n) m M (op ⦋0⦌)
          ((((extendedFrGamma.{w} n).obj m).obj M).map v.op s) ∧
        ((((extendedFrGamma.{w} n).obj m).obj M).map v.op s).down.1.2 β = ∅) →
      (HasEmptyBoundary n (extendedFrGamma.{w} n) m M (op ⦋0⦌)
          ((((extendedFrGamma.{w} n).obj m).obj M).map v'.op s) ∧
        ((((extendedFrGamma.{w} n).obj m).obj M).map v'.op s).down.1.2 β = ∅) := by
    intro s v v' hv
    have hs := hasEmptyBoundary_of_map_vertex (L := ⦋1⦌) s v hv.1
    exact ⟨hs.spatial v'.op, (graph_eq_empty_iff_of_map s hs v'.op β).2
      ((graph_eq_empty_iff_of_map s hs v.op β).1 hv.2)⟩
  have hgen := (SSet.π₀.mk_eq_mk_iff _ _).1 h
  induction hgen with
  | rel u u' e =>
    obtain ⟨e⟩ := e
    have h0 : (((extendedFrGamma.{w} n).obj m).obj M).map (SimplexCategory.δ 1).op e.edge = u :=
      e.src_eq
    have h1 : (((extendedFrGamma.{w} n).obj m).obj M).map (SimplexCategory.δ 0).op e.edge = u' :=
      e.tgt_eq
    constructor
    · intro hu
      exact Eq.subst (motive := fun x =>
          HasEmptyBoundary n (extendedFrGamma.{w} n) m M (op ⦋0⦌) x ∧ x.down.1.2 β = ∅) h1
        (key e.edge _ _ (Eq.subst (motive := fun x =>
          HasEmptyBoundary n (extendedFrGamma.{w} n) m M (op ⦋0⦌) x ∧ x.down.1.2 β = ∅) h0.symm hu))
    · intro hu
      exact Eq.subst (motive := fun x =>
          HasEmptyBoundary n (extendedFrGamma.{w} n) m M (op ⦋0⦌) x ∧ x.down.1.2 β = ∅) h0
        (key e.edge _ _ (Eq.subst (motive := fun x =>
          HasEmptyBoundary n (extendedFrGamma.{w} n) m M (op ⦋0⦌) x ∧ x.down.1.2 β = ∅) h1.symm hu))
  | refl u => exact Iff.rfl
  | symm u u' _ ih => exact (ih (SSet.π₀.mk_eq_mk_iff _ _ |>.2 (by assumption))).symm
  | trans u u' u'' h1 h2 ih1 ih2 =>
    exact (ih1 ((SSet.π₀.mk_eq_mk_iff _ _).2 h1)).trans (ih2 ((SSet.π₀.mk_eq_mk_iff _ _).2 h2))

end HigherBord.extendedFrGamma
