import Canon.CategoryTheory.Presentable.DGCategory.ProCompletion
import Canon.Lemmas.ComplementaryLemmas.ProLeftAdjoint.OrdinaryAdjoint
import Canon.Lemmas.ComplementaryLemmas.ProLeftAdjoint.Vertices
import Canon.Lemmas.InfinityCat.Filtered.LexElements

/-!
# Tests for left adjoints with values in pro-objects
-/

namespace SSet.ProCompletionSanity

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory
open ComplementaryLemmas.ProLeftAdjoint

/-- **Ordinary left adjoints.**  If `F` is left adjoint to `G`, then `F` followed by the inclusion of
`C'` in `Pro(C')` is a left adjoint of `G` with values in pro-objects. -/
theorem exists_leftAdjoint_of_adjunction {C' C'' : SSet.QCat.{u}} {F : C'' ⟶ C'} {G : C' ⟶ C''}
    (adj : InfinityCat.Adjunction F G) (P : ProCompletion.{w} C'.obj) :
    ∃ L : P.LeftAdjoint G.hom, L.functor = F.hom ≫ P.ι := by
  have := P.quasicategory
  obtain ⟨Φ, hΦ⟩ := ComplementaryLemmas.exists_isEquivalenceOver_comma_adjunction_comp adj
    P.fullyFaithful rfl
  exact ⟨⟨_, Φ, hΦ⟩, rfl⟩

/-- There is an arrow `L(x) ⟶ c` exactly if there is an arrow `x ⟶ G(c)`. -/
theorem nonempty_edge_iff {C' C'' : SSet.{u}} {P : ProCompletion.{w} C'} {G : C' ⟶ C''}
    (L : P.LeftAdjoint G) (x : C'' _⦋0⦌) (c : C' _⦋0⦌) :
    Nonempty (Edge (L.functor.app _ x) (P.ι.app _ c)) ↔ Nonempty (Edge x (G.app _ c)) := by
  obtain ⟨h, g, hg, -⟩ := L.isEquivalenceOver_transpose
  rw [← exists_vertex_comma_iff]
  refine Iff.trans ⟨?_, ?_⟩ (exists_vertex_comma_iff (𝟙 C'') G x c)
  · rintro ⟨v, hv⟩
    exact ⟨g.app _ v, (congrArg (fun φ => φ.app _ v) hg).trans hv⟩
  · rintro ⟨v, hv⟩
    exact ⟨L.transpose.app _ v, (congrArg (fun φ => φ.app _ v) h).trans hv⟩

/-- The inclusion of the source of an arrow in the ∞-category `0 ⟶ 1` has no left adjoint with
values in pro-objects: a pro-object of the point has an arrow to the point, but there is none from
`1` to `0`. -/
theorem isEmpty_leftAdjoint_source (P : ProCompletion.{w} (Δ[0] : SSet.{u})) :
    IsEmpty (P.LeftAdjoint (const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ (Δ[1] : SSet.{u}))) := by
  refine ⟨fun L => ?_⟩
  let one : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  obtain ⟨K, -, p, c, hK, -, hc⟩ := P.exists_isLimitCone (L.functor.app _ one)
  obtain ⟨k⟩ := nonempty_vertex_of_isCardinalFiltered Cardinal.aleph0_ne_zero hK
  obtain ⟨e⟩ := nonempty_edge_coneApex c (opObjEquiv k)
  rw [hc] at e
  obtain ⟨a⟩ := (nonempty_edge_iff L one (p.app _ (opObjEquiv k))).1 ⟨e⟩
  have h0 : stdSimplex.asOrderHom a.edge 0 = 1 :=
    congrArg (fun z : (Δ[1] : SSet.{u}) _⦋0⦌ => stdSimplex.asOrderHom z 0) a.src_eq
  have h1 : stdSimplex.asOrderHom a.edge 1 = 0 :=
    congrArg (fun z : (Δ[1] : SSet.{u}) _⦋0⦌ => stdSimplex.asOrderHom z 0)
      (a.tgt_eq.trans (const_app_vertex _ _))
  have h := (stdSimplex.asOrderHom a.edge).monotone (Fin.zero_le 1)
  rw [h0, h1] at h
  exact absurd h (by decide)

end SSet.ProCompletionSanity
