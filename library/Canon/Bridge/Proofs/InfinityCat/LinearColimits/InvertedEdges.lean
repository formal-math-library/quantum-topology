import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Uniqueness.ColimitComparison
import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Good
import Canon.Lemmas.InfinityCat.ColimitHigher
import Canon.Lemmas.InfinityCat.EvalAtEdge
import Canon.Lemmas.InfinityCat.FunctorColimit
import Canon.Lemmas.InfinityCat.FunctorSmallColimits

/-!
# Colimits of functors inverting given edges

Let `Q` be a set of maps `X ⟶ E` that carry given edges of `X` to invertible edges, such that
every vertex of `X` is joined by such an edge to one in a set `S`.  A cocone in the full
subcategory on `Q` is a colimit cocone as soon as its values at the vertices in `S` are, and the
apex of a pointwise colimit again inverts the edges.

## Main results

* `InfinityCat.isInvertibleEdge_app_of_isColimitCocone_evalAt`: the apex inverts the edge.
* `InfinityCat.areNaturallyEquivalent_evalAt`: evaluations at the ends of an inverted edge agree.
* `InfinityCat.isColimitCocone_evalAt_of_forall_edge`: colimit values at `S` are enough.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X E L : SSet.{u}} [Quasicategory E]

/-- The apex of a cocone of maps with colimit values at both ends of an edge that the maps of the
diagram invert inverts it as well. -/
theorem isInvertibleEdge_app_of_isColimitCocone_evalAt {h : L ⊗ Δ[1] ⟶ (ihom X).obj E}
    {x : ((ihom X).obj E) _⦋0⦌} (hx : ι₁ ≫ h = SSet.const x) {k k' : X _⦋0⦌} (e : Edge k k')
    (hk : IsColimitCocone (h ≫ SSet.evalAt E k) ((SSet.evalAt E k).app _ x))
    (hk' : IsColimitCocone (h ≫ SSet.evalAt E k') ((SSet.evalAt E k').app _ x))
    (hl : ∀ l : L _⦋0⦌,
      IsInvertibleEdge (Edge.mk' ((homOfVertex ((ι₀ ≫ h).app _ l)).app _ e.edge))) :
    IsInvertibleEdge (Edge.mk' ((homOfVertex x).app _ e.edge)) := by
  let J : (L ⊗ Δ[1]) ⊗ Δ[1] ⟶ E := h ▷ Δ[1] ≫ evalAtEdge E e
  have hJ₀ : ι₀ ≫ J = h ≫ SSet.evalAt E k := by
    rw [ι₀_comp_assoc, ι₀_evalAtEdge]
  have hJ₁ : ι₁ ≫ J = h ≫ SSet.evalAt E k' := by
    rw [ι₁_comp_assoc, ι₁_evalAtEdge]
  have hinv : IsInvertibleTransformation (ι₀ ▷ Δ[1] ≫ J) := fun l => by
    refine isInvertibleEdge_of_edge_eq ?_ (hl l)
    change _ = SSet.yonedaEquiv
      (lift (SSet.const l) (𝟙 Δ[1]) ≫ ι₀ ▷ Δ[1] ≫ h ▷ Δ[1] ≫ evalAtEdge E e)
    rw [← comp_whiskerRight_assoc, lift_whiskerRight_assoc, const_comp]
    exact (component_evalAtEdge E e _).symm
  let ε : Edge ((SSet.evalAt E k).app _ x) ((SSet.evalAt E k').app _ x) :=
    Edge.mk ((homOfVertex x).app _ e.edge)
      ((δ_naturality_apply (homOfVertex x) (1 : Fin 2) e.edge).symm.trans
        ((congrArg ((homOfVertex x).app _) e.src_eq).trans (homOfVertex_app_app (𝟙 _) x k)))
      ((δ_naturality_apply (homOfVertex x) (0 : Fin 2) e.edge).symm.trans
        ((congrArg ((homOfVertex x).app _) e.tgt_eq).trans (homOfVertex_app_app (𝟙 _) x k')))
  refine isInvertibleEdge_of_edge_eq (f := ε) rfl
    (IsColimitCocone.isInvertibleEdge_of_transformation J (hJ₀ ▸ hk) (hJ₁ ▸ hk') hinv ε ?_)
  change ι₁ ▷ Δ[1] ≫ h ▷ Δ[1] ≫ evalAtEdge E e = _
  rw [← comp_whiskerRight_assoc, hx, show SSet.yonedaEquiv.symm ε.edge =
    lift (SSet.const x) (𝟙 Δ[1]) ≫ evalAtEdge E e from
      (SSet.yonedaEquiv.symm_apply_eq).2 (component_evalAtEdge E e x).symm, comp_lift_assoc,
    comp_const, Category.comp_id]
  refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ (whiskerRight_snd _ _))
  rw [whiskerRight_fst, lift_fst, comp_const]

variable {Q : Set (((ihom X).obj E) _⦋0⦌)}

omit [Quasicategory E] in
/-- In a full part of the maps out of `X`, evaluations at the ends of an edge that all of them
invert are naturally equivalent. -/
theorem areNaturallyEquivalent_evalAt {k k' : X _⦋0⦌} (e : Edge k k')
    (hQ : ∀ F ∈ Q, IsInvertibleEdge (Edge.mk' ((homOfVertex F).app _ e.edge))) :
    AreNaturallyEquivalent ((fullSubcomplex _ Q).ι ≫ SSet.evalAt E k)
      ((fullSubcomplex _ Q).ι ≫ SSet.evalAt E k') := by
  refine ⟨(fullSubcomplex _ Q).ι ▷ Δ[1] ≫ evalAtEdge E e,
    by rw [ι₀_comp_assoc, ι₀_evalAtEdge], by rw [ι₁_comp_assoc, ι₁_evalAtEdge], fun v => ?_⟩
  refine isInvertibleEdge_of_edge_eq ?_ (hQ v.1 ((vertex_mem_fullSubcomplex_iff _).1 v.2))
  change _ = SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ _)
  rw [lift_whiskerRight_assoc, const_comp]
  exact (component_evalAtEdge E e v.1).symm

/-- **A cocone of maps inverting given edges has colimit values everywhere if it has them at the
vertices of a set** to which every vertex is joined by such an edge. -/
theorem isColimitCocone_evalAt_of_forall_edge {S : Set (X _⦋0⦌)}
    (hS : ∀ k : X _⦋0⦌, ∃ k' ∈ S, ∃ e : Edge k k',
      ∀ F ∈ Q, IsInvertibleEdge (Edge.mk' ((homOfVertex F).app _ e.edge)))
    {c : L ⊗ Δ[1] ⟶ (fullSubcomplex ((ihom X).obj E) Q : SSet.{u})}
    {y : (fullSubcomplex ((ihom X).obj E) Q : SSet.{u}) _⦋0⦌} (hy : ι₁ ≫ c = SSet.const y)
    (hc : ∀ k ∈ S, IsColimitCocone ((c ≫ (fullSubcomplex _ Q).ι) ≫ SSet.evalAt E k)
      ((SSet.evalAt E k).app _ y.1)) (k : X _⦋0⦌) :
    IsColimitCocone ((c ≫ (fullSubcomplex _ Q).ι) ≫ SSet.evalAt E k)
      ((SSet.evalAt E k).app _ y.1) := by
  obtain ⟨k', hk', e, he⟩ := hS k
  rw [Category.assoc]
  exact (isColimitCocone_comp_iff_of_areNaturallyEquivalent
    (areNaturallyEquivalent_evalAt e he) hy).2 ((Category.assoc c _ _) ▸ hc k' hk')

/-- A cocone of maps inverting given edges is a colimit cocone if its values at the vertices of
such a set are. -/
theorem isColimitCocone_fullSubcomplex_of_forall_edge {S : Set (X _⦋0⦌)}
    (hS : ∀ k : X _⦋0⦌, ∃ k' ∈ S, ∃ e : Edge k k',
      ∀ F ∈ Q, IsInvertibleEdge (Edge.mk' ((homOfVertex F).app _ e.edge)))
    {c : L ⊗ Δ[1] ⟶ (fullSubcomplex ((ihom X).obj E) Q : SSet.{u})}
    {y : (fullSubcomplex ((ihom X).obj E) Q : SSet.{u}) _⦋0⦌} (hy : ι₁ ≫ c = SSet.const y)
    (hc : ∀ k ∈ S, IsColimitCocone ((c ≫ (fullSubcomplex _ Q).ι) ≫ SSet.evalAt E k)
      ((SSet.evalAt E k).app _ y.1)) : IsColimitCocone c y :=
  isColimitCocone_of_comp_fullSubcomplex_ι c y
    (isColimitCocone_of_evalAt (ι₁_comp_comp_eq_const _ hy)
      (isColimitCocone_evalAt_of_forall_edge hS hy hc))

end InfinityCat
