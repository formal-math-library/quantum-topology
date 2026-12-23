/-
Decorated cobordisms whose ends without points are read as other surfaces without points.
-/
import Canon.Lemmas.Bordism.Relabel
import Canon.Lemmas.CGP.EmptyCobordism
import Canon.Lemmas.CGP.EmptyEndChange
import Canon.Lemmas.CGP.EmptyUnion
import Canon.Lemmas.CGP.GluingMappingCylinder

/-!
# Relabelling ends without points

Any two decorated surfaces without points are diffeomorphic, so a decorated cobordism from one
of them is one from every other.  With its
other end read through the unit diffeomorphism it is its disjoint union with an empty decorated
cobordism.

## Main results

* `CGP.DecoratedSurface.exists_relabelling_of_isEmpty`: two surfaces without points.
* `CGP.DecoratedCobordism.isDisjointUnion_relabel_sumEmpty`,
  `CGP.DecoratedCobordism.isDisjointUnion_relabel_emptySum`: unions with an empty cobordism.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB RibbonGraphB Set TopologicalSpace

noncomputable section

namespace CGP

variable {r : ℕ} [NeZero r]

omit [NeZero r] in
/-- Two decorated surfaces without points have a diffeomorphism which carries the one decoration
to the other. -/
theorem DecoratedSurface.exists_relabelling_of_isEmpty (E E' : DecoratedSurface r)
    [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier] :
    ∃ e : E.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ E'.surface.carrier,
      E.surface.orientation.Preserves E'.surface.orientation e ∧
        MarkedPoint.map e '' E.marks = E'.marks ∧ (∀ i, e (E.base i) ∈ range E'.base) ∧
          relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 e
            E.cohomologyClass E'.cohomologyClass := by
  refine ⟨⟨Equiv.equivOfIsEmpty _ _, fun x => isEmptyElim x, fun x => isEmptyElim x⟩,
    fun x => isEmptyElim x, ?_, fun i => isEmptyElim (E.base i),
    ⟨⟨fun x => isEmptyElim x.1, continuous_of_discreteTopology⟩, fun x => isEmptyElim x.1,
      fun x => isEmptyElim x.1, (subsingleton_relativeCohomology_of_isEmpty ℤ _ _ _ 1).elim _ _⟩⟩
  rw [E.marks_eq_empty_of_isEmpty, E'.marks_eq_empty_of_isEmpty, image_empty]

namespace DecoratedCobordism

variable {E E₀ S S' T T' : DecoratedSurface r}

section Relabel

variable (e : E₀.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ E.surface.carrier)
  (he : E₀.surface.orientation.Preserves E.surface.orientation e)
  (hm : MarkedPoint.map e '' E₀.marks = E.marks) (hb : ∀ i, e (E₀.base i) ∈ range E.base)
  (hc : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 e
    E₀.cohomologyClass E.cohomologyClass)

/-- The class of a cobordism pulls back to that of its relabelling. -/
theorem isPullbackOn_id_relabelIn (W : DecoratedCobordism E S) :
    relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 id
      W.cohomologyClass (W.relabelIn e he hm hb hc).cohomologyClass := by
  have h : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 id
      (W.relabelIn e he hm hb hc).cohomologyClass W.cohomologyClass :=
    ⟨W.relabelInCompl e he hm, W.mapsTo_relabelInCompl e he hm hb, fun _ => rfl, rfl⟩
  refine h.symm continuous_id (fun _ => rfl)
    (fun y hy h' => hy ((W.support_relabelInGraph e he hm).le h')) ?_
  rintro y (⟨_, ⟨i, rfl⟩, hy⟩ | h')
  · obtain ⟨j, hj⟩ := DecoratedSurface.symm_base_mem_range hb i
    refine Or.inl ⟨E₀.base j, ⟨j, rfl⟩, ?_⟩
    show W.toBordismB.inEnd (e (E₀.base j)) = _
    rw [hj, e.apply_symm_apply]
    exact hy
  · exact Or.inr h'

/-- The class of a cobordism pulls back to that of its relabelling at the outgoing end. -/
theorem isPullbackOn_id_relabelOut (W : DecoratedCobordism S E)
    (f : E₀.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ E.surface.carrier)
    (hf : E₀.surface.orientation.Preserves E.surface.orientation f)
    (hm : MarkedPoint.map f '' E₀.marks = E.marks) (hb : ∀ i, f (E₀.base i) ∈ range E.base)
    (hc : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f
      E₀.cohomologyClass E.cohomologyClass) :
    relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 id
      W.cohomologyClass (W.relabelOut f hf hm hb hc).cohomologyClass := by
  have h : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 id
      (W.relabelOut f hf hm hb hc).cohomologyClass W.cohomologyClass :=
    ⟨W.relabelOutCompl f hf hm, W.mapsTo_relabelOutCompl f hf hm hb, fun _ => rfl, rfl⟩
  refine h.symm continuous_id (fun _ => rfl)
    (fun y hy h' => hy ((W.support_relabelOutGraph f hf hm).le h')) ?_
  rintro y (h' | ⟨_, ⟨i, rfl⟩, hy⟩)
  · exact Or.inl h'
  · exact Or.inr ⟨f.symm (E.base i), DecoratedSurface.symm_base_mem_range hb i,
      (congrArg W.toBordismB.outEnd (f.apply_symm_apply _)).trans hy⟩

end Relabel

section Union

variable [IsEmpty E.surface.carrier] [IsEmpty E₀.surface.carrier]
  [IsEmpty S'.surface.carrier]

/-- A decorated cobordism with its incoming end read as the union of two surfaces without points
and its outgoing end through the right unit diffeomorphism is its disjoint union with an empty
decorated cobordism. -/
theorem isDisjointUnion_relabel_sumEmpty (W : DecoratedCobordism E S)
    (O : DecoratedCobordism S' (DecoratedSurface.empty r)) [IsEmpty O.toBordismB.carrier]
    (hO : O.weight = 0)
    (e : (E.sum S').surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ E.surface.carrier)
    (he : (E.sum S').surface.orientation.Preserves E.surface.orientation e)
    (hm : MarkedPoint.map e '' (E.sum S').marks = E.marks)
    (hb : ∀ i, e ((E.sum S').base i) ∈ range E.base)
    (hc : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 e
      (E.sum S').cohomologyClass E.cohomologyClass) :
    W.IsDisjointUnion O
      ((W.relabelIn e he hm hb hc).relabelOut (ClosedOrientedManifold.sumEmpty S.surface)
        (ClosedOrientedManifold.preserves_sumEmpty S.surface)
        (DecoratedSurface.map_sumEmpty_image_marks S) (DecoratedSurface.sumEmpty_base_mem_range S)
        (DecoratedSurface.isPullbackOn_sumEmpty S)) := by
  set W' := W.relabelIn e he hm hb hc
  let ψ : (W.toBordismB.sum O.toBordismB).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯
      W.toBordismB.carrier := Diffeomorph.sumEmpty (𝓡∂ (2 + 1)) W.toBordismB.carrier ∞
  have : IsEmpty (E.surface.sum S'.surface).carrier :=
    inferInstanceAs (IsEmpty (E.sum S').surface.carrier)
  refine ⟨ψ, ⟨Manifold.Orientation.preserves_sumEmpty _ _,
    ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩, ⟨1, one_pos, ?_⟩⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨t, s | s⟩ -
    · rfl
    · exact isEmptyElim s
  · show W.graph.figure.1 = (W.graph.figure.map id).1 ∪ _
    rw [ManifoldFigure.map_id]
    refine (union_eq_left.2 ?_).symm
    rintro _ ⟨w, -, -⟩
    exact isEmptyElim w.1
  · show W.graph.figure.2 = (W.graph.figure.map id).2 ∪ _
    rw [ManifoldFigure.map_id]
    refine (union_eq_left.2 ?_).symm
    rintro _ ⟨w, -, -⟩
    exact isEmptyElim (w.1 ⟨(0, 0), by simp [unitSquare]⟩)
  · exact (W.isPullbackOn_id_relabelIn e he hm hb hc).trans
      (W'.isPullbackOn_id_relabelOut _ _ _ _ _)
  · exact ⟨⟨fun x => isEmptyElim x.1, continuous_of_discreteTopology⟩,
      fun x => isEmptyElim x.1, fun x => isEmptyElim x.1,
      (subsingleton_relativeCohomology_of_isEmpty ℤ _ _ _ 1).elim _ _⟩
  · show W.weight = W.weight + O.weight
    rw [hO, add_zero]

/-- A decorated cobordism with its incoming end read as the union of two surfaces without points
and its outgoing end through the left unit diffeomorphism is the disjoint union of an empty
decorated cobordism with it. -/
theorem isDisjointUnion_relabel_emptySum (W : DecoratedCobordism E S)
    (O : DecoratedCobordism S' (DecoratedSurface.empty r)) [IsEmpty O.toBordismB.carrier]
    (hO : O.weight = 0)
    (e : (S'.sum E).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ E.surface.carrier)
    (he : (S'.sum E).surface.orientation.Preserves E.surface.orientation e)
    (hm : MarkedPoint.map e '' (S'.sum E).marks = E.marks)
    (hb : ∀ i, e ((S'.sum E).base i) ∈ range E.base)
    (hc : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 e
      (S'.sum E).cohomologyClass E.cohomologyClass) :
    O.IsDisjointUnion W
      ((W.relabelIn e he hm hb hc).relabelOut (ClosedOrientedManifold.emptySum S.surface)
        (ClosedOrientedManifold.preserves_emptySum S.surface)
        (DecoratedSurface.map_emptySum_image_marks S) (DecoratedSurface.emptySum_base_mem_range S)
        (DecoratedSurface.isPullbackOn_emptySum S)) := by
  set W' := W.relabelIn e he hm hb hc
  let ψ : (O.toBordismB.sum W.toBordismB).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯
      W.toBordismB.carrier :=
    Diffeomorph.emptySum (𝓡∂ (2 + 1)) W.toBordismB.carrier O.toBordismB.carrier ∞
  have : IsEmpty (S'.surface.sum E.surface).carrier :=
    inferInstanceAs (IsEmpty (S'.sum E).surface.carrier)
  refine ⟨ψ, ⟨Manifold.Orientation.preserves_emptySum _ _,
    ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩, ⟨1, one_pos, ?_⟩⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨t, s | s⟩ -
    · exact isEmptyElim s
    · rfl
  · show W.graph.figure.1 = _ ∪ (W.graph.figure.map id).1
    rw [ManifoldFigure.map_id]
    refine (union_eq_right.2 ?_).symm
    rintro _ ⟨w, -, -⟩
    exact isEmptyElim w.1
  · show W.graph.figure.2 = _ ∪ (W.graph.figure.map id).2
    rw [ManifoldFigure.map_id]
    refine (union_eq_right.2 ?_).symm
    rintro _ ⟨w, -, -⟩
    exact isEmptyElim (w.1 ⟨(0, 0), by simp [unitSquare]⟩)
  · exact ⟨⟨fun x => isEmptyElim x.1, continuous_of_discreteTopology⟩,
      fun x => isEmptyElim x.1, fun x => isEmptyElim x.1,
      (subsingleton_relativeCohomology_of_isEmpty ℤ _ _ _ 1).elim _ _⟩
  · exact (W.isPullbackOn_id_relabelIn e he hm hb hc).trans
      (W'.isPullbackOn_id_relabelOut _ _ _ _ _)
  · show W.weight = O.weight + W.weight
    rw [hO, zero_add]

end Union

end DecoratedCobordism

end CGP
