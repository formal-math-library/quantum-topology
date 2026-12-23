import Canon.Bridge.Proofs.SpinModular.Link.WeightedValue
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedReversal
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Modular.ColourInvariance

/-!
# Reversed loops beside a graph of loops

A graph without edges and coupons, with coloured loops added, is the empty graph with all these
loops, so its value is the evaluation of a numbered diagram. Hence a loop may be run backwards if
its colour is replaced by the dual, and with the dimensions as weights the values do not see the
directions of the added loops.

## Main results

* `Canon.RibbonValue.withLoops_isIsotopic_loops`
* `Canon.RibbonValue.value_withLoops_reverse`
* `Canon.RibbonValue.valueWithLoops_reverse`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold ContDiff

namespace Canon.RibbonValue

open Skein.RibbonLevel Skein.WritheForm SlicedTangle

universe w v u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

section Graph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The loops of a graph as a framed link. -/
abbrev loopsOf (G : ClosedGraph C) : FramedLink (𝓡 3) E3 :=
  ⟨G.1.numLoops, G.1.loop, G.1.isFramedLinkBand⟩

/-- The loops of a graph lie in the points of the graph. -/
theorem image_loopsOf_subset (G : ClosedGraph C) : (loopsOf G).image ⊆ G.1.image := by
  intro x hx
  obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hx
  exact .inl (mem_iUnion.2 ⟨.inl i, t, trivial, rfl⟩)

/-- Loops added to a graph of loops give the loops of both beside the empty graph. -/
theorem withLoops_isIsotopic_loops (G : ClosedGraph C) (hE : G.1.numEdges = 0)
    (hP : G.1.numCoupons = 0) (L U : FramedLink (𝓡 3) E3)
    (e : Fin L.numComponents ⊕ Fin G.1.numLoops ≃ Fin U.numComponents)
    (hl : ∀ i, U.band (e (.inl i)) = L.band i) (hr : ∀ j, U.band (e (.inr j)) = G.1.loop j)
    (c : Fin L.numComponents → C) (hd : Disjoint L.image G.1.image) :
    (withLoops G L c hd).IsIsotopic
      (withLoops (emptyGraph C) U (Sum.elim c G.1.loopColour ∘ e.symm)
        (disjoint_emptyGraph U)) := by
  have hE' : IsEmpty (Fin G.1.numEdges) := by rw [hE]; infer_instance
  have hP' : IsEmpty (Fin G.1.numCoupons) := by rw [hP]; infer_instance
  refine .rel _ _ (ClosedEmbeddedRibbonGraph.IsotopyStep.of_hasPieces ?_)
  refine ⟨(finSumFinEquiv.symm.trans e).trans
      (finCongr (show U.numComponents = U.numComponents + 0 from rfl)),
    finCongr (show 0 + G.1.numEdges = 0 + 0 by rw [hE]),
    finCongr (show 0 + G.1.numCoupons = 0 + 0 by rw [hP]),
    fun i => ?_, fun i => ?_, fun i => ?_, fun i t => ?_, fun i t _ => ?_, fun i p _ => ?_⟩
  · show Fin.append (Sum.elim c G.1.loopColour ∘ e.symm) _
      (Fin.castAdd 0 (e (finSumFinEquiv.symm i))) = Fin.append c G.1.loopColour i
    refine (Fin.append_left (Sum.elim c G.1.loopColour ∘ e.symm) _ _).trans ?_
    rw [comp_apply, Equiv.symm_apply_apply]
    change Fin (L.numComponents + G.1.numLoops) at i
    induction i using Fin.addCases with
    | left i =>
      rw [finSumFinEquiv_symm_apply_castAdd]
      exact (Fin.append_left c G.1.loopColour i).symm
    | right i =>
      rw [finSumFinEquiv_symm_apply_natAdd]
      exact (Fin.append_right c G.1.loopColour i).symm
  · exact isEmptyElim (α := Fin G.1.numEdges) (Fin.cast (Nat.zero_add _) i)
  · exact isEmptyElim (α := Fin G.1.numCoupons) (Fin.cast (Nat.zero_add _) i)
  · show Fin.append U.band _ (Fin.castAdd 0 (e (finSumFinEquiv.symm i))) t =
      Fin.append L.band G.1.loop i t
    refine (congrFun (Fin.append_left U.band _ _) t).trans ?_
    change Fin (L.numComponents + G.1.numLoops) at i
    induction i using Fin.addCases with
    | left i =>
      rw [finSumFinEquiv_symm_apply_castAdd, hl i]
      exact (congrFun (Fin.append_left L.band G.1.loop i) t).symm
    | right i =>
      rw [finSumFinEquiv_symm_apply_natAdd, hr i]
      exact (congrFun (Fin.append_right L.band G.1.loop i) t).symm
  · exact isEmptyElim (α := Fin G.1.numEdges) (Fin.cast (Nat.zero_add _) i)
  · exact isEmptyElim (α := Fin G.1.numCoupons) (Fin.cast (Nat.zero_add _) i)

end Graph

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C]

/-- **A loop run backwards in the dual colour keeps the value** beside a graph of loops. -/
theorem value_withLoops_reverse [Preadditive C] [Linear k C] [MonoidalCategory C]
    [RightRigidCategory C] [BraidedCategory C] [RibbonCategory C] [HasScalarEnd_o k (𝟙_ C)]
    (G : ClosedGraph C) (hE : G.1.numEdges = 0) (hP : G.1.numCoupons = 0)
    (L : SpatialFramedLink) (s : Fin L.numComponents → Bool) (c c' : Fin L.numComponents → C)
    (e : ∀ i, Nonempty (c i ≅ bif s i then ((c' i)ᘁ : C) else c' i))
    (hd : Disjoint L.toFramedLink.image G.1.image)
    (hd' : Disjoint (L.reverseComponents s).toFramedLink.image G.1.image) :
    value k (withLoops G (L.reverseComponents s).toFramedLink c' hd') =
      value k (withLoops G L.toFramedLink c hd) := by
  refine key (toSpatial (L.toFramedLink.union (loopsOf G)
    (hd.mono_right (image_loopsOf_subset G)))) finSumFinEquiv (fun i t => ?_) fun j t => ?_
  · exact congrFun (Fin.append_left L.toFramedLink.band G.1.loop i) t
  · exact congrFun (Fin.append_right L.toFramedLink.band G.1.loop j) t
where
  key (U : SpatialFramedLink)
      (ε : Fin L.numComponents ⊕ Fin G.1.numLoops ≃ Fin U.numComponents)
      (hl : ∀ i t, U.toFramedLink.band (ε (.inl i)) t = L.toFramedLink.band i t)
      (hr : ∀ j t, U.toFramedLink.band (ε (.inr j)) t = G.1.loop j t) :
      value k (withLoops G (L.reverseComponents s).toFramedLink c' hd') =
        value k (withLoops G L.toFramedLink c hd) := by
    let S : Fin U.numComponents → Bool := Sum.elim s (fun _ => false) ∘ ε.symm
    obtain ⟨_, d, -, -, hnum⟩ :=
      SpatialFramedLink.exists_isIsotopic_isDrawing_isNumberedDiagram U
    refine Eq.trans ?_ ((value_eq_of_isIsotopic (withLoops_isIsotopic_loops G hE hP L.toFramedLink
      U.toFramedLink ε (fun i => funext (hl i)) (fun j => funext (hr j)) c hd)).trans
      (value_loops_eq_eval U hnum _)).symm
    refine (value_eq_of_isIsotopic (withLoops_isIsotopic_loops G hE hP
        (L.reverseComponents s).toFramedLink (U.reverseComponents S).toFramedLink ε
        (fun i => funext fun t => ?_) (fun j => funext fun t => ?_) c' hd')).trans
      ((value_loops_eq_eval (U.reverseComponents S) (hnum.redirect S) _).trans
        (congrArg (endScalar k) (eval_redirect_of_iso _root_.id S (fun x => ?_) d)))
    rotate_left 2
    · have key : ∀ y, Nonempty (Sum.elim c G.1.loopColour y ≅
          bif Sum.elim s (fun _ => false) y then ((Sum.elim c' G.1.loopColour y)ᘁ : C)
          else Sum.elim c' G.1.loopColour y) := by
        rintro (i | j)
        exacts [e i, ⟨Iso.refl _⟩]
      exact (key (ε.symm x)).some
    · show (⟨if S (ε (.inl i)) then U.curve (ε (.inl i)) (-t) else U.curve (ε (.inl i)) t,
          if S (ε (.inl i)) then U.framing (ε (.inl i)) (-t) else U.framing (ε (.inl i)) t⟩ :
          TangentBundle (𝓡 3) E3) =
        ⟨if s i then L.curve i (-t) else L.curve i t,
          if s i then L.framing i (-t) else L.framing i t⟩
      rw [show S (ε (.inl i)) = s i from
        congrArg (Sum.elim s fun _ => false) (ε.symm_apply_apply (.inl i))]
      cases s i
      · exact hl i t
      · exact hl i (-t)
    · show (⟨if S (ε (.inr j)) then U.curve (ε (.inr j)) (-t) else U.curve (ε (.inr j)) t,
          if S (ε (.inr j)) then U.framing (ε (.inr j)) (-t) else U.framing (ε (.inr j)) t⟩ :
          TangentBundle (𝓡 3) E3) = G.1.loop j t
      rw [show S (ε (.inr j)) = false from
        congrArg (Sum.elim s fun _ => false) (ε.symm_apply_apply (.inr j))]
      exact hr j t

/-- **With the dimensions as weights the directions of the loops do not matter** beside a graph
of loops. -/
theorem valueWithLoops_reverse [Abelian C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [BraidedCategory C]
    [RibbonCategory C] [IsFusionCategory k C] [HasScalarEnd_o k (𝟙_ C)]
    [Fintype (SimpleClass C)] (G : ClosedGraph C) (hE : G.1.numEdges = 0)
    (hP : G.1.numCoupons = 0) (L : SpatialFramedLink) (s : Fin L.numComponents → Bool)
    (hd : Disjoint L.toFramedLink.image G.1.image)
    (hd' : Disjoint (L.reverseComponents s).toFramedLink.image G.1.image) :
    valueWithLoops k G (L.reverseComponents s).toFramedLink (fun a : SimpleClass C => a.rep)
        (fun _ a => qdim k a.rep) =
      valueWithLoops k G L.toFramedLink (fun a : SimpleClass C => a.rep)
        (fun _ a => qdim k a.rep) := by
  classical
  obtain ⟨t, ht⟩ := exists_dualPermutation k C
  rw [valueWithLoops_of_disjoint hd', valueWithLoops_of_disjoint hd]
  refine Fintype.sum_equiv
    (Equiv.piCongrRight fun i => bif s i then t else Equiv.refl (SimpleClass C)) _ _ fun f => ?_
  change Fin L.numComponents → SimpleClass C at f
  have e : ∀ i, Nonempty (((bif s i then t else Equiv.refl (SimpleClass C)) (f i)).rep ≅
      bif s i then ((f i).repᘁ : C) else (f i).rep) := fun i => by
    cases s i
    · exact ⟨Iso.refl _⟩
    · exact ht (f i)
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => ?_)
    (value_withLoops_reverse G hE hP L s _ _ e hd hd')
  show qdim k (f i).rep = qdim k ((bif s i then t else Equiv.refl (SimpleClass C)) (f i)).rep
  rw [qdim_congr (e i).some]
  cases s i
  · rfl
  · exact (qdim_rightDual _).symm

end Canon.RibbonValue

end
