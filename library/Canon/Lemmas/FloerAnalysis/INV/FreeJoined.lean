/-
Free stabilisations at two points joined by admissible moves.
-/
import Canon.Lemmas.FloerAnalysis.BP.FingerDiffeo
import Canon.Lemmas.FloerAnalysis.BP.LiftMoves
import Canon.Lemmas.FloerAnalysis.INV.StabilisedAdmissible
import Canon.Lemmas.FloerAnalysis.MOV.MoveSymm

/-!
# Free stabilisations joined by admissible moves

Two admissible diagrams, each with a point, are free joined when the free stabilisations at the
points, in any free discs, are joined by admissible moves without further points.  This is an
equivalence relation, and a point can be pushed inside a connected open set which avoids the
circles and the basepoints.

## Main definitions

* `FloerAnalysis.INV.FreeJoined`: the relation.

## Main results

* `FloerAnalysis.INV.FreeJoined.of_isMove`: one move between one pair of discs suffices.
* `FloerAnalysis.INV.FreeJoined.trans`, `FloerAnalysis.INV.FreeJoined.symm`.
* `FloerAnalysis.INV.FreeJoined.of_isPreconnected`: points may be pushed.
-/

open Set Function Metric Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.INV

open BP (IsFreeDisc)

/-- The circles and basepoints of a diagram. -/
def marks (X : PointedDiagram) : Set X.Surface :=
  (⋃ i, range (X.lower i)) ∪ (⋃ j, range (X.upper j)) ∪ range X.w

/-- The free stabilisations at `p` and at `q`, in any free discs, are joined by admissible moves
without further points. -/
def FreeJoined (X : PointedDiagram) (p : X.Surface) (Y : PointedDiagram) (q : Y.Surface) : Prop :=
  ∀ ⦃ψ O⦄ (h : IsFreeDisc X ∅ p ψ O) ⦃ψ' O'⦄ (h' : IsFreeDisc Y ∅ q ψ' O'),
    h.stabilised.AreJoinedByAdmissibleMoves ∅ h'.stabilised ∅

/-- A move stays one when the further points are forgotten. -/
theorem isMove_empty {D D' : PointedDiagram} {z : Set D.Surface} {z' : Set D'.Surface}
    (h : D.IsMove z D' z') : D.IsMove ∅ D' ∅ := by
  have hsub : ∀ {E : PointedDiagram} (s : Set E.Surface),
      range E.w ∪ (∅ : Set E.Surface) ⊆ range E.w ∪ s := fun s => by simp
  have iso : ∀ {n m : ℕ} {s : Set D'.Surface} {γ : Fin n → Circle → D'.Surface}
      {γ' : Fin m → Circle → D'.Surface}, IsSmoothCircleIsotopy (range D'.w ∪ s) γ γ' →
      IsSmoothCircleIsotopy (range D'.w ∪ (∅ : Set D'.Surface)) γ γ' :=
    fun {n m s γ γ'} ⟨F, hF, h0, h1, ht⟩ => ⟨F, hF, h0, h1, fun t hmem =>
      ⟨fun i => ⟨((ht t hmem).1 i).1, ((ht t hmem).1 i).2.mono_right (hsub s)⟩, (ht t hmem).2⟩⟩
  have slide : ∀ {n m : ℕ} {s : Set D'.Surface} {γ : Fin n → Circle → D'.Surface}
      {γ' : Fin m → Circle → D'.Surface}, IsSmoothHandleslide (range D'.w ∪ s) γ γ' →
      IsSmoothHandleslide (range D'.w ∪ (∅ : Set D'.Surface)) γ γ' :=
    fun {n m s γ γ'} ⟨σ, i, j, hij, hl, U, P, hU, hd, hinj, hP, hP', hav, hdis, hbd⟩ =>
      ⟨σ, i, j, hij, hl, U, P, hU, hd, hinj, hP, hP', hav.mono_right (hsub s), hdis, hbd⟩
  have stab : ∀ {E E' : PointedDiagram} {s : Set E.Surface} {s' : Set E'.Surface},
      E.IsStabilisation s E' s' → E.IsStabilisation ∅ E' ∅ :=
    fun {E E' s s'} ⟨p, a, b, c, f, hp, hc, h1, h2, h3, h4, h5, h6, h7, h8, _⟩ =>
      ⟨p, a, b, c, f, fun hx => hp (hx.elim Or.inl fun e => e.elim), hc, h1, h2, h3, h4, h5, h6,
        h7, h8, image_empty f⟩
  rcases h with ⟨e, he, -⟩ | ⟨e, hw, -, hl, hu⟩ | ⟨e, hw, -, hc⟩ | h | h
  · exact Or.inl ⟨e, he, image_empty e⟩
  · exact Or.inr (Or.inl ⟨e, hw, image_empty e, iso hl, iso hu⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨e, hw, image_empty e,
      hc.imp (fun hc => ⟨hc.1, slide hc.2⟩) fun hc => ⟨hc.1, slide hc.2⟩⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (stab h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (stab h))))

variable {X Y W : PointedDiagram} {p : X.Surface} {q : Y.Surface} {r : W.Surface}

/-- A free disc for some further points, all equal to its centre, is one for none. -/
theorem isFreeDisc_empty {Z : Set X.Surface} {ψ : ℂ → X.Surface} {O : Set ℂ}
    (h : IsFreeDisc X Z p ψ O) : IsFreeDisc X ∅ p ψ O :=
  ⟨finite_empty, h.isDisc, h.subset, h.centre,
    h.avoids.mono_right (union_subset_union_right _ (by simp))⟩

/-- Free discs exist in every neighbourhood of a point off the marks. -/
theorem exists_freeDisc (hp : p ∉ marks X) {N : Set X.Surface} (hN : N ∈ 𝓝 p) :
    ∃ ψ O, IsFreeDisc X ∅ p ψ O ∧ ψ '' closedBall (0 : ℂ) 2 ⊆ N :=
  IsFreeDisc.exists_within X finite_empty (fun h => hp (Or.inl h)) (fun h => hp (Or.inr h)) hN

/-- The centre of a free disc is off the marks. -/
theorem notMem_marks_of_isFreeDisc {Z : Set X.Surface} {ψ : ℂ → X.Surface} {O : Set ℂ}
    (h : IsFreeDisc X Z p ψ O) : p ∉ marks X := fun hp =>
  h.notMem (z := 0) (mem_closedBall_self zero_le_two) (by rw [h.centre]; exact Or.inl hp)

/-- **One move suffices**: if one free stabilisation of each diagram is obtained from the other by
a move, all are joined. -/
theorem FreeJoined.of_isMove (hX : X.IsAdmissible) (hY : Y.IsAdmissible) {Z : Set X.Surface}
    {Z' : Set Y.Surface} {ψ O ψ' O'} (h : IsFreeDisc X Z p ψ O) (h' : IsFreeDisc Y Z' q ψ' O')
    {z : Set h.stabilised.Surface} {z' : Set h'.stabilised.Surface}
    (hm : h.stabilised.IsMove z h'.stabilised z') : FreeJoined X p Y q := by
  intro φ U g φ' U' g'
  have hX' := isAdmissible_stabilised (isFreeDisc_empty h) hX
  have hY' := isAdmissible_stabilised (isFreeDisc_empty h') hY
  have hg := isAdmissible_stabilised g hX
  have hg' := isAdmissible_stabilised g' hY
  refine MOV.areJoined_trans (MOV.areJoined_of_isMove hg hX' (isMove_empty (Or.inl
    (g.areDiffeomorphic (isFreeDisc_empty h))))) (MOV.areJoined_trans
      (MOV.areJoined_of_isMove hX' hY' (isMove_empty hm))
      (MOV.areJoined_of_isMove hY' hg' (isMove_empty (Or.inl
        ((isFreeDisc_empty h').areDiffeomorphic g')))))

/-- Being free joined composes. -/
theorem FreeJoined.trans (h₁ : FreeJoined X p Y q) (hq : q ∉ marks Y)
    (h₂ : FreeJoined Y q W r) : FreeJoined X p W r := by
  intro φ U g φ' U' g'
  obtain ⟨ψ, O, h, -⟩ := exists_freeDisc hq univ_mem
  exact MOV.areJoined_trans (h₁ g h) (h₂ h g')

/-- Being free joined is symmetric. -/
theorem FreeJoined.symm (h : FreeJoined X p Y q) : FreeJoined Y q X p :=
  fun _ _ g _ _ g' => MOV.areJoined_symm (h g' g)

/-- A point is free joined to itself. -/
theorem FreeJoined.refl (hX : X.IsAdmissible) (p : X.Surface) : FreeJoined X p X p :=
  fun _ _ g _ _ g' => MOV.areJoined_of_isMove (isAdmissible_stabilised g hX)
    (isAdmissible_stabilised g' hX) (isMove_empty (Or.inl (g.areDiffeomorphic g')))

/-- **Pushing.**  Two points of a connected open set off the marks are free joined. -/
theorem FreeJoined.of_isPreconnected (hX : X.IsAdmissible) {U : Set X.Surface} (hU : IsOpen U)
    (hc : IsPreconnected U) (hUm : Disjoint U (marks X)) {p q : X.Surface} (hp : p ∈ U)
    (hq : q ∈ U) : FreeJoined X p X q := by
  obtain ⟨e, he, hfix, hpq⟩ := BP.exists_diffeomorph_push hU hc hp hq
  obtain ⟨ψ, O, h, -⟩ := exists_freeDisc (disjoint_left.1 hUm hp) univ_mem
  have hfix' : ∀ x ∈ marks X, e x = x := fun x hx => hfix x (disjoint_right.1 hUm hx)
  have h' : IsFreeDisc X ∅ q (e ∘ ψ) O := by
    refine ⟨finite_empty, ⟨h.isDisc.isOpen, e.contMDiff.comp_contMDiffOn h.isDisc.contMDiffOn,
      fun a ha b hb he' => h.isDisc.injOn ha hb (e.injective he'),
      fun z hz => BP.det_mfderiv_comp_pos (h.isDisc.mdifferentiableAt hz)
        (e.contMDiff.mdifferentiable (by simp) _) (h.isDisc.det_pos z hz) (he _)⟩, h.subset,
      by simp [h.centre, hpq], disjoint_left.2 ?_⟩
    rintro _ ⟨z, hz, rfl⟩ hx
    have hx' : e (ψ z) ∈ marks X := by simpa [BP.obstacles, marks] using hx
    refine h.notMem hz (Or.inl (?_ : ψ z ∈ marks X))
    exact e.injective (hfix' _ hx') ▸ hx'
  have hf : BP.IsFingerDisc X ∅ ψ O := by simpa using h.isFingerDisc
  have hf' : BP.IsFingerDisc X ∅ (e ∘ ψ) O := by simpa using h'.isFingerDisc
  exact FreeJoined.of_isMove hX hX h h' (z := hf.points) (z' := hf'.points) (Or.inl
    (hf.areDiffeomorphic_of_fixes hf' e he
      (fun x hx => hfix' x (by simpa [marks] using hx)) fun z _ => rfl))

end FloerAnalysis.INV

end
