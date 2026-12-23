/-
Pair stretches in which the pair is born or dies.
-/
import Canon.Bridge.Proofs.Lasagna.CableBraid.PairStretch.Stretch
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.SwitchedSecondMoveDrawn
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.SwitchedThirdMove

/-!
# The birth and the death of a pair

A second move that adds two crossings, or removes them, between links whose twins reverse exactly
these two crossings is a pair stretch, for parities that tell the two apart.

## Main results

* `LinkCobordism.hasPairStretch_birth`, `LinkCobordism.hasPairStretch_death`;
* `LinkDiagram.Drawing.Switching.agree_of_curves`: the hypotheses of drawn switched moves from
  curves that agree outside the set.
-/

noncomputable section

open Set

namespace Canon

open LinkHomology CategoryTheory BarNatan UnorientedVirtualTangleDiagram
open VirtualTangleDiagram (ofLinkDiagram)

/-- If two links with the same components agree outside the cylinder over a set and so do two
others, then the latter pair have the same points there, and the same where the former agree. -/
theorem LinkDiagram.Drawing.Switching.agree_of_curves {D E : LinkDiagram} {L L' N N' : Link}
    {V : D.Drawing L} {W : E.Drawing L'} {U : Finset (Fin D.numCrossings)}
    {U' : Finset (Fin E.numCrossings)} (S : V.Switching U N) (S' : W.Switching U' N')
    {O : Set (ℝ × ℝ)} (g : Fin L.numComponents ≃ Fin L'.numComponents)
    (h : ∀ i t, L'.curve (g i) t = L.curve i t ∨ L'.shadow (g i) t ∈ O ∧ L.shadow i t ∈ O)
    (h' : ∀ i t, L'.shadow (g i) t ∈ O ∧ L.shadow i t ∈ O ∨
      N'.curve (S'.component (g i)) t = N.curve (S.component i) t) :
    N.image \ cylinderOver O = N'.image \ cylinderOver O ∧
      ∀ (p : Fin L.numComponents × ℝ) (q : Fin L'.numComponents × ℝ),
        L.shadow p.1 p.2 ∉ O → L.curve p.1 p.2 = L'.curve q.1 q.2 →
          N.curve (S.component p.1) p.2 = N'.curve (S'.component q.1) q.2 := by
  have hout : ∀ i t, (S.component i, t).1 = S.component i ∧
      (N.curve (S.component i) t ∈ cylinderOver O ↔ L.shadow i t ∈ O) ∧
      (N'.curve (S'.component (g i)) t ∈ cylinderOver O ↔ L'.shadow (g i) t ∈ O) := fun i t =>
    ⟨rfl, Iff.of_eq (congrArg (· ∈ O) (congrFun (S.shadow_eq i) t)),
      Iff.of_eq (congrArg (· ∈ O) (congrFun (S'.shadow_eq (g i)) t))⟩
  refine ⟨?_, fun p q hp he => ?_⟩
  · ext x
    simp only [Link.image, mem_sdiff, mem_iUnion, mem_range]
    refine and_congr_left fun hx => ?_
    constructor
    · rintro ⟨j, t, rfl⟩
      obtain ⟨i, rfl⟩ := S.component.surjective j
      exact ⟨_, t, (h' i t).resolve_left fun e => hx ((hout i t).2.1.2 e.2)⟩
    · rintro ⟨j, t, rfl⟩
      obtain ⟨j, rfl⟩ := S'.component.surjective j
      obtain ⟨i, rfl⟩ := g.surjective j
      exact ⟨_, t, ((h' i t).resolve_left fun e => hx ((hout i t).2.2.2 e.1)).symm⟩
  · obtain ⟨i, hi⟩ := g.surjective q.1
    rw [← hi] at he ⊢
    have hq : L'.shadow (g i) q.2 ∉ O := by
      rwa [Link.shadow, ← he]
    rw [(h i q.2).resolve_right fun e => hq e.1] at he
    obtain ⟨rfl, k, hk⟩ := L.eq_imp _ _ _ _ he
    rw [(h' p.1 q.2).resolve_left fun e => hq e.1, hk]
    exact ((N.periodic _).int_mul k _).symm.trans (by rw [mul_one])

namespace LinkCobordism

variable {A B A' B' : Link} {T : LinkCobordism A B} {T' : LinkCobordism A' B'} {t m t' : ℝ}
  {q : ℝ × ℝ} {radius : ℝ} {D E : LinkDiagram} {L L' N N' L₀ N₀ L₁ N₁ : Link} {V : D.Drawing L}
  {W : E.Drawing L'} {V₀ : D.Drawing L₀} {W₁ : E.Drawing L₁}

/-- **A second move that adds the reversed pair is a pair stretch**, with a planar isotopy
after it. -/
theorem hasPairStretch_birth {M : ReidemeisterTwoData D E} {S : V.Switching ∅ N}
    {S' : W.Switching (M.switchedArc ∅) N'} {S₁ : W₁.Switching (M.switchedArc ∅) N₁}
    (hp : T.IsLocalIsotopyPiece t m L L' (openRoundDisc q radius))
    (hp' : T'.IsLocalIsotopyPiece t m N N' (openRoundDisc q radius))
    (hm : (ReidemeisterMove.two M).IsDrawnOver V W (openRoundDisc q radius))
    (himage : N.image \ cylinderOver (openRoundDisc q radius) =
      N'.image \ cylinderOver (openRoundDisc q radius))
    (hpoint : ∀ (p : Fin L.numComponents × ℝ) (p' : Fin L'.numComponents × ℝ),
      L.shadow p.1 p.2 ∉ openRoundDisc q radius → L.curve p.1 p.2 = L'.curve p'.1 p'.2 →
        N.curve (S.component p.1) p.2 = N'.curve (S'.component p'.1) p'.2)
    (htm : t < m) (hmt : m < t') (hend : T.IsSliceAt m L') (hend' : T'.IsSliceAt m N')
    (hend₁ : T.IsSliceAt t' L₁) (hend₁' : T'.IsSliceAt t' N₁)
    (hr : (MovieStep.relabel E.identityRelabelling).IsSweptOut T m t' W W₁)
    (hr' : (MovieStep.relabel ((E.switchSet (M.switchedArc ∅)).renumberRelabellingBack
      M.newSwap)).IsSweptOut T' m t' (S'.drawing.renumber M.newSwap) S₁.drawing)
    (odd : Fin D.numCrossings → Bool)
    {odd' : Fin E.numCrossings → Bool} (hne : odd' M.crossingA ≠ odd' M.crossingB) :
    HasPairStretch T T' t t' S S₁ odd odd' := by
  have hsw : (MovieStep.move (.two M)).IsSweptOut T t m V W := ⟨q, radius, hp, hm⟩
  have hsw' : (MovieStep.move (.two (M.switched (T := ∅)))).IsSweptOut T' t m S.drawing
      (S'.drawing.renumber M.newSwap) :=
    ⟨q, radius, hp', M.isDrawnOver_switched S' hm S himage hpoint⟩
  let R := (E.switchSet (M.switchedArc ∅)).renumberRelabellingBack M.newSwap
  refine ⟨.cons (.cons (.nil V) _ htm hend hsw) (.relabel _) hmt hend₁ hr,
    .cons (.cons (.nil _) _ htm hend' hsw') (.relabel R) hmt hend₁' hr', _, _,
    ?_, ?_,
    (Movie.hasMatrix_nil.cons (M.hasMatrix_move V.isPlanar_ofLinkDiagram
        W.isPlanar_ofLinkDiagram) htm hend hsw).cons
      (MovieStep.hasMatrix_relabel _) hmt hend₁ hr,
    (Movie.hasMatrix_nil.cons (M.switched.hasMatrix_move S.drawing.isPlanar_ofLinkDiagram
        (S'.drawing.renumber M.newSwap).isPlanar_ofLinkDiagram) htm hend' hsw').cons
      (MovieStep.hasMatrix_relabel _) hmt hend₁' hr', ?_⟩
  · simp only [Movie.HasNoMorseStep]
    exact ⟨⟨trivial, trivial⟩, trivial⟩
  · simp only [Movie.HasNoMorseStep]
    exact ⟨⟨trivial, trivial⟩, trivial⟩
  · refine ((M.isTwoStep_switched (T := ∅) odd odd' (fun c hc => absurd hc (Finset.notMem_empty c))
      hne).isPairTwinMap rfl).id_comp.comp (Twin.isPairTwinMap_relabel _ _ E.identityRelabelling R
        (fun c => (M.newSwap.symm_apply_apply c).symm) (Finset.map_refl).symm
        (fun _ _ => rfl) fun p => ?_)
    exact (congrArg _ (by rcases p with x | k <;> rfl)).trans
      (Twin.point_exchanged (odd := odd') M.crossingA M.crossingB p).symm

/-- **A second move that removes the reversed pair is a pair stretch**, with a planar isotopy
before it. -/
theorem hasPairStretch_death {M : ReidemeisterTwoData E D}
    {S : V.Switching (M.switchedArc ∅) N} {S' : W.Switching ∅ N'}
    {S₀ : V₀.Switching (M.switchedArc ∅) N₀}
    (hp : T.IsLocalIsotopyPiece m t' L L' (openRoundDisc q radius))
    (hp' : T'.IsLocalIsotopyPiece m t' N N' (openRoundDisc q radius))
    (hm : (ReidemeisterMove.two M).IsDrawnOver W V (openRoundDisc q radius))
    (himage : N'.image \ cylinderOver (openRoundDisc q radius) =
      N.image \ cylinderOver (openRoundDisc q radius))
    (hpoint : ∀ (p : Fin L'.numComponents × ℝ) (p' : Fin L.numComponents × ℝ),
      L'.shadow p.1 p.2 ∉ openRoundDisc q radius → L'.curve p.1 p.2 = L.curve p'.1 p'.2 →
        N'.curve (S'.component p.1) p.2 = N.curve (S.component p'.1) p'.2)
    (htm : t < m) (hmt : m < t') (hstart : T.IsSliceAt m L) (hstart' : T'.IsSliceAt m N)
    (hr : (MovieStep.relabel D.identityRelabelling).IsSweptOut T t m V₀ V)
    (hr' : (MovieStep.relabel ((D.switchSet (M.switchedArc ∅)).renumberRelabelling
      M.newSwap)).IsSweptOut T' t m S₀.drawing (S.drawing.renumber M.newSwap))
    (hend : T.IsSliceAt t' L')
    (hend' : T'.IsSliceAt t' N') {odd : Fin D.numCrossings → Bool}
    (odd' : Fin E.numCrossings → Bool) (hne : odd M.crossingA ≠ odd M.crossingB) :
    HasPairStretch T T' t t' S₀ S' odd odd' := by
  have hsw : (MovieStep.unmove (.two M)).IsSweptOut T m t' V W := ⟨q, radius, hp, hm⟩
  have hsw' : (MovieStep.unmove (.two (M.switched (T := ∅)))).IsSweptOut T' m t'
      (S.drawing.renumber M.newSwap) S'.drawing :=
    ⟨q, radius, hp', M.isDrawnOver_switched S hm S' himage hpoint⟩
  let R := (D.switchSet (M.switchedArc ∅)).renumberRelabelling M.newSwap
  refine ⟨.cons (.cons (.nil V₀) (.relabel _) htm hstart hr) _ hmt hend hsw,
    .cons (.cons (.nil _) (.relabel R) htm hstart' hr') _ hmt hend' hsw', _, _, ?_, ?_,
    (Movie.hasMatrix_nil.cons (MovieStep.hasMatrix_relabel _) htm hstart hr).cons
      (M.hasMatrix_unmove W.isPlanar_ofLinkDiagram V.isPlanar_ofLinkDiagram) hmt hend hsw,
    (Movie.hasMatrix_nil.cons (MovieStep.hasMatrix_relabel _) htm hstart' hr').cons
      (M.switched.hasMatrix_unmove S'.drawing.isPlanar_ofLinkDiagram
        (S.drawing.renumber M.newSwap).isPlanar_ofLinkDiagram) hmt hend' hsw', ?_⟩
  · simp only [Movie.HasNoMorseStep]
    exact ⟨⟨trivial, trivial⟩, trivial⟩
  · simp only [Movie.HasNoMorseStep]
    exact ⟨⟨trivial, trivial⟩, trivial⟩
  · refine (Twin.isPairTwinMap_relabel (Twin.switchSet D _ odd)
      (Twin.exchanged D _ odd M.crossingA M.crossingB) D.identityRelabelling R (fun _ => rfl)
        (Finset.map_refl).symm (fun _ _ => rfl) fun p => ?_).id_comp.comp
      ((M.isTwoStep_switched (T := ∅) odd' odd (fun c hc => absurd hc (Finset.notMem_empty c))
        hne).isPairTwinMap_retract rfl)
    show (LinkDiagram.Relabelling.slotMatch R).point (D.switchPoint _ _) = _
    rw [slotMatch_point]
    rcases p with x | k <;> rfl

end LinkCobordism

end Canon

end
