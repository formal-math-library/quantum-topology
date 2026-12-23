import Canon.Bridge.Proofs.KhovanovRozansky.DrawnMove
import Canon.Bridge.Proofs.KhovanovRozansky.ReidemeisterDisc

/-!
# Matchings of a drawn Reidemeister step

A matching made by a Reidemeister step, seen through the inverse relabellings of a dressed move
that underlies the step, follows the move.  It is made by the move if the move is drawn over a set
and the marks inside lie on edges over this set.

## Main results

* `Canon.Bridge.KhovanovRozansky.isMadeBy_dress_inverse_of_isDrawnOver`.
-/

noncomputable section

namespace Canon

open LinkHomology

variable {D D' : LinkDiagram}

namespace LinkDiagram.Drawing.IsMatched

variable {L : Link} {V : D.Drawing L} {V' : D'.Drawing L} {M : D.Relabelling D'}
  (h : V.IsMatched V' M.crossing M.circle)
include h

/-- Matched crossings are at one place. -/
theorem crossingPoint_eq (c : Fin D.numCrossings) :
    V'.crossingPoint (M.crossing c) = V.crossingPoint c := by
  simp only [crossingPoint, h.1]

end LinkDiagram.Drawing.IsMatched

namespace Bridge.KhovanovRozansky

open LinkHomology.KhovanovRozansky (DiagramMatching markAt)
open LinkHomology (DressedStep)

variable {X Y : Σ P : Diagram.PD, P.Orientation} {s : Knot.MovieStep X Y}
  {μ : DressedStep (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2)}
  {m : _root_.KhovanovRozansky.LinkMarking X} {m' : _root_.KhovanovRozansky.LinkMarking Y}
  {σ : Fin X.1.numCrossings ≃. Fin Y.1.numCrossings}
  {τ : (toLinkMarking X.2 m).InternalMark ≃. (toLinkMarking Y.2 m').InternalMark}
  {α : Fin (toLinkMarking X.2 m).arcs.length ≃. Fin (toLinkMarking Y.2 m').arcs.length}
  {h₁ h₂ h₃ h₄ h₅}

/-- Matched marks follow the move that is dressed, when the matching is made by a Reidemeister step
that the dressed move underlies. -/
theorem placesFollow_dress_inverse (hμ : μ.UnderliesOffTriangle s) (hk : s.kind = .reidemeister)
    (hcirc : ∀ k y, μ.step.stepRel.circleSlot k (μ.target.edge y) →
      μ.step.stepRel.circleSlot k y)
    (hslot : ∀ x l, μ.step.stepRel.slotCircle (μ.source.edge x) l →
      μ.step.stepRel.slotCircle x l)
    (hL : (discMatching m m' σ τ α).IsMadeBy s) :
    (DiagramMatching.dress μ.pre.inverse μ.post.inverse
      (⟨toLinkMarking X.2 m, toLinkMarking Y.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩ :
        DiagramMatching (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2))).PlacesFollow
          μ.step.stepRel := by
  intro v v' h
  obtain ⟨z, z', hf, hz, hz'⟩ := exists_locationFollows_of_mem_dress_inverse hL h
  obtain ⟨-, -, -, hloop, hld, hdl⟩ := hμ
  refine ⟨fun f g hg hg' => ?_, fun f y hg hy => ?_, fun y g hy hg => ?_⟩
  · rw [hg] at hz
    rw [hg'] at hz'
    rcases z with x | i
    · exact absurd hz Sum.inr_ne_inl
    rcases z' with x' | l
    · exact absurd hz' Sum.inr_ne_inl
    obtain rfl : f = μ.pre.circle i := Sum.inr.inj hz
    obtain rfl : g = μ.post.circle.symm l := Sum.inr.inj hz'
    rcases hf with hf | ⟨hs, -⟩
    · exact (DressedStep.stepRel_circle_iff_symm _ _ _).1 ((hloop _ _).1 hf)
    · exact Knot.MoveKind.noConfusion (hk.symm.trans hs)
  · rw [hg] at hz
    rw [hy] at hz'
    rcases z with x | i
    · exact absurd hz Sum.inr_ne_inl
    rcases z' with x' | l
    rotate_left
    · exact absurd hz' Sum.inl_ne_inr
    obtain rfl : f = μ.pre.circle i := Sum.inr.inj hz
    have e : y.1 = (μ.post.crossing.symm x'.1.1, x'.1.2) := congrArg Subtype.val (Sum.inl.inj hz')
    rw [e]
    rcases hf with hf | hf
    · exact (DressedStep.stepRel_circleSlot_iff_symm _ _ _).1 ((hld _ _).1 hf)
    · replace hf := (congrArg (s.loopDart i)
        (Diagram.PD.slotDart_toLinkDiagram_edge Y.1 Y.2 x'.1).symm).mp hf
      exact hcirc _ _ ((congrArg (μ.step.stepRel.circleSlot _)
        (μ.post.inverse.edge_eq x'.1)).mp
          ((DressedStep.stepRel_circleSlot_iff_symm _ _ _).1 ((hld _ _).1 hf)))
  · rw [hy] at hz
    rw [hg] at hz'
    rcases z' with x' | l
    · exact absurd hz' Sum.inr_ne_inl
    rcases z with x | i
    rotate_left
    · exact absurd hz Sum.inl_ne_inr
    obtain rfl : g = μ.post.circle.symm l := Sum.inr.inj hz'
    have e : y.1 = (μ.pre.crossing x.1.1, x.1.2) := congrArg Subtype.val (Sum.inl.inj hz)
    rw [e]
    rcases hf with hf | hf
    · exact (DressedStep.stepRel_slotCircle_iff_symm _ _ _).1 ((hdl _ _).1 hf)
    · replace hf := (congrArg (s.dartLoop · l)
        (Diagram.PD.slotDart_toLinkDiagram_edge X.1 X.2 x.1).symm).mp hf
      exact hslot _ _ ((congrArg (μ.step.stepRel.slotCircle · _) (μ.pre.edge_eq x.1)).mp
        ((DressedStep.stepRel_slotCircle_iff_symm _ _ _).1 ((hdl _ _).1 hf)))

/-- A matching made by a Reidemeister step, seen through the inverse relabellings of a dressed move
that underlies the step and is drawn over a set, is made by this move if each mark inside lies alone
on an edge over the set and, for a third move, the outer ends of the triangle go to those of the
same strands. -/
theorem isMadeBy_dress_inverse_of_isDrawnOver {K K' : Link}
    {V₀ : (X.1.toLinkDiagram X.2).Drawing K} {V₀' : (Y.1.toLinkDiagram Y.2).Drawing K'}
    {V : μ.source.Drawing K} {V' : μ.target.Drawing K'} {U : Set (ℝ × ℝ)}
    {T : Set ((ℝ × ℝ) × (ℝ × ℝ))} (hV : V₀.IsMatched V μ.pre.crossing μ.pre.circle)
    (hV' : V'.IsMatched V₀' μ.post.crossing μ.post.circle) (hμ : μ.UnderliesOffTriangle s)
    (hk : s.kind = .reidemeister)
    (hmove : (∃ M, μ.step = .move M ∧ M.IsDrawnOver V V' U ∧ M.PairsPlaces V V' T) ∨
      ∃ M, μ.step = .unmove M ∧ M.IsDrawnOver V' V U ∧ M.PairsPlaces V' V ∅)
    (η : Fin K.numComponents ≃ Fin K'.numComponents)
    (hη : ∀ i t, K.shadow i t ∉ U ∨ K'.shadow (η i) t ∉ U → K'.curve (η i) t = K.curve i t)
    (hL : (discMatching m m' σ τ α).IsMadeBy s)
    {L₁ : DiagramMatching μ.source μ.target}
    (hL₁ : L₁ = DiagramMatching.dress μ.pre.inverse μ.post.inverse
      (⟨toLinkMarking X.2 m, toLinkMarking Y.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩ :
        DiagramMatching (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2)))
    (hin : ∀ u, L₁.marks u = none → (∃ x, L₁.marking.toMark u = markAt μ.source x ∧
      V.crossingPoint x.1 ∈ U ∧ V.EdgeInside x (closure U)) ∧
        ∀ v, L₁.marking.toMark v = L₁.marking.toMark u → v = u)
    (hin' : ∀ u, L₁.marks.symm u = none → (∃ x, L₁.marking'.toMark u = markAt μ.target x ∧
      V'.crossingPoint x.1 ∈ U ∧ V'.EdgeInside x (closure U)) ∧
        ∀ v, L₁.marking'.toMark v = L₁.marking'.toMark u → v = u)
    (hslide : ∀ x y, (∀ w, (toLinkMarking X.2 m).slotVariable
        ((X.1.toLinkDiagram X.2).opposite x) = MvPolynomial.X w → τ w = none) →
      (V₀.crossingPoint ((X.1.toLinkDiagram X.2).edge ((X.1.toLinkDiagram X.2).opposite x)).1,
        V₀'.crossingPoint y.1) ∈ T →
      (Y.1.toLinkDiagram Y.2).isPositive y.1 = (X.1.toLinkDiagram X.2).isPositive
        ((X.1.toLinkDiagram X.2).edge ((X.1.toLinkDiagram X.2).opposite x)).1 →
      y.2 = ((X.1.toLinkDiagram X.2).edge ((X.1.toLinkDiagram X.2).opposite x)).2 →
      ∀ u l, (toLinkMarking X.2 m).slotVariable x = MvPolynomial.X u →
        (toLinkMarking Y.2 m').slotVariable y = MvPolynomial.X l → l ∈ τ u) :
    L₁.IsMadeBy μ.step := by
  let L : DiagramMatching (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2) :=
    ⟨toLinkMarking X.2 m, toLinkMarking Y.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩
  have b₀ : L.HasDistinctBoundary := hasDistinctBoundary_of_discMatching hL.2.2.2.1
  have b₁ : L.symm.HasDistinctBoundary := by
    have := hL.2.2.2.2.1
    rw [symm_discMatching] at this
    exact hasDistinctBoundary_of_discMatching this
  replace b₀ := b₀.dress μ.pre.inverse μ.post.inverse
  replace b₁ := b₁.dress_symm μ.pre.inverse μ.post.inverse L
  rw [← hL₁] at b₀ b₁
  have hc : ∀ c c', c' ∈ L₁.crossings c → μ.step.stepRel.crossing c c' := fun _ _ h =>
    crossing_of_mem_dress_inverse (fun x y h => (hμ.2.1 x y h).1) hL (hL₁ ▸ h)
  -- as much inside
  have hcard : ∃ c c' : ℕ, (c, c') ∈ ({(3, 3), (0, 1), (0, 2), (1, 0), (2, 0)} : Set (ℕ × ℕ)) ∧
      (Nat.card {x // L₁.crossings x = none} = c ∧
        Nat.card {j // L₁.arcs j = none} = (if c = 0 then c' else 0) ∧
        Nat.card {u // L₁.marks u = none} = c) ∧
      Nat.card {x // L₁.crossings.symm x = none} = c' ∧
        Nat.card {j // L₁.arcs.symm j = none} = (if c' = 0 then c else 0) ∧
        Nat.card {u // L₁.marks.symm u = none} = c' := by
    obtain ⟨c, c', hcc, hi, hi'⟩ := hasInside_of_hasShape (hk ▸ hL.2.2.2.2.2.2.2)
    rw [symm_discMatching] at hi'
    rw [hasInside_discMatching_iff] at hi hi'
    obtain ⟨n₀, a₀, k₀⟩ := DiagramMatching.card_dress μ.pre.inverse μ.post.inverse L
    obtain ⟨n₁, a₁, k₁⟩ := DiagramMatching.card_dress_symm μ.pre.inverse μ.post.inverse L
    subst hL₁
    exact ⟨c, c', hcc, ⟨n₀.trans hi.1, a₀.trans hi.2.1, k₀.trans hi.2.2⟩, n₁.trans hi'.1,
      a₁.trans hi'.2.1, k₁.trans hi'.2.2⟩
  -- the corners of a triangle and their places
  have corner : ∀ {D D' : LinkDiagram} {K K' : Link} {V : D.Drawing K} {V' : D'.Drawing K'}
      {M : ReidemeisterMove D D'} (S : M.Slide), M.IsDrawnOver V V' U → ∀ {c},
        S.triangle.IsCorner c →
          ∀ T, M.PairsPlaces V V' T → (V.crossingPoint c, V'.crossingPoint (S.crossing c)) ∈ T := by
    intro D D' K K' V V' M S hd c hc
    refine ((hd.crossing_facts ((S.stepRel_crossing c _).2 rfl)).2.resolve_left fun h => h.1 ?_).2.2
    rw [← S.mem_innerOld] at hc
    cases M <;> exact hc
  rcases hmove with ⟨M, hM, hd, hp⟩ | ⟨M, hM, hd, hp⟩
  · have hplace := placesFollow_dress_inverse (h₁ := h₁) (h₂ := h₂) (h₃ := h₃) (h₄ := h₄)
      (h₅ := h₅) hμ hk
      (fun k y => by rw [hM]; exact (hd.circleSlot_edge η fun i t h => hη i t (.inl h)).1)
      (fun x l => by rw [hM]; cases M <;> exact id) hL
    rw [← hL₁, hM] at hplace
    rw [hM] at hc ⊢
    refine DiagramMatching.isMove_of_isDrawnOver hd η (fun i t h => hη i t (.inl h)) b₀ b₁ hc
      hplace hin hin' hcard fun S x hx hinner u l hu hl => ?_
    subst hL₁
    obtain ⟨x, rfl⟩ : ∃ z, (μ.pre.crossing z.1, z.2) = x :=
      ⟨(μ.pre.crossing.symm x.1, x.2), Prod.ext (μ.pre.crossing.apply_symm_apply _) rfl⟩
    -- marks at slots before dressing
    have hslot : ∀ z v, (DiagramMatching.dress μ.pre.inverse μ.post.inverse L).marking.slotVariable
        (μ.pre.crossing z.1, z.2) = MvPolynomial.X v →
          ∃ w, (toLinkMarking X.2 m).slotVariable z = MvPolynomial.X w ∧
            (DiagramMatching.preRelabelling μ.pre.inverse L).mark w = v := fun z v hv => by
      have hw := markAt_slotDart m z
      exact ⟨_, hw, MvPolynomial.X_injective ((DiagramMatching.slotVariable_dress μ.pre.inverse
        μ.post.inverse L hw).symm.trans hv)⟩
    obtain ⟨u₀, hu₀, rfl⟩ := hslot x u hu
    have hT := corner S hd (S.triangle.isCorner (S.triangle.isSide_edge hx)) T hp
    have hz := μ.pre.edge_eq ((X.1.toLinkDiagram X.2).opposite x)
    replace hslide := hslide x
    revert hslide hz
    generalize (X.1.toLinkDiagram X.2).edge ((X.1.toLinkDiagram X.2).opposite x) = z
    intro hz hslide
    replace hz : μ.source.edge (μ.source.opposite (μ.pre.crossing x.1, x.2)) =
      (μ.pre.crossing z.1, z.2) := hz.symm
    rw [hz] at hT hl
    have hl' := markAt_slotDart m' (μ.post.crossing (S.crossing (μ.pre.crossing z.1)), z.2)
    have hl₁ := DiagramMatching.slotVariable_dress' μ.pre.inverse μ.post.inverse L hl'
    have e : (μ.post.inverse.crossing (μ.post.crossing (S.crossing (μ.pre.crossing z.1))), z.2) =
        Prod.map S.crossing id (μ.pre.crossing z.1, z.2) :=
      Prod.ext (μ.post.crossing.symm_apply_apply _) rfl
    obtain rfl := MvPolynomial.X_injective (hl₁.symm.trans ((congrArg (DiagramMatching.dress
      μ.pre.inverse μ.post.inverse L).marking'.slotVariable e).trans hl))
    refine (DiagramMatching.mem_marks_dress μ.pre.inverse μ.post.inverse L u₀ _).2
      (hslide _ (fun w hw => ?_) ?_ ?_ rfl u₀ _ hu₀ hl')
    · exact (DiagramMatching.dress_marks_eq_none μ.pre.inverse μ.post.inverse L w).1
        (hinner _ (DiagramMatching.slotVariable_dress μ.pre.inverse μ.post.inverse L hw))
    · rw [hV'.crossingPoint_eq, ← hV.crossingPoint_eq]
      exact hT
    · exact (μ.post.isPositive_eq _).trans ((hd.crossing_facts
        ((S.stepRel_crossing _ _).2 rfl)).1.trans (μ.pre.isPositive_eq _))
  · have hη' : ∀ i t, K'.shadow i t ∉ U → K.curve (η.symm i) t = K'.curve i t := fun i t h => by
      have := hη (η.symm i) t (.inr (by rwa [Equiv.apply_symm_apply]))
      rw [Equiv.apply_symm_apply] at this
      exact this.symm
    have hplace := placesFollow_dress_inverse (h₁ := h₁) (h₂ := h₂) (h₃ := h₃) (h₄ := h₄)
      (h₅ := h₅) hμ hk (fun k y => by rw [hM]; cases M <;> exact id)
      (fun x l => by rw [hM]; exact (hd.circleSlot_edge η.symm hη').1) hL
    rw [← hL₁, hM] at hplace
    rw [hM] at hc ⊢
    refine DiagramMatching.isMove_of_isDrawnOver (L := L₁.symm) hd η.symm
      hη' b₁ b₀ (fun c c' h => hc c' c ((PEquiv.mem_iff_mem _).1 h))
      hplace.symm hin' hin ?_ fun S x hx => ?_
    · obtain ⟨c, c', hcc, h, h'⟩ := hcard
      refine ⟨c', c, ?_, h', h⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hcc ⊢
      omega
    · exact (corner S hd (S.triangle.isCorner hx) _ hp).elim

end Bridge.KhovanovRozansky

end Canon

end
