import Canon.Bridge.Proofs.KhovanovRozansky.ReidemeisterMadeBy
import Canon.Bridge.Proofs.KhovanovRozansky.SameDisc
import Canon.Bridge.Proofs.KhovanovRozansky.StepMatchingTranslate

/-!
# Other marks on the disc of a Reidemeister step

A matching that a Reidemeister step makes on the disc of the translated matching of a dressed
move, with any marks, is made by that move when it is seen through the inverse relabellings.

## Main results

* `Canon.Bridge.KhovanovRozansky.isMadeBy_dress_inverse_reidemeister`.
-/

noncomputable section

open MvPolynomial

namespace Canon.Bridge.KhovanovRozansky

open LinkHomology.KhovanovRozansky (LinkMarking DiagramMatching relabelMark Mark)
open LinkHomology (DressedStep)
open _root_.KhovanovRozansky (DiscMatching)

variable {X Y : Σ P : Diagram.PD, P.Orientation}

/-- A slot of the translated code points out as its dart does. -/
theorem isOutgoing_toLinkDiagram (y : Fin X.1.numCrossings × Fin 4) :
    (X.1.toLinkDiagram X.2).isOutgoing y = X.2.out (X.1.slotDart X.2 y) :=
  (X.1.out_slotDart X.2 y).symm

/-- The place in the code determines the mark of the translated code. -/
theorem markPlace_injective : Function.Injective (markPlace X) :=
  Function.Injective.sumMap (fun _ _ h => Subtype.ext ((X.1.slotDart X.2).injective h))
    fun _ _ h => h

/-- A relabelling undoes its inverse on marks. -/
theorem relabelMark_relabelMark_inverse {D E : LinkDiagram} (M : D.Relabelling E) (z : Mark E) :
    relabelMark M (relabelMark M.inverse z) = z := by
  rcases z with ⟨y, hy⟩ | f
  · exact congrArg Sum.inl (Subtype.ext (Prod.ext (M.crossing.apply_symm_apply y.1) rfl))
  · exact congrArg Sum.inr (M.circle.apply_symm_apply f)

/-- What a Reidemeister step has inside is determined by its crossings inside: three on both sides,
or one or two on one side only. -/
theorem hasInside_of_hasShape {L : DiscMatching X Y} (h : L.HasShape .reidemeister) :
    ∃ c c' : ℕ, (c, c') ∈ ({(3, 3), (0, 1), (0, 2), (1, 0), (2, 0)} : Set (ℕ × ℕ)) ∧
      L.HasInside c (if c = 0 then c' else 0) c ∧
      L.symm.HasInside c' (if c' = 0 then c else 0) c' := by
  rcases h with ⟨h, h'⟩ | ⟨k, rfl | rfl, ⟨h, h'⟩ | ⟨h, h'⟩⟩
  exacts [⟨3, 3, by simp, h.1, h'.1⟩, ⟨0, 1, by simp, h, h'.1⟩, ⟨1, 0, by simp, h.1, h'⟩,
    ⟨0, 2, by simp, h, h'.1⟩, ⟨2, 0, by simp, h.1, h'⟩]

variable {s : Knot.MovieStep X Y}
  {μ : DressedStep (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2)}
  {m ν : _root_.KhovanovRozansky.LinkMarking X} {m' ν' : _root_.KhovanovRozansky.LinkMarking Y}
  {σ σ' : Fin X.1.numCrossings ≃. Fin Y.1.numCrossings}
  {τ : (toLinkMarking X.2 m).InternalMark ≃. (toLinkMarking Y.2 m').InternalMark}
  {τ' : (toLinkMarking X.2 ν).InternalMark ≃. (toLinkMarking Y.2 ν').InternalMark}
  {α : Fin (toLinkMarking X.2 m).arcs.length ≃. Fin (toLinkMarking Y.2 m').arcs.length}
  {α' : Fin (toLinkMarking X.2 ν).arcs.length ≃. Fin (toLinkMarking Y.2 ν').arcs.length}
  {h₁ h₂ h₃ h₄ h₅ k₁ k₂ k₃ k₄ k₅}

/-- A matching of a Reidemeister step on the disc of the translated matching of a move, seen
through the inverse relabellings, is made by the move. -/
theorem isMadeBy_dress_inverse_reidemeister (hkind : μ.step.codeKind = s.kind)
    (hk : s.kind = .reidemeister) {L₀ : DiagramMatching μ.source μ.target}
    (hL₀ : L₀.IsMadeBy μ.step)
    (h : DiagramMatching.dress μ.pre μ.post L₀ =
      ⟨toLinkMarking X.2 m, toLinkMarking Y.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩)
    (hL : (discMatching m m' σ τ α).IsMadeBy s) (hL' : (discMatching ν ν' σ' τ' α').IsMadeBy s)
    (hdisc : (discMatching ν ν' σ' τ' α').HasDiscOf (discMatching m m' σ τ α)) :
    (DiagramMatching.dress μ.pre.inverse μ.post.inverse
      (⟨toLinkMarking X.2 ν, toLinkMarking Y.2 ν', k₁, k₂, σ', τ', α', k₃, k₄, k₅⟩ :
        DiagramMatching (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2))).IsMadeBy μ.step := by
  obtain ⟨S, T, pre, step, post⟩ := μ
  dsimp only at *
  let L : DiagramMatching (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2) :=
    ⟨toLinkMarking X.2 ν, toLinkMarking Y.2 ν', k₁, k₂, σ', τ', α', k₃, k₄, k₅⟩
  obtain ⟨hc, hd, hp⟩ := hdisc
  -- the same crossings outside
  have hσ : ∀ c c', c' ∈ σ' c ↔ c' ∈ σ c := fun c c' => by
    have := hc c c'
    erw [mem_positionMatching_crossing, mem_positionMatching_crossing] at this
    exact ⟨fun h => by obtain ⟨d, hd, e⟩ := this.1 ⟨c', h, rfl⟩; exact Sum.inl.inj e ▸ hd,
      fun h => by obtain ⟨d, hd, e⟩ := this.2 ⟨c', h, rfl⟩; exact Sum.inl.inj e ▸ hd⟩
  have hcross : ∀ c d, d ∈ L₀.crossings c ↔
      post.crossing d ∈ σ (pre.crossing.symm c) := fun c d => by
    have e := DiagramMatching.mem_crossings_dress' pre post L₀ c d
    rw [h] at e
    exact e.symm
  -- as much inside
  obtain ⟨c₀, c₀', -, hi, hi'⟩ := hasInside_of_hasShape (hk ▸ hL.2.2.2.2.2.2.2)
  obtain ⟨d₀, d₀', -, hj, hj'⟩ := hasInside_of_hasShape (hk ▸ hL'.2.2.2.2.2.2.2)
  rw [symm_discMatching] at hi' hj'
  rw [hasInside_discMatching_iff] at hi hi' hj hj'
  have hσe : σ' = σ := PEquiv.ext fun c => Option.ext fun c' => hσ c c'
  subst hσe
  obtain rfl : c₀ = d₀ := hi.1.symm.trans hj.1
  obtain rfl : c₀' = d₀' := hi'.1.symm.trans hj'.1
  obtain ⟨-, a₀, e₀⟩ := DiagramMatching.card_dress pre post L₀
  obtain ⟨-, a₁, e₁⟩ := DiagramMatching.card_dress_symm pre post L₀
  obtain ⟨-, b₀, f₀⟩ := DiagramMatching.card_dress pre.inverse post.inverse L
  obtain ⟨-, b₁, f₁⟩ := DiagramMatching.card_dress_symm pre.inverse post.inverse L
  rw [h] at a₀ e₀ a₁ e₁
  have hs : (DiagramMatching.dress pre.inverse post.inverse L).SharesDisc L₀ := by
    refine ⟨fun c d => ?_, fun v v' hv => ?_, fun x x' he w w' hw hw' hm v v' hv hv' => ?_,
      (f₀.trans hj.2.2).trans (e₀.symm.trans hi.2.2).symm,
      (f₁.trans hj'.2.2).trans (e₁.symm.trans hi'.2.2).symm,
      (b₀.trans hj.2.1).trans (a₀.symm.trans hi.2.1).symm,
      (b₁.trans hj'.2.1).trans (a₁.symm.trans hi'.2.1).symm,
      (hasDistinctBoundary_of_discMatching hL'.2.2.2.1).dress _ _ L, ?_⟩
    · rw [DiagramMatching.mem_crossings_dress, hcross]
      refine ⟨fun ⟨d', hd', e⟩ => ?_, fun hd' => ⟨_, hd', post.crossing.symm_apply_apply d⟩⟩
      obtain rfl : post.crossing.symm d' = d := e
      rw [Equiv.apply_symm_apply]
      exact hd'
    · obtain ⟨u, rfl⟩ := (DiagramMatching.preRelabelling pre.inverse L).mark.surjective v
      obtain ⟨u', rfl⟩ := (DiagramMatching.postRelabelling post.inverse L).mark.surjective v'
      obtain ⟨y, y', hy, e, e'⟩ := hp (internalMarkEquiv X.2 ν u) (internalMarkEquiv Y.2 ν' u') (by
        erw [mem_markMatching, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        exact (DiagramMatching.mem_marks_dress pre.inverse post.inverse L u u').1 hv)
      obtain ⟨t, rfl⟩ := (internalMarkEquiv X.2 m).surjective y
      obtain ⟨t', rfl⟩ := (internalMarkEquiv Y.2 m').surjective y'
      erw [mem_markMatching, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hy
      erw [markLocation_internalMarkEquiv, markLocation_internalMarkEquiv] at e e'
      replace e := markPlace_injective (X := X) e
      replace e' := markPlace_injective (X := Y) e'
      have key : ∃ w w', w' ∈ L₀.marks w ∧
          relabelMark pre.inverse (L₀.marking.toMark w) =
            LinkMarking.toMark (toLinkMarking X.2 m) t ∧
          relabelMark post (L₀.marking'.toMark w') =
            LinkMarking.toMark (toLinkMarking Y.2 m') t' := by
        have : ∀ W : DiagramMatching (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2),
            DiagramMatching.dress pre post L₀ = W → ∀ a b, b ∈ W.marks a →
              ∃ w w', w' ∈ L₀.marks w ∧
                relabelMark pre.inverse (L₀.marking.toMark w) = LinkMarking.toMark W.marking a ∧
                relabelMark post (L₀.marking'.toMark w') = LinkMarking.toMark W.marking' b := by
          rintro _ rfl a b hab
          obtain ⟨w, rfl⟩ := (DiagramMatching.preRelabelling pre L₀).mark.surjective a
          obtain ⟨w', rfl⟩ := (DiagramMatching.postRelabelling post L₀).mark.surjective b
          exact ⟨w, w', (DiagramMatching.mem_marks_dress pre post L₀ w w').1 hab,
            (DiagramMatching.toMark_preRelabelling pre post L₀ w).symm,
            (DiagramMatching.toMark_postRelabelling pre post L₀ w').symm⟩
        exact this _ h t t' hy
      obtain ⟨w, w', hw, k, k'⟩ := key
      refine ⟨w, w', hw, ?_, ?_⟩
      · rw [DiagramMatching.toMark_preRelabelling, relabelMark_inverse_inverse]
        exact (relabelMark_relabelMark_inverse pre _).symm.trans
          (congrArg (relabelMark pre) (k.trans e))
      · rw [DiagramMatching.toMark_postRelabelling]
        refine Eq.trans ?_ (congrArg (relabelMark post.inverse) (k'.trans e'))
        exact (relabelMark_relabelMark_inverse post.inverse _).symm.trans
          (congrArg _ (relabelMark_inverse_inverse post _))
    · obtain ⟨y, rfl⟩ : ∃ y, (pre.crossing y.1, y.2) = x :=
        ⟨(pre.crossing.symm x.1, x.2), Prod.ext (pre.crossing.apply_symm_apply _) rfl⟩
      obtain ⟨y', rfl⟩ : ∃ y, (post.crossing.symm y.1, y.2) = x' :=
        ⟨(post.crossing x'.1, x'.2), Prod.ext (post.crossing.symm_apply_apply _) rfl⟩
      have hout : X.2.out (X.1.slotDart X.2 y) = Y.2.out (Y.1.slotDart Y.2 y') := by
        refine (isOutgoing_toLinkDiagram y).symm.trans (Eq.trans ?_ (isOutgoing_toLinkDiagram y'))
        refine (pre.isOutgoing_map y).symm.trans (he.trans ?_)
        exact (post.isOutgoing_map (post.crossing.symm y'.1, y'.2)).symm.trans
          (congrArg _ (Prod.ext (post.crossing.apply_symm_apply _) rfl))
      have hm₀ := DiagramMatching.slotVariable_dress pre post L₀ hw
      have hm₁ := DiagramMatching.slotVariable_dress' pre post L₀ hw'
      simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply] at hm₀ hm₁
      have hmW := (DiagramMatching.mem_marks_dress pre post L₀ w w').2 hm
      have hwit : m'.markAt (Y.1.slotDart Y.2 y') ∈
          markMatching m m' τ (m.markAt (X.1.slotDart X.2 y)) := by
        have : ∀ W : DiagramMatching (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2),
            DiagramMatching.dress pre post L₀ = W →
              ∃ a b, W.marking.slotVariable y = MvPolynomial.X a ∧
                W.marking'.slotVariable y' = MvPolynomial.X b ∧ b ∈ W.marks a := by
          rintro _ rfl
          exact ⟨_, _, hm₀, hm₁, hmW⟩
        obtain ⟨a, b, ha, hb, hab⟩ := this _ h
        erw [mem_markMatching]
        rw [MvPolynomial.X_injective ((markAt_slotDart m y).symm.trans ha),
          MvPolynomial.X_injective ((markAt_slotDart m' y').symm.trans hb)]
        exact hab
      have hnew := hd _ _ hout hwit
      erw [mem_markMatching] at hnew
      have hv₀ := DiagramMatching.slotVariable_dress pre.inverse post.inverse L
        (x := y) (markAt_slotDart ν y)
      have hv₁ := DiagramMatching.slotVariable_dress' pre.inverse post.inverse L
        (x := y') (markAt_slotDart ν' y')
      obtain rfl := MvPolynomial.X_injective (hv₀.symm.trans hv)
      obtain rfl := MvPolynomial.X_injective (hv₁.symm.trans hv')
      exact (DiagramMatching.mem_marks_dress pre.inverse post.inverse L _ _).2 hnew
    · have := hL'.2.2.2.2.1
      rw [symm_discMatching] at this
      exact (hasDistinctBoundary_of_discMatching (h₁ := k₂) (h₂ := k₁)
        (h₃ := L.symm.isPositive_eq) (h₄ := L.symm.slot_eq) (h₅ := L.symm.arc_eq) this).dress_symm
        _ _ L
  cases step with
  | move M => exact DiagramMatching.IsMove.of_sharesDisc hL₀ hs
  | unmove M => exact DiagramMatching.IsMove.of_sharesDisc hL₀ hs.symm
  | relabel _ => exact Knot.MoveKind.noConfusion (hkind.trans hk)
  | birth _ => exact Knot.MoveKind.noConfusion (hkind.trans hk)
  | death _ => exact Knot.MoveKind.noConfusion (hkind.trans hk)
  | saddle _ _ => exact Knot.MoveKind.noConfusion (hkind.trans hk)

end Canon.Bridge.KhovanovRozansky

end
