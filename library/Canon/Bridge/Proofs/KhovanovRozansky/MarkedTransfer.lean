import Canon.Bridge.Proofs.KhovanovRozansky.MarkedOutside
import Canon.Bridge.Proofs.KhovanovRozansky.OfMatching

/-!
# Linearity over the outside, along a translated matching

A map of translated marked cubes that is linear over the outside of a matching of translated
diagrams gives a map of the chains of the codes linear over the outside of the matching that it
gives.

## Main results

* `Canon.Bridge.KhovanovRozansky.isOutsideLinear_transferMap`: linearity over the outside.
* `Canon.Bridge.KhovanovRozansky.positionMatching_trans_symm`,
  `Canon.Bridge.KhovanovRozansky.markMatching_trans_symm`: the outside of the first diagram with
  itself.
-/

noncomputable section

namespace Canon.Bridge.KhovanovRozansky

open _root_.KhovanovRozansky (FactorGen DiscMatching)
open Canon.LinkHomology.KhovanovRozansky (DiagramMatching)

variable {X Y : Σ P : Diagram.PD, P.Orientation} (n : ℕ)

/-- A basis element of a crossing along an equality of its kind is the same basis element. -/
theorem cast_crossingGen {s s' : Bool} (e : (Sum.inl s : Bool ⊕ (Unit ⊕ Unit)) = Sum.inl s')
    (a : Bool × (Fin 2 ⊕ Fin 2)) :
    (Eq.rec (motive := fun k _ => FactorGen n k) (a : FactorGen n (.inl s)) e :
      FactorGen n (.inl s')) = (a : FactorGen n (.inl s')) := by
  obtain rfl := Sum.inl.inj e
  rfl

variable {m : _root_.KhovanovRozansky.LinkMarking X}
  {m' : _root_.KhovanovRozansky.LinkMarking Y}
  {σ : Fin X.1.numCrossings ≃. Fin Y.1.numCrossings}
  {τ : (toLinkMarking X.2 m).InternalMark ≃. (toLinkMarking Y.2 m').InternalMark}
  {α : Fin (toLinkMarking X.2 m).arcs.length ≃. Fin (toLinkMarking Y.2 m').arcs.length}
  {h₁ h₂ h₃ h₄ h₅}

omit τ in
/-- The matched factors of the first diagram with itself. -/
theorem positionMatching_trans_symm :
    (positionMatching m m' σ α).trans (positionMatching m m' σ α).symm =
      positionMatching m m (σ.trans σ.symm) (α.trans α.symm) := by
  refine PEquiv.ext fun r => ?_
  rcases r with c | a | k
  · show (Option.map Sum.inl (σ c)).bind _ = Option.map Sum.inl ((σ c).bind σ.symm)
    cases σ c <;> rfl
  · show (Option.map _ (α (arcEquiv m a))).bind _ =
      Option.map _ ((α (arcEquiv m a)).bind α.symm)
    cases α (arcEquiv m a) with
    | none => rfl
    | some b =>
      show Option.map _ (α.symm (arcEquiv m' ((arcEquiv m').symm b))) = _
      rw [Equiv.apply_symm_apply]
      rfl
  · rfl

/-- The matched marks of the first diagram with itself. -/
theorem markMatching_trans_symm :
    (markMatching m m' τ).trans (markMatching m m' τ).symm =
      markMatching m m (τ.trans τ.symm) := by
  refine PEquiv.ext fun x => Option.ext fun x' => ?_
  simp only [← Option.mem_def, PEquiv.mem_trans, PEquiv.mem_iff_mem, mem_markMatching]
  constructor
  · rintro ⟨y, hy, hy'⟩
    exact ⟨_, hy, hy'⟩
  · rintro ⟨u, hu, hu'⟩
    exact ⟨internalMarkEquiv Y.2 m' u, by rwa [Equiv.symm_apply_apply],
      by rwa [Equiv.symm_apply_apply]⟩

/-- A map that is linear over the outside of a matching of translated diagrams gives one linear
over the outside of the translated matching. -/
theorem isOutsideLinear_transferMap {p : ZMod 2} {h : ℤ}
    {f : (toLinkMarking X.2 m).Chain →ₗ[ℚ] (toLinkMarking Y.2 m').Chain}
    (hf : DiagramMatching.IsOutsideLinear (D := X.1.toLinkDiagram X.2) (D' := Y.1.toLinkDiagram Y.2)
      ⟨toLinkMarking X.2 m, toLinkMarking Y.2 m', h₁, h₂, σ, τ, α, h₃, h₄, h₅⟩ p (h : ZMod 2) f) :
    (discMatching m m' σ τ α).IsOutsideLinear n p h (transferMap n h₁ h₂ f) := by
  refine ⟨fun x x' hx v => transferMap_X_smul n h₁ h₂ (hf.1 _ _ (mem_markMatching.1 hx)) v, ?_⟩
  rintro (c | a | k) r' hr e g g' v
  · obtain ⟨c', hc', rfl⟩ := mem_positionMatching_crossing.1 hr
    refine (transferMap_replaceGen_crossing n h₁ h₂
      (fun t => hf.2.1 _ _ (.inl ⟨c, c', t, hc', rfl, rfl⟩)) (hf.2.2 c c' hc') g g' v).trans ?_
    refine congrArg (fun w => (_ : ℤ) • w) ?_
    rw [cast_crossingGen n e g, cast_crossingGen n e g']
    rfl
  · obtain ⟨b, hb, rfl⟩ := mem_positionMatching_arc.1 hr
    refine transferMap_replaceGen_arc n h₁ h₂ ?_ g g' v
    refine hf.2.1 _ _ (.inr ⟨arcEquiv m a, b, hb, rfl, ?_⟩)
    rw [markedArcRow, Equiv.apply_symm_apply]
  · exact absurd hr (Option.not_mem_none _)

end Canon.Bridge.KhovanovRozansky
