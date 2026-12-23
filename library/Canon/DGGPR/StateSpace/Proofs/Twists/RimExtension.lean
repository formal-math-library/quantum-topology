/-
The twist about a rim extends over the outside without moving the rows of points.
-/
import Canon.Bridge.Proofs.Surface.HandleTwists
import Canon.DefectTQFT.Proofs.RT.Handlebody.Rim.Core
import Canon.DGGPR.StateSpace.Proofs.Twists.TurnsLeft

/-!
# The twist about a rim and the rows of points

The turn in a hole moves only points in discs round the axis of the hole, all right of `3/2`.  So
the diffeomorphism of the outside of the handlebody that extends the twist about a rim fixes the
boundary left of `1`, where the rows of marked points lie, and respects the collar over it.

## Main results

* `FieldTheoryResults.DGGPR.rimTurn_of_fst_lt`: the turn fixes the points left of `3/2`.
* `FieldTheoryResults.DGGPR.exists_rimTurnDiffeo_left`: the extension.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter DefectTQFT DefectTQFT.HandlebodyModel
open DGGPR.StateSpace
open DGGPR.StateSpace.SphereGluing (turnInv turnInv_turnInv)
open Canon.StandardSurface (rimCircle exists_isDehnTwist_handleCurves)

noncomputable section

namespace FieldTheoryResults.DGGPR

variable {g : ℕ}

/-- The turn in a hole fixes the points left of `3/2`. -/
theorem rimTurn_of_fst_lt (j : ℕ) (A : ℝ → ℝ) {q : ℝ × ℝ × ℝ} (hq : q.1 < 3 / 2) :
    rimTurn g j A q = q := by
  refine rimTurn_of_far ?_
  by_contra hne
  rw [not_or, not_not, not_lt] at hne
  obtain ⟨hW, hv⟩ := hne
  have hR := (rimRadiusSq_mem (g := g) (rimWindow_bounds hW).2).2
  simp only [rimReading, Complex.normSq_mk, holeMiddle] at hv
  nlinarith [Nat.cast_nonneg (α := ℝ) j, mul_self_nonneg q.2.1]

variable (g) in
/-- The place in space of a point of the collar of the outside. -/
theorem continuous_fst_turnInv_inCollar :
    Continuous fun p => (turnInv (Complement.toSpace g ((Complement.bordism g).inCollar p))).1 := by
  have e : ∀ p : EuclideanHalfSpace 1 × (Handlebody.surface g).carrier,
      turnInv (Complement.toSpace g ((Complement.bordism g).inCollar p)) =
        Knot.coords3 (Canon.DoubleModel.spaceCollar (g + 1) (p.2, -p.1.1 0)) := fun p => by
    rw [Complement.toSpace_inCollar g p.1 p.2, turnInv_turnInv]
  simp only [e]
  exact continuous_fst.comp (Knot.coords3.continuous.comp
    ((Canon.DoubleModel.isLocalDiffeomorph_spaceCollar (g := g + 1)).contMDiff.continuous.comp
      (by fun_prop)))

/-- **The twist about a rim extends over the outside without moving the left part.** -/
theorem exists_rimTurnDiffeo_left (j : Fin (g + 1)) :
    ∃ (Ψ : (Complement.bordism g).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯
        (Complement.bordism g).carrier)
      (f : (Handlebody.surface g).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (Handlebody.surface g).carrier),
      (Complement.bordism g).orientation.Preserves (Complement.bordism g).orientation Ψ ∧
      (∀ w, Complement.toSpace g (Ψ.symm w) =
        outsideMap (rimTurn g j (-rimAngle)) (Complement.toSpace g w)) ∧
      (∀ y, Ψ ((Complement.bordism g).inEnd y) = (Complement.bordism g).inEnd (f y)) ∧
      (Handlebody.surface g).orientation.Preserves (Handlebody.surface g).orientation f ∧
      (∀ y ∈ leftPart g, f y = y) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × (Handlebody.surface g).carrier,
        f p.2 ∈ leftPart g → Manifold.halfLineCoord p.1 < ε →
        Ψ ((Complement.bordism g).inCollar p) = (Complement.bordism g).inCollar (p.1, f p.2)) ∧
      ∀ t : Surface.Mod (Handlebody.surface g).orientation
          (∅ : Set (Handlebody.surface g).carrier),
        Surface.IsDehnTwist (Handlebody.surface g).orientation ∅ (rimCircle (g + 1) j) t →
        ∃ F : Surface.diffeoGroup (Handlebody.surface g).orientation
            (∅ : Set (Handlebody.surface g).carrier),
          QuotientGroup.mk F = t ∧ (F : _ ≃ₜ _) = f.toHomeomorph := by
  have huniq : ∀ o : Manifold.Orientation (𝓡 2) (Canon.HandlebodyProfile.Surface (g + 1)),
      o = Canon.StandardSurface.leftOrientation (g + 1) →
      (∃ s, Surface.IsDehnTwist o ∅ (rimCircle (g + 1) j) s) ∧
      ∀ s u : Surface.Mod o (∅ : Set (Canon.HandlebodyProfile.Surface (g + 1))),
        Surface.IsDehnTwist o ∅ (rimCircle (g + 1) j) s →
        Surface.IsDehnTwist o ∅ (rimCircle (g + 1) j) u → s = u := by
    rintro o rfl
    exact ⟨((exists_isDehnTwist_handleCurves _).1 j).2, fun _ _ => isDehnTwist_left_eq⟩
  obtain ⟨⟨t₀, ht₀⟩, hu⟩ := huniq (Handlebody.surface g).orientation
    (DefectTQFT.AGS.handlebodySurface_orientation g)
  obtain ⟨Ψ, f, F, hF, hFf, hΨ, hΨT, hbd⟩ := exists_rimExtension j ht₀
  have hfix : ∀ w, (turnInv (Complement.toSpace g w)).1 < 3 / 2 → Ψ w = w := fun w hw => by
    have e : Ψ.symm w = w := by
      apply Complement.injective_toSpace g
      rw [hΨT, outsideMap]
      split_ifs with h
      · exact h.symm
      · rw [rimTurn_of_fst_lt j _ hw, turnInv_turnInv]
    conv_lhs => rw [← e]
    exact Ψ.apply_symm_apply w
  have hplace : ∀ y, turnInv (Complement.toSpace g ((Complement.bordism g).inEnd y)) =
      surfacePlace g y := fun y => by rw [toSpace_inEnd, turnInv_turnInv]
  have hinj : Injective (Complement.bordism g).inEnd := fun x y h =>
    congrArg Prod.snd ((Complement.bordism g).injective_inCollar h)
  have hleft : ∀ y ∈ leftPart g, f y = y := fun y (hy : (surfacePlace g y).1 < 1) =>
    hinj ((hbd y).symm.trans (hfix _ (by rw [hplace]; linarith)))
  have hc := continuous_fst_turnInv_inCollar g
  obtain ⟨ε, hε, h⟩ := Manifold.exists_forall_halfLineCoord_lt_mem
    (O := {p | (turnInv (Complement.toSpace g ((Complement.bordism g).inCollar p))).1 < 3 / 2} ∪
      {p | 1 < (turnInv (Complement.toSpace g ((Complement.bordism g).inEnd p.2))).1})
    ((isOpen_lt hc continuous_const).union (isOpen_lt continuous_const
      (hc.comp (continuous_const.prodMk continuous_snd))))
    fun x => by
      rcases lt_or_ge (turnInv (Complement.toSpace g ((Complement.bordism g).inEnd x))).1
        (3 / 2) with hx | hx
      · exact Or.inl hx
      · exact Or.inr (show (1 : ℝ) < _ from lt_of_lt_of_le (by norm_num) hx)
  have hf : (Handlebody.surface g).orientation.Preserves (Handlebody.surface g).orientation f := by
    have h := F.2.1.1.2.2
    rw [hFf] at h
    exact h
  refine ⟨Ψ, f, hΨ, hΨT, hbd, hf, hleft, ⟨ε, hε, fun p hp hs => ?_⟩,
    fun t ht => ⟨F, hF.trans (hu _ _ ht₀ ht), hFf⟩⟩
  have hfp : f p.2 = p.2 := f.injective (hleft _ hp)
  rw [hfp] at hp ⊢
  refine hfix _ ((h p hs).resolve_right fun h' : (1 : ℝ) < _ => ?_)
  rw [hplace] at h'
  exact lt_irrefl _ (h'.trans (show (surfacePlace g p.2).1 < 1 from hp))

end FieldTheoryResults.DGGPR

end
