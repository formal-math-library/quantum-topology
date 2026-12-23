/-
The gluing of the straight tetrahedra of the layers of the double.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.LayerMoves

/-!
# The gluing of the layers

When no triangle of a pattern has corners at both points, a tetrahedron of a layer of the straight
collar is free opposite its new vertex, lies on the cylinder of the flags opposite its old one and
is glued to tetrahedra of the same layer by its other two faces.  The double is such a pattern.

## Main results

* `FieldTheoryResults.Orbifold.SurfacePattern.mate_straightCollar_outer`, `mate_straightCollar_inner`: the
  gluing.
* `FieldTheoryResults.Orbifold.doubleCollar_faces`: the gluing in the double.
-/

open Set Function DefectTQFT
open scoped Manifold

noncomputable section

namespace FieldTheoryResults.Orbifold

namespace SurfacePattern

variable {S : BordismB.ClosedOrientedManifold 2} (P : SurfacePattern S) (above below : S.carrier)
  (hsep : ∀ (c : P.CornersAt above) (c' : P.CornersAt below), c.1.1 ≠ c'.1.1)
include hsep

/-- **The faces of a tetrahedron of the outer layer.** -/
theorem mate_straightCollar_outer (c : P.CornersAt above) :
    (P.straightCollar above below).mate
        (P.layerIndex above (T := P.innerLayer below) (.inr c), freshPosition false c.1.2) = none ∧
      (∃ (b : Fin P.flagCylinder.card) (l : Fin 4), (P.straightCollar above below).mate
        (P.layerIndex above (T := P.innerLayer below) (.inr c), oldPosition false c.1.2) =
          some (P.layerIndex above (T := P.innerLayer below)
            (.inl (P.layerIndex below (T := P.flagCylinder) (.inl b))), l)) ∧
      ∀ l, l ≠ freshPosition false c.1.2 → l ≠ oldPosition false c.1.2 →
        ∃ (c' : P.CornersAt above) (l' : Fin 4), (P.straightCollar above below).mate
          (P.layerIndex above (T := P.innerLayer below) (.inr c), l) =
            some (P.layerIndex above (T := P.innerLayer below) (.inr c'), l') := by
  have key : ∀ l, (P.straightCollar above below).mate
      (P.layerIndex above (T := P.innerLayer below) (.inr c), l) =
      (P.layerMateSum above (P.innerTop below) false (.inr c, l)).map
        fun b => (P.layerIndex above b.1, b.2) := fun l => P.layerMate_index (.inr c, l)
  refine ⟨?_, ⟨(P.flagTopFace c.1.1).1, (P.flagTopFace c.1.1).2, ?_⟩, fun l hl hl' => ?_⟩
  · rw [key, P.layerMateSum_fresh c]
    rfl
  · rw [key, P.layerMateSum_old c]
    have : P.innerTop below c.1.1 = (P.layerIndex below (T := P.flagCylinder)
        (.inl (P.flagTopFace c.1.1).1), (P.flagTopFace c.1.1).2) :=
      P.layerTopFace_other fun c' e => hsep c c' e.symm
    rw [this]
    rfl
  · obtain ⟨hp, hlp⟩ := liftPosition_predAbove false c.1.2 l hl hl'
    refine ⟨P.cornerAcross above c _ hp,
      liftPosition (P.opposite (c.1.1, c.1.2.predAbove l) c.1.2)
        (P.mate (c.1.1, c.1.2.predAbove l)).2, ?_⟩
    rw [key]
    nth_rw 1 [← hlp]
    rw [P.layerMateSum_lift c hp]
    rfl

/-- **The faces of a tetrahedron of the inner layer.** -/
theorem mate_straightCollar_inner (c : P.CornersAt below) :
    (P.straightCollar above below).mate (P.layerIndex above (T := P.innerLayer below)
        (.inl (P.layerIndex below (T := P.flagCylinder) (.inr c))), freshPosition true c.1.2) =
          none ∧
      (∃ (b : Fin P.flagCylinder.card) (l : Fin 4), (P.straightCollar above below).mate
        (P.layerIndex above (T := P.innerLayer below)
          (.inl (P.layerIndex below (T := P.flagCylinder) (.inr c))), oldPosition true c.1.2) =
          some (P.layerIndex above (T := P.innerLayer below)
            (.inl (P.layerIndex below (T := P.flagCylinder) (.inl b))), l)) ∧
      ∀ l, l ≠ freshPosition true c.1.2 → l ≠ oldPosition true c.1.2 →
        ∃ (c' : P.CornersAt below) (l' : Fin 4), (P.straightCollar above below).mate
          (P.layerIndex above (T := P.innerLayer below)
            (.inl (P.layerIndex below (T := P.flagCylinder) (.inr c))), l) =
            some (P.layerIndex above (T := P.innerLayer below)
              (.inl (P.layerIndex below (T := P.flagCylinder) (.inr c'))), l') := by
  have key : ∀ l, (P.straightCollar above below).mate (P.layerIndex above (T := P.innerLayer below)
      (.inl (P.layerIndex below (T := P.flagCylinder) (.inr c))), l) =
      (P.layerMateSum above (P.innerTop below) false
        (.inl (P.layerIndex below (T := P.flagCylinder) (.inr c)), l)).map
        fun b => (P.layerIndex above b.1, b.2) :=
    fun l => P.layerMate_index (T := P.innerLayer below)
      (.inl (P.layerIndex below (T := P.flagCylinder) (.inr c)), l)
  have inner : ∀ l, (P.innerLayer below).mate
      (P.layerIndex below (T := P.flagCylinder) (.inr c), l) =
      (P.layerMateSum below P.flagTopFace true (.inr c, l)).map
        fun b => (P.layerIndex below b.1, b.2) := fun l => P.layerMate_index (.inr c, l)
  refine ⟨?_, ⟨(P.flagTopFace c.1.1).1, (P.flagTopFace c.1.1).2, ?_⟩, fun l hl hl' => ?_⟩
  · have hn : (P.innerLayer below).mate
        (P.layerIndex below (T := P.flagCylinder) (.inr c), freshPosition true c.1.2) = none := by
      rw [inner, P.layerMateSum_fresh c]
      rfl
    refine (key _).trans (Option.map_eq_none_iff.2 (Option.eq_none_iff_forall_ne_some.2 ?_))
    intro d e
    rcases P.layerMateSum_cases (T := P.innerLayer below) e with ⟨u, m, d', hd, h, -⟩ | ⟨c', h, -⟩ |
      ⟨c', -, h⟩ | ⟨c', p, hp, h, -⟩
    · obtain ⟨h₁, rfl⟩ := Prod.ext_iff.1 h
      obtain rfl := Sum.inl.inj h₁
      exact Option.some_ne_none _ (hd.symm.trans hn)
    · obtain ⟨h₁, -⟩ := Prod.ext_iff.1 h
      have h₂ := Sum.inl.inj h₁
      rw [show P.innerTop below c'.1.1 = _ from
        P.layerTopFace_other fun c'' e' => hsep c' c'' e'.symm] at h₂
      exact Sum.inr_ne_inl ((P.layerIndex below).injective h₂)
    · exact Sum.inl_ne_inr (congrArg Prod.fst h)
    · exact Sum.inl_ne_inr (congrArg Prod.fst h)
  · have h : (P.innerLayer below).mate
        (P.layerIndex below (T := P.flagCylinder) (.inr c), oldPosition true c.1.2) =
        some (P.layerIndex below (T := P.flagCylinder) (.inl (P.flagTopFace c.1.1).1),
          (P.flagTopFace c.1.1).2) := by
      rw [inner, P.layerMateSum_old c]
      rfl
    exact (key _).trans (congrArg (Option.map _)
      (P.layerMateSum_inl (x := above) (T := P.innerLayer below) (after := false) h))
  · obtain ⟨hp, hlp⟩ := liftPosition_predAbove true c.1.2 l hl hl'
    have h : (P.innerLayer below).mate (P.layerIndex below (T := P.flagCylinder) (.inr c), l) =
        some (P.layerIndex below (T := P.flagCylinder) (.inr (P.cornerAcross below c _ hp)),
          liftPosition (P.opposite (c.1.1, c.1.2.predAbove l) c.1.2)
            (P.mate (c.1.1, c.1.2.predAbove l)).2) := by
      rw [inner]
      nth_rw 1 [← hlp]
      rw [P.layerMateSum_lift c hp]
      rfl
    exact ⟨_, _, (key _).trans (congrArg (Option.map _)
      (P.layerMateSum_inl (x := above) (T := P.innerLayer below) (after := false) h))⟩

end SurfacePattern

variable {g : ℕ} {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)} {h₀ : 1 + g ≤ g + 2}
  {K : ℝ × ℝ × ℝ → ℂ} (hδ : IsRegionPattern g δ) (hK : IsRegionChart h₀ δ K)

/-- **The gluing of a straight tetrahedron of the double**: free opposite the new vertex, on the
cylinder of the flags opposite the old one, glued to straight ones by the other faces. -/
theorem doubleCollar_faces (t : Fin (doubleCollar hδ hK).card)
    (ht : ¬ IsCollarCore hδ hK t) :
    ∃ x c, (∀ y, (doubleCollar hδ hK).cell t y =
        (doublePattern hδ hK).layerPoint (!regionAbove x)
          (doubleIndex g (x, c), poleIdx (regionAbove x)) y) ∧
      (doubleCollar hδ hK).mate
        (t, freshPosition (!regionAbove x) (poleIdx (regionAbove x))) = none ∧
      (∃ b, (doubleCollar hδ hK).mate
        (t, oldPosition (!regionAbove x) (poleIdx (regionAbove x))) = some b ∧
          IsCollarCore hδ hK b.1) ∧
      ∀ l, l ≠ freshPosition (!regionAbove x) (poleIdx (regionAbove x)) →
        l ≠ oldPosition (!regionAbove x) (poleIdx (regionAbove x)) →
        ∃ b, (doubleCollar hδ hK).mate (t, l) = some b ∧ ¬ IsCollarCore hδ hK b.1 := by
  obtain ⟨u, rfl⟩ := ((doublePattern hδ hK).layerIndex (doublePole g δ true)
    (T := (doublePattern hδ hK).innerLayer (doublePole g δ false))).surjective t
  have hsep := doublePattern_corners_ne hδ hK
  rcases u with t | a
  · obtain ⟨u, rfl⟩ := ((doublePattern hδ hK).layerIndex (doublePole g δ false)
      (T := (doublePattern hδ hK).flagCylinder)).surjective t
    rcases u with b | a
    · exact absurd ⟨b, rfl⟩ ht
    · obtain ⟨x, c, ha, hx⟩ := doublePattern_cornersAt hδ hK a
      obtain ⟨h₁, ⟨b, m, h₂⟩, h₃⟩ :=
        (doublePattern hδ hK).mate_straightCollar_inner _ _ hsep a
      have hk : a.1.2 = poleIdx (regionAbove x) := by rw [ha, hx]
      rw [hk] at h₁ h₂ h₃
      refine ⟨x, c, fun y => ?_, ?_, ⟨(_, m), ?_, b, rfl⟩, fun l hl hl' => ?_⟩
      · rw [hx]
        exact ((doublePattern hδ hK).cell_straightCollar_inner _ _ a y).trans
          ((doublePattern_shrink_layerPoint hδ hK a y).trans
            (congrArg (fun p => (doublePattern hδ hK).layerPoint true p y) ha))
      · rw [hx] at h₁ ⊢
        exact h₁
      · rw [hx] at h₂ ⊢
        exact h₂
      · simp only [hx, Bool.not_false] at hl hl'
        obtain ⟨c', l', h⟩ := h₃ l (by rwa [hx]) (by rwa [hx])
        refine ⟨_, h, fun ⟨b', hb'⟩ => ?_⟩
        exact Sum.inl_ne_inr (((doublePattern hδ hK).layerIndex _).injective
          (Sum.inl.inj (((doublePattern hδ hK).layerIndex _).injective hb')))
  · obtain ⟨x, c, ha, hx⟩ := doublePattern_cornersAt hδ hK a
    obtain ⟨h₁, ⟨b, m, h₂⟩, h₃⟩ := (doublePattern hδ hK).mate_straightCollar_outer _ _ hsep a
    have hk : a.1.2 = poleIdx (regionAbove x) := by rw [ha, hx]
    rw [hk] at h₁ h₂ h₃
    refine ⟨x, c, fun y => ?_, ?_, ⟨(_, m), ?_, b, rfl⟩, fun l hl hl' => ?_⟩
    · rw [hx]
      exact ((doublePattern hδ hK).cell_straightCollar_outer _ _ a y).trans
        (congrArg (fun p => (doublePattern hδ hK).layerPoint false p y) ha)
    · rw [hx] at h₁ ⊢
      exact h₁
    · rw [hx] at h₂ ⊢
      exact h₂
    · simp only [hx, Bool.not_true] at hl hl'
      obtain ⟨c', l', h⟩ := h₃ l (by rwa [hx]) (by rwa [hx])
      refine ⟨_, h, fun ⟨b', hb'⟩ => ?_⟩
      exact Sum.inl_ne_inr (((doublePattern hδ hK).layerIndex _).injective hb')

end FieldTheoryResults.Orbifold

end
