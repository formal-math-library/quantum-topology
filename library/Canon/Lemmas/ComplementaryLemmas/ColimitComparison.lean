import Canon.Lemmas.InfinityCat.LocalObjects.Restriction
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.SSet.CoconeSpaceAltSlice

/-!
# Maps out of a colimit cocone

A map of cocones from a colimit cocone compares its apex with the apex of the other cocone.  A functor
that keeps the first cocone a colimit keeps the second one a colimit exactly when it inverts this map.

## Main results

* `ComplementaryLemmas.mapsToColimit_iff_isInvertibleEdge`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial SSet InfinityCat

namespace ComplementaryLemmas

/-- A functor that keeps a colimit cocone a colimit keeps another cocone a colimit exactly when it
inverts the map of apexes. -/
theorem mapsToColimit_iff_isInvertibleEdge {K X Y : SSet.{u}} [Quasicategory Y] {q : K ⟶ X}
    {d e : (coconeSpace q) _⦋0⦌} (t : Edge d e) {F : X ⟶ Y} (hF : MapsToColimit F d) :
    MapsToColimit F e ↔
      Y.IsInvertibleEdge (F.app _ ((pullback.snd _ _ : coconeSpace q ⟶ X).app _ t.edge)) := by
  rw [mapsToColimit_iff_isColimitCocone] at hF ⊢
  obtain ⟨h, hh⟩ : ∃ h, coconeCylinder d = h := ⟨_, rfl⟩
  have hq : ι₀ ≫ h = q := hh ▸ ι₀_coconeCylinder d
  subst hq
  have ha : ι₁ ≫ h = const (coconeApex d) :=
    (congrArg (ι₁ ≫ ·) hh.symm).trans (ι₁_coconeCylinder d)
  have hd : (coconeSpaceToAltSlice (ι₀ ≫ h)).app _ d =
      altSlice.coconeVertex h (coconeApex d) ha := by
    rw [coconeSpaceToAltSlice_app_zero]
    exact altSlice.obj_ext (congrArg ((fst K Δ[0] ▷ Δ[1]) ≫ ·) hh) rfl
  rw [hh] at hF
  refine (isColimitCocone_comp_iff_isInvertibleEdge ha (ι₀_coconeCylinder e) (ι₁_coconeCylinder e)
    ((t.map (coconeSpaceToAltSlice (ι₀ ≫ h))).ofEq hd (coconeSpaceToAltSlice_app_zero e)) F
    hF).trans ((isInvertibleEdge_iff_edge _).trans (iff_of_eq
      (congrArg (fun s => Y.IsInvertibleEdge (F.app _ s)) ?_)))
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (coconeSpaceToAltSlice_comp_proj _) _) _

end ComplementaryLemmas
