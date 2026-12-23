import Canon.Lemmas.BandInsulator.SymmorphicBundles

/-!
# Restrictions along the section of a symmorphic symmetry

* `AltlandZirnbauer.LatticeSymmetry.Symmorphic.isRestriction_iff_iso_toPoint`: a restriction is a
  copy of the bundle itself, on which the point group acts through the lifts of the section.
-/

noncomputable section

open KTheory Bundle

namespace AltlandZirnbauer.LatticeSymmetry.Symmorphic

variable {d : ℕ} {σ : LatticeSymmetry d} (s : σ.Symmorphic)

/-- **The restrictions of a graded bundle are the copies of one**: the bundle with the action of the
point group through the section.  So every bundle has a restriction, unique up to isomorphism. -/
theorem isRestriction_iff_iso_toPoint {T : GradedTwistedBundle σ.twist (.trivial _)}
    {T' : GradedTwistedBundle s.twist (.trivial _)} :
    s.IsRestriction T T' ↔ T'.Iso (s.toPoint T) := by
  refine ⟨s.iso_toPoint_of_isRestriction, fun ⟨f, ⟨hc, hc', he⟩, hg⟩ =>
    ⟨f, hc, hc', hg, fun e g hg {x y} h h' v => (he (s.map e) h' v).trans ?_⟩⟩
  exact op_eq_of_eq T.toTwistedBundle (s.eq_of_map
    (by rw [s.rightHom_sectionLift, s.rightHom_map, hg, s.proj_sec]) (s.map_sectionLift _)) _ h _

end AltlandZirnbauer.LatticeSymmetry.Symmorphic
