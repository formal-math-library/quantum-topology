/-
Colimits of sections whose values stay colimits after every transport.
-/
import Canon.Lemmas.InfinityCat.RelativeColimitTransport
import Canon.Lemmas.InfinityCat.SectionColimitFull

/-!
# Colimits of sections from transported values

A cocone of sections of a coCartesian fibration is a colimit cocone as soon as its values become
colimit cocones after every transport (Lurie, *Higher topos theory*, Propositions 4.3.1.10 and
5.1.2.2): no transport has to preserve other colimits.

## Main results

* `FieldTheoryResults.DefectTriple.isColimitCocone_sections_of_transports`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {K L X S : SSet.{u}} [Quasicategory S] {q : X ⟶ S} {u : L ⟶ S}

/-- **A cocone of sections with values that stay colimit cocones after transport is a colimit
cocone.** -/
theorem isColimitCocone_sections_of_transports (hq : IsCoCartesianFibration q)
    {h : K ⊗ Δ[1] ⟶ (sections q u : SSet.{u})} {x : (sections q u : SSet.{u}) _⦋0⦌}
    (hx : ι₁ ≫ h = SSet.const x)
    (H : ∀ (l : L _⦋0⦌) {t : S _⦋0⦌} (f : Edge (u.app _ l) t), ∃ T, IsAssociatedFunctor q f T ∧
      IsColimitCocone (h ≫ sectionValue q u l ≫ T) ((sectionValue q u l ≫ T).app _ x)) :
    IsColimitCocone h x := by
  refine isColimitCocone_sections hx fun l z hz hza => ?_
  refine relativeCones.isInitialOver_toDiagrams hq z fun c hc hpath => ?_
  refine relativeCones.isColimitInFibre_of_isCoCartesianPath_of_map hq c hpath
    fun {s t} f k x' hk hx' => ?_
  rw [hc] at hk hx'
  have hxv : x'.1 = ((sectionValue q u l).app _ x).1 := by
    rw [hx', hza]
    refine (congrArg (fun φ : L ⟶ X => φ.app _ l)
      (homVertexEquiv_symm_app_eq_lift_comp_uncurry (sections q u).ι x)).trans ?_
    exact congrArg (fun w => (MonoidalClosed.uncurry (sections q u).ι).app _ w)
      (Prod.ext (SSet.const_app_vertex l x).symm (SSet.const_app_vertex x l))
  obtain rfl : s = u.app _ l := ((vertex_mem_fibre_iff q s x'.1).1 x'.2).symm.trans
    ((congrArg (q.app _) hxv).trans
      ((vertex_mem_fibre_iff q _ _).1 ((sectionValue q u l).app _ x).2))
  obtain rfl : x' = (sectionValue q u l).app _ x := Subtype.ext hxv
  obtain rfl : k = h ≫ sectionValue q u l := by
    rw [← cancel_mono (fibre q (u.app _ l)).ι, hk, hz, Category.assoc, sectionValue,
      Subcomplex.lift_ι, MonoidalClosed.uncurry_natural_left]
    ext d y
    rfl
  obtain ⟨T, hT, hcol⟩ := H l f
  exact ⟨T, hT, hcol⟩

end FieldTheoryResults.DefectTriple

end
