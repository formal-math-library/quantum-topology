import Canon.Lemmas.ConformalNet.VerticalUnique
import Canon.Lemmas.FieldTheoryResults.ConformalNets.RealisedFusion

/-!
# Vertical composition of sectors as realised Connes fusion

A vertical fusion of sectors is a realised Connes fusion over any chosen standard form of the
middle half circle, and a vacuum sector is isomorphic to the standard bimodule. So, once standard
forms are chosen, realised fusion gives vertical composition of intertwiners with its associator
and unitors, and by strong additivity each of these maps of bimodules is an intertwiner of sectors.

## Main results

* `FieldTheoryResults.ConformalNets.exists_realisation_of_isVerticalFusion`: the realisation.
* `FieldTheoryResults.ConformalNets.exists_iso_of_isVacuum`: the unit.
* `FieldTheoryResults.ConformalNets.exists_sector_hom_verticalMap`: composites of intertwiners.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

variable {A B : Net} {D E F : BicolouredNet A B}

/-- A unitary equivalence of bimodules is an isometric isomorphism. -/
theorem exists_isometric_iso {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {X Y : Bimodule M N}
    (h : X.IsUnitarilyEquivalent Y) : ∃ i : X ≅ Y, ∀ v, ‖i.hom.toCLM v‖ = ‖v‖ := by
  obtain ⟨U, hl, hr⟩ := h
  exact ⟨Bimodule.isoOfUnitary U hl hr, U.norm_map⟩

/-- **A vertical fusion is realised over every standard form of the middle algebra.** -/
theorem exists_realisation_of_isVerticalFusion {H : Sector D E} {K : Sector E F} {L : Sector D F}
    (h : H.IsVerticalFusion K L) (S : StandardForm (E.alg BiInterval.standard).alg) :
    ∃ r : Realisation S H.toBimodule K.toBimodule L.toBimodule,
      ∀ v, ‖r.iso.hom.toCLM v‖ = ‖v‖ := by
  obtain ⟨S', R', a, hal, har⟩ := h
  let R := VonNeumannAlgebra.ConnesFusion.fusion S H.toBimodule K.toBimodule
  obtain ⟨e, hel, her⟩ := R.exists_unitary_change R'
  refine ⟨⟨R, Bimodule.isoOfUnitary (e.trans a) (fun x v => ?_) (fun y v => ?_)⟩,
    (e.trans a).norm_map⟩
  · show a (e (R.toBimodule.left x v)) = L.toBimodule.left x (a (e v))
    rw [hel, hal]
  · show a (e ((R.toBimodule.right y).unop v)) = (L.toBimodule.right y).unop (a (e v))
    rw [her, har]

/-- **A vacuum sector is isomorphic to the standard bimodule of some standard form.** -/
theorem exists_iso_of_isVacuum {H : Sector D D} (h : H.IsVacuum) :
    ∃ (S : StandardForm (D.alg BiInterval.standard).alg) (u : S.toBimodule ≅ H.toBimodule),
      ∀ v, ‖u.hom.toCLM v‖ = ‖v‖ := by
  obtain ⟨S, hS⟩ := h
  exact ⟨S, exists_isometric_iso hS⟩

/-- An intertwiner of sectors as a map of their bimodules. -/
def sectorHomToBimodule {H K : Sector D E} (f : Sector.Hom H K) :
    H.toBimodule ⟶ K.toBimodule where
  toCLM := f.toCLM
  comp_left x := f.comm_upper _ BiInterval.isUpper_standard x
  comp_right y :=
    f.comm_lower _ BiInterval.isLower_standard_reverse (E.map BiInterval.standard.flip y)

/-- **Vertical composition of intertwiners**: the fused map of two intertwiners between realised
vertical fusions is an intertwiner. -/
theorem exists_sector_hom_verticalMap {H H' : Sector D E} {K K' : Sector E F} {L L' : Sector D F}
    {S : StandardForm (E.alg BiInterval.standard).alg}
    (hA : A.IsConformal) (hB : B.IsConformal) (hD : D.IsDefect) (hF : F.IsDefect)
    (r : Realisation S H.toBimodule K.toBimodule L.toBimodule)
    (r' : Realisation S H'.toBimodule K'.toBimodule L'.toBimodule)
    (f : Sector.Hom H H') (g : Sector.Hom K K') :
    ∃ k : Sector.Hom L L',
      sectorHomToBimodule k = r.map r' (sectorHomToBimodule f) (sectorHomToBimodule g) := by
  obtain ⟨k, hk⟩ := Sector.exists_hom hA hB hD hF
    (r.map r' (sectorHomToBimodule f) (sectorHomToBimodule g))
  exact ⟨k, Bimodule.Hom.ext hk⟩

/-- An isomorphism of the bimodules of two sectors between defects comes from mutually inverse
intertwiners; in particular the associator and the unitors of vertical composition do. -/
theorem exists_sector_iso {H K : Sector D E} (hA : A.IsConformal) (hB : B.IsConformal)
    (hD : D.IsDefect) (hE : E.IsDefect) (i : H.toBimodule ≅ K.toBimodule) :
    ∃ (f : Sector.Hom H K) (g : Sector.Hom K H),
      sectorHomToBimodule f = i.hom ∧ sectorHomToBimodule g = i.inv := by
  obtain ⟨f, hf⟩ := Sector.exists_hom hA hB hD hE i.hom
  obtain ⟨g, hg⟩ := Sector.exists_hom hA hB hD hE i.inv
  exact ⟨f, g, Bimodule.Hom.ext hf, Bimodule.Hom.ext hg⟩

end FieldTheoryResults.ConformalNets
