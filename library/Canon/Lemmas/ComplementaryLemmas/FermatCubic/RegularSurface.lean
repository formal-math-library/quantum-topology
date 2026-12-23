import Canon.AlgebraicGeometry.Surface.Basic
import Canon.Lemmas.ComplementaryLemmas.FermatCubic.Surface
import Canon.Lemmas.ComplementaryLemmas.MinimalSurface.Extension

/-!
# The product of the Fermat cubic with itself is a regular surface

Over an algebraically closed field every rational map to it from a regular surface is a morphism.
The surface need not lie over the field: functions with roots of arbitrarily high degree extend.

## Main results

* `ComplementaryLemmas.isRegularSurface_fermatSurface`.
* `ComplementaryLemmas.exists_toRationalMap_eq_fermatSurface`.
-/

open CategoryTheory Limits AlgebraicGeometry
open FurtherNotions.WeierstrassScheme

universe u

namespace ComplementaryLemmas

/-- The product of the Fermat cubic with itself over an algebraically closed field in which `3` is
invertible is a regular surface. -/
theorem isRegularSurface_fermatSurface {k : Type u} [Field k] [IsAlgClosed k] (h3 : (3 : k) ≠ 0) :
    (fermatSurface k).IsRegularSurface := by
  have := smoothOfRelativeDimension_fermatSurfaceMap h3
  have : Smooth (fermatSurfaceMap k) := SmoothOfRelativeDimension.smooth 2 _
  have := isIntegral_fermatSurface h3
  have := LocallyOfFiniteType.isLocallyNoetherian (fermatSurfaceMap k)
  have : CompactSpace (fermatSurface k) :=
    QuasiCompact.compactSpace_of_compactSpace (fermatSurfaceMap k)
  exact
    { isRegularLocalRing_stalk := isRegularLocalRing_stalk_of_smooth (fermatSurfaceMap k)
      isSeparated_terminal_from := by
        rw [← terminal.comp_from (fermatSurfaceMap k)]
        infer_instance
      topologicalKrullDim_eq_two :=
        topologicalKrullDim_eq_of_smoothOfRelativeDimension (fermatSurfaceMap k) 2 }

/-- **Rational maps from regular surfaces to the product of the Fermat cubic with itself are
morphisms**, over an algebraically closed field in which `3` is invertible. -/
theorem exists_toRationalMap_eq_fermatSurface {k : Type u} [Field k] [IsAlgClosed k]
    (h3 : (3 : k) ≠ 0) {Y : Scheme.{u}} (hY : Y.IsRegularSurface)
    (e : Y.PartialMap (fermatSurface k)) :
    ∃ g : Y ⟶ fermatSurface k, g.toRationalMap = e.toRationalMap := by
  have := hY.toIsIntegral
  obtain ⟨y, hy⟩ := e.dense_domain.nonempty
  have : Nonempty e.domain := ⟨y, hy⟩
  obtain ⟨t, ht⟩ := MinimalSurface.exists_comp_eq_of_forall e.domain
    (e.hom ≫ fermatSurfaceMap k) fun r =>
    MinimalSurface.exists_appTop_eq_of_forall_pow e.domain _ fun n => by
      obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq r n.succ_pos
      exact ⟨_, n.lt_succ_self, (e.hom ≫ fermatSurfaceMap k).appTop
        ((Scheme.ΓSpecIso (.of k)).inv w), by rw [← map_pow, ← map_pow, hw]⟩
  obtain ⟨g, -, hg⟩ := exists_hom_fermatSurface h3 hY.isRegularLocalRing_stalk
    hY.topologicalKrullDim_eq_two.le t e ht.symm
  exact ⟨g, MinimalSurface.toRationalMap_eq_of_comp_eq e g hg⟩

end ComplementaryLemmas
