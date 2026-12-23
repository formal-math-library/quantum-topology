import Canon.CobordismProgram.SpectrumRealisation
import Canon.Lemmas.CobordismProgram.Realization.Counit
import Canon.Lemmas.StableHomotopy.Basic

/-!
# Realisation is left adjoint to the singular complex of spectra

The units and counits of realisation and singular complex of the levels are maps of spectra.  The
counit induces bijections on the homotopy groups of every level, so it is a weak equivalence.

## Main definitions

* `CobordismProgram.realisationUnit`: the natural map `E ⟶ Sing |E|`.
* `CobordismProgram.realisationCounit`: the natural map `|Sing X| ⟶ X`.
* `CobordismProgram.realisationAdjunction`: the adjunction.

## Main results

* `CobordismProgram.weakEquivalences_realisationCounit`: `|Sing X| ⟶ X` is a weak equivalence.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open scoped unitInterval

noncomputable section

namespace CobordismProgram

/-- The structure map of a realisation on the points of a simplex. -/
theorem structMap_spectrumRealisation_toTopSimplexMap (E : SSet.Spectrum.{u}) (n : ℕ)
    {k : SimplexCategory} (x : (E.X n).obj (op k)) (e : (Δ[1] : SSet.{u}).obj (op k))
    (z : _root_.stdSimplex ℝ (Fin (k.len + 1))) :
    (spectrumRealisation.obj E).structMap n (intervalWeight e z, SSet.toTopSimplexMap x z) =
      SSet.toTopSimplexMap ((E.σ n).app (op k) (x, e)) z := by
  have h : (Realization.prodInterval (E.X n)).symm (SSet.toTopSimplexMap x z, intervalWeight e z) =
      SSet.toTopSimplexMap ((x, e) : (E.X n ⊗ Δ[1]).obj (op k)) z :=
    (Homeomorph.symm_apply_eq _).2 (Prod.ext
      (Realization.base_toTopSimplexMap ((x, e) : (E.X n ⊗ Δ[1]).obj (op k)) z).symm
      (Realization.height_toTopSimplexMap ((x, e) : (E.X n ⊗ Δ[1]).obj (op k)) z).symm)
  exact (congrArg (fun q => SSet.toTop.map (E.σ n) q) h).trans
    (SSet.toTop_map_toTopSimplexMap (E.σ n) _ z)

/-- **A spectrum maps naturally to the singular complex of its realisation.** -/
def realisationUnit : 𝟭 SSet.Spectrum.{u} ⟶ spectrumRealisation ⋙ singularSpectrum where
  app E :=
    SSet.Spectrum.Hom.mk (fun n => sSetTopAdj.unit.app (E.X n))
      (fun n => by
        ext k p
        apply (TopCat.toSSetObjEquiv _ k).injective
        ext z
        let f : k.unop ⟶ ⦋0⦌ := SimplexCategory.const k.unop ⦋0⦌ 0
        have hx : (E.base n).app k p = (E.X n).map f.op ((E.base n).app (op ⦋0⦌) PUnit.unit) :=
          NatTrans.naturality_apply (E.base n) f.op PUnit.unit
        change SSet.toTopSimplexMap ((E.base n).app k p) z = realisedBase E n
        rw [hx, SSet.toTopSimplexMap_map]
        exact congrArg _ (Subsingleton.elim (α := _root_.stdSimplex ℝ (Fin 1)) _ _))
      fun n => by
        ext k p
        apply (TopCat.toSSetObjEquiv _ k).injective
        ext z
        exact (structMap_spectrumRealisation_toTopSimplexMap E n p.1 p.2 z).symm
  naturality E E' f := SSet.Spectrum.Hom.ext (funext fun n => sSetTopAdj.unit.naturality (f.app n))

/-- The counit of one spectrum: evaluation of singular simplices. -/
def realisationCounitAt (X : SequentialSpectrum.{u}) :
    spectrumRealisation.obj (singularSpectrum.obj X) ⟶ X where
  app n := (sSetTopAdj.counit.app (TopCat.of (X.space n))).hom
  app_base n := (Realization.counit_toTopSimplexMap _ _).trans rfl
  app_structMap n t q := by
    obtain ⟨k, ⟨x, e⟩, z, h⟩ := SSet.exists_toTopSimplexMap_eq
      ((Realization.prodInterval ((singularSpectrum.obj X).X n)).symm (q, t))
    have hp := congrArg (Realization.prodInterval ((singularSpectrum.obj X).X n)) h
    rw [Homeomorph.apply_symm_apply] at hp
    obtain ⟨hq, ht⟩ := Prod.ext_iff.1 hp
    obtain rfl : SSet.toTopSimplexMap x z = q :=
      (Realization.base_toTopSimplexMap
        ((x, e) : ((singularSpectrum.obj X).X n ⊗ Δ[1]).obj (op k)) z).symm.trans hq
    obtain rfl : intervalWeight e z = t :=
      (Realization.height_toTopSimplexMap
        ((x, e) : ((singularSpectrum.obj X).X n ⊗ Δ[1]).obj (op k)) z).symm.trans ht
    rw [structMap_spectrumRealisation_toTopSimplexMap]
    refine (Realization.counit_toTopSimplexMap _ z).trans ?_
    exact congrArg (fun a => X.structMap n (intervalWeight e z, a))
      (Realization.counit_toTopSimplexMap x z).symm

/-- **The realisation of a singular complex maps naturally to the spectrum.** -/
def realisationCounit : singularSpectrum ⋙ spectrumRealisation ⟶ 𝟭 SequentialSpectrum.{u} where
  app := realisationCounitAt
  naturality X Y f := SequentialSpectrum.hom_ext fun n q =>
    ConcreteCategory.congr_hom (sSetTopAdj.counit.naturality (TopCat.ofHom (f.app n))) q

/-- **Realisation is left adjoint to the singular complex.** -/
def realisationAdjunction : spectrumRealisation.{u} ⊣ singularSpectrum.{u} where
  unit := realisationUnit
  counit := realisationCounit
  left_triangle_components E := SequentialSpectrum.hom_ext fun n q =>
    ConcreteCategory.congr_hom (sSetTopAdj.left_triangle_components (E.X n)) q
  right_triangle_components X := SSet.Spectrum.Hom.ext (funext fun n =>
    sSetTopAdj.right_triangle_components (TopCat.of (X.space n)))

/-- **The counit is a weak equivalence of spectra.** -/
theorem weakEquivalences_realisationCounit (X : SequentialSpectrum.{u}) :
    SequentialSpectrum.weakEquivalences (realisationCounit.app X) := by
  refine SequentialSpectrum.weakEquivalences_of_bijective _ fun k m hm => ?_
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 :=
    ⟨m - 1, (Nat.succ_pred_eq_of_pos (Fin.pos_iff_nonempty.2 hm)).symm⟩
  suffices h : ∀ (p : SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of (X.space k))))
      (hp : sSetTopAdj.counit.app (TopCat.of (X.space k)) p = X.base k),
      p = Realization.pointOf (T := TopCat.of (X.space k)) (X.base k) →
      Function.Bijective (DeltaGeneratedQuillen.piMap
        (sSetTopAdj.counit.app (TopCat.of (X.space k))).hom hp (j + 1)) from
    h _ ((realisationCounitAt X).app_base k) (by
      rw [Realization.pointOf, ← SSet.simplexMap_constSimplex
        (Realization.pointVertex (T := TopCat.of (X.space k)) (X.base k))
        (_root_.stdSimplex.vertex (S := ℝ) (0 : Fin 1)),
        Realization.simplexMap_eq_toTopSimplexMap]
      rfl)
  rintro p hp rfl
  exact Realization.bijective_piMap_counit _ j

end CobordismProgram
