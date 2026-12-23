import Canon.AlgebraicTopology.Quasicategory.Straightening

/-!
# Homotopy pullbacks of prespectra

The homotopy pullback of two maps of sequential prespectra with a common target is formed level
by level: a point is a pair of points with a path between their images. Freed–Hopkins form the
spectrum of flat positive definite higher Hermitian super lines as such a pullback.

## Main definitions

* `Prespectrum.homotopyPullback f g`: the homotopy pullback of `f` and `g`.
-/

universe u

open CategoryTheory unitInterval

noncomputable section

namespace Prespectrum

def homotopyPullback {X Y Z : Prespectrum.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) : Prespectrum.{u} where
  space n := {p : (X.space n × Y.space n) × C(I, Z.space n) //
    p.2 0 = f.app n p.1.1 ∧ p.2 1 = g.app n p.1.2}
  base n := ⟨((X.base n, Y.base n), ContinuousMap.const _ (Z.base n)),
    (f.app_base n).symm, (g.app_base n).symm⟩
  structMap n :=
    let K : C((I × C(I, Z.space n)) × I, Z.space (n + 1)) := (Z.structMap n).comp
      ⟨fun r => (r.1.1, r.1.2 r.2), (continuous_fst.comp continuous_fst).prodMk
        (continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))⟩
    ⟨fun q => ⟨((X.structMap n (q.1, q.2.1.1.1), Y.structMap n (q.1, q.2.1.1.2)),
        K.curry (q.1, q.2.1.2)),
        show Z.structMap n (q.1, q.2.1.2 0) = _ by
          rw [q.2.2.1]; exact (f.app_structMap n _ _).symm,
        show Z.structMap n (q.1, q.2.1.2 1) = _ by
          rw [q.2.2.2]; exact (g.app_structMap n _ _).symm⟩,
      ((((X.structMap n).continuous.comp (continuous_fst.prodMk ((continuous_fst.comp
        continuous_fst).comp (continuous_subtype_val.comp continuous_snd)))).prodMk
        ((Y.structMap n).continuous.comp (continuous_fst.prodMk ((continuous_snd.comp
          continuous_fst).comp (continuous_subtype_val.comp continuous_snd))))).prodMk
        (K.curry.continuous.comp (continuous_fst.prodMk
          (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))))).subtype_mk _⟩
  structMap_zero n _ := Subtype.ext <| Prod.ext (Prod.ext (X.structMap_zero n _)
    (Y.structMap_zero n _)) <| ContinuousMap.ext fun _ => Z.structMap_zero n _
  structMap_one n _ := Subtype.ext <| Prod.ext (Prod.ext (X.structMap_one n _)
    (Y.structMap_one n _)) <| ContinuousMap.ext fun _ => Z.structMap_one n _
  structMap_base n s := Subtype.ext <| Prod.ext (Prod.ext (X.structMap_base n s)
    (Y.structMap_base n s)) <| ContinuousMap.ext fun _ => Z.structMap_base n s

end Prespectrum
