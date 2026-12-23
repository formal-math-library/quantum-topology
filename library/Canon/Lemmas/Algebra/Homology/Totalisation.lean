import Canon.Lemmas.Algebra.Homology.RowBicomplex

/-!
# Totalisation of complex-valued functors

A functor `Φ` from objects to cochain complexes extends to complexes by totalising the bicomplex
with columns `Φ(K^p)`. Natural transformations extend with it, and one that is a quasi-isomorphism
on every term of a complex that is bounded above gives a quasi-isomorphism there.

## Main results

* `HomologicalComplex₂.totalisation`, `HomologicalComplex₂.totalisationMap`
* `HomologicalComplex₂.totalisationSingleIso`: a functor placed in degree `0` gives the termwise
  functor.
* `HomologicalComplex₂.quasiIso_totalisationMap_app`
-/

noncomputable section

open CategoryTheory Limits

universe v u v' u'

namespace HomologicalComplex₂

variable {A : Type u'} [Category.{v'} A] [Preadditive A] {B : Type u} [Category.{v} B]

section

variable [Preadditive B]
  [∀ K : HomologicalComplex₂ B (ComplexShape.up ℤ) (ComplexShape.up ℤ),
    K.HasTotal (ComplexShape.up ℤ)]

/-- The extension of a complex-valued functor to complexes by totalisation. -/
abbrev totalisation (Φ : A ⥤ CochainComplex B ℤ) [Φ.PreservesZeroMorphisms] :
    CochainComplex A ℤ ⥤ CochainComplex B ℤ :=
  Φ.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
    totalFunctor B (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)

/-- The extension of a natural transformation of complex-valued functors. -/
abbrev totalisationMap {Φ Φ' : A ⥤ CochainComplex B ℤ} [Φ.PreservesZeroMorphisms]
    [Φ'.PreservesZeroMorphisms] (τ : Φ ⟶ Φ') : totalisation Φ ⟶ totalisation Φ' :=
  Functor.whiskerRight (NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)) _

/-- The extension of a natural isomorphism of complex-valued functors. -/
def totalisationIso {Φ Φ' : A ⥤ CochainComplex B ℤ} [Φ.PreservesZeroMorphisms]
    [Φ'.PreservesZeroMorphisms] (e : Φ ≅ Φ') : totalisation Φ ≅ totalisation Φ' :=
  Functor.isoWhiskerRight (NatIso.mapHomologicalComplex e (ComplexShape.up ℤ)) _

/-- A functor placed in degree `0` totalises to the termwise functor. -/
def totalisationSingleIso [HasZeroObject B] (G : A ⥤ B) [G.PreservesZeroMorphisms] :
    totalisation (G ⋙ HomologicalComplex.single B (ComplexShape.up ℤ) 0) ≅
      G.mapHomologicalComplex (ComplexShape.up ℤ) :=
  NatIso.ofComponents (fun K => totalOfRowIso ((G.mapHomologicalComplex _).obj K))
    fun φ => totalOfRowIso_hom_naturality ((G.mapHomologicalComplex _).map φ)

end

variable [Abelian B] [EnoughInjectives B]
  [∀ K : HomologicalComplex₂ B (ComplexShape.up ℤ) (ComplexShape.up ℤ),
    K.HasTotal (ComplexShape.up ℤ)]

/-- A natural transformation of complex-valued functors that is a quasi-isomorphism on every term
of a complex vanishing in degrees above `b` is a quasi-isomorphism on the totalisations there. -/
theorem quasiIso_totalisationMap_app {Φ Φ' : A ⥤ CochainComplex B ℤ}
    [Φ.PreservesZeroMorphisms] [Φ'.PreservesZeroMorphisms] (τ : Φ ⟶ Φ')
    (K : CochainComplex A ℤ) {b : ℤ} (hK : ∀ p, b < p → IsZero (K.X p))
    (h : ∀ p, QuasiIso (τ.app (K.X p))) : QuasiIso ((totalisationMap τ).app K) :=
  quasiIso_total_map_of_columns (b := b) _
    (fun p q hp => (HomologicalComplex.eval _ (ComplexShape.up ℤ) q).map_isZero
      (Φ.map_isZero (hK p hp)))
    (fun p q hp => (HomologicalComplex.eval _ (ComplexShape.up ℤ) q).map_isZero
      (Φ'.map_isZero (hK p hp)))
    h

end HomologicalComplex₂
