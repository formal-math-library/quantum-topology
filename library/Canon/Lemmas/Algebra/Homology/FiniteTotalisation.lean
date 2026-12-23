import Canon.Lemmas.Algebra.Homology.FiniteTotal
import Canon.Lemmas.Algebra.Homology.Totalisation

/-!
# Totalisations of uniformly bounded functors

If the values of a complex-valued functor live in finitely many degrees, independently of the
object, every additive functor commutes with its totalisation.

## Main results

* `HomologicalComplex₂.totalisationMapIsoOfFinite`
-/

noncomputable section

open CategoryTheory Limits ComplexShape

universe v u v' u' v'' u''

namespace HomologicalComplex₂

variable {A : Type u''} [Category.{v''} A] [Preadditive A] {B : Type u} [Category.{v} B]
  [Preadditive B] {B' : Type u'} [Category.{v'} B'] [Preadditive B']
  [∀ K : HomologicalComplex₂ B (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ K : HomologicalComplex₂ B' (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  (G : B ⥤ B') [G.Additive] (Φ : A ⥤ CochainComplex B ℤ) [Φ.PreservesZeroMorphisms]
  (s : Finset ℤ) (h : ∀ (M : A) (q : ℤ), q ∉ s → IsZero ((Φ.obj M).X q))

set_option backward.isDefEq.respectTransparency false in
/-- An additive functor commutes with the totalisation of a functor with values in finitely many
degrees. -/
def totalisationMapIsoOfFinite :
    totalisation (Φ ⋙ G.mapHomologicalComplex (up ℤ)) ≅
      totalisation Φ ⋙ G.mapHomologicalComplex (up ℤ) :=
  NatIso.ofComponents
    (fun K =>
      have := isIso_totalMapComparison_of_finite ((Φ.mapHomologicalComplex (up ℤ)).obj K) G
        fun n => ⟨s.image fun q => n - q, fun p hp => h (K.X p) (n - p) fun hq =>
          hp (Finset.mem_image.2 ⟨n - p, hq, sub_sub_cancel n p⟩)⟩
      asIso (totalMapComparison G ((Φ.mapHomologicalComplex (up ℤ)).obj K)))
    fun f => totalMapComparison_naturality G _ ((Φ.mapHomologicalComplex _).map f)

end HomologicalComplex₂
