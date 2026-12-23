import Canon.Topology.PointedTop
import Canon.AlgebraicTopology.Spectrum.Symmetric.SuspensionSpectrum
import Canon.AlgebraicTopology.Spectrum.Symmetric.Triangulated

open CategoryTheory MonoidalCategory PointedTop

universe u u' v'

namespace SSet.SymmetricSpectrum

/-- `Σ^∞f : Σ^∞K → Σ^∞K'` for a based map `f : K → K'` of pointed
simplicial sets, levelwise `f ∧ Sⁿ : K ∧ Sⁿ → K' ∧ Sⁿ`, `(x, v) ↦ (f x, v)`.
See more: Schwede, Symmetric spectra, §7, unnumbered (p. 290-291).
Catalogue: ht-con-the-functor-from-the-spanier-whitehead-category-to-the-stabl. -/
def suspensionSpectrumMap {K K' : SSet.{u}} {k₀ : 𝟙_ SSet.{u} ⟶ K}
    {k₀' : 𝟙_ SSet.{u} ⟶ K'} (f : K ⟶ K') (hf : k₀ ≫ f = k₀') :
    suspensionSpectrum K k₀ ⟶ suspensionSpectrum K' k₀' where
  app n := smashCubeMapLeft n f hf
  base n := by
    ext k x
    refine Quotient.sound (Or.inr ⟨Or.inl ?_, Or.inl rfl⟩)
    change f.app k (k₀.app k PUnit.unit) = k₀'.app k PUnit.unit
    rw [← hf]
    rfl
  act n γ := by
    ext k x
    induction x using Quotient.ind
    rfl
  σ n := by
    ext k ⟨x, t⟩
    induction x using Quotient.ind
    rfl

end SSet.SymmetricSpectrum

namespace PointedTop

open SSet.SymmetricSpectrum

/-- The basepoint of the singular complex `S X`: the constant simplices at the basepoint of `X`.
See more: Schwede, Symmetric spectra, §7, unnumbered (p. 290-291).
Catalogue: ht-con-the-functor-from-the-spanier-whitehead-category-to-the-stabl. -/
noncomputable def singBase (X : PointedTop.{u}) :
    𝟙_ SSet.{u} ⟶ TopCat.toSSet.obj (TopCat.of X) where
  app k := TypeCat.ofHom fun _ => (TopCat.toSSetObjEquiv _ k).symm (ContinuousMap.const _ X.base)

/-- `K ↦ Σ^∞(S K)`: the singular complex `S K` (Mathlib's
`TopCat.toSSet`), based at the constant simplex, followed by the
suspension spectrum functor.
See more: Schwede, Symmetric spectra, §7, unnumbered (p. 290-291).
Catalogue: ht-con-the-functor-from-the-spanier-whitehead-category-to-the-stabl. -/
noncomputable def singSuspensionSpectrum : PointedTop.{u} ⥤ SSet.SymmetricSpectrum.{u} where
  obj X := suspensionSpectrum (TopCat.toSSet.obj (TopCat.of X)) X.singBase
  map {X Y} f := suspensionSpectrumMap (TopCat.toSSet.map (TopCat.ofHom f.1)) (by
    ext k u
    apply (TopCat.toSSetObjEquiv _ k).injective
    ext p
    exact f.2)
  map_id X := by
    have h : TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.id X)) = 𝟙 _ :=
      TopCat.toSSet.map_id _
    refine SSet.SymmetricSpectrum.Hom.ext (funext fun n => ?_)
    ext k x
    induction x using Quotient.ind with | _ p => ?_
    exact congrArg (Quotient.mk _)
      (Prod.ext (ConcreteCategory.congr_hom (NatTrans.congr_app h k) p.1) rfl)
  map_comp {X Y Z} f g := by
    have h : TopCat.toSSet.map (TopCat.ofHom (g.1.comp f.1)) =
        TopCat.toSSet.map (TopCat.ofHom f.1) ≫ TopCat.toSSet.map (TopCat.ofHom g.1) :=
      TopCat.toSSet.map_comp (TopCat.ofHom f.1) (TopCat.ofHom g.1)
    refine SSet.SymmetricSpectrum.Hom.ext (funext fun n => ?_)
    ext k x
    induction x using Quotient.ind with | _ p => ?_
    exact congrArg (Quotient.mk _)
      (Prod.ext (ConcreteCategory.congr_hom (NatTrans.congr_app h k) p.1) rfl)

end PointedTop
