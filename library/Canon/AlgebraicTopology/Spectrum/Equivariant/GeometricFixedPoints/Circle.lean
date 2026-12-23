import Canon.AlgebraicTopology.Spectrum.Equivariant.GeometricFixedPoints.Universe
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Geometric fixed points with an action of the circle

Homotopy colimits of spectra `F (X(- ⊕ V))` over representations `V` of the circle, for a spectrum
`X` with an action of the group of `p`-th roots of unity. The circle acts continuously on them.
-/

namespace ComplementaryLemmas

universe u v

open CategoryTheory OrthogonalSpectrum CoordinateFree

noncomputable section

/-- The group of `p`-th roots of unity in the circle. -/
def cyclicToCircle (p : ℕ) [Fact p.Prime] : pruferLevel p 1 →* Circle :=
  haveI : NeZero (p ^ 1) := ⟨pow_ne_zero 1 (Fact.out : p.Prime).ne_zero⟩
  rootsOfUnitytoCircle (p ^ 1)

variable {J : Type u} [SmallCategory J] {G : Type v} [Group G]

/-- A functor from orthogonal `G`-spectra to orthogonal spectra takes endomorphisms that depend
continuously on a point of the circle to such endomorphisms. -/
def PreservesFamilies (F : GSpectrum.{u} G ⥤ OrthogonalSpectrum.{u}) : Prop :=
  ∀ (Y : GSpectrum.{u} G) (a : Circle → (Y ⟶ Y)),
    (∀ n, Continuous fun p : Circle × Y.V.X n => (a p.1).hom.f n p.2) →
    ∀ n, Continuous fun p : Circle × (F.obj Y).X n => (F.map (a p.1)).f n p.2

theorem preservesFamilies_fixedPoints : PreservesFamilies (fixedPoints.{u} (⊤ : Subgroup G)) :=
  fun _ _ ha n => ((ha n).comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd))).subtype_mk _

theorem preservesFamilies_fixedPointFunctor [Finite G] :
    PreservesFamilies (fixedPointFunctor.{u} G) :=
  fun _ _ ha _ => ((ha _).comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd))).subtype_mk _

theorem continuous_act (V : GInnerProductSpace.{0, u} Circle) :
    Continuous fun p : Circle × V => V.act p.1 p.2 :=
  have h : Continuous fun z : Circle => (V.act z).toLinearIsometry.toContinuousLinearMap :=
    continuous_clm_apply.2 fun x => V.continuous_act x
  isBoundedBilinearMap_apply.continuous.comp (h.prodMap continuous_id)

/-- The circle acts continuously on the representations of a diagram. -/
def ActsContinuously (V : J ⥤ Action EuclideanSpaceCat.{u} Circle) : Prop :=
  ∀ j, Continuous fun p : Circle × (V.obj j).V =>
    (show (V.obj j).V →ₗᵢ[ℝ] (V.obj j).V from (V.obj j).ρ p.1) p.2

theorem isContinuousAction_hocolimShift (ι : G →* Circle)
    {F : GSpectrum.{u} G ⥤ OrthogonalSpectrum.{u}} (hF : PreservesFamilies F)
    {V : J ⥤ Action EuclideanSpaceCat.{u} Circle} (hV : ActsContinuously V) (X : GSpectrum.{u} G) :
    IsContinuousAction ((hocolimShift ι F V).obj X) := fun n => by
  refine spectrumHocolim.continuous_prod' continuous_const fun k c => ?_
  let Y := (diagonalAction ι).obj (((actionBifunctor spectrumShift).obj (V.obj (c.obj 0))).obj X)
  have h := hF Y.V (fun z => Y.ρ z) (fun m => (continuous_shiftedMap X.V (hV (c.obj 0)) m).comp
    (continuous_fst.prodMk (((shiftedHom (V.obj (c.obj 0)).V (X.ρ 1)).continuous_f m).comp
      continuous_snd))) n
  exact (spectrumHocolim.continuous_mk
    (D := (V ⋙ shiftedValue ι F).flip.obj X ⋙ Action.forget _ _) c).comp
      ((continuous_fst.comp continuous_snd).prodMk
        (h.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))

/-- The homotopy colimit of the spectra `F (X(- ⊕ Vⱼ))`, with the continuous action of the circle
through the representations `Vⱼ`. -/
def circleHocolim (ι : G →* Circle) {F : GSpectrum.{u} G ⥤ OrthogonalSpectrum.{u}}
    (hF : PreservesFamilies F) {V : J ⥤ Action EuclideanSpaceCat.{u} Circle}
    (hV : ActsContinuously V) : GSpectrum.{u} G ⥤ CircleSpectrum.{u} :=
  IsContinuousAction.lift (hocolimShift ι F V) (isContinuousAction_hocolimShift ι hF hV)

/-- A map of functors to orthogonal spectra with an action of the circle, for functors whose values
have a continuous action. -/
def circleHom {C : Type*} [Category* C] {F F' : C ⥤ GSpectrum.{u} Circle}
    (hF : ∀ X, IsContinuousAction (F.obj X)) (hF' : ∀ X, IsContinuousAction (F'.obj X))
    (η : F ⟶ F') : IsContinuousAction.lift F hF ⟶ IsContinuousAction.lift F' hF' where
  app X := ⟨η.app X⟩
  naturality _ _ f := ObjectProperty.hom_ext _ (η.naturality f)

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] (𝒰 : GUniverse Circle U)
  (H : Subgroup Circle)

theorem actsContinuously_freePartRep : ActsContinuously (freePartRep 𝒰 H) :=
  fun V => continuous_act V.rep

theorem actsContinuously_familyRep : ActsContinuously (familyRep 𝒰 H) :=
  fun V => continuous_act V.rep

variable (p : ℕ) [Fact p.Prime]

/-- The geometric fixed points `Φ^{C_p}_U : C_pSp^O ⥤ TSp^O`, for a universe `U` of the circle `T`:
level `n` of `Φ^{C_p}_U X` is the homotopy colimit of the spaces `X(ℝⁿ ⊕ V)^{C_p}` over the
finite-dimensional subrepresentations `V` of `U` with `V^{C_p} = 0`, on which `T` acts through `V`.

See more: nikolaus-scholze-tc p.89 -/
def cyclicGeometricFixedPoints : GSpectrum.{u} (pruferLevel p 1) ⥤ CircleSpectrum.{u} :=
  circleHocolim (cyclicToCircle p) preservesFamilies_fixedPoints
    (actsContinuously_freePartRep 𝒰 (cyclicToCircle p).range)

/-- The lax form `Φ^{C_p}_{U,lax} : C_pSp^O ⥤ TSp^O` of the geometric fixed points, for a universe
`U` of the circle `T`: level `n` of `Φ^{C_p}_{U,lax} X` is the homotopy colimit of the spaces
`X(ℝⁿ ⊕ ⊕ᵢ Vᵢ)^{C_p}` over the finite families of finite-dimensional subrepresentations `Vᵢ` of `U`
with `Vᵢ^{C_p} = 0`, on which `T` acts through all `Vᵢ`.

See more: nikolaus-scholze-tc p.95 -/
def laxGeometricFixedPoints : GSpectrum.{u} (pruferLevel p 1) ⥤ CircleSpectrum.{u} :=
  circleHocolim (cyclicToCircle p) preservesFamilies_fixedPoints
    (actsContinuously_familyRep 𝒰 (cyclicToCircle p).range)

end

end ComplementaryLemmas
