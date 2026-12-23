/-
Points at the planes of unions of discs along inclusions.
-/
import Canon.Bridge.Proofs.SkeinHomology.Coefficients.DiscReading
import Canon.Bridge.Proofs.SkeinHomology.Points.ValueNatural

/-!
# Points on unions of discs along inclusions

The points and coupons at the families of planes of the unions of smooth discs of a surface
correspond along the inclusions, compatibly with composition.

## Main results

* `RibbonGraphB.discArrow_incl`: the inclusions of unions of discs lie over the surface.
* `RibbonGraphB.pointsValueInclusion_comp`: the comparisons compose.
-/

open CategoryTheory Limits MonoidalCategory TopologicalSpace Canon
open FactorizationHomology FactorizationHomology.Bridge
open FactorizationHomology.Bridge.DiscSystem
open scoped Manifold ContDiff

noncomputable section

namespace RibbonGraphB

universe w

variable (k : Type w) [CommRing k] {A : Type w} [SmallCategory A] [MonoidalCategory A]
  [BraidedCategory A] [RightRigidCategory A] [Preadditive A] [Linear k A] [MonoidalPreadditive A]
  [MonoidalLinear k A] (θ : 𝟭 A ≅ 𝟭 A) (hθ : TensorCat.IsRibbon θ)
  {M : Type w} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
  [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]

theorem discArrow_incl {V V' : SmoothDiscs (surfaceCopy M)} (f : V ⟶ V') :
    discArrow f ≫ (smoothDiscsRepresentatives (surfaceCopy M)).incl V' =
      (smoothDiscsRepresentatives (surfaceCopy M)).incl V :=
  FactorizationHomology.Bridge.DiskFunctor.LinearStructure.arrow_incl _ _ (leOfHom f)

private theorem eqToHom_eq_map {C C' : Type*} [Category C] [Category C'] {G : C ⥤ C'} {a b : C}
    {c d : C'} (h₁ : a = b) (h₂ : G.obj b = c) (h₃ : c = d) (h : G.obj a = d) :
    eqToHom h = G.map (eqToHom h₁) ≫ eqToHom h₂ ≫ eqToHom h₃ := by
  subst h₁ h₂ h₃
  simp

private theorem comp_of_app_eq {S S' S'' : Surface.{w + 1} false} {a : S ⟶ S'} {b : S' ⟶ S''}
    {c : S ⟶ S''} (habc : a ≫ b = c) {B E E' E'' : Type*} [Category B] [Category E]
    [Category E'] [Category E'']
    {v : DiscSystem.Value (DiscSystem.smooth S) B E}
    {v' : DiscSystem.Value (DiscSystem.smooth S') B E'}
    {v'' : DiscSystem.Value (DiscSystem.smooth S'') B E''} {Φ : E ⥤ E'} {Ψ : E' ⥤ E''}
    {Ξ : E ⥤ E''} {r : ℕ} {y : TamePlanes S r} (X : Fin r → B)
    (μ : v.postcomp Φ r ≅ v'.pullback (DiscSystem.smoothPostMap a) r)
    (μ' : v'.postcomp Ψ r ≅ v''.pullback (DiscSystem.smoothPostMap b) r)
    (μ'' : v.postcomp Ξ r ≅ v''.pullback (DiscSystem.smoothPostMap c) r)
    {h : (v r).obj ⟨y⟩ ⋙ Φ = (v' r).obj ⟨y.postcomp a⟩}
    {h' : (v' r).obj ⟨y.postcomp a⟩ ⋙ Ψ = (v'' r).obj ⟨(y.postcomp a).postcomp b⟩}
    {h'' : (v r).obj ⟨y⟩ ⋙ Ξ = (v'' r).obj ⟨y.postcomp c⟩}
    (e : (μ.hom.app ⟨y⟩).app X = eqToHom (Functor.congr_obj h X))
    (e' : (μ'.hom.app ⟨y.postcomp a⟩).app X = eqToHom (Functor.congr_obj h' X))
    (e'' : (μ''.hom.app ⟨y⟩).app X = eqToHom (Functor.congr_obj h'' X))
    (i : Φ ⋙ Ψ ≅ Ξ) (hΞ : Φ ⋙ Ψ = Ξ) (hi : i = eqToIso hΞ) :
    (μ''.hom.app ⟨y⟩).app X = i.inv.app (((v r).obj ⟨y⟩).obj X) ≫
      Ψ.map ((μ.hom.app ⟨y⟩).app X) ≫ (μ'.hom.app ⟨y.postcomp a⟩).app X ≫
        (v''.cast (postcomp_postcomp _ _ _ habc y) rfl).hom := by
  subst hΞ hi
  rw [e, e', e'']
  simp [DiscSystem.Value.cast]
  exact eqToHom_eq_map (C := E') (C' := E'') (G := Ψ) _ _ _ _

variable {U U' U'' : Opens M} (h : U ≤ U') (h' : U' ≤ U'') (h'' : U ≤ U'')
  {S S' S'' : Surface.{w + 1} false} {ι : S ⟶ orientedSurface.{w + 1} M}
  (hι : ∀ x, surfacePoint (Surface.Hom.toContinuousMap ι x) ∈ U)
  {ι' : S' ⟶ orientedSurface.{w + 1} M}
  (hι' : ∀ x, surfacePoint (Surface.Hom.toContinuousMap ι' x) ∈ U')
  {ι'' : S'' ⟶ orientedSurface.{w + 1} M}
  (hι'' : ∀ x, surfacePoint (Surface.Hom.toContinuousMap ι'' x) ∈ U'')
  {a : S ⟶ S'} (ha : a ≫ ι' = ι) {b : S' ⟶ S''} (hb : b ≫ ι'' = ι') {c : S ⟶ S''}
  (hc : c ≫ ι'' = ι) (habc : a ≫ b = c)

/-- **The comparisons compose.** -/
theorem pointsValueInclusion_comp (r : ℕ) (y : TamePlanes S r) (X : Fin r → A) :
    ((pointsValueInclusion k θ hθ h'' hι hι'' hc r).hom.app ⟨y⟩).app X =
      (SkeinCat.inclusionIso k θ h h' h'').inv.app (((pointsValue k θ hθ hι r).obj ⟨y⟩).obj X) ≫
        (SkeinCat.inclusion k θ h').map
            (((pointsValueInclusion k θ hθ h hι hι' ha r).hom.app ⟨y⟩).app X) ≫
          ((pointsValueInclusion k θ hθ h' hι' hι'' hb r).hom.app ⟨y.postcomp a⟩).app X ≫
            (DiscSystem.Value.cast (pointsValue k θ hθ hι'')
              (postcomp_postcomp _ _ _ habc y) rfl).hom :=
  comp_of_app_eq habc (h := pointsValue_obj_comp_inclusion k θ hθ h hι hι' ha y)
    (h' := pointsValue_obj_comp_inclusion k θ hθ h' hι' hι'' hb (y.postcomp a))
    (h'' := pointsValue_obj_comp_inclusion k θ hθ h'' hι hι'' hc y) X
    (pointsValueInclusion k θ hθ h hι hι' ha r) (pointsValueInclusion k θ hθ h' hι' hι'' hb r)
    (pointsValueInclusion k θ hθ h'' hι hι'' hc r)
    (pointsValueInclusion_app k θ hθ h hι hι' ha y X)
    (pointsValueInclusion_app k θ hθ h' hι' hι'' hb (y.postcomp a) X)
    (pointsValueInclusion_app k θ hθ h'' hι hι'' hc y X) (SkeinCat.inclusionIso k θ h h' h'')
    (SkeinCat.inclusion_comp_inclusion k θ h h') rfl

end RibbonGraphB

end
