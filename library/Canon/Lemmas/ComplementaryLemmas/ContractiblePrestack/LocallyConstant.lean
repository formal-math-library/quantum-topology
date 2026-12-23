import Canon.DerivedGeometry.DeRhamHomotopy
import Canon.Lemmas.ComplementaryLemmas.ContractiblePrestack.Constant
import Canon.Lemmas.InfinityCat.Generation.ClosedClasses
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.PoincareHomotopy

/-!
# D-modules on a constant prestack are constant on affine schemes

A map from an affine scheme to a constant prestack is homotopic to one through the point, so the
pullback of a D-module along it comes from the point.

## Main results

* `ComplementaryLemmas.ContractiblePrestack.prop_app_of_iso`: a class of objects that is closed under
  small colimits is closed under isomorphism.
* `ComplementaryLemmas.ContractiblePrestack.exists_iso_pullback_constantPrestack`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace ComplementaryLemmas.ContractiblePrestack

/-- A class of objects that is closed under small colimits contains with a value of a functor the
values at all isomorphic objects. -/
theorem prop_app_of_iso {C D : SSet.{u}} [SSet.Quasicategory D] (F : C ⟶ D) {Q : D _⦋0⦌ → Prop}
    (hcol : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ D)
      (c : (SSet.coconeSpace p) _⦋0⦌), SSet.IsColimitCocone c →
        (∀ v : K _⦋0⦌, Q (p.app _ v)) → Q (SSet.coconeApex c))
    {x y : C _⦋0⦌} (e : hoObj x ≅ hoObj y) (hx : Q (F.app _ x)) : Q (F.app _ y) :=
  StableGeneration.prop_of_iso.{w} (fun K hK h z hh hv => by
    obtain ⟨c, hc, rfl⟩ := exists_coconeCylinder_eq h z rfl hh.1
    exact hcol K hK _ c (InfinityCat.IsColimitCocone.sset (by rwa [hc])) hv)
    ((hoFunctor.map F).toFunctor.mapIso e) hx

variable {k : Type u} [CommRing k] {K : SSet.{u + 1}} [KanComplex K]

/-- The point of a constant prestack with a given value. -/
def pointAt (a : K _⦋0⦌) : point k ⟶ constantPrestack k K :=
  ObjectProperty.homMk (Over.homMk (lift (𝟙 _) (SSet.const a)) (lift_fst _ _))

/-- A map from an affine scheme to a constant prestack is homotopic to one through the point. -/
theorem exists_homotopy_pointAt {A : (animatedAlgebras k) _⦋0⦌}
    (g : Prestack.Spec A ⟶ constantPrestack k K) :
    ∃ (a : K _⦋0⦌) (h : (Prestack.Spec A).points ⊗ Δ[1] ⟶ (constantPrestack k K).points),
      h ≫ (constantPrestack k K).proj = fst _ _ ≫ (Prestack.Spec A).proj ∧
        ι₀ ≫ h = Hom.points (toPoint (Prestack.Spec A) ≫ pointAt a) ∧ ι₁ ≫ h = Hom.points g := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨C, hC₀, hC₁, -⟩ : ∃ C : (Prestack.Spec A).points ⊗ Δ[1] ⟶ (Prestack.Spec A).points,
      ι₀ ≫ C = SSet.const (Spec.identityPoint A) ∧ ι₁ ≫ C = 𝟙 _ ∧ _ :=
    (HomInitial.isStronglyInitial_identity A).exists_contraction
  let v := Hom.points g ≫ snd (animatedAlgebras k) K
  refine ⟨v.app _ (Spec.identityPoint A), lift (fst _ _ ≫ (Prestack.Spec A).proj) (C ≫ v),
    lift_fst _ _, CartesianMonoidalCategory.hom_ext _ _ rfl ?_,
    CartesianMonoidalCategory.hom_ext _ _ (Hom.points_proj g).symm ?_⟩
  · exact ((congrArg (· ≫ v) hC₀).trans (const_comp _ _) : (ι₀ ≫ C) ≫ v = _)
  · exact (congrArg (· ≫ v) hC₁ : (ι₁ ≫ C) ≫ v = _)

variable [Algebra ℚ k]

/-- **The pullback of a D-module on a constant prestack to an affine scheme comes from the
point.** -/
theorem exists_iso_pullback_constantPrestack {A : (animatedAlgebras k) _⦋0⦌}
    (g : Prestack.Spec A ⟶ constantPrestack k K)
    (M : (DMod (constantPrestack k K) : SSet.{u + 1}) _⦋0⦌) :
    ∃ V : (DMod (point k) : SSet.{u + 1}) _⦋0⦌,
      Nonempty (hoObj ((underlyingPullback (deRhamMap (toPoint (Prestack.Spec A)))).app _ V) ≅
        hoObj ((underlyingPullback (deRhamMap g)).app _ M)) := by
  obtain ⟨a, h, hh, h₀, h₁⟩ := exists_homotopy_pointAt g
  have e₀ : ι₀ ≫ deRhamHomotopy h hh =
      Hom.points (deRhamMap (toPoint (Prestack.Spec A) ≫ pointAt a)) :=
    end_fibreProductHomotopy (animatedAlgebras.reducedPoints k) hh ι₀ (by intros; simp) h₀
      (range_deRhamMap_le _)
  have e₁ : ι₁ ≫ deRhamHomotopy h hh = Hom.points (deRhamMap g) :=
    end_fibreProductHomotopy (animatedAlgebras.reducedPoints k) hh ι₁ (by intros; simp) h₁
      (range_deRhamMap_le _)
  refine ⟨(underlyingPullback (deRhamMap (pointAt a))).app _ M, ?_⟩
  have := SatakeTheory.RankOne.DerivedGeometry.Prestack.nonempty_iso_underlyingPullback_of_homotopy
    (deRhamHomotopy h hh) (deRhamHomotopy_proj h hh) e₀ e₁ M
  have hc : underlyingPullback (deRhamMap (toPoint (Prestack.Spec A) ≫ pointAt a)) = _ :=
    underlyingPullback_comp (deRhamMap (toPoint (Prestack.Spec A))) (deRhamMap (pointAt a))
  rwa [hc] at this

end ComplementaryLemmas.ContractiblePrestack

end
