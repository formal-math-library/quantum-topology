import Canon.Lemmas.ClassicalLanglands.WeilPairing.Bilinear
import Canon.Lemmas.ClassicalLanglands.WeilPairing.IdealComparison
import Canon.Lemmas.ClassicalLanglands.WeilPairing.SectionTwist
import Canon.Lemmas.StatementNotions.RankOne

/-!
# The Weil pairing with the line bundle of a point

For a family of line bundles `E` on a smooth projective curve over a stack and a family of points
`x` of the curve the Weil pairing of `E` and `O(x)` is the fibre of `E` at `x`, up to an isomorphism
natural in the points of the stack.

## Main definitions

* `AlgebraicGeometry.DetCohomology.StackSection.ideal`: the family of ideal sheaves of the points.

## Main results

* `AlgebraicGeometry.DetCohomology.StackSection.weilClass_eq_fibre`.
-/

noncomputable section

universe u v w

open CategoryTheory Limits

namespace AlgebraicGeometry

namespace Scheme.Modules

/-- Functions are pulled back along a composite by restriction. -/
theorem app_comp_of_eq {X Y Z : Scheme.{u}} {g₁ : X ⟶ Y} {g₂ : Y ⟶ Z} {g₃ : X ⟶ Z}
    (e : g₁ ≫ g₂ = g₃) {U : Z.Opens} (hU : g₁ ⁻¹ᵁ (g₂ ⁻¹ᵁ U) ≤ g₃ ⁻¹ᵁ U) (r : Γ(Z, U)) :
    g₁.app _ (g₂.app U r) = X.presheaf.map (homOfLE hU).op (g₃.app U r) := by
  subst e
  rw [Scheme.Hom.comp_app]
  exact (ConcreteCategory.congr_hom (X.presheaf.map_id _) _).symm

/-- The comparison maps of ideal sheaves compose. -/
theorem isPullbackComp_idealComparison {A B C X Y Z : Scheme.{u}} {i : A ⟶ X} {j : B ⟶ Y}
    {l : C ⟶ Z} {g₁ : X ⟶ Y} {g₂ : Y ⟶ Z} {g₃ : X ⟶ Z} (e : g₁ ≫ g₂ = g₃) {p : A ⟶ B} {q : B ⟶ C}
    {r : A ⟶ C} (h₁ : i ≫ g₁ = p ≫ j) (h₂ : j ≫ g₂ = q ≫ l) (h₃ : i ≫ g₃ = r ≫ l) :
    IsPullbackComp g₁ g₂ e (idealComparison h₂) (idealComparison h₁) (idealComparison h₃) :=
  isPullbackComp_of_sec e fun U hU x => idealModuleι_app_injective i _ <| by
    refine (idealFun_idealComparison h₁ _).trans ?_
    refine (congrArg (g₁.app _) (idealFun_idealComparison h₂ x)).trans ?_
    refine Eq.trans ?_ (res_app (idealModuleι i) hU _)
    refine Eq.trans ?_ (congrArg ((structureModule _).res hU)
      (idealFun_idealComparison h₃ x)).symm
    exact app_comp_of_eq e hU _

/-- Functions pulled back around a commutative square. -/
theorem isPullbackSquare_unitPullback {A B C D : Scheme.{u}} {i : B ⟶ D} {i' : A ⟶ C} {q : A ⟶ B}
    {p : C ⟶ D} (w : q ≫ i = i' ≫ p) : IsPullbackSquare q (unitPullback i) (unitPullback i')
      (squareMap w (unitPullback p)) (unitPullback q) := by
  rw [IsPullbackSquare, squareMap, Category.assoc, Category.assoc, unitPullback_comp i' p rfl,
    Iso.inv_hom_id_assoc, unitPullback_comp q i w]

end Scheme.Modules

namespace DetCohomology

open Scheme.Modules hiding pullback

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over (Spec (.of k))} (s : StackSection f π)
  (E M N : BundleFamily f π)

/-- The fibres of the trivial family are trivial. -/
theorem StackSection.class_fibre_unit (h : (s.fibre (BundleFamily.unit f π)).IsLineBundle) :
    h.class = 1 :=
  Units.ext (StackModule.mk_eq_mk_iff.2 ⟨StackModule.isoOfSquare
    (fun y => @asIso _ _ _ _ (unitPullback (s.obj y)) (isIso_unitPullback _))
    fun g => isPullbackSquare_unitPullback (s.comp_totalMap g).symm⟩)

variable [IsSmoothProjectiveCurve f]

variable {M N} in
/-- The Weil pairings with isomorphic families agree. -/
theorem BundleFamily.weilClass_congr (e : ∀ y, M.obj y ≅ N.obj y)
    (he : ∀ {a b : Y} (g : a ⟶ b), IsPullbackSquare (totalMap f (π.map g)) (e b).hom (e a).hom
      (M.map g).hom (N.map g).hom) : E.weilClass M = E.weilClass N := by
  have h : (M.tensor E).detClass (detBaseChangeData f) =
      (N.tensor E).detClass (detBaseChangeData f) :=
    StackFamily.detClass_eq_of_square _ (M.tensor E) (N.tensor E)
      (fun y => tensorMapIso (e y) (Iso.refl (E.obj y)))
      fun {a b} g => by
        rw [tensorMapIso_hom, tensorMapIso_hom]
        exact ClassicalLanglands.tensorPullback_natural_left _ _ _ _ _ (he g)
  rw [weilClass, weilClass, detClass_tensor_comm, detClass_tensor_comm E N, h,
    StackFamily.detClass_eq_of_square _ _ _ e he]

namespace StackSection

/-- The ideal sheaves of a family of points, as a family of line bundles. -/
def ideal : BundleFamily f π :=
  StackFamily.ofHom (fun y => idealModule (s.obj y))
    (fun y => (isInvertible_idealModule_section (s.comp_snd y)).isVectorBundle)
    (fun g => idealComparison (s.comp_totalMap g))
    (fun {a b} _ => isIso_idealComparison_section (s.comp_snd b) (s.comp_snd a) _)
    (fun a => eq_totalIdIso_of_sec (π.map_id a) fun U hU z =>
      idealModuleι_app_injective (s.obj a) _ <| by
        refine (idealFun_idealComparison (s.comp_totalMap (𝟙 a)) z).trans ?_
        refine (app_eq_of_eq_id (totalMap_id f (π.map_id a)) hU _).trans ?_
        exact res_app (idealModuleι (s.obj a)) hU z)
    fun _ _ => isPullbackComp_idealComparison _ _ _ _

/-- The Weil pairing with the ideals of a family of points is inverse to the fibre. -/
theorem weilClass_ideal (hE : ∀ y, (E.obj y).IsInvertible) (hN : (s.fibre E).IsLineBundle) :
    E.weilClass s.ideal = hN.class⁻¹ := by
  have hι {a b : Y} (g : a ⟶ b) : IsPullbackSquare (totalMap f (π.map g))
      ((Iso.refl (idealModule (s.obj b))).hom ≫ idealModuleι (s.obj b))
      ((Iso.refl (idealModule (s.obj a))).hom ≫ idealModuleι (s.obj a)) (s.ideal.map g).hom
      (unitPullback (totalMap f (π.map g))) :=
    (congrArg (fun t => (Scheme.Modules.pullback _).map t ≫ _) (Category.id_comp _)).trans
      ((idealComparison_ι (s.comp_totalMap g)).symm.trans
        (congrArg (idealComparison (s.comp_totalMap g) ≫ ·) (Category.id_comp _).symm))
  have hO (y : Y) : ((BundleFamily.unit f π).obj y).IsInvertible :=
    Scheme.Modules.isInvertible_unit _
  have h1 := detClass_eq_twist_mul_fibre s E s.ideal hE hN (fun _ => Iso.refl _) hι
  have h2 := detClass_eq_twist_mul_fibre s (BundleFamily.unit f π) s.ideal hO
    ⟨fun y => StatementNotions.isLocallyFreeOfRank_one ((hO y).pullback (s.obj y))⟩
    (fun _ => Iso.refl _) hι
  have h3 := s.ideal.weilClass_unit
  rw [BundleFamily.weilClass, BundleFamily.detClass_tensor_comm, inv_mul_cancel_right,
    mul_inv_eq_one] at h3
  rw [class_fibre_unit, mul_one, h3] at h2
  rw [BundleFamily.weilClass, h2, inv_mul_cancel_right, h1, mul_inv, mul_inv_cancel_left]

/-- **The Weil pairing with the line bundles of a family of points is the fibre**: for line bundles
`M` inverse to the ideals of the points. -/
theorem weilClass_eq_fibre [GeometricallyConnected f] (hE : ∀ y, (E.obj y).IsInvertible) (hM : ∀ y, (M.obj y).IsInvertible)
    (hN : (s.fibre E).IsLineBundle)
    (e : ∀ y, (M.tensor s.ideal).obj y ≅ structureModule (Total f (π.obj y)))
    (he : ∀ {a b : Y} (g : a ⟶ b), IsPullbackSquare (totalMap f (π.map g)) (e b).hom (e a).hom
      ((M.tensor s.ideal).map g).hom (unitPullback (totalMap f (π.map g)))) :
    E.weilClass M = hN.class := by
  have h := BundleFamily.weilClass_tensor (N := s.ideal) E hE hM
    fun y => isInvertible_idealModule_section (s.comp_snd y)
  rw [E.weilClass_congr (N := BundleFamily.unit f π) e he, BundleFamily.weilClass_unit,
    s.weilClass_ideal E hE hN] at h
  exact mul_inv_eq_one.1 h.symm

end StackSection

end DetCohomology

end AlgebraicGeometry
