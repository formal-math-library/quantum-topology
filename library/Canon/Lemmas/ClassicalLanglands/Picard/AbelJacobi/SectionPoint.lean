import Canon.Lemmas.ClassicalLanglands.Picard.AbelJacobi.IdealModuleClass
import Canon.Lemmas.ClassicalLanglands.Picard.Functor.BundleClassOf
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

/-!
# Points of the curve and sections of its charts

An `R`-point `y` of the curve lying in a chart is a point of that chart over `R`, namely
evaluation of functions at `y`. So the ideal sheaf of its graph in `X × Spec R` is a line bundle
whose class on the two charts is inverse to that of the point.

## Main results

* `ClassicalLanglands.Picard.pointHom`: evaluation at a point lying in an open.
* `ClassicalLanglands.Picard.TwoChartCover.exists_bundleClass_idealModule₁`,
  `exists_bundleClass_idealModule₀`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open MonoidalCategory CartesianMonoidalCategory
open ClassicalLanglands.CurveBridge
open scoped TensorProduct

noncomputable section

namespace ClassicalLanglands.Picard

variable {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R]

/-- Evaluation at a point on pure tensors. -/
theorem TwoChartCurve.evalSection₁_tmul (C : TwoChartCurve k) (e : C.A₁ →ₐ[k] R) (r : R)
    (a : C.A₁) : C.evalSection₁ e (r ⊗ₜ a) = r * e a := by
  simp [TwoChartCurve.evalSection₁]

/-- A map of affine schemes on global functions. -/
theorem ΓSpecIso_inv_appLE {A B : CommRingCat.{u}} {φ : A ⟶ B} {z : Spec B ⟶ Spec A}
    (h : z = Spec.map φ) (e : ⊤ ≤ z ⁻¹ᵁ ⊤) :
    (Scheme.ΓSpecIso A).inv ≫ z.appLE ⊤ ⊤ e = φ ≫ (Scheme.ΓSpecIso B).inv := by
  subst h
  exact (congrArg (_ ≫ ·) (Scheme.Hom.app_eq_appLE _).symm).trans
    (Scheme.ΓSpecIso_inv_naturality φ).symm

variable {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}

/-- Evaluation at an `R`-point of the functions on an open containing it. -/
def pointHom {y : Spec (.of R) ⟶ X}
    (w : y ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k R))) {U : X.Opens}
    (hy : ⊤ ≤ y ⁻¹ᵁ U) :
    letI := (constants f U).toAlgebra
    Γ(X, U) →ₐ[k] R :=
  letI := (constants f U).toAlgebra
  { (y.appLE U ⊤ hy ≫ (Scheme.ΓSpecIso (.of R)).hom).hom with
    commutes' := fun c ↦ by
      have key : (Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U le_top ≫ y.appLE U ⊤ hy ≫
          (Scheme.ΓSpecIso (.of R)).hom = CommRingCat.ofHom (algebraMap k R) := by
        rw [reassoc_of% (Scheme.Hom.appLE_comp_appLE y f ⊤ U ⊤ le_top hy),
          reassoc_of% (ΓSpecIso_inv_appLE w (hy.trans le_top))]
        simp
      exact ConcreteCategory.congr_hom key c }

/-- Functions on `U × Spec R` restricted to the graph of a point in `U` are evaluated at it. -/
theorem appLE_graph {Y : Scheme.{u}} {g : Y ⟶ X} {q : Y ⟶ Spec (.of R)} {i : Spec (.of R) ⟶ Y}
    {y : Spec (.of R) ⟶ X} (hg : i ≫ g = y) (hq : i ≫ q = 𝟙 _)
    (w : y ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k R)))
    {U : X.Opens} (hy : ⊤ ≤ y ⁻¹ᵁ U) {W : Y.Opens} (hW : W = g ⁻¹ᵁ U) :
    ∃ hi : ⊤ ≤ i ⁻¹ᵁ W, ∀ (r : R) (a : Γ(X, U)),
      i.appLE W ⊤ hi (baseFunctions q W r * g.appLE U W hW.le a) =
        (Scheme.ΓSpecIso (.of R)).inv (r * pointHom w hy a) := by
  subst hg hW
  refine ⟨hy, fun r a ↦ ?_⟩
  rw [map_mul, map_mul]
  congr 1
  · have key : (Scheme.ΓSpecIso (.of R)).inv ≫ q.appLE ⊤ (g ⁻¹ᵁ U) le_top ≫
        i.appLE (g ⁻¹ᵁ U) ⊤ hy = (Scheme.ΓSpecIso (.of R)).inv := by
      rw [Scheme.Hom.appLE_comp_appLE i q ⊤ (g ⁻¹ᵁ U) ⊤ le_top hy,
        ΓSpecIso_inv_appLE (hq.trans (Spec.map_id _).symm) (hy.trans le_top)]
      simp
    exact ConcreteCategory.congr_hom key r
  · have key : g.appLE U (g ⁻¹ᵁ U) le_rfl ≫ i.appLE (g ⁻¹ᵁ U) ⊤ hy =
        (i ≫ g).appLE U ⊤ hy ≫ (Scheme.ΓSpecIso (.of R)).hom ≫
          (Scheme.ΓSpecIso (.of R)).inv := by
      rw [Iso.hom_inv_id, Category.comp_id]
      exact Scheme.Hom.appLE_comp_appLE i g U (g ⁻¹ᵁ U) ⊤ le_rfl hy
    exact ConcreteCategory.congr_hom key a

variable {X : Over (Spec (CommRingCat.of k))}

/-- The graph of a point of a separated scheme is an affine morphism. -/
theorem isAffineHom_graph [IsSeparated X.hom] (y : specOver k R ⟶ X) :
    IsAffineHom (lift y (𝟙 _)).left := by
  have : IsSeparated (snd X (specOver k R)).left :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback X.hom _)
      (inferInstance : IsSeparated X.hom)
  have : IsClosedImmersion ((lift y (𝟙 _)).left ≫ (snd X (specOver k R)).left) := by
    rw [← Over.comp_left, lift_snd]
    exact (inferInstance : IsClosedImmersion (𝟙 (Spec (CommRingCat.of R))))
  have : IsClosedImmersion (lift y (𝟙 _)).left := .of_comp _ (snd X _).left
  infer_instance

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] (C : TwoChartCover X.hom)

namespace TwoChartCover

/-- The ideal sheaf of the graph of a point of the second chart has the inverse class of the
point. -/
theorem exists_bundleClass_idealModule₁ {y : specOver k R ⟶ X} (hy : ⊤ ≤ y.left ⁻¹ᵁ C.U₁) :
    ∃ hL : (Scheme.Modules.idealModule (lift y (𝟙 _)).left).IsInvertible,
      C.bundleClass ⟨_, hL⟩ =
        (TwoChartCurve.BundleClass.ofPoint C.toTwoChartCurve
          (.inl (pointHom (Over.w y) hy)))⁻¹ := by
  have := isAffineHom_graph y
  obtain ⟨hi, h⟩ := appLE_graph (g := (fst X _).left) (q := (snd X (specOver k R)).left)
    (i := (lift y (𝟙 _)).left) (by rw [← Over.comp_left, lift_fst])
    (by rw [← Over.comp_left, lift_snd]; rfl) (Over.w y) hy C.model_U₁
  refine (C.model R).exists_mk_toBundle_idealModule₁ hi fun x ↦ ?_
  refine RingHom.congr_fun (ringHom_tensor_ext (k := k)
    (φ := ((lift y (𝟙 _)).left.appLE (C.model R).U₁ ⊤ hi).hom.comp (C.model R).e₁.toRingHom)
    (ψ := (Scheme.ΓSpecIso (.of R)).inv.hom.comp
      (C.toTwoChartCurve.evalSection₁ (pointHom (Over.w y) hy)).toRingHom) fun r a ↦ ?_) x
  exact ((congrArg _ (C.model_e₁_tmul r a)).trans (h r a)).trans (congrArg _
    (TwoChartCurve.evalSection₁_tmul _ _ r a).symm)

/-- The ideal sheaf of the graph of a point of the first chart has the inverse class of the
point. -/
theorem exists_bundleClass_idealModule₀ {y : specOver k R ⟶ X} (hy : ⊤ ≤ y.left ⁻¹ᵁ C.U₀) :
    ∃ hL : (Scheme.Modules.idealModule (lift y (𝟙 _)).left).IsInvertible,
      C.bundleClass ⟨_, hL⟩ =
        (TwoChartCurve.BundleClass.ofPoint C.toTwoChartCurve
          (.inr (pointHom (Over.w y) hy)))⁻¹ := by
  have := isAffineHom_graph y
  obtain ⟨hi, h⟩ := appLE_graph (g := (fst X _).left) (q := (snd X (specOver k R)).left)
    (i := (lift y (𝟙 _)).left) (by rw [← Over.comp_left, lift_fst])
    (by rw [← Over.comp_left, lift_snd]; rfl) (Over.w y) hy C.model_U₀
  refine (C.model R).exists_mk_toBundle_idealModule₀ hi fun x ↦ ?_
  refine RingHom.congr_fun (ringHom_tensor_ext (k := k)
    (φ := ((lift y (𝟙 _)).left.appLE (C.model R).U₀ ⊤ hi).hom.comp (C.model R).e₀.toRingHom)
    (ψ := (Scheme.ΓSpecIso (.of R)).inv.hom.comp
      (C.toTwoChartCurve.swap.evalSection₁ (pointHom (Over.w y) hy)).toRingHom) fun r a ↦ ?_) x
  exact ((congrArg _ (C.model_e₀_tmul r a)).trans (h r a)).trans (congrArg _
    (TwoChartCurve.evalSection₁_tmul C.toTwoChartCurve.swap (pointHom (Over.w y) hy) r a).symm)

end TwoChartCover

end ClassicalLanglands.Picard
