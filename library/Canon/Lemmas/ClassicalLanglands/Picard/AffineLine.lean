import Canon.ClassicalLanglands.Picard.Maps.AbelJacobi
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.System
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.TensorHom
import Canon.Lemmas.ClassicalLanglands.Picard.AbelJacobi.IdealModule
import Canon.Lemmas.ClassicalLanglands.Picard.MapValues
import Canon.Lemmas.ClassicalLanglands.SquareRoot.FrameTensor
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.QuasiCoherent.ModuleOnMap
import Mathlib.RingTheory.PolynomialAlgebra

/-!
# The Abel–Jacobi map of the affine line

Over any ring the graph of a point `r` of the affine line is the divisor of the function `t - r`, so
its ideal sheaf is trivial.  In particular this holds for the diagonal, so the affine line has an
Abel–Jacobi map whose values are trivial line bundles.

## Main results

* `AlgebraicGeometry.Scheme.Modules.nonempty_idealModule_iso_unit`: the ideal sheaf of a principal
  divisor is trivial.
* `ClassicalLanglands.AffineLine.nonempty_idealModule_graph_iso`: this holds for graphs.
* `ClassicalLanglands.AffineLine.isAbelJacobiMap_trivial`: `x ↦ O` is an Abel–Jacobi map.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
open AlgebraicGeometry
open scoped Polynomial TensorProduct

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The ideal sheaf of an affine morphism to an affine scheme is trivial if the functions killed are
the multiples of one function that is no zero divisor. -/
theorem nonempty_idealModule_iso_unit {Z Y : Scheme.{u}} (hY : IsAffineOpen (⊤ : Y.Opens))
    (i : Z ⟶ Y) [IsAffineHom i] (f : Γ(Y, ⊤)) (h₀ : i.app ⊤ f = 0)
    (hf : ∀ a, a * f = 0 → a = 0) (h : ∀ a, i.app ⊤ a = 0 → ∃ c, c * f = a) :
    Nonempty (idealModule i ≅ (SheafOfModules.unit Y.ringCatSheaf : Y.Modules)) := by
  have := isQuasicoherent_idealModule i
  have := (isInvertible_unit Y).isQuasicoherent
  obtain ⟨s, hs⟩ := (mem_range_idealModuleι_app i f).2 h₀
  let M : Y.Modules := idealModule i
  let O : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
  let φ : O ⟶ M := homOfSections
    (fun U => AddMonoidHom.mk' (fun r : Γ(Y, U) => r • M.res le_top s) fun (r t : Γ(Y, U)) =>
      add_smul r t _)
    (fun {W V} h r => by
      change (Y.presheaf.map (homOfLE h).op r : Γ(Y, V)) • M.res le_top s =
        M.res h ((show Γ(Y, W) from r) • M.res le_top s)
      rw [res_smul, res_res])
    (fun W r t => mul_smul r (show Γ(Y, W) from t) _)
  have hφ (r : Γ(Y, ⊤)) : (idealModuleι i).app ⊤ (φ.app ⊤ r) = r * f := by
    change (idealModuleι i).app ⊤ (r • M.res le_top s) = _
    rw [res_self, Hom.app_smul, hs]
    rfl
  have htop : Function.Bijective (φ.app ⊤) := by
    refine ⟨(injective_iff_map_eq_zero (φ.app ⊤).hom).2 fun r hr => hf r ?_, fun t => ?_⟩
    · rw [← hφ]
      exact (congrArg _ hr).trans (map_zero _)
    · obtain ⟨c, hc⟩ := h _ ((mem_range_idealModuleι_app i _).1 ⟨t, rfl⟩)
      exact ⟨c, idealModuleι_app_injective i ⊤ ((hφ c).trans hc)⟩
  have : IsIso φ := isIso_of_bijective_app_affine φ IsAffineOpen (fun x U hx => by
      obtain ⟨V, hV, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset hx
      exact ⟨V, hV, hxV, hVU⟩)
    fun V hV => bijective_app_of_le φ hY hV le_top htop
  exact ⟨(asIso φ).symm⟩

end AlgebraicGeometry.Scheme.Modules

namespace ClassicalLanglands.AffineLine

section Algebra

variable (k : Type u) [CommRing k] {R : Type u} [CommRing R] [Algebra k R] (r : R)

/-- The polynomials over `R` are the functions on the affine line over `R`. -/
def functionsEquiv : R[X] ≃ₐ[k] k[X] ⊗[k] R :=
  (polyEquivTensor k R).trans (Algebra.TensorProduct.comm k R k[X])

/-- The value of a function on the affine line over `R` at the point `r`. -/
def valueAt : k[X] ⊗[k] R →ₐ[k] R :=
  Algebra.TensorProduct.lift (Polynomial.aeval r) (AlgHom.id k R) fun _ _ => .all _ _

theorem valueAt_functionsEquiv (p : R[X]) : valueAt k r (functionsEquiv k p) = p.eval r := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, Polynomial.eval_add]
  | monomial n a => simp [valueAt, functionsEquiv, polyEquivTensor_apply, mul_comm]

end Algebra

variable {k : CommRingCat.{u}} (R : CommAlgCat.{u} k) (r : R)

/-- The affine line over `k`. -/
abbrev line (k : CommRingCat.{u}) : Over (Spec k) :=
  (algSpec k).obj (op (CommAlgCat.of k k[X]))

/-- The point of the affine line over `R` at which the coordinate has the value `r`. -/
def pointAt : (algSpec k).obj (op R) ⟶ line k :=
  (algSpec k).map (CommAlgCat.ofHom (Polynomial.aeval r)).op

theorem exists_eq_pointAt (x : (algSpec k).obj (op R) ⟶ line k) : ∃ r, x = pointAt R r := by
  obtain ⟨φ, rfl⟩ := (algSpec k).map_surjective x
  exact ⟨φ.unop.hom Polynomial.X, congrArg (algSpec k).map (Quiver.Hom.unop_inj
    (CommAlgCat.hom_ext (Polynomial.algHom_ext (Polynomial.aeval_X _).symm)))⟩

/-- The graph of a point gives the values of functions there. -/
theorem graph_comp : (lift (pointAt R r) (𝟙 _)).left ≫ (pullbackSpecIso k k[X] R).hom =
    Spec.map (CommRingCat.ofHom (valueAt k r).toRingHom) := by
  have h := Functor.Monoidal.lift_μ (algSpec k)
    (CommAlgCat.ofHom (Polynomial.aeval (R := k) r) : CommAlgCat.of k k[X] ⟶ R).op (𝟙 (op R))
  refine Eq.trans ?_ (congrArg CommaMorphism.left h)
  exact congrArg (fun z => (lift (pointAt R r) z).left ≫ (pullbackSpecIso k k[X] R).hom)
    ((algSpec k).map_id (op R)).symm

/-- The polynomials over `R` as global functions on the affine line over `R`. -/
def sectionsEquiv : R[X] ≃+* Γ((line k ⊗ (algSpec k).obj (op R)).left, ⊤) :=
  (functionsEquiv k).toRingEquiv.trans
    ((Scheme.ΓSpecIso (.of (k[X] ⊗[k] R))).symm.commRingCatIsoToRingEquiv.trans
      (Scheme.Γ.mapIso (pullbackSpecIso k k[X] R).op).commRingCatIsoToRingEquiv)

/-- Along the graph of the point `r` a polynomial has its value at `r`. -/
theorem graph_sectionsEquiv (p : R[X]) :
    (lift (pointAt R r) (𝟙 _)).left.appTop (sectionsEquiv R p) =
      (Scheme.ΓSpecIso (.of R)).inv (p.eval r) := by
  have h : (lift (pointAt R r) (𝟙 _)).left.appTop (sectionsEquiv R p) =
      (Spec.map (CommRingCat.ofHom (valueAt k r).toRingHom)).appTop
        ((Scheme.ΓSpecIso (.of (k[X] ⊗[k] R))).inv (functionsEquiv k p)) := by
    rw [← graph_comp]
    exact (ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop (lift (pointAt R r) (𝟙 _)).left
      (pullbackSpecIso k k[X] R).hom) _).symm
  rw [h, ← valueAt_functionsEquiv k r p]
  exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (valueAt k r).toRingHom)) (functionsEquiv k p)).symm

/-- **The ideal sheaf of the graph of a point of the affine line is trivial.** -/
theorem nonempty_idealModule_graph_iso (x : (algSpec k).obj (op R) ⟶ line k) :
    Nonempty (Scheme.Modules.idealModule (lift x (𝟙 _)).left ≅
      (SheafOfModules.unit _ : (line k ⊗ (algSpec k).obj (op R)).left.Modules)) := by
  obtain ⟨r, rfl⟩ := exists_eq_pointAt R x
  have : IsAffine (line k ⊗ (algSpec k).obj (op R)).left :=
    inferInstanceAs (IsAffine (Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k k[X])))
      (Spec.map (CommRingCat.ofHom (algebraMap k R)))))
  have : IsAffine ((algSpec k).obj (op R)).left := inferInstanceAs (IsAffine (Spec (.of R)))
  refine Scheme.Modules.nonempty_idealModule_iso_unit (isAffineOpen_top _) _
    (sectionsEquiv R (Polynomial.X - Polynomial.C r)) ?_ (fun a ha => ?_) fun a ha => ?_
  · refine (graph_sectionsEquiv R r _).trans ((congrArg _ ?_).trans (map_zero _))
    simp
  · obtain ⟨p, rfl⟩ := (sectionsEquiv R).surjective a
    rw [← map_mul, map_eq_zero_iff _ (sectionsEquiv R).injective] at ha
    rw [(Polynomial.monic_X_sub_C r).mul_left_eq_zero_iff.1 ha, map_zero]
  · obtain ⟨p, rfl⟩ := (sectionsEquiv R).surjective a
    have hp : p.eval r = 0 := (map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (.of R)).inv).1).1 ((graph_sectionsEquiv R r p).symm.trans ha)
    obtain ⟨q, rfl⟩ := Polynomial.dvd_iff_isRoot.2 hp
    exact ⟨sectionsEquiv R q, by rw [← map_mul, mul_comm]⟩

set_option maxHeartbeats 6400000 in
set_option backward.isDefEq.respectTransparency false in
/-- **The affine line has an Abel–Jacobi map with trivial values.** -/
theorem isAbelJacobiMap_trivial (k : CommRingCat.{u}) :
    HasPointValues (LanglandsStatement.toPicardPrestack (LanglandsStatement.pointOfBundle
      (Scheme.LineBundle.trivial (line k ⊗ line k).left))) := by
  have w {X : Scheme.{u}} {M N : X.Modules} (a : M ≅ N) (L : X.Modules) :
      M.tensorObj L ≅ N.tensorObj L := by
    delta Scheme.Modules.tensorObj
    exact Functor.mapIso _ (whiskerRightIso
      (C := PresheafOfModules.{u} (X.presheaf ⋙ forget₂ CommRingCat.{u} RingCat.{u}))
      ((SheafOfModules.forget X.ringCatSheaf).mapIso a) _)
  have h (R : CommAlgCat.{u} k) (x : (algSpec k).obj (op R) ⟶ line k)
      (M : (line k ⊗ (algSpec k).obj (op R)).left.Modules)
      (a : M ≅ (SheafOfModules.unit _ : (line k ⊗ (algSpec k).obj (op R)).left.Modules)) :
      Nonempty (M.tensorObj (Scheme.Modules.idealModule (lift x (𝟙 _)).left) ≅
        (SheafOfModules.unit _ : (line k ⊗ (algSpec k).obj (op R)).left.Modules)) := by
    obtain ⟨e⟩ := nonempty_idealModule_graph_iso R x
    refine ⟨?_ ≪≫ Scheme.Modules.tensorUnitIso _ ≪≫ e⟩
    exact w a _
  have final {X Y : TopCat.{u}} (f : X ⟶ Y) : (Opens.map f).Final := ⟨fun U => by
    let t : StructuredArrow U (Opens.map f) := .mk (Y := ⊤) (homOfLE fun _ _ => trivial)
    have : Nonempty (StructuredArrow U (Opens.map f)) := ⟨t⟩
    have ht (a : StructuredArrow U (Opens.map f)) : a ⟶ t :=
      StructuredArrow.homMk (homOfLE le_top) (Subsingleton.elim _ _)
    exact zigzag_isConnected fun a b => (Zigzag.of_hom (ht a)).trans (Zigzag.of_inv (ht b))⟩
  have e {X Y : Scheme.{u}} (f : X ⟶ Y) {M : Y.Modules}
      (a : M ≅ (SheafOfModules.unit Y.ringCatSheaf : Y.Modules)) :
      (Scheme.Modules.pullback f).obj M ≅ (SheafOfModules.unit X.ringCatSheaf : X.Modules) := by
    refine (Scheme.Modules.pullback f).mapIso a ≪≫ ?_
    exact asIso (C := SheafOfModules _)
      (SheafOfModules.pullbackObjUnitToUnit (Scheme.Hom.toRingCatSheafHom f))
  refine fun p => h _ _ _ ?_
  first
    | exact e _ (e _ (.refl _))
    | exact e _ (e _ (e _ (.refl _)))
    | exact e _ (.refl _)
    | dsimp only [bundleAt, LanglandsStatement.toPicardPrestack, LanglandsStatement.pointOfBundle,
        Scheme.LineBundle.trivial]
      exact e _ (e _ (.refl _))

end ClassicalLanglands.AffineLine
