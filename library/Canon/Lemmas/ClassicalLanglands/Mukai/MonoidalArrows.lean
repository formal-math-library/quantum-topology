import Canon.Lemmas.ClassicalLanglands.Mukai.MonoidalPullback
import Canon.Lemmas.ClassicalLanglands.Mukai.ProjectionFormula
import Canon.Lemmas.InfinityCat.LeftModuleConservative
import Canon.Lemmas.InfinityCat.LinearTransform.ModuleFibration
import Canon.InfinityCat.MonoidalFunctorModule
import Mathlib.CategoryTheory.FiberedCategory.Fiber

/-!
# Arrows of a family given by edges of the monoidal derived categories

An edge of `D(X)^⊗`, a component of a monoidal pullback or the arrow of an object of `D(X)`, as
tensored over a monoidal infinity-category, gives a class in the homotopy category of the family.
When the edge is coCartesian the class is strongly cocartesian over the arrow of the base given
by the cut functor.

## Main results

* `AlgebraicGeometry.Scheme.monoidalQCoh.isStronglyCocartesian_incl`,
  `AlgebraicGeometry.Scheme.monoidalQCoh.isStronglyCocartesian_component`,
  `AlgebraicGeometry.Scheme.monoidalQCoh.isStronglyCocartesian_arrow`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory Limits
open MonoidalClosed
open SSet
open SSet.Truncated (HomotopyCategory)
open InfinityCat

noncomputable section

namespace InfinityCat.leftModuleOfFunctor

variable {A B : SSet.{u}} {qB : B ⟶ NDelta.{u} 1} {g : A ⟶ B}

/-- The arrows of a tensored infinity-category along a monoidal functor, as a transformation. -/
def arrowTransformation (qB : B ⟶ NDelta.{u} 1) (g : A ⟶ B) :
    leftModuleOfFunctor qB g ⊗ Δ[1] ⟶ B :=
  lift (snd _ _) (fst _ _) ≫ uncurry (arrow qB g)

/-- The transformation starts at the marked source. -/
theorem ι₀_arrowTransformation : ι₀ ≫ arrowTransformation qB g = source qB g := by
  have : (ι₀ : leftModuleOfFunctor qB g ⟶ _) ≫ lift (snd _ _) (fst _ _) =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) := by
    rw [comp_lift, ι₀_snd, ι₀_fst]
  rw [arrowTransformation, reassoc_of% this, lift_const_uncurry, arrow, Category.assoc]
  rfl

/-- The transformation ends at the image of the object of `A`. -/
theorem ι₁_arrowTransformation : ι₁ ≫ arrowTransformation qB g = toAlgebra qB g ≫ g := by
  have : (ι₁ : leftModuleOfFunctor qB g ⟶ _) ≫ lift (snd _ _) (fst _ _) =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) := by
    rw [comp_lift, ι₁_snd, ι₁_fst]
  rw [arrowTransformation, reassoc_of% this, lift_const_uncurry, arrow, Category.assoc, toAlgebra,
    pullback.condition]
  rfl

/-- A component of the transformation is the arrow of the object. -/
theorem component_arrowTransformation (x : (leftModuleOfFunctor qB g) _⦋0⦌) :
    SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ arrowTransformation qB g) =
      ihomEdge ((arrow qB g).app _ x) := by
  rw [ihomEdge_app, arrowTransformation]
  refine congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).symm.trans ?_)
  rw [comp_lift, lift_snd, lift_fst]

/-- A map of tensored infinity-categories that applies `F` to arrows applies it to the
transformations. -/
theorem arrowTransformation_map {B' : SSet.{u}} {qB' : B' ⟶ NDelta.{u} 1} {g' : A ⟶ B'}
    {F : B ⟶ B'} {φ : leftModuleOfFunctor qB g ⟶ leftModuleOfFunctor qB' g'}
    (hφ : φ ≫ arrow qB' g' = arrow qB g ≫ (ihom (Δ[1] : SSet.{u})).map F) :
    φ ▷ Δ[1] ≫ arrowTransformation qB' g' = arrowTransformation qB g ≫ F := by
  rw [arrowTransformation, arrowTransformation, Category.assoc, ← uncurry_natural_right, ← hφ,
    uncurry_natural_left]
  simp only [← Category.assoc]
  refine congrArg (· ≫ _) ?_
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp

end InfinityCat.leftModuleOfFunctor

/-- An arrow of a fibre category that is invertible in the total category is invertible. -/
theorem CategoryTheory.Functor.Fiber.isIso_of_isIso_map {𝒳 𝒮 : Type*} [Category 𝒳] [Category 𝒮]
    {P : 𝒳 ⥤ 𝒮} {R : 𝒮} {a b : P.Fiber R} (φ : a ⟶ b)
    (h : IsIso (Functor.Fiber.fiberInclusion.map φ)) : IsIso φ := by
  obtain ⟨φ, hφ⟩ := φ
  change IsIso φ at h
  exact ⟨⟨CategoryTheory.inv φ, IsHomLift.lift_id_inv_isIso P R φ⟩,
    Functor.Fiber.hom_ext (IsIso.hom_inv_id φ), Functor.Fiber.hom_ext (IsIso.inv_hom_id φ)⟩

/-- Composing with an arrow over an identity does not change the arrow below. -/
theorem CategoryTheory.Functor.isHomLift_comp_of_id {𝒳 𝒮 : Type*} [Category 𝒳] [Category 𝒮]
    {P : 𝒳 ⥤ 𝒮} {R S : 𝒮} {f : R ⟶ S} {a b c : 𝒳} {φ : a ⟶ b} {ψ : b ⟶ c}
    (hφ : P.IsHomLift f φ) (hψ : P.IsHomLift (𝟙 S) ψ) : P.IsHomLift f (φ ≫ ψ) :=
  inferInstance

/-- Composing with an isomorphism over an identity preserves strongly cocartesian arrows. -/
theorem CategoryTheory.Functor.isStronglyCocartesian_comp_of_id {𝒳 𝒮 : Type*} [Category 𝒳]
    [Category 𝒮] {P : 𝒳 ⥤ 𝒮} {R S : 𝒮} {f : R ⟶ S} {a b c : 𝒳} {φ : a ⟶ b} {ψ : b ⟶ c}
    (hφ : P.IsStronglyCocartesian f φ) (hψ : P.IsHomLift (𝟙 S) ψ) (hi : IsIso ψ) :
    P.IsStronglyCocartesian f (φ ≫ ψ) := by
  have := Functor.IsStronglyCocartesian.of_isIso P (𝟙 S) ψ
  rw [← Category.comp_id f]
  infer_instance

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)}

/-- The edge of the base over an edge of `N(Δᵒᵖ)`. -/
theorem operatorBase.ofScheme_edge (X : P.FullSubcategory) {d : (NDelta.{u + 1} 1) _⦋1⦌}
    {m n : ℕ} {α : FinPtd.of.{u + 1} m ⟶ FinPtd.of n}
    (hd : (NDelta.cut 1).app _ d = ComposableArrows.mk₁ α) :
    (operatorBase.ofScheme X).app _ d = ComposableArrows.mk₁ (operatorBase.hom (𝟙 X) α) := by
  refine (congrArg (fun z => Functor.prod'
    ((SSet.const (nerveEquiv.symm (op X)) : _ ⟶ nerve P.FullSubcategoryᵒᵖ).app _ d) z)
      hd).trans ?_
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

variable {E : SSet.{u + 1}} {q : E ⟶ operatorBase P} [Quasicategory E]

namespace monoidalQCoh

/-- The class of the image of a coCartesian edge of `D(X)^⊗` is strongly cocartesian. -/
theorem isStronglyCocartesian_incl (hq : IsCoCartesianFibration q) {X : P.FullSubcategory}
    {k l : (monoidalQCoh q X) _⦋0⦌} (e : Edge k l)
    (he : IsCoCartesianEdge (monoidalQCoh.proj q X) e.edge) {m n : ℕ}
    {α : FinPtd.of.{u + 1} m ⟶ FinPtd.of n}
    (hα : (NDelta.cut 1).app _ ((monoidalQCoh.proj q X).app _ e.edge) = ComposableArrows.mk₁ α) :
    (indexFunctor q).IsStronglyCocartesian (operatorBase.hom (𝟙 X) α)
      (HomotopyCategory.homMk (e.map (monoidalQCoh.incl q X)).toTruncated) := by
  refine IsCoCartesianEdge.isStronglyCocartesian_homMk (e := e.map (monoidalQCoh.incl q X))
    ((Straightening.isCoCartesianEdge_app_iff_of_isPullback hq (isPullback_monoidalQCoh q X)
      e.edge).2 he) _ ?_
  rw [Edge.map_edge, ← NatTrans.comp_app_apply, (isPullback_monoidalQCoh q X).w,
    NatTrans.comp_app_apply]
  exact operatorBase.ofScheme_edge X hα

/-- The class of a component of a monoidal pullback is strongly cocartesian. -/
theorem isStronglyCocartesian_component {X Y : P.FullSubcategory} {f : Y ⟶ X}
    {h : monoidalQCoh q X ⊗ Δ[1] ⟶ E} (hh : h ≫ q = monoidalQCoh.pullbackBase q f)
    (hc : ∀ k, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h)))
    (k : (monoidalQCoh q X) _⦋0⦌) {n : ℕ}
    (hk : (monoidalQCoh.proj q X ≫ NDelta.cut 1).app _ k = NFin.pt n) {x y : E _⦋0⦌}
    (e : Edge x y) (he : e.edge = SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h)) :
    (indexFunctor q).IsStronglyCocartesian (operatorBase.hom f (𝟙 (FinPtd.of n)))
      (HomotopyCategory.homMk e.toTruncated) := by
  refine IsCoCartesianEdge.isStronglyCocartesian_homMk (by rw [he]; exact hc k) _ ?_
  rw [he, ← SSet.yonedaEquiv_comp, Category.assoc, hh]
  have hfst : lift (SSet.const k) (𝟙 Δ[1]) ≫ fst _ _ ≫ monoidalQCoh.proj q X ≫ NDelta.cut 1 =
      SSet.const (NFin.pt n) := by
    rw [lift_fst_assoc, const_comp, hk]
  have hsnd : lift (SSet.const k) (𝟙 Δ[1]) ≫ snd _ _ ≫
      SSet.yonedaEquiv.symm (nerve.edgeMk (C := P.FullSubcategoryᵒᵖ) f.op).edge =
        SSet.yonedaEquiv.symm (nerve.edgeMk (C := P.FullSubcategoryᵒᵖ) f.op).edge := by
    rw [lift_snd_assoc, Category.id_comp]
  have : lift (SSet.const k) (𝟙 Δ[1]) ≫ monoidalQCoh.pullbackBase q f =
      operatorBase.pair (SSet.yonedaEquiv.symm (nerve.edgeMk (C := P.FullSubcategoryᵒᵖ) f.op).edge)
        (SSet.const (NFin.pt n)) := by
    refine operatorBase.hom_ext ?_ ?_
    · rw [Category.assoc, monoidalQCoh.pullbackBase, operatorBase.pair_toSchemes,
        operatorBase.pair_toSchemes, hsnd]
    · rw [Category.assoc, monoidalQCoh.pullbackBase, operatorBase.pair_toFinPointed,
        operatorBase.pair_toFinPointed, hfst]
  rw [this]
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

open leftModuleOfFunctor in
/-- The arrow of an object over `[1]` is strongly cocartesian over the first inert map. -/
theorem isStronglyCocartesian_arrow (hq : IsCoCartesianFibration q) {X : P.FullSubcategory}
    {A : SSet.{u + 1}} {p : A ⟶ NDelta.{u + 1} 1} {g : A ⟶ monoidalQCoh q X}
    (hg : g ≫ monoidalQCoh.proj q X = p)
    (k : (leftModuleOfFunctor (monoidalQCoh.proj q X) g) _⦋0⦌)
    (hk : (toAlgebra (monoidalQCoh.proj q X) g ≫ p).app _ k = NDelta.pt fun _ => ⦋1⦌)
    {x y : E _⦋0⦌} (e : Edge x y)
    (he : e.edge = SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫
      arrowTransformation (monoidalQCoh.proj q X) g ≫ monoidalQCoh.incl q X)) :
    (indexFunctor q).IsStronglyCocartesian (operatorBase.hom (𝟙 X) (FinPtd.rho 2 0))
      (HomotopyCategory.homMk e.toTruncated) := by
  let z := (pullback.snd g (selfTensored.toOperad (monoidalQCoh.proj q X))).app _ k
  have he' : e.edge = (monoidalQCoh.incl q X).app _ (ihomEdge z.1) := by
    rw [he, ← Category.assoc, SSet.yonedaEquiv_comp, component_arrowTransformation]
    rfl
  refine IsCoCartesianEdge.isStronglyCocartesian_homMk ?_ _ ?_
  · rw [he']
    exact (Straightening.isCoCartesianEdge_app_iff_of_isPullback hq (isPullback_monoidalQCoh q X)
      _).2 (selfTensored.isCoCartesianEdge_vertex z)
  rw [he', ← NatTrans.comp_app_apply, (isPullback_monoidalQCoh q X).w, NatTrans.comp_app_apply]
  refine operatorBase.ofScheme_edge X ?_
  have hz : (selfTensored.toBase (monoidalQCoh.proj q X)).app _ z =
      nerveEquiv.symm (op (DeltaN.of.{u + 1} fun _ : Fin 1 => ⦋1⦌)) := by
    have hb : pullback.snd g (selfTensored.toOperad (monoidalQCoh.proj q X)) ≫
        selfTensored.toBase (monoidalQCoh.proj q X) = toAlgebra (monoidalQCoh.proj q X) g ≫ p := by
      rw [selfTensored.toBase, ← pullback.condition_assoc, hg]
      rfl
    exact ((congrArg (fun m => m.app _ k) hb).trans hk)
  have hp : (monoidalQCoh.proj q X).app _ (ihomEdge z.1) = ihomEdge
      (NDelta.markedArrow.app _ ((selfTensored.toBase (monoidalQCoh.proj q X)).app _ z)) := by
    rw [← ihomEdge_ihomMap]
    exact congrArg ihomEdge z.2.2
  rw [hp, hz, ihomEdge_markedArrow]
  refine (nerveMap_app_mk₁ _ _).trans (congrArg ComposableArrows.mk₁ ?_)
  funext i
  fin_cases i <;> rfl

end monoidalQCoh

end AlgebraicGeometry.Scheme
