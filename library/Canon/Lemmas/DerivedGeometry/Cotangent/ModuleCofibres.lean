import Canon.CategoryTheory.Triangulated.FiberCofiber
import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.ProductInvariance
import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.ZeroSectionFinal
import Canon.Lemmas.DerivedGeometry.ProductFunctors.Colimits
import Canon.Lemmas.InfinityCat.CoCartesianOfPushout
import Canon.Lemmas.InfinityCat.PrLLimits.InvertiblePart
import Canon.Lemmas.InfinityCat.RestrictionInvertibleLift
import Canon.Lemmas.InfinityCat.Stable.CofibreExistence
import Canon.Lemmas.InfinityCat.Stable.DegenerateSquare
import Canon.Lemmas.InfinityCat.Stable.ParallelCoCartesian
import Canon.Lemmas.InfinityCat.Stable.PushoutOver
import Canon.Lemmas.InfinityCat.Stable.SpanEdges

/-!
# Pushouts and base change of modules over animated algebras

A span of pairs of an animated algebra and a connective module has a pushout over any given pushout
of its algebras.  Over a constant square of algebras this is a pushout of modules, so every map of
modules over one animated algebra has a cofibre.  The pushout of the zero module along a map `g` of
algebras and of the map from zero to a module is a base change of the module along `g`.

## Main results

* `DerivedGeometry.Cotangent.exists_pushoutSquare_over_algebras`: pushouts of pairs.
* `DerivedGeometry.Cotangent.nonempty_cofiber`: cofibres of maps of modules.
* `DerivedGeometry.Cotangent.exists_baseChange`: base change of modules.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat

noncomputable section

namespace DerivedGeometry.Cotangent

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

variable {k : Type u} [CommRing k]

/-- An invertible map out of the algebra of a pair lifts to an invertible map of pairs. -/
theorem exists_invertible_lift {m : (animatedModules k) _⦋0⦌} {B : (animatedAlgebras k) _⦋0⦌}
    (e : Edge ((animatedModules.toAlgebra k).app _ m) B) (I : e.InvStruct) :
    ∃ (m' : (animatedModules k) _⦋0⦌) (e' : Edge m m'), Nonempty e'.InvStruct ∧
      (animatedModules.toAlgebra k).app _ e'.edge = e.edge := by
  have := mono_opIndexMap_zeroModule k
  have hiso : InfinityCat.IsIsofibration (animatedModules.ι k ≫
      (pre (opIndexMap (PolynomialModuleCat.zeroModule k))).app
        SSet.infinityCategoryOfSpaces.{u}) :=
    (isIsofibration_pre _).comp_fullSubcomplex_ι
      (P := {F | IsProductPreservingModule k (SSet.homOfVertex F)}) fun f hf hx => by
      obtain ⟨J⟩ := IsInvertibleEdge.nonempty_invStruct hf
      exact isProductPreservingModule_of_invertible f J hx
  rw [← toAlgebra_ι] at hiso
  obtain ⟨m', e', J, he⟩ := hiso.2.2.2 m _ (e.map (animatedAlgebras.ι k))
    ⟨I.map (animatedAlgebras.ι k)⟩
  exact ⟨m', e', J, Subtype.ext he⟩

/-- **A span of pairs has a pushout over any pushout of its algebras.** -/
theorem exists_pushoutSquare_over_algebras (q : (squareSpan : SSet.{u + 1}) ⟶ animatedModules k)
    {y : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ animatedAlgebras k}
    (hy : IsInitialExtension squareSpan.ι y)
    (h : q ≫ animatedModules.toAlgebra k = squareSpan.ι ≫ y) :
    ∃ z : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ animatedModules k, IsInitialExtension squareSpan.ι z ∧
      squareSpan.ι ≫ z = q ∧ z ≫ animatedModules.toAlgebra k = y := by
  have := innerFibration_toAlgebra (k := k)
  have := quasicategory_animatedAlgebras k
  have : SSet.Quasicategory (animatedModules k) :=
    inferInstanceAs (SSet.Quasicategory (InfinityCat.fullSubcomplex
      ((ihom (opIndex (PolynomialModuleCat k))).obj SSet.infinityCategoryOfSpaces.{u}) _ :
        SSet.{u + 1}))
  obtain ⟨c, x, h₀, hc⟩ := ProductFunctors.hasColimitsOfShape_animatedModules k
    (K := (squareSpan : SSet.{u + 1})) (fun n => by
      have : ∀ d, Small.{u} ((Δ[1] : SSet.{u + 1}).obj d) := fun d =>
        small_of_injective stdSimplex.objEquiv.injective
      have : Small.{u} (((Δ[1] : SSet.{u + 1}) ⊗ Δ[1] : SSet.{u + 1}).obj n) :=
        inferInstanceAs (Small.{u} ((Δ[1] : SSet.{u + 1}).obj n × (Δ[1] : SSet.{u + 1}).obj n))
      exact small_of_injective Subtype.val_injective) q
  obtain ⟨z, hz, -, hpo⟩ := exists_pushoutSquare hc
  have hi := isInitialExtension_squareSpan_of_isPushoutSquare z hpo
  obtain ⟨z', hz', hs, hp⟩ := exists_pushoutSquare_over (p := animatedModules.toAlgebra k)
    (fun _ _ e I => exists_invertible_lift e I) hi (isInitialExtension_toAlgebra hi) hy
    (by rw [reassoc_of% hz, reassoc_of% h₀, h])
  exact ⟨z', hz', hs.trans (hz.trans h₀), hp⟩

/-- **Every map of modules over an animated algebra has a cofibre.** -/
theorem nonempty_cofiber {B : (animatedAlgebras k) _⦋0⦌}
    {M N : (modulesOver B : SSet.{u + 1}) _⦋0⦌} (v : Edge M N) : Nonempty v.Cofiber := by
  have := innerFibration_toAlgebra (k := k)
  have := quasicategory_animatedAlgebras k
  have := quasicategory_modulesOver B
  have hB := isInitialExtension_const_span B
  obtain ⟨y'', y, f'', g, f, h, τ₁, τ₂, hy, hpo⟩ := exists_cofiber_of_hasColimitsOfShape
    (fun q => by
      obtain ⟨z, hz, hs, hp⟩ := exists_pushoutSquare_over_algebras
        (squareSpanIsoHorn.hom ≫ q ≫ (fibre (animatedModules.toAlgebra k) B).ι) hB
        (by rw [Category.assoc, Category.assoc, fibre_ι_comp, SSet.comp_const, SSet.comp_const,
          SSet.comp_const])
      let R : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (modulesOver B : SSet.{u + 1}) :=
        Subcomplex.lift z (range_le_fibre _ _ _ hp)
      have hR : squareSpan.ι ≫ R = squareSpanIsoHorn.hom ≫ q := by
        rw [← cancel_mono (fibre (animatedModules.toAlgebra k) B).ι, Category.assoc,
          Subcomplex.lift_ι, hs, Category.assoc]
      refine ⟨_, _, ?_, (isPushoutSquare_iff_isColimitCocone R).1
        (isPushoutSquare_fibre R ((Subcomplex.lift_ι _ _).symm ▸ hz) hB)⟩
      rw [← whiskerRight_squareCollapse, Category.assoc, ι₀_comp_assoc,
        reassoc_of% ι₀_squareCollapse, Category.assoc, hR, Iso.inv_hom_id_assoc])
    ⟨_, isZeroVertex_zeroObject B⟩ v
  exact ⟨⟨y, y'', f, f'', g, h, τ₁, τ₂, hy, hpo⟩⟩

/-- **Base change of modules**: every pair has a coCartesian map over each map out of its
algebra. -/
theorem exists_baseChange (g : (animatedAlgebras k) _⦋1⦌) {m : (animatedModules k) _⦋0⦌}
    (hm : (animatedModules.toAlgebra k).app _ m = (animatedAlgebras k).δ 1 g) :
    ∃ c, IsCoCartesianEdge (animatedModules.toAlgebra k) c ∧
      (animatedModules.toAlgebra k).app _ c = g ∧ (animatedModules k).δ 1 c = m := by
  have := innerFibration_toAlgebra (k := k)
  have := quasicategory_animatedAlgebras k
  have : SSet.Quasicategory (animatedModules k) :=
    inferInstanceAs (SSet.Quasicategory (InfinityCat.fullSubcomplex
      ((ihom (opIndex (PolynomialModuleCat k))).obj SSet.infinityCategoryOfSpaces.{u}) _ :
        SSet.{u + 1}))
  let A := (animatedAlgebras k).δ 1 g
  have hA : ∀ x, (animatedModules.toAlgebra k).app (op ⦋0⦌) ((zeroSection k).app _ x) = x :=
    fun x => congrArg (fun φ => φ.app _ x) (zeroSection_toAlgebra k)
  obtain ⟨e, he⟩ := (isInitialOver_zeroSection A).exists_edge (z' := m)
    ((Edge.id A).ofEq (hA A).symm hm.symm)
  let f : Edge ((zeroSection k).app _ A) ((zeroSection k).app _ ((animatedAlgebras k).δ 0 g)) :=
    (Edge.mk g rfl rfl).map (zeroSection k)
  obtain ⟨q, q₁, q₂⟩ : ∃ q : (squareSpan : SSet.{u + 1}) ⟶ animatedModules k,
      q.app _ spanEdge₁ = e.edge ∧ q.app _ spanEdge₂ = f.edge := by
    refine ⟨squareSpanIsoHorn.hom ≫ hornSpan e f, ?_, ?_⟩
    · refine (congrArg ((hornSpan e f).app _) spanToHorn_spanUpperEdge).trans ?_
      rw [hornSpan, ← NatTrans.comp_app_apply, horn₂₀.isPushout.inl_desc]
      exact SSet.yonedaEquiv_symm_app_id _
    · refine (congrArg ((hornSpan e f).app _) (show spanToHorn.app _ spanEdge₂ =
        horn₂₀.ι₀₂.app _ (SSet.yonedaEquiv (𝟙 Δ[1])) from Subtype.ext
          (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))).trans ?_
      rw [hornSpan, ← NatTrans.comp_app_apply, horn₂₀.isPushout.inr_desc]
      exact SSet.yonedaEquiv_symm_app_id _
  let gA : (Δ[1] : SSet.{u + 1}) ⟶ animatedAlgebras k := SSet.yonedaEquiv.symm g
  obtain ⟨z, hz, hs, hp⟩ := exists_pushoutSquare_over_algebras q
    (isInitialExtension_firstColumn_span gA) (squareSpan_hom_ext
      (by
        refine (congrArg ((animatedModules.toAlgebra k).app _) q₁).trans
          (he.trans ((Edge.id_edge A).trans ?_))
        refine Eq.trans ?_ (congrArg (gA.app _) (show (Δ[1] : SSet.{u + 1}).σ 0
          (stdSimplex.obj₀Equiv.symm 0) = _ from
            SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
        rw [σ_naturality_apply, SSet.yonedaEquiv_symm_app_vertex_zero])
      (by
        refine (congrArg ((animatedModules.toAlgebra k).app _) q₂).trans ?_
        refine (congrArg (fun φ => φ.app _ g) (zeroSection_toAlgebra k)).trans ?_
        refine (SSet.yonedaEquiv_symm_app_id g).symm.trans (congrArg (gA.app _) ?_)
        exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
  have z₁ : z.app _ (unitSquareEdge 0 0 1 0).edge = e.edge :=
    (congrArg (fun φ => φ.app _ spanEdge₁) hs).trans q₁
  have z₂ : z.app _ (unitSquareEdge 0 0 0 1).edge = f.edge :=
    (congrArg (fun φ => φ.app _ spanEdge₂) hs).trans q₂
  refine ⟨_, isCoCartesianEdge_of_isPushoutSquare z hz (isInitialExtension_toAlgebra hz)
    fun i => ?_, ?_, ?_⟩
  · obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i
    · refine (congrArg (IsInitialOver _) ?_).mpr (isInitialOver_zeroSection A)
      exact ((unitSquareEdge 0 0 0 1).map z).src_eq.symm.trans ((congrArg _ z₂).trans f.src_eq)
    · refine (congrArg (IsInitialOver _) ?_).mpr
        (isInitialOver_zeroSection ((animatedAlgebras k).δ 0 g))
      exact ((unitSquareEdge 0 0 0 1).map z).tgt_eq.symm.trans ((congrArg _ z₂).trans f.tgt_eq)
  · refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    rw [Category.assoc, hp]
    exact SSet.yonedaEquiv.apply_symm_apply g
  · refine (δ_one_yonedaEquiv _).trans ?_
    exact ((unitSquareEdge 0 0 1 0).map z).tgt_eq.symm.trans ((congrArg _ z₁).trans e.tgt_eq)

end DerivedGeometry.Cotangent
