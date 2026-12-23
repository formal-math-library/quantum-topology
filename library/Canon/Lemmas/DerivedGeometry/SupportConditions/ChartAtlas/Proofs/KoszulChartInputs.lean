import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.Proofs.ChartArrow
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.Proofs.ChartRestriction
import Canon.Lemmas.InfinityCat.LeftFibrationInvertible

/-!
# The data of a Koszul chart from a level

A point at the level of a section with a map, such as a product of charts, that comes from the
strict square gives all the data of a chart to which the section maps, together with the equation
in the points of `U` between the edge of the level and the edge to the chart.

## Main results

* `DerivedGeometry.SupportConditions.exists_comparisonEdge`: points move along a comparison.
* `DerivedGeometry.SupportConditions.exists_koszulChartInputs`: the data of a Koszul chart.
-/

universe u

open CategoryTheory CommDGAlgCat Simplicial Opposite SSet InfinityCat MonoidalCategory
open CartesianMonoidalCategory
open DerivedGeometry.DGModule (homClass)
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace DerivedGeometry.SupportConditions

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
/-- A point over a discrete algebra moves along a comparison, by an invertible edge. -/
theorem exists_comparisonEdge
    (Φ : nerve (ULiftHom.{u + 1} (CommAlgCat.{u} k)) ⊗ Δ[1] ⟶ animatedAlgebras k)
    (hΦ₀ : ι₀ ≫ Φ = discretePoints k) (hΦ : IsInvertibleTransformation Φ) (X : Prestack k)
    {B : CommAlgCat.{u} k} {v : X.points _⦋0⦌} (hv : X.proj.app _ v = discreteVertex B) :
    ∃ (v₁ : X.points _⦋0⦌) (m : Edge v v₁),
      X.proj.app _ m.edge = SSet.yonedaEquiv
        (lift (SSet.const (nerveEquiv.symm (ULiftHom.objUp B))) (𝟙 Δ[1]) ≫ Φ) ∧
      IsInvertibleEdge m := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations X.property
  let c : (animatedAlgebras k : SSet.{u + 1}) _⦋1⦌ :=
    SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm (ULiftHom.objUp B))) (𝟙 Δ[1]) ≫ Φ)
  have hc : (animatedAlgebras k : SSet.{u + 1}).δ 1 c = X.proj.app _ v := by
    refine (InfinityCat.δ_one_component Φ _).trans ?_
    rw [hΦ₀, hv]
    rfl
  obtain ⟨e, he, hec⟩ := X.property.exists_lift_edge v c hc
  refine ⟨_, Edge.mk e he rfl, hec, (InfinityCat.isInvertibleEdge_iff_edge _).2 ?_⟩
  refine leftFibrations.isInvertibleEdge_of_map X.property ?_
  exact hec ▸ (InfinityCat.isInvertibleEdge_iff_edge _).1 (hΦ _)

set_option maxHeartbeats 800000 in
/-- **The data of a Koszul chart from a level.** -/
theorem exists_koszulChartInputs
    (Φ : nerve (ULiftHom.{u + 1} (CommAlgCat.{u} k)) ⊗ Δ[1] ⟶ animatedAlgebras k)
    (hΦ₀ : ι₀ ≫ Φ = discretePoints k)
    (hΦ₁ : ι₁ ≫ Φ = nerveMap (ULiftHom.down ⋙ discreteModelFunctor k) ≫ modelPoints k)
    (hΦ : IsInvertibleTransformation Φ) {X U V : Prestack k} {f : V ⟶ X} {s : X ⟶ V}
    {g : U ⟶ V} (K : Prestack.KoszulChart f s g) {A B C : CommAlgCat.{u} k} (σ : A ⟶ B)
    (ε : B ⟶ A) (γ : B ⟶ C) (hσ : ∀ a, ε.hom (σ.hom a) = a) (fA : A ⟶ K.A) (fB : B ⟶ K.B)
    (fC : C ⟶ K.C) (hε : ∀ b, K.eps.hom (fB.hom b) = fA.hom (ε.hom b))
    (hγ : ∀ b, K.gamma.hom (fB.hom b) = fC.hom (γ.hom b))
    (hfσ : ∀ a, K.sigma.hom (fA.hom a) = fB.hom (σ.hom a))
    {x x' : X.points _⦋0⦌} {v v' : V.points _⦋0⦌} {w w' : U.points _⦋0⦌}
    (ex : Edge x K.x) (hex : X.proj.app _ ex.edge = (discreteEdge fA).edge)
    (ev : Edge v K.v) (hev : V.proj.app _ ev.edge = (discreteEdge fB).edge)
    (ew : Edge w K.w) (hew : U.proj.app _ ew.edge = (discreteEdge fC).edge)
    (mx : Edge x x') (hmx : X.proj.app _ mx.edge = SSet.yonedaEquiv
      (lift (SSet.const (nerveEquiv.symm (ULiftHom.objUp A))) (𝟙 Δ[1]) ≫ Φ))
    (mv : Edge v v') (hmv : V.proj.app _ mv.edge = SSet.yonedaEquiv
      (lift (SSet.const (nerveEquiv.symm (ULiftHom.objUp B))) (𝟙 Δ[1]) ≫ Φ))
    (mw : Edge w w') (hmw : U.proj.app _ mw.edge = SSet.yonedaEquiv
      (lift (SSet.const (nerveEquiv.symm (ULiftHom.objUp C))) (𝟙 Δ[1]) ≫ Φ))
    {yd : (Prestack.dgPoints (Prestack.fibreProduct s g) : SSet.{u + 1}) _⦋0⦌}
    (hyA : (Prestack.dgPoints.algebra _).app _ yd = algebraVertex
      ⟨semifreeResolution (levelAlgebra k ε.hom γ.hom), isSemifree_semifreeResolution _⟩)
    {b : Edge w' ((Prestack.Hom.points (Prestack.fibreProduct.snd s g)).app _
      ((Prestack.dgPoints.point (Prestack.fibreProduct s g)).app _ yd))}
    (hy : IsSquarePoint s.hom g.hom (modelPoints k)
      ((modelFunctor k).map (toChartCorner σ.hom ε.hom γ.hom hσ))
      ((modelFunctor k).map (fibreFst _ _))
      ((modelFunctor k).map (chartCornerEnd σ.hom ε.hom γ.hom))
      ((modelFunctor k).map (ofAlgebraMap γ.hom))
      ((modelFunctor k).map (fromTarget ε.hom γ.hom)) (x := x') (w := w') v'
      (pathFibreProduct.vertexPath s.hom g.hom
        ((Prestack.dgPoints.point (Prestack.fibreProduct s g)).app _ yd)) b) :
    ∃ (w₁ : U.points _⦋0⦌) (mw₁ : Edge K.w w₁) (lw : Edge w' w₁)
      (yd₁ : (Prestack.dgPoints (Prestack.fibreProduct s g) : SSet.{u + 1}) _⦋0⦌)
      (ly : Edge yd yd₁)
      (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
      (ρ : R.1 ⟶ semifreeResolution (levelAlgebra k K.eps.hom K.gamma.hom))
      (c : (pointFibreProduct (Prestack.Hom.points (Prestack.fibreProduct.snd s g)) w₁ :
        SSet.{u + 1}) _⦋0⦌)
      (zd : (Prestack.dgPoints (Prestack.fibreProduct s g) : SSet.{u + 1}) _⦋0⦌)
      (e : Edge zd yd₁)
      (ρ₀ : R.1 ⟶ exteriorDG k (ClassicalFibre K.eps.hom K.gamma.hom)
        (Fin K.retraction.n → ClassicalFibre K.eps.hom K.gamma.hom))
      (eC : R.1.zeroHomology ≃ₐ[k] ClassicalFibre K.eps.hom K.gamma.hom)
      (ξ : Fin K.retraction.n →
        DGModule.homCycles (DG.differentials R.1) (DGModule.self R.1.obj) (-1)),
      IsInvertibleEdge mw₁ ∧
      homMk mw.toTruncated ≫ homMk lw.toTruncated =
        homMk (V := (truncation 2).obj U.points) ew.toTruncated ≫ homMk mw₁.toTruncated ∧
      (Prestack.dgPoints.algebra _).app _ yd₁ = algebraVertex
        ⟨semifreeResolution (levelAlgebra k K.eps.hom K.gamma.hom),
          isSemifree_semifreeResolution _⟩ ∧
      (Prestack.dgPoints.algebra _).app _ ly.edge =
        (algebraEdge (R := ⟨_, isSemifree_semifreeResolution _⟩)
          (S := ⟨_, isSemifree_semifreeResolution _⟩) (resolutionMap (levelMap hε hγ))).edge ∧
      IsStronglyInitial c ∧
      (Prestack.dgPoints.point (Prestack.fibreProduct s g)).app _ zd = c.1.1 ∧
      (Prestack.dgPoints.algebra _).app _ zd = algebraVertex R ∧
      (Prestack.dgPoints.algebra _).app _ e.edge =
        (algebraEdge (S := ⟨_, isSemifree_semifreeResolution _⟩) ρ).edge ∧
      ρ₀ ≫ chartLevelMap K.gamma.hom K.retraction.ker_eps =
        ρ ≫ resolutionProj (levelAlgebra k K.eps.hom K.gamma.hom) ∧
      (∀ a : R.1.zeroCycles, ρ₀.hom.toAlgHom a.1 =
        algebraMap (ClassicalFibre K.eps.hom K.gamma.hom)
          (ExteriorAlgebra _ (Fin K.retraction.n → ClassicalFibre K.eps.hom K.gamma.hom))
          (eC (CommDGAlgCat.toZeroHomology _ a))) ∧
      (∀ l a, ρ₀.hom.toAlgHom ((DG.derivationOfCycle (ξ l)).1 a) =
        (contractionDerivation k
          (LinearMap.proj l : (Fin K.retraction.n → ClassicalFibre K.eps.hom K.gamma.hom) →ₗ[_]
            ClassicalFibre K.eps.hom K.gamma.hom)).1 (ρ₀.hom.toAlgHom a)) ∧
      Submodule.span R.1.zeroHomology (Set.range fun l => homClass (ξ l)) = ⊤ ∧
      ∃ bR : Edge w₁ ((Prestack.Hom.points (Prestack.fibreProduct.snd s g)).app _
          ((Prestack.dgPoints.point (Prestack.fibreProduct s g)).app _ zd)),
        bR.edge = pointFibreProduct.edge c ∧
        homMk b.toTruncated ≫
            homMk ((ly.map (Prestack.dgPoints.point (Prestack.fibreProduct s g))).map
              (Prestack.Hom.points (Prestack.fibreProduct.snd s g))).toTruncated =
          homMk (V := (truncation 2).obj U.points) lw.toTruncated ≫ homMk bR.toTruncated ≫
            homMk ((e.map (Prestack.dgPoints.point (Prestack.fibreProduct s g))).map
              (Prestack.Hom.points (Prestack.fibreProduct.snd s g))).toTruncated := by
  have := K.smooth_C
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations U.property
  obtain ⟨x₁, mx₁, hmx₁, -⟩ := exists_comparisonEdge Φ hΦ₀ hΦ X K.x_proj
  obtain ⟨v₁, mv₁, hmv₁, -⟩ := exists_comparisonEdge Φ hΦ₀ hΦ V K.v_proj
  obtain ⟨w₁, mw₁, hmw₁, hmw₁'⟩ := exists_comparisonEdge Φ hΦ₀ hΦ U K.w_proj
  obtain ⟨dx, lx, hlx, -, -⟩ := exists_modelEdge Φ hΦ₀ hΦ₁ fA X ex hex mx hmx mx₁ hmx₁
  obtain ⟨dv, lv, hlv, -, -⟩ := exists_modelEdge Φ hΦ₀ hΦ₁ fB V ev hev mv hmv mv₁ hmv₁
  obtain ⟨dw, lw, hlw, ⟨tw⟩, ⟨tw'⟩⟩ :=
    exists_modelEdge Φ hΦ₀ hΦ₁ fC U ew hew mw hmw mw₁ hmw₁
  obtain ⟨x₀, e₀, he₀, huniv⟩ := exists_koszulChartArrow Φ hΦ₀ hΦ₁ hΦ K mv₁ hmv₁
  have hσ' : ∀ a, K.eps.hom (K.sigma.hom a) = a := fun a =>
    congrArg (fun m : K.A ⟶ K.A => m.hom a) K.retraction.section_eps
  obtain ⟨yd₁, ly, b₁, bl, hy₁A, hlyA, hy₁, ⟨t₁, -⟩, ⟨t₂, -⟩⟩ :=
    exists_restrictedLevelPoint hσ hσ' hε hγ hfσ s g lx hlx lv hlv lw hlw hyA hy
  obtain ⟨R, ρ, -, c, zd, e, ρ₀, eC, ξ, hc, hcz, hzA, heA, h₁, h₂, h₃, h₄, -, bR, hbR, t₃, -⟩ :=
    exists_chartInputs K.sigma.hom K.eps.hom K.gamma.hom hσ' K.retraction.b K.retraction.ker_eps
      K.retraction.regular s g he₀ huniv hy₁A hy₁
  refine ⟨w₁, mw₁, lw, yd₁, ly, R, ρ, c, zd, e, ρ₀, eC, ξ, hmw₁', ?_, hy₁A, hlyA, hc, hcz, hzA,
    heA, h₁, h₂, h₃, h₄, bR, hbR, ?_⟩
  · exact ((TwoCells.nonempty_compStruct_iff mw lw dw).1 ⟨tw'⟩).trans
      ((TwoCells.nonempty_compStruct_iff ew mw₁ dw).1 ⟨tw⟩).symm
  · exact ((TwoCells.nonempty_compStruct_iff _ _ bl).1 ⟨t₁⟩).trans
      (((TwoCells.nonempty_compStruct_iff _ _ bl).1 ⟨t₂⟩).symm.trans
        (congrArg (homMk lw.toTruncated ≫ ·)
          ((TwoCells.nonempty_compStruct_iff _ _ b₁).1 ⟨t₃⟩).symm))

end DerivedGeometry.SupportConditions
