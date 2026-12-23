import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.ChartCover
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.ChartCoverEdges
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.Proofs.ChartPath
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.Proofs.KoszulChartInputs
import Canon.Lemmas.DerivedGeometry.SmoothPointsInitial

/-!
# A Koszul chart of a stage

A strongly initial point over a smooth point that maps smoothly to a chart, with an edge to a
level whose square is the strict one, has an edge to the chart: the map of algebras is flat, and
with the data of the chart it is one end of a path to the map through the level.

## Main results

* `DerivedGeometry.SupportConditions.exists_koszulStageChart`: the chart with its edge and path.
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
/-- A smooth edge followed by an invertible one is smooth. -/
theorem exists_isSmooth_comp_invertible {U : Prestack k} [Quasicategory U.points]
    {a b c : U.points _⦋0⦌} (e : Edge a b) (he : animatedAlgebras.IsSmooth (U.proj.app _ e.edge))
    (m : Edge b c) (hm : IsInvertibleEdge m) :
    ∃ r : Edge a c, animatedAlgebras.IsSmooth (U.proj.app _ r.edge) ∧
      homMk (V := (truncation 2).obj U.points) r.toTruncated =
        homMk e.toTruncated ≫ homMk m.toTruncated := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨r, hr⟩ := TwoCells.exists_homMk_eq
    (homMk (V := (truncation 2).obj U.points) e.toTruncated ≫ homMk m.toTruncated)
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff e m r).2 hr.symm
  have he' : animatedAlgebras.IsSmooth (e.map U.proj).edge := he
  have hm' : animatedAlgebras.IsSmooth (m.map U.proj).edge :=
    animatedAlgebras.isSmooth_of_isInvertibleEdge (m.map U.proj) (hm.map U.proj)
  have hr' : animatedAlgebras.IsSmooth (r.map U.proj).edge :=
    animatedAlgebras.IsSmooth.comp (t.map U.proj) he' hm'
  exact ⟨r, hr', hr⟩

set_option maxHeartbeats 800000 in
/-- **The chart of a stage.** -/
theorem exists_koszulStageChart (hT : InfinityCat.IsEquivalence (toAnimated k))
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
    (hws : Prestack.IsSmoothPoint U w)
    (hews : animatedAlgebras.IsSmooth (U.proj.app _ ew.edge))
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
        ((Prestack.dgPoints.point (Prestack.fibreProduct s g)).app _ yd)) b)
    {d : (Prestack.dgPoints (Prestack.fibreProduct s g) : SSet.{u + 1}) _⦋0⦌}
    {bd : Edge w ((Prestack.Hom.points (Prestack.fibreProduct.snd s g)).app _
      ((Prestack.dgPoints.point (Prestack.fibreProduct s g)).app _ d))}
    (hbd : IsStronglyInitial
      (underObjects.ofEdge (G := Prestack.Hom.points (Prestack.fibreProduct.snd s g)) bd))
    {R₀ : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {φ₀ : R₀.1 ⟶ semifreeResolution (levelAlgebra k ε.hom γ.hom)} (a₁ : Edge d yd)
    (ha₁ : (Prestack.dgPoints.algebra _).app _ a₁.edge =
      (algebraEdge (S := ⟨_, isSemifree_semifreeResolution _⟩) φ₀).edge)
    (h₁ : homMk bd.toTruncated ≫
        homMk ((a₁.map (Prestack.dgPoints.point (Prestack.fibreProduct s g))).map
          (Prestack.Hom.points (Prestack.fibreProduct.snd s g))).toTruncated =
      homMk (V := (truncation 2).obj U.points) mw.toTruncated ≫ homMk b.toTruncated)
    {κ : levelAlgebra k ε.hom γ.hom ⟶ exteriorDG k (ClassicalFibre K.eps.hom K.gamma.hom)
      (Fin K.retraction.n → ClassicalFibre K.eps.hom K.gamma.hom)}
    (hκ : κ ≫ chartLevelMap K.gamma.hom K.retraction.ker_eps = levelMap hε hγ) :
    ∃ (u : (Prestack.smoothPoints (Prestack.fibreProduct s g) : SSet.{u + 1}) _⦋0⦌)
      (e₀ : Edge d u.1)
      (ψ : R₀.1 ⟶ (algebraOf ((Prestack.smoothPoints.algebra _).app _ u)).1)
      (ρ' : (algebraOf ((Prestack.smoothPoints.algebra _).app _ u)).1 ⟶
        exteriorDG k (ClassicalFibre K.eps.hom K.gamma.hom)
          (Fin K.retraction.n → ClassicalFibre K.eps.hom K.gamma.hom))
      (eC : CommDGAlgCat.zeroHomology (algebraOf ((Prestack.smoothPoints.algebra _).app _ u)).1
        ≃ₐ[k] ClassicalFibre K.eps.hom K.gamma.hom)
      (ξ : Fin K.retraction.n → DGModule.homCycles
        (DG.differentials (algebraOf ((Prestack.smoothPoints.algebra _).app _ u)).1)
        (DGModule.self (algebraOf ((Prestack.smoothPoints.algebra _).app _ u)).1.obj) (-1))
      (H : R₀.1 ⟶ PathForms.obj (exteriorDG k (ClassicalFibre K.eps.hom K.gamma.hom)
        (Fin K.retraction.n → ClassicalFibre K.eps.hom K.gamma.hom)))
      (w₁ : U.points _⦋0⦌) (mw₁ : Edge K.w w₁)
      (c : (pointFibreProduct (Prestack.Hom.points (Prestack.fibreProduct.snd s g)) w₁ :
        SSet.{u + 1}) _⦋0⦌)
      (bR : Edge w₁ ((Prestack.Hom.points (Prestack.fibreProduct.snd s g)).app _
        ((Prestack.dgPoints.point (Prestack.fibreProduct s g)).app _ u.1))),
      (Prestack.dgPoints.algebra _).app _ e₀.edge = (algebraEdge ψ).edge ∧
      IsFlatMap ψ ∧
      (∀ a : (algebraOf ((Prestack.smoothPoints.algebra _).app _ u)).1.zeroCycles,
        ρ'.hom.toAlgHom a.1 =
          algebraMap (ClassicalFibre K.eps.hom K.gamma.hom)
            (ExteriorAlgebra _ (Fin K.retraction.n → ClassicalFibre K.eps.hom K.gamma.hom))
            (eC (CommDGAlgCat.toZeroHomology _ a))) ∧
      (∀ l a, ρ'.hom.toAlgHom ((DG.derivationOfCycle (ξ l)).1 a) =
        (contractionDerivation k
          (LinearMap.proj l : (Fin K.retraction.n → ClassicalFibre K.eps.hom K.gamma.hom) →ₗ[_]
            ClassicalFibre K.eps.hom K.gamma.hom)).1 (ρ'.hom.toAlgHom a)) ∧
      Submodule.span (algebraOf ((Prestack.smoothPoints.algebra _).app _ u)).1.zeroHomology
        (Set.range fun l => homClass (ξ l)) = ⊤ ∧
      H ≫ PathForms.eval _ 0 = φ₀ ≫ resolutionProj (levelAlgebra k ε.hom γ.hom) ≫ κ ∧
      H ≫ PathForms.eval _ 1 = ψ ≫ ρ' ∧
      IsInvertibleEdge mw₁ ∧ IsStronglyInitial c ∧
      (Prestack.dgPoints.point (Prestack.fibreProduct s g)).app _ u.1 = c.1.1 ∧
      bR.edge = pointFibreProduct.edge c ∧
      homMk bd.toTruncated ≫
          homMk ((e₀.map (Prestack.dgPoints.point (Prestack.fibreProduct s g))).map
            (Prestack.Hom.points (Prestack.fibreProduct.snd s g))).toTruncated =
        homMk (V := (truncation 2).obj U.points) ew.toTruncated ≫ homMk mw₁.toTruncated ≫
          homMk bR.toTruncated := by
  have := animatedAlgebras.quasicategory k
  let Y := Prestack.fibreProduct s g
  let G := Prestack.Hom.points (Prestack.fibreProduct.snd s g)
  have := quasicategory_of_leftFibrations U.property
  have := quasicategory_of_leftFibrations Y.property
  obtain ⟨w₁, mw₁, lw, yd₁, ly, R, ρ, c, zd, e, ρ₀, eC, ξ, hmw₁, hsq, -, hlyA, hc, hcz, hzA, heA,
      hρ₀, h₂, h₃, h₄, bR, hbR, heq⟩ :=
    exists_koszulChartInputs Φ hΦ₀ hΦ₁ hΦ K σ ε γ hσ fA fB fC hε hγ hfσ ex hex ev hev ew hew
      mx hmx mv hmv mw hmw hyA hy
  obtain ⟨bL, hbL⟩ := TwoCells.exists_homMk_eq (E := U.points)
    (homMk (V := (truncation 2).obj U.points) bR.toTruncated ≫
      homMk ((e.map (Prestack.dgPoints.point Y)).map G).toTruncated)
  let _ := K.sigma.hom.toRingHom.toAlgebra
  obtain ⟨D, hD⟩ := K.retraction.dual
  have hq : resolutionMap (levelMap hε hγ) ≫
      resolutionProj (levelAlgebra k K.eps.hom K.gamma.hom) =
        resolutionProj (levelAlgebra k ε.hom γ.hom) ≫ κ ≫
          chartLevelMap K.gamma.hom K.retraction.ker_eps := by
    rw [hκ]
    exact resolutionMap_proj _
  obtain ⟨e₀, ψ, H, he₀, hbe₀, hH₀, hH₁⟩ := exists_chartEdge_path (Y := Y) (G := G) K.gamma.hom hT
    K.retraction.ker_eps (D := fun i => (D i).toLinearMap.toAddMonoidHom)
    (fun i p q => (D i).leibniz p q) hD hbd (c := mw) (b₀ := b) (l := lw) (bR := bR) (bL := bL)
    a₁ ly e ha₁ hlyA hzA heA h₁ (heq.trans (congrArg (_ ≫ ·) hbL.symm))
    ((TwoCells.nonempty_compStruct_iff _ _ _).2 hbL.symm) hq hρ₀
  have hbd₀ : homMk bd.toTruncated ≫
      homMk ((e₀.map (Prestack.dgPoints.point Y)).map G).toTruncated =
        homMk (V := (truncation 2).obj U.points) ew.toTruncated ≫ homMk mw₁.toTruncated ≫
          homMk bR.toTruncated := by
    rw [hbe₀, ← Category.assoc, hsq, Category.assoc]
  -- the edge to the chart is smooth
  obtain ⟨r, hrs, hr⟩ := exists_isSmooth_comp_invertible ew hews mw₁ hmw₁
  have hzs : Prestack.IsSmoothPoint Y ((Prestack.dgPoints.point Y).app _ zd) := hcz.symm ▸
    Prestack.isSmoothPoint_chartPoint G
      (Prestack.Hom.points_proj (Prestack.fibreProduct.snd s g))
      (Prestack.IsSmoothPoint.of_isSmooth_edge hT hws r hrs) hc
  obtain ⟨c₀, hc₀, hc₀x, hc₀e⟩ := underObjects.exists_isStronglyInitial_pointFibreProduct hbd
  have hsm : animatedAlgebras.IsSmooth
      (Y.proj.app _ ((Prestack.dgPoints.point Y).app _ e₀.edge)) := by
    refine Prestack.isSmooth_chartEdge G hT
      (Prestack.Hom.points_proj (Prestack.fibreProduct.snd s g)) r hrs hc₀ hc
      ((e₀.map (Prestack.dgPoints.point Y)).ofEq hc₀x.symm hcz) ?_
    have key : ∀ {p p' q q' : Y.points _⦋0⦌} (hp : p = p') (hq : q = q')
        (u₀ : Edge w (G.app _ p')) (u₀' : Edge w (G.app _ p)) (u₁ : Edge w₁ (G.app _ q'))
        (u₁' : Edge w₁ (G.app _ q)) (l : Edge p q),
        u₀.edge = u₀'.edge → u₁.edge = u₁'.edge →
        homMk (V := (truncation 2).obj U.points) u₀'.toTruncated ≫
            homMk (l.map G).toTruncated = homMk r.toTruncated ≫ homMk u₁'.toTruncated →
        homMk (V := (truncation 2).obj U.points) u₀.toTruncated ≫
            homMk ((l.ofEq hp hq).map G).toTruncated =
          homMk r.toTruncated ≫ homMk u₁.toTruncated := by
      rintro p p' q q' rfl rfl u₀ u₀' u₁ u₁' l h₀ h₁ h
      rwa [Edge.ext h₀, Edge.ext h₁]
    refine key hc₀x.symm hcz _ bd _ bR (e₀.map (Prestack.dgPoints.point Y)) hc₀e hbR.symm ?_
    rw [hbd₀, hr, Category.assoc]
  let us : (Prestack.smoothPoints Y : SSet.{u + 1}) _⦋0⦌ :=
    ⟨zd, Prestack.mem_smoothPoints_of_isSmoothPoint hzs⟩
  have hR : R = algebraOf ((Prestack.smoothPoints.algebra Y).app _ us) :=
    (congrArg algebraOf hzA).symm
  subst hR
  exact ⟨us, e₀, ψ, ρ₀, eC, ξ, H, w₁, mw₁, c, bR, he₀,
    (Prestack.isFlatMap_and_smooth_of_edge e₀ he₀.symm hsm).1, h₂, h₃, h₄, hH₀, hH₁, hmw₁, hc, hcz, hbR,
    hbd₀⟩

end DerivedGeometry.SupportConditions
