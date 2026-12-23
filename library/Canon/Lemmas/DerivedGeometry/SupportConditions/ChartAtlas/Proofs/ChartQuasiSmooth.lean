import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Lemmas.DerivedGeometry.Cells.PushExtension
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.SmoothPushout
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.Proofs.KoszulChartInputs
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.Proofs.ChartPoint
import Canon.Lemmas.InfinityCat.PathPointInitial
import Canon.Lemmas.InfinityCat.SquarePointUniversal

/-!
# The algebra of the point of a chart

Over the point of `U` of a Koszul chart the fibre product of the section and the map to `V` is
corepresented by a pushout of models of three smooth algebras, whose algebra is quasi-smooth.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, 2.1 and 9.2.

## Main results

* `DerivedGeometry.SupportConditions.exists_chart_quasiSmooth`: the point and its algebra.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat CommDGAlgCat MonoidalCategory
open CartesianMonoidalCategory
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace DerivedGeometry.SupportConditions

variable {k : Type u} [Field k] [CharZero k]

/-- **The point of a chart and its algebra.** Over the point of `U` of a Koszul chart the fibre
product has a strongly initial point, whose algebra is quasi-smooth with `H₀` of finite type. -/
theorem exists_chart_quasiSmooth {X U V : Prestack k} {p : V ⟶ X} {f : X ⟶ V} {g : U ⟶ V}
    (K : Prestack.KoszulChart p f g) :
    ∃ (c : (pointFibreProduct (Prestack.Hom.points (Prestack.fibreProduct.snd f g)) K.w :
        SSet.{u + 1}) _⦋0⦌) (R : (semifreeAlgebras k).Obj),
      IsStronglyInitial c ∧ Algebra.FiniteType k R.1.zeroHomology ∧
      DG.IsQuasiSmoothAlgebra R ∧
      (toAnimated k).app _ (algebraVertex R) = (Prestack.fibreProduct f g).proj.app _ c.1.1 := by
  have := quasicategory_dgAlgebra k
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations X.property
  have := quasicategory_of_leftFibrations U.property
  have := quasicategory_of_leftFibrations V.property
  have := quasicategory_of_leftFibrations (Prestack.fibreProduct f g).property
  have := K.smooth_A
  have := K.smooth_B
  have := K.smooth_C
  obtain ⟨Φ, hΦ₀, hΦ₁, hΦ⟩ := exists_discreteComparison k
  obtain ⟨v', lv, hlv, -⟩ := exists_comparisonEdge Φ hΦ₀ hΦ V K.v_proj
  obtain ⟨w', lw, hlw, hlw'⟩ := exists_comparisonEdge Φ hΦ₀ hΦ U K.w_proj
  obtain ⟨x₀, e₀, he₀, huniv⟩ := exists_koszulChartArrow Φ hΦ₀ hΦ₁ hΦ K lv hlv
  obtain ⟨-, c, hc, -⟩ := exists_modelEdge Φ hΦ₀ hΦ₁ K.gamma V K.c K.c_over lv hlv
    (lw.map (Prestack.Hom.points g))
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (Prestack.Hom.points_proj g) (op ⦋1⦌))
      lw.edge).trans hlw)
  -- the map of the section as cells and a quasi-isomorphism
  let MB : (semifreeAlgebras k).Obj := ⟨algebraModel k K.B, isSemifree_semifreeResolution _⟩
  let MA : (semifreeAlgebras k).Obj := ⟨algebraModel k K.A, isSemifree_semifreeResolution _⟩
  let MC : (semifreeAlgebras k).Obj := ⟨algebraModel k K.C, isSemifree_semifreeResolution _⟩
  obtain ⟨E, qa, hqa, -, hbij, -⟩ :=
    CellExtension.exists_semifree_factorization (B := MB) (C := MA) (algebraModelMap K.eps.hom)
  let φ : MB.1 ⟶ MC.1 := algebraModelMap K.gamma.hom
  let S : ULiftHom.{u + 1} (SemifreeAlgebraMaps k) := ULiftHom.objUp E.semifreeTotal
  let R : ULiftHom.{u + 1} (SemifreeAlgebraMaps k) := ULiftHom.objUp
    (⟨(E.push φ).total, CellExtension.isSemifree_total _ MC.2⟩ : SemifreeAlgebraMaps k)
  let ι : (modelFunctor k).obj (ofAlgebra k K.B) ⟶ S := modelHom E.incl
  let q : S ⟶ (modelFunctor k).obj (ofAlgebra k K.A) := modelHom qa
  let σ : S ⟶ R := modelHom (E.pushHom φ)
  let j : (modelFunctor k).obj (ofAlgebra k K.C) ⟶ R := modelHom (E.push φ).incl
  obtain ⟨d₂, h₁₀, h₀₁, hu⟩ := exists_pushoutSquare_modelPoints (isEquivalence_toAnimated k)
    (ι := ι.down) (γ := ((modelFunctor k).map (ofAlgebraMap K.gamma.hom)).down) (σ := σ.down)
    (j := j.down) (E.isPushout_pushHom φ) fun T =>
      E.fibration_mapsPrecomp_incl (eq_zero_of_isSemifree_of_neg MB.2) T.1
  -- the universal arrow over the cells
  have hq := isInvertibleEdge_modelPoints q hbij
  obtain ⟨l, hl, hlq⟩ := SSet.leftFibrations.exists_edge_to_of_invertible X.property x₀
    ((modelPoints k).app (op ⦋1⦌) (ComposableArrows.mk₁ q))
    ((δ_app_nerve (t := ComposableArrows.mk₀ ((modelFunctor k).obj (ofAlgebra k K.A)))
      (ComposableArrows.ext₀ rfl)).trans
      ((congrArg (fun ψ : X.points ⟶ animatedAlgebras k => ψ.app _ x₀)
        (Prestack.Hom.points_proj f)).symm.trans he₀.tgt).symm) hq
  let a : Edge (X.points.δ 1 l) x₀ := Edge.mk l rfl hl
  have ha : IsOverArrow (modelPoints k) V.proj q (a.map (Prestack.Hom.points f)) :=
    (congrArg (fun ψ : X.points ⟶ animatedAlgebras k => ψ.app (op ⦋1⦌) l)
      (Prestack.Hom.points_proj f)).trans hlq
  obtain ⟨ES, tS⟩ := SSet.leftFibrations.exists_overComposite_right V.property (f := ι) hq
    (fg := (modelFunctor k).map (ofAlgebraMap K.eps.hom))
    (ULift.ext _ _ (InducedCategory.hom_ext hqa)) ha he₀
  have hES : IsUniversalArrow (Prestack.Hom.points f) ES := by
    have hinv : X.points.IsInvertibleEdge a.edge :=
      SSet.leftFibrations.isInvertibleEdge_of_map X.property (hlq.symm ▸ hq)
    obtain ⟨I₀⟩ := hinv
    let I : a.InvStruct := I₀.ofEq rfl
    obtain ⟨t, -⟩ := id tS
    have h₁ := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨t⟩
    have h₂ := (TwoCells.nonempty_compStruct_iff _ _ _).1
      ⟨I.homInvId.map (Prestack.Hom.points f)⟩
    rw [Edge.map_id] at h₂
    replace h₂ := h₂.trans (Truncated.HomotopyCategory.homMk_id _)
    have : IsIso (homMk (V := (truncation 2).obj X.points) I.inv.toTruncated) :=
      ⟨homMk a.toTruncated,
        ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨I.invHomId⟩).trans
          (Truncated.HomotopyCategory.homMk_id _),
        ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨I.homInvId⟩).trans
          (Truncated.HomotopyCategory.homMk_id _)⟩
    refine huniv.of_homMk_eq I.inv ?_
    rw [← h₁, Category.assoc, h₂, Category.comp_id]
  -- the point over the pushout
  obtain ⟨z, bR, d, hz, -, hd, tz, -⟩ := pathFibreProduct.exists_universal_point
    (f := f.hom) (g := g.hom) X.property U.property V.property d₂ h₁₀ h₀₁ hu tS.first hES
    ((congrArg (fun ψ : U.points ⟶ animatedAlgebras k => ψ.app _ w')
      (Prestack.Hom.points_proj g)).symm.trans hc.tgt) hc
  obtain ⟨tz, -⟩ := tz
  have hb : IsUniversalArrow (Prestack.Hom.points (Prestack.fibreProduct.snd f g)) bR :=
    underObjects.isUniversalArrow_of_isStronglyInitial
      (pathFibreProduct.isStronglyInitial_ofEdge_snd f.hom g.hom X.property U.property V.property
        tz (underObjects.isStronglyInitial_of_isUniversalArrow hd))
  -- moved to the point of the chart
  have := (isInvertibleEdge_iff_isIso_homMk lw).1
    ((InfinityCat.isInvertibleEdge_iff_edge _).1 hlw')
  obtain ⟨b, hb'⟩ := TwoCells.exists_homMk_eq
    (homMk (V := (truncation 2).obj U.points) lw.toTruncated ≫ homMk bR.toTruncated)
  obtain ⟨c', hc', hcz, -⟩ := underObjects.exists_isStronglyInitial_pointFibreProduct
    (underObjects.isStronglyInitial_of_isUniversalArrow (hb.precomp_of_isIso lw hb'.symm))
  obtain ⟨hft, hqs⟩ := E.finiteType_isQuasiSmoothAlgebra_push φ MB.2 MC.2
    (isHomologyBijective_algebraModel K.B)
    (hbij.trans (isHomologyBijective_algebraModel K.A))
    (isHomologyBijective_algebraModel K.C)
  refine ⟨c', R.objDown, hc', hft, hqs, ?_⟩
  rw [hcz]
  exact (congrArg ((toAnimated k).app (op ⦋0⦌)) (semifreeDiagram_app_mk₀ R)).trans hz.symm

end DerivedGeometry.SupportConditions

end
