import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.Proofs.ChartQuasiSmooth
import Canon.Lemmas.InfinityCat.UniversalArrowEnds

/-!
# Fibre products of two maps of affine smooth schemes

Let two maps of prestacks `φ ψ : Z ⟶ Z'`, whose points have strongly initial ones over smooth
discrete algebras `R` and `R'`, induce `f g : R' ⟶ R`.  The fibre product of `φ` and `ψ` has a
strongly initial point, whose algebra is quasi-smooth.  For `f` and `g` the maps of a section of a
vector bundle and of the zero section this is the zero locus of the section.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, 2.1.

## Main results

* `DerivedGeometry.Prestack.exists_isStronglyInitial_fibreProduct_smooth`: the point.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat CommDGAlgCat MonoidalCategory
open CartesianMonoidalCategory

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k]

open SupportConditions

/-- **The fibre product of two maps of smooth affine schemes** has a strongly initial point,
whose algebra is quasi-smooth with `H₀` of finite type. -/
theorem exists_isStronglyInitial_fibreProduct_smooth {Z Z' : Prestack k} (φ ψ : Z ⟶ Z')
    {R R' : CommAlgCat.{u} k} [Algebra.Smooth k R] [Algebra.Smooth k R'] (f g : R' ⟶ R)
    {z : Z.points _⦋0⦌} {v : Z'.points _⦋0⦌} (hz : IsStronglyInitial z) (hv : IsStronglyInitial v)
    (af : Edge v ((Hom.points φ).app _ z)) (haf : Z'.proj.app _ af.edge = (discreteEdge f).edge)
    (ag : Edge v ((Hom.points ψ).app _ z)) (hag : Z'.proj.app _ ag.edge = (discreteEdge g).edge) :
    ∃ (w : (fibreProduct φ ψ).points _⦋0⦌) (A : (semifreeAlgebras k).Obj),
      IsStronglyInitial w ∧ Algebra.FiniteType k A.1.zeroHomology ∧
      DG.IsQuasiSmoothAlgebra A ∧
      (fibreProduct φ ψ).proj.app _ w = (toAnimated k).app _ (algebraVertex A) := by
  have := quasicategory_dgAlgebra k
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Z.property
  have := quasicategory_of_leftFibrations Z'.property
  have := quasicategory_of_leftFibrations (fibreProduct φ ψ).property
  have hvR : Z'.proj.app _ v = discreteVertex R' := by
    rw [← af.src_eq, δ_naturality_apply, haf]
    exact (discreteEdge f).src_eq
  have hzR : Z.proj.app _ z = discreteVertex R := by
    rw [← Hom.points_proj φ]
    show Z'.proj.app _ ((Hom.points φ).app _ z) = _
    rw [← af.tgt_eq, δ_naturality_apply, haf]
    exact (discreteEdge f).tgt_eq
  obtain ⟨Φ, hΦ₀, hΦ₁, hΦ⟩ := exists_discreteComparison k
  obtain ⟨v', lv, hlv, hlv'⟩ := exists_comparisonEdge Φ hΦ₀ hΦ Z' hvR
  obtain ⟨z', lz, hlz, hlz'⟩ := exists_comparisonEdge Φ hΦ₀ hΦ Z hzR
  have hv' : IsStronglyInitial v' := hv.of_invStruct hlv'.nonempty_invStruct.some
  have hz' : IsStronglyInitial z' := hz.of_invStruct hlz'.nonempty_invStruct.some
  have hover : ∀ (η : Z ⟶ Z'), Z'.proj.app _ (lz.map (Hom.points η)).edge = SSet.yonedaEquiv
      (lift (SSet.const (nerveEquiv.symm (ULiftHom.objUp R))) (𝟙 Δ[1]) ≫ Φ) := fun η =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.points_proj η) (op ⦋1⦌)) lz.edge).trans hlz
  obtain ⟨-, e₀, he₀, -⟩ :=
    exists_modelEdge Φ hΦ₀ hΦ₁ f Z' af haf lv hlv (lz.map (Hom.points φ)) (hover φ)
  obtain ⟨-, c, hc, -⟩ :=
    exists_modelEdge Φ hΦ₀ hΦ₁ g Z' ag hag lv hlv (lz.map (Hom.points ψ)) (hover ψ)
  -- the first map as cells and a quasi-isomorphism
  let MB : (semifreeAlgebras k).Obj := ⟨algebraModel k R', isSemifree_semifreeResolution _⟩
  let MA : (semifreeAlgebras k).Obj := ⟨algebraModel k R, isSemifree_semifreeResolution _⟩
  obtain ⟨E, qa, hqa, -, hbij, -⟩ :=
    CellExtension.exists_semifree_factorization (B := MB) (C := MA) (algebraModelMap f.hom)
  let γ : MB.1 ⟶ MA.1 := algebraModelMap g.hom
  let S : ULiftHom.{u + 1} (SemifreeAlgebraMaps k) := ULiftHom.objUp E.semifreeTotal
  let P : ULiftHom.{u + 1} (SemifreeAlgebraMaps k) := ULiftHom.objUp
    (⟨(E.push γ).total, CellExtension.isSemifree_total _ MA.2⟩ : SemifreeAlgebraMaps k)
  let ι : (modelFunctor k).obj (ofAlgebra k R') ⟶ S := modelHom E.incl
  let q : S ⟶ (modelFunctor k).obj (ofAlgebra k R) := modelHom qa
  let σ : S ⟶ P := modelHom (E.pushHom γ)
  let j : (modelFunctor k).obj (ofAlgebra k R) ⟶ P := modelHom (E.push γ).incl
  obtain ⟨d₂, h₁₀, h₀₁, hu⟩ := exists_pushoutSquare_modelPoints (isEquivalence_toAnimated k)
    (ι := ι.down) (γ := ((modelFunctor k).map (ofAlgebraMap g.hom)).down) (σ := σ.down)
    (j := j.down) (E.isPushout_pushHom γ) fun T =>
      E.fibration_mapsPrecomp_incl (eq_zero_of_isSemifree_of_neg MB.2) T.1
  -- the arrow over the cells
  have hq := isInvertibleEdge_modelPoints q hbij
  obtain ⟨l, hl, hlq⟩ := SSet.leftFibrations.exists_edge_to_of_invertible Z.property z'
    ((modelPoints k).app (op ⦋1⦌) (ComposableArrows.mk₁ q))
    ((δ_app_nerve (t := ComposableArrows.mk₀ ((modelFunctor k).obj (ofAlgebra k R)))
      (ComposableArrows.ext₀ rfl)).trans
      ((congrArg (fun ψ : Z.points ⟶ animatedAlgebras k => ψ.app _ z')
        (Hom.points_proj φ)).symm.trans he₀.tgt).symm) hq
  let a : Edge (Z.points.δ 1 l) z' := Edge.mk l rfl hl
  obtain ⟨ES, tS⟩ := SSet.leftFibrations.exists_overComposite_right Z'.property (f := ι) hq
    (fg := (modelFunctor k).map (ofAlgebraMap f.hom))
    (ULift.ext _ _ (InducedCategory.hom_ext hqa))
    (show IsOverArrow (modelPoints k) Z'.proj q (a.map (Hom.points φ)) from
      (congrArg (fun ψ : Z.points ⟶ animatedAlgebras k => ψ.app (op ⦋1⦌) l)
        (Hom.points_proj φ)).trans hlq) he₀
  have hxS : IsStronglyInitial (Z.points.δ 1 l) := by
    obtain ⟨I⟩ := ((InfinityCat.isInvertibleEdge_iff_edge a).2
      (SSet.leftFibrations.isInvertibleEdge_of_map Z.property (hlq.symm ▸ hq))).nonempty_invStruct
    exact hz'.of_invStruct I.invStructInv
  -- the point over the pushout
  obtain ⟨w, bR, d, hw, -, hd, tz, -⟩ := pathFibreProduct.exists_universal_point
    (f := φ.hom) (g := ψ.hom) Z.property Z.property Z'.property d₂ h₁₀ h₀₁ hu tS.first
    (isUniversalArrow_of_isStronglyInitial_ends hv' hxS ES)
    ((congrArg (fun ψ : Z.points ⟶ animatedAlgebras k => ψ.app _ z')
      (Hom.points_proj ψ)).symm.trans hc.tgt) hc
  obtain ⟨tz, -⟩ := tz
  have hwi : IsStronglyInitial w := isStronglyInitial_of_isStronglyInitial_ofEdge hz'
    (pathFibreProduct.isStronglyInitial_ofEdge_snd φ.hom ψ.hom Z.property Z.property Z'.property
      tz (underObjects.isStronglyInitial_of_isUniversalArrow hd))
  obtain ⟨hft, hqs⟩ := E.finiteType_isQuasiSmoothAlgebra_push γ MB.2 MA.2
    (isHomologyBijective_algebraModel R')
    (hbij.trans (isHomologyBijective_algebraModel R))
    (isHomologyBijective_algebraModel R)
  exact ⟨w, P.objDown, hwi, hft, hqs,
    hw.trans (congrArg ((toAnimated k).app (op ⦋0⦌)) (semifreeDiagram_app_mk₀ P)).symm⟩

end DerivedGeometry.Prestack

end
