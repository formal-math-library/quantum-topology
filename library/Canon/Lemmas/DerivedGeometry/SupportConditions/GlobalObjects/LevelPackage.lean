import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.InitialLevels
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.LevelAtlasDescent
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.LevelEdgesFlat
import Canon.Lemmas.InfinityCat.EquivalenceTransformationComposite
import Canon.Lemmas.InfinityCat.Monadicity.UniversalArrowInvertible

/-!
# The level package of a product of charts

The levels of the initial point over the point of `U`, moved to dg points by a quasi-inverse of
the projection, map to the level points by a transformation of dg points whose algebras are flat
out of the one-point set and have the same homology in degree zero at every level.  Sheaves
descend along the levels once the first is an atlas.

## Main results

* `DerivedGeometry.SupportConditions.ProductLevels.exists_levelPackage`: the data.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.MapEdge (component)
open InfinityCat.MarkedPair (Descends baseAt)
open SSet.Truncated.HomotopyCategory (homMk)
open DerivedGeometry.tuplePower (SmallIndex singleton onePoint IsLevelDiagram)
open DerivedGeometry.Prestack (dgPoints IsSmoothPoint)

noncomputable section

namespace DerivedGeometry.SupportConditions

variable {k : Type u} [Field k] [CharZero k] {X V U : Prestack k} [Quasicategory X.points]
  [Quasicategory V.points] [Quasicategory U.points] {f : V ⟶ X} {s : X ⟶ V} {g : U ⟶ V}
  {h : X.points ⊗ Δ[1] ⟶ X.points} {h₀ : ι₀ ≫ h = Prestack.Hom.points (s ≫ f)}
  {h₁ : ι₁ ≫ h = 𝟙 X.points} {m : ℕ} {K : Fin m → Prestack.KoszulChart f s g}
  {Φ' : nerve (ULiftHom.{u + 1} (CommAlgCat.{u} k)) ⊗ Δ[1] ⟶ animatedAlgebras k}
  {D : Prestack.ProductDatum h₀ h₁ K}

omit [CharZero k] in
/-- A class that an isomorphism precedes stays bijective on rings. -/
theorem bijective_map_comp_of_isIso {C : Type*} [Category C] (π : C ⥤ CommAlgCat.{u} k)
    {a b c : C} {φ : a ⟶ b} (hφ : IsIso φ) {ψ : b ⟶ c} {χ : a ⟶ c} (h : χ = φ ≫ ψ)
    (hψ : Function.Bijective (π.map ψ).hom) : Function.Bijective (π.map χ).hom := by
  rw [h, π.map_comp]
  exact hψ.comp (ConcreteCategory.bijective_of_isIso (π.map φ))

/-- An inverse cancels in the middle of a composite. -/
theorem comp_eq_comp_of_inverse {C : Type*} [Category C] {a b c d : C} {p : a ⟶ c} {q : c ⟶ d}
    {e : a ⟶ b} {i : b ⟶ c} {j : c ⟶ b} {r : b ⟶ d} (hp : p = e ≫ i) (hq : q = j ≫ r)
    (h : i ≫ j = 𝟙 b) : p ≫ q = e ≫ r := by
  rw [hp, hq, Category.assoc, reassoc_of% h]

set_option maxHeartbeats 400000 in
-- the statement lists all the data of the package
/-- **The level package exists.** -/
theorem ProductLevels.exists_levelPackage (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hpush : InfinityCat.HasColimitsOfShape
      (Limits.pushout intervalZero.{u + 1} intervalZero.{u + 1}) (animatedAlgebras k))
    (hflat : ∀ (R S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1),
      CommDGAlgCat.IsFaithfullyFlatMap φ →
      ∀ (X : nerve (AsSmall.{u + 1} AugmentedSimplexCategory) ⟶ DGAlgebra k),
        IsAugmentedCechConerve (algebraEdge φ) X →
        X.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj WithInitial.star)) = algebraVertex R →
          InfinityCat.IsEquivalence (coCartesianSectionsRestrict (moduleFamilyProj k)
            (X ▷ NFin.{u + 1}) (nerveMap levelInclusion)))
    (hΦ'₁ : ι₁ ≫ Φ' = nerveMap (ULiftHom.down ⋙ discreteModelFunctor k) ≫ modelPoints k)
    (hΦ' : IsInvertibleTransformation Φ') (P : ProductLevels Φ' D) :
    ∃
      (Lv : nerve SmallIndex.{u} ⟶ (dgPoints (Prestack.fibreProduct s g) : SSet.{u + 1}))
      (_ : Prestack.IsSmoothAtlas (Prestack.fibreProduct s g) (fun _ : PUnit.{u + 2} ↦
          (dgPoints.point (Prestack.fibreProduct s g)).app _
            (Lv.app (op ⦋0⦌) (nerveEquiv.symm singleton))) →
        Descends (moduleFamilyProj k)
          (baseAt (dgPoints.algebra (Prestack.fibreProduct s g) ▷ NFin.{u + 1})
            (NFin.pt.{u + 1} 1)) Lv)
      (_ : ∀ j : SmallIndex.{u}, IsSmoothPoint (Prestack.fibreProduct s g)
        ((dgPoints.point (Prestack.fibreProduct s g)).app _
          (Lv.app (op ⦋0⦌) (nerveEquiv.symm j))))
      (H : nerve SmallIndex.{u} ⊗ Δ[1] ⟶ DGAlgebra k)
      (_ : ι₀ ≫ H = Lv ≫ dgPoints.algebra (Prestack.fibreProduct s g))
      (_ : ι₁ ≫ H = CoherentNerve.nerveToCoherent
        ((levelDiagram P.eps P.gamma ⋙ semifreeResolutionMaps k) ⋙ algebraConstantForms k))
      (_ : ∀ {a b : SmallIndex.{u}} (θ : a ⟶ b), a = singleton → ∀ (i : Fin 2)
        {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (φ : R.1 ⟶ S.1),
        (algebraEdge φ).edge =
          (lift (𝟙 (nerve SmallIndex.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
            H).app (op ⦋1⦌) (ComposableArrows.mk₁ θ) → CommDGAlgCat.IsFlatMap φ)
      (_ : ∀ (j : (nerve SmallIndex.{u}) _⦋0⦌)
        {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
        (φ : R.1 ⟶ S.1), (algebraEdge φ).edge =
          SSet.yonedaEquiv (lift (SSet.const j) (𝟙 Δ[1]) ≫ H) →
            Function.Bijective (CommDGAlgCat.zeroHomologyMap φ))
      (R₀ : {R : CommDGAlgCat.{u} k // IsSemifree R})
      (φ₀ : R₀.1 ⟶ semifreeResolution ((levelDiagram P.eps P.gamma).obj singleton))
      (_ : SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm singleton)) (𝟙 Δ[1]) ≫ H) =
        (algebraEdge (S := ⟨_, isSemifree_semifreeResolution _⟩) φ₀).edge)
      (jW : Edge D.w (P.lU.pts.app (op ⦋0⦌) onePoint))
      (_ : U.proj.app _ jW.edge = (discreteEdge P.lU.iso.inv).edge)
      (b : Edge (P.lU.modelPts.app (op ⦋0⦌) onePoint)
        ((Prestack.Hom.points (Prestack.fibreProduct.snd s g)).app _
        ((dgPoints.point (Prestack.fibreProduct s g)).app _
          (P.y.app (op ⦋0⦌) (nerveEquiv.symm singleton)))))
      (_ : IsLevelSquarePoint P.gamma P.section_eps s g singleton
        (x := P.lX.modelPts.app (op ⦋0⦌) onePoint) (P.lV.modelPts.app (op ⦋0⦌) onePoint)
        ((dgPoints.point (Prestack.fibreProduct s g)).app _
          (P.y.app (op ⦋0⦌) (nerveEquiv.symm singleton))) b)
      (bd : Edge D.w ((Prestack.Hom.points (Prestack.fibreProduct.snd s g)).app _
        ((dgPoints.point (Prestack.fibreProduct s g)).app _
          (Lv.app (op ⦋0⦌) (nerveEquiv.symm singleton)))))
      (_ : IsStronglyInitial
        (underObjects.ofEdge (G := Prestack.Hom.points (Prestack.fibreProduct.snd s g)) bd))
      (a₁ : Edge (Lv.app (op ⦋0⦌) (nerveEquiv.symm singleton))
        (P.y.app (op ⦋0⦌) (nerveEquiv.symm singleton)))
      (_ : (dgPoints.algebra _).app _ a₁.edge =
        (algebraEdge (S := ⟨_, isSemifree_semifreeResolution _⟩) φ₀).edge),
      homMk bd.toTruncated ≫
        homMk ((a₁.map (dgPoints.point (Prestack.fibreProduct s g))).map
          (Prestack.Hom.points (Prestack.fibreProduct.snd s g))).toTruncated =
      homMk (V := (truncation 2).obj U.points) jW.toTruncated ≫
        homMk P.lU.modelEdge.toTruncated ≫ homMk b.toTruncated := by
  let Y := Prestack.fibreProduct s g
  have := animatedAlgebras.quasicategory k
  have := quasicategory_dgAlgebra k
  have := Prestack.quasicategory_dgPoints Y
  have : Quasicategory Y.points := quasicategory_of_leftFibrations Y.property
  obtain ⟨LY, e, j, b, hini, hz, htuple, hdesc, hj, hb, H, u₀, u₁, he, hbij⟩ :=
    P.exists_initialLevels hpush hΦ'₁ hΦ'
  have hF : InfinityCat.IsEquivalence (dgPoints.point Y) :=
    Prestack.isEquivalence_dgPoints_fst hT Y
  obtain ⟨-, -, G, hG₁, hG₀⟩ := id hF
  obtain ⟨ε, ε₀, ε₁, hε⟩ := id hG₀
  let θ := LY ▷ Δ[1] ≫ ε
  have θ₀ : ι₀ ≫ θ = (LY ≫ G) ≫ dgPoints.point Y := by
    rw [ι₀_comp_assoc, ε₀, Category.assoc]
  have θ₁ : ι₁ ≫ θ = LY := by rw [ι₁_comp_assoc, ε₁, Category.comp_id]
  have hθ : IsInvertibleTransformation θ := isInvertibleTransformation_whiskerRight LY hε
  have hθi : ∀ z, IsIso (homMk (component θ θ₀ θ₁ z).toTruncated) := fun z =>
    (MapEdge.isInvertibleTransformation_iff_at θ θ₀ θ₁ z).1 (hθ z)
  obtain ⟨J, j₀, j₁, hJ⟩ := hF.exists_lift_transformation_comp θ θ₀ θ₁ H u₀ u₁
  let Lv := LY ≫ G
  let A := J ≫ dgPoints.algebra Y
  have A₀ : ι₀ ≫ A = Lv ≫ dgPoints.algebra Y := by rw [← Category.assoc, j₀]
  have A₁ : ι₁ ≫ A = CoherentNerve.nerveToCoherent
      ((levelDiagram P.eps P.gamma ⋙ semifreeResolutionMaps k) ⋙ algebraConstantForms k) := by
    rw [← Category.assoc, j₁, P.y_algebra]
  have heq : AreNaturallyEquivalent LY (Lv ≫ dgPoints.point Y) :=
    AreNaturallyEquivalent.symm ⟨θ, θ₀, θ₁, hθ⟩
  -- bijectivity in degree zero
  have hrings : ∀ T : SmallIndex.{u}, Function.Bijective
      ((indexFunctor (Y.proj ≫ animatedAlgebras.piZero k)).map
        (homMk ((component J j₀ j₁ (nerveEquiv.symm T)).map
          (dgPoints.point Y)).toTruncated)).hom := fun T => by
    exact bijective_map_comp_of_isIso _ (hθi _) (hJ _) (hbij T)
  have hzero : ∀ (l : (nerve SmallIndex.{u}) _⦋0⦌)
      {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (φ : R.1 ⟶ S.1), (algebraEdge φ).edge =
        SSet.yonedaEquiv (lift (SSet.const l) (𝟙 Δ[1]) ≫ A) →
          Function.Bijective (CommDGAlgCat.zeroHomologyMap φ) := fun l {R S} φ hφ =>
    bijective_zeroHomologyMap_component_of_levels J j₀ j₁ hrings l φ hφ
  -- smoothness
  have hsmooth : ∀ T : SmallIndex.{u}, IsSmoothPoint Y
      ((dgPoints.point Y).app _ (Lv.app (op ⦋0⦌) (nerveEquiv.symm T))) := fun T => by
    obtain ⟨c, hc, hcL, -⟩ := htuple T
    have := (AsSmall.down.obj T).2
    obtain ⟨I⟩ := ((isInvertibleEdge_iff_edge (component θ θ₀ θ₁ (nerveEquiv.symm T))).2
      ((isInvertibleEdge_iff_edge (Edge.mk' _)).1 (hθ _))).nonempty_invStruct
    refine IsSmoothPoint.of_isSmooth_edge hT (hcL ▸ Prestack.isSmoothPoint_levels hz _ c hc)
      I.inv (animatedAlgebras.isSmooth_of_isInvertibleEdge _
        ((show InfinityCat.IsInvertibleEdge I.inv from
          ⟨_, _, ⟨I.invHomId⟩, ⟨I.homInvId⟩⟩).map Y.proj) :)
  -- the one-point set
  let sn := Prestack.Hom.points (Prestack.fibreProduct.snd s g)
  have hI : InfinityCat.IsInvertibleEdge (component θ θ₀ θ₁ onePoint) :=
    (isInvertibleEdge_iff_edge _).2 ((isInvertibleEdge_iff_edge (Edge.mk' _)).1 (hθ _))
  obtain ⟨I⟩ := hI.nonempty_invStruct
  obtain ⟨bd, hbd⟩ := TwoCells.exists_homMk_eq
    (homMk e.toTruncated ≫ homMk (I.inv.map sn).toTruncated)
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff e (I.inv.map sn) bd).2 hbd.symm
  have hbdi : IsStronglyInitial (underObjects.ofEdge (G := sn) bd) :=
    underObjects.isStronglyInitial_of_isUniversalArrow
      ((underObjects.isUniversalArrow_of_isStronglyInitial hini).of_isInvertibleEdge I.inv
        ⟨_, _, ⟨I.invHomId⟩, ⟨I.homInvId⟩⟩ t)
  have hinv : homMk (I.inv.map sn).toTruncated ≫
      homMk ((component θ θ₀ θ₁ onePoint).map sn).toTruncated = 𝟙 _ :=
    ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨(I.invHomId.map sn).ofEq rfl rfl
      (congrArg Edge.edge (Edge.map_id _ sn))⟩).trans
      (SSet.Truncated.HomotopyCategory.homMk_id _)
  have hJ₁ : homMk (((component J j₀ j₁ onePoint).map (dgPoints.point Y)).map sn).toTruncated =
      homMk ((component θ θ₀ θ₁ onePoint).map sn).toTruncated ≫
        homMk ((component H u₀ u₁ onePoint).map sn).toTruncated :=
    (congrArg (hoFunctor.map sn).toFunctor.map (hJ onePoint)).trans
      ((hoFunctor.map sn).toFunctor.map_comp _ _)
  have hcomm : homMk bd.toTruncated ≫
      homMk (((component J j₀ j₁ onePoint).map (dgPoints.point Y)).map sn).toTruncated =
      homMk j.toTruncated ≫ homMk P.lU.modelEdge.toTruncated ≫ homMk b.toTruncated := by
    exact (comp_eq_comp_of_inverse hbd hJ₁ hinv).trans he
  obtain ⟨R₀, hR₀⟩ : ∃ R₀, algebraVertex R₀ =
      (dgPoints.algebra Y).app _ (Lv.app (op ⦋0⦌) onePoint) :=
    ⟨algebraOf _, algebraVertex_algebraOf _⟩
  obtain ⟨φ₀, hφ₀⟩ := exists_algebraEdge_eq (S := ⟨semifreeResolution
      ((levelDiagram P.eps P.gamma).obj singleton), isSemifree_semifreeResolution _⟩)
    (((component J j₀ j₁ onePoint).map (dgPoints.algebra Y)).ofEq hR₀.symm (P.algebra_y singleton))
  exact ⟨Lv,
    fun hat => Prestack.descends_levels_of_isSmoothAtlas Y hT hflat LY
      (z := LY.app _ onePoint) hdesc hG₀ hG₁.symm hat,
    hsmooth, A, A₀, A₁,
    fun {_ _} θ ha i {R S} φ hφ => isFlatMap_levelEdges P.eps P.gamma hz htuple heq
      (fun θ => P.lV.flat_map D.smooth_v θ) (fun θ => P.lU.flat_map D.smooth_w θ)
      (fun θ => P.ker_eps θ) A A₀ A₁ θ ha i φ hφ,
    hzero, R₀, φ₀, (SSet.yonedaEquiv_comp _ _).trans hφ₀.symm, j, hj, b, hb, bd, hbdi,
    component J j₀ j₁ onePoint, hφ₀.symm, hcomm⟩

end DerivedGeometry.SupportConditions
