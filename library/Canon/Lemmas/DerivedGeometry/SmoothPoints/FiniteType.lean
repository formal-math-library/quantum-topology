import Canon.DerivedGeometry.LocallyAlmostFiniteType
import Canon.Lemmas.CobordismProgram.WeakEquivalenceClasses
import Canon.Lemmas.DerivedGeometry.AffineOpenPoints
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.PointRing
import Canon.Lemmas.DerivedGeometry.ReducedPoints.DiscreteColimit
import Canon.Lemmas.DerivedGeometry.SliceTriangle
import Canon.Lemmas.DerivedGeometry.SmoothPoints.CommonRefinement
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.DiscretePoints
import Canon.Lemmas.HigherCat.DiscretePullback

/-!
# Smooth points of laft prestacks are of finite type

Let `y` be a smooth point of a prestack that preserves filtered colimits of `0`-truncated
algebras. The point over `π₀` of its algebra comes from a point `s` over a subalgebra of finite
type, as the components over the cocone of these subalgebras are those over the diagram. So it
factors through the fibre product of `y` and `s`, which is smooth over `s`: the algebra of `y` has
`π₀` a quotient of a smooth algebra over one of finite type.

## Main results

* `DerivedGeometry.exists_edge_of_surjective_mapπ₀`: points at the apex come from the diagram.
* `DerivedGeometry.Prestack.finiteType_pointRing_of_isSmoothPoint`: `π₀` is of finite type.
* `DerivedGeometry.Prestack.finiteType_zeroHomology_smoothPoints`: so is `H₀` of a smooth chart.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open InfinityCat (altSlice IsStronglyInitial)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The simplices of the cylinder on a nerve as chains in the product with the interval. -/
private def cylinderChain {K : SSet.{u + 1}} {J : Type (u + 1)} [Category.{u} J]
    (g : K ⟶ (nerve J : SSet.{u + 1})) :
    K ⊗ Δ[1] ⟶ (nerve (Fin 2 × J) : SSet.{u + 1}) where
  app n := ↾fun σt ↦
    (SimplexCategory.toCat.map (stdSimplex.objEquiv σt.2)).toFunctor.prod'
      (g.app n σt.1 : ComposableArrows J n.unop.len)
  naturality n m φ := ConcreteCategory.hom_ext _ _ fun σt ↦ by
    exact congrArg (fun χ : ComposableArrows J m.unop.len =>
      (SimplexCategory.toCat.map (stdSimplex.objEquiv
        (((Δ[1] : SSet.{u + 1}).map φ) σt.2))).toFunctor.prod' χ)
      (NatTrans.naturality_apply g φ σt.1)

omit [Algebra ℚ k] in
/-- An algebra that is the image of a map out of an algebra smooth over one of finite type is of
finite type. -/
private theorem finiteType_of_smooth_of_retraction {R S B B' : CommAlgCat.{u} k}
    (e : R ≅ S) (hR : Algebra.FiniteType k R) (γ : S ⟶ B) (hγ : γ.hom.toRingHom.Smooth)
    (η : B' ⟶ B) (σ : B ⟶ B') (h : η ≫ σ = 𝟙 B') : Algebra.FiniteType k B' := by
  have hS : Algebra.FiniteType k S := hR.equiv (CommAlgCat.algEquivOfIso e)
  have hft : γ.hom.toRingHom.FiniteType :=
    RingHom.FiniteType.of_finitePresentation hγ.finitePresentation
  have : Algebra.FiniteType k B := RingHom.finiteType_algebraMap.1
    (γ.hom.comp_algebraMap ▸ hft.comp (RingHom.finiteType_algebraMap.2 hS))
  exact Algebra.FiniteType.of_surjective σ.hom fun b =>
    ⟨η.hom b, congrArg (fun f : B' ⟶ B' => f.hom b) h⟩

omit [Algebra ℚ k] in
/-- **Points at the apex come from the diagram**: if the points over a diagram of algebras meet
every component of those over a cocone, every point over the apex receives an edge from a point
over a member of the diagram. -/
theorem exists_edge_of_surjective_mapπ₀ {Y : Prestack k} {K : SSet.{u + 1}} {J : Type (u + 1)}
    [Category.{u} J] (g : K ⟶ (nerve J : SSet.{u + 1})) {F : J ⥤ CommAlgCat.{u} k}
    (c : Limits.Cocone F)
    (hw : Function.Surjective (mapπ₀ (Prestack.pointsAtStart Y
      (g ▷ Δ[1] ≫ InfinityCat.nerveCocone c ≫ animatedAlgebras.ofAlgebraFunctor k))))
    (k₀ : K _⦋0⦌) {y : Y.points _⦋0⦌} (hy : Y.proj.app _ y = discreteVertex c.pt) :
    ∃ (j : J) (s : Y.points _⦋0⦌),
      Y.proj.app _ s = discreteVertex (F.obj j) ∧ Nonempty (Edge s y) := by
  let h := g ▷ Δ[1] ≫ InfinityCat.nerveCocone c ≫ animatedAlgebras.ofAlgebraFunctor k
  let T := InfinityCat.transformationFunctor c.ι
  let leg : ∀ o : Fin 2 × J, T.obj o ⟶ c.pt := fun o =>
    T.map (X := o) (Y := (1, o.2)) (homOfLE (Fin.le_last o.1), 𝟙 o.2)
  -- a point over a member of the diagram lies under every point at the apex under `q`
  let P : Y.points _⦋0⦌ → (nerve (Fin 2 × J) : SSet.{u + 1}) _⦋0⦌ → Prop := fun q a =>
    ∀ hq : Y.proj.app _ q = discreteVertex (T.obj (nerveEquiv a)),
      ∃ (j : J) (s : Y.points _⦋0⦌), Y.proj.app _ s = discreteVertex (F.obj j) ∧
        ∀ (z : Y.points _⦋0⦌) (hz : Y.proj.app _ z = discreteVertex c.pt) (n : Edge q z),
          DiscretePoint.hom (p := Y.proj) (x := ⟨q, _, hq⟩) (y := ⟨z, c.pt, hz⟩) n =
            leg (nerveEquiv a) → Nonempty (Edge s z)
  have hP : ∀ {a b : (nerve (Fin 2 × J) : SSet.{u + 1}) _⦋0⦌} (E : Edge a b)
      {q q' : Y.points _⦋0⦌} (e : Edge q q'), Y.proj.app _ q = discreteVertex (T.obj (nerveEquiv a)) →
      Y.proj.app _ q' = discreteVertex (T.obj (nerveEquiv b)) →
      Y.proj.app _ e.edge = (animatedAlgebras.ofAlgebraFunctor k).app _
        ((nerveMap T).app _ E.edge) → (P q a ↔ P q' b) := by
    intro a b E q q' e hq hq' he
    obtain ⟨o, rfl⟩ := nerveEquiv.symm.surjective a
    obtain ⟨o', rfl⟩ := nerveEquiv.symm.surjective b
    obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective E
    let x : DiscretePoint Y.proj := ⟨q, T.obj o, hq⟩
    let x' : DiscretePoint Y.proj := ⟨q', T.obj o', hq'⟩
    have hhom : DiscretePoint.hom (x := x) (y := x') e = T.map f :=
      DiscretePoint.hom_eq_of_edge (x := x) (y := x')
        (he.trans (congrArg _ (nerveMap_app_mk₁ T f)))
    have hleg : T.map f ≫ leg o' = leg o := by
      refine (T.map_comp _ _).symm.trans ?_
      have h₁ : f ≫ ((homOfLE (Fin.le_last o'.1), 𝟙 o'.2) : o' ⟶ (1, o'.2)) =
          ((homOfLE (Fin.le_last o.1), 𝟙 o.2) : o ⟶ (1, o.2)) ≫
            ((𝟙 (1 : Fin 2), f.2) : ((1, o.2) : Fin 2 × J) ⟶ (1, o'.2)) :=
        Prod.ext (Subsingleton.elim _ _) (by simp)
      rw [h₁, T.map_comp]
      change _ ≫ ((Functor.const J).obj c.pt).map f.2 = _
      exact Category.comp_id _
    constructor
    · intro hPq _
      obtain ⟨j, s, hs, hP⟩ := hPq hq
      refine ⟨j, s, hs, fun z hz n hn => ?_⟩
      obtain ⟨n', hn'⟩ := DiscretePoint.exists_comp Y.property (x := x) (y := x')
        (z := ⟨z, c.pt, hz⟩) e n
      exact hP z hz n' (hn'.trans ((congrArg₂ (· ≫ ·) hhom hn).trans hleg))
    · intro hPq' _
      obtain ⟨j, s, hs, hP⟩ := hPq' hq'
      refine ⟨j, s, hs, fun z hz n hn => ?_⟩
      obtain ⟨w, hw', -⟩ := DiscretePoint.exists_factor Y.property (x := x) (y := x')
        (z := ⟨z, c.pt, hz⟩) e n (φ := leg o') (((congrArg (· ≫ _) hhom).trans hleg).trans hn.symm)
      exact hP z hz w (DiscretePoint.hom_eq_of_edge (x := x') (y := ⟨z, c.pt, hz⟩) hw')
  -- the point at the apex
  let w : (K ⊗ Δ[1] : SSet.{u + 1}) _⦋0⦌ := (ι₁ : K ⟶ _).app _ k₀
  let q₁ : (fibreProduct Y.proj h : SSet.{u + 1}) _⦋0⦌ := ⟨(y, w), hy⟩
  obtain ⟨v, hv⟩ := hw (π₀.mk q₁)
  have hover : ∀ r : (fibreProduct Y.proj h : SSet.{u + 1}) _⦋0⦌, Y.proj.app _ r.1.1 =
      discreteVertex (T.obj (nerveEquiv ((cylinderChain g).app _ r.1.2))) := fun r =>
    (show Y.proj.app _ r.1.1 = h.app _ r.1.2 from r.2).trans
      (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app _)
        (nerveEquiv.symm_apply_apply _).symm)
  obtain ⟨q₀, rfl⟩ := π₀.mk_surjective v
  have hzig : ∀ {r r' : (fibreProduct Y.proj h : SSet.{u + 1}) _⦋0⦌}, π₀.mk r = π₀.mk r' →
      (P r.1.1 ((cylinderChain g).app _ r.1.2) ↔ P r'.1.1 ((cylinderChain g).app _ r'.1.2)) := by
    intro r r' hr
    exact Iff.of_eq (congrArg (π₀.lift
      (fun r : (fibreProduct Y.proj h : SSet.{u + 1}) _⦋0⦌ =>
        P r.1.1 ((cylinderChain g).app _ r.1.2))
      fun r r' e => propext (hP ((e.map ((fibreProduct Y.proj h).ι ≫ snd _ _)).map (cylinderChain g))
        (e.map ((fibreProduct Y.proj h).ι ≫ fst _ _)) (hover r) (hover r') e.edge.2)) hr)
  -- the points over the diagram have the property
  have h₀ : P ((Prestack.pointsAtStart Y h).app _ q₀).1.1
      ((cylinderChain g).app _ ((Prestack.pointsAtStart Y h).app _ q₀).1.2) := fun hq =>
    ⟨(g.app _ q₀.1.2).obj 0, _, hq, fun z _ n _ => ⟨n⟩⟩
  obtain ⟨j, s, hs, hP₁⟩ := (hzig hv).1 h₀ (hover q₁)
  refine ⟨j, s, hs, hP₁ y hy (Edge.id y) ((DiscretePoint.hom_id _).trans ?_)⟩
  change 𝟙 (T.obj ((1 : Fin 2), (g.app _ k₀).obj 0)) = leg ((1 : Fin 2), (g.app _ k₀).obj 0)
  exact (T.map_id _).symm.trans (congrArg T.map (Prod.ext (Subsingleton.elim _ _) rfl))

namespace Prestack

omit [Algebra ℚ k] in
/-- A point under a smooth point and any other one factors through their fibre product, smooth
over the other. -/
theorem exists_factor_of_isSmoothPoint {Y : Prestack k} {a s z : Y.points _⦋0⦌}
    (ha : IsSmoothPoint Y a) (ea : Edge a z) (es : Edge s z) :
    ∃ (c : Y.points _⦋0⦌) (η : Edge a c) (γ : Edge s c) (σ : Edge c z),
      animatedAlgebras.IsSmooth (Y.proj.app _ γ.edge) ∧ Nonempty (Edge.CompStruct η σ ea) := by
  have := animatedAlgebras.quasicategory k
  have hq : leftFibrations Y.proj := Y.property
  let τa := altSlice.forget (const a : Δ[0] ⟶ Y.points)
  let τs := altSlice.forget (const s : Δ[0] ⟶ Y.points)
  have := hq.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  have hτa : leftFibrations τa := InfinityCat.altSlice.leftFibrations_forget _
  have hτs : leftFibrations τs := InfinityCat.altSlice.leftFibrations_forget _
  have := hτa.innerFibration
  have : Quasicategory (altSlice (const a : Δ[0] ⟶ Y.points)) := quasicategory_of_innerFibration τa
  have hia := InfinityCat.HomInitial.isStronglyInitial_identity a
  obtain ⟨v, ε, hv, hε⟩ := IsAffineMorphismWith.exists_edge_pullback isSmooth_δ_one
    animatedAlgebras.isSmooth_of_isInvertibleEdge hq ha hτs
    (InfinityCat.HomInitial.isStronglyInitial_identity s)
  let c := τs.app _ ((Limits.pullback.fst τs τa).app _ v)
  have hc : τa.app _ ((Limits.pullback.snd τs τa).app _ v) = c :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (Limits.pullback.condition (f := τs) (g := τa)) (op ⦋0⦌)) v).symm
  obtain ⟨x, l, hx, hl⟩ := hτa.exists_edge_lift (sliceIdentity a)
    (ea.ofEq (SSet.yonedaEquiv_const a).symm rfl)
  obtain ⟨x', -, hx', -⟩ := hτs.exists_edge_lift (sliceIdentity s)
    (es.ofEq (SSet.yonedaEquiv_const s).symm rfl)
  obtain ⟨u', hu₁, hu₂⟩ := SSet.exists_pullback_vertex τs τa x' x (hx'.trans hx.symm)
  obtain ⟨ω⟩ := hv.nonempty_edge u'
  obtain ⟨η⟩ := hia.nonempty_edge ((Limits.pullback.snd τs τa).app _ v)
  let σ : Edge c z := ((ω.map (Limits.pullback.fst τs τa)).map τs).ofEq rfl (by rw [hu₁, hx'])
  refine ⟨c, (η.map τa).ofEq (SSet.yonedaEquiv_const a) hc,
    (ε.map τs).ofEq (SSet.yonedaEquiv_const s) rfl, σ, hε, ?_⟩
  obtain ⟨t⟩ := hia.nonempty_compStruct η ((ω.map (Limits.pullback.snd τs τa)).ofEq rfl hu₂) l
  exact ⟨(t.map τa).ofEq rfl
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (Limits.pullback.condition (f := τs) (g := τa)) (op ⦋1⦌)) ω.edge).symm hl⟩

variable {Y : Prestack k}

omit [Algebra ℚ k] in
/-- **`π₀` of the algebra of a smooth point of a laft prestack is of finite type.** -/
theorem finiteType_pointRing_of_isSmoothPoint (hY : PreservesFilteredColimitsOfTruncated 0 Y)
    {a : Y.points _⦋0⦌} (ha : IsSmoothPoint Y a) :
    Algebra.FiniteType k (pointRing (animatedAlgebras.piZero k) Y.proj a) := by
  let π := animatedAlgebras.piZero k
  let A := pointRing π Y.proj a
  obtain ⟨z, hz, ea, hea⟩ := exists_edge_discretePoint Y.property a (𝟙 A)
  obtain ⟨h, x, hh, he⟩ := ReducedPoints.exists_isColimitCocone_subCatCocone A
  have hw := (CobordismProgram.isWeakEquivalence_of_sSet
    (hY (ReducedPoints.FGSubalgebra A) h x hh)).bijective_mapπ₀.2
  rw [he] at hw
  obtain ⟨j, s, hs, ⟨es⟩⟩ := exists_edge_of_surjective_mapπ₀ _ _ hw
    (nerveEquiv.symm (AsSmall.up.obj ⟨⊥, Subalgebra.fg_bot⟩)) hz
  obtain ⟨c, η, γ, σ, hγ, ⟨t⟩⟩ := exists_factor_of_isSmoothPoint ha ea es
  let xs : DiscretePoint Y.proj := ⟨s, _, hs⟩
  let xz : DiscretePoint Y.proj := ⟨z, _, hz⟩
  have hsm : (pointMap (animatedAlgebras.piZero k) Y.proj γ).hom.toRingHom.Smooth :=
    nerve_homEquiv_of_edge (C := CommAlgCat.{u} k)
      (P := fun {R S : CommAlgCat.{u} k} (f : R ⟶ S) ↦ f.hom.toRingHom.Smooth)
      (γ.map (Y.proj ≫ animatedAlgebras.piZero k)) hγ.2
  refine finiteType_of_smooth_of_retraction xs.ringIso.symm
    (ReducedPoints.finiteType_diagram _ _) _ hsm (pointMap (animatedAlgebras.piZero k) Y.proj η)
    (pointMap (animatedAlgebras.piZero k) Y.proj σ ≫ xz.ringIso.hom) ?_
  rw [← Category.assoc, AffineOpenPoints.pointMap_comp _ Y.proj t]
  exact hea

/-- `H₀` of the algebra of an affine smooth over a laft prestack is of finite type. -/
theorem finiteType_zeroHomology_smoothPoints (hY : IsLocallyAlmostOfFiniteType Y)
    (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) : Algebra.FiniteType k
      (CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1) :=
  (finiteType_pointRing_of_isSmoothPoint (hY.2 0)
    (a := y.1.1.1) ((δ_comp_σ_succ_apply (i := (0 : Fin 1)) y.1) ▸
      (y.2 (SimplexCategory.σ 0)).1)).equiv (dgPoints.piZeroEquiv y.1).symm

end Prestack

end DerivedGeometry

end
