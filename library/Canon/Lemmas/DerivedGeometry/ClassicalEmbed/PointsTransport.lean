import Canon.Lemmas.DerivedGeometry.BaseChange.Dictionary
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.PointsReflection
import Canon.Lemmas.InfinityCat.MarkedDescent.ValuedSections
import Canon.Lemmas.InfinityCat.StableSections.SectionsOverValues

/-!
# Transport to the affine points over one point

In a family over schemes and pointed finite sets, transport from a scheme to its affine points
gives over one point a functor from the fibre over the scheme to the coCartesian sections of the
family at one point along the affine points, whose value at a point is transport along it, and
which is an equivalence exactly when the original functor is one over one point.

## Main results

* `DerivedGeometry.exists_pointsTransport`: the functor and its values.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open AlgebraicGeometry InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- Schemes with one point are the members of the base at one point. -/
theorem lift_pt_operatorPair {A : SSet.{u + 1}}
    (a : A ⟶ nerve (qcsSchemes k).FullSubcategoryᵒᵖ) {b : A ⟶ NFin.{u + 1}}
    (hb : b = SSet.const (NFin.pt 1)) :
    lift a b ≫ operatorPair (qcsSchemes k) =
      a ≫ nerveMap (Functor.prod' (𝟭 _) ((Functor.const _).obj (FinPtd.of 1))) := by
  subst hb
  ext d x
  exact CategoryTheory.Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)

/-- A scheme, as a vertex of the opposite of schemes. -/
def schemeVertex (X : (qcsSchemes k).FullSubcategory) :
    (nerve (qcsSchemes k).FullSubcategoryᵒᵖ) _⦋0⦌ :=
  nerveEquiv.symm (op X)

/-- The morphism from a scheme to one of its affine points, as an edge. -/
def affinePointEdge (X : (qcsSchemes k).FullSubcategory) (y : (nerve (AffinePoints X)) _⦋0⦌) :
    SSet.Edge (schemeVertex X)
      ((nerveMap (pointsToAffines X)).app _ y) :=
  SSet.Edge.mk (ComposableArrows.mk₁ ((pointsCone X).app (nerveEquiv y)))
    (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)

variable {E M : SSet.{u + 1}} {q : E ⟶ Scheme.operatorBase (qcsSchemes k)} {θ : M ⟶ E}
  {p : M ⟶ nerve (qcsSchemes k).FullSubcategoryᵒᵖ}

/-- **Transport to the affine points over one point.** -/
theorem exists_pointsTransport [InnerFibration p] (hq : IsCoCartesianFibration q)
    (sq : IsPullback θ p q
      (nerveMap (Functor.prod' (𝟭 _) ((Functor.const _).obj (FinPtd.of 1)))))
    {X : (qcsSchemes k).FullSubcategory}
    {G : (Scheme.schemeFibre q X : SSet.{u + 1}) ⟶
      (coCartesianSections q (pointsBase X) : SSet.{u + 1})}
    {h : (nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements ⊗
      (Scheme.schemeFibre q X : SSet.{u + 1})) ⊗ Δ[1] ⟶ E}
    (hG : familyOf G = ι₁ ≫ h)
    (hh₀ : ι₀ ≫ h = snd _ _ ≫ (Scheme.schemeFibre q X).ι)
    (hh : h ≫ q = (_ ◁ Scheme.schemeFibreProj q X) ▷ Δ[1] ≫ pointsHomotopy X)
    (hhe : ∀ x, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ h)))
    (hGp : G ≫ coCartesianSectionsProj q (pointsBase X) = Scheme.schemeFibreProj q X) :
    ∃ Φ : (fibre p (schemeVertex X) : SSet.{u + 1}) ⟶
        MarkedPair.sectionsOver p (nerveMap (pointsToAffines X)),
      (∀ y, IsAssociatedFunctor p (affinePointEdge X y)
        (Φ ≫ MarkedPair.sectionsOverValue p (nerveMap (pointsToAffines X)) y)) ∧
      (InfinityCat.IsEquivalence Φ →
        InfinityCat.IsEquivalence (fibreMap G hGp (NFin.pt.{u + 1} 1))) := by
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (Scheme.operatorBase (qcsSchemes k)) :=
    inferInstanceAs (Quasicategory (nerve ((qcsSchemes k).FullSubcategoryᵒᵖ × FinPtd.{u + 1})))
  let j := nerveMap (Functor.prod' (𝟭 (qcsSchemes k).FullSubcategoryᵒᵖ)
    ((Functor.const _).obj (FinPtd.of.{u + 1} 1)))
  let v := nerveMap (pointsToAffines X)
  let K : SSet.{u + 1} := nerve (AffinePoints X)
  let s := schemeVertex X
  let F := (fibre p s : SSet.{u + 1})
  let n₁ : NFin.{u + 1} _⦋0⦌ := NFin.pt 1
  -- the base at one point
  have hbase : MarkedPair.baseAt (pointsBase X) n₁ =
      MarkedPair.baseAt (fst K (Δ[0] : SSet.{u + 1}) ≫ v) (stdSimplex.obj₀Equiv.symm 0) ≫ j := by
    rw [MarkedPair.baseAt_fst]
    change lift (𝟙 K) (SSet.const n₁) ≫ v ▷ NFin.{u + 1} ≫ operatorPair (qcsSchemes k) = v ≫ j
    rw [lift_whiskerRight_assoc, Category.id_comp, lift_pt_operatorPair v rfl]
  obtain ⟨φ, hφ, hφθ⟩ := MarkedPair.exists_isIso_sectionsAt_of_isPullback sq hq
    (fst K (Δ[0] : SSet.{u + 1}) ≫ v) (stdSimplex.obj₀Equiv.symm 0) (pointsBase X) n₁ hbase
  -- the fibre over the scheme
  have sf := Scheme.isPullback_schemeFibreProj q X
  have hs : (Scheme.operatorSlice X).app _ n₁ = j.app _ s := ComposableArrows.ext₀ rfl
  have w : ((fibre p s).ι ≫ θ) ≫ q = SSet.const n₁ ≫ Scheme.operatorSlice X := by
    rw [Category.assoc, sq.w, ← Category.assoc, fibre_ι_comp, SSet.const_comp, SSet.const_comp,
      hs]
  let a : F ⟶ (Scheme.schemeFibre q X : SSet.{u + 1}) := sf.lift _ _ w
  have ha₁ : a ≫ (Scheme.schemeFibre q X).ι = (fibre p s).ι ≫ θ := sf.lift_fst _ _ _
  have ha₂ : a ≫ Scheme.schemeFibreProj q X = SSet.const n₁ := sf.lift_snd _ _ _
  let a' : F ⟶ (fibre (Scheme.schemeFibreProj q X) n₁ : SSet.{u + 1}) :=
    Subcomplex.lift a (range_le_fibre _ _ _ ha₂)
  have wb : ((fibre (Scheme.schemeFibreProj q X) n₁).ι ≫ (Scheme.schemeFibre q X).ι) ≫ q =
      SSet.const s ≫ j := by
    rw [Category.assoc, sf.w, ← Category.assoc, fibre_ι_comp, SSet.const_comp, SSet.const_comp,
      hs]
  let b : (fibre (Scheme.schemeFibreProj q X) n₁ : SSet.{u + 1}) ⟶ F :=
    Subcomplex.lift (sq.lift _ _ wb) (range_le_fibre _ _ _ (sq.lift_snd _ _ _))
  have : IsIso a' := by
    refine ⟨b, ?_, ?_⟩
    · rw [← cancel_mono (fibre p s).ι, Category.assoc, Subcomplex.lift_ι, Category.id_comp]
      apply sq.hom_ext
      · rw [Category.assoc, sq.lift_fst, ← Category.assoc, Subcomplex.lift_ι, ha₁]
      · rw [Category.assoc, sq.lift_snd, SSet.comp_const, fibre_ι_comp]
    · rw [← cancel_mono (fibre (Scheme.schemeFibreProj q X) n₁).ι, Category.assoc,
        Subcomplex.lift_ι, Category.id_comp]
      apply sf.hom_ext
      · rw [Category.assoc, ha₁, ← Category.assoc, Subcomplex.lift_ι, sq.lift_fst]
      · rw [Category.assoc, ha₂, SSet.comp_const, fibre_ι_comp]
  let Φ := a' ≫ fibreMap G hGp n₁ ≫ inv φ
  refine ⟨Φ, fun y => ?_, fun hΦ => ?_⟩
  · -- the transformation at a point
    let hy : F ⊗ Δ[1] ⟶ E := lift (SSet.const y) a ▷ Δ[1] ≫ h
    have hyq : hy ≫ q = (snd _ _ ≫ SSet.yonedaEquiv.symm (affinePointEdge X y).edge) ≫ j := by
      rw [Category.assoc, hh, ← comp_whiskerRight_assoc, lift_whiskerLeft, ha₂, pointsHomotopy,
        comp_lift_assoc, lift_pt_operatorPair _ (by
          rw [whiskerRight_fst_assoc, lift_snd, SSet.comp_const])]
      congr 1
      rw [← comp_whiskerRight_assoc, lift_fst]
      have e : SSet.yonedaEquiv.symm (affinePointEdge X y).edge =
          lift (SSet.const y) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ nerveHomotopy (pointsCone X) := by
        refine (Equiv.symm_apply_eq _).2 ?_
        rw [← nerveEquiv.symm_apply_apply y, component_nerveHomotopy]
        rfl
      rw [e, comp_lift_assoc, Category.comp_id, SSet.comp_const]
      congr 1
    have hv : ∀ i : Fin 2, (SSet.yonedaEquiv.symm (affinePointEdge X y).edge).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm i) =
          nerveEquiv.symm ((affinePointEdge X y).edge.obj i) := fun i =>
      ComposableArrows.ext₀ rfl
    have e₁ : MarkedPair.sectionsOverValue p v y ≫ (fibre p (v.app _ y)).ι =
        lift (SSet.const y) (𝟙 _) ≫
          MarkedPair.sectionFamily p (fst K Δ[0] ≫ v) (stdSimplex.obj₀Equiv.symm 0) := by
      rw [MarkedPair.sectionFamily_eq_family]
      exact Subcomplex.lift_ι _ _
    refine ⟨sq.lift hy _ hyq, ⟨sq.lift_snd _ _ _, fun x => ?_⟩, ?_, ?_⟩
    · refine IsCoCartesianEdge.of_isPullback sq ?_
      rw [← SSet.yonedaEquiv_comp, Category.assoc, sq.lift_fst, ← Category.assoc,
        lift_whiskerRight, SSet.const_comp]
      exact hhe _
    · apply sq.hom_ext
      · rw [Category.assoc, sq.lift_fst, ι₀_comp_assoc, hh₀, lift_snd_assoc, ha₁]
      · rw [Category.assoc, sq.lift_snd, fibre_ι_comp, ι₀_snd_assoc, SSet.const_comp]
        exact congrArg SSet.const ((hv 0).trans (ComposableArrows.ext₀ rfl))
    · apply sq.hom_ext
      · rw [Category.assoc, sq.lift_fst, ι₁_comp_assoc, ← hG, Category.assoc, Category.assoc]
        refine Eq.trans ?_ (congrArg (Φ ≫ ·) ((reassoc_of% e₁) θ)).symm
        rw [← hφθ, lift_whiskerLeft_assoc, Category.id_comp, comp_lift_assoc, SSet.comp_const]
        rw [show Φ ≫ φ = a' ≫ fibreMap G hGp n₁ by simp [Φ]]
        have key : ∀ {Y : SSet.{u + 1}} (z : F ⟶ Y) (f : Y ⟶ (ihom K).obj E),
            lift (SSet.const y) z ≫ MonoidalClosed.uncurry f =
              lift (SSet.const y) (𝟙 F) ≫ MonoidalClosed.uncurry (z ≫ f) := fun z f => by
          rw [MonoidalClosed.uncurry_natural_left, lift_whiskerLeft_assoc, Category.id_comp]
        refine (key a _).trans (Eq.trans ?_ (key (a' ≫ fibreMap G hGp n₁) _).symm)
        congr 2
      · rw [Category.assoc, sq.lift_snd, Category.assoc, fibre_ι_comp, ι₁_snd_assoc,
          SSet.const_comp, SSet.comp_const]
        exact congrArg SSet.const ((hv 1).trans (ComposableArrows.ext₀ rfl))
  · have hG₁ : fibreMap G hGp n₁ = inv a' ≫ Φ ≫ φ := by simp [Φ]
    rw [hG₁]
    have := hΦ.1
    have := hΦ.2.1
    have := quasicategory_of_iso (asIso a')
    exact (isEquivalence_of_isIso (inv a')).comp (hΦ.comp (isEquivalence_of_isIso φ))

end DerivedGeometry
