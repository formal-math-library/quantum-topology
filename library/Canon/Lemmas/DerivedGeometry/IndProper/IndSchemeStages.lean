import Canon.Lemmas.AlgebraicGeometry.SubalgebraPoints
import Canon.Lemmas.DerivedGeometry.IndProper.AdjointableDescent
import Canon.Lemmas.DerivedGeometry.IndProper.DiscreteTargets
import Canon.Lemmas.DerivedGeometry.IndProper.PullbackConservative
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# The stages of an ind-scheme

Let `D` be a filtered diagram of schemes with closed immersions as transition maps.  The points
of each stage inject into those of the colimit, so a stage base changed to a point over a reduced
algebra of finite type is a closed subscheme of an affine one.  So the de Rham map of a stage is
universally left adjointable when those of proper maps to affine schemes are, and if the stages
are proper over an affine scheme the same holds for the map from the colimit, by descent along
the stages.

## Main results

* `DerivedGeometry.Prestack.isUniversallyLeftAdjointable_functorDeRham_ι`: the stages.
* `DerivedGeometry.Prestack.isUniversallyLeftAdjointable_functorDeRham_desc`: the colimit.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet AlgebraicGeometry

noncomputable section

namespace AlgebraicGeometry.Scheme

variable {k : Type u} [CommRing k] {J : Type u} [SmallCategory J] [IsFiltered J]
  (D : J ⥤ Over (AlgebraicGeometry.Spec (CommRingCat.of k)))

/-- The points of a stage inject into those of a filtered colimit along closed immersions. -/
theorem injective_colimit_ι (hD : ∀ {a b : J} (α : a ⟶ b), IsClosedImmersion (D.map α).left)
    (c : J) (B : CommAlgCat.{u} k) :
    Function.Injective ((colimit.ι (D ⋙ schemePoints (CommRingCat.of k)) c).app B) := by
  intro x y h
  obtain ⟨l, f, g, e⟩ := (Types.FilteredColimit.isColimit_eq_iff _
    (isColimitColimitPoints D B)).1 h
  change x ≫ D.map f = y ≫ D.map g at e
  suffices ∀ (x y : (algSpec (CommRingCat.of k)).obj (op B) ⟶ D.obj c),
      x ≫ D.map f = y ≫ D.map g → x = y from this x y e
  intro x y e
  have e' : x ≫ D.map (f ≫ IsFiltered.coeqHom f g) = y ≫ D.map (f ≫ IsFiltered.coeqHom f g) := by
    conv_rhs => rw [IsFiltered.coeq_condition]
    rw [D.map_comp, D.map_comp, ← Category.assoc, ← Category.assoc, e]
  have := hD (f ≫ IsFiltered.coeqHom f g)
  exact Over.OverMorphism.ext ((cancel_mono (D.map (f ≫ IsFiltered.coeqHom f g)).left).1
    congr(($e').left))

/-- A stage over a point of a later one is the base change of the transition map. -/
theorem isPullback_schemePoints_ι
    (hD : ∀ {a b : J} (α : a ⟶ b), IsClosedImmersion (D.map α).left) {a c : J} (α : a ⟶ c)
    {P T : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} {p₁ : P ⟶ D.obj a} {p₂ : P ⟶ T}
    {x : T ⟶ D.obj c} (sq : IsPullback p₁ p₂ (D.map α) x) :
    IsPullback ((schemePoints (CommRingCat.of k)).map p₁) ((schemePoints (CommRingCat.of k)).map p₂)
      (colimit.ι (D ⋙ schemePoints (CommRingCat.of k)) a)
      ((schemePoints (CommRingCat.of k)).map x ≫
        colimit.ι (D ⋙ schemePoints (CommRingCat.of k)) c) := by
  let h := schemePoints (CommRingCat.of k)
  have hι : colimit.ι (D ⋙ h) a = h.map (D.map α) ≫ colimit.ι (D ⋙ h) c :=
    (colimit.w (D ⋙ h) α).symm
  refine IsPullback.of_forall_isPullback_app fun B => ?_
  rw [Types.isPullback_iff, hι]
  refine ⟨?_, fun u v huv => sq.hom_ext huv.1 huv.2, fun u v huv => ?_⟩
  · ext z
    exact congrArg ((colimit.ι (D ⋙ h) c).app B) ((Category.assoc z p₁ (D.map α)).trans
      ((congrArg (z ≫ ·) sq.w).trans (Category.assoc z p₂ x).symm))
  · exact ⟨sq.lift u v (injective_colimit_ι D hD c B huv), sq.lift_fst _ _ _, sq.lift_snd _ _ _⟩

end AlgebraicGeometry.Scheme

namespace DerivedGeometry.Prestack

open ReducedPoints

variable {k : Type u} [CommRing k] [Algebra ℚ k] [InnerFibration (moduleFamilyProj k)]
  [SSet.Quasicategory (moduleFamily k)] {J : Type u} [SmallCategory J] [IsFiltered J]
  (D : J ⥤ Over (AlgebraicGeometry.Spec (CommRingCat.of k)))

/-- **The stages of an ind-scheme are universally left adjointable**, when the proper maps to
reduced affine schemes of finite type are. -/
theorem isUniversallyLeftAdjointable_functorDeRham_ι
    (hproper : ∀ (R : (reducedFiniteType k).FullSubcategory)
      (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k)))
      (q : X ⟶ (algSpec (CommRingCat.of k)).obj (op R.obj)), IsProper q.left →
        IsUniversallyLeftAdjointable
          ((functorDeRham k).map ((Scheme.schemePoints (CommRingCat.of k)).map q)))
    [∀ c, LocallyOfFinitePresentation (D.obj c).hom]
    (hD : ∀ {a b : J} (α : a ⟶ b), IsClosedImmersion (D.map α).left) (a : J) :
    IsUniversallyLeftAdjointable
      ((functorDeRham k).map (colimit.ι (D ⋙ Scheme.schemePoints (CommRingCat.of k)) a)) := by
  let h := Scheme.schemePoints (CommRingCat.of k)
  rw [isUniversallyLeftAdjointable_iff_forall]
  intro A t
  obtain ⟨R, ξ, hξ⟩ := exists_element_functorDeRham t
  obtain ⟨b, x, hx⟩ := Types.jointly_surjective_of_isColimit
    (Scheme.isColimitColimitPoints D R.obj) ξ
  let c := IsFiltered.max a b
  let β : b ⟶ c := IsFiltered.rightToMax a b
  have : IsReduced R.obj := R.property
  obtain ⟨S, x₀, hx₀⟩ := Scheme.exists_subalgebra_point (X := D.obj c)
    ((h.map (D.map β)).app R.obj x)
  let R₀ : (reducedFiniteType k).FullSubcategory :=
    ⟨CommAlgCat.of k S.1, finiteType_diagram _ S, isReduced_diagram _ S⟩
  let x₁ : (algSpec (CommRingCat.of k)).obj (op R₀.obj) ⟶ D.obj c := x₀
  obtain ⟨t₀, ht₀⟩ := hξ (h.map x₁ ≫ colimit.ι (D ⋙ h) c)
    ((algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom S.1.val).op) (by
      rw [← hx]
      exact (congrArg ((colimit.ι (D ⋙ h) c).app R.obj) hx₀).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (colimit.w (D ⋙ h) β) R.obj) x))
  let α : a ⟶ c := IsFiltered.leftToMax a b
  have sq := IsPullback.of_hasPullback (D.map α) x₁
  have : IsClosedImmersion (pullback.snd (D.map α) x₁).left :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) (sq.map (Over.forget _)) (hD α)
  rw [← ht₀]
  exact hasKeptUniversalArrows_functorDeRham_of_isPullback
    (Scheme.isPullback_schemePoints_ι D hD α sq) (hproper R₀ _ _ inferInstance) t₀

variable [∀ T : Prestack k, HasShift (qcohHo.obj (op T)) ℤ]
  [∀ T : Prestack k, Preadditive (qcohHo.obj (op T))]
  [∀ T : Prestack k, HasZeroObject (qcohHo.obj (op T))]
  [∀ (T : Prestack k) (n : ℤ), (shiftFunctor (qcohHo.obj (op T)) n).Additive]
  [∀ T : Prestack k, Pretriangulated (qcohHo.obj (op T))]
  [∀ T : Prestack k, CategoryTheory.IsTriangulated (qcohHo.obj (op T))]
  [∀ T : Prestack k, HasCoproducts.{u} (qcohHo.obj (op T))]
  [∀ {S T : Prestack k} (φ : S ⟶ T), (sheafPullback φ).CommShift ℤ]
  [∀ {S T : Prestack k} (φ : S ⟶ T), (sheafPullback φ).IsTriangulated]
  [∀ {S T : Prestack k} (φ : S ⟶ T) (I : Type u),
    PreservesColimitsOfShape (Discrete I) (sheafPullback φ)]
  [SSet.Quasicategory (DGAlgebra k)]

/-- **The de Rham map of an ind-proper ind-scheme over an affine scheme is universally left
adjointable**, when those of proper maps are. -/
theorem isUniversallyLeftAdjointable_functorDeRham_desc
    (hm : InfinityCat.IsCoCartesianFamily (moduleFamilyProj k))
    (hpt : ∀ (X' V' : Prestack k) (φ : X' ⟶ V'), IsUniversallyLeftAdjointable φ →
      ∀ (U' : Prestack k) (g : U' ⟶ V'), IsLeftAdjointableAt φ g)
    (hproper : ∀ (R : (reducedFiniteType k).FullSubcategory)
      (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k)))
      (q : X ⟶ (algSpec (CommRingCat.of k)).obj (op R.obj)), IsProper q.left →
        IsUniversallyLeftAdjointable
          ((functorDeRham k).map ((Scheme.schemePoints (CommRingCat.of k)).map q)))
    [∀ c, LocallyOfFinitePresentation (D.obj c).hom]
    (hD : ∀ {a b : J} (α : a ⟶ b), IsClosedImmersion (D.map α).left)
    {R : (reducedFiniteType k).FullSubcategory}
    (q : D ⟶ (Functor.const J).obj ((algSpec (CommRingCat.of k)).obj (op R.obj)))
    (hq : ∀ a, IsProper (q.app a).left) :
    IsUniversallyLeftAdjointable ((functorDeRham k).map
      (colimit.desc (D ⋙ Scheme.schemePoints (CommRingCat.of k))
        ((Scheme.schemePoints (CommRingCat.of k)).mapCocone (Cocone.mk _ q)))) := by
  let F := functorDeRham k
  let h := Scheme.schemePoints (CommRingCat.of k)
  let φ := F.map (colimit.desc (D ⋙ h) (h.mapCocone (Cocone.mk _ q)))
  let g := fun a => F.map (colimit.ι (D ⋙ h) a)
  have e : ∀ a, g a ≫ φ = F.map (h.map (q.app a)) := fun a => by
    rw [← F.map_comp, colimit.ι_desc]
    rfl
  refine IsUniversallyLeftAdjointable.of_forall_comp (g := g) (fun a A t => hpt _ _ _
    (isUniversallyLeftAdjointable_functorDeRham_ι D hproper hD a) _ _) (fun A t M hM => ?_)
    fun a => by
      rw [e]
      exact hproper R _ _ (hq a)
  suffices IsIso (0 : M ⟶ M) by
    rw [IsZero.iff_id_eq_zero, ← IsIso.hom_inv_id (0 : M ⟶ M), zero_comp]
  refine isIso_of_forall_pullback_spec hm 0 fun B x => ?_
  obtain ⟨R', ξ, hξ⟩ := exists_element_functorDeRham (x ≫ fibreProduct.fst φ t)
  obtain ⟨c, y, hy⟩ := Types.jointly_surjective_of_isColimit
    (Scheme.isColimitColimitPoints D R'.obj) ξ
  obtain ⟨p, hp⟩ := hξ (colimit.ι (D ⋙ h) c) y hy
  have sq := fibreProduct.isPullback_fst_mapLeft (g c) φ t
  have w : p.hom.left ≫ (g c).hom.left = x.hom.left ≫ (fibreProduct.fst φ t).hom.left :=
    fibreProduct.left_congr hp
  let L : Spec B ⟶ fibreProduct (g c ≫ φ) t :=
    ObjectProperty.homMk (Over.homMk (sq.lift _ _ w) (by
      rw [← Over.w (fibreProduct.fst (g c ≫ φ) t).hom, sq.lift_fst_assoc]
      exact Over.w p.hom))
  have hL : L ≫ fibreProduct.mapLeft (g c) rfl = x :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (sq.lift_snd _ _ w))
  have hz : IsZero ((sheafPullback x).obj M) := by
    rw [← hL, sheafPullback_comp]
    exact (sheafPullback L).map_isZero (hM c)
  exact isIso_of_source_target_iso_zero _ hz.isoZero hz.isoZero

end DerivedGeometry.Prestack

end
