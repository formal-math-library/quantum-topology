import Canon.DerivedGeometry.AnimatedModule
import Canon.Lemmas.FurtherTheory.AnimatedColimits.Limits
import Canon.Lemmas.FurtherTheory.AnimatedColimits.SolutionSet
import Canon.Lemmas.InfinityCat.PresentableTensor.FunctorLocallySmall
import Canon.Lemmas.InfinityCat.Subdiagram.Transformations
import Canon.Lemmas.SSet.NerveRightKanExtension

/-!
# Colimits of functors to spaces that preserve given products

On the opposite of a small category, the functors to spaces that take given shapes to products and
given objects to points have small limits, taken value by value.  A cocone of such functors is a
transformation from a small diagram of spaces to the restriction of one of them, so it factors
through a cocone of bounded size.  So they have small colimits (Lurie, *Higher topos theory*,
Proposition 5.5.8.10).

## Main results

* `DerivedGeometry.ProductFunctors.hasSmallLimits`: small limits.
* `DerivedGeometry.ProductFunctors.hasColimitsOfShape`: small colimits.
* `DerivedGeometry.ProductFunctors.hasColimitsOfShape_animatedModules`: the case of pairs of an
  animated algebra and a connective module.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat InfinityCat.DiscreteDiagram CoherentNerve.Subdiagram
  FoundationalLemmas.SigmaInfinity

noncomputable section

namespace DerivedGeometry.ProductFunctors

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

variable {C : Type} [Category.{u} C] {T Z : Type u}
  (P : T → CoherentNerve.Subdiagram.ProductShape C) (pt : Z → C)

/-- The functors to spaces that take the given shapes to products and the given objects to
points. -/
def IsFunctor (F : ((ihom (opIndex C)).obj SSet.infinityCategoryOfSpaces.{u}) _⦋0⦌) : Prop :=
  (∀ t, TakesToProduct (SSet.homOfVertex F) (P t).inl (P t).inr) ∧
    ∀ z, TakesToPoint (SSet.homOfVertex F) (pt z)

/-- The simplicial set of such functors. -/
abbrev functors : SSet.{u + 1} :=
  (InfinityCat.fullSubcomplex ((ihom (opIndex C)).obj SSet.infinityCategoryOfSpaces.{u})
    {F | IsFunctor P pt F} : SSet.{u + 1})

/-- The inclusion into all functors. -/
abbrev inclusion : functors P pt ⟶ (ihom (opIndex C)).obj SSet.infinityCategoryOfSpaces.{u} :=
  SSet.Subcomplex.ι _

/-- **Such functors have small limits.** -/
theorem hasSmallLimits : HasSmallLimits.{u} (functors P pt) := by
  have hfull : IsFullInclusion (inclusion P pt) :=
    SSet.isFullInclusion_infinityCat_fullSubcomplex _
  refine hasSmallLimits_of_isFinalCone fun L hL q => ?_
  obtain ⟨h, x, h₁, h₀, hh, hv⟩ := exists_isFinalCone_evalAt (q ≫ inclusion P pt)
    (FurtherTheory.AnimatedColimits.exists_isFinalCone_spaces hL)
  have hq : ∀ l, IsFunctor P pt ((ι₁ ≫ h).app _ l) := fun l => by
    rw [h₁]
    exact (vertex_mem_fullSubcomplex_iff _).1 (q.app _ l).2
  have hx : IsFunctor P pt x := by
    refine ⟨fun t => ?_, fun z => ?_⟩
    · exact (takesToProduct_iff_isHomotopyProduct _ _ _).2 (isHomotopyProduct_map_of_isFinalCone
        (FurtherTheory.AnimatedColimits.exists_isFinalCone_spaces fun _ =>
          inferInstanceAs (Small.{u} (ULift.{u + 1} Bool))) h₀ hv
        (pairEdge (P t).inl (P t).inr) fun l =>
          (takesToProduct_iff_isHomotopyProduct _ _ _).1 ((hq l).1 t))
    · let e : ∀ s : PEmpty.{u + 2}, SSet.Edge (opVertex (pt z)) (PEmpty.elim s) := fun s => s.elim
      exact (takesToPoint_iff_isHomotopyProduct _ _).2 ((isHomotopyProduct_map_of_isFinalCone
        (FurtherTheory.AnimatedColimits.exists_isFinalCone_spaces fun _ =>
          inferInstanceAs (Small.{u} PEmpty)) h₀ hv e fun l =>
          ((takesToPoint_iff_isHomotopyProduct _ _).1 ((hq l).2 z)).congr rfl (fun s => s.elim)
            fun s => s.elim).congr rfl (fun s => s.elim) fun s => s.elim)
  obtain ⟨g, hg, hg₁, hg₀⟩ := exists_lift_cone hfull (i := inclusion P pt)
    (x := ⟨x, (vertex_mem_fullSubcomplex_iff x).2 hx⟩) h₁ h₀
  exact ⟨g, _, hg₁, hg₀, IsFinalCone.of_isFullInclusion hfull (i := inclusion P pt) (hg ▸ hh)⟩

/-- Such functors have small fillers. -/
theorem hasSmallFillers : HasSmallFillers.{u} (functors P pt) :=
  (hasSmallFillers_spaces.functors (CoherentNerve.Subdiagram.small_opIndex _)).fullSubcomplex _

/-- **Such functors have small colimits.** -/
theorem hasColimitsOfShape {K : SSet.{u + 1}} (hK : ∀ n, Small.{u} (K.obj n)) :
    InfinityCat.HasColimitsOfShape K (functors P pt) := fun q => by
  let I := opIndex C
  have hI : ∀ n, Small.{u} (I.obj n) := small_opIndex _
  have hJ : ∀ n, Small.{u} ((I ⊗ K).obj n) := fun n =>
    small_of_injective (β := I.obj n × K.obj n) (f := fun x => (x.1, x.2))
      fun x y h => Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  let i := inclusion P pt
  have hi : IsFullInclusion i := SSet.isFullInclusion_infinityCat_fullSubcomplex _
  have := hi.mono
  obtain ⟨V, hV, hbound⟩ := exists_bounded_transformations (fst I K) P pt hJ (uncurry (q ≫ i))
  let M : Set ((functors P pt) _⦋0⦌) := {t | ∀ a, objAt (SSet.homOfVertex t.1) a ∈ V}
  have : Small.{u} M := by
    have := small_diagrams hI V
    refine small_of_injective (β := {p : I ⟶ SimplicialNerve InfinityCat.Kan.{u} //
      ∀ a, objAt p a ∈ V}) (f := fun t => ⟨SSet.homOfVertex t.1.1, t.2⟩) fun t t' h => ?_
    refine Subtype.ext (Subtype.ext ?_)
    rw [← SSet.diagramVertex_homOfVertex_eq t.1.1, ← SSet.diagramVertex_homOfVertex_eq t'.1.1]
    exact congrArg SSet.diagramVertex (congrArg Subtype.val h)
  refine FurtherTheory.AnimatedColimits.exists_isColimitCocone_of_solutionSet hK
    (hasSmallFillers P pt) (hasSmallLimits P pt) q M fun c d h₀ h₁ => ?_
  have hd := (InfinityCat.vertex_mem_fullSubcomplex_iff d.1).1 d.2
  obtain ⟨p', -, Q, R, hV', hP', hpt', -, -, Q₀, Q₁, -, R₁, R₀', R₁'⟩ :=
    hbound (SSet.homOfVertex d.1) ((α_ I K Δ[1]).hom ≫ uncurry (c ≫ i)) (by
      rw [← h₀, Category.assoc, uncurry_natural_left]
      rfl) (by
      rw [← uncurry_const_homOfVertex, show SSet.const d.1 = SSet.const d ≫ i from
        (const_comp d i).symm, ← h₁, Category.assoc, uncurry_natural_left]
      rfl) hd.1 hd.2
  let t : (functors P pt) _⦋0⦌ :=
    ⟨SSet.diagramVertex (X := SSet.infinityCategoryOfSpaces.{u}) p',
      (InfinityCat.vertex_mem_fullSubcomplex_iff _).2
        ((congrArg (fun F => (∀ t, TakesToProduct F (P t).inl (P t).inr) ∧
          ∀ z, TakesToPoint F (pt z)) (SSet.homOfVertex_diagramVertex_eq
            (X := SSet.infinityCategoryOfSpaces.{u}) p')).mpr ⟨hP', hpt'⟩)⟩
  have ht : t ∈ M := fun a => (congrArg (fun q => objAt q a ∈ V)
    (SSet.homOfVertex_diagramVertex_eq (X := SSet.infinityCategoryOfSpaces.{u}) p')).mpr (hV' a)
  have hQ : ∀ (j : Fin 2) (z : (functors P pt) _⦋0⦌),
      lift (𝟙 I) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ Q = SSet.homOfVertex z.1 →
        i.app _ z = (curry Q).app _ (stdSimplex.obj₀Equiv.symm j) := fun j z hz => by
    rw [← SSet.diagramVertex_homOfVertex_eq ((curry Q).app _ _), SSet.homOfVertex_curry_app, hz,
      SSet.diagramVertex_homOfVertex_eq]
    rfl
  have hQ₀ := hQ 0 t (Q₀.trans (SSet.homOfVertex_diagramVertex_eq p').symm)
  have hQ₁ := hQ 1 d Q₁
  obtain ⟨u, hu⟩ : ∃ u : Δ[1] ⟶ functors P pt, u ≫ i = curry Q :=
    hi.exists_lift (curry Q) fun v => by
      obtain ⟨j, rfl⟩ := (stdSimplex.obj₀Equiv (n := 1)).symm.surjective v
      obtain rfl | rfl : j = 0 ∨ j = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j
      exacts [⟨t, hQ₀⟩, ⟨d, hQ₁⟩]
  have hu' : ∀ (j : Fin 2) (z : (functors P pt) _⦋0⦌),
      i.app _ z = (curry Q).app _ (stdSimplex.obj₀Equiv.symm j) →
        u.app _ (stdSimplex.obj₀Equiv.symm j) = z := fun j z hz => hi.app_injective
    ((congrArg (fun f => f.app _ (stdSimplex.obj₀Equiv.symm j)) hu).trans hz.symm)
  let F : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ (ihom I).obj SSet.infinityCategoryOfSpaces.{u} :=
    curry ((α_ I (K ⊗ Δ[1]) Δ[1]).inv ≫ ((α_ I K Δ[1]).inv ▷ Δ[1]) ≫ R)
  have F₁ : ι₁ ≫ F = c ≫ i := by
    refine (curry_natural_left _ _).symm.trans ((congrArg curry ?_).trans (curry_uncurry _))
    refine (cancel_epi (α_ I K Δ[1]).hom).1 (Eq.trans ?_ R₁)
    rfl
  have F₀ : (ι₀ ▷ Δ[1]) ≫ F = fst K Δ[1] ≫ q ≫ i := by
    refine (curry_natural_left _ _).symm.trans ((congrArg curry ?_).trans (curry_uncurry _))
    refine (cancel_epi (α_ I K Δ[1]).hom).1 (Eq.trans ?_ (R₀'.trans ?_))
    · rfl
    · rw [uncurry_natural_left]
      rfl
  have Fu : (ι₁ ▷ Δ[1]) ≫ F = snd K Δ[1] ≫ u ≫ i := by
    refine (curry_natural_left _ _).symm.trans ((congrArg curry ?_).trans (curry_uncurry _))
    refine (cancel_epi (α_ I K Δ[1]).hom).1 (Eq.trans ?_ (R₁'.trans ?_))
    · rfl
    · rw [uncurry_natural_left, hu, uncurry_curry]
      rfl
  obtain ⟨φ, hφ⟩ : ∃ φ : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ functors P pt, φ ≫ i = F :=
    hi.exists_lift F fun v => by
      obtain ⟨⟨a, s⟩, z⟩ := v
      obtain ⟨j, rfl⟩ := (stdSimplex.obj₀Equiv (n := 1)).symm.surjective s
      obtain rfl | rfl : j = 0 ∨ j = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j
      · refine ⟨q.app _ a, ?_⟩
        exact (congrArg (fun f => f.app (op ⦋0⦌) (a, z)) F₀).symm
      · refine ⟨u.app _ z, ?_⟩
        exact (congrArg (fun f => f.app (op ⦋0⦌) (a, z)) Fu).symm
  refine ⟨t, ht, SSet.Edge.mk (SSet.yonedaEquiv u) ?_ ?_, φ, ?_, ?_, ?_⟩
  · exact (δ_yonedaEquiv_eq_app u 1).trans (hu' 0 t hQ₀)
  · exact (δ_yonedaEquiv_eq_app u 0).trans (hu' 1 d hQ₁)
  · rw [← cancel_mono i, Category.assoc, hφ, F₁]
  · rw [← cancel_mono i, Category.assoc, hφ, F₀, Category.assoc]
  · rw [← cancel_mono i, Category.assoc, hφ, Fu, constEdge, Category.assoc]
    exact congrArg (fun v => snd K Δ[1] ≫ v ≫ i) (Equiv.symm_apply_apply SSet.yonedaEquiv u).symm

/-- **Pairs of an animated algebra and a connective module have small colimits.** -/
theorem hasColimitsOfShape_animatedModules (k : Type u) [CommRing k] {K : SSet.{u + 1}}
    (hK : ∀ n, Small.{u} (K.obj n)) :
    InfinityCat.HasColimitsOfShape K (animatedModules k) := by
  let P (t : ULift.{u} (PolynomialModuleCat k × PolynomialModuleCat k)) :
      CoherentNerve.Subdiagram.ProductShape (PolynomialModuleCat k) :=
    ⟨_, _, _, PolynomialModuleCat.inl t.down.1 t.down.2, PolynomialModuleCat.inr t.down.1 t.down.2⟩
  let pt (_ : PUnit.{u + 1}) : PolynomialModuleCat k := ⟨⟨0⟩, 0⟩
  have h : {F | IsProductPreservingModule k (SSet.homOfVertex F)} = {F | IsFunctor P pt F} :=
    Set.ext fun F => ⟨fun hF => ⟨fun t => hF.2 _ _, fun _ => hF.1⟩,
      fun hF => ⟨hF.2 PUnit.unit, fun R S => hF.1 ⟨(R, S)⟩⟩⟩
  change InfinityCat.HasColimitsOfShape K (InfinityCat.fullSubcomplex _
    {F | IsProductPreservingModule k (SSet.homOfVertex F)} : SSet.{u + 1})
  rw [h]
  exact hasColimitsOfShape P pt hK

end DerivedGeometry.ProductFunctors
