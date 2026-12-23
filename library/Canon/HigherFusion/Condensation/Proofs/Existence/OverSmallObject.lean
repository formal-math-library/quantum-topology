import Canon.HigherFusion.Condensation.Proofs.Fibration.MapsOver
import Canon.Lemmas.HigherFusion.Condensation.FreeReplacement.Cells
import Mathlib.CategoryTheory.Limits.Over
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.CategoryTheory.MorphismProperty.FunctorCategory
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms

/-!
# The small object argument over a base

An object over a base is presentable as soon as its source is, so small families of maps over a
base permit the small object argument. The maps over the base along which restriction of maps
over it into a given map is a trivial fibration are those lifting against the powers of the given
map over the base, so they are closed under the small object argument.

## Main definitions

* `HigherFusion.Condensation.powerOver p K`: the power of a map by a space, over the base.

## Main results

* `HigherFusion.Condensation.exists_factorization_over`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift)

universe w v u

namespace HigherFusion.Condensation

open Canon

section Presentable

variable {C : Type u} [Category.{w} C] [HasColimitsOfSize.{w, w} C] {B : C}

/-- An object over a base is presentable when its source is. -/
theorem isCardinalPresentable_over (κ : Cardinal.{w}) [Fact κ.IsRegular] (X : Over B)
    [IsCardinalPresentable X.left κ] : IsCardinalPresentable X κ where
  preservesColimitOfShape J _ _ := ⟨fun {K} => ⟨fun {c} hc => by
    have := isFiltered_of_isCardinalFiltered J κ
    have := preservesColimitsOfShape_of_isCardinalPresentable X.left κ J
    let c' := (Over.forget B).mapCocone c
    have hc' : IsColimit c' := isColimitOfPreserves (Over.forget B) hc
    have h₀ := isColimitOfPreserves (coyoneda.obj (op X.left)) hc'
    refine ⟨Types.FilteredColimit.isColimitOf _ _ (fun φ => ?_) fun j j' ψ ψ' h => ?_⟩
    · obtain ⟨j, ψ, hψ⟩ := Types.jointly_surjective_of_isColimit h₀ φ.left
      let ψ₁ : X.left ⟶ (K.obj j).left := ψ
      have hψ₁ : ψ₁ ≫ (c.ι.app j).left = φ.left := hψ
      refine ⟨j, Over.homMk ψ₁ ?_, Over.OverMorphism.ext hψ₁.symm⟩
      exact (congrArg (ψ₁ ≫ ·) (Over.w (c.ι.app j)).symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ c.pt.hom) hψ₁).trans (Over.w φ)))
    · obtain ⟨k, f, g, hfg⟩ := (Types.FilteredColimit.isColimit_eq_iff _ h₀).1
        (show ψ.left ≫ (c.ι.app j).left = ψ'.left ≫ (c.ι.app j').left from
          congrArg CommaMorphism.left h)
      exact ⟨k, f, g, Over.OverMorphism.ext hfg⟩⟩⟩

/-- A small family of maps over a base of a locally presentable category permits the small object
argument. -/
theorem hasSmallObjectArgument_over [IsLocallyPresentable.{w} C] [HasPushouts C]
    [HasCoproducts.{w} C] {ι : Type w} {A A' : ι → Over B} (f : ∀ i, A i ⟶ A' i) :
    MorphismProperty.HasSmallObjectArgument.{w} (MorphismProperty.ofHoms f) := by
  choose κ hκ hsrc using fun i => Functor.IsAccessible.exists_cardinal.{w}
    (F := coyoneda.obj (op (A i).left))
  obtain ⟨κ', hκ', hlt⟩ :=
    HasCardinalLT.exists_regular_cardinal_forall.{w} fun i => (κ i).ord.ToType
  have : Fact κ'.IsRegular := ⟨hκ'⟩
  have : Nonempty κ'.ord.ToType := by simpa using hκ'.ne_zero
  have := WellFoundedLT.toOrderBot κ'.ord.ToType
  refine ⟨κ', inferInstance, inferInstance, { preservesColimit := ?_ }⟩
  rintro _ _ _ _ _ ⟨i⟩ _ _
  have := hκ i
  have := hsrc i
  have hle : κ i ≤ κ' := by
    have := (hasCardinalLT_iff_cardinal_mk_lt _ _).1 (hlt i)
    rw [Cardinal.mk_toType, Cardinal.card_ord] at this
    exact this.le
  have := isCardinalPresentable_of_le (A i).left hle
  have := isCardinalPresentable_over κ' (A i)
  have := preservesColimitsOfShape_of_isCardinalPresentable (A i) κ' κ'.ord.ToType
  infer_instance

end Presentable

section Power

variable {J : Type} [SmallCategory J] {E B : J ⥤ SSet.{v}} (p : E ⟶ B) {K L : SSet.{v}}

/-- The constant families in a power. -/
noncomputable def constPowerOver (B : J ⥤ SSet.{v}) (K : SSet.{v}) : B ⟶ B ⋙ ihom K where
  app j := curry (snd K (B.obj j))
  naturality j j' a := uncurry_injective (by
    rw [uncurry_natural_left, uncurry_curry]
    refine (CartesianMonoidalCategory.whiskerLeft_snd _ _).trans ?_
    refine Eq.trans ?_ (uncurry_natural_right _ _).symm
    rw [uncurry_curry])

/-- Constant families restrict to constant families. -/
theorem constPowerOver_pre (i : K ⟶ L) :
    constPowerOver B L ≫ Functor.whiskerLeft B (MonoidalClosed.pre i) = constPowerOver B K := by
  ext j : 2
  refine (curry_pre_app _ _).trans (congrArg curry ?_)
  exact CartesianMonoidalCategory.whiskerRight_snd _ _

/-- A point of a mapping space as a map into a power. -/
theorem cotensorEquiv_mapPoint {X : J ⥤ SSet.{v}} (b : X ⟶ B) (t : K ⟶ Δ[0]) :
    mapSpace.cotensorEquiv K (t ≫ mapPoint b) = b ≫ constPowerOver B K := by
  ext j : 2
  apply uncurry_injective
  refine (uncurry_curry _).trans ?_
  refine Eq.trans ?_ (uncurry_natural_left _ _).symm
  rw [constPowerOver, uncurry_curry]
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun ⟨k, x⟩ => ?_
  rfl

/-- The power of a map by a space, over the base. -/
noncomputable def powerOver (K : SSet.{v}) : Over B :=
  Over.mk (pullback.snd (Functor.whiskerRight p (ihom K)) (constPowerOver B K))

/-- The map of sources of the restriction of powers over the base. -/
noncomputable def powerOverMapLeft (i : K ⟶ L) :
    pullback (Functor.whiskerRight p (ihom L)) (constPowerOver B L) ⟶
      pullback (Functor.whiskerRight p (ihom K)) (constPowerOver B K) :=
  pullback.lift (pullback.fst _ _ ≫ Functor.whiskerLeft E (MonoidalClosed.pre i))
    (pullback.snd _ _) (by
      have h : Functor.whiskerLeft E (MonoidalClosed.pre i) ≫ Functor.whiskerRight p (ihom K) =
          Functor.whiskerRight p (ihom L) ≫ Functor.whiskerLeft B (MonoidalClosed.pre i) := by
        ext j : 2
        exact ((MonoidalClosed.pre i).naturality (p.app j)).symm
      rw [Category.assoc, h, pullback.condition_assoc, constPowerOver_pre])

/-- The restriction of powers over the base. -/
noncomputable def powerOverMap (i : K ⟶ L) : powerOver p L ⟶ powerOver p K :=
  Over.homMk (powerOverMapLeft p i) (pullback.lift_snd _ _ _)

/-- Spaces mapping into maps over the base are maps over the base into powers. -/
noncomputable def powerOverEquiv (x : Over B) :
    (K ⟶ mapsOver p x.hom) ≃ (x ⟶ powerOver p K) where
  toFun ψ := Over.homMk (pullback.lift (mapSpace.cotensorEquiv K (ψ ≫ mapsOver.forget p x.hom))
    x.hom (by
      rw [← cotensorEquiv_postcomp, Category.assoc, (mapsOver.isPullback p x.hom).w,
        ← Category.assoc, cotensorEquiv_mapPoint]))
    (pullback.lift_snd _ _ _)
  invFun φ := (mapsOver.isPullback p x.hom).lift
    ((mapSpace.cotensorEquiv K).symm (φ.left ≫ pullback.fst _ _))
    (SSet.stdSimplex.isTerminalObj₀.from K) ((mapSpace.cotensorEquiv K).injective (by
      rw [cotensorEquiv_postcomp, Equiv.apply_symm_apply, cotensorEquiv_mapPoint]
      exact (Category.assoc _ _ _).trans ((congrArg (φ.left ≫ ·) pullback.condition).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ constPowerOver B K) (Over.w φ))))))
  left_inv ψ := mapsOver.hom_ext p (by
    rw [IsPullback.lift_fst]
    exact ((congrArg _ (pullback.lift_fst _ _ _)).trans (Equiv.symm_apply_apply _ _)))
  right_inv φ := Over.OverMorphism.ext (pullback.hom_ext (by
    refine (pullback.lift_fst _ _ _).trans ?_
    rw [IsPullback.lift_fst, Equiv.apply_symm_apply]
    rfl) ((pullback.lift_snd _ _ _).trans
      (Over.w φ).symm))

variable {p}

/-- Restriction of spaces of maps over the base is restriction of the map into the power. -/
theorem powerOverEquiv_restrictOver {x x' : Over B} (F : x ⟶ x') (ψ : K ⟶ mapsOver p x'.hom) :
    powerOverEquiv p x (ψ ≫ restrictOver p F.left (Over.w F)) = F ≫ powerOverEquiv p x' ψ := by
  refine Over.OverMorphism.ext (pullback.hom_ext ?_ ?_)
  · refine (pullback.lift_fst _ _ _).trans ?_
    rw [Category.assoc, restrictOver_forget, ← Category.assoc, mapSpace.cotensorEquiv_precomp]
    exact ((Category.assoc _ _ _).trans (congrArg (F.left ≫ ·) (pullback.lift_fst _ _ _))).symm
  · exact (pullback.lift_snd _ _ _).trans (((Category.assoc _ _ _).trans
      (congrArg (F.left ≫ ·) (pullback.lift_snd _ _ _))).trans (Over.w F)).symm

/-- Restriction of parameters is restriction of powers. -/
theorem powerOverEquiv_comp {x : Over B} (i : K ⟶ L) (ψ : L ⟶ mapsOver p x.hom) :
    powerOverEquiv p x (i ≫ ψ) = powerOverEquiv p x ψ ≫ powerOverMap p i := by
  refine Over.OverMorphism.ext (pullback.hom_ext ?_ ?_)
  · refine (pullback.lift_fst _ _ _).trans ?_
    rw [Category.assoc, mapSpace.cotensorEquiv_comp]
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg ((powerOverEquiv p x ψ).left ≫ ·) (pullback.lift_fst _ _ _))).symm
    exact ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ Functor.whiskerLeft E (MonoidalClosed.pre i))
        (pullback.lift_fst _ _ _))).symm
  · exact (pullback.lift_snd _ _ _).trans (((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))).trans (pullback.lift_snd _ _ _)).symm

/-- Lifting against restriction of maps over the base is lifting against powers. -/
theorem hasLiftingProperty_restrictOver_iff (i : K ⟶ L) {x x' : Over B} (F : x ⟶ x') :
    HasLiftingProperty i (restrictOver p F.left (Over.w F)) ↔
      HasLiftingProperty F (powerOverMap p i) := by
  constructor
  · intro h
    refine ⟨fun {t b} sq => ?_⟩
    have sq' : CommSq ((powerOverEquiv p x').symm b) i (restrictOver p F.left (Over.w F))
        ((powerOverEquiv p x).symm t) := ⟨(powerOverEquiv p x).injective (by
      rw [powerOverEquiv_restrictOver, powerOverEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, sq.w])⟩
    refine CommSq.HasLift.mk' ⟨powerOverEquiv p x' sq'.lift, ?_, ?_⟩
    · rw [← powerOverEquiv_restrictOver, sq'.fac_right, Equiv.apply_symm_apply]
    · rw [← powerOverEquiv_comp, sq'.fac_left, Equiv.apply_symm_apply]
  · intro h
    refine ⟨fun {a b} sq => ?_⟩
    have sq' : CommSq (powerOverEquiv p x b) F (powerOverMap p i) (powerOverEquiv p x' a) :=
      ⟨by rw [← powerOverEquiv_comp, ← powerOverEquiv_restrictOver, sq.w]⟩
    refine CommSq.HasLift.mk' ⟨(powerOverEquiv p x').symm sq'.lift, ?_, ?_⟩
    · refine (powerOverEquiv p x').injective ?_
      rw [powerOverEquiv_comp, Equiv.apply_symm_apply, sq'.fac_right]
    · refine (powerOverEquiv p x).injective ?_
      rw [powerOverEquiv_restrictOver, Equiv.apply_symm_apply, sq'.fac_left]

end Power

/-- Maps over a base saturated from monomorphisms of diagrams are monomorphisms. -/
theorem mono_left_of_llp_rlp {D : Type} [SmallCategory D] {B : Dᵒᵖ ⥤ SSet.{v}}
    (W : MorphismProperty (Over B)) [MorphismProperty.HasSmallObjectArgument.{v} W]
    (hW : ∀ ⦃x y : Over B⦄ (f : x ⟶ y), W f → Mono f.left) {x y : Over B} {f : x ⟶ y}
    (hf : W.rlp.llp f) : Mono f.left := by
  let M := MorphismProperty.monomorphisms (Dᵒᵖ ⥤ SSet.{v})
  let F := Over.forget B
  have : M.IsStableUnderCobaseChange := by
    change (MorphismProperty.monomorphisms (Dᵒᵖ ⥤ SSet.{v})).IsStableUnderCobaseChange
    rw [← MorphismProperty.functorCategory_monomorphisms]
    infer_instance
  rw [MorphismProperty.llp_rlp_of_hasSmallObjectArgument'] at hf
  obtain ⟨_, _, g, hr, hg⟩ := hf
  have hp : (MorphismProperty.coproducts.{v} W).pushouts ≤ M.inverseImage F := by
    rintro X Y g ⟨_, _, g', a, b, hg', sq⟩
    refine MorphismProperty.of_isPushout (P := M) (sq.map F) ?_
    rw [MorphismProperty.coproducts_iff] at hg'
    obtain ⟨J, ⟨X₁, X₂, c₁, c₂, h₁, h₂, φ, hφ⟩⟩ := hg'
    refine MorphismProperty.colimitsOfShape_le _ (MorphismProperty.colimitsOfShape.mk'
      (X₁ ⋙ F) (X₂ ⋙ F) _ _ (isColimitOfPreserves _ h₁) (isColimitOfPreserves _ h₂)
      (Functor.whiskerRight φ _) (fun j => hW _ (hφ j)) _ fun j => ?_)
    simp only [Functor.mapCocone_ι_app, Functor.whiskerRight_app, ← Functor.map_comp,
      IsColimit.fac, NatTrans.comp_app]
  have : PreservesWellOrderContinuousOfShape W.smallObjectκ.ord.ToType F :=
    ⟨fun _ _ => inferInstance⟩
  obtain ⟨hg'⟩ := MorphismProperty.transfiniteCompositionsOfShape_monotone _ hp _ hg
  exact MorphismProperty.of_retract (P := M) (g := F.map g) (hr.map F)
    (MorphismProperty.transfiniteCompositionsOfShape_le M _ _ hg'.map.mem)

/-- **Factorisation over a base.** For a small family of maps over `B` every map to `B` factors
through one along which all lifting problems of the family are solved, by a monomorphism if the
family consists of monomorphisms, along which restriction of maps over `B` is a trivial fibration
into every map that has this property for the family. -/
theorem exists_factorization_over {D : Type} [SmallCategory D] {B X : Dᵒᵖ ⥤ SSet.{v}} (b : X ⟶ B)
    {σ : Type v} {S T : σ → Dᵒᵖ ⥤ SSet.{v}} (g : ∀ i, S i ⟶ T i) (bT : ∀ i, T i ⟶ B)
    [∀ i, Mono (g i)] :
    ∃ (Z : Dᵒᵖ ⥤ SSet.{v}) (η : X ⟶ Z) (q : Z ⟶ B) (w : η ≫ q = b), Mono η ∧
      (∀ i (a : S i ⟶ Z), a ≫ q = g i ≫ bT i → ∃ l, g i ≫ l = a ∧ l ≫ q = bT i) ∧
      ∀ {E : Dᵒᵖ ⥤ SSet.{v}} (p : E ⟶ B),
        (∀ i, (MorphismProperty.monomorphisms SSet.{v}).rlp (restrictOver p (g i) rfl :
          mapsOver p (bT i) ⟶ mapsOver p (g i ≫ bT i))) →
        (MorphismProperty.monomorphisms SSet.{v}).rlp (restrictOver p η w) := by
  have : IsLocallyPresentable.{v} (SimplexCategoryᵒᵖ ⥤ Type v) :=
    isLocallyPresentable_smallDiagrams SimplexCategory (Type v)
  have : IsLocallyPresentable.{v} (Dᵒᵖ ⥤ SSet.{v}) :=
    isLocallyPresentable_smallDiagrams D (SimplexCategoryᵒᵖ ⥤ Type v)
  let A : σ → Over B := fun i => Over.mk (g i ≫ bT i)
  let A' : σ → Over B := fun i => Over.mk (bT i)
  let f : ∀ i, A i ⟶ A' i := fun i => Over.homMk (g i) rfl
  let W := MorphismProperty.ofHoms f
  have := hasSmallObjectArgument_over f
  let data := MorphismProperty.factorizationData W.rlp.llp W.rlp
    (Over.homMk b : Over.mk b ⟶ Over.mk (𝟙 B))
  let q : data.Z.left ⟶ B := data.Z.hom
  have hp : data.p.left = q := by
    have := Over.w data.p
    simpa using this
  refine ⟨data.Z.left, data.i.left, q, Over.w data.i, ?_, fun i a ha => ?_, fun {E} p hgen => ?_⟩
  · refine mono_left_of_llp_rlp W ?_ data.hi
    rintro _ _ _ ⟨i⟩
    exact inferInstanceAs (Mono (g i))
  · have := data.hp (f i) ⟨i⟩
    have sq : CommSq (Over.homMk a ha : A i ⟶ data.Z) (f i) data.p
        (Over.homMk (bT i) : A' i ⟶ Over.mk (𝟙 B)) :=
      ⟨Over.OverMorphism.ext (by
        change a ≫ data.p.left = g i ≫ bT i
        rw [hp, ha])⟩
    refine ⟨sq.lift.left, congrArg CommaMorphism.left sq.fac_left, ?_⟩
    have h := congrArg CommaMorphism.left sq.fac_right
    change sq.lift.left ≫ data.p.left = bT i at h
    rwa [hp] at h
  · intro K L i hi
    refine (hasLiftingProperty_restrictOver_iff i data.i).2 (data.hi _ ?_)
    rintro _ _ _ ⟨j⟩
    exact (hasLiftingProperty_restrictOver_iff i (f j)).1 (hgen j i hi)

end HigherFusion.Condensation
