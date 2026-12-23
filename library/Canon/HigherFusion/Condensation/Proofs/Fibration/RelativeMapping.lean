import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.Injective
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Classes
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Invariance
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.BaseChange
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Lifting

/-!
# Restriction of mapping spaces relative to a map of targets

For a map `p : E ⟶ B` of diagrams of simplicial sets and a map `f : X ⟶ X'` the relative
restriction sends a map `X' ⟶ E` to its image in `B` and its restriction along `f`. It lifts
against a map `i` of simplicial sets as soon as the pushout-product of `f` and `i` lifts against
`p`, and exactly when `f` lifts against the corresponding map of cotensors of `p`. So the maps
along which it is a trivial fibration compose and are closed under cobase change; over an
injective fibration with injectively fibrant target they also cancel from the left among
monomorphisms.

## Main definitions

* `HigherFusion.Condensation.relativeRestriction p f`: the map of mapping spaces.
* `HigherFusion.Condensation.RestrictsTrivially p f`: it is a trivial fibration.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc
  pullback.lift_snd_assoc

universe u

namespace HigherFusion.Condensation

open Canon

variable {J : Type} [SmallCategory J] {E B X X' X'' : J ⥤ SSet.{u}} {K L : SSet.{u}}
  (p : E ⟶ B)

/-- Composition of maps into mapping spaces corresponds to composition with the map of
cotensors. -/
theorem cotensorEquiv_postcomp (ψ : K ⟶ mapSpace X E) :
    mapSpace.cotensorEquiv K (ψ ≫ mapSpace.postcomp X p) =
      mapSpace.cotensorEquiv K ψ ≫ Functor.whiskerRight p (ihom K) := by
  ext j : 2
  change curry ((β_ K (X.obj j)).hom ≫ (mapSpace.homEquiv ψ).app j ≫ p.app j) =
    curry ((β_ K (X.obj j)).hom ≫ (mapSpace.homEquiv ψ).app j) ≫ (ihom K).map (p.app j)
  rw [← curry_natural_right, Category.assoc]

/-- Composition and restriction of mapping spaces commute. -/
theorem postcomp_precomp (f : X ⟶ X') :
    mapSpace.postcomp X' p ≫ mapSpace.precomp f B =
      mapSpace.precomp f E ≫ mapSpace.postcomp X p := by
  ext l φ
  exact (Category.assoc _ _ _).symm

/-- A map out of `X'` into `E` goes to its image in `B` and its restriction along `f`. -/
noncomputable def relativeRestriction (f : X ⟶ X') :
    mapSpace X' E ⟶ pullback (mapSpace.precomp f B) (mapSpace.postcomp X p) :=
  pullback.lift (mapSpace.postcomp X' p) (mapSpace.precomp f E) (postcomp_precomp p f)

/-- The image in the base of the relative restriction. -/
@[reassoc (attr := simp)]
theorem relativeRestriction_fst (f : X ⟶ X') :
    relativeRestriction p f ≫ pullback.fst _ _ = mapSpace.postcomp X' p :=
  pullback.lift_fst _ _ _

/-- The restriction in the relative restriction. -/
@[reassoc (attr := simp)]
theorem relativeRestriction_snd (f : X ⟶ X') :
    relativeRestriction p f ≫ pullback.snd _ _ = mapSpace.precomp f E :=
  pullback.lift_snd _ _ _

/-- The cotensors of `p` by the two ends of a map of simplicial sets, compared. -/
noncomputable def cotensorComparison (i : K ⟶ L) :
    E ⋙ ihom L ⟶ pullback (Functor.whiskerLeft B (MonoidalClosed.pre i))
      (Functor.whiskerRight p (ihom K)) :=
  pullback.lift (Functor.whiskerRight p (ihom L)) (Functor.whiskerLeft E (MonoidalClosed.pre i))
    (by ext j : 2; exact ((MonoidalClosed.pre i).naturality (p.app j)))

/-- The relative restriction lifts against `i` when the pushout-product lifts against `p`. -/
theorem hasLiftingProperty_relativeRestriction_of_box (f : X ⟶ X') (i : K ⟶ L)
    (h : HasLiftingProperty (mapSpace.box f i) p) :
    HasLiftingProperty i (relativeRestriction p f) := by
  refine ⟨fun {u v} sq => ?_⟩
  have h₁ : u ≫ mapSpace.postcomp X' p = i ≫ v ≫ pullback.fst _ _ := by
    rw [← relativeRestriction_fst p f, ← Category.assoc, sq.w, Category.assoc]
  have h₂ : u ≫ mapSpace.precomp f E = i ≫ v ≫ pullback.snd _ _ := by
    rw [← relativeRestriction_snd p f, ← Category.assoc, sq.w, Category.assoc]
  have hp : ∀ {Y : J ⥤ SSet.{u}} {M : SSet.{u}} (ψ : M ⟶ mapSpace Y E),
      mapSpace.homEquiv (ψ ≫ mapSpace.postcomp Y p) = mapSpace.homEquiv ψ ≫ p := fun ψ => by
    ext j : 2
    rfl
  let t : mapSpace.boxObj f i ⟶ E :=
    pushout.desc (mapSpace.homEquiv (v ≫ pullback.snd _ _)) (mapSpace.homEquiv u)
      (by rw [← mapSpace.homEquiv_comp, ← h₂, mapSpace.homEquiv_precomp])
  have sq' : CommSq t (mapSpace.box f i) p (mapSpace.homEquiv (v ≫ pullback.fst _ _)) := ⟨by
    refine pushout.hom_ext ?_ ?_
    · rw [pushout.inl_desc_assoc, mapSpace.box, pushout.inl_desc_assoc, ← hp,
        ← mapSpace.homEquiv_precomp, Category.assoc, Category.assoc, pullback.condition]
    · rw [pushout.inr_desc_assoc, mapSpace.box, pushout.inr_desc_assoc, ← hp, h₁,
        mapSpace.homEquiv_comp]⟩
  have hl := sq'.fac_left
  refine CommSq.HasLift.mk' ⟨mapSpace.homEquiv.symm sq'.lift, mapSpace.homEquiv.injective ?_,
    pullback.hom_ext (mapSpace.homEquiv.injective ?_) (mapSpace.homEquiv.injective ?_)⟩
  · rw [mapSpace.homEquiv_comp, Equiv.apply_symm_apply]
    have := pushout.inr _ _ ≫= hl
    simp only [t, mapSpace.box, pushout.inr_desc_assoc, pushout.inr_desc] at this
    exact this
  · rw [Category.assoc, relativeRestriction_fst, hp, Equiv.apply_symm_apply]
    exact sq'.fac_right
  · rw [Category.assoc, relativeRestriction_snd, mapSpace.homEquiv_precomp,
      Equiv.apply_symm_apply]
    have := pushout.inl _ _ ≫= hl
    simp only [t, mapSpace.box, pushout.inl_desc_assoc, pushout.inl_desc] at this
    exact this

/-- The relative restriction along `f` lifts against `i` exactly when `f` lifts against the
comparison of cotensors along `i`. -/
theorem hasLiftingProperty_relativeRestriction_iff (f : X ⟶ X') (i : K ⟶ L) :
    HasLiftingProperty i (relativeRestriction p f) ↔
      HasLiftingProperty f (cotensorComparison p i) := by
  constructor
  · intro h
    refine ⟨fun {t b} sq => ?_⟩
    have hb₁ : t ≫ Functor.whiskerRight p (ihom L) = f ≫ b ≫ pullback.fst _ _ := by
      rw [← Category.assoc f, ← sq.w, Category.assoc, cotensorComparison, pullback.lift_fst]
    have hb₂ : t ≫ Functor.whiskerLeft E (MonoidalClosed.pre i) = f ≫ b ≫ pullback.snd _ _ := by
      rw [← Category.assoc f, ← sq.w, Category.assoc, cotensorComparison, pullback.lift_snd]
    let v : L ⟶ pullback (mapSpace.precomp f B) (mapSpace.postcomp X p) :=
      pullback.lift ((mapSpace.cotensorEquiv L).symm (b ≫ pullback.fst _ _))
        ((mapSpace.cotensorEquiv L).symm t) ((mapSpace.cotensorEquiv L).injective (by
          rw [mapSpace.cotensorEquiv_precomp, cotensorEquiv_postcomp, Equiv.apply_symm_apply,
            Equiv.apply_symm_apply, hb₁]))
    have sq' : CommSq ((mapSpace.cotensorEquiv K).symm (b ≫ pullback.snd _ _)) i
        (relativeRestriction p f) v := ⟨by
      refine pullback.hom_ext ((mapSpace.cotensorEquiv K).injective ?_)
        ((mapSpace.cotensorEquiv K).injective ?_)
      · rw [Category.assoc, Category.assoc, relativeRestriction_fst, cotensorEquiv_postcomp,
          mapSpace.cotensorEquiv_comp]
        simp only [v, pullback.lift_fst, Equiv.apply_symm_apply, Category.assoc,
          pullback.condition]
      · rw [Category.assoc, Category.assoc, relativeRestriction_snd,
          mapSpace.cotensorEquiv_precomp, mapSpace.cotensorEquiv_comp]
        simp only [v, pullback.lift_snd, Equiv.apply_symm_apply, hb₂]⟩
    refine CommSq.HasLift.mk' ⟨mapSpace.cotensorEquiv L sq'.lift, ?_, pullback.hom_ext ?_ ?_⟩
    · rw [← mapSpace.cotensorEquiv_precomp, ← relativeRestriction_snd p f, sq'.fac_right_assoc]
      simp only [v, pullback.lift_snd, Equiv.apply_symm_apply]
    · rw [Category.assoc, cotensorComparison, pullback.lift_fst, ← cotensorEquiv_postcomp,
        ← relativeRestriction_fst p f, sq'.fac_right_assoc]
      simp only [v, pullback.lift_fst, Equiv.apply_symm_apply]
    · rw [Category.assoc, cotensorComparison, pullback.lift_snd, ← mapSpace.cotensorEquiv_comp,
        sq'.fac_left, Equiv.apply_symm_apply]
  · intro h
    refine ⟨fun {u v} sq => ?_⟩
    have h₁ : u ≫ mapSpace.postcomp X' p = i ≫ v ≫ pullback.fst _ _ := by
      rw [← relativeRestriction_fst p f, ← Category.assoc, sq.w, Category.assoc]
    have h₂ : u ≫ mapSpace.precomp f E = i ≫ v ≫ pullback.snd _ _ := by
      rw [← relativeRestriction_snd p f, ← Category.assoc, sq.w, Category.assoc]
    let b := pullback.lift (f := Functor.whiskerLeft B (MonoidalClosed.pre i))
      (g := Functor.whiskerRight p (ihom K))
      (mapSpace.cotensorEquiv L (v ≫ pullback.fst _ _)) (mapSpace.cotensorEquiv K u)
      (by rw [← mapSpace.cotensorEquiv_comp, ← h₁, cotensorEquiv_postcomp])
    have sq' : CommSq (mapSpace.cotensorEquiv L (v ≫ pullback.snd _ _)) f
        (cotensorComparison p i) b := ⟨by
      refine pullback.hom_ext ?_ ?_
      · simp only [b, cotensorComparison, Category.assoc, pullback.lift_fst,
          ← cotensorEquiv_postcomp, ← mapSpace.cotensorEquiv_precomp, pullback.condition]
      · simp only [b, cotensorComparison, Category.assoc, pullback.lift_snd,
          ← mapSpace.cotensorEquiv_comp, ← mapSpace.cotensorEquiv_precomp, h₂]⟩
    refine CommSq.HasLift.mk' ⟨(mapSpace.cotensorEquiv L).symm sq'.lift,
      (mapSpace.cotensorEquiv K).injective ?_, pullback.hom_ext
        ((mapSpace.cotensorEquiv L).injective ?_) ((mapSpace.cotensorEquiv L).injective ?_)⟩
    · have := sq'.fac_right =≫ pullback.snd _ _
      simp only [b, cotensorComparison, Category.assoc, pullback.lift_snd] at this
      rw [mapSpace.cotensorEquiv_comp, Equiv.apply_symm_apply]
      exact this
    · have := sq'.fac_right =≫ pullback.fst _ _
      simp only [b, cotensorComparison, Category.assoc, pullback.lift_fst] at this
      rw [Category.assoc, relativeRestriction_fst, cotensorEquiv_postcomp,
        Equiv.apply_symm_apply]
      exact this
    · rw [Category.assoc, relativeRestriction_snd, mapSpace.cotensorEquiv_precomp,
        Equiv.apply_symm_apply]
      exact sq'.fac_left

/-- Relative restriction along `f` is a trivial fibration. -/
def RestrictsTrivially (f : X ⟶ X') : Prop :=
  (MorphismProperty.monomorphisms SSet.{u}).rlp (relativeRestriction p f)

/-- The maps along which relative restriction is a trivial fibration, as lifting conditions. -/
theorem restrictsTrivially_iff (f : X ⟶ X') :
    RestrictsTrivially p f ↔ ∀ ⦃K L : SSet.{u}⦄ (i : K ⟶ L), Mono i →
      HasLiftingProperty f (cotensorComparison p i) :=
  ⟨fun h _ _ i hi => (hasLiftingProperty_relativeRestriction_iff p f i).1 (h i hi),
    fun h _ _ i hi => (hasLiftingProperty_relativeRestriction_iff p f i).2 (h i hi)⟩

variable {p}

/-- The maps along which relative restriction is trivial compose. -/
theorem RestrictsTrivially.comp {f : X ⟶ X'} {g : X' ⟶ X''} (hf : RestrictsTrivially p f)
    (hg : RestrictsTrivially p g) : RestrictsTrivially p (f ≫ g) :=
  (restrictsTrivially_iff p _).2 fun _ _ i hi => by
    have := (restrictsTrivially_iff p f).1 hf i hi
    have := (restrictsTrivially_iff p g).1 hg i hi
    infer_instance

/-- They are closed under cobase change. -/
theorem RestrictsTrivially.of_isPushout {P Q R S : J ⥤ SSet.{u}} {a : P ⟶ Q} {b : P ⟶ R}
    {c : Q ⟶ S} {d : R ⟶ S} (sq : IsPushout a b c d) (ha : RestrictsTrivially p b) :
    RestrictsTrivially p c :=
  (restrictsTrivially_iff p _).2 fun _ _ i hi => by
    have := (restrictsTrivially_iff p b).1 ha i hi
    exact sq.hasLiftingProperty _

/-- They are closed under retracts. -/
theorem RestrictsTrivially.of_retract {Y Y' : J ⥤ SSet.{u}} {f : X ⟶ X'} {g : Y ⟶ Y'}
    (h : RetractArrow f g) (hg : RestrictsTrivially p g) : RestrictsTrivially p f :=
  (restrictsTrivially_iff p _).2 fun _ _ i hi => by
    have := (restrictsTrivially_iff p g).1 hg i hi
    exact h.leftLiftingProperty _

/-- Relative restriction along a monomorphism is a Kan fibration over an injective fibration. -/
theorem fibration_relativeRestriction (hp : IsInjectiveFibration p) (f : X ⟶ X') [Mono f] :
    Fibration (relativeRestriction p f) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro K L i hi
  have := fun j => Canon.mono_of_anodyneExtensions
    (mapSpace.anodyneExtensions_box_app f hi j)
  exact hasLiftingProperty_relativeRestriction_of_box p f i (hp _ (NatTrans.mono_of_mono_app _)
    fun j => .of_anodyne (mapSpace.anodyneExtensions_box_app f hi j))

/-- Relative restriction along a monomorphism which is a levelwise weak equivalence is trivial
over an injective fibration. -/
theorem RestrictsTrivially.of_levelwise (hp : IsInjectiveFibration p) {f : X ⟶ X'} [Mono f]
    (hf : IsLevelwiseWeakEquivalence f) : RestrictsTrivially p f := fun _ _ i hi =>
  have : Mono i := hi
  hasLiftingProperty_relativeRestriction_of_box p f i
    (hp _ (mapSpace.mono_box f i) (mapSpace.isLevelwiseWeakEquivalence_box hf i))

section Fibrant

variable (hp : IsInjectiveFibration p) (hB : IsInjectivelyFibrant B)

include hp hB

/-- The target of the relative restriction along a monomorphism is a Kan complex. -/
theorem kanComplex_pullback_relativeRestriction (f : X ⟶ X') [Mono f] :
    SSet.KanComplex (pullback (mapSpace.precomp f B) (mapSpace.postcomp X p)) := by
  have := hp.fibration_postcomp X
  have := mapSpace.kanComplex (X := X') hB
  have := fibration_pullback_fst (mapSpace.precomp f B) (mapSpace.postcomp X p)
  exact isFibrant_of_fibration (pullback.fst (mapSpace.precomp f B) (mapSpace.postcomp X p))

/-- Relative restriction along a monomorphism is trivial as soon as it is a weak equivalence. -/
theorem RestrictsTrivially.of_isWeakEquivalence {f : X ⟶ X'} [Mono f]
    (hf : IsWeakEquivalence (relativeRestriction p f)) : RestrictsTrivially p f := by
  have := kanComplex_pullback_relativeRestriction hp hB f
  have := fibration_relativeRestriction hp f
  exact hf.rlp_of_fibration

/-- Among monomorphisms they cancel from the left. -/
theorem RestrictsTrivially.of_comp {f : X ⟶ X'} {g : X' ⟶ X''} [Mono g]
    (hf : RestrictsTrivially p f) (hfg : RestrictsTrivially p (f ≫ g)) :
    RestrictsTrivially p g := by
  let r : pullback (mapSpace.precomp g B) (mapSpace.postcomp X' p) ⟶
      pullback (mapSpace.precomp (f ≫ g) B) (mapSpace.postcomp X p) :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ mapSpace.precomp f E) (by
      rw [mapSpace.precomp_comp, pullback.condition_assoc, postcomp_precomp, Category.assoc])
  let q : pullback (mapSpace.precomp (f ≫ g) B) (mapSpace.postcomp X p) ⟶
      pullback (mapSpace.precomp f B) (mapSpace.postcomp X p) :=
    pullback.lift (pullback.fst _ _ ≫ mapSpace.precomp g B) (pullback.snd _ _) (by
      rw [Category.assoc, ← mapSpace.precomp_comp, pullback.condition])
  have hq : IsPullback q (pullback.fst _ _) (pullback.fst _ _) (mapSpace.precomp g B) := by
    refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _)
      (IsPullback.of_hasPullback (mapSpace.precomp f B) (mapSpace.postcomp X p)).flip
    simp only [q, pullback.lift_snd, ← mapSpace.precomp_comp]
    exact (IsPullback.of_hasPullback (mapSpace.precomp (f ≫ g) B) (mapSpace.postcomp X p)).flip
  have hr : IsPullback (pullback.snd _ _) r (relativeRestriction p f) q := by
    refine IsPullback.of_bot ?_ (pullback.hom_ext ?_ ?_) hq
    · simp only [r, pullback.lift_fst, relativeRestriction_fst]
      exact (IsPullback.of_hasPullback _ _).flip
    · simp only [r, q, Category.assoc, relativeRestriction_fst, pullback.lift_fst,
        pullback.lift_fst_assoc, pullback.condition]
    · simp only [r, q, Category.assoc, relativeRestriction_snd, pullback.lift_snd]
  have e : relativeRestriction p g ≫ r = relativeRestriction p (f ≫ g) := by
    refine pullback.hom_ext ?_ ?_
    · simp [r]
    · simp [r, mapSpace.precomp_comp]
  refine of_isWeakEquivalence hp hB ((IsWeakEquivalence.comp_iff_left (.of_rlp
    (MorphismProperty.of_isPullback hr hf))).1 ?_)
  rw [e]
  exact .of_rlp hfg

end Fibrant

end HigherFusion.Condensation
