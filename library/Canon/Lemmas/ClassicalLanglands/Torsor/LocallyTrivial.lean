/-
Actions that are locally trivial along flat covers are torsors.
-/
import Canon.ClassicalLanglands.Torsor
import Canon.Lemmas.AlgebraicGeometry.EffectiveDescent.Properties
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent

/-!
# A locally trivial action is a torsor

Let `G` be a group scheme, flat and locally of finite presentation over the base. A scheme over
`Y` with an action of `G` along the fibres that becomes the trivial torsor after a faithfully flat
cover of `Y`, quasi-compact or locally of finite presentation, has faithfully flat projection of
finite presentation and simply transitive action: each of these descends along the cover.

## Main results

* `AlgebraicGeometry.SchemeTorsor.exists_of_locallyTrivial`: for the fppf topology.
* `AlgebraicGeometry.SchemeTorsor.exists_of_trivial_quasiCompact`: for a faithfully flat
  quasi-compact cover.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits MorphismProperty
open scoped MonObj

namespace AlgebraicGeometry.SchemeTorsor

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
  {Y Y' P : Over B} {proj : P ⟶ Y} {a : GrpObj.RightAction G P} {q : Y' ⟶ Y}

set_option backward.isDefEq.respectTransparency.types false in
/-- An action along the fibres of `P → Y` whose inverse image along a cover of `Y` is the trivial
torsor is the action of a torsor on `Y`, for a class `W` of covers along which the conditions on a
torsor descend. -/
theorem exists_of_trivial_cover (W : MorphismProperty Scheme.{u}) [W.IsStableUnderBaseChange]
    [DescendsAlong @Flat W] [DescendsAlong @Surjective W]
    [DescendsAlong @LocallyOfFinitePresentation W] [DescendsAlong (isomorphisms Scheme.{u}) W]
    (ha : a.act ≫ proj = fst P G ≫ proj) (hq : W q.left) (t : Y' ⊗ G ⟶ P)
    (ht : IsPullback t (fst Y' G) proj q)
    (hta : (trivialAction G Y').act ≫ t = lift (fst (Y' ⊗ G) G ≫ t) (snd (Y' ⊗ G) G) ≫ a.act) :
    ∃ (T : SchemeTorsor G Y) (e : T.tot ≅ P),
      e.hom ≫ proj = T.proj ∧ T.act ≫ e.hom = lift (fst _ _ ≫ e.hom) (snd _ _) ≫ a.act := by
  have ht' : IsPullback (fst Y' G).left t.left q.left proj.left := (ht.map (Over.forget B)).flip
  have hflat : Flat proj.left :=
    MorphismProperty.of_isPullback_of_descendsAlong (P := @Flat) ht' hq (flat_trivialProj G Y')
  have hsurj : Surjective proj.left :=
    MorphismProperty.of_isPullback_of_descendsAlong (P := @Surjective) ht' hq
      (surjective_trivialProj G Y')
  have hlfp : LocallyOfFinitePresentation proj.left :=
    MorphismProperty.of_isPullback_of_descendsAlong (P := @LocallyOfFinitePresentation) ht' hq
      (by rw [Over.fst_left]; infer_instance)
  -- the shear map becomes the identity over the cover
  let V := Limits.pullback proj proj
  let θ : P ⊗ G ⟶ V := pullback.lift a.act (fst P G) ha
  let τ : (Y' ⊗ G) ⊗ G ⟶ P ⊗ G := lift (fst _ _ ≫ t) (snd _ _)
  have h₁ : IsPullback ((trivialAction G Y').act ≫ t) (fst (Y' ⊗ G) G) proj (fst Y' G ≫ q) :=
    (isPullback_trivialAction G Y').paste_horiz ht
  have hη : IsPullback (τ ≫ θ) (fst (Y' ⊗ G) G) (pullback.snd proj proj) t := by
    refine IsPullback.of_right ?_ ?_ (IsPullback.of_hasPullback proj proj)
    swap
    · simp only [τ, θ, Category.assoc, pullback.lift_snd, lift_fst]
    rw [Category.assoc, pullback.lift_fst, ← hta, ht.w]
    exact h₁
  have hV : IsPullback (τ ≫ θ) (fst (Y' ⊗ G) G ≫ fst Y' G) (pullback.snd proj proj ≫ proj) q :=
    hη.paste_vert ht
  have hbig : IsPullback τ (fst (Y' ⊗ G) G ≫ fst Y' G) (θ ≫ pullback.snd proj proj ≫ proj) q := by
    have h := (isPullback_map_fst t G).paste_vert ht
    rwa [← pullback.lift_snd a.act (fst P G) ha, Category.assoc] at h
  have htop : IsPullback τ (𝟙 ((Y' ⊗ G) ⊗ G)) θ (τ ≫ θ) :=
    IsPullback.of_bot (by rwa [Category.id_comp]) (by simp) hV
  have hη' : W (τ ≫ θ).left := MorphismProperty.of_isPullback (hV.map (Over.forget B)).flip hq
  have hθ : IsIso θ.left :=
    MorphismProperty.of_isPullback_of_descendsAlong (P := isomorphisms Scheme.{u})
      (htop.map (Over.forget B)).flip hη' (inferInstanceAs (IsIso ((Over.forget B).map (𝟙 _))))
  have : IsIso θ := have : IsIso ((Over.forget B).map θ) := hθ; isIso_of_reflects_iso θ (Over.forget B)
  refine ⟨{ tot := P, proj := proj, action := a, act_proj := ha,
            isPullback := ?_, flat := hflat, surjective := hsurj,
            locallyOfFinitePresentation := hlfp }, Iso.refl P, Category.id_comp _, by simp⟩
  exact IsPullback.of_iso_pullback ⟨ha⟩ (asIso θ) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

set_option backward.isDefEq.respectTransparency.types false in
/-- An action along the fibres of `P → Y` whose inverse image along an fppf cover of `Y` is the
trivial torsor is the action of a torsor on `Y`. -/
theorem exists_of_locallyTrivial (ha : a.act ≫ proj = fst P G ≫ proj) [Flat q.left]
    [Surjective q.left] [LocallyOfFinitePresentation q.left] (t : Y' ⊗ G ⟶ P)
    (ht : IsPullback t (fst Y' G) proj q)
    (hta : (trivialAction G Y').act ≫ t = lift (fst (Y' ⊗ G) G ≫ t) (snd (Y' ⊗ G) G) ≫ a.act) :
    ∃ (T : SchemeTorsor G Y) (e : T.tot ≅ P),
      e.hom ≫ proj = T.proj ∧ T.act ≫ e.hom = lift (fst _ _ ≫ e.hom) (snd _ _) ≫ a.act :=
  exists_of_trivial_cover (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) ha
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ t ht hta

set_option backward.isDefEq.respectTransparency.types false in
/-- An action along the fibres of `P → Y` whose inverse image along a faithfully flat quasi-compact
map to `Y` is the trivial torsor is the action of a torsor on `Y`. -/
theorem exists_of_trivial_quasiCompact (ha : a.act ≫ proj = fst P G ≫ proj) [Flat q.left]
    [Surjective q.left] [QuasiCompact q.left] (t : Y' ⊗ G ⟶ P)
    (ht : IsPullback t (fst Y' G) proj q)
    (hta : (trivialAction G Y').act ≫ t = lift (fst (Y' ⊗ G) G ≫ t) (snd (Y' ⊗ G) G) ≫ a.act) :
    ∃ (T : SchemeTorsor G Y) (e : T.tot ≅ P),
      e.hom ≫ proj = T.proj ∧ T.act ≫ e.hom = lift (fst _ _ ≫ e.hom) (snd _ _) ≫ a.act :=
  exists_of_trivial_cover (@Surjective ⊓ @Flat ⊓ @QuasiCompact) ha
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ t ht hta

end AlgebraicGeometry.SchemeTorsor
