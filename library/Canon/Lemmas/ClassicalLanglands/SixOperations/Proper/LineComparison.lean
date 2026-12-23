import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.PointComparison
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.ProjectiveLineChart

/-!
# Proper schemes whose projections have `f_! ≅ f_*`

The proper smooth schemes all whose projections `Q × Y ⟶ Y` have isomorphic direct images are
closed under products, and contain the projective line as soon as each `P¹ × Y ⟶ Y` has them.

## Main definitions

* `ClassicalLanglands.ProperComparison.Operations.IsComparable`

## Main results

* `ClassicalLanglands.ProperComparison.Operations.isComparable_projectiveLine`
* `ClassicalLanglands.ProperComparison.Operations.IsComparable.prod`
-/

universe u v w

open CategoryTheory Limits Pretriangulated AlgebraicGeometry

noncomputable section

namespace ClassicalLanglands.ProperComparison

variable {k : Type u} [Field k]

/-- The projective line as a smooth variety. -/
def lineVariety : SmoothVariety k :=
  ⟨Over.mk (projectiveLine k).hom, inferInstanceAs (Smooth (projectiveLine k).hom),
    inferInstanceAs (IsSeparated (projectiveLine k).hom),
    inferInstanceAs (QuasiCompact (projectiveLine k).hom)⟩

/-- A proper smooth scheme as a smooth variety. -/
def properVariety {Q : Scheme.{u}} (t : Q ⟶ Spec (.of k)) [Smooth t] [IsProper t] :
    SmoothVariety k :=
  ⟨Over.mk t, inferInstanceAs (Smooth t), inferInstanceAs (IsSeparated t),
    inferInstanceAs (QuasiCompact t)⟩

namespace Operations

variable {H : SmoothVariety k → Type v} [∀ X, Category.{w} (H X)] [∀ X, HasShift (H X) ℤ]
  [∀ X, HasZeroObject (H X)] [∀ X, Preadditive (H X)]
  [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive] [∀ X, Pretriangulated (H X)] (O : Operations H)
  {X Y Z : SmoothVariety k}

/-- Isomorphic direct images compose. -/
theorem nonempty_bangIsoPush_comp (f : X ⟶ Y) (g : Y ⟶ Z) {h : X ⟶ Z} (e : f ≫ g = h)
    (hf : Nonempty (O.bang f ≅ O.push f)) (hg : Nonempty (O.bang g ≅ O.push g)) :
    Nonempty (O.bang h ≅ O.push h) :=
  ⟨(O.nonempty_bangComp_eq f g e).some.symm ≪≫ Functor.isoWhiskerRight hf.some _ ≪≫
    Functor.isoWhiskerLeft _ hg.some ≪≫ (O.nonempty_pushComp_eq f g e).some⟩

/-- A proper smooth scheme over the field all whose projections have isomorphic direct images. -/
def IsComparable ⦃Q : Scheme.{u}⦄ (t : Q ⟶ Spec (.of k)) : Prop :=
  Smooth t ∧ IsProper t ∧ ∀ ⦃V Y : SmoothVariety k⦄ (q : V ⟶ Y) (r : V.obj.left ⟶ Q),
    IsPullback r (toSchemeHom q) t Y.obj.hom → Nonempty (O.bang q ≅ O.push q)

/-- The projective line is comparable when each of its projections has isomorphic direct
images. -/
theorem isComparable_projectiveLine
    (hline : ∀ Y : SmoothVariety k, Nonempty
      (O.bang (pullbackSnd (toPoint lineVariety) (toPoint Y)) ≅
        O.push (pullbackSnd (toPoint lineVariety) (toPoint Y)))) :
    O.IsComparable (projectiveLine k).hom := by
  refine ⟨inferInstance, inferInstance, fun V Y q r h => ?_⟩
  let r' : V ⟶ lineVariety := ObjectProperty.homMk (Over.homMk r (h.w.trans (Over.w q.hom)))
  obtain ⟨e, he₁, he₂⟩ := exists_lift (toPoint lineVariety) (toPoint Y) r' q
    (ObjectProperty.hom_ext _ (Over.OverMorphism.ext h.w))
  have : IsIso (toSchemeHom e) := by
    have h' := isPullback_pullbackVariety (toPoint lineVariety) (toPoint Y)
    have he : toSchemeHom e = (h.isoIsPullback _ _ h').hom := h'.hom_ext
      ((congrArg toSchemeHom he₁).trans (h.isoIsPullback_hom_fst _ _ h').symm)
      ((congrArg toSchemeHom he₂).trans (h.isoIsPullback_hom_snd _ _ h').symm)
    rw [he]
    infer_instance
  exact O.nonempty_bangIsoPush_comp e _ he₂ (O.bangIsoPush_of_isClosedImmersion e) (hline Y)

/-- **Comparable schemes are closed under products.** -/
theorem IsComparable.prod {Q R : Scheme.{u}} {q : Q ⟶ Spec (.of k)} {r : R ⟶ Spec (.of k)}
    (hq : O.IsComparable q) (hr : O.IsComparable r) :
    O.IsComparable (pullback.fst q r ≫ q) := by
  obtain ⟨_, _, hQ⟩ := hq
  obtain ⟨_, _, hR⟩ := hr
  refine ⟨inferInstance, inferInstance, fun V Y p s h => ?_⟩
  let Qv := properVariety q
  let s' : V ⟶ Qv := ObjectProperty.homMk (Over.homMk (s ≫ pullback.fst q r)
    ((Category.assoc _ _ _).trans (h.w.trans (Over.w p.hom))))
  obtain ⟨e, he₁, he₂⟩ := exists_lift (toPoint Qv) (toPoint Y) s' p
    (ObjectProperty.hom_ext _ (Over.OverMorphism.ext ((Category.assoc _ _ _).trans h.w)))
  have h₁ : IsPullback (toSchemeHom (pullbackFst (toPoint Qv) (toPoint Y)))
      (toSchemeHom (pullbackSnd (toPoint Qv) (toPoint Y))) q Y.obj.hom :=
    isPullback_pullbackVariety (toPoint Qv) (toPoint Y)
  have h₂ : IsPullback s (toSchemeHom e) (pullback.fst q r)
      (toSchemeHom (pullbackFst (toPoint Qv) (toPoint Y))) := by
    refine IsPullback.of_bot ?_ (congrArg toSchemeHom he₁).symm h₁
    rw [show toSchemeHom e ≫ toSchemeHom (pullbackSnd (toPoint Qv) (toPoint Y)) = toSchemeHom p
      from congrArg toSchemeHom he₂]
    exact h
  have h₃ := h₂.paste_horiz (IsPullback.of_hasPullback q r).flip
  have hw : toSchemeHom (pullbackFst (toPoint Qv) (toPoint Y)) ≫ q =
      (pullbackVariety (toPoint Qv) (toPoint Y)).obj.hom := h₁.w
  exact O.nonempty_bangIsoPush_comp e _ he₂ (hR e _ (hw ▸ h₃)) (hQ _ _ h₁)

end Operations

end ClassicalLanglands.ProperComparison
