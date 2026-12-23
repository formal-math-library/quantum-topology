import Canon.Lemmas.ComplementaryLemmas.GeneralizedEllipticCurve.OverCover
import Mathlib.AlgebraicGeometry.Morphisms.IsIso

/-!
# Two copies of a scheme glued along open subschemes

For two open immersions `f g : W ⟶ U` over `S`, the scheme `TwoCharts.glue f g` is two copies of
`U` glued along `W`.
-/

universe v u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

noncomputable section

namespace ComplementaryLemmas

section Pushout

variable {W X Y : Scheme.{u}} (f : W ⟶ X) (g : W ⟶ Y) [IsOpenImmersion f] [IsOpenImmersion g]

/-- The first scheme is open in the glued scheme. -/
theorem isOpenImmersion_pushout_inl : IsOpenImmersion (pushout.inl f g) :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (span f g) WalkingSpan.left))

/-- The second scheme is open in the glued scheme. -/
theorem isOpenImmersion_pushout_inr : IsOpenImmersion (pushout.inr f g) :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (span f g) WalkingSpan.right))

/-- Two schemes glued along open subschemes meet in the open subscheme. -/
theorem isPullback_pushout : IsPullback f g (pushout.inl f g) (pushout.inr f g) := by
  have := isOpenImmersion_pushout_inl f g
  have := isOpenImmersion_pushout_inr f g
  let φ : W ⟶ pullback (pushout.inl f g) (pushout.inr f g) := pullback.lift f g pushout.condition
  have hφ : φ ≫ pullback.fst _ _ = f := pullback.lift_fst _ _ _
  have : IsOpenImmersion (φ ≫ pullback.fst (pushout.inl f g) (pushout.inr f g)) := by
    rw [hφ]; infer_instance
  have : IsOpenImmersion φ := IsOpenImmersion.of_comp φ (pullback.fst _ _)
  have hs : Function.Surjective φ := fun p => by
    have hp : pushout.inl f g (pullback.fst (pushout.inl f g) (pushout.inr f g) p) =
        pushout.inr f g (pullback.snd (pushout.inl f g) (pushout.inr f g) p) := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition]
    obtain ⟨k, fi, fj, w, h₁, h₂⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff (span f g)
      (i := WalkingSpan.left) (j := WalkingSpan.right)).1 hp
    rcases fi with _ | _
    · nomatch fj
    · exact ⟨w, (pullback.fst (pushout.inl f g) (pushout.inr f g)).isOpenEmbedding.injective
        ((congrArg (fun e : W ⟶ X => e w) hφ).trans h₁)⟩
  have : IsIso φ := (isIso_iff_isOpenImmersion_and_surjective φ).2 ⟨inferInstance, ⟨hs⟩⟩
  exact IsPullback.of_iso_pullback ⟨pushout.condition⟩ (asIso φ) hφ (pullback.lift_snd _ _ _)

end Pushout

namespace TwoCharts

variable {S : Scheme.{u}} {W U : Over S} (f g : W ⟶ U)
  [IsOpenImmersion f.left] [IsOpenImmersion g.left]

/-- Two copies of `U` glued along `W`. -/
def glue : Over S :=
  Over.mk (pushout.desc U.hom U.hom ((Over.w f).trans (Over.w g).symm) :
    pushout f.left g.left ⟶ S)

/-- The two charts of the glued scheme. -/
def chart : Bool → (U ⟶ glue f g)
  | false => Over.homMk (pushout.inl f.left g.left) (pushout.inl_desc _ _ _)
  | true => Over.homMk (pushout.inr f.left g.left) (pushout.inr_desc _ _ _)

/-- The charts agree on `W`. -/
@[reassoc]
theorem condition : f ≫ chart f g false = g ≫ chart f g true :=
  Over.OverMorphism.ext pushout.condition

/-- The charts are an open cover. -/
theorem isOverCover_chart : IsOverCover (chart f g) where
  isOpenImmersion
    | false => isOpenImmersion_pushout_inl f.left g.left
    | true => isOpenImmersion_pushout_inr f.left g.left
  exists_eq x := by
    obtain ⟨i, y, hy⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (span f.left g.left) x
    match i with
    | none =>
      refine ⟨false, f.left y, ?_⟩
      rw [← hy, ← colimit.w (span f.left g.left) WalkingSpan.Hom.fst]
      rfl
    | some .left => exact ⟨false, y, hy⟩
    | some .right => exact ⟨true, y, hy⟩

/-- The charts are injective on points. -/
theorem mono_chart (b : Bool) : Mono (chart f g b) :=
  have := (isOverCover_chart f g).isOpenImmersion b
  (Over.forget S).mono_of_mono_map (inferInstanceAs (Mono (chart f g b).left))

/-- The charts meet in `W`. -/
theorem exists_of_chart_eq {T : Over S} {a b : T ⟶ U}
    (h : a ≫ chart f g false = b ≫ chart f g true) : ∃ w : T ⟶ W, w ≫ f = a ∧ w ≫ g = b := by
  have hp := isPullback_pushout f.left g.left
  have h' : a.left ≫ pushout.inl f.left g.left = b.left ≫ pushout.inr f.left g.left :=
    congrArg CommaMorphism.left h
  refine ⟨Over.homMk (hp.lift a.left b.left h') ?_, Over.OverMorphism.ext (hp.lift_fst _ _ h'),
    Over.OverMorphism.ext (hp.lift_snd _ _ h')⟩
  rw [← Over.w f, hp.lift_fst_assoc, Over.w]

end TwoCharts

end ComplementaryLemmas
