import Canon.Lemmas.ComplementaryLemmas.StableHull.Fillers
import Canon.Lemmas.ComplementaryLemmas.StableHull.Lifting

/-!
# Exact functors out of filled marked simplicial sets

A functor of ∞-categories is exact if it keeps all zero objects and pushout squares. On a filled
marked simplicial set it suffices that it keeps the marked ones. By the small object argument every
marked simplicial set has a map to a filled one, and this map has the left lifting property against
the exact isofibrations of stable ∞-categories.

## Main results

* `ComplementaryLemmas.StableHull.isExactFunctor_iff`
* `ComplementaryLemmas.StableHull.IsFilled.isExactFigure_map`
* `ComplementaryLemmas.StableHull.exists_relative_hull`
-/

universe u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory Simplicial SSet
  InfinityCat

noncomputable section

namespace ComplementaryLemmas.StableHull

/-- The exact functors are those that keep all zero objects and pushout squares. -/
theorem isExactFunctor_iff {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y] (F : X ⟶ Y) :
    SSet.IsExactFunctor F ↔
      ∀ x : (figures shape).obj X, IsExactFigure x → IsExactFigure ((figures shape).map F x) := by
  constructor
  · rintro ⟨h₀, h₁⟩ ⟨_ | _, s⟩ hx
    · exact (isPushoutSquare_iff_isInitialExtension _).1
        ((NerveSquare.isPushoutSquare_congr rfl rfl).2.2.2 (h₁ ((unitSquareTriangle 0 1).map s)
          ((unitSquareTriangle 1 0).map s) ((isPushoutSquare_iff_isInitialExtension _).2 hx)))
    · exact (congrArg (IsZeroVertex Y) (SSet.yonedaEquiv_comp s F)).mpr (h₀ _ hx)
  · refine fun h => ⟨fun z hz => ?_, fun x'' x y'' y f'' g g'' f d τ₁ τ₂ hτ => ?_⟩
    · obtain ⟨z, rfl⟩ := SSet.yonedaEquiv.surjective z
      exact (congrArg (IsZeroVertex Y) (SSet.yonedaEquiv_comp z F)).mp (h ⟨true, z⟩ hz)
    · obtain ⟨z, h₁, h₂⟩ := exists_square_map τ₁ τ₂
      have hz := (NerveSquare.isPushoutSquare_congr (τ₁ := (unitSquareTriangle 0 1).map z)
        (τ₂ := (unitSquareTriangle 1 0).map z) h₁ h₂).2.2.2 hτ
      exact (NerveSquare.isPushoutSquare_congr (τ₁ := (unitSquareTriangle 0 1).map (z ≫ F))
        (τ₂ := (unitSquareTriangle 1 0).map (z ≫ F)) (σ₁ := τ₁.map F) (σ₂ := τ₂.map F)
        (congrArg (F.app _) h₁) (congrArg (F.app _) h₂)).2.2.1
          ((isPushoutSquare_iff_isInitialExtension _).2
            (h ⟨false, z⟩ ((isPushoutSquare_iff_isInitialExtension _).1 hz)))

/-- If a functor takes one pushout square of a span to a pushout square, then it takes all of them
to pushout squares. -/
theorem isInitialExtension_comp {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y]
    {z s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X} (hz : IsInitialExtension squareSpan.ι z)
    (hs : IsInitialExtension squareSpan.ι s) (h : squareSpan.ι ≫ z = squareSpan.ι ≫ s) {f : X ⟶ Y}
    (hf : IsInitialExtension squareSpan.ι (z ≫ f)) : IsInitialExtension squareSpan.ι (s ≫ f) := by
  obtain ⟨H, H₀, H₁, -, hH⟩ := hz.exists_invertible_family hs h
  have key := isPushoutSquare_of_components (H ≫ f) (fun b => by
    obtain ⟨J⟩ := hH b
    exact ⟨(J.map f).ofEq ((SSet.yonedaEquiv_comp (lift (SSet.const b) (𝟙 _) ≫ H) f).symm.trans
      (congrArg SSet.yonedaEquiv (Category.assoc _ _ _)))⟩) (by
    rwa [reassoc_of% H₀, isPushoutSquare_iff_isInitialExtension])
  rwa [reassoc_of% H₁, isPushoutSquare_iff_isInitialExtension] at key

/-- The marked figures of a filled marked simplicial set are zero objects and pushout squares. -/
theorem IsFilled.isExactFigure {X : Marked shape.{u}} (hX : IsFilled X)
    (hX' : IsFilled (flip.obj X)) (t : X.left) : IsExactFigure (X.hom t) := by
  rcases h : X.hom t with ⟨_ | _, s⟩
  · exact hX.isInitialExtension h
  · exact hX.isZeroVertex hX' h

/-- A map out of a filled marked simplicial set that keeps the marked figures keeps all zero objects
and pushout squares. -/
theorem IsFilled.isExactFigure_map {X : Marked shape.{u}} (hX : IsFilled X)
    (hX' : IsFilled (flip.obj X)) {D : SSet.{u}} [Quasicategory D] (f : X.right ⟶ D)
    (hf : ∀ t, IsExactFigure ((figures shape).map f (X.hom t))) {x : (figures shape).obj X.right}
    (hx : IsExactFigure x) : IsExactFigure ((figures shape).map f x) := by
  have := hX.quasicategory
  obtain ⟨_ | _, s⟩ := x
  · obtain ⟨t, z, ht, hz⟩ := hX.exists_square (squareSpan.ι ≫ s)
    have hzf := hf t
    rw [ht] at hzf
    exact isInitialExtension_comp (hX.isInitialExtension ht) hx hz hzf
  · obtain ⟨t, v, ht⟩ := hX.exists_zero
    have hv := hf t
    rw [ht] at hv
    obtain ⟨i⟩ := nonempty_hoIso_map f
      ⟨(isZero_hoObj (hX.isZeroVertex hX' ht)).iso (isZero_hoObj hx)⟩
    exact (congrArg (IsZeroVertex D) (SSet.yonedaEquiv_comp s f)).mpr
      (isZeroVertex_of_iso i ((congrArg (IsZeroVertex D) (SSet.yonedaEquiv_comp v f)).mp hv))

/-- A simplicial set with all its zero objects and pushout squares marked. -/
def saturate (D : SSet.{u}) : Marked shape.{u} where
  left := {x : (figures shape).obj D // IsExactFigure x}
  right := D
  hom := ↾Subtype.val

theorem isSaturated_saturate {D : SSet.{u}} (hD : IsStableCategory D) :
    IsSaturated (saturate D) where
  isStable := hD
  injective := Subtype.val_injective
  mem_range_iff x := ⟨fun ⟨t, ht⟩ => ht ▸ t.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩

/-- Maps to a simplicial set with marked zero objects and pushout squares. -/
def toSaturate {X : Marked shape.{u}} {D : SSet.{u}} (f : X.right ⟶ D)
    (hf : ∀ t, IsExactFigure ((figures shape).map f (X.hom t))) : X ⟶ saturate D where
  left := ↾fun t => ⟨_, hf t⟩
  right := f

/-- **Every marked simplicial set maps to a stable ∞-category** in which the marked figures
are zero objects and pushout squares. This map lifts against the exact isofibrations of stable
∞-categories. -/
theorem exists_relative_hull (X : Marked shape.{u}) : ∃ (F : SSet.{u}) (i : X.right ⟶ F),
    IsStableCategory F ∧ (∀ t, IsExactFigure ((figures shape).map i (X.hom t))) ∧
      ∀ {E B : SSet.{u}} (q : E ⟶ B), IsStableCategory E → IsStableCategory B →
        SSet.IsExactFunctor q → InfinityCat.IsIsofibration q → ∀ (f : X.right ⟶ E) (v : F ⟶ B),
          (∀ t, IsExactFigure ((figures shape).map f (X.hom t))) → SSet.IsExactFunctor v →
            f ≫ q = i ≫ v → ∃ l : F ⟶ E, SSet.IsExactFunctor l ∧ i ≫ l = f ∧ l ≫ q = v := by
  obtain ⟨F, i, hF, hF', hi⟩ := exists_isFilled X
  have := hF.quasicategory
  refine ⟨F.right, i.right, hF.isStableCategory hF', fun t => ?_,
    fun {E B} q hE hB hq hq' f v hf hv h => ?_⟩
  · rw [← hom_left_apply]
    exact hF.isExactFigure hF' _
  · have := hE.quasicategory
    have : Quasicategory (saturate E).right := this
    have := hB.quasicategory
    let q' : saturate E ⟶ saturate B := toSaturate q fun t => (isExactFunctor_iff q).1 hq _ t.2
    let v' : F ⟶ saturate B := toSaturate v fun t =>
      (isExactFunctor_iff v).1 hv _ (hF.isExactFigure hF' t)
    have := hi q' (lifts (isSaturated_saturate hE) (isSaturated_saturate hB) q' hq')
    have sq : CommSq (toSaturate f hf) i q' v' := by
      refine ⟨CommaMorphism.ext ?_ h⟩
      ext t
      exact Subtype.ext ((hom_left_apply (toSaturate f hf ≫ q') t).trans
        ((congrArg (fun g => (figures shape).map g (X.hom t)) h).trans
          (hom_left_apply (i ≫ v') t).symm))
    obtain ⟨⟨l, hl, hlq⟩⟩ := (this.sq_hasLift sq).exists_lift
    refine ⟨l.right, (isExactFunctor_iff l.right).2 fun x hx =>
      hF.isExactFigure_map hF' l.right (fun t => ?_) hx, congrArg CommaMorphism.right hl,
        congrArg CommaMorphism.right hlq⟩
    rw [← hom_left_apply]
    exact (l.left t).2

end ComplementaryLemmas.StableHull
