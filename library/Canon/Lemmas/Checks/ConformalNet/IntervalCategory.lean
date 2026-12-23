/-
Segments of the line and smooth oriented intervals form equivalent categories.
-/
import Canon.ConformalNet.Interval
import Canon.Lemmas.Checks.ConformalNet.Segments
import Canon.Lemmas.Manifold.OneManifold.Boundary
import Canon.Lemmas.Manifold.Orientation.Diffeomorph

/-!
# The category of intervals

The intervals on which conformal nets take values are smooth oriented one-manifolds diffeomorphic
to `[0, 1]`, with all smooth embeddings among them.  The segments of the line, with the maps that
are restrictions of smooth functions whose derivative does not vanish, are an equivalent category,
and the equivalence respects orientations.

## Main definitions

* `Checks.ConformalIntervals.SmoothInterval`: the category of manifolds.
* `Checks.ConformalIntervals.toSmooth`: the functor from segments to manifolds.

## Main results

* `Checks.ConformalIntervals.isEquivalence_toSmooth`: this functor is an equivalence.
* `Checks.ConformalIntervals.preserves_toSmooth_iff`: a map of segments preserves orientation
  when its differentials do.
* `Checks.ConformalIntervals.exists_iso_preserves`: every smooth oriented interval is isomorphic to
  a segment, orientation preserved.
-/

open Set CategoryTheory ConformalNet
open scoped Manifold ContDiff Fact.Manifold

noncomputable section

namespace Checks.ConformalIntervals

/-- A smooth oriented one-manifold diffeomorphic to the unit interval. -/
structure SmoothInterval where
  /-- The points. -/
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  [chartedSpace : ChartedSpace (EuclideanHalfSpace 1) carrier]
  [isManifold : IsManifold (𝓡∂ 1) ∞ carrier]
  /-- The orientation. -/
  orientation : Manifold.Orientation (𝓡∂ 1) carrier
  /-- It is diffeomorphic to the unit interval. -/
  nonempty_diffeomorph : Nonempty (Icc (0 : ℝ) 1 ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ carrier)

namespace SmoothInterval

attribute [local instance] topologicalSpace chartedSpace isManifold

/-- A smooth embedding of intervals; it need not preserve the orientation. -/
@[ext]
structure Emb (X Y : SmoothInterval) where
  /-- The map of points. -/
  toFun : X.carrier → Y.carrier
  /-- It is smooth. -/
  contMDiff : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ toFun
  /-- It is injective. -/
  injective : Function.Injective toFun
  /-- It is an immersion. -/
  injective_mfderiv : ∀ x, Function.Injective (mfderiv (𝓡∂ 1) (𝓡∂ 1) toFun x)

instance : Category SmoothInterval where
  Hom := Emb
  id X := ⟨id, contMDiff_id, Function.injective_id, fun x => by
    rw [mfderiv_id]
    exact Function.injective_id⟩
  comp f g := ⟨g.toFun ∘ f.toFun, g.contMDiff.comp f.contMDiff, g.injective.comp f.injective,
    fun x => by
      rw [mfderiv_comp x (g.contMDiff.mdifferentiableAt (by simp))
        (f.contMDiff.mdifferentiableAt (by simp))]
      exact (g.injective_mfderiv _).comp (f.injective_mfderiv x)⟩

/-- A diffeomorphism is an isomorphism of intervals. -/
def isoOfDiffeomorph {X Y : SmoothInterval}
    (e : X.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Y.carrier) : X ≅ Y where
  hom := ⟨e, e.contMDiff, e.injective,
    fun x => (e.mfderivToContinuousLinearEquiv (by simp) x).injective⟩
  inv := ⟨e.symm, e.symm.contMDiff, e.symm.injective,
    fun x => (e.symm.mfderivToContinuousLinearEquiv (by simp) x).injective⟩
  hom_inv_id := Emb.ext (funext e.symm_apply_apply)
  inv_hom_id := Emb.ext (funext e.apply_symm_apply)

end SmoothInterval

attribute [local instance] SmoothInterval.topologicalSpace SmoothInterval.chartedSpace
  SmoothInterval.isManifold

/-- The category of segments of the line and their embeddings. -/
@[reducible]
def intervalCategory : Category Interval where
  Hom := Interval.Emb
  id := Interval.Emb.id
  comp f g := g.comp f

attribute [local instance] intervalCategory

local instance (I : Interval) : Fact (I.lo < I.hi) := ⟨I.lt⟩

local instance (I : Interval) : ConnectedSpace (Icc I.lo I.hi) :=
  isConnected_iff_connectedSpace.1 (isConnected_Icc I.lt.le)

/-- A segment of the line is a smooth oriented interval. -/
def toSmooth : Interval ⥤ SmoothInterval where
  obj I := ⟨Icc I.lo I.hi, .icc I.lo I.hi,
    (Manifold.exists_diffeomorph_icc_preserves (.icc I.lo I.hi) Icc_isBoundaryPoint_bot).nonempty⟩
  map {I J} f := ⟨f.toFun, by
      obtain ⟨F, hF, h⟩ := f.exists_extension
      exact contMDiff_of_extension hF fun x => (h x).1,
    f.isPreserving_or_strictAnti.elim StrictMono.injective StrictAnti.injective, by
      obtain ⟨F, hF, h⟩ := f.exists_extension
      exact fun x => (injective_mfderiv_iff hF (fun x => (h x).1) x).2 (h x).2⟩

/-- Every smooth oriented interval is isomorphic to a segment, by an embedding which preserves the
orientation. -/
theorem exists_iso_preserves (X : SmoothInterval) :
    ∃ (I : Interval) (e : toSmooth.obj I ≅ X),
      (toSmooth.obj I).orientation.Preserves X.orientation e.hom.toFun := by
  obtain ⟨ψ⟩ := X.nonempty_diffeomorph
  have : ConnectedSpace (Icc (0 : ℝ) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_Icc one_pos.le)
  have : ConnectedSpace X.carrier := ψ.surjective.connectedSpace ψ.continuous
  have : CompactSpace X.carrier := ψ.toHomeomorph.compactSpace
  have : T2Space X.carrier := ψ.toHomeomorph.t2Space
  obtain ⟨e, he⟩ := Manifold.exists_diffeomorph_icc_preserves X.orientation
    (((ψ.isLocalDiffeomorph ⊥).isBoundaryPoint_iff (by simp)).1 Icc_isBoundaryPoint_bot)
  exact ⟨⟨0, 1, one_pos⟩, SmoothInterval.isoOfDiffeomorph (X := toSmooth.obj ⟨0, 1, one_pos⟩) e, he⟩

/-- **The segments of the line form a category equivalent to that of smooth oriented intervals.** -/
theorem isEquivalence_toSmooth : toSmooth.IsEquivalence where
  faithful := ⟨fun h => Interval.Emb.ext (congrArg SmoothInterval.Emb.toFun h)⟩
  full := ⟨fun {I J} f => by
    obtain ⟨F, hF, h⟩ := exists_extension f.contMDiff
    exact ⟨⟨f.toFun, F, hF, fun x => ⟨h x, (injective_mfderiv_iff hF h x).1
      (f.injective_mfderiv x)⟩⟩, rfl⟩⟩
  essSurj := ⟨fun X => let ⟨I, e, _⟩ := exists_iso_preserves X; ⟨I, ⟨e⟩⟩⟩

/-- A map of segments preserves the orientation when its differentials do. -/
theorem preserves_toSmooth_iff {I J : Interval} (f : Interval.Emb I J) :
    (toSmooth.obj I).orientation.Preserves (toSmooth.obj J).orientation f.toFun ↔
      f.IsPreserving := by
  obtain ⟨F, hF, h⟩ := f.exists_extension
  have hF' : ∀ x : Icc I.lo I.hi, F x = f.toFun x := fun x => (h x).1
  have hd : ∀ x : Icc I.lo I.hi, derivWithin F (Icc I.lo I.hi) x = deriv F x := fun x =>
    (hF.differentiable (by simp) x).derivWithin (uniqueDiffOn_Icc I.lt x x.2)
  refine ⟨fun hp => f.isPreserving_or_strictAnti.resolve_right fun ha => ?_,
    fun hm (x : Icc I.lo I.hi) => ?_⟩
  · let x : Icc I.lo I.hi := ⟨I.lo, I.lo_mem⟩
    have hx : deriv F x ≤ 0 := hd x ▸ AntitoneOn.derivWithin_nonpos fun s hs t ht hst => by
      rw [hF' ⟨s, hs⟩, hF' ⟨t, ht⟩]
      exact ha.antitone (show (⟨s, hs⟩ : I.carrier) ≤ ⟨t, ht⟩ from hst)
    exact (hp x).not_neg (preservesAt_neg_of_neg hF hF' (hx.lt_of_ne (h x).2))
  · have hx : 0 ≤ deriv F x := hd x ▸ MonotoneOn.derivWithin_nonneg fun s hs t ht hst => by
      rw [hF' ⟨s, hs⟩, hF' ⟨t, ht⟩]
      exact hm.monotone (show (⟨s, hs⟩ : I.carrier) ≤ ⟨t, ht⟩ from hst)
    exact preservesAt_of_pos hF hF' (hx.lt_of_ne (h x).2.symm)

end Checks.ConformalIntervals
