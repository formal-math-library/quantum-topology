/-
The components of a compact oriented one-manifold.
-/
import Canon.Bordism.OpenClosed.Curve
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.OneManifold.Boundary
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.SumElimDiffeomorph

/-!
# Compact oriented one-manifolds as lists of intervals and circles

Every compact oriented one-manifold is the disjoint union of finitely many intervals and circles,
and any numbers of them occur.

## Main definitions

* `Checks.OneManifold.IsPart`: an identification with an open part, compatible with orientations.
* `Checks.OneManifold.AreComponents`: a list of the components.

## Main results

* `Checks.OneManifold.exists_areComponents`: every compact oriented one-manifold has a list.
* `Checks.OneManifold.exists_areComponents_of_numbers`: any numbers occur.
-/

open Set Function Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Checks.OneManifold

open CompactOrientedCurve

/-- The point of the circle with parameter `t`: the circle is `ℝ/ℤ`. -/
def circlePoint (t : ℝ) : circle.carrier :=
  OverHalfSpace.diffeomorph 1 Circle ∞ (Circle.exp (2 * Real.pi * t))

/-- The parametrisation of the circle by the line is a local diffeomorphism. -/
theorem isLocalDiffeomorph_circlePoint :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ circlePoint := fun t =>
  IsLocalDiffeomorphAt.comp (𝓡∂ 1) circle.carrier
    (isLocalDiffeomorph_circleExp_mul (n := ∞) Real.two_pi_pos.ne' t)
    ((OverHalfSpace.diffeomorph 1 Circle ∞).isLocalDiffeomorph _)

/-- Two parameters give the same point of the circle exactly when they differ by an integer. -/
theorem circlePoint_eq_iff {s t : ℝ} : circlePoint s = circlePoint t ↔ ∃ m : ℤ, s = t + m := by
  have h := Real.two_pi_pos
  refine ((OverHalfSpace.diffeomorph 1 Circle ∞).injective.eq_iff.trans Circle.exp_eq_exp).trans ?_
  refine exists_congr fun m => ⟨fun h1 => ?_, fun h1 => by rw [h1]; ring⟩
  have : 2 * Real.pi * (s - (t + m)) = 0 := by rw [mul_sub, h1]; ring
  linarith [(mul_eq_zero.1 this).resolve_left h.ne']

/-- Every point of the circle has a parameter in `[0, 1)`. -/
theorem exists_circlePoint (y : circle.carrier) : ∃ t ∈ Ico (0 : ℝ) 1, circlePoint t = y := by
  obtain ⟨z, rfl⟩ := (OverHalfSpace.diffeomorph 1 Circle ∞).surjective y
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
  refine ⟨Int.fract (θ / (2 * Real.pi)), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
  have h : circlePoint (Int.fract (θ / (2 * Real.pi))) = circlePoint (θ / (2 * Real.pi)) :=
    circlePoint_eq_iff.2 ⟨-⌊θ / (2 * Real.pi)⌋, by push_cast; rw [Int.fract]; ring⟩
  refine h.trans ?_
  rw [circlePoint, mul_div_cancel₀ _ Real.two_pi_pos.ne']
  rfl

/-- The circle has no boundary points. -/
theorem not_isBoundaryPoint_circle (y : circle.carrier) : ¬ (𝓡∂ 1).IsBoundaryPoint y :=
  (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
    (BoundarylessManifold.isInteriorPoint (I := 𝓡∂ 1) (M := OverHalfSpace 1 Circle))

/-- The boundary points of the interval are its ends. -/
theorem isBoundaryPoint_interval_iff {t : Icc (0 : ℝ) 1} :
    (𝓡∂ 1).IsBoundaryPoint t ↔ (t : ℝ) = 0 ∨ (t : ℝ) = 1 := by
  have h : t ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) ↔ t = ⊥ ∨ t = ⊤ := by
    rw [boundary_Icc]
    rfl
  exact h.trans (or_congr Subtype.ext_iff Subtype.ext_iff)

/-- `f` identifies `Y` with an open part of `X`, compatibly with the orientations. -/
structure IsPart (Y X : CompactOrientedCurve) (f : Y.carrier → X.carrier) : Prop where
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓡∂ 1) (𝓡∂ 1) ∞ f
  injective : Injective f
  preserves : Y.orientation.Preserves X.orientation f

/-- Every component of a compact oriented one-manifold is an interval or a circle. -/
theorem exists_isPart (X : CompactOrientedCurve) (c : ConnectedComponents X.carrier) :
    (∃ f, IsPart interval X f ∧ range f = ConnectedComponents.mk ⁻¹' {c}) ∨
      ∃ f, IsPart circle X f ∧ range f = ConnectedComponents.mk ⁻¹' {c} := by
  have : LocallyConnectedSpace X.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 1) X.carrier
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  let U : TopologicalSpace.Opens X.carrier :=
    ⟨connectedComponent x, isOpen_connectedComponent⟩
  have : CompactSpace U := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have : ConnectedSpace U := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have key : ∀ (Y : CompactOrientedCurve) (e : Y.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ U),
      Y.orientation.Preserves (X.orientation.restrictOpens U) e →
      ∃ f, IsPart Y X f ∧ range f = ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x} := by
    intro Y e he
    refine ⟨fun y => (e y : U), ⟨fun y => IsLocalDiffeomorphAt.comp (𝓡∂ 1) X.carrier
      (e.isLocalDiffeomorph y) (isLocalDiffeomorph_subtype_val U (e y)),
      Subtype.val_injective.comp e.injective,
      Orientation.Preserves.comp (Orientation.restrictOpens_preserves X.orientation U) he
        ((isLocalDiffeomorph_subtype_val (n := ∞) U).mdifferentiable (by simp))
        (e.mdifferentiable (by simp))⟩, ?_⟩
    rw [connectedComponents_preimage_singleton]
    ext z
    exact ⟨fun ⟨y, hy⟩ => hy ▸ (e y).2, fun hz => ⟨e.symm ⟨z, hz⟩, by simp⟩⟩
  by_cases h : ∃ p : U, (𝓡∂ 1).IsBoundaryPoint p
  · obtain ⟨p, hp⟩ := h
    obtain ⟨e, he⟩ := exists_diffeomorph_icc_preserves (X.orientation.restrictOpens U) hp
    exact .inl (key interval e he)
  · obtain ⟨e, he⟩ := exists_diffeomorph_overHalfSpace_circle_preserves
      (X.orientation.restrictOpens U) (not_exists.1 h)
    exact .inr (key circle e he)

/-- A part of a part is a part. -/
theorem IsPart.comp {X Y Z : CompactOrientedCurve} {g : X.carrier → Z.carrier}
    {f : Y.carrier → X.carrier} (hg : IsPart X Z g) (hf : IsPart Y X f) : IsPart Y Z (g ∘ f) where
  isLocalDiffeomorph y := IsLocalDiffeomorphAt.comp (𝓡∂ 1) Z.carrier (hf.isLocalDiffeomorph y)
    (hg.isLocalDiffeomorph (f y))
  injective := hg.injective.comp hf.injective
  preserves := hg.preserves.comp hf.preserves (hg.isLocalDiffeomorph.mdifferentiable (by simp))
    (hf.isLocalDiffeomorph.mdifferentiable (by simp))

/-- The left summand is a part of a disjoint union. -/
theorem isPart_inl (Y X : CompactOrientedCurve) : IsPart Y (Y.sum X) Sum.inl where
  isLocalDiffeomorph := (isLocalDiffeomorph_sum_iff.1
    (Diffeomorph.refl (𝓡∂ 1) (Y.carrier ⊕ X.carrier) ∞).isLocalDiffeomorph).1
  injective := Sum.inl_injective
  preserves := Y.orientation.preserves_inl X.orientation

/-- The right summand is a part of a disjoint union. -/
theorem isPart_inr (Y X : CompactOrientedCurve) : IsPart X (Y.sum X) Sum.inr where
  isLocalDiffeomorph := (isLocalDiffeomorph_sum_iff.1
    (Diffeomorph.refl (𝓡∂ 1) (Y.carrier ⊕ X.carrier) ∞).isLocalDiffeomorph).2
  injective := Sum.inr_injective
  preserves := Y.orientation.preserves_inr X.orientation

/-- The intervals `α` and the circles `β` are the components of `X`: each is embedded in `X`
compatibly with the orientations, and every point of `X` lies on exactly one of them, once. -/
structure AreComponents {a c : ℕ} (X : CompactOrientedCurve)
    (α : Fin a → interval.carrier → X.carrier) (β : Fin c → circle.carrier → X.carrier) : Prop where
  arc_isPart : ∀ i, IsPart interval X (α i)
  circle_isPart : ∀ j, IsPart circle X (β j)
  bijective : Bijective (Sum.elim (fun p : Fin a × interval.carrier => α p.1 p.2)
    fun p : Fin c × circle.carrier => β p.1 p.2)

namespace AreComponents

variable {a c : ℕ} {X : CompactOrientedCurve} {α : Fin a → interval.carrier → X.carrier}
  {β : Fin c → circle.carrier → X.carrier}

/-- A point lies on one interval only, once. -/
theorem arc_injective (h : AreComponents X α β) {i i' : Fin a} {t t' : interval.carrier}
    (ht : α i t = α i' t') : i = i' ∧ t = t' :=
  Prod.mk.inj (Sum.inl_injective
    (h.bijective.injective (a₁ := .inl (i, t)) (a₂ := .inl (i', t')) ht))

/-- A point lies on one circle only, once. -/
theorem circle_injective (h : AreComponents X α β) {j j' : Fin c} {t t' : circle.carrier}
    (ht : β j t = β j' t') : j = j' ∧ t = t' :=
  Prod.mk.inj (Sum.inr_injective
    (h.bijective.injective (a₁ := .inr (j, t)) (a₂ := .inr (j', t')) ht))

/-- No point lies on an interval and on a circle. -/
theorem arc_ne_circle (h : AreComponents X α β) (i : Fin a) (t : interval.carrier) (j : Fin c)
    (s : circle.carrier) : α i t ≠ β j s := fun he =>
  Sum.inl_ne_inr (h.bijective.injective (a₁ := .inl (i, t)) (a₂ := .inr (j, s)) he)

/-- Every point lies on an interval or on a circle. -/
theorem exists_eq (h : AreComponents X α β) (x : X.carrier) :
    (∃ i t, α i t = x) ∨ ∃ j, ∃ t ∈ Ico (0 : ℝ) 1, β j (circlePoint t) = x := by
  obtain ⟨p | p, hp⟩ := h.bijective.surjective x
  · exact .inl ⟨p.1, p.2, hp⟩
  · obtain ⟨t, ht, htp⟩ := exists_circlePoint p.2
    exact .inr ⟨p.1, t, ht, by rw [htp]; exact hp⟩

end AreComponents

/-- **Every compact oriented one-manifold consists of finitely many intervals and circles.** -/
theorem exists_areComponents (X : CompactOrientedCurve) :
    ∃ (a c : ℕ) (α : Fin a → interval.carrier → X.carrier)
      (β : Fin c → circle.carrier → X.carrier), AreComponents X α β := by
  classical
  have : LocallyConnectedSpace X.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 1) X.carrier
  have : Fintype (ConnectedComponents X.carrier) := Fintype.ofFinite _
  let A := {c : ConnectedComponents X.carrier //
    ∃ f, IsPart interval X f ∧ range f = ConnectedComponents.mk ⁻¹' {c}}
  let B := {c : ConnectedComponents X.carrier //
    ¬ ∃ f, IsPart interval X f ∧ range f = ConnectedComponents.mk ⁻¹' {c}}
  choose α₀ hα₀ hαr₀ using fun p : A => p.2
  choose β₀ hβ₀ hβr₀ using fun p : B => (exists_isPart X p.1).resolve_left p.2
  let eA := (Fintype.equivFin A).symm
  let eB := (Fintype.equivFin B).symm
  have hαc : ∀ i y, ConnectedComponents.mk (α₀ (eA i) y) = (eA i).1 := fun i y => by
    have : α₀ (eA i) y ∈ ConnectedComponents.mk ⁻¹' {(eA i).1} := hαr₀ (eA i) ▸ mem_range_self y
    exact this
  have hβc : ∀ j y, ConnectedComponents.mk (β₀ (eB j) y) = (eB j).1 := fun j y => by
    have : β₀ (eB j) y ∈ ConnectedComponents.mk ⁻¹' {(eB j).1} := hβr₀ (eB j) ▸ mem_range_self y
    exact this
  refine ⟨_, _, fun i => α₀ (eA i), fun j => β₀ (eB j), fun i => hα₀ _, fun j => hβ₀ _, ?_,
    fun x => ?_⟩
  · refine Injective.sumElim (fun ⟨i, y⟩ ⟨i', y'⟩ he => ?_) (fun ⟨j, y⟩ ⟨j', y'⟩ he => ?_)
      fun ⟨i, y⟩ ⟨j, y'⟩ he => (eB j).2 ?_
    · obtain rfl : i = i' := eA.injective (Subtype.ext ((hαc i y).symm.trans
        ((congrArg ConnectedComponents.mk he).trans (hαc i' y'))))
      exact congrArg (Prod.mk i) ((hα₀ _).injective he)
    · obtain rfl : j = j' := eB.injective (Subtype.ext ((hβc j y).symm.trans
        ((congrArg ConnectedComponents.mk he).trans (hβc j' y'))))
      exact congrArg (Prod.mk j) ((hβ₀ _).injective he)
    · rw [← (hαc i y).symm.trans ((congrArg ConnectedComponents.mk he).trans (hβc j y'))]
      exact (eA i).2
  · by_cases hx : ∃ f, IsPart interval X f ∧
        range f = ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x}
    · have hxr : x ∈ range (α₀ ⟨_, hx⟩) := by rw [hαr₀]; rfl
      obtain ⟨y, hy⟩ := hxr
      refine ⟨.inl (eA.symm ⟨_, hx⟩, y), ?_⟩
      show α₀ (eA (eA.symm ⟨_, hx⟩)) y = x
      rw [eA.apply_symm_apply, hy]
    · have hxr : x ∈ range (β₀ ⟨_, hx⟩) := by rw [hβr₀]; rfl
      obtain ⟨y, hy⟩ := hxr
      refine ⟨.inr (eB.symm ⟨_, hx⟩, y), ?_⟩
      show β₀ (eB (eB.symm ⟨_, hx⟩)) y = x
      rw [eB.apply_symm_apply, hy]

/-- There are disjoint unions of finitely many copies of a one-manifold. -/
theorem exists_copies (Y : CompactOrientedCurve) (n : ℕ) :
    ∃ (X : CompactOrientedCurve) (f : Fin n → Y.carrier → X.carrier), (∀ i, IsPart Y X (f i)) ∧
      Bijective fun p : Fin n × Y.carrier => f p.1 p.2 := by
  induction n with
  | zero =>
    exact ⟨empty, fun i => i.elim0, fun i => i.elim0, fun p => p.1.elim0, fun x => isEmptyElim x⟩
  | succ n ih =>
    obtain ⟨X, f, hf, hb⟩ := ih
    refine ⟨Y.sum X, fun i => Fin.cases Sum.inl (fun i y => Sum.inr (f i y)) i, fun i => ?_,
      fun p q hpq => ?_, fun x => ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · exact isPart_inl Y X
      · exact (isPart_inr Y X).comp (hf i)
    · obtain ⟨i, y⟩ := p
      obtain ⟨j, z⟩ := q
      revert hpq
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> intro hpq
      · exact congrArg (Prod.mk 0) (Sum.inl_injective hpq)
      · exact absurd hpq Sum.inl_ne_inr
      · exact absurd hpq Sum.inr_ne_inl
      · have h := hb.injective (a₁ := (i, y)) (a₂ := (j, z)) (Sum.inr_injective hpq)
        rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2]
    · rcases x with y | x
      · exact ⟨(0, y), rfl⟩
      · obtain ⟨p, rfl⟩ := hb.surjective x
        exact ⟨(p.1.succ, p.2), rfl⟩

/-- **Any numbers of intervals and circles are the components of a one-manifold.** -/
theorem exists_areComponents_of_numbers (a c : ℕ) :
    ∃ (X : CompactOrientedCurve) (α : Fin a → interval.carrier → X.carrier)
      (β : Fin c → circle.carrier → X.carrier), AreComponents X α β := by
  obtain ⟨X₁, f, hf, hfb⟩ := exists_copies interval a
  obtain ⟨X₂, g, hg, hgb⟩ := exists_copies circle c
  let e : (Fin a × interval.carrier) ⊕ (Fin c × circle.carrier) ≃ (X₁.sum X₂).carrier :=
    Equiv.sumCongr (Equiv.ofBijective _ hfb) (Equiv.ofBijective _ hgb)
  refine ⟨X₁.sum X₂, fun i y => Sum.inl (f i y), fun j y => Sum.inr (g j y),
    fun i => (isPart_inl X₁ X₂).comp (hf i), fun j => (isPart_inr X₁ X₂).comp (hg j), ?_⟩
  convert e.bijective using 1
  funext p
  rcases p with p | p <;> rfl

/-! ### Maps on the components -/

section Maps

variable {E H P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace P] [ChartedSpace H P]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  {X : CompactOrientedCurve} {f : X.carrier → N} {p : P → X.carrier} {y : P}

/-- A map which is smooth after a local diffeomorphism is smooth at the image point. -/
theorem contMDiffAt_of_comp (hp : IsLocalDiffeomorphAt I (𝓡∂ 1) ∞ p y)
    (h : ContMDiffAt I J ∞ (f ∘ p) y) : ContMDiffAt (𝓡∂ 1) J ∞ f (p y) := by
  have h1 : hp.localInverse (p y) = y := hp.localInverse_left_inv hp.localInverse_mem_target
  have h2 : ContMDiffAt (𝓡∂ 1) J ∞ ((f ∘ p) ∘ hp.localInverse) (p y) :=
    ContMDiffAt.comp (p y) (h1.symm ▸ h) hp.localInverse_contMDiffAt
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [hp.localInverse_eventuallyEq_right] with z hz
  exact congrArg f hz.symm

/-- The differential of a map vanishes at a point exactly when it does after a local
diffeomorphism. -/
theorem mfderiv_comp_eq_zero_iff (hp : IsLocalDiffeomorphAt I (𝓡∂ 1) ∞ p y)
    (hf : MDifferentiableAt (𝓡∂ 1) J f (p y)) :
    mfderiv I J (f ∘ p) y = 0 ↔ mfderiv (𝓡∂ 1) J f (p y) = 0 := by
  rw [mfderiv_comp y hf (hp.mdifferentiableAt (by simp)),
    ← hp.mfderivToContinuousLinearEquiv_coe (by simp)]
  refine ⟨fun h => ?_, fun h => by rw [h]; exact ContinuousLinearMap.zero_comp _⟩
  ext1 v
  obtain ⟨w, rfl⟩ := (hp.mfderivToContinuousLinearEquiv (by simp)).surjective v
  exact DFunLike.congr_fun h w

variable {a c : ℕ} {α : Fin a → interval.carrier → X.carrier}
  {β : Fin c → circle.carrier → X.carrier}

namespace AreComponents

/-- The circles, with their parameters, are locally diffeomorphic to the line. -/
theorem isLocalDiffeomorph_circle (h : AreComponents X α β) (j : Fin c) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ (β j ∘ circlePoint) := fun t =>
  IsLocalDiffeomorphAt.comp (𝓡∂ 1) X.carrier (isLocalDiffeomorph_circlePoint t)
    ((h.circle_isPart j).isLocalDiffeomorph _)

/-- A map with given values on the intervals and given periodic values on the circles. -/
theorem exists_map (h : AreComponents X α β) {S : Type*} (u : Fin a → interval.carrier → S)
    (v : Fin c → ℝ → S) (hv : ∀ j, Periodic (v j) 1) :
    ∃ g : X.carrier → S, (∀ i t, g (α i t) = u i t) ∧ ∀ j t, g (β j (circlePoint t)) = v j t := by
  choose τ _ hτ using exists_circlePoint
  let e := Equiv.ofBijective _ h.bijective
  refine ⟨Sum.elim (fun q => u q.1 q.2) (fun q => v q.1 (τ q.2)) ∘ e.symm, fun i t => ?_,
    fun j t => ?_⟩
  · exact congrArg (Sum.elim _ _) (e.symm_apply_apply (.inl (i, t)))
  · refine (congrArg (Sum.elim _ _) (e.symm_apply_apply (.inr (j, circlePoint t)))).trans ?_
    obtain ⟨m, hm⟩ := circlePoint_eq_iff.1 (hτ (circlePoint t))
    show v j (τ (circlePoint t)) = v j t
    rw [hm]
    simpa using (hv j).int_mul m t

/-- A map is determined by its values on the components. -/
theorem map_ext (h : AreComponents X α β) {S : Type*} {g g' : X.carrier → S}
    (hα : ∀ i t, g (α i t) = g' (α i t))
    (hβ : ∀ j t, g (β j (circlePoint t)) = g' (β j (circlePoint t))) : g = g' := by
  funext x
  rcases h.exists_eq x with ⟨i, t, rfl⟩ | ⟨j, t, -, rfl⟩
  exacts [hα i t, hβ j t]

/-- A map is smooth if it is so on every component. -/
theorem contMDiff (h : AreComponents X α β) (hα : ∀ i, ContMDiff (𝓡∂ 1) J ∞ (f ∘ α i))
    (hβ : ∀ j, ContMDiff 𝓘(ℝ, ℝ) J ∞ fun t => f (β j (circlePoint t))) :
    ContMDiff (𝓡∂ 1) J ∞ f := fun x => by
  rcases h.exists_eq x with ⟨i, t, rfl⟩ | ⟨j, t, -, rfl⟩
  · exact contMDiffAt_of_comp ((h.arc_isPart i).isLocalDiffeomorph t) (hα i t)
  · exact contMDiffAt_of_comp (p := β j ∘ circlePoint) (h.isLocalDiffeomorph_circle j t) (hβ j t)

/-- The boundary points are the end points of the intervals. -/
theorem isBoundaryPoint_arc_iff (h : AreComponents X α β) (i : Fin a) (t : Icc (0 : ℝ) 1) :
    (𝓡∂ 1).IsBoundaryPoint (α i t) ↔ (t : ℝ) = 0 ∨ (t : ℝ) = 1 :=
  (((h.arc_isPart i).isLocalDiffeomorph t).isBoundaryPoint_iff (by simp)).symm.trans
    isBoundaryPoint_interval_iff

/-- The circles have no boundary points. -/
theorem not_isBoundaryPoint_circle (h : AreComponents X α β) (j : Fin c) (t : circle.carrier) :
    ¬ (𝓡∂ 1).IsBoundaryPoint (β j t) := fun hb => OneManifold.not_isBoundaryPoint_circle t
  ((((h.circle_isPart j).isLocalDiffeomorph t).isBoundaryPoint_iff (by simp)).2 hb)

end AreComponents

end Maps

end Checks.OneManifold
