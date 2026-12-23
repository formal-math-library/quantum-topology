/-
Coordinate lines around the points of an object of the bordism category of lines.
-/
import Canon.Geometry.Manifold.Bordism.Reflection
import Canon.Lemmas.ComplementaryLemmas.LineBordism.Direction
import Canon.Lemmas.Manifold.BallChart
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Coordinate lines around the points of an object

An object of the bordism category of dimension one is the zero set of a time function on a directed
line.  Time has no critical point there, so the object consists of finitely many points.  Around
these points there are disjoint copies of the real line, and each of them can be run through in the
sense that the arrow of time prescribes.

## Main results

* `ComplementaryLemmas.LineBordism.finite_time`: an object consists of finitely many points.
* `ComplementaryLemmas.LineBordism.exists_line`: a coordinate line in an open set, with a given sense.
* `ComplementaryLemmas.LineBordism.exists_coordinates`: the coordinate lines around an object.
-/

open Bundle Set Function Topology Manifold Bordism
open scoped ContDiff HnManifold

namespace ComplementaryLemmas.LineBordism

variable {G : Type} [Group G] [TopologicalSpace G] [Subsingleton G]
  {ρ : G →ₜ* Matrix.orthogonalGroup (Fin 1) ℝ}

/-- The velocity of a curve that is run through backwards. -/
theorem mfderiv_neg {H M : Type*} [TopologicalSpace H] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {γ : ℝ → M} (h : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) I (fun t ↦ γ (-t)) t (1 : ℝ) = -mfderiv 𝓘(ℝ, ℝ) I γ (-t) (1 : ℝ) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ ↦ -t) t _ :=
    (hasDerivAt_neg t).hasFDerivAt.hasMFDerivAt
  have h2 := ((h (-t)).mdifferentiableAt (by simp)).hasMFDerivAt
  have h3 := (h2.comp t h1).mfderiv
  exact (congrArg (· (1 : ℝ)) h3).trans ((congrArg (mfderiv 𝓘(ℝ, ℝ) I γ (-t))
    (one_smul ℝ (-1 : ℝ))).trans (map_neg (mfderiv 𝓘(ℝ, ℝ) I γ (-t)) (1 : ℝ)))

/-- In an open set around a point of a directed line there is a coordinate line through the point.
It may follow the direction or run against it, as one likes. -/
theorem exists_line (X : HnManifold.{0} (𝓡 1) ρ) {y : X.carrier} {U : Set X.carrier}
    (hU : IsOpen U) (hy : y ∈ U) (P : Prop) : ∃ γ : ℝ → X.carrier, Injective γ ∧
      (∀ t, γ t ∈ U) ∧ γ 0 = y ∧ ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ γ ∧
        ∀ t, ∃ c : ℝ, c ≠ 0 ∧ (0 < c ↔ P) ∧
          mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ t (1 : ℝ) = c • direction X (γ t) := by
  have : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞ X.carrier := X.isManifold
  obtain ⟨i, hi, hinj, rfl⟩ := exists_ballChart (E := EuclideanSpace ℝ (Fin 1)) y
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hU.preimage hi.contMDiff.continuous) 0 hy
  let φ := partialDiffeomorphUnivBall (0 : EuclideanSpace ℝ (Fin 1)) hr
  let L : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ((EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)).symm
  have hφ (x : EuclideanSpace ℝ (Fin 1)) : x ∈ φ.source := by
    change x ∈ (OpenPartialHomeomorph.univBall _ r).source
    rw [OpenPartialHomeomorph.univBall_source]
    trivial
  have hφ0 : φ 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero _ _
  have hφU (x : EuclideanSpace ℝ (Fin 1)) : i (φ x) ∈ U := hball (by
    have h : φ x ∈ (OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 1)) r).target :=
      φ.map_source (hφ x)
    rwa [OpenPartialHomeomorph.univBall_target _ hr] at h)
  have h : IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ fun t ↦ i (φ (L t)) := fun t ↦
    ((L.toDiffeomorph.isLocalDiffeomorph t).comp 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) _
      (φ.isLocalDiffeomorphAt _ _ _ (hφ _))).comp 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) _ (hi _)
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ → X.carrier, γ = fun t ↦ i (φ (L t)) := ⟨_, rfl⟩
  rw [← hγ] at h
  have hγi : Injective γ := hγ ▸ fun s t hst ↦ L.injective (φ.injOn (hφ _) (hφ _) (hinj hst))
  have hγ0 : γ 0 = i 0 := by rw [hγ]; simp [hφ0]
  have hγU (t : ℝ) : γ t ∈ U := hγ ▸ hφU _
  have hγs := h.contMDiff
  obtain ⟨c, hc⟩ : ∃ c : ℝ → ℝ, c = fun t ↦
      inner ℝ (direction X (γ t)) (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ t (1 : ℝ)) := ⟨_, rfl⟩
  have hcc : Continuous c := by
    rw [hc]
    refine Continuous.inner_bundle (F := EuclideanSpace ℝ (Fin 1))
      (E := fun x : X.carrier ↦ TangentSpace (𝓡 1) x) (b := γ)
      ((continuous_direction X).comp hγs.continuous) ?_
    exact (hγs.continuous_tangentMap (by simp)).comp (f := fun t : ℝ ↦
      (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) ((tangentBundleModelSpaceHomeomorph
        𝓘(ℝ, ℝ)).symm.continuous.comp (continuous_id.prodMk continuous_const))
  have hcd (t : ℝ) : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ t (1 : ℝ) = c t • direction X (γ t) := by
    have := (frame X (γ t)).sum_repr' (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ t (1 : ℝ))
    rw [Fin.sum_univ_one] at this
    rw [hc]
    exact this.symm
  have hc0 (t : ℝ) : c t ≠ 0 := fun h0 ↦ by
    have h1 := hcd t
    rw [h0, zero_smul] at h1
    have h2 := ((h t).mfderivToContinuousLinearEquiv (by simp)).injective
    exact one_ne_zero (α := ℝ) (h2 (h1.trans (map_zero _).symm))
  have hsign : (∀ t, 0 < c t) ∨ ∀ t, c t < 0 := by
    by_contra hn
    rw [not_or, not_forall, not_forall] at hn
    obtain ⟨⟨a, ha⟩, b, hb⟩ := hn
    obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hcc ⟨a, not_lt.1 ha⟩ ⟨b, not_lt.1 hb⟩
    exact hc0 t ht
  by_cases hP : (0 < c 0 ↔ P)
  · refine ⟨γ, hγi, hγU, hγ0, hγs, fun t ↦ ⟨c t, hc0 t, ?_, hcd t⟩⟩
    rcases hsign with hs | hs
    · exact ⟨fun _ ↦ hP.1 (hs 0), fun _ ↦ hs t⟩
    · exact ⟨fun h ↦ absurd h (hs t).not_gt, fun h ↦ absurd (hP.2 h) (hs 0).not_gt⟩
  · refine ⟨fun t ↦ γ (-t), hγi.comp neg_injective, fun t ↦ hγU _,
      (congrArg γ neg_zero).trans hγ0, hγs.comp contDiff_neg.contMDiff, fun t ↦
        ⟨-c (-t), neg_ne_zero.2 (hc0 _), ?_, by rw [mfderiv_neg hγs, hcd, neg_smul]⟩⟩
    rcases hsign with hs | hs
    · exact ⟨fun h ↦ absurd (hs (-t)) (neg_pos.1 h).not_gt,
        fun h ↦ absurd ⟨fun _ ↦ h, fun _ ↦ hs 0⟩ hP⟩
    · exact ⟨fun _ ↦ by_contra fun h ↦ hP ⟨fun h' ↦ absurd h' (hs 0).not_gt,
        fun h' ↦ absurd h' h⟩, fun _ ↦ neg_pos.2 (hs _)⟩

omit [Subsingleton G] in
/-- An object consists of finitely many points. -/
theorem finite_time (Y : HnObject.{0} ρ) : Finite (Y.time ⁻¹' {0}) := by
  have : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞ Y.germ.carrier := Y.germ.isManifold
  have key (f : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) (hf : f ≠ 0) : Bijective f := by
    have h := f.toLinearMap.surjective fun h ↦ hf (ContinuousLinearMap.coe_injective h)
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).2 h, h⟩
  refine Y.isCompact_time.finite (isDiscrete_iff_forall_mem_exists_isOpen.2 fun y hy ↦ ?_)
  obtain ⟨φ, hyφ, hφ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    BoundarylessManifold.isInteriorPoint (.of_forall Y.contMDiff_time)
      (key _ (Y.mfderiv_time_ne_zero y hy))
  exact ⟨φ.source, φ.open_source, Set.Subset.antisymm (fun z hz ↦ φ.injOn hz.1 hyφ
    ((hφ hz.1).symm.trans ((hz.2 : Y.time z = 0).trans ((hy : Y.time y = 0).symm.trans (hφ hyφ)))))
      (Set.singleton_subset_iff.2 ⟨hyφ, hy⟩)⟩

/-- Around the points of an object there are disjoint coordinate lines, which go forward at the
points. -/
theorem exists_coordinates (Y : HnObject.{0} ρ) : ∃ γ : Y.time ⁻¹' {0} → ℝ → Y.germ.carrier,
    Injective (fun p : Y.time ⁻¹' {0} × ℝ ↦ γ p.1 p.2) ∧
    ∀ y, γ y 0 = y ∧ ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ (γ y) ∧
      ∀ t, ∃ c : ℝ, c ≠ 0 ∧ (0 < c ↔ Y.PointsForward y (direction Y.germ y)) ∧
        mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (γ y) t (1 : ℝ) = c • direction Y.germ (γ y t) := by
  have := Y.t2Space
  have hfin : (Y.time ⁻¹' {0}).Finite := finite_time Y
  obtain ⟨U, hU, hd⟩ := hfin.t2_separation
  choose γ hinj hγU h0 hγ hc using fun y : Y.time ⁻¹' {0} ↦
    exists_line Y.germ (hU y).2 (hU y).1 (Y.PointsForward y (direction Y.germ y))
  refine ⟨γ, fun p q hpq ↦ ?_, fun y ↦ ⟨h0 y, hγ y, hc y⟩⟩
  have h1 : p.1 = q.1 := by
    by_contra hne
    exact Set.disjoint_left.1 (hd p.1.2 q.1.2 fun h ↦ hne (Subtype.ext h)) (hγU p.1 p.2)
      ((congrArg (· ∈ U q.1) hpq).mpr (hγU q.1 q.2))
  obtain ⟨p, s⟩ := p
  obtain ⟨q, t⟩ := q
  obtain rfl : p = q := h1
  exact Prod.ext rfl (hinj p hpq)

end ComplementaryLemmas.LineBordism
