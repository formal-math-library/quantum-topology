/-
Orientations pull back along immersions of codimension zero.
-/
import Canon.Geometry.Manifold.Bordism.Cobordism
import Mathlib.Geometry.Manifold.VectorField.Pullback

/-!
# Orientations of the parts of a manifold

A smooth map between manifolds of one dimension whose differential is injective everywhere, such as
the inclusion of a part with its boundary, pulls every orientation of its target back to exactly
one orientation of its source, and these pullbacks compose.

## Main results

* `existsUnique_isPreservedBy`: the orientation pulled back exists and is unique.
* `isPreservedBy_comp`: orientation-preserving maps compose.
-/

open Function Set Topology Module Manifold VectorField
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.OrientationPullback

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M N : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N]
  {m : ℕ} {f : M → N}

omit [IsManifold I 1 M] [IsManifold I 1 N] in
/-- An injective differential between tangent spaces of one dimension is an isomorphism. -/
theorem exists_equiv_eq_mfderiv (hinj : ∀ x, Injective (mfderiv I I f x)) (x : M) :
    ∃ A : TangentSpace I x ≃ₗ[ℝ] TangentSpace I (f x), ∀ v, A v = mfderiv I I f x v :=
  have : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
  have : FiniteDimensional ℝ (TangentSpace I (f x)) := ‹FiniteDimensional ℝ E›
  ⟨LinearEquiv.ofInjectiveOfFinrankEq (mfderiv I I f x).toLinearMap (hinj x) rfl, fun _ => rfl⟩

omit [IsManifold I 1 M] [IsManifold I 1 N] in
/-- An injective differential between tangent spaces of one dimension is invertible. -/
theorem isInvertible_mfderiv (hinj : ∀ x, Injective (mfderiv I I f x)) (x : M) :
    (mfderiv I I f x).IsInvertible :=
  let D : E →L[ℝ] E := mfderiv I I f x
  ⟨(LinearEquiv.ofInjectiveEndo D.toLinearMap (hinj x)).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun _ => rfl⟩

omit [FiniteDimensional ℝ E] in
/-- A map with invertible differentials preserves orientations exactly when its differentials carry
the orientation of the source to that of the target. -/
theorem isPreservedBy_iff (o : TangentOrientation I M m) (o' : TangentOrientation I N m)
    {A : ∀ x, TangentSpace I x ≃ₗ[ℝ] TangentSpace I (f x)} (hA : ∀ x v, A x v = mfderiv I I f x v) :
    o.IsPreservedBy o' f ↔ ∀ x, Orientation.map (Fin m) (A x) (o.toFun x) = o'.toFun (f x) := by
  refine forall_congr' fun x => ⟨fun h => ?_, fun h b b' hb => ?_⟩
  · obtain ⟨U, hU, v, -, s, hs⟩ := o.exists_frame x
    obtain ⟨b, -, -⟩ := hs x (mem_of_mem_nhds hU)
    have key := h b (b.map (A x)) fun i => (b.map_apply (A x) i).trans (hA x _)
    rw [Basis.orientation_map] at key
    rcases b.orientation_eq_or_eq_neg (o.toFun x) with h1 | h1
    · rw [h1]
      exact key.1 h1.symm
    · have h2 : b.orientation ≠ o.toFun x := fun h3 => Module.Ray.ne_neg_self _ (h3.trans h1)
      rw [h1, Orientation.map_neg]
      rcases (b.map (A x)).orientation_eq_or_eq_neg (o'.toFun (f x)) with h3 | h3
      · rw [Basis.orientation_map] at h3
        exact absurd (key.2 h3.symm) h2
      · rw [h3, Basis.orientation_map]
  · obtain rfl : b' = b.map (A x) := Basis.eq_of_apply_eq fun i =>
      (hb i).trans ((b.map_apply (A x) i).trans (hA x _)).symm
    rw [Basis.orientation_map, ← h]
    exact (Orientation.map (Fin m) (A x)).injective.eq_iff.symm

/-- **An orientation pulls back along an immersion of codimension zero**: a smooth map whose
differential is injective everywhere carries exactly one orientation of its source to a given
orientation of its target.  The source may have boundary points that go into the interior. -/
theorem existsUnique_isPreservedBy (o' : TangentOrientation I N m) (hf : ContMDiff I I 1 f)
    (hinj : ∀ x, Injective (mfderiv I I f x)) :
    ∃! o : TangentOrientation I M m, o.IsPreservedBy o' f := by
  choose A hA using exists_equiv_eq_mfderiv (I := I) hinj
  suffices h : ∃ o : TangentOrientation I M m, ∀ x,
      Orientation.map (Fin m) (A x) (o.toFun x) = o'.toFun (f x) by
    obtain ⟨o, ho⟩ := h
    refine ⟨o, (isPreservedBy_iff o o' hA).2 ho, fun o₁ h₁ => ?_⟩
    have h2 : o₁.toFun = o.toFun := funext fun x => (Orientation.map (Fin m) (A x)).injective
      (((isPreservedBy_iff o₁ o' hA).1 h₁ x).trans (ho x).symm)
    cases o₁
    cases o
    cases h2
    rfl
  refine ⟨⟨fun x => (Orientation.map (Fin m) (A x)).symm (o'.toFun (f x)), fun x₀ => ?_⟩,
    fun x => Equiv.apply_symm_apply _ _⟩
  -- a frame near `f x₀`, pulled back
  obtain ⟨U, hU, v, hv, s, hs⟩ := o'.exists_frame (f x₀)
  let V : Fin m → ∀ y : N, TangentSpace I y := fun i y => (v i y).2
  have hV : ∀ i, ∀ y ∈ U, (⟨y, V i y⟩ : TangentBundle I N) = v i y := fun i y hy => by
    obtain ⟨b, hb, -⟩ := hs y hy
    have h := (hb i).1
    simp only [V]
    generalize v i y = p at h
    subst h
    rfl
  refine ⟨f ⁻¹' U, hf.continuous.continuousAt hU, fun i x => ⟨x, mpullback I I f (V i) x⟩,
    fun i => ?_, s, fun x hx => ?_⟩
  · refine contMDiffOn_zero_iff.1 (ContMDiffOn.mpullback_vectorField_preimage
      (contMDiffOn_zero_iff.2 ((hv i).congr fun y hy => hV i y hy)) hf
      (fun x _ => isInvertible_mfderiv hinj x) (by simp))
  · obtain ⟨b, hb, hbs⟩ := hs (f x) hx
    refine ⟨b.map (A x).symm, fun i => ⟨rfl, ?_⟩, ?_⟩
    · refine (b.map_apply _ i).trans ((A x).injective ?_)
      rw [LinearEquiv.apply_symm_apply, (hb i).2, hA]
      exact ((isInvertible_mfderiv hinj x).self_apply_inverse _).symm
    · rw [Basis.orientation_map, ← hbs, Orientation.map_symm]
      exact (Orientation.map (Fin m) (A x).symm).injective.eq_iff

variable {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I 1 P] {g : N → P}
  {o : TangentOrientation I M m} {o' : TangentOrientation I N m} {o'' : TangentOrientation I P m}

/-- Maps with injective differentials that preserve orientations compose. -/
theorem isPreservedBy_comp (hf : ContMDiff I I 1 f) (hinj : ∀ x, Injective (mfderiv I I f x))
    (hg : ContMDiff I I 1 g) (h : o.IsPreservedBy o' f) (h' : o'.IsPreservedBy o'' g) :
    o.IsPreservedBy o'' (g ∘ f) := by
  intro x b b'' hb
  obtain ⟨A, hA⟩ := exists_equiv_eq_mfderiv (I := I) hinj x
  refine (h x b (b.map A) fun i => (b.map_apply A i).trans (hA _)).trans
    (h' _ _ b'' fun i => ?_)
  rw [hb i, b.map_apply, hA, mfderiv_comp x ((hg _).mdifferentiableAt one_ne_zero)
    ((hf _).mdifferentiableAt one_ne_zero)]
  rfl

end ComplementaryLemmas.OrientationPullback
