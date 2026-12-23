/-
The normal planes of a holomorphic curve with boundary.
-/
import Canon.Lemmas.BareCurves.Linear.BoundaryFrames

/-!
# Normal planes

The tangent spaces along a compact holomorphic curve are the sums of the tangent lines of the curve
and of normal planes.  The normal planes are a bundle with its real form at the boundary, and an
involution of them, turned by the almost complex structure, is a normal rotation.

## Main definitions

* `BareCurves.IsNormalProjection J u N`: the projections to normal planes.

## Main results

* `BareCurves.exists_isNormalProjection`: normal planes exist.
* `BareCurves.IsNormalProjection.isSubbundle`: they are a bundle.
* `BareCurves.IsNormalProjection.isNormalRotation`: rotations from involutions.
-/

open Function Manifold Module Set SkeinCount
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X} {u : S → X}
  {N K : S → E →L[ℝ] E}

/-- The smooth field `N` of complex projections has the tangent lines of the curve as kernels. -/
structure IsNormalProjection (J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (u : S → X) (N : S → E →L[ℝ] E) : Prop where
  isSmoothAlong : ∀ w, IsSmoothAlong u w → IsSmoothAlong u fun p => N p (w p)
  eq_zero_iff : ∀ p e, N p e = 0 ↔ e ∈ range (curveDeriv (E := E) u p)
  apply_apply : ∀ p e, N p (N p e) = N p e
  map_structure : ∀ p e, N p (structureAt J (u p) e) = structureAt J (u p) (N p e)

/-- The normal planes are a bundle with its real form. -/
theorem IsNormalProjection.isSubbundle [IsManifold (𝓡∂ 2) ∞ S] (hu : IsBorderedCurve J i u)
    (hN : IsNormalProjection J u N) : IsSubbundle J i u N where
  isSmoothAlong := hN.isSmoothAlong
  apply_apply := hN.apply_apply
  map_structure := hN.map_structure
  isTotallyReal p hp m hm v w h := by
    obtain ⟨v₀, hv₀⟩ := hu.exists_threefoldDeriv_eq hp hm
    obtain ⟨x, hx⟩ := (hN.eq_zero_iff p (threefoldDeriv i m v -
      structureAt J (u p) (threefoldDeriv i m w))).1 (by
        rw [map_sub, hN.map_structure, h, sub_self])
    obtain ⟨s, t, rfl⟩ := exists_eq_smul_add_smul_turn (x := EuclideanSpace.single 1 1) (by
      simp) x
    rw [map_add, map_smul, map_smul, hu.isHolomorphic, ← hv₀, ← hm] at hx
    have h1 := hu.isTotallyReal m (v - s • v₀) (w + t • v₀) (by
      rw [map_sub, map_smul, map_add, map_add, map_smul, map_smul, sub_eq_iff_eq_add]
      rw [eq_sub_iff_add_eq] at hx
      rw [← hx]
      abel)
    rw [sub_eq_zero.1 h1, hN.eq_zero_iff]
    exact ⟨s • EuclideanSpace.single 1 1, by rw [map_smul, map_smul, hv₀]⟩

/-- Two vectors are independent over the complex numbers modulo the tangent line of the curve, if
their coordinates in the normal plane are. -/
theorem IsNormalProjection.linearIndependent_iff (hN : IsNormalProjection J u N) {p : S} {n : ℕ}
    {a : E →L[ℝ] (Fin n → ℂ)} {b : (Fin n → ℂ) →L[ℝ] E} (hab : ∀ e, b (a e) = N p e ∧
      a (N p e) = a e ∧ a (structureAt J (u p) e) = Complex.I • a e) {x y : E} :
    LinearIndependent ℂ ![a x, a y] ↔ ∀ r s r' s' : ℝ, r • x + s • y +
      structureAt J (u p) (r' • x + s' • y) ∈ range (curveDeriv (E := E) u p) →
        r = 0 ∧ s = 0 ∧ r' = 0 ∧ s' = 0 := by
  have key : ∀ r s r' s' : ℝ, (⟨r, r'⟩ : ℂ) • a x + (⟨s, s'⟩ : ℂ) • a y = 0 ↔
      r • x + s • y + structureAt J (u p) (r' • x + s' • y) ∈ range (curveDeriv (E := E) u p) :=
    fun r s r' s' => by
      have h1 : ∀ (r s : ℝ) (z : Fin n → ℂ), (⟨r, s⟩ : ℂ) • z = r • z + Complex.I • s • z :=
        fun r s z => by
          rw [Complex.mk_eq_add_mul_I, add_smul, mul_comm, mul_smul]
          rfl
      have h2 : a (r • x + s • y + structureAt J (u p) (r' • x + s' • y)) =
          (⟨r, r'⟩ : ℂ) • a x + (⟨s, s'⟩ : ℂ) • a y := by
        rw [map_add, map_add, (hab _).2.2, map_add, map_smul, map_smul, map_smul, map_smul, h1 r,
          h1 s, smul_add]
        abel
      rw [← hN.eq_zero_iff, ← h2]
      exact ⟨fun h => by rw [← (hab _).1, h, map_zero], fun h => by rw [← (hab _).2.1, h, map_zero]⟩
  refine LinearIndependent.pair_iff.trans ⟨fun h r s r' s' h1 => ?_, fun h s t h1 => ?_⟩
  · obtain ⟨h2, h3⟩ := h _ _ ((key r s r' s').2 h1)
    exact ⟨congrArg Complex.re h2, congrArg Complex.re h3, congrArg Complex.im h2,
      congrArg Complex.im h3⟩
  · obtain ⟨h2, h3, h4, h5⟩ := h _ _ _ _ ((key s.re t.re s.im t.im).1 h1)
    exact ⟨Complex.ext h2 h4, Complex.ext h3 h5⟩

/-- An involution of the normal planes gives a normal rotation. -/
theorem IsNormalProjection.isNormalRotation (hu : IsBorderedCurve J i u)
    (hN : IsNormalProjection J u N)
    (hK : ∀ w, IsSmoothAlong u w → IsSmoothAlong u fun p => K p (w p))
    (hKK : ∀ p e, K p (K p e) = N p e) (hKN : ∀ p e, K p (N p e) = K p e)
    (hKJ : ∀ p e, K p (structureAt J (u p) e) = structureAt J (u p) (K p e)) :
    IsNormalRotation J u (fun p => (structureAt J (u p)).comp (K p)) ∧
      ∀ p e, structureAt J (u p) (K p (structureAt J (u p) (K p e))) = -N p e := by
  have h1 : ∀ p e, structureAt J (u p) (K p (structureAt J (u p) (K p e))) = -N p e := fun p e => by
    rw [hKJ, hKK, structureAt_structureAt hu.isAlmostComplexStructure]
  refine ⟨⟨fun w hw => isSmoothAlong_structureAt hu (hK w hw), fun p e => ⟨?_, ?_, ?_⟩⟩, h1⟩
  · rw [← hN.eq_zero_iff]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h2 := h1 p e
      rw [show structureAt J (u p) (K p e) = 0 from h, map_zero, map_zero] at h2
      exact neg_eq_zero.1 h2.symm
    · show structureAt J (u p) (K p e) = 0
      rw [← hKN, h, map_zero, map_zero]
  · show structureAt J (u p) (K p (structureAt J (u p) (K p (structureAt J (u p) (K p e))))) = _
    rw [h1, hN.map_structure, ← hKK p (K p e), hKK p e, hKN]
    rfl
  · exact congrArg _ (hKJ p e)

/-- **Normal projections exist.** -/
theorem exists_isNormalProjection [FiniteDimensional ℝ E] [BorderedRiemannSurface S]
    [CompactSpace S] (hu : IsBorderedCurve J i u) : ∃ N, IsNormalProjection J u N := by
  obtain ⟨n, a, b, ha, hb, hab, hbJ, -⟩ := exists_isSummand hu hu.isSubbundle_id
  have hai : ∀ p, Injective (a p) := fun p e e' h =>
    (hab p e).1.symm.trans ((congrArg (b p) h).trans (hab p e').1)
  obtain ⟨T, hT, hTp⟩ := exists_tangentProjection hu ha (fun p e => (hab p e).2.2) hai
  let Q : S → E →L[ℝ] E := fun p => (b p).comp (((T p).restrictScalars ℝ).comp (a p))
  have hQ : ∀ p e, ∃ v, Q p e = curveDeriv u p v := fun p e => by
    obtain ⟨v, hv⟩ := (hTp p).1 (a p e)
    exact ⟨v, (congrArg (b p) hv).trans (hab p _).1⟩
  have hQv : ∀ p v, Q p (curveDeriv (E := E) u p v) = curveDeriv u p v := fun p v =>
    (congrArg (b p) ((hTp p).2 v)).trans (hab p _).1
  have hQQ : ∀ p e, Q p (Q p e) = Q p e := fun p e => by
    obtain ⟨v, hv⟩ := hQ p e
    rw [hv, hQv]
  refine ⟨fun p => .id ℝ E - Q p, ⟨fun w hw => ?_, fun p e => ⟨fun h => ?_, ?_⟩, fun p e => ?_,
    fun p e => ?_⟩⟩
  · have h1 : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ fun p => T p (a p (w p)) :=
      ((isBoundedBilinearMap_apply (𝕜 := ℂ)).contDiff.restrict_scalars ℝ).contMDiff.comp
        (hT.prodMk_space (ha w hw))
    have h2 := contMDiff_field_add hw (contMDiff_field_smul (-1) (hb _ h1))
    simp only [neg_one_smul, ← sub_eq_add_neg] at h2
    exact h2
  · obtain ⟨v, hv⟩ := hQ p e
    exact ⟨v, hv.symm.trans (sub_eq_zero.1 h).symm⟩
  · rintro ⟨v, rfl⟩
    exact sub_eq_zero.2 (hQv p v).symm
  · show (e - Q p e) - Q p (e - Q p e) = e - Q p e
    rw [map_sub, hQQ, sub_self, sub_zero]
  · show structureAt J (u p) e - Q p (structureAt J (u p) e) = structureAt J (u p) (e - Q p e)
    rw [map_sub]
    refine congrArg (fun x : E => structureAt J (u p) e - x) ?_
    show b p (T p (a p _)) = structureAt J (u p) (b p (T p (a p e)))
    rw [(hab p e).2.2, map_smul, (hbJ p _).2]

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The vectors of a frame of the threefold are independent over the complex numbers. -/
theorem IsBorderedCurve.eq_zero_of_frame (hu : IsBorderedCurve J i u) (F : OrientedFrameBundle o)
    {c d : Fin 3 → ℝ} (h : ∑ k, c k • frameVector (E := E) i F k =
      structureAt J (i F.1.1) (∑ k, d k • frameVector (E := E) i F k)) : c = 0 ∧ d = 0 := by
  let e : Fin 3 ≃ Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))) :=
    finCongr finrank_euclideanSpace_fin.symm
  let v : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun k => F.vec (e k)
  have hv : LinearIndependent ℝ v := by
    obtain ⟨b, -, hb⟩ := F.2
    have h1 : v = fun k => b (e k) := funext fun k =>
      congrArg (fun t : TangentBundle (𝓡 3) M => (t.2 : EuclideanSpace ℝ (Fin 3))) (hb (e k))
    rw [h1]
    exact b.linearIndependent.comp e e.injective
  have hs : ∀ c : Fin 3 → ℝ, ∑ k, c k • frameVector (E := E) i F k =
      threefoldDeriv i F.1.1 (∑ k, c k • v k) := fun c => by
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => (map_smul (threefoldDeriv (E := E) i F.1.1) _ _).symm
  rw [hs, hs] at h
  have h1 := hu.isTotallyReal _ _ _ h
  rw [h1, map_zero] at h
  have h2 := congrArg (structureAt J (i F.1.1)) h.symm
  rw [structureAt_structureAt hu.isAlmostComplexStructure, map_zero, neg_eq_zero,
    ← map_zero (threefoldDeriv (E := E) i F.1.1)] at h2
  exact ⟨funext (Fintype.linearIndependent_iff.1 hv _ h1),
    funext (Fintype.linearIndependent_iff.1 hv _ (hu.injective_threefoldDeriv _ h2))⟩

/-- The last vectors of a frame that begins with the direction of the boundary are independent over
the complex numbers modulo the tangent line of the curve. -/
theorem IsBorderedCurve.eq_zero_of_frame_mem_range (hu : IsBorderedCurve J i u) {p : S}
    {F : OrientedFrameBundle o} (hF : i F.1.1 = u p) {r : ℝ} (hr : r ≠ 0)
    (h0 : frameVector i F 0 = curveDeriv (E := E) u p (EuclideanSpace.single 1 r)) {a b c d : ℝ}
    (h : a • frameVector i F 1 + b • frameVector i F 2 +
      structureAt J (u p) (c • frameVector i F 1 + d • frameVector i F 2) ∈
        range (curveDeriv (E := E) u p)) : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨s, t, rfl⟩ := exists_eq_smul_add_smul_turn (x := EuclideanSpace.single 1 r) (by
    simp [hr]) x
  rw [map_add, map_smul, map_smul, hu.isHolomorphic, ← h0] at hx
  obtain ⟨h2, h3⟩ := hu.eq_zero_of_frame F (c := ![-s, a, b]) (d := ![t, -c, -d]) (by
    simp only [hF, Fin.sum_univ_three, map_add, map_smul]
    rw [map_add, map_smul, map_smul] at hx
    simp
    linear_combination (norm := module) (-1 : ℝ) • hx)
  exact ⟨congrFun h2 1, congrFun h2 2, neg_eq_zero.1 (congrFun h3 1), neg_eq_zero.1 (congrFun h3 2)⟩

end BareCurves
