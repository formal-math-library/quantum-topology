/-
Two adapted rotations of the normal planes are joined by a square and a path.
-/
import Canon.Lemmas.BareCurves.Linear.AdaptedLines
import Canon.Lemmas.BareCurves.Linear.FrameTurns
import Canon.Lemmas.BareCurves.Linear.LinePaths
import Canon.Lemmas.BareCurves.Linear.NormalBundle
import Canon.Lemmas.BareCurves.Linear.PlaneMaps

/-!
# Paths of adapted rotations

Let two rotations of the normal planes of a curve be adapted to frames of the threefold along the
boundary that close up in a spin structure.  One family of frames turns an even number of times in
the other, so conjugation with the square of an automorphism carries the first rotation to one that
is joined to the second by a path of rotations with the boundary condition.

## Main results

* `BareCurves.IsAdaptedLine.exists_segment`: the frames of the second rotation.
* `BareCurves.IsAdaptedLine.exists_automorphism`: automorphisms with given turns at the boundary.
* `BareCurves.exists_square_path`: the automorphism and the path.
-/

open Filter Function Manifold Module Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X} {u : S → X}
  {o : Manifold.Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop}
  {I I' : S → E →L[ℝ] E} {f f' : C((𝓡∂ 2).boundary S, OrientedFrameBundle o)} {n : ℕ}
  {a : S → E →L[ℝ] (Fin n → ℂ)} {b : S → (Fin n → ℂ) →L[ℝ] E} {z z' : S → Fin n → ℂ}
  {μ μ' : S → (Fin n → ℂ) →L[ℂ] ℂ}

/-- **The frames of a second rotation** `z'` in the coordinates of the first one.  Their second
vector is `v` in the plane of the second and third vectors of the first frames, and the segment from
`v z` to `z'` stays on one side of the real vectors. -/
theorem IsAdaptedLine.exists_segment (hz : IsAdaptedLine i I a b f z μ)
    (hz' : IsAdaptedLine i I' a b f' z' μ') (hu : IsBorderedCurve J i u)
    (hI : IsNormalRotation J u I) (h : IsSplitting J i u (fun p => -(I p).comp (I p)) a b)
    (hf : IsFrameFor (E := E) i closes u f) (hf' : IsFrameFor (E := E) i closes u f') :
    ∃ v : S → ℂ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ v ∧ ∀ p : (𝓡∂ 2).boundary S, v p ≠ 0 ∧
      (∃ x : ℝ, frameVector (E := E) i (f' p) 1 = x • frameVector i (f p) 0 +
        (v p).re • frameVector i (f p) 1 + (v p).im • frameVector i (f p) 2) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∃ c d : ℂ, Complex.normSq d < Complex.normSq c ∧
        (1 - t) • v p • z p + t • z' p = c • z p + d • star (z p) := by
  have hstar : ContDiff ℝ ∞ (star : (Fin n → ℂ) → Fin n → ℂ) :=
    (starL' ℝ : (Fin n → ℂ) ≃L[ℝ] (Fin n → ℂ)).contDiff
  refine ⟨fun p => μ p (z' p + star (z' p)),
    ((isBoundedBilinearMap_apply (𝕜 := ℂ)).contDiff.restrict_scalars ℝ).contMDiff.comp
      (hz.contMDiff_form.prodMk_space
        (hz'.contMDiff.add (hstar.contMDiff.comp hz'.contMDiff))), fun p => ?_⟩
  obtain ⟨hm, r, hr, h0⟩ := hf.1 p
  obtain ⟨hm', r', hr', h0'⟩ := hf'.1 p
  obtain ⟨α, β, γ, δ, x, y, hpos, h1, h2⟩ := hu.exists_frame_coefficients (F := f p) (F' := f' p)
    (hm'.trans hm.symm) (div_pos hr' hr) (by
      rw [h0, h0', ← map_smul]
      congr 1
      ext l
      fin_cases l <;> simp [hr.ne'])
  have h3 : ∀ s t r : ℝ, a p (r • frameVector i (f p) 0 + s • frameVector i (f p) 1 +
      t • frameVector i (f p) 2) = (⟨s / 2, t / 2⟩ : ℂ) • z p +
        star ((⟨s / 2, t / 2⟩ : ℂ) • z p) := fun s t r => by
    rw [map_add, map_add, map_smul, map_smul, map_smul, hf.apply_frameVector_zero hI h, smul_zero,
      zero_add, hz.smul_add_smul h hf]
  have h4 : μ p (z' p + star (z' p)) = ⟨α, β⟩ := by
    have h5 : z' p + star (z' p) = (2 : ℂ) • a p (frameVector i (f' p) 1) := by
      rw [hz'.star_eq h hf', hz'.eq_sub]
      module
    rw [h5, h1, h3, map_smul, map_add, map_smul, star_smul, map_smul, hz.form_apply, hz.form_star]
    apply Complex.ext <;> simp <;> ring
  have h5 : (⟨α, β⟩ : ℂ) ≠ 0 := fun h5 => by
    rw [Complex.ext_iff] at h5
    simp [show α = 0 from h5.1, show β = 0 from h5.2] at hpos
  beta_reduce
  rw [h4]
  refine ⟨h5, ⟨x, h1⟩, fun t ht =>
    ⟨(1 - t : ℝ) * ⟨α, β⟩ + t * (⟨α / 2, β / 2⟩ - Complex.I * ⟨γ / 2, δ / 2⟩),
      t * (star (⟨α / 2, β / 2⟩ : ℂ) - Complex.I * star (⟨γ / 2, δ / 2⟩ : ℂ)), ?_, ?_⟩⟩
  · have h6 : Complex.normSq ((1 - t : ℝ) * ⟨α, β⟩ +
        t * (⟨α / 2, β / 2⟩ - Complex.I * ⟨γ / 2, δ / 2⟩)) -
          Complex.normSq (t * (star (⟨α / 2, β / 2⟩ : ℂ) - Complex.I * star (⟨γ / 2, δ / 2⟩ : ℂ))) =
            (1 - t) * Complex.normSq ⟨α, β⟩ + t * (α * δ - β * γ) := by
      simp [Complex.normSq_apply]
      ring
    rw [← sub_pos, h6]
    obtain h7 | h7 := ht.2.eq_or_lt
    · rw [h7, sub_self, zero_mul, zero_add, one_mul]
      exact hpos
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h7) (Complex.normSq_pos.2 h5))
        (mul_nonneg ht.1 hpos.le)
  · conv_lhs => rw [hz'.eq_sub, h1, h2, h3, h3, star_smul, star_smul]
    simp only [← Complex.coe_smul]
    module

variable [BorderedRiemannSurface S] [CompactSpace S]

/-- **Automorphisms with given turns at the boundary.** They are `g` on the line of `z` at the
boundary, and the conjugate of `g` on the conjugate line. -/
theorem IsAdaptedLine.exists_automorphism {π : S → E →L[ℝ] E} (hz : IsAdaptedLine i I a b f z μ)
    (h : IsSplitting J i u π a b) (hf : IsFrameFor (E := E) i closes u f) {g : S → ℂ}
    (hg : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ g) (hg0 : ∀ p ∈ (𝓡∂ 2).boundary S, g p ≠ 0) :
    ∃ κ κ' : S → (Fin n → ℂ) →L[ℂ] (Fin n → ℂ),
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) ∞ κ ∧
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) ∞ κ' ∧
      (∀ p x, κ p (κ' p x) = x ∧ κ' p (κ p x) = x) ∧
      (∀ p x, a p (b p x) = x → a p (b p (κ p x)) = κ p x ∧ a p (b p (κ' p x)) = κ' p x) ∧
      ∀ (p : (𝓡∂ 2).boundary S) (c d : ℂ),
        κ p (c • z p + d • star (z p)) = (g p * c) • z p + (star (g p) * d) • star (z p) ∧
        κ' p (c • z p + d • star (z p)) =
          ((g p)⁻¹ * c) • z p + ((star (g p))⁻¹ * d) • star (z p) := by
  have hstar : ContDiff ℝ ∞ (star : (Fin n → ℂ) → Fin n → ℂ) :=
    (starL' ℝ : (Fin n → ℂ) ≃L[ℝ] (Fin n → ℂ)).contDiff
  let y : S → Fin n → ℂ := fun p =>
    a p (b p (star (z p))) - μ p (a p (b p (star (z p)))) • z p
  have hys : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ fun p => a p (b p (star (z p))) :=
    h.contMDiff _ (h.isSmoothAlong _ (hstar.contMDiff.comp hz.contMDiff))
  have hμys : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ fun p => μ p (a p (b p (star (z p)))) :=
    ((isBoundedBilinearMap_apply (𝕜 := ℂ)).contDiff.restrict_scalars ℝ).contMDiff.comp
      (hz.contMDiff_form.prodMk_space hys)
  have hy : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ y := hys.sub
    ((contDiff_smul (𝕜 := ℝ) (𝕜' := ℂ)).contMDiff.comp (hμys.prodMk_space hz.contMDiff))
  have hμy : ∀ p, μ p (y p) = 0 := fun p => by
    rw [map_sub, map_smul, hz.form_apply, smul_eq_mul, mul_one, sub_self]
  have hya : ∀ p, a p (b p (y p)) = y p := fun p => by
    rw [map_sub, map_sub, h.apply_apply_apply, h.apply_smul, hz.apply_apply]
  have hyz : ∀ p : (𝓡∂ 2).boundary S, y p = star (z p) := fun p => by
    have h1 : a p (b p (star (z p))) = star (z p) := by
      rw [hz.star_eq h hf, map_add, map_add, h.apply_smul, h.apply_apply_apply,
        h.apply_apply_apply]
    show a p (b p (star (z p))) - μ p (a p (b p (star (z p)))) • z p = _
    rw [h1, hz.form_star, zero_smul, sub_zero]
  obtain ⟨κ, κ', hκ, hκ', hκκ, hκx, hκB⟩ := exists_turn (I := 𝓡∂ 2) hz.contMDiff hy
    hz.contMDiff_form hz.form_apply hμy ((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp))
    (fun p hpS => by
      rw [hyz ⟨p, hpS⟩]
      exact star_ne_zero.2 (hz.ne_zero p)) hg hg0
  refine ⟨κ, κ', hκ, hκ', hκκ, fun p x hx => ?_, fun p => ?_⟩
  · obtain ⟨⟨c, d, h1⟩, c', d', h2⟩ := hκx p x
    rw [h1, h2]
    simp only [map_add, h.apply_smul, hz.apply_apply, hya, hx, and_self]
  · rw [← hyz]
    exact hκB p p.2

variable [FiniteDimensional ℝ E]

omit [IsManifold (𝓡 3) ∞ M] [BorderedRiemannSurface S] [CompactSpace S] in
/-- The normal planes have real dimension four. -/
theorem IsBorderedCurve.four_le_finrank_range (hu : IsBorderedCurve J i u)
    (hI : IsNormalRotation J u I) (h : IsSplitting J i u (fun p => -(I p).comp (I p)) a b) (p : S) :
    4 ≤ finrank ℝ (LinearMap.range ((a p).comp (b p)).toLinearMap) := by
  have h1 : LinearMap.range (a p).toLinearMap ≤
      LinearMap.range ((a p).comp (b p)).toLinearMap := by
    rintro _ ⟨v, rfl⟩
    exact ⟨a p v, h.apply_apply_apply p v⟩
  have h2 : LinearMap.ker (a p).toLinearMap ≤
      LinearMap.range (curveDeriv (E := E) u p).toLinearMap := fun v hv => by
    refine (hI.2 p v).1.1 ?_
    have h3 : -I p (I p v) = 0 := by
      refine (h.apply_apply p v).symm.trans ?_
      rw [show a p v = 0 from hv, map_zero]
    rw [← neg_neg (I p v), ← (hI.2 p v).2.1, neg_eq_zero.1 h3, map_zero, neg_zero]
  have h3 := (a p).toLinearMap.finrank_range_add_finrank_ker
  have h4 := (Submodule.finrank_mono h2).trans (LinearMap.finrank_range_le _)
  have h5 := Submodule.finrank_mono h1
  rw [hu.finrank_eq] at h3
  rw [finrank_euclideanSpace_fin] at h4
  omega

/-- **Two adapted rotations of the same planes** are joined by conjugation with a square and a
path. -/
theorem exists_square_path (hu : IsBorderedCurve J i u) (hc : IsSpinTest closes)
    {f f' : C((𝓡∂ 2).boundary S, OrientedFrameBundle o)} (hI : IsNormalRotation J u I)
    (hI' : IsNormalRotation J u I') (hp : ∀ p e, I' p (I' p e) = I p (I p e))
    (hf : IsFrameFor (E := E) i closes u f) (hf' : IsFrameFor (E := E) i closes u f')
    (hA : IsAdapted J u i I f) (hA' : IsAdapted J u i I' f') :
    ∃ (k k' : S → E →L[ℝ] E) (H : ℝ → S → E →L[ℝ] E),
      IsPlaneAutomorphism J i u (fun p => -(I p).comp (I p)) k k' ∧
      (∀ p, H 0 p = (k p).comp ((k p).comp ((I p).comp ((k' p).comp (k' p)))) ∧ H 1 p = I' p) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, IsBoundaryRotation J i u (H s)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ p e, H s p (H s p e) = I p (I p e)) ∧
      ∀ w, IsSmoothAlong u w → ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E).tangent ∞
        fun q : ℝ × S => (⟨u q.2, H q.1 q.2 (w q.2)⟩ : TangentBundle 𝓘(ℝ, E) X) := by
  classical
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have : SecondCountableTopology S :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) S
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  obtain ⟨n, a, b, h⟩ := exists_isSplitting hu (isSubbundle_normal hu hI).1
  have h' : IsSplitting J i u (fun p => -(I' p).comp (I' p)) a b := by
    convert h using 3 with p
    exact ContinuousLinearMap.ext fun v => hp p v
  obtain ⟨z, μ, hz⟩ := hu.exists_isAdaptedLine hI hf hA h
  obtain ⟨z', μ', hz'⟩ := hu.exists_isAdaptedLine hI' hf' hA' h'
  obtain ⟨v, hv, hvp⟩ := hz.exists_segment hz' hu hI h hf hf'
  obtain ⟨g, hg, hgv⟩ := hu.exists_sq_eq hc hf hf' hv (fun p hpS => (hvp ⟨p, hpS⟩).1)
    fun p => (hvp p).2.1
  obtain ⟨κ, κ', hκ, hκ', hκκ, hκa, hκB⟩ := hz.exists_automorphism h hf hg fun p hpS h0 =>
    (hvp ⟨p, hpS⟩).1 (by rw [← hgv p hpS, h0, zero_pow two_ne_zero])
  have hk := h.isPlaneAutomorphism hu hκ hκ' (fun p v => hκa p _ (h.apply_apply_apply p v))
    (fun p v => hκκ p _) fun p hpS m hm v => by
      obtain ⟨c, hc⟩ := hz.exists_eq hu hI h hf ⟨p, hpS⟩ hm v
      rw [star_smul] at hc
      rw [hc, (hκB ⟨p, hpS⟩ c (star c)).1, (hκB ⟨p, hpS⟩ c (star c)).2]
      simp only [star_add, star_smul, star_star, star_mul', star_inv₀]
      exact ⟨add_comm _ _, add_comm _ _⟩
  -- the path of lines
  have hκz : ∀ p : (𝓡∂ 2).boundary S, κ p (κ p (z p)) = v p • z p := fun p => by
    have h1 : ∀ c : ℂ, κ p (c • z p) = (g p * c) • z p := fun c => by
      simpa using (hκB p c 0).1
    have h2 := h1 1
    rw [one_smul, mul_one] at h2
    rw [h2, h1, ← sq, hgv p p.2]
  have hstar : ContDiff ℝ ∞ (star : (Fin n → ℂ) → Fin n → ℂ) :=
    (starL' ℝ : (Fin n → ℂ) ≃L[ℝ] (Fin n → ℂ)).contDiff
  have hz₀ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ fun p => κ p (κ p (z p)) := by
    have h1 := ((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := Fin n → ℂ) (F := Fin n → ℂ)).contDiff
      (n := ∞)).restrict_scalars ℝ
    exact h1.contMDiff.comp (hκ.prodMk_space (h1.contMDiff.comp (hκ.prodMk_space hz.contMDiff)))
  have hμ₀ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, (Fin n → ℂ) →L[ℂ] ℂ) ∞
      fun p => ((μ p).comp (κ' p)).comp (κ' p) := by
    have h1 := ((isBoundedBilinearMap_comp (𝕜 := ℂ) (E := Fin n → ℂ) (F := Fin n → ℂ)
      (G := ℂ)).contDiff (n := ∞)).restrict_scalars ℝ
    exact h1.contMDiff.comp ((h1.contMDiff.comp (hz.contMDiff_form.prodMk_space hκ')).prodMk_space
      hκ')
  have hzz : ∀ p : (𝓡∂ 2).boundary S, LinearIndependent ℂ ![z p, star (z p)] := fun p =>
    LinearIndependent.pair_iff.2 fun s t hst => by
      have h1 := congrArg (μ p) hst
      rw [map_add, map_smul, map_smul, hz.form_apply, hz.form_star, smul_zero, add_zero,
        smul_eq_mul, mul_one, map_zero] at h1
      rw [h1, zero_smul, zero_add] at hst
      exact ⟨h1, (smul_eq_zero.1 hst).resolve_right (star_ne_zero.2 (hz.ne_zero p))⟩
  obtain ⟨Z, N, hZ, hN, hNZ, hends, hpath⟩ := exists_linePath (I := 𝓡∂ 2) hz₀ hz'.contMDiff
    (hstar.contMDiff.comp hz₀) (hstar.contMDiff.comp hz'.contMDiff) hμ₀ hz'.contMDiff_form
    (fun p => by
      show μ p (κ' p (κ' p (κ p (κ p (z p))))) = 1
      rw [(hκκ p _).2, (hκκ p _).2, hz.form_apply]) hz'.form_apply
    ((𝓡∂ 2).isClosed_boundary (M := S) (n := ∞) (by simp)) ((𝓡∂ 2).compl_boundary (M := S)).le
    (fun p hpS => by
      have h1 : ∀ d : ℂ, κ' p (d • star (z p)) = ((star (g p))⁻¹ * d) • star (z p) := fun d => by
        simpa using (hκB ⟨p, hpS⟩ 0 d).2
      show μ p (κ' p (κ' p (star (κ p (κ p (z p)))))) = 0
      rw [hκz ⟨p, hpS⟩, star_smul, h1, h1, map_smul, hz.form_star ⟨p, hpS⟩, smul_zero])
    (fun p hpS => hz'.form_star ⟨p, hpS⟩) (fun p hpS t ht => by
      obtain ⟨c, d, h1, h2⟩ := (hvp ⟨p, hpS⟩).2.2 t ht
      rw [← hκz] at h2
      have h3 := congrArg star h2
      simp only [star_add, star_smul, star_star, star_trivial] at h3
      show LinearIndependent ℂ ![(1 - t) • κ p (κ p (z p)) + t • z' p,
        (1 - t) • star (κ p (κ p (z p))) + t • star (z' p)]
      rw [h2, h3, add_comm (star c • star (z p))]
      exact linearIndependent_pair (hzz ⟨p, hpS⟩) h1) (L := fun p => (a p).comp (b p))
    (fun c => h.contMDiff _ (h.isSmoothAlong _ contMDiff_const)) fun p =>
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm ▸ hu.four_le_finrank_range hI h p
  -- the rotations
  let U : Set S := {p | ¬ Disjoint (connectedComponent p) ((𝓡∂ 2).boundary S)}
  have hU : ∀ p₀, ∀ᶠ p in 𝓝 p₀, (p ∈ U ↔ p₀ ∈ U) := fun p₀ => by
    filter_upwards [isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x := p₀))] with p hp
    show ¬ Disjoint (connectedComponent p) _ ↔ _
    rw [← connectedComponent_eq hp]
    rfl
  let T : ℝ × S → (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) := fun q =>
    if q.2 ∈ U then lineTurn (Z q) (N q) else Complex.I • .id ℂ (Fin n → ℂ)
  have hT1 : ∀ q, q.2 ∈ U → T q = lineTurn (Z q) (N q) := fun q hq => if_pos hq
  have hT0 : ∀ q, q.2 ∉ U → T q = Complex.I • .id ℂ (Fin n → ℂ) := fun q hq => if_neg hq
  have hT : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) ∞ T :=
    fun q₀ => by
      have h1 := continuous_snd.continuousAt.eventually (hU q₀.2)
      by_cases hq₀ : q₀.2 ∈ U
      · exact (contMDiff_lineTurn hZ hN q₀).congr_of_eventuallyEq
          (h1.mono fun q hq => hT1 q (hq.2 hq₀))
      · exact contMDiffAt_const.congr_of_eventuallyEq
          (h1.mono fun q hq => hT0 q fun h2 => hq₀ (hq.1 h2))
  have hZa : ∀ q, a q.2 (b q.2 (Z q)) = Z q := fun q => by
    obtain ⟨t, -, ⟨c, hc⟩, -⟩ := hpath q
    have h1 : a q.2 (b q.2 (κ q.2 (κ q.2 (z q.2)))) = κ q.2 (κ q.2 (z q.2)) :=
      (hκa _ _ (hκa _ _ (hz.apply_apply _)).1).1
    rw [hc]
    simp only [map_add, map_smul, h1, hz'.apply_apply, ContinuousLinearMap.comp_apply,
      h.apply_apply_apply]
  have key : ∀ s, IsBoundaryRotation J i u (fun p => bundleMap a b (T (s, p)) p) ∧
      ∀ p v, bundleMap a b (T (s, p)) p (bundleMap a b (T (s, p)) p v) = I p (I p v) := fun s => by
    refine h.isBoundaryRotation hu hI (hT.comp (contMDiff_const.prodMk contMDiff_id))
      (fun p w => ?_) (fun p w => ?_) fun p hpS m hm w => ?_
    · by_cases hpU : p ∈ U
      · simp only [hT1 (s, p) hpU, lineTurn_apply, h.apply_smul, map_sub, hZa (s, p),
          h.apply_apply_apply]
      · rw [hT0 (s, p) hpU]
        exact (h.apply_smul p Complex.I _).trans (congrArg _ (h.apply_apply_apply p w))
    · by_cases hpU : p ∈ U
      · rw [hT1 (s, p) hpU]
        exact lineTurn_lineTurn (hNZ _) _
      · rw [hT0 (s, p) hpU]
        show Complex.I • Complex.I • a p w = -a p w
        rw [smul_smul, Complex.I_mul_I, neg_one_smul]
    · obtain ⟨c, hc⟩ := hz.exists_eq hu hI h hf ⟨p, hpS⟩ hm w
      obtain ⟨t, ht, -, h1⟩ := hpath (s, p)
      obtain ⟨h1, h2⟩ := h1 hpS
      obtain ⟨c', d', h3, h4⟩ := (hvp ⟨p, hpS⟩).2.2 t ht
      rw [← hκz] at h4
      obtain ⟨e, he⟩ := exists_eq_smul_add_star (h1.trans h4) h3 c
      have h5 : N (s, p) (star (Z (s, p))) = 0 := by
        rw [h1, star_add, star_smul, star_smul, star_trivial (1 - t), star_trivial t]
        exact h2
      rw [hT1 (s, p) fun hd => disjoint_left.1 hd mem_connectedComponent hpS, hc, he]
      exact star_lineTurn (hNZ _) h5 e
  have hcl : ∀ p w, bundleMap a b (Complex.I • .id ℂ (Fin n → ℂ)) p w =
      -I p (I p (structureAt J (u p) w)) := fun p w => by
    show b p (Complex.I • a p w) = _
    rw [← h.apply_structure, h.apply_apply]
    rfl
  refine ⟨_, _, fun s p => bundleMap a b (T (s, p)) p, hk, fun p => ⟨?_, ?_⟩, fun s _ => (key s).1,
    fun s _ => (key s).2, fun w hw => h.contMDiff_bundleMap hu.contMDiff contMDiff_snd hT hw⟩
  · refine ContinuousLinearMap.ext fun w => ?_
    have hκb : ∀ y, a p (b p y) = y →
        bundleMap a b (κ p) p (bundleMap a b (κ p) p (b p y)) = b p (κ p (κ p y)) := fun y hy => by
      show b p (κ p (a p (b p (κ p (a p (b p y)))))) = _
      rw [hy, (hκa p y hy).1]
    have h1 := (hκa p _ (h.apply_apply_apply p w)).2
    have h2 := (hκa p _ h1).2
    show bundleMap a b (T (0, p)) p w = bundleMap a b (κ p) p (bundleMap a b (κ p) p (I p
      (b p (κ' p (a p (b p (κ' p (a p w))))))))
    rw [h1]
    by_cases hpU : p ∈ U
    · rw [hz.eq_bundleMap p hpU]
      show _ = bundleMap a b (κ p) p (bundleMap a b (κ p) p (b p (lineTurn (z p) (μ p)
        (a p (b p (κ' p (κ' p (a p w))))))))
      rw [h2, hκb, hT1 (0, p) hpU, (hends p).1.1, (hends p).1.2]
      · show b p (lineTurn _ _ (a p w)) = _
        rw [lineTurn_apply, lineTurn_apply, map_smul (κ p), map_smul (κ p), map_sub (κ p),
          map_sub (κ p), map_smul (κ p), map_smul (κ p), (hκκ p _).1, (hκκ p _).1]
        rfl
      · simp only [lineTurn_apply, h.apply_smul, map_sub, hz.apply_apply, h2]
    · rw [hA.1 p (not_not.1 hpU), ← hcl]
      show _ = bundleMap a b (κ p) p (bundleMap a b (κ p) p (b p (Complex.I •
        a p (b p (κ' p (κ' p (a p w)))))))
      rw [h2, hκb _ (by rw [h.apply_smul, h2]), hT0 (0, p) hpU, map_smul, map_smul, (hκκ p _).1,
        (hκκ p _).1]
      rfl
  · refine ContinuousLinearMap.ext fun w => ?_
    show bundleMap a b (T (1, p)) p w = I' p w
    by_cases hpU : p ∈ U
    · rw [hT1 (1, p) hpU, (hends p).2.1, (hends p).2.2]
      exact (hz'.eq_bundleMap p hpU w).symm
    · rw [hT0 (1, p) hpU, hA'.1 p (not_not.1 hpU) w, hp]
      exact hcl p w

end BareCurves
