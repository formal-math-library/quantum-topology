/-
Smooth isotopy extension for systems of closed curves with transversal double points.
-/
import Canon.Lemmas.Knot.SmoothIsotopyExtension

/-!
# Isotopy extension for closed curves with double points

A plane diagram is a system of closed curves which may cross: finitely many smooth `2π`-periodic
curves with nowhere vanishing velocity whose only multiple points are double points with linearly
independent tangents.  This file proves the isotopy extension theorem for smooth families of such
systems in which the double points stay at the same parameters: the family is carried along by a
smooth family of diffeomorphisms of the ambient space.

The method is that of `Knot.exists_diffeomorph_family_of_curveFamily` (no differential equation).
The new ingredient is the local model at a double point `γ i s = γ j t`: the map
`(x, y) ↦ γ i (s + x) + γ j (t + y) - γ i s` is an immersion, so near the double point there are
two smooth local parameters, one for each branch, and a function given on both branches which
takes the same value at the double point extends as the sum of its two restrictions minus that
value.

## Main results

* `Diagram.exists_open_forall_near_of_finset`: points of the curves near a given point have their
  parameters near the parameters of that point.
* `Diagram.exists_contDiffOn_leftInverse`: a smooth local left inverse of a map with injective
  derivative.
* `Diagram.exists_contDiff_extension_of_crossings`: smooth extension, with parameters, of
  functions on a system of curves with double points to the ambient space.
* `Diagram.exists_diffeomorph_family_of_extension`: isotopy extension for a family of curve
  systems, given the extension of the family from the curves of each time.
* `Diagram.exists_diffeomorph_family_of_crossingFamily`: isotopy extension for a family of
  systems of closed curves with transversal double points at constant parameters.
-/

open Set Function Topology
open scoped ContDiff Manifold NNReal

namespace Diagram

variable {ι : Type*} [Finite ι]

/-- **Nearby points have nearby parameters.** Let `γ i` be finitely many continuous
`2π`-periodic curves in a Hausdorff space, `x₀` a point, and `Q` a finite set of parameter points
`(i, s)` such that every parameter point mapped to `x₀` is one of `Q` up to a multiple of the
period.  Then for every `ε > 0` the point `x₀` has a neighbourhood `U` such that every parameter
point mapped into `U` is `ε`-close to a point of `Q`, up to a multiple of the period. -/
theorem exists_open_forall_near_of_finset {X : Type*} [TopologicalSpace X] [T2Space X]
    {γ : ι → ℝ → X} (hγ : ∀ i, Continuous (γ i)) (hper : ∀ i, Periodic (γ i) (2 * Real.pi))
    (x₀ : X) (Q : Finset (ι × ℝ))
    (hQ : ∀ i s, γ i s = x₀ → ∃ q ∈ Q, q.1 = i ∧ ∃ k : ℤ, s - q.2 = k * (2 * Real.pi))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧ ∀ x ∈ U, ∀ i s, γ i s = x →
      ∃ q ∈ Q, q.1 = i ∧ ∃ k : ℤ, |s - k * (2 * Real.pi) - q.2| < ε := by
  classical
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  -- the parameters of the `i`-th circle which are `ε`-close to a point of `Q`
  let W : ι → Set ℝ := fun i =>
    ⋃ q ∈ Q, ⋃ (_ : q.1 = i), ⋃ k : ℤ, {s : ℝ | |s - k * (2 * Real.pi) - q.2| < ε}
  have hW : ∀ i, IsOpen (W i) := fun i =>
    isOpen_biUnion fun q _ => isOpen_iUnion fun _ => isOpen_iUnion fun k =>
      isOpen_lt (by fun_prop) continuous_const
  have hWmem : ∀ i s, s ∈ W i ↔
      ∃ q ∈ Q, q.1 = i ∧ ∃ k : ℤ, |s - k * (2 * Real.pi) - q.2| < ε := by
    intro i s
    simp only [W, mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  let K : ι → Set ℝ := fun i => Icc 0 (2 * Real.pi) \ W i
  have hK : ∀ i, IsCompact (K i) := fun i => isCompact_Icc.diff (hW i)
  let A : Set X := ⋃ i, γ i '' K i
  have hA : IsClosed A := (isCompact_iUnion fun i => (hK i).image (hγ i)).isClosed
  have hx₀ : x₀ ∉ A := by
    simp only [A, mem_iUnion, mem_image, not_exists, not_and]
    intro i s hs h
    obtain ⟨q, hq, hqi, k, hk⟩ := hQ i s h
    refine hs.2 ((hWmem i s).2 ⟨q, hq, hqi, k, ?_⟩)
    have : s - k * (2 * Real.pi) - q.2 = 0 := sub_eq_zero.2
        (le_antisymm (sub_le_comm.1 hk.le) (le_sub_comm.1 hk.ge))
    rw [this, abs_zero]
    exact hε
  refine ⟨Aᶜ, hA.isOpen_compl, hx₀, fun x hx i s hs => ?_⟩
  -- reduce the parameter modulo the period
  set s' : ℝ := toIcoMod h2pi 0 s with hs'
  have hs'mem : s' ∈ Ico (0 : ℝ) (0 + 2 * Real.pi) := toIcoMod_mem_Ico h2pi _ _
  have hs'eq : s' = s - toIcoDiv h2pi 0 s • (2 * Real.pi) := rfl
  have hγs' : γ i s' = x := by
    rw [hs'eq, (hper i).sub_zsmul_eq]
    exact hs
  have hIcc : s' ∈ Icc (0 : ℝ) (2 * Real.pi) := ⟨hs'mem.1, by linarith [hs'mem.2]⟩
  have hs'W : s' ∈ W i := by
    by_contra hnW
    exact hx (mem_iUnion.mpr ⟨i, s', ⟨hIcc, hnW⟩, hγs'⟩)
  obtain ⟨q, hq, hqi, k, hk⟩ := (hWmem i s').1 hs'W
  refine ⟨q, hq, hqi, toIcoDiv h2pi 0 s + k, ?_⟩
  have : s - ((toIcoDiv h2pi 0 s + k : ℤ) : ℝ) * (2 * Real.pi) - q.2 =
      s' - k * (2 * Real.pi) - q.2 := by
    rw [hs'eq, zsmul_eq_mul]
    push_cast
    ring
  rw [this]
  exact hk

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Local left inverse of an immersion.** A smooth map `g` between finite-dimensional real
normed spaces whose derivative at `a` is injective has a smooth left inverse near `g a`: there
are an open set `W`, a map `σ` smooth on `W` and an open neighbourhood `V` of `a` such that `g`
maps `V` into `W` and `σ (g p) = p` for `p` in `V`. -/
theorem exists_contDiffOn_leftInverse {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {g : E' → E} (hg : ContDiff ℝ ∞ g) {a : E'}
    (hinj : Injective (fderiv ℝ g a)) :
    ∃ (W : Set E) (σ : E → E') (V : Set E'), IsOpen W ∧ ContDiffOn ℝ ∞ σ W ∧ IsOpen V ∧ a ∈ V ∧
      ∀ p ∈ V, g p ∈ W ∧ σ (g p) = p := by
  obtain ⟨q, hq, L, Θ, V, hVo, haV, -, hΘ, -, hV⟩ :=
    Manifold.exists_straightening (n := ∞) (by simp) isOpen_univ (mem_univ a) hg.contDiffOn hinj
  refine ⟨Θ.source, fun x => (L.symm (Θ x)).1, V, Θ.open_source, ?_, hVo, haV,
    fun p hp => ⟨(hV p hp).1, ?_⟩⟩
  · exact contDiff_fst.comp_contDiffOn (L.symm.contDiff.comp_contDiffOn hΘ)
  · change (L.symm (Θ (g p))).1 = p
    rw [(hV p hp).2]
    simp

/-- **Local extension off a system of curves with double points.** Let `γ i` be finitely many
smooth `2π`-periodic curves in a finite-dimensional space, with nowhere vanishing velocity, whose
multiple points are double points with linearly independent tangents.  Let `Φ u i` be a smooth
family of `2π`-periodic functions on the curves which take the same value at the two parameters of
every double point.  Every point `x₀` of the space has an open neighbourhood `U` on which the
functions are restrictions of one smooth map: `g (u, γ i s) = Φ u i s` whenever `γ i s ∈ U`. -/
theorem exists_local_extension_of_crossings {γ : ι → ℝ → E}
    (hγ : ∀ i, ContDiff ℝ ∞ (γ i)) (hper : ∀ i, Periodic (γ i) (2 * Real.pi))
    (hderiv : ∀ i t, deriv (γ i) t ≠ 0)
    (htrans : ∀ i j s t, γ i s = γ j t → ¬ (i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) →
      LinearIndependent ℝ ![deriv (γ i) s, deriv (γ j) t])
    (htriple : ∀ i j k s t r, γ i s = γ j t → γ j t = γ k r →
      (i = j ∧ ∃ m : ℤ, s - t = m * (2 * Real.pi)) ∨
        (j = k ∧ ∃ m : ℤ, t - r = m * (2 * Real.pi)) ∨
          (i = k ∧ ∃ m : ℤ, s - r = m * (2 * Real.pi)))
    {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Φ : P → ι → ℝ → V} (hΦ : ∀ i, ContDiff ℝ ∞ (fun p : P × ℝ => Φ p.1 i p.2))
    (hΦper : ∀ u i, Periodic (Φ u i) (2 * Real.pi))
    (hcompat : ∀ u i j s t, γ i s = γ j t → Φ u i s = Φ u j t) (x₀ : E) :
    ∃ U : Set E, IsOpen U ∧ x₀ ∈ U ∧ ∃ g : P × E → V, ContDiffOn ℝ ∞ g (univ ×ˢ U) ∧
      ∀ u, ∀ x ∈ U, ∀ i s, γ i s = x → g (u, x) = Φ u i s := by
  classical
  have hC : IsClosed (⋃ i, range (γ i)) :=
    (Knot.isCompact_iUnion_range_of_periodic (fun i => (hγ i).continuous) hper).isClosed
  by_cases hx₀ : x₀ ∈ ⋃ i, range (γ i)
  swap
  · -- away from the curves there is no condition
    refine ⟨(⋃ i, range (γ i))ᶜ, hC.isOpen_compl, hx₀, fun _ => 0, contDiffOn_const, ?_⟩
    intro u x hx i s hs
    exact absurd (mem_iUnion.mpr ⟨i, mem_range.mpr ⟨s, hs⟩⟩) hx
  obtain ⟨i₀, s₀, h₀⟩ := mem_iUnion.mp hx₀
  by_cases hdouble : ∃ j₀ t₀, γ j₀ t₀ = x₀ ∧ ¬ (i₀ = j₀ ∧ ∃ k : ℤ, s₀ - t₀ = k * (2 * Real.pi))
  · -- a double point: two local parameters
    obtain ⟨j₀, t₀, h₁, hne⟩ := hdouble
    let Ψ : ℝ × ℝ → E := fun p => γ i₀ (s₀ + p.1) + γ j₀ (t₀ + p.2) - x₀
    have hΨ : ContDiff ℝ ∞ Ψ :=
      (((hγ i₀).comp (contDiff_const.add contDiff_fst)).add
        ((hγ j₀).comp (contDiff_const.add contDiff_snd))).sub contDiff_const
    have hΨd : HasFDerivAt Ψ ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (deriv (γ i₀) s₀) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (γ j₀) t₀)) (0, 0) := by
      have h1 : HasFDerivAt (γ i₀) (ContinuousLinearMap.toSpanSingleton ℝ (deriv (γ i₀) s₀))
          (s₀ + ((0 : ℝ × ℝ)).1) := by
        simpa using ((hγ i₀).differentiable (by simp) s₀).hasDerivAt.hasFDerivAt
      have h2 : HasFDerivAt (γ j₀) (ContinuousLinearMap.toSpanSingleton ℝ (deriv (γ j₀) t₀))
          (t₀ + ((0 : ℝ × ℝ)).2) := by
        simpa using ((hγ j₀).differentiable (by simp) t₀).hasDerivAt.hasFDerivAt
      have h3 : HasFDerivAt (fun p : ℝ × ℝ => s₀ + p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) :=
        (hasFDerivAt_fst (p := ((0 : ℝ), (0 : ℝ)))).const_add s₀
      have h4 : HasFDerivAt (fun p : ℝ × ℝ => t₀ + p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) :=
        (hasFDerivAt_snd (p := ((0 : ℝ), (0 : ℝ)))).const_add t₀
      refine (((h1.comp (0, 0) h3).add (h2.comp (0, 0) h4)).sub_const x₀).congr_fderiv ?_
      ext <;> simp
    have hinj : Injective (fderiv ℝ Ψ (0, 0)) := by
      rw [hΨd.fderiv]
      intro p p' hpp
      have h5 := htrans i₀ j₀ s₀ t₀ (h₀.trans h₁.symm) hne
      rw [LinearIndependent.pair_iff] at h5
      have h6 : (p.1 - p'.1) • deriv (γ i₀) s₀ + (p.2 - p'.2) • deriv (γ j₀) t₀ = 0 := by
        have h7 : p.1 • deriv (γ i₀) s₀ + p.2 • deriv (γ j₀) t₀ =
            p'.1 • deriv (γ i₀) s₀ + p'.2 • deriv (γ j₀) t₀ := by simpa using hpp
        calc (p.1 - p'.1) • deriv (γ i₀) s₀ + (p.2 - p'.2) • deriv (γ j₀) t₀
            = (p.1 • deriv (γ i₀) s₀ + p.2 • deriv (γ j₀) t₀) -
                (p'.1 • deriv (γ i₀) s₀ + p'.2 • deriv (γ j₀) t₀) := by
              rw [sub_smul, sub_smul]
              abel
          _ = 0 := by rw [h7, sub_self]
      obtain ⟨h8, h9⟩ := h5 _ _ h6
      exact Prod.ext (sub_eq_zero.mp h8) (sub_eq_zero.mp h9)
    obtain ⟨W, σ, V₀, hWo, hσ, hV₀o, h0V₀, hV₀⟩ := exists_contDiffOn_leftInverse hΨ hinj
    obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.mp hV₀o (0, 0) h0V₀
    have hQ : ∀ i s, γ i s = x₀ → ∃ q ∈ ({(i₀, s₀), (j₀, t₀)} : Finset (ι × ℝ)), q.1 = i ∧
        ∃ k : ℤ, s - q.2 = k * (2 * Real.pi) := by
      intro i s hs
      rcases htriple i i₀ j₀ s s₀ t₀ (hs.trans h₀.symm) (h₀.trans h₁.symm) with h | h | h
      · exact ⟨(i₀, s₀), by simp, h.1.symm, h.2⟩
      · exact absurd h hne
      · exact ⟨(j₀, t₀), by simp, h.1.symm, h.2⟩
    obtain ⟨U₁, hU₁o, hx₀U₁, hU₁⟩ := exists_open_forall_near_of_finset
      (fun i => (hγ i).continuous) hper x₀ {(i₀, s₀), (j₀, t₀)} hQ hε
    have hΨ0 : Ψ (0, 0) = x₀ := by simp [Ψ, h₀, h₁]
    refine ⟨W ∩ U₁, hWo.inter hU₁o, ⟨hΨ0 ▸ (hV₀ (0, 0) h0V₀).1, hx₀U₁⟩,
      fun z => Φ z.1 i₀ (s₀ + (σ z.2).1) + Φ z.1 j₀ (t₀ + (σ z.2).2) - Φ z.1 i₀ s₀, ?_, ?_⟩
    · have hσ' : ContDiffOn ℝ ∞ (fun z : P × E => σ z.2) (univ ×ˢ (W ∩ U₁)) :=
        hσ.comp contDiff_snd.contDiffOn fun z hz => hz.2.1
      have h1 : ContDiffOn ℝ ∞ (fun z : P × E => (z.1, s₀ + (σ z.2).1)) (univ ×ˢ (W ∩ U₁)) :=
        contDiff_fst.contDiffOn.prodMk (contDiffOn_const.add (contDiff_fst.comp_contDiffOn hσ'))
      have h2 : ContDiffOn ℝ ∞ (fun z : P × E => (z.1, t₀ + (σ z.2).2)) (univ ×ˢ (W ∩ U₁)) :=
        contDiff_fst.contDiffOn.prodMk (contDiffOn_const.add (contDiff_snd.comp_contDiffOn hσ'))
      have h3 : ContDiffOn ℝ ∞ (fun z : P × E => (z.1, s₀)) (univ ×ˢ (W ∩ U₁)) :=
        contDiff_fst.contDiffOn.prodMk contDiffOn_const
      exact (((hΦ i₀).comp_contDiffOn h1).add ((hΦ j₀).comp_contDiffOn h2)).sub
        ((hΦ i₀).comp_contDiffOn h3)
    · intro u x hx i s hs
      obtain ⟨q, hq, hqi, k, hk⟩ := hU₁ x hx.2 i s hs
      have hc : Φ u i₀ s₀ = Φ u j₀ t₀ := hcompat u i₀ j₀ s₀ t₀ (h₀.trans h₁.symm)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · -- the point lies on the first branch
        simp only at hqi hk
        subst hqi
        set a : ℝ := s - k * (2 * Real.pi) - s₀ with ha
        have haV : ((a, 0) : ℝ × ℝ) ∈ V₀ := hεV (by
          rw [Metric.mem_ball, Prod.dist_eq]
          simpa [Real.dist_eq] using hk)
        have hxa : Ψ (a, 0) = x := by
          have h1 : s₀ + a = s - k * (2 * Real.pi) := by rw [ha]; ring
          simp only [Ψ, h1, add_zero, h₁, add_sub_cancel_right]
          rw [(hper i₀).sub_int_mul_eq]
          exact hs
        have hσx : σ x = (a, 0) := by rw [← hxa]; exact (hV₀ (a, 0) haV).2
        have h2 : s₀ + a = s - k * (2 * Real.pi) := by rw [ha]; ring
        change Φ u i₀ (s₀ + (σ x).1) + Φ u j₀ (t₀ + (σ x).2) - Φ u i₀ s₀ = Φ u i₀ s
        rw [hσx]
        simp only [add_zero, h2, hc, add_sub_cancel_right]
        exact (hΦper u i₀).sub_int_mul_eq k
      · -- the point lies on the second branch
        simp only at hqi hk
        subst hqi
        set b : ℝ := s - k * (2 * Real.pi) - t₀ with hb
        have hbV : ((0, b) : ℝ × ℝ) ∈ V₀ := hεV (by
          rw [Metric.mem_ball, Prod.dist_eq]
          simpa [Real.dist_eq] using hk)
        have hxb : Ψ (0, b) = x := by
          have h1 : t₀ + b = s - k * (2 * Real.pi) := by rw [hb]; exact add_sub_cancel _ _
          simp only [Ψ, h1, add_zero, h₀, add_sub_cancel_left]
          rw [(hper j₀).sub_int_mul_eq]
          exact hs
        have hσx : σ x = (0, b) := by rw [← hxb]; exact (hV₀ (0, b) hbV).2
        have h2 : t₀ + b = s - k * (2 * Real.pi) := by rw [hb]; exact add_sub_cancel _ _
        change Φ u i₀ (s₀ + (σ x).1) + Φ u j₀ (t₀ + (σ x).2) - Φ u i₀ s₀ = Φ u j₀ s
        rw [hσx]
        simp only [add_zero, h2, add_sub_cancel_left]
        exact (hΦper u j₀).sub_int_mul_eq k
  · -- a simple point: one local parameter
    push Not at hdouble
    have hinj : Injective (fderiv ℝ (γ i₀) s₀) := by
      intro x y hxy
      have h1 : x • deriv (γ i₀) s₀ = y • deriv (γ i₀) s₀ := by
        simpa [fderiv_eq_smul_deriv] using hxy
      exact smul_left_injective ℝ (hderiv i₀ s₀) h1
    obtain ⟨W, σ, V₀, hWo, hσ, hV₀o, h0V₀, hV₀⟩ := exists_contDiffOn_leftInverse (hγ i₀) hinj
    obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.mp hV₀o s₀ h0V₀
    have hQ : ∀ i s, γ i s = x₀ → ∃ q ∈ ({(i₀, s₀)} : Finset (ι × ℝ)), q.1 = i ∧
        ∃ k : ℤ, s - q.2 = k * (2 * Real.pi) := by
      intro i s hs
      obtain ⟨rfl, k, hk⟩ := hdouble i s hs
      exact ⟨(i₀, s₀), by simp, rfl, -k, by push_cast; linarith⟩
    obtain ⟨U₁, hU₁o, hx₀U₁, hU₁⟩ := exists_open_forall_near_of_finset
      (fun i => (hγ i).continuous) hper x₀ {(i₀, s₀)} hQ hε
    refine ⟨W ∩ U₁, hWo.inter hU₁o, ⟨h₀ ▸ (hV₀ s₀ h0V₀).1, hx₀U₁⟩,
      fun z => Φ z.1 i₀ (σ z.2), ?_, ?_⟩
    · have h1 : ContDiffOn ℝ ∞ (fun z : P × E => (z.1, σ z.2)) (univ ×ˢ (W ∩ U₁)) :=
        contDiff_fst.contDiffOn.prodMk (hσ.comp contDiff_snd.contDiffOn fun z hz => hz.2.1)
      exact (hΦ i₀).comp_contDiffOn h1
    · intro u x hx i s hs
      obtain ⟨q, hq, hqi, k, hk⟩ := hU₁ x hx.2 i s hs
      rw [Finset.mem_singleton] at hq
      subst hq
      simp only at hqi hk
      subst hqi
      have hsV : s - k * (2 * Real.pi) ∈ V₀ := hεV (by
        rw [Metric.mem_ball, Real.dist_eq]
        exact hk)
      have hxs : γ i₀ (s - k * (2 * Real.pi)) = x := by
        rw [(hper i₀).sub_int_mul_eq]
        exact hs
      have hσx : σ x = s - k * (2 * Real.pi) := by
        rw [← hxs]
        exact (hV₀ _ hsV).2
      change Φ u i₀ (σ x) = Φ u i₀ s
      rw [hσx]
      exact (hΦper u i₀).sub_int_mul_eq k

/-- **Smooth extension off a system of curves with double points, with parameters.** Let `γ i` be
finitely many smooth `2π`-periodic curves in a finite-dimensional space `E`, with nowhere
vanishing velocity, whose multiple points are double points with linearly independent tangents.
Every smooth family `Φ u i` of `2π`-periodic functions on the curves, depending on a parameter
`u` and taking the same value at the two parameters of every double point, is the restriction of
one smooth map `G` of parameter and ambient point: `G (u, γ i s) = Φ u i s`. -/
theorem exists_contDiff_extension_of_crossings {γ : ι → ℝ → E}
    (hγ : ∀ i, ContDiff ℝ ∞ (γ i)) (hper : ∀ i, Periodic (γ i) (2 * Real.pi))
    (hderiv : ∀ i t, deriv (γ i) t ≠ 0)
    (htrans : ∀ i j s t, γ i s = γ j t → ¬ (i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) →
      LinearIndependent ℝ ![deriv (γ i) s, deriv (γ j) t])
    (htriple : ∀ i j k s t r, γ i s = γ j t → γ j t = γ k r →
      (i = j ∧ ∃ m : ℤ, s - t = m * (2 * Real.pi)) ∨
        (j = k ∧ ∃ m : ℤ, t - r = m * (2 * Real.pi)) ∨
          (i = k ∧ ∃ m : ℤ, s - r = m * (2 * Real.pi)))
    {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Φ : P → ι → ℝ → V} (hΦ : ∀ i, ContDiff ℝ ∞ (fun p : P × ℝ => Φ p.1 i p.2))
    (hΦper : ∀ u i, Periodic (Φ u i) (2 * Real.pi))
    (hcompat : ∀ u i j s t, γ i s = γ j t → Φ u i s = Φ u j t) :
    ∃ G : P × E → V, ContDiff ℝ ∞ G ∧ ∀ u i s, G (u, γ i s) = Φ u i s := by
  classical
  -- the values allowed at a point: prescribed on the curves, arbitrary elsewhere
  let t : P × E → Set V := fun y => {v | ∀ i s, γ i s = y.2 → v = Φ y.1 i s}
  have ht : ∀ y, Convex ℝ (t y) := by
    intro y v hv w hw a b _ _ hab i s hs
    rw [hv i s hs, hw i s hs, ← add_smul, hab, one_smul]
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local (I := 𝓘(ℝ, P × E))
    (n := (⊤ : ℕ∞)) ht (by
    intro y
    obtain ⟨U, hUo, hU, g, hg, hgU⟩ := exists_local_extension_of_crossings hγ hper hderiv htrans
      htriple hΦ hΦper hcompat y.2
    refine ⟨univ ×ˢ U, ?_, g, ?_, ?_⟩
    · rw [← Prod.mk.eta (p := y)]
      exact prod_mem_nhds Filter.univ_mem (hUo.mem_nhds hU)
    · rw [contMDiffOn_iff_contDiffOn]
      exact hg
    · rintro z ⟨-, hz⟩ i s hs
      exact hgU z.1 z.2 hz i s hs)
  exact ⟨g, contMDiff_iff_contDiff.mp g.contMDiff, fun u i s => hg (u, γ i s) i s rfl⟩

/-- **Isotopy extension from extensions of the family.** Let `F u` be a family of systems of
finitely many continuous `2π`-periodic curves in a finite-dimensional space.  Suppose that for
every time `u₀` the whole family is the restriction to the curves of time `u₀` of a smooth map:
`G (u, F u₀ i s) = F u i s`.  Then for any two times `a`, `b` there is a family of diffeomorphisms
`ψ s` of the space, smooth in `(s, x)`, with `ψ 0` the identity and `ψ 1 ∘ F a i = F b i` for
every `i`; all `ψ s` are the identity outside one compact set. -/
theorem exists_diffeomorph_family_of_extension {F : ℝ → ι → ℝ → E}
    (hcont : ∀ u i, Continuous (F u i)) (hper : ∀ u i, Periodic (F u i) (2 * Real.pi))
    (hext : ∀ u₀, ∃ G : ℝ × E → E, ContDiff ℝ ∞ G ∧ ∀ u i s, G (u, F u₀ i s) = F u i s)
    (a b : ℝ) :
    ∃ ψ : ℝ → E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E, ContDiff ℝ ∞ (fun p : ℝ × E => ψ p.1 p.2) ∧
      ψ 0 = Diffeomorph.refl 𝓘(ℝ, E) E ∞ ∧ (∀ i t, ψ 1 (F a i t) = F b i t) ∧
      ∃ K : Set E, IsCompact K ∧ ∀ s, ∀ x ∉ K, ψ s x = x := by
  classical
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  -- the relation between two times asserted by the statement is reflexive and transitive
  let Rel : ℝ → ℝ → Prop := fun a b =>
    ∃ ψ : ℝ → E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E, ContDiff ℝ ∞ (fun p : ℝ × E => ψ p.1 p.2) ∧
      ψ 0 = Diffeomorph.refl 𝓘(ℝ, E) E ∞ ∧ (∀ i t, ψ 1 (F a i t) = F b i t) ∧
      ∃ K : Set E, IsCompact K ∧ ∀ s, ∀ x ∉ K, ψ s x = x
  have hrefl : ∀ a, Rel a a := fun a =>
    ⟨fun _ => Diffeomorph.refl 𝓘(ℝ, E) E ∞, contDiff_snd, rfl, fun _ _ => rfl, ∅,
      isCompact_empty, fun _ _ _ => rfl⟩
  have htrans : ∀ a b c, Rel a b → Rel b c → Rel a c := by
    rintro a b c ⟨ψ, hψ, hψ0, hψ1, K, hK, hψK⟩ ⟨ψ', hψ', hψ'0, hψ'1, K', hK', hψ'K⟩
    refine ⟨fun s => (ψ s).trans (ψ' s), ?_, ?_, ?_, K ∪ K', hK.union hK', ?_⟩
    · change ContDiff ℝ ∞ fun p : ℝ × E => ψ' p.1 (ψ p.1 p.2)
      exact hψ'.comp (contDiff_fst.prodMk hψ)
    · change (ψ 0).trans (ψ' 0) = _
      rw [hψ0, hψ'0, Diffeomorph.trans_refl]
    · intro i t
      change ψ' 1 (ψ 1 (F a i t)) = F c i t
      rw [hψ1, hψ'1]
    · intro s x hx
      change ψ' s (ψ s x) = x
      rw [hψK s x fun h => hx (Or.inl h), hψ'K s x fun h => hx (Or.inr h)]
  -- locally in time: every time has a neighbourhood of times related to each other
  have hnear : ∀ u₀ : ℝ, ∃ δ > 0, ∀ a b, |a - u₀| < δ → |b - u₀| < δ → Rel a b := by
    intro u₀
    obtain ⟨G, hG, hGF⟩ := hext u₀
    -- a cut-off function equal to one on the curves at time `u₀`
    obtain ⟨R₀, hR₀⟩ := (Knot.isCompact_iUnion_range_of_periodic (fun i => hcont u₀ i)
      (hper u₀)).isBounded.subset_closedBall (0 : E)
    set R : ℝ := max R₀ 1 with hRdef
    have hRpos : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hR : (⋃ i, range (F u₀ i)) ⊆ Metric.closedBall (0 : E) R :=
      hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
    let χ : ContDiffBump (0 : E) := ⟨R, R + 1, hRpos, lt_add_of_pos_right _ zero_lt_one⟩
    -- the displacement from time `u₀` to time `u`, extended and cut off
    let H : ℝ × E → E := fun p => χ p.2 • (G p - G (u₀, p.2))
    have hH : ContDiff ℝ ∞ H :=
      (χ.contDiff.comp contDiff_snd).smul (hG.sub (hG.comp (contDiff_const.prodMk contDiff_snd)))
    have hH0 : ∀ x, H (u₀, x) = 0 := fun x => by simp [H]
    have hHK : ∀ u x, x ∉ Metric.closedBall (0 : E) (R + 1) → H (u, x) = 0 := by
      intro u x hx
      have h1 : χ x = 0 :=
        χ.zero_of_le_dist (le_of_lt (not_le.mp fun h => hx (Metric.mem_closedBall.mpr h)))
      simp [H, h1]
    have hHγ : ∀ u i s, H (u, F u₀ i s) = F u i s - F u₀ i s := by
      intro u i s
      have h1 : χ (F u₀ i s) = 1 :=
        χ.one_of_mem_closedBall (hR (mem_iUnion.mpr ⟨i, mem_range_self s⟩))
      simp [H, h1, hGF]
    obtain ⟨δ, hδ, hLip⟩ := SmoothPerturbation.exists_forall_lipschitzWith hH
      (isCompact_closedBall 0 (R + 1)) hHK hH0 (c := 1 / 2) (by norm_num)
    have hc : (1 / 2 : ℝ≥0) < 1 := by norm_num
    have hsm : ∀ u, ContDiff ℝ ∞ fun x => H (u, x) := fun u =>
      hH.comp (contDiff_const.prodMk contDiff_id)
    refine ⟨δ, hδ, fun a b ha hb => ?_⟩
    -- a smooth time change with values between `a` and `b`
    let τ : ℝ → ℝ := fun s => a + (b - a) * Real.smoothTransition s
    have hτ : ∀ s, |τ s - u₀| < δ := by
      intro s
      have h0 := Real.smoothTransition.nonneg s
      have h1 := Real.smoothTransition.le_one s
      rw [abs_lt] at ha hb ⊢
      simp only [τ]
      rcases le_total a b with hab | hab
      · have h2 := mul_nonneg (sub_nonneg.mpr hab) h0
        have h3 := mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr h1)
        constructor <;> nlinarith
      · have h2 := mul_nonneg (sub_nonneg.mpr hab) h0
        have h3 := mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr h1)
        constructor <;> nlinarith
    have hτsm : ContDiff ℝ ∞ τ :=
      contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff)
    -- the diffeomorphism `x ↦ x + H (u, x)` carries the curves at time `u₀` to those at time `u`
    let φ : ∀ u, |u - u₀| < δ → E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E := fun u hu =>
      SmoothPerturbation.diffeomorph (fun x => H (u, x)) (hLip u hu) hc (hsm u)
    have hφ : ∀ u hu x, φ u hu x = x + H (u, x) := fun u hu x => rfl
    have hφsymm : ∀ x, x ∉ Metric.closedBall (0 : E) (R + 1) → (φ a ha).symm x = x := by
      intro x hx
      have h1 : φ a ha x = x := by rw [hφ a ha, hHK a x hx, add_zero]
      nth_rewrite 1 [← h1]
      exact (φ a ha).symm_apply_apply x
    have hφγ : ∀ i t, (φ a ha).symm (F a i t) = F u₀ i t := by
      intro i t
      have h1 : φ a ha (F u₀ i t) = F a i t := by rw [hφ a ha, hHγ]; abel
      rw [← h1]
      exact (φ a ha).symm_apply_apply _
    refine ⟨fun s => (φ a ha).symm.trans (φ (τ s) (hτ s)), ?_, ?_, ?_,
      Metric.closedBall 0 (R + 1), isCompact_closedBall _ _, ?_⟩
    · have h1 : ContDiff ℝ ∞ (φ a ha).symm := contMDiff_iff_contDiff.mp (φ a ha).symm.contMDiff
      have h2 : ContDiff ℝ ∞ fun p : ℝ × E => (τ p.1, (φ a ha).symm p.2) :=
        (hτsm.comp contDiff_fst).prodMk (h1.comp contDiff_snd)
      change ContDiff ℝ ∞ fun p : ℝ × E => (φ a ha).symm p.2 + H (τ p.1, (φ a ha).symm p.2)
      exact (h1.comp contDiff_snd).add (hH.comp h2)
    · ext x
      have hτ0 : τ 0 = a := by simp [τ, Real.smoothTransition.zero]
      change (φ a ha).symm x + H (τ 0, (φ a ha).symm x) = x
      rw [hτ0, ← hφ a ha]
      exact (φ a ha).apply_symm_apply x
    · intro i t
      have hτ1 : τ 1 = b := by simp [τ, Real.smoothTransition.one]
      change (φ a ha).symm (F a i t) + H (τ 1, (φ a ha).symm (F a i t)) = F b i t
      rw [hφγ, hτ1, hHγ]
      abel
    · intro s x hx
      change (φ a ha).symm x + H (τ s, (φ a ha).symm x) = x
      rw [hφsymm x hx, hHK _ x hx, add_zero]
  -- the set of times reachable from `a` is open and closed
  have hclopen : IsClopen {b | Rel a b} := by
    constructor
    · rw [← closure_subset_iff_isClosed]
      intro b hb
      obtain ⟨δ, hδ, hloc⟩ := hnear b
      obtain ⟨c, hc, hcb⟩ := Metric.mem_closure_iff.mp hb δ hδ
      refine htrans a c b hc (hloc c b ?_ (by simpa using hδ))
      rw [← Real.dist_eq, dist_comm]
      exact hcb
    · rw [Metric.isOpen_iff]
      intro b hb
      obtain ⟨δ, hδ, hloc⟩ := hnear b
      refine ⟨δ, hδ, fun c hc => htrans a b c hb (hloc b c (by simpa using hδ) ?_)⟩
      rw [← Real.dist_eq]
      exact hc
  have huniv : {b | Rel a b} = univ := hclopen.eq_univ ⟨a, hrefl a⟩
  exact Set.eq_univ_iff_forall.mp huniv b

/-- **Isotopy extension for curves with double points at constant parameters.** Let `F u` be a
smooth family of systems of finitely many closed curves in a finite-dimensional real normed space:
the maps `(u, t) ↦ F u i t` are smooth and for every `u` the curves `F u i` are `2π`-periodic with
nowhere vanishing velocity.  Suppose that two parameter points have the same image at one time
exactly if they have the same image at time `0`, that the two tangents at such a double point are
linearly independent at all times, and that no three distinct parameter points have the same
image.  Then for any two times `a`, `b` there is a family of diffeomorphisms `ψ s` of the space,
smooth in `(s, x)`, with `ψ 0` the identity and `ψ 1 ∘ F a i = F b i` for every `i`; all `ψ s`
are the identity outside one compact set. -/
theorem exists_diffeomorph_family_of_crossingFamily {F : ℝ → ι → ℝ → E}
    (hF : ∀ i, ContDiff ℝ ∞ (fun p : ℝ × ℝ => F p.1 i p.2))
    (hper : ∀ u i, Periodic (F u i) (2 * Real.pi)) (hderiv : ∀ u i t, deriv (F u i) t ≠ 0)
    (hconst : ∀ u i j s t, F u i s = F u j t ↔ F 0 i s = F 0 j t)
    (htrans : ∀ u i j s t, F u i s = F u j t → ¬ (i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) →
      LinearIndependent ℝ ![deriv (F u i) s, deriv (F u j) t])
    (htriple : ∀ i j k s t r, F 0 i s = F 0 j t → F 0 j t = F 0 k r →
      (i = j ∧ ∃ m : ℤ, s - t = m * (2 * Real.pi)) ∨
        (j = k ∧ ∃ m : ℤ, t - r = m * (2 * Real.pi)) ∨
          (i = k ∧ ∃ m : ℤ, s - r = m * (2 * Real.pi)))
    (a b : ℝ) :
    ∃ ψ : ℝ → E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E, ContDiff ℝ ∞ (fun p : ℝ × E => ψ p.1 p.2) ∧
      ψ 0 = Diffeomorph.refl 𝓘(ℝ, E) E ∞ ∧ (∀ i t, ψ 1 (F a i t) = F b i t) ∧
      ∃ K : Set E, IsCompact K ∧ ∀ s, ∀ x ∉ K, ψ s x = x := by
  have hγ : ∀ u i, ContDiff ℝ ∞ (F u i) := fun u i =>
    (hF i).comp (contDiff_const.prodMk contDiff_id)
  refine exists_diffeomorph_family_of_extension (fun u i => (hγ u i).continuous) hper
    (fun u₀ => ?_) a b
  exact exists_contDiff_extension_of_crossings (hγ u₀) (hper u₀) (hderiv u₀) (htrans u₀)
    (fun i j k s t r h h' => htriple i j k s t r ((hconst u₀ i j s t).1 h)
      ((hconst u₀ j k t r).1 h'))
    (P := ℝ) (Φ := F) hF hper
    (fun u i j s t h => (hconst u i j s t).2 ((hconst u₀ i j s t).1 h))

/-- **Isotopy extension for curves with double points, over an interval of times.** Let `F u` be
a jointly smooth family of curves in a finite-dimensional real normed space which for every time
`u` of `[a, b]` is a system of closed curves (`2π`-periodic, nowhere vanishing velocity) whose
double points are those of the time `a`, at the same parameters and with linearly independent
tangents, the system of time `a` having no triple point.  Then there is a family of
diffeomorphisms `ψ s` of the space, smooth in `(s, x)`, with `ψ 0` the identity and
`ψ 1 ∘ F a i = F b i` for every `i`; all `ψ s` are the identity outside one compact set. -/
theorem exists_diffeomorph_family_of_crossingFamily_Icc {F : ℝ → ι → ℝ → E} {a b : ℝ}
    (hab : a ≤ b) (hF : ∀ i, ContDiff ℝ ∞ (fun p : ℝ × ℝ => F p.1 i p.2))
    (hper : ∀ u ∈ Icc a b, ∀ i, Periodic (F u i) (2 * Real.pi))
    (hderiv : ∀ u ∈ Icc a b, ∀ i t, deriv (F u i) t ≠ 0)
    (hconst : ∀ u ∈ Icc a b, ∀ i j s t, F u i s = F u j t ↔ F a i s = F a j t)
    (htrans : ∀ u ∈ Icc a b, ∀ i j s t, F u i s = F u j t →
      ¬ (i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) →
      LinearIndependent ℝ ![deriv (F u i) s, deriv (F u j) t])
    (htriple : ∀ i j k s t r, F a i s = F a j t → F a j t = F a k r →
      (i = j ∧ ∃ m : ℤ, s - t = m * (2 * Real.pi)) ∨
        (j = k ∧ ∃ m : ℤ, t - r = m * (2 * Real.pi)) ∨
          (i = k ∧ ∃ m : ℤ, s - r = m * (2 * Real.pi))) :
    ∃ ψ : ℝ → E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E, ContDiff ℝ ∞ (fun p : ℝ × E => ψ p.1 p.2) ∧
      ψ 0 = Diffeomorph.refl 𝓘(ℝ, E) E ∞ ∧ (∀ i t, ψ 1 (F a i t) = F b i t) ∧
      ∃ K : Set E, IsCompact K ∧ ∀ s, ∀ x ∉ K, ψ s x = x := by
  -- run through the times of `[a, b]` by a smooth function
  let τ : ℝ → ℝ := fun v => a + (b - a) * Real.smoothTransition v
  have hτ : ∀ v, τ v ∈ Icc a b := by
    intro v
    have h0 := Real.smoothTransition.nonneg v
    have h1 := Real.smoothTransition.le_one v
    have h2 := mul_nonneg (sub_nonneg.mpr hab) h0
    have h3 := mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr h1)
    constructor <;> simp only [τ] <;> nlinarith
  have hτ0 : τ 0 = a := by simp [τ, Real.smoothTransition.zero]
  have hτ1 : τ 1 = b := by simp [τ, Real.smoothTransition.one]
  have hjoint : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F (τ p.1) i p.2 := by
    intro i
    have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => (τ p.1, p.2) :=
      ((contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff)).comp
        contDiff_fst).prodMk contDiff_snd
    exact (hF i).comp h
  have hc : ∀ v i j s t, F (τ v) i s = F (τ v) j t ↔ F (τ 0) i s = F (τ 0) j t := by
    intro v i j s t
    rw [hτ0]
    exact hconst _ (hτ v) i j s t
  obtain ⟨ψ, hψ, hψ0, hψ1, hK⟩ := exists_diffeomorph_family_of_crossingFamily
    (F := fun v => F (τ v)) hjoint (fun v => hper _ (hτ v)) (fun v => hderiv _ (hτ v)) hc
    (fun v => htrans _ (hτ v)) (by simpa only [hτ0] using htriple) 0 1
  refine ⟨ψ, hψ, hψ0, fun i t => ?_, hK⟩
  have h := hψ1 i t
  simp only [hτ0, hτ1] at h
  exact h

end Diagram
