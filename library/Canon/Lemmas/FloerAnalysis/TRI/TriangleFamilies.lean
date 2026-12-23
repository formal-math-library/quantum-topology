/-
Families of nearly symmetric structures over the triangle exist, and any two are joined.
-/
import Canon.Lemmas.FloerAnalysis.TRI.FamilyInterpolation
import Canon.Lemmas.FloerAnalysis.TRI.TriangleEnds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Existence and connectedness of the families over the triangle

For three nearly symmetric paths there is one smooth family over the closed disc without the
vertices `-i`, `-1`, `i` that is nearly symmetric at every point and is, on the ends of every
length `T ≥ 1`, the path of that vertex in the strip coordinate of the end.  Two such families are
joined by a smooth family with one more real parameter that is constant where they agree, so it
keeps the ends.

## Main results

* `FloerAnalysis.exists_vertex_weights`: weights and coordinates independent of the paths.
* `FloerAnalysis.exists_family_with_ends`: existence.
* `FloerAnalysis.exists_joining_family`: the joining family.
-/

open scoped Manifold ContDiff Topology
open Set Metric HeegaardFloer FloerAnalysis.Scaling

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {V : Set (SymmetricProductSpace S d)}
  (hV : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Function.Injective p} ⊆ V)
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  (hg : ∀ (p : S) (v w : ℂ), g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w)

/-- Weights and coordinates for a family with prescribed paths at the three vertices, none of
which depends on the paths: on the ends of every length `T ≥ 1` the weight of that vertex is one,
the others vanish, and its coordinate is the strip coordinate of the end. -/
theorem exists_vertex_weights :
    ∃ c σ : Fin 3 → ℂ → ℝ,
      (∀ k, ContDiffOn ℝ ∞ (c k) (closedBall (0 : ℂ) 1 \ {-Complex.I, -1, Complex.I})) ∧
      (∀ k, ∀ z ∈ closedBall (0 : ℂ) 1 \ {-Complex.I, -1, Complex.I}, 0 ≤ c k z) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1 \ {-Complex.I, -1, Complex.I}, ∑ k, c k z ≤ 1) ∧
      (∀ k, ContDiffOn ℝ ∞ (σ k) (closedBall (0 : ℂ) 1 \ {-Complex.I, -1, Complex.I})) ∧
      (∀ k, MapsTo (σ k) (closedBall (0 : ℂ) 1 \ {-Complex.I, -1, Complex.I}) (Icc 0 1)) ∧
      ∀ T : ℝ, 1 ≤ T → ∀ z ∈ closedBall (0 : ℂ) 1 \ {-Complex.I, -1, Complex.I},
        (Real.exp (Real.pi * T) * ‖1 - Complex.I * z‖ < ‖1 + Complex.I * z‖ →
            c 0 z = 1 ∧ (∀ j, j ≠ 0 → c j z = 0) ∧ σ 0 z = stripCoordinate z) ∧
        (Real.exp (Real.pi * T) * ‖1 - Complex.I * (Complex.I * z)‖ <
            ‖1 + Complex.I * (Complex.I * z)‖ →
            c 1 z = 1 ∧ (∀ j, j ≠ 1 → c j z = 0) ∧ σ 1 z = stripCoordinate (Complex.I * z)) ∧
        (Real.exp (Real.pi * T) * ‖1 + Complex.I * z‖ < ‖1 - Complex.I * z‖ →
            c 2 z = 1 ∧ (∀ j, j ≠ 2 → c j z = 0) ∧ σ 2 z = stripCoordinate z) := by
  set D := closedBall (0 : ℂ) 1 \ {-Complex.I, -1, Complex.I} with hD
  obtain ⟨χ₀, hχ₀, hχ₀01, hχ₀1, hχ₀0⟩ := exists_contDiff_vertexCutoff (-Complex.I)
  obtain ⟨χ₁, hχ₁, hχ₁01, hχ₁1, hχ₁0⟩ := exists_contDiff_vertexCutoff (-1)
  obtain ⟨χ₂, hχ₂, hχ₂01, hχ₂1, hχ₂0⟩ := exists_contDiff_vertexCutoff Complex.I
  let f : ContDiffBump (-1 : ℂ) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  let s : ℂ → ℝ := fun z => f z * stripCoordinate (Complex.I * z)
  have hmem : ∀ z ∈ D, ‖z‖ ≤ 1 ∧ z ≠ -Complex.I ∧ z ≠ -1 ∧ z ≠ Complex.I := fun z hz => by
    simpa [hD, mem_sdiff] using hz
  have hIz : ∀ z ∈ D, z ≠ 1 → Complex.I * z ≠ -Complex.I ∧ Complex.I * z ≠ Complex.I := by
    refine fun z hz h1 => ⟨fun h => (hmem z hz).2.2.1 ?_, fun h => h1 ?_⟩
    · exact mul_left_cancel₀ Complex.I_ne_zero (h.trans (by ring))
    · exact mul_left_cancel₀ Complex.I_ne_zero (h.trans (mul_one _).symm)
  have h1far : ∀ z : ℂ, ‖z - 1‖ < 1 → 3 / 4 ≤ dist z (-1) := fun z hz => by
    rw [dist_eq_norm]
    have h2 : ‖(1 : ℂ) - -1‖ ≤ ‖(1 : ℂ) - z‖ + ‖z - -1‖ := norm_sub_le_norm_sub_add_norm_sub ..
    rw [norm_sub_rev (1 : ℂ) z] at h2
    norm_num at h2 ⊢
    linarith
  have hs : ContDiffOn ℝ ∞ s D := by
    intro z hz
    rcases eq_or_ne z 1 with rfl | h1
    · refine (contDiffWithinAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (1 : ℂ) one_pos)] with y hy
        simp only [s]
        rw [f.zero_of_le_dist (h1far y (mem_ball_iff_norm.1 hy)), zero_mul]
      · simp only [s]
        rw [f.zero_of_le_dist (h1far 1 (by simp)), zero_mul]
    · have hopen : ({1}ᶜ : Set ℂ) ∈ 𝓝[D] z :=
        mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds h1)
      have hsub : ContDiffOn ℝ ∞ s (D ∩ {1}ᶜ) :=
        f.contDiff.contDiffOn.mul ((contDiffOn_stripCoordinate_mul Complex.norm_I).mono
          fun y hy => ⟨(hmem y hy.1).1, hIz y hy.1 hy.2⟩)
      exact (hsub z ⟨hz, h1⟩).mono_of_mem_nhdsWithin
        (Filter.inter_mem self_mem_nhdsWithin hopen)
  have hs01 : MapsTo s D (Icc (0 : ℝ) 1) := fun z hz => by
    rcases eq_or_ne z 1 with rfl | h1
    · simp only [s]
      rw [f.zero_of_le_dist (h1far 1 (by simp)), zero_mul]
      exact ⟨le_rfl, zero_le_one⟩
    · have h := stripCoordinate_mem_Icc_of_norm_le (z := Complex.I * z)
        (by rw [norm_mul, Complex.norm_I, one_mul]; exact (hmem z hz).1) (hIz z hz h1).1
        (hIz z hz h1).2
      exact ⟨mul_nonneg f.nonneg h.1, mul_le_one₀ f.le_one h.1 h.2⟩
  have hσ : ContDiffOn ℝ ∞ stripCoordinate D :=
    contDiffOn_stripCoordinate.mono fun z hz => ⟨(hmem z hz).1, (hmem z hz).2.1, (hmem z hz).2.2.2⟩
  have hσ01 : MapsTo stripCoordinate D (Icc (0 : ℝ) 1) := fun z hz =>
    stripCoordinate_mem_Icc_of_norm_le (hmem z hz).1 (hmem z hz).2.1 (hmem z hz).2.2.2
  let c : Fin 3 → ℂ → ℝ := ![χ₀, χ₁, χ₂]
  let σ : Fin 3 → ℂ → ℝ := ![stripCoordinate, s, stripCoordinate]
  have hcs : ∀ k, ContDiffOn ℝ ∞ (c k) D := by
    intro k
    fin_cases k
    · exact hχ₀.contDiffOn
    · exact hχ₁.contDiffOn
    · exact hχ₂.contDiffOn
  have hc : ∀ k, ∀ z ∈ D, 0 ≤ c k z := by
    intro k z _
    fin_cases k
    · exact (hχ₀01 z).1
    · exact (hχ₁01 z).1
    · exact (hχ₂01 z).1
  have d01 : (1 : ℝ) ≤ ‖-Complex.I - -1‖ :=
    le_trans (by simp) (Complex.abs_re_le_norm _)
  have d02 : (1 : ℝ) ≤ ‖-Complex.I - Complex.I‖ :=
    le_trans (by norm_num) (Complex.abs_im_le_norm _)
  have d12 : (1 : ℝ) ≤ ‖(-1 : ℂ) - Complex.I‖ :=
    le_trans (by simp) (Complex.abs_re_le_norm _)
  have hsum : ∀ z ∈ D, ∑ k, c k z ≤ 1 := by
    intro z _
    simp only [Fin.sum_univ_three, c, Matrix.cons_val]
    by_cases h0 : ‖z - -Complex.I‖ < 1 / 2
    · rw [hχ₁0 z (half_lt_norm_sub_of_near d01 h0).le, hχ₂0 z (half_lt_norm_sub_of_near d02 h0).le]
      linarith [(hχ₀01 z).2]
    rw [hχ₀0 z (not_lt.1 h0)]
    by_cases h1 : ‖z - -1‖ < 1 / 2
    · rw [hχ₂0 z (half_lt_norm_sub_of_near d12 h1).le]
      linarith [(hχ₁01 z).2]
    rw [hχ₁0 z (not_lt.1 h1)]
    linarith [(hχ₂01 z).2]
  refine ⟨c, σ, hcs, hc, hsum, fun k => ?_, fun k => ?_,
    fun T hT z hz => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩⟩
  · fin_cases k
    exacts [hσ, hs, hσ]
  · fin_cases k
    exacts [hσ01, hs01, hσ01]
  · have hn : ‖z - -Complex.I‖ ≤ 1 / 7 := by
      rw [sub_neg_eq_add]; exact norm_add_I_le_of_mem_end hT h
    refine ⟨hχ₀1 z (by linarith), fun j hj => ?_, rfl⟩
    fin_cases j
    · exact absurd rfl hj
    · exact hχ₁0 z (half_lt_norm_sub_of_near d01 (by linarith)).le
    · exact hχ₂0 z (half_lt_norm_sub_of_near d02 (by linarith)).le
  · have hn : ‖z - -1‖ ≤ 1 / 7 := by
      have h' := norm_add_I_le_of_mem_end hT h
      rw [show Complex.I * z + Complex.I = Complex.I * (z - -1) by ring, norm_mul, Complex.norm_I,
        one_mul] at h'
      exact h'
    have hf1 : f z = 1 := f.one_of_mem_closedBall (mem_closedBall_iff_norm.2 (by
      show ‖z - -1‖ ≤ 1 / 2; linarith))
    refine ⟨hχ₁1 z (by linarith), fun j hj => ?_, ?_⟩
    · fin_cases j
      · exact hχ₀0 z (half_lt_norm_sub_of_near (norm_sub_rev (-Complex.I) (-1) ▸ d01)
          (by linarith)).le
      · exact absurd rfl hj
      · exact hχ₂0 z (half_lt_norm_sub_of_near d12 (by linarith)).le
    · show f z * stripCoordinate (Complex.I * z) = _
      rw [hf1, one_mul]
  · have hn : ‖z - Complex.I‖ ≤ 1 / 7 := by
      have h' := norm_add_I_le_of_mem_end hT (z := -z) (by
        rw [mul_neg, sub_neg_eq_add, ← sub_eq_add_neg]; exact h)
      rwa [show -z + Complex.I = -(z - Complex.I) by ring, norm_neg] at h'
    refine ⟨hχ₂1 z (by linarith), fun j hj => ?_, rfl⟩
    fin_cases j
    · exact hχ₀0 z (half_lt_norm_sub_of_near (norm_sub_rev (-Complex.I) Complex.I ▸ d02)
        (by linarith)).le
    · exact hχ₁0 z (half_lt_norm_sub_of_near (norm_sub_rev (-1 : ℂ) Complex.I ▸ d12)
        (by linarith)).le
    · exact absurd rfl hj

include hV hg in
/-- The interpolation with these weights of the paths composed with these coordinates. -/
theorem interpolatedFamily_vertices {c σ : Fin 3 → ℂ → ℝ} {D : Set ℂ}
    (hcs : ∀ k, ContDiffOn ℝ ∞ (c k) D) (hc : ∀ k, ∀ z ∈ D, 0 ≤ c k z)
    (hsum : ∀ z ∈ D, ∑ k, c k z ≤ 1) (hσ : ∀ k, ContDiffOn ℝ ∞ (σ k) D)
    (hσ01 : ∀ k, MapsTo (σ k) D (Icc 0 1))
    {J : Fin 3 → ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hJ : ∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g (J k)) :
    ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin d → ℂ).tangent) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun a : ℂ × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) =>
        (⟨a.2.1, interpolatedFamily c (fun k z => J k (σ k z)) a.1 a.2.1 a.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))) (D ×ˢ univ) ∧
      (∀ z ∈ D, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g
        fun _ => interpolatedFamily c (fun k z => J k (σ k z)) z) ∧
      ∀ k, ∀ z ∈ D, c k z = 1 → (∀ j, j ≠ k → c j z = 0) →
        interpolatedFamily c (fun k z => J k (σ k z)) z = J k (σ k z) := by
  have hF : ∀ k, ∀ z ∈ D, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g
      fun _ => J k (σ k z) := fun k z hz => isNearlySymmetricPathFor_const (hJ k) (hσ01 k hz)
  have hFs := fun k => contMDiffOn_path_comp (hJ k).1 (hσ k) (hσ01 k)
  exact ⟨contMDiffOn_interpolatedFamily hV hg hFs hF hcs hc hsum,
    fun z hz => isNearlySymmetricPathFor_interpolatedFamily hV hg hFs hF hcs hc hsum hz,
    fun k z hz h1 h0 => interpolatedFamily_eq hV hg (hF k z hz) h1 h0⟩

include hV hg in
/-- **A family with prescribed paths at the three vertices exists**, one for every corner size
`T ≥ 1`. -/
theorem exists_family_with_ends
    {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g Jab)
    (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g Jbc)
    (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g Jac) :
    ∃ J : ℂ → ∀ x : SymmetricProductSpace S d,
        TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x,
      ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin d → ℂ).tangent) 𝓘(ℝ, Fin d → ℂ).tangent ∞
        (fun a : ℂ × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) =>
          (⟨a.2.1, J a.1 a.2.1 a.2.2⟩ :
            TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)))
        ((closedBall (0 : ℂ) 1 \ {-Complex.I, -1, Complex.I}) ×ˢ univ) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1 \ {-Complex.I, -1, Complex.I},
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g fun _ => J z) ∧
      ∀ T : ℝ, 1 ≤ T → ∀ z ∈ closedBall (0 : ℂ) 1 \ {-Complex.I, -1, Complex.I},
        (Real.exp (Real.pi * T) * ‖1 - Complex.I * z‖ < ‖1 + Complex.I * z‖ →
            J z = Jab (stripCoordinate z)) ∧
        (Real.exp (Real.pi * T) * ‖1 - Complex.I * (Complex.I * z)‖ <
            ‖1 + Complex.I * (Complex.I * z)‖ → J z = Jbc (stripCoordinate (Complex.I * z))) ∧
        (Real.exp (Real.pi * T) * ‖1 + Complex.I * z‖ < ‖1 - Complex.I * z‖ →
            J z = Jac (stripCoordinate z)) := by
  obtain ⟨c, σ, hcs, hc, hsum, hσ, hσ01, hend⟩ := exists_vertex_weights
  obtain ⟨hsm, hns, heq⟩ := interpolatedFamily_vertices hV hg hcs hc hsum hσ hσ01
    (J := ![Jab, Jbc, Jac]) (fun k => by fin_cases k; exacts [hab, hbc, hac])
  refine ⟨_, hsm, hns, fun T hT z hz => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨h1, h0, e⟩ := (hend T hT z hz).1 h
    rw [heq 0 z hz h1 h0, e]
    rfl
  · obtain ⟨h1, h0, e⟩ := (hend T hT z hz).2.1 h
    rw [heq 1 z hz h1 h0, e]
    rfl
  · obtain ⟨h1, h0, e⟩ := (hend T hT z hz).2.2 h
    rw [heq 2 z hz h1 h0, e]
    rfl

include hV hg in
/-- **Two families are joined** by one with a real parameter, constant where they agree and for
parameters below `0` and above `1`. -/
theorem exists_joining_family {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {D : Set P}
    {J₀ J₁ : P → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (h₀ : ∀ a ∈ D, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g fun _ => J₀ a)
    (h₁ : ∀ a ∈ D, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g fun _ => J₁ a)
    (hs₀ : ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, Fin d → ℂ).tangent) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun a : P × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) =>
        (⟨a.2.1, J₀ a.1 a.2.1 a.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))) (D ×ˢ univ))
    (hs₁ : ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, Fin d → ℂ).tangent) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun a : P × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) =>
        (⟨a.2.1, J₁ a.1 a.2.1 a.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))) (D ×ˢ univ)) :
    ∃ K : P × ℝ → ∀ x : SymmetricProductSpace S d,
        TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x,
      ContMDiffOn (𝓘(ℝ, P × ℝ).prod 𝓘(ℝ, Fin d → ℂ).tangent) 𝓘(ℝ, Fin d → ℂ).tangent ∞
        (fun a : (P × ℝ) × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) =>
          (⟨a.2.1, K a.1 a.2.1 a.2.2⟩ :
            TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)))
        ((D ×ˢ univ) ×ˢ univ) ∧
      (∀ a ∈ D, ∀ r, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g fun _ => K (a, r)) ∧
      (∀ a ∈ D, ∀ r ≤ 0, K (a, r) = J₀ a) ∧ (∀ a ∈ D, ∀ r, 1 ≤ r → K (a, r) = J₁ a) ∧
      ∀ a ∈ D, J₀ a = J₁ a → ∀ r, K (a, r) = J₀ a := by
  let c : Fin 2 → P × ℝ → ℝ :=
    ![fun q => 1 - Real.smoothTransition q.2, fun q => Real.smoothTransition q.2]
  let F : Fin 2 → P × ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x :=
    ![fun q => J₀ q.1, fun q => J₁ q.1]
  have hF : ∀ k, ∀ q ∈ D ×ˢ (univ : Set ℝ),
      IsNearlySymmetricPathFor SymmetricProductSpace.mk V g fun _ => F k q := by
    intro k q hq
    fin_cases k
    · exact h₀ _ hq.1
    · exact h₁ _ hq.1
  have hfst : ContMDiffOn (𝓘(ℝ, P × ℝ).prod 𝓘(ℝ, Fin d → ℂ).tangent)
      (𝓘(ℝ, P).prod 𝓘(ℝ, Fin d → ℂ).tangent) ∞
      (fun a : (P × ℝ) × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) =>
        (a.1.1, a.2)) ((D ×ˢ univ) ×ˢ univ) :=
    ((contDiff_fst.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
  have hFs : ∀ k, ContMDiffOn (𝓘(ℝ, P × ℝ).prod 𝓘(ℝ, Fin d → ℂ).tangent)
      𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun a : (P × ℝ) × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) =>
        (⟨a.2.1, F k a.1 a.2.1 a.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)))
      ((D ×ˢ univ) ×ˢ univ) := by
    intro k
    fin_cases k
    · exact hs₀.comp hfst fun a ha => ⟨ha.1.1, mem_univ _⟩
    · exact hs₁.comp hfst fun a ha => ⟨ha.1.1, mem_univ _⟩
  have hρ : ContDiff ℝ ∞ fun q : P × ℝ => Real.smoothTransition q.2 :=
    Real.smoothTransition.contDiff.comp contDiff_snd
  have hcs : ∀ k, ContDiffOn ℝ ∞ (c k) (D ×ˢ univ) := by
    intro k
    fin_cases k
    · exact (contDiff_const.sub hρ).contDiffOn
    · exact hρ.contDiffOn
  have hc : ∀ k, ∀ q ∈ D ×ˢ (univ : Set ℝ), 0 ≤ c k q := by
    intro k q _
    fin_cases k
    · exact sub_nonneg.2 (Real.smoothTransition.le_one _)
    · exact Real.smoothTransition.nonneg _
  have hsum : ∀ q ∈ D ×ˢ (univ : Set ℝ), ∑ k, c k q ≤ 1 := fun q _ => by
    simp [c, Fin.sum_univ_two]
  refine ⟨interpolatedFamily c F, contMDiffOn_interpolatedFamily hV hg hFs hF hcs hc hsum,
    fun a ha r => isNearlySymmetricPathFor_interpolatedFamily hV hg hFs hF hcs hc hsum
      ⟨ha, mem_univ r⟩, fun a ha r hr => ?_, fun a ha r hr => ?_, fun a ha he r => ?_⟩
  · refine interpolatedFamily_eq hV hg (k := 0) (hF 0 (a, r) ⟨ha, mem_univ _⟩) ?_ ?_
    · simp [c, Real.smoothTransition.zero_of_nonpos hr]
    · intro j hj
      fin_cases j
      · exact absurd rfl hj
      · simp [c, Real.smoothTransition.zero_of_nonpos hr]
  · refine interpolatedFamily_eq hV hg (k := 1) (hF 1 (a, r) ⟨ha, mem_univ _⟩) ?_ ?_
    · simp [c, Real.smoothTransition.one_of_one_le hr]
    · intro j hj
      fin_cases j
      · simp [c, Real.smoothTransition.one_of_one_le hr]
      · exact absurd rfl hj
  · funext x
    obtain ⟨hsq, hu⟩ := isUnit_add_mulI_of_nearlySymmetric hV hg (h₀ a ha) x
    show ofDeviation (∑ k, c k (a, r) • deviation (modelMap (F k (a, r) x))) = _
    simp only [Fin.sum_univ_two, c, F, Matrix.cons_val, ← he, ← add_smul, sub_add_cancel, one_smul]
    exact ofDeviation_deviation hsq hu

end FloerAnalysis
