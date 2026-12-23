/-
The equation of a path of families at a triangle.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RegularTriangleModuli
import Canon.Lemmas.FloerAnalysis.TRI.TriangleCoefficients

/-!
# The equation of a path of families at a triangle

In a chart family along a triangle a path of families over the triangle gives coefficients of the
equation with the time as parameter.  At a triangle of one time its derivative is Fredholm in the
sections with the index of the class, so at a triangle of index minus one that is regular together
with the time it is bijective (Ozsváth and Szabó, Proposition 8.13).

## Main results

* `FloerAnalysis.exists_subset_core`: compact parts of the strip lie in cores.
* `FloerAnalysis.MultiAnalyticData.isFredholm_fderiv_path`,
  `FloerAnalysis.MultiAnalyticData.bijective_fderiv_path`: the derivative at a triangle.
-/

open scoped Manifold ContDiff Topology ENNReal unitInterval
open Set Metric Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients

noncomputable section

namespace FloerAnalysis

/-- A compact part of the strip without the origin lies in a core. -/
theorem exists_subset_core {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKs : K ⊆ triangleStrip) :
    ∃ Rc, K ⊆ Punctured.core {0} Rc := by
  have hev : ∀ᶠ Rc : ℝ in atTop, K ⊆ Punctured.core {0} Rc := by
    obtain ⟨B, hB⟩ := hK.isBounded.exists_norm_le
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact Eventually.of_forall fun _ => empty_subset _
    obtain ⟨q₀, hq₀, hmin⟩ :=
      hK.exists_isMinOn hne (contDiff_cornerSize (0 : ℝ)).continuous.continuousOn
    have hpos : 0 < cornerSize 0 (Complex.equivRealProdCLM.symm q₀) := by
      have hq := hKs hq₀
      rw [← puncturedStrip_zero] at hq
      refine lt_of_le_of_ne ?_ (Ne.symm (hq.2 0 (Finset.mem_singleton_self 0)))
      exact Complex.normSq_nonneg _
    have ht : Tendsto (fun Rc : ℝ => Real.exp (-(2 * Real.pi * Rc))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (by positivity))
    filter_upwards [ht.eventually (ge_mem_nhds hpos), eventually_ge_atTop B] with Rc h₁ h₂ q hq
    refine ⟨⟨(hKs hq).1.1, abs_le.1 ((norm_snd_le q).trans ((hB q hq).trans h₂))⟩,
      fun c hc => ?_⟩
    obtain rfl := Finset.mem_singleton.1 hc
    exact h₁.trans (isMinOn_iff.1 hmin q hq)
  exact hev.exists

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
  (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
  (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {e : SymmetricProductSpace D.Surface D.d → E}
  (he : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve l))
    (torus (range ∘ D.curve i)) e)
  {T : ℝ} {H : ℝ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hH : ∀ τ, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T (H τ))
  (hHs : ∀ x₀, ContDiffOn ℝ ∞
    (fun q : ℝ × (ℂ × (Fin D.d → ℂ)) => coefficients (fun _ => H q.1 q.2.1) x₀ (0, q.2.2))
    (univ ×ˢ (puncturedTriangle ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target)))

omit [FiniteDimensional ℝ E] in
include hij hjl hil hab hbc hac he in
/-- A holomorphic triangle of a family is smooth off the vertices and lies in a piece. -/
theorem exists_isPieceTriangle_of_mem
    {J : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T J)
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} {k : D.TriClass x y v}
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hw : w ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J k) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) ∞ (diskExtension w) puncturedTriangle ∧
      ∃ K > 0, IsPieceTriangle e x.1 y.1 v.1 K w := by
  obtain ⟨hsm, hx, hy, hv⟩ := Δ.triangle_regularity hij hjl hil hab hbc hac hJ hw
  rw [← stripForm_eq_cornerForm] at hx hv
  exact ⟨hsm, exists_isPieceTriangle he.contMDiff hsm hx hy hv⟩

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {x : D.Generator i j} {y : D.Generator j l}
  {v : D.Generator i l} {ψ : D.TriClass x y v} {τ₀ : ℝ}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
  {V₀ : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
  {W₀ : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}

omit [FiniteDimensional ℝ E] in
include hij hjl hH hHs in
/-- The coefficients of the path in a chart family. -/
theorem exists_isPuncturedCoeff_path {x' y' v' : SymmetricProductSpace D.Surface D.d}
    (h : IsTriangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x' y' v' Φ Ψ V₀ W₀ ρ R) :
    ∃ R', Punctured.IsPuncturedCoeff ({0} : Finset ℝ) (univ : Set ℝ) ρ R' (triangleLead Φ H)
      (triangleZero Φ H) := by
  obtain ⟨M, γ, Z, hE⟩ := h.exists_isEndReduction T
  refine ⟨M + 1, hE.isPuncturedCoeff h (J := H) isOpen_univ hHs
    (fun c _ z hz q w => ((hH c).2.1 z hz).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩ q w)
    (fun c _ => (hH c).2.2.1) (fun c _ => (hH c).2.2.2.1) (fun c _ => (hH c).2.2.2.2) ?_⟩
  intro Tk hTk c _ z hz q hq
  have hP : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
      fun _ => H c z := ((hH c).2.1 z hz).1.2
  rcases hTk with rfl | rfl | rfl
  · exact TorusChart.exists_straightening_lower (Δ.pairData i j hij).toNearlySymmetricData hP hq
  · exact TorusChart.exists_straightening_upper (Δ.pairData i j hij).toNearlySymmetricData hP hq
  · exact TorusChart.exists_straightening_upper (Δ.pairData j l hjl).toNearlySymmetricData hP hq

omit [FiniteDimensional ℝ E] in
include hij hjl hil hab hbc hac hH hHs in
/-- In a chart family the equation of a path is, at a triangle of a time, Fredholm in the sections
with the index of the class. -/
theorem isFredholm_fderiv_path (hp : 2 < p) (hp' : p ≠ ⊤)
    (hfred : HasTriangleFredholm (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T p)
    (hindex : HasTriangleFredholmIndex (range ∘ D.curve i) (range ∘ D.curve j)
      (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T p)
    {μ : ℤ}
    (hμ : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ)
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (H τ₀) ψ)
    (h : IsTriangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x.1 y.1 v.1 Φ Ψ V₀ W₀ ρ R)
    {ξ : Punctured.PuncturedSections D.d isSpaced_zero p}
    (hξ : IsTriangleSection Φ ρ (Punctured.rep ξ) u) :
    ((fderiv ℝ (Punctured.puncturedMap (triangleLead Φ H) (triangleZero Φ H)) (τ₀, ξ)).comp
        (ContinuousLinearMap.inr ℝ ℝ
          (Punctured.PuncturedSections D.d isSpaced_zero p))).IsFredholm ∧
      ((fderiv ℝ (Punctured.puncturedMap (triangleLead Φ H) (triangleZero Φ H)) (τ₀, ξ)).comp
        (ContinuousLinearMap.inr ℝ ℝ
          (Punctured.PuncturedSections D.d isSpaced_zero p))).toLinearMap.index = μ := by
  have hsm := Δ.isSmoothTriangle_of_mem hij hjl hil hab hbc hac (J := ⟨H τ₀, hH τ₀⟩) hu
  obtain ⟨hW, hk, -⟩ := id hu
  subst hk
  have hF := hfred ⟨H τ₀, hH τ₀⟩ x.1 y.1 v.1 u hsm Φ Ψ V₀ W₀ ρ R h ξ hξ
  have hI := hindex ⟨H τ₀, hH τ₀⟩ x.1 y.1 v.1 u hsm hW μ hμ Φ Ψ V₀ W₀ ρ R h ξ hξ
  obtain ⟨R', hco⟩ := Δ.exists_isPuncturedCoeff_path hij hjl hH hHs h
  obtain ⟨R'', hc₀⟩ := (Δ.hasTriangleCoefficients hij hjl Jab Jbc Jac T).exists_const h
    ⟨H τ₀, hH τ₀⟩ 0
  have hd := ((Punctured.contDiffOn_puncturedMap hp hp' hco).contDiffAt
    ((Punctured.isOpen_puncturedDomain hp hp' isOpen_univ ρ).mem_nhds
      (mem_puncturedDomain_of_isTriangleSection h.radius_pos (mem_univ τ₀) hξ))).differentiableAt
    (by simp)
  have hd' := ((Punctured.contDiffOn_puncturedMap hp hp' hc₀).contDiffAt
    ((Punctured.isOpen_puncturedDomain hp hp' isOpen_univ ρ).mem_nhds
      (mem_puncturedDomain_of_isTriangleSection h.radius_pos
        (mem_univ (0 : EuclideanSpace ℝ (Fin 0))) hξ))).differentiableAt (by simp)
  rw [fderiv_puncturedMap_const Φ H τ₀ (0 : EuclideanSpace ℝ (Fin 0)) ξ hd hd'] at hF hI
  exact ⟨hF, hI⟩

omit [FiniteDimensional ℝ E] in
include hij hjl hil hab hbc hac hH hHs in
/-- At a triangle of index minus one that is regular with the time, the derivative of the equation
in time and section is bijective. -/
theorem bijective_fderiv_path (hp : 2 < p) (hp' : p ≠ ⊤)
    (hfred : HasTriangleFredholm (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T p)
    (hindex : HasTriangleFredholmIndex (range ∘ D.curve i) (range ∘ D.curve j)
      (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T p)
    (hμ : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ (-1))
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (H τ₀) ψ)
    (h : IsTriangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x.1 y.1 v.1 Φ Ψ V₀ W₀ ρ R)
    {ξ : Punctured.PuncturedSections D.d isSpaced_zero p}
    (hξ : IsTriangleSection Φ ρ (Punctured.rep ξ) u)
    (hsurj : Function.Surjective
      (fderiv ℝ (Punctured.puncturedMap (triangleLead Φ H) (triangleZero Φ H)) (τ₀, ξ))) :
    Function.Bijective
      (fderiv ℝ (Punctured.puncturedMap (triangleLead Φ H) (triangleZero Φ H)) (τ₀, ξ)) := by
  obtain ⟨hF, hI⟩ := Δ.isFredholm_fderiv_path hij hjl hil hab hbc hac hH hHs hp hp' hfred hindex
    hμ hu h hξ
  obtain ⟨hfin, hker⟩ := finrank_ker_of_surjective _ hsurj hF
  rw [hI] at hker
  simp only [Module.finrank_self, Nat.cast_one, neg_add_cancel, Int.natCast_eq_zero] at hker
  exact ⟨LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 hker), hsurj⟩

end MultiAnalyticData

end FloerAnalysis
