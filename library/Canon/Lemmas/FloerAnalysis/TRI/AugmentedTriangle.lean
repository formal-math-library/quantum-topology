/-
Finitely many directions make the equation of a family of families over the triangle onto.
-/
import Canon.Lemmas.FloerAnalysis.TRI.AugmentedPolygon
import Canon.Lemmas.FloerAnalysis.TRI.TrianglePieces

/-!
# The parametrised equation at a triangle

At a section `ξ` of a chart family that gives a non-constant holomorphic triangle, whose value at
`1` is off a closed set `C`, finitely many pairs of a cut off function on the disc and a field
zero on `C` complete the range of the linearised equation, when that range is closed of finite
codimension.  So for every family of families over the triangle whose directions contain them the
derivative of the equation in the parameters and the section is onto.

## Main results

* `FloerAnalysis.IsTriangleChart.contDiffOn_rep`: the section is smooth in the open strip.
* `FloerAnalysis.exists_triangle_directions`: finitely many directions make the derivative onto.
-/

open MeasureTheory Set Filter Metric
open scoped Manifold ContDiff Topology ENNReal
open HeegaardFloer
open HeegaardFloer.PathCoefficients (coefficients)

noncomputable section

namespace FloerAnalysis

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {Tα Tβ Tγ : Set X} {x y v : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
  {ρ R : ℝ} {ξ : Punctured.PuncturedSections d isSpaced_zero p}
  {u : C(closedBall (0 : ℂ) 1, X)}

/-- The open strip lies in the strip without the origin. -/
theorem openStrip_subset_triangleStrip : openStrip ⊆ triangleStrip :=
  puncturedStrip_zero ▸ Punctured.openStrip_subset_puncturedStrip (C := {0})

namespace IsTriangleChart

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- On the open strip the values of a section lie in the ball and the source. -/
theorem rep_mem_source (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
    (hsec : IsTriangleSection Φ ρ (Punctured.rep ξ) u) {q : ℝ × ℝ} (hq : q ∈ openStrip) :
    Punctured.rep ξ q ∈ ball 0 ρ ∧ (q, Punctured.rep ξ q) ∈ V := by
  obtain ⟨r, hr, hb⟩ := hsec.1
  have hball : Punctured.rep ξ q ∈ ball (0 : Fin d → ℂ) ρ :=
    mem_ball_zero_iff.2 ((hb q (openStrip_subset_triangleStrip hq)).trans_lt hr)
  exact ⟨hball, h.subset_source ⟨openStrip_subset_triangleStrip hq, hball⟩⟩

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The section of a triangle is smooth in the open strip when the triangle is. -/
theorem contDiffOn_rep (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
    (hsec : IsTriangleSection Φ ρ (Punctured.rep ξ) u)
    (hs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ (stripForm u) openStrip) :
    ContDiffOn ℝ ∞ (Punctured.rep ξ) openStrip :=
  contMDiffOn_iff_contDiffOn.1 ((h.contMDiffOn_inverse.comp (contMDiffOn_id.prodMk hs)
    fun _ hq => (h.inverse_stripForm hsec (openStrip_subset_triangleStrip hq)).1).congr
      fun _ hq => (h.inverse_stripForm hsec (openStrip_subset_triangleStrip hq)).2.symm)

end IsTriangleChart

variable [T2Space X] {J : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [T2Space X] in
/-- A map of the disc that is smooth inside is smooth in the open strip. -/
theorem contMDiffOn_stripForm_openStrip
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) (ball 0 1)) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ (stripForm u) openStrip := by
  have hre : ∀ q ∈ openStrip, ((q.1 : ℂ) + q.2 * Complex.I).re ∈ Ioo (0 : ℝ) 1 := fun q hq => by
    rw [re_coord]; exact hq.1
  have hsmap : ContDiffOn ℝ ∞ trianglePoint openStrip := fun q hq =>
    ((StripDisc.contDiffAt_stripMap
      (exp_pi_I_mul_add_I_ne_zero (hre q hq).1.le (hre q hq).2.le)).comp q
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).add
        ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul
          contDiff_const)).contDiffAt).contDiffWithinAt
  exact hf.comp hsmap.contMDiffOn fun q hq =>
    mem_ball_zero_iff.2 (norm_stripMap_lt (hre q hq).1 (hre q hq).2)

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- A non-constant map of the closed disc is non-constant on the open disc. -/
theorem exists_ne_on_ball (hne : ∃ z z', u z ≠ u z') :
    ∃ z ∈ ball (0 : ℂ) 1, ∃ z' ∈ ball (0 : ℂ) 1, diskExtension u z ≠ diskExtension u z' := by
  by_contra h
  push Not at h
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hc : EqOn (diskExtension u) (fun _ => diskExtension u 0) (closedBall 0 1) :=
    Set.EqOn.of_subset_closure (fun z hz => h z hz 0 h0) (StripDisc.continuousOn_diskExtension)
      continuousOn_const ball_subset_closedBall
      (by rw [closure_ball (0 : ℂ) one_ne_zero])
  obtain ⟨z, z', hzz⟩ := hne
  refine hzz ?_
  have hz := hc z.2
  have hz' := hc z'.2
  simpa [diskExtension, z.2, z'.2] using hz.trans hz'.symm

/-- The perturbation terms of finitely many pairs of a cut off function and a field complete the
range of the linearised equation at a non-constant triangle. -/
theorem exists_triangle_directions_span (hp : 2 < p) (hp' : p ≠ ⊤)
    (hJ : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin d → ℂ).tangent) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun a : ℂ × TangentBundle 𝓘(ℝ, Fin d → ℂ) X =>
        (⟨a.2.1, J a.1 a.2.1 a.2.2⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) (ball 0 1 ×ˢ univ))
    (hsq : ∀ z ∈ ball (0 : ℂ) 1, ∀ (x : X) (w : TangentSpace 𝓘(ℝ, Fin d → ℂ) x),
      J z x (J z x w) = -w)
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) (ball 0 1))
    (heq : ∀ z ∈ ball (0 : ℂ) 1,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z Complex.I = J z (diskExtension u z)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z (1 : ℂ)))
    (hne : ∃ z z', u z ≠ u z') {T : ℝ} (hT : 0 < T) {Cs : Set X} (hCs : IsClosed Cs)
    (h1 : diskExtension u 1 ∉ Cs)
    (hΦ : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
    (hsec : IsTriangleSection Φ ρ (Punctured.rep ξ) u) {R' : ℝ}
    (hab : Punctured.IsPuncturedCoeff {0} (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ R'
      (triangleLead Φ fun _ => J) (triangleZero Φ fun _ => J))
    (hfred : ((fderiv ℝ (Punctured.puncturedMap
        (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
        (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)) (0, ξ)).comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0))
        (Punctured.PuncturedSections d isSpaced_zero p))).IsFredholm) :
    ∃ (n : ℕ) (ψ : Fin n → ℂ → ℝ) (Y : Fin n → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X),
      (∀ i x₁, ContDiffOn ℝ ∞ (coefficients (Y i) x₁)
        (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₁).target)) ∧
      (∀ i, ∀ x ∈ Cs, Y i 0 x = 0) ∧ (∀ i, ContDiff ℝ ∞ (ψ i)) ∧
      (∀ i z, ψ i z ∈ Icc (0 : ℝ) 1) ∧ (∀ i, HasCompactSupport (ψ i)) ∧
      (∀ i, tsupport (ψ i) ⊆ puncturedTriangle) ∧
      (∀ i, ∀ z ∈ puncturedTriangle,
        z ∈ incomingEnd T ∨ Complex.I * z ∈ incomingEnd T ∨ z ∈ outgoingEnd T → ψ i z = 0) ∧
      ∃ hm : ∀ i, MemLp (fun q => Punctured.scale {0} q • chartPerturbation Φ
          (fun _ => J (trianglePoint q)) (fun _ x => ψ i (trianglePoint q) • Y i 0 x) (stripForm u)
          (Punctured.rep ξ) q) p (puncturedMeasure {0}),
        ∀ η, ∃ ξ', ∃ c : Fin n → ℝ, fderiv ℝ (Punctured.puncturedMap
            (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
            (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)) (0, ξ) (0, ξ') +
          ∑ i, c i • (hm i).toLp _ = η := by
  have hs := contMDiffOn_stripForm_openStrip hf
  have hξ := hΦ.contDiffOn_rep hsec hs
  have hV : ∀ q ∈ openStrip, (q, Punctured.rep ξ q) ∈ V := fun q hq =>
    (hΦ.rep_mem_source hsec hq).2
  obtain ⟨r, hr, hb⟩ := hsec.1
  have hle : ∀ q : ℝ × ℝ, ‖Punctured.rep ξ q‖ ≤ max r 0 := fun q => by
    by_cases hq : q ∈ triangleStrip
    · exact (hb q hq).trans (le_max_left _ _)
    · rw [Punctured.rep_of_notMem ξ (puncturedStrip_zero ▸ hq), norm_zero]
      exact le_max_right _ _
  have hne' := exists_ne_on_ball hne
  obtain ⟨z, hz, hzC, -, hzT⟩ := exists_free_point hJ hsq hf StripDisc.continuousOn_diskExtension
    heq hne' hT hCs h1
  obtain ⟨n, ψ, Y, hYs, hY0, hψs, hψI, hψc, hψO, hm, hspan⟩ :=
    exists_polygon_directions_span hp hp' hJ hsq hf heq hne'
      (O := ball (0 : ℂ) 1 ∩ offEnds T ∩ diskExtension u ⁻¹' Csᶜ)
      ((hf.continuousOn.mono inter_subset_left).isOpen_inter_preimage
        (isOpen_ball.inter (isOpen_offEnds T)) hCs.isOpen_compl)
      ⟨z, ⟨hz, hzT⟩, hzC⟩ (fun y hy => hy.1.1) hCs (fun y hy => hy.2)
      (fun q hq => hΦ.contMDiffOn.contMDiffAt (hΦ.isOpen_source.mem_nhds (hV q hq)))
      (fun q hq => hΦ.isInvertible _ (hV q hq))
      (fun q hq => ((hsec.2 q (openStrip_subset_triangleStrip hq)).symm.trans
        (congrFun (stripForm_eq_cornerForm u) q)))
      hξ ⟨max r 0, max_lt hr hΦ.radius_pos, hle⟩ hab hfred
  revert hm hspan
  rw [← stripForm_eq_cornerForm u]
  intro hm hspan
  refine ⟨n, ψ, Y, hYs, hY0, hψs, hψI, hψc, fun i y hy => ?_, fun i y _ hy => ?_, hm, hspan⟩
  · have hy1 := mem_ball_zero_iff.1 (hψO i hy).1.1
    refine ⟨mem_closedBall_zero_iff.2 hy1.le, fun hv => ?_⟩
    rcases hv with rfl | rfl | rfl <;> simp at hy1
  · exact image_eq_zero_of_notMem_tsupport fun hm => notMem_ends_of_offEnds (hψO i hm).1.2 hy

omit [T2Space X] in
/-- The parametrised equation of a family of families over the triangle is onto when, with the
linearisation at its member at `0`, the perturbation terms of some of its directions span. -/
theorem surjective_fderiv_triangleFamily (hp : 2 < p) (hp' : p ≠ ⊤)
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) (ball 0 1))
    (hΦ : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
    (hsec : IsTriangleSection Φ ρ (Punctured.rep ξ) u) {R₀ : ℝ}
    (hab : Punctured.IsPuncturedCoeff {0} (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ R₀
      (triangleLead Φ fun _ => J) (triangleZero Φ fun _ => J))
    {n m : ℕ} {ψ : Fin n → ℂ → ℝ} {Y : Fin n → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {ψ' : Fin m → ℂ → ℝ} {Y' : Fin m → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hY' : ∀ i, ∃ j, ψ' j = ψ i ∧ Y' j = Y i)
    (hm : ∀ i, MemLp (fun q => Punctured.scale {0} q • chartPerturbation Φ
      (fun _ => J (trianglePoint q)) (fun _ x => ψ i (trianglePoint q) • Y i 0 x) (stripForm u)
      (Punctured.rep ξ) q) p (puncturedMeasure {0}))
    (hspan : ∀ η, ∃ ξ', ∃ c : Fin n → ℝ, fderiv ℝ (Punctured.puncturedMap
        (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
        (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)) (0, ξ) (0, ξ') +
      ∑ i, c i • (hm i).toLp _ = η)
    {Jt : EuclideanSpace ℝ (Fin m) → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
    {U : Set (EuclideanSpace ℝ (Fin m))} {R' : ℝ} (h0 : 0 ∈ U) (hJ0 : Jt 0 = J)
    (habF : Punctured.IsPuncturedCoeff {0} U ρ R' (triangleLead Φ Jt) (triangleZero Φ Jt))
    (hder : ∀ (x₀ : X) (q : ℂ × (Fin d → ℂ)),
      q ∈ puncturedTriangle ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target →
      ∀ a : EuclideanSpace ℝ (Fin m),
        HasDerivAt (fun r : ℝ => coefficients (fun _ => Jt (r • a) q.1) x₀ (0, q.2))
          (∑ i, (a i * ψ' i q.1) • ((coefficients (Y' i) x₀ (0, q.2)).comp
              (coefficients (fun _ => J q.1) x₀ (0, q.2)) -
            (coefficients (fun _ => J q.1) x₀ (0, q.2)).comp
              (coefficients (Y' i) x₀ (0, q.2)))) 0) :
    Function.Surjective
      (fderiv ℝ (Punctured.puncturedMap (triangleLead Φ Jt) (triangleZero Φ Jt)) (0, ξ)) := by
  obtain ⟨r, hr, hb⟩ := hsec.1
  have hle : ∀ q : ℝ × ℝ, ‖Punctured.rep ξ q‖ ≤ max r 0 := fun q => by
    by_cases hq : q ∈ triangleStrip
    · exact (hb q hq).trans (le_max_left _ _)
    · rw [Punctured.rep_of_notMem ξ (puncturedStrip_zero ▸ hq), norm_zero]
      exact le_max_right _ _
  exact surjective_fderiv_polygonFamily hp hp'
    (fun q hq => (hΦ.contMDiffOn.contMDiffAt
      (hΦ.isOpen_source.mem_nhds (hΦ.rep_mem_source hsec hq).2)).mdifferentiableAt (by simp))
    (fun q hq => (hsec.2 q (openStrip_subset_triangleStrip hq)).symm)
    (hΦ.contDiffOn_rep hsec (contMDiffOn_stripForm_openStrip hf))
    ⟨max r 0, max_lt hr hΦ.radius_pos, hle⟩ hab
    (fun i => (hY' i).imp fun j h => ⟨fun q _ => congrFun h.1 _, h.2⟩) hm hspan h0 hJ0 habF
    fun q hq a => hder _ (trianglePoint q, _)
      ⟨trianglePoint_mem (openStrip_subset_triangleStrip hq), mem_extChartAt_target _⟩ a

/-- **Directions at a triangle.**  At a section of a chart family that gives a non-constant
triangle, with Fredholm linearisation, finitely many pairs of a cut off function and a field make
the parametrised equation onto: the derivative is onto for every family of families over the
triangle whose directions contain them. -/
theorem exists_triangle_directions (hp : 2 < p) (hp' : p ≠ ⊤)
    (hJ : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin d → ℂ).tangent) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun a : ℂ × TangentBundle 𝓘(ℝ, Fin d → ℂ) X =>
        (⟨a.2.1, J a.1 a.2.1 a.2.2⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) (ball 0 1 ×ˢ univ))
    (hsq : ∀ z ∈ ball (0 : ℂ) 1, ∀ (x : X) (w : TangentSpace 𝓘(ℝ, Fin d → ℂ) x),
      J z x (J z x w) = -w)
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) (ball 0 1))
    (heq : ∀ z ∈ ball (0 : ℂ) 1,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z Complex.I = J z (diskExtension u z)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z (1 : ℂ)))
    (hne : ∃ z z', u z ≠ u z') {T : ℝ} (hT : 0 < T) {Cs : Set X} (hCs : IsClosed Cs)
    (h1 : diskExtension u 1 ∉ Cs)
    (hΦ : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
    (hsec : IsTriangleSection Φ ρ (Punctured.rep ξ) u) {R₀ : ℝ}
    (hab : Punctured.IsPuncturedCoeff {0} (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ R₀
      (triangleLead Φ fun _ => J) (triangleZero Φ fun _ => J))
    (hfred : ((fderiv ℝ (Punctured.puncturedMap
        (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
        (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)) (0, ξ)).comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0))
        (Punctured.PuncturedSections d isSpaced_zero p))).IsFredholm) :
    ∃ (n : ℕ) (ψ : Fin n → ℂ → ℝ) (Y : Fin n → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X),
      (∀ i x₁, ContDiffOn ℝ ∞ (coefficients (Y i) x₁)
        (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₁).target)) ∧
      (∀ i, ∀ x ∈ Cs, Y i 0 x = 0) ∧ (∀ i, ContDiff ℝ ∞ (ψ i)) ∧
      (∀ i z, ψ i z ∈ Icc (0 : ℝ) 1) ∧ (∀ i, HasCompactSupport (ψ i)) ∧
      (∀ i, tsupport (ψ i) ⊆ puncturedTriangle) ∧
      (∀ i, ∀ z ∈ puncturedTriangle,
        z ∈ incomingEnd T ∨ Complex.I * z ∈ incomingEnd T ∨ z ∈ outgoingEnd T → ψ i z = 0) ∧
      ∀ {m : ℕ} (ψ' : Fin m → ℂ → ℝ) (Y' : Fin m → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X),
        (∀ i, ∃ j, ψ' j = ψ i ∧ Y' j = Y i) →
        ∀ (U : Set (EuclideanSpace ℝ (Fin m)))
          (Jt : EuclideanSpace ℝ (Fin m) → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (R' : ℝ),
          0 ∈ U → Jt 0 = J →
          Punctured.IsPuncturedCoeff {0} U ρ R' (triangleLead Φ Jt) (triangleZero Φ Jt) →
          (∀ (x₀ : X) (q : ℂ × (Fin d → ℂ)),
            q ∈ puncturedTriangle ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target →
            ∀ a : EuclideanSpace ℝ (Fin m),
              HasDerivAt (fun r : ℝ => coefficients (fun _ => Jt (r • a) q.1) x₀ (0, q.2))
                (∑ i, (a i * ψ' i q.1) • ((coefficients (Y' i) x₀ (0, q.2)).comp
                    (coefficients (fun _ => J q.1) x₀ (0, q.2)) -
                  (coefficients (fun _ => J q.1) x₀ (0, q.2)).comp
                    (coefficients (Y' i) x₀ (0, q.2)))) 0) →
          Function.Surjective
            (fderiv ℝ (Punctured.puncturedMap (triangleLead Φ Jt) (triangleZero Φ Jt))
              (0, ξ)) := by
  obtain ⟨n, ψ, Y, hYs, hY0, hψs, hψI, hψc, hψP, hψ0, hm, hspan⟩ :=
    exists_triangle_directions_span hp hp' hJ hsq hf heq hne hT hCs h1 hΦ hsec hab hfred
  exact ⟨n, ψ, Y, hYs, hY0, hψs, hψI, hψc, hψP, hψ0, fun {m} ψ' Y' hY' U Jt R' h0 hJ0 habF hder =>
    surjective_fderiv_triangleFamily hp hp' hf hΦ hsec hab hY' hm hspan h0 hJ0 habF hder⟩

end FloerAnalysis
