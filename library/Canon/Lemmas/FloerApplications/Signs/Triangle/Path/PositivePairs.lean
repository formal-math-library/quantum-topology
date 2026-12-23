/-
The coordinates that orient the pairs of a time and a triangle of a path of structures.
-/
import Canon.Lemmas.FloerApplications.Signs.MemberCoordinates
import Canon.Lemmas.FloerApplications.Signs.Triangle.Path.ColumnSign
import Canon.Lemmas.FloerApplications.Signs.Triangle.Path.PathCoordinate

/-!
# The orientation of the pairs of a time and a triangle

In a space of pairs of a time of a path of structures and a triangle of one class at that time let
the linearised equation in the time and the section be onto with a kernel of dimension one.  The
forms whose borders, with the column of the time, have the sign one in a system for triangles order
the pairs in one way, so their coordinates orient the space.

## Main definitions

* `FarFloer.Signs.IsPositivePairAt`: a function is near a pair a coordinate of sign one.
* `FarFloer.Signs.positivePairCoordinates`: the coordinates.

## Main results

* `FarFloer.Signs.exists_nhds_pair_order_iff`: two coordinates of sign one grow together.
* `FarFloer.Signs.isOrientingFamily_positivePairCoordinates`: they orient the space.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open FarFloer.ContactIndependence (TriangleDeterminantOrientation triangleOperator triangleSections
  triangleTargets triangleForms)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)}
  {x : ↥(Tα ∩ Tβ)} {y : ↥(Tβ ∩ Tγ)} {v : ↥(Tα ∩ Tγ)} {A : Type*} [TopologicalSpace A]

/-- Near the pair `u` the function `c` is the coordinate of a form that completes the linearised
equation at it to a bijection and whose border has the sign one. -/
def IsPositivePairAt (o : TriangleDeterminantOrientation Tα Tβ Tγ 𝒦) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (H : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (ψ : TriangleClass Tα Tβ Tγ (x : X) y v)
    (τ : A → ℝ) (ev : A → C(closedBall (0 : ℂ) 1, X)) (c : A → ℝ) (u : A) : Prop :=
  ∃ (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (Ψ : (ℝ × ℝ) × X → Fin d → ℂ)
    (V : Set ((ℝ × ℝ) × (Fin d → ℂ))) (W : Set ((ℝ × ℝ) × X)) (ρ R : ℝ)
    (ξ : Punctured.PuncturedSections d isSpaced_zero p) (p₀ : ℝ × ℝ)
    (ℓ : (Fin d → ℂ) →L[ℝ] ℝ) (α : ℝ),
    IsTriangleChart Tα Tβ Tγ (x : X) y v Φ Ψ V W ρ R ∧
      IsTriangleSection Φ ρ (Punctured.rep ξ) (ev u) ∧ p₀ ∈ ContactIndependence.triangleStrip ∧
      IsCompletion Φ H (τ u, ξ) p₀ ℓ α ∧
      o.sign ψ (H (τ u)) (triangleRep Φ (H (τ u)) (Punctured.rep ξ))
        (timeBorder Φ H (Punctured.rep ξ) (τ u) p₀ ℓ α) = 1 ∧
      c =ᶠ[𝓝 u] fun a => pathCoordinate Ψ p₀ ℓ α (τ a) (ev a)

/-- The coordinates of the pairs that have sign one at every pair of their domain. -/
def positivePairCoordinates (o : TriangleDeterminantOrientation Tα Tβ Tγ 𝒦) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (H : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)
    (ψ : TriangleClass Tα Tβ Tγ (x : X) y v) (τ : A → ℝ) (ev : A → C(closedBall (0 : ℂ) 1, X)) :
    Set (Set A × (A → ℝ)) :=
  {c | IsOpen c.1 ∧ ContinuousOn c.2 c.1 ∧ InjOn c.2 c.1 ∧
    ∀ u ∈ c.1, IsPositivePairAt o p H ψ τ ev c.2 u}

variable {o : TriangleDeterminantOrientation Tα Tβ Tγ 𝒦} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {H : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {ψ : TriangleClass Tα Tβ Tγ (x : X) y v}
  {τ : A → ℝ} {ev : A → C(closedBall (0 : ℂ) 1, X)}
  {Φ Φ' : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ Ψ' : (ℝ × ℝ) × X → Fin d → ℂ}
  {V V' : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W W' : Set ((ℝ × ℝ) × X)} {ρ ρ' R R' : ℝ}
  {ξ ξ' : Punctured.PuncturedSections d isSpaced_zero p}
  (hH : IsTrianglePath Tα Tβ Tγ (x : X) y v 𝒦 H) (hA : IsTrianglePathSpace p H ψ τ ev)
  (hp : 2 < p) (hp' : p ≠ ⊤)
include hH hA hp hp'

/-- **Coordinates of sign one order the nearby pairs alike.** -/
theorem exists_nhds_pair_order_iff (u : A)
    (hc : IsTriangleChart Tα Tβ Tγ (x : X) y v Φ Ψ V W ρ R)
    (hc' : IsTriangleChart Tα Tβ Tγ (x : X) y v Φ' Ψ' V' W' ρ' R')
    (hξ : IsTriangleSection Φ ρ (Punctured.rep ξ) (ev u))
    (hξ' : IsTriangleSection Φ' ρ' (Punctured.rep ξ') (ev u)) {p₀ p₁ : ℝ × ℝ}
    (hp₀ : p₀ ∈ ContactIndependence.triangleStrip) (hp₁ : p₁ ∈ ContactIndependence.triangleStrip)
    {ℓ ℓ' : (Fin d → ℂ) →L[ℝ] ℝ} {α α' : ℝ} (hb : IsCompletion Φ H (τ u, ξ) p₀ ℓ α)
    (hb' : IsCompletion Φ' H (τ u, ξ') p₁ ℓ' α')
    (he : o.sign ψ (H (τ u)) (triangleRep Φ' (H (τ u)) (Punctured.rep ξ'))
        (timeBorder Φ' H (Punctured.rep ξ') (τ u) p₁ ℓ' α') =
      o.sign ψ (H (τ u)) (triangleRep Φ (H (τ u)) (Punctured.rep ξ))
        (timeBorder Φ H (Punctured.rep ξ) (τ u) p₀ ℓ α)) :
    ∃ N ∈ 𝓝 u, ∀ a ∈ N, ∀ b ∈ N,
      pathCoordinate Ψ p₀ ℓ α (τ a) (ev a) < pathCoordinate Ψ p₀ ℓ α (τ b) (ev b) ↔
        pathCoordinate Ψ' p₁ ℓ' α' (τ a) (ev a) < pathCoordinate Ψ' p₁ ℓ' α' (τ b) (ev b) := by
  obtain ⟨hu, hψ⟩ := hA.class_eq u
  obtain ⟨g, ⟨c, η⟩, hg, hg0, hη, hη1, hsec⟩ :=
    exists_pair_section_inverse hH hp hp' hc hA hξ hp₀ hb
  have hgood := hA.good _ _ _ _ _ _ hc u ξ hξ
  have hgood' := hA.good _ _ _ _ _ _ hc' u ξ' hξ'
  have hsm := exists_norm_rep_le_of_isTriangleSection hc hξ
  have hsm' := exists_norm_rep_le_of_isTriangleSection hc' hξ'
  obtain ⟨r, hr, hle⟩ := id hsm
  obtain ⟨r', hr', hle'⟩ := id hsm'
  obtain ⟨_, _, _, hS⟩ := hH.setting (τ u)
  obtain ⟨_, hab⟩ := hH.coeff _ _ _ _ _ _ hc
  obtain ⟨_, hab'⟩ := hH.coeff _ _ _ _ _ _ hc'
  obtain ⟨hηs, hDη⟩ := kernel_pathEquation_mem hH hp hp' hc hgood.1 hsm hp₀ hb hη
  set K := H (τ u)
  set rr := triangleRep Φ K (Punctured.rep ξ)
  set rr' := triangleRep Φ' K (Punctured.rep ξ')
  have ho : ContactIndependence.IsOverTriangle rr K ψ :=
    hψ ▸ isOverTriangle_of_section hS hp hp' hc hu hξ hgood.1 hr (fun q _ => hle q)
  have ho' : ContactIndependence.IsOverTriangle rr' K ψ :=
    hψ ▸ isOverTriangle_of_section hS hp hp' hc' hu hξ' hgood'.1 hr' (fun q _ => hle' q)
  have hm : ∀ q ∈ ContactIndependence.triangleStrip, rr.map q = rr'.map q := fun q hq =>
    ((hξ.2 q hq).symm.trans (hξ'.2 q hq) :)
  have hl := isTriangleLinearization_of_zero hc hS hp hp' hgood.1 hsm hgood.2
  have hl' := isTriangleLinearization_of_zero hc' hS hp hp' hgood'.1 hsm' hgood'.2
  have hfr := (isFraming_timeBorder hH hp hp' hc hgood.1 hsm hp₀ hb).2.2
  have hfr' := (isFraming_timeBorder hH hp hp' hc' hgood'.1 hsm' hp₁ hb').2.2
  -- the second form is positive on the solution
  have hcol : rr'.reframe rr 0 (timeColumn Φ' H (Punctured.rep ξ') (τ u)) =
      timeColumn Φ H (Punctured.rep ξ) (τ u) :=
    reframe_timeColumn hc' hc hab' hab hH.still hgood'.1 hgood.1
      (fun q _ => (hle' q).trans_lt hr') (fun q _ => (hle q).trans_lt hr) ho' ho hm (τ u)
  have hfr'' := isFraming_reframe_triangle ho' ho hS.smooth hm hl' hl hfr'
  have hsr := o.sign_reframe ψ K rr' rr _ (hH.mem (τ u)) ho' ho hm (fun ζ hζ q hq =>
    ContactIndependence.triangleOperator_reframe ho' ho hm hl' hl hζ hq) hfr' hfr''
  rw [timeBorder, columnBorder_transport, hcol] at hfr'' hsr
  have hpos : 0 < ℓ' (rr'.coframe p₁ (rr.frame p₁ (Punctured.rep η p₁))) + α' * c :=
    pos_of_sign_columnBorder_eq o (hH.mem (τ u)) ho hfr hfr'' hηs hDη (hsr.trans he)
      (show 0 < ℓ (Punctured.rep η p₀) + α * c from hη1.symm ▸ one_pos)
  -- the second coordinate as a function of the first
  have hV : (p₁, Punctured.rep ξ p₁) ∈ V :=
    hc.subset_source ⟨hp₁, mem_ball_zero_iff.2 ((hle p₁).trans_lt hr)⟩
  have hV' : (p₁, Punctured.rep ξ' p₁) ∈ V' :=
    hc'.subset_source ⟨hp₁, mem_ball_zero_iff.2 ((hle' p₁).trans_lt hr')⟩
  obtain ⟨hdom, hτ⟩ := GLUA.transition_eq_of_eq hc'.isChartFamily
    (q := (p₁, Punctured.rep ξ p₁)) hV hV' (hm p₁ hp₁).symm
  set D := (fderiv ℝ (GLUA.transition Φ Ψ') (p₁, Punctured.rep ξ p₁)).comp
    (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin d → ℂ))
  have hD : HasStrictFDerivAt (fun w => GLUA.transition Φ Ψ' (p₁, w)) D (Punctured.rep ξ p₁) :=
    (((GLUA.contDiffOn_transition hc.isChartFamily hc'.isChartFamily).contDiffAt
      ((GLUA.isOpen_transitionDomain hc.isChartFamily hc'.isChartFamily).mem_nhds hdom)
        ).hasStrictFDerivAt (by simp)).comp _ ((hasStrictFDerivAt_const p₁ _).prodMk
          (hasStrictFDerivAt_id _))
  have hDv : D (Punctured.rep η p₁) = rr'.coframe p₁ (rr.frame p₁ (Punctured.rep η p₁)) := by
    show _ = (GLUB.fibreDeriv Φ' (p₁, Punctured.rep ξ' p₁)).inverse
      (GLUB.fibreDeriv Φ (p₁, Punctured.rep ξ p₁) (Punctured.rep η p₁))
    obtain ⟨e, he'⟩ := hc'.isInvertible _ hV'
    rw [GLUA.fibreDeriv_transition hc.isChartFamily hc'.isChartFamily hdom, hτ, ← he',
      ContinuousLinearMap.inverse_equiv]
    simp [D]
  let F := fun s => ℓ' (GLUA.transition Φ Ψ' (p₁, triangleEval hp hp' p₁ (g s).2)) + α' * (g s).1
  have hF : HasStrictDerivAt F (ℓ' (D (Punctured.rep η p₁)) + α' * c)
      (pathCoordinate Ψ p₀ ℓ α (τ u) (ev u)) := by
    have hg₁ := (ContinuousLinearMap.fst ℝ ℝ
      (Punctured.PuncturedSections d isSpaced_zero p)).hasStrictFDerivAt.comp_hasStrictDerivAt _ hg
    have hg₂ := ((triangleEval hp hp' p₁).comp (ContinuousLinearMap.snd ℝ ℝ
      (Punctured.PuncturedSections d isSpaced_zero p))).hasStrictFDerivAt.comp_hasStrictDerivAt _ hg
    have hat : triangleEval hp hp' p₁ (g (pathCoordinate Ψ p₀ ℓ α (τ u) (ev u))).2 =
        Punctured.rep ξ p₁ := by rw [hg0]; rfl
    exact ((ℓ'.hasStrictFDerivAt.comp _ hD).comp_hasStrictDerivAt_of_eq _ hg₂ hat.symm).add
      (hg₁.const_mul α')
  obtain ⟨N, hN, hmono⟩ := exists_nhds_strictMonoOn hF (hDv.symm ▸ hpos)
  have hcont : ContinuousAt (fun a => pathCoordinate Ψ p₀ ℓ α (τ a) (ev a)) u :=
    (continuousAt_triangleCoordinate hc hA.continuous hξ hp₀ ℓ).add
      (hA.continuous_time.continuousAt.const_mul α)
  have hev : ∀ᶠ a in 𝓝 u, pathCoordinate Ψ p₀ ℓ α (τ a) (ev a) ∈ N ∧
      pathCoordinate Ψ' p₁ ℓ' α' (τ a) (ev a) = F (pathCoordinate Ψ p₀ ℓ α (τ a) (ev a)) := by
    filter_upwards [hcont.eventually_mem hN, hsec _ univ_mem] with a ha ⟨_, ht, hs⟩
    refine ⟨ha, congrArg₂ (fun z t => ℓ' (Ψ' (p₁, z)) + α' * t) ?_ ht.symm⟩
    exact hs.2 p₁ hp₁
  refine ⟨_, hev, fun a ha b hb'' => ?_⟩
  rw [ha.2, hb''.2]
  exact (hmono.lt_iff_lt ha.1 hb''.1).symm

/-- **A coordinate of sign one near a pair.**  Where a form completes the linearised equation to a
bijection and its border has the sign one, its value is such a coordinate on an open set around the
pair. -/
theorem exists_positivePairCoordinate_of_sign (u : A)
    (hc : IsTriangleChart Tα Tβ Tγ (x : X) y v Φ Ψ V W ρ R)
    (hξ : IsTriangleSection Φ ρ (Punctured.rep ξ) (ev u)) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ ContactIndependence.triangleStrip) {ℓ : (Fin d → ℂ) →L[ℝ] ℝ} {α : ℝ}
    (hb : IsCompletion Φ H (τ u, ξ) p₀ ℓ α)
    (hs : o.sign ψ (H (τ u)) (triangleRep Φ (H (τ u)) (Punctured.rep ξ))
      (timeBorder Φ H (Punctured.rep ξ) (τ u) p₀ ℓ α) = 1) :
    ∃ U, u ∈ U ∧ (U, fun a => pathCoordinate Ψ p₀ ℓ α (τ a) (ev a)) ∈
      positivePairCoordinates o p H ψ τ ev := by
  obtain ⟨hu, hψ⟩ := hA.class_eq u
  obtain ⟨g, -, -, -, -, -, hsec⟩ := exists_pair_section_inverse hH hp hp' hc hA hξ hp₀ hb
  have hev := eventually_sign_timeBorder_eq hH hp hp' hc o x.2 y.2 v.2 hu hξ
    (hA.good _ _ _ _ _ _ hc u ξ hξ).1 hp₀ hb
  subst hψ
  set O := {z : ℝ × Punctured.PuncturedSections d isSpaced_zero p | IsCompletion Φ H z p₀ ℓ α ∧
    (Punctured.rep z.2 ∈ triangleSections d →
      o.sign (Quot.mk _ ⟨ev u, hu⟩) (H z.1) (triangleRep Φ (H z.1) (Punctured.rep z.2))
        (timeBorder Φ H (Punctured.rep z.2) z.1 p₀ ℓ α) =
      o.sign (Quot.mk _ ⟨ev u, hu⟩) (H (τ u)) (triangleRep Φ (H (τ u)) (Punctured.rep ξ))
        (timeBorder Φ H (Punctured.rep ξ) (τ u) p₀ ℓ α))}
  set U := interior {a : A | g (pathCoordinate Ψ p₀ ℓ α (τ a) (ev a)) ∈ O ∧
    (g (pathCoordinate Ψ p₀ ℓ α (τ a) (ev a))).1 = τ a ∧ IsTriangleSection Φ ρ
      (Punctured.rep (g (pathCoordinate Ψ p₀ ℓ α (τ a) (ev a))).2) (ev a)}
  refine ⟨U, mem_interior_iff_mem_nhds.2 (hsec O hev), isOpen_interior, fun a ha => ?_,
    fun a ha b hb' hab => ?_, fun a ha => ?_⟩
  · exact ((continuousAt_triangleCoordinate hc hA.continuous (interior_subset ha).2.2 hp₀ ℓ).add
      (hA.continuous_time.continuousAt.const_mul α)).continuousWithinAt
  · obtain ⟨-, h1, h1'⟩ := interior_subset ha
    obtain ⟨-, h2, h2'⟩ := interior_subset hb'
    rw [show pathCoordinate Ψ p₀ ℓ α (τ a) (ev a) = pathCoordinate Ψ p₀ ℓ α (τ b) (ev b) from hab]
      at h1 h1'
    exact hA.injective (Prod.ext (h1.symm.trans h2)
      (eq_of_isTriangleSection (hA.class_eq a).1 (hA.class_eq b).1 h1' h2'))
  obtain ⟨⟨hz, hzs⟩, ht, hζ⟩ := interior_subset ha
  obtain ⟨ζ, hζ'⟩ : ∃ ζ, g (pathCoordinate Ψ p₀ ℓ α (τ a) (ev a)) = (τ a, ζ) := ⟨_, Prod.ext ht rfl⟩
  rw [hζ'] at hz hzs hζ
  exact ⟨Φ, Ψ, V, W, ρ, R, ζ, p₀, ℓ, α, hc, hζ, hp₀, hz,
    (hzs (hA.good _ _ _ _ _ _ hc a ζ hζ).1).trans hs, .rfl⟩

/-- **A form and its sign.**  The value of a form that completes the linearised equation at a pair,
times the sign of its border, is near the pair a coordinate of sign one. -/
theorem exists_positivePairCoordinate_of_completion (u : A)
    (hc : IsTriangleChart Tα Tβ Tγ (x : X) y v Φ Ψ V W ρ R)
    (hξ : IsTriangleSection Φ ρ (Punctured.rep ξ) (ev u)) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ ContactIndependence.triangleStrip) {ℓ : (Fin d → ℂ) →L[ℝ] ℝ} {α : ℝ}
    (hb : IsCompletion Φ H (τ u, ξ) p₀ ℓ α) :
    ∃ U, u ∈ U ∧ (U, fun a => (o.sign ψ (H (τ u)) (triangleRep Φ (H (τ u)) (Punctured.rep ξ))
      (timeBorder Φ H (Punctured.rep ξ) (τ u) p₀ ℓ α) : ℝ) *
        pathCoordinate Ψ p₀ ℓ α (τ a) (ev a)) ∈ positivePairCoordinates o p H ψ τ ev := by
  obtain ⟨hu, hψ⟩ := hA.class_eq u
  have hgood := hA.good _ _ _ _ _ _ hc u ξ hξ
  have hsm := exists_norm_rep_le_of_isTriangleSection hc hξ
  obtain ⟨r, hr, hle⟩ := id hsm
  obtain ⟨_, _, _, hS⟩ := hH.setting (τ u)
  have ho : ContactIndependence.IsOverTriangle (triangleRep Φ (H (τ u)) (Punctured.rep ξ))
      (H (τ u)) ψ :=
    hψ ▸ isOverTriangle_of_section hS hp hp' hc hu hξ hgood.1 hr (fun q _ => hle q)
  have hfr := (isFraming_timeBorder hH hp hp' hc hgood.1 hsm hp₀ hb).2.2
  rcases o.sign_eq_one_or ψ _ _ _ (hH.mem (τ u)) ho hfr with e | e
  · simpa only [e, Int.cast_one, one_mul] using
      exists_positivePairCoordinate_of_sign hH hA hp hp' u hc hξ hp₀ hb e
  have hbn : IsCompletion Φ H (τ u, ξ) p₀ (-ℓ) (-α) := by
    have h := Function.Bijective.comp (g := fun z : _ × ℝ => (z.1, -z.2))
      ((Equiv.refl _).prodCongr (Equiv.neg ℝ)).bijective hb
    unfold IsCompletion
    convert h using 2 with w
    exact Prod.ext rfl (by simp [add_comm])
  have hfn := (isFraming_timeBorder hH hp hp' hc hgood.1 hsm hp₀ hbn).2.2
  obtain ⟨⟨c, η⟩, hk⟩ := hb.2 (0, 1)
  obtain ⟨hk0, hk1⟩ := Prod.mk.inj hk
  obtain ⟨hηs, hDη⟩ := kernel_pathEquation_mem hH hp hp' hc hgood.1 hsm hp₀ hb hk0
  have hv : (-ℓ) (Punctured.rep η p₀) + -α * c = -1 := by
    rw [← hk1]; simp; ring
  have hsn := sign_columnBorder_eq_mul o (hH.mem (τ u)) ho hfr hfn hηs hDη (by rw [hv]; simp)
  rw [hv, hk1] at hsn
  have h := exists_positivePairCoordinate_of_sign hH hA hp hp' (o := o) u hc hξ hp₀ hbn
    (hsn.trans (by
      rw [show columnBorder (timeColumn Φ H (Punctured.rep ξ) (τ u))
        (fun w => ℓ (w p₀)) α = timeBorder Φ H (Punctured.rep ξ) (τ u) p₀ ℓ α from rfl, e]
      simp))
  refine h.imp fun U hU => ⟨hU.1, ?_⟩
  convert hU.2 using 3 with a
  rw [e]
  simp [pathCoordinate, triangleCoordinate]
  ring

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] hH hA in
/-- **Completions exist** where the linearised equation is onto with a kernel of dimension one. -/
theorem exists_isCompletion {z : ℝ × Punctured.PuncturedSections d isSpaced_zero p}
    (hsurj : Function.Surjective (fderiv ℝ (pathEquation (p := p) Φ H) z))
    (hker : Module.finrank ℝ (fderiv ℝ (pathEquation (p := p) Φ H) z).ker = 1) :
    ∃ p₀ ∈ ContactIndependence.triangleStrip, ∃ ℓ α, IsCompletion Φ H z p₀ ℓ α := by
  set L := fderiv ℝ (pathEquation (p := p) Φ H) z
  have : Module.Free ℝ L.ker := Module.Free.of_divisionRing ℝ _
  obtain ⟨⟨⟨c, η⟩, hη⟩, hne, hspan⟩ := finrank_eq_one_iff'.1 hker
  have hbij : ∀ (q : ℝ × ℝ) (k : (Fin d → ℂ) →L[ℝ] ℝ) (α : ℝ), k (Punctured.rep η q) + α * c ≠ 0 →
      IsCompletion Φ H z q k α := fun q k α hk => by
    let f : ℝ × Punctured.PuncturedSections d isSpaced_zero p →L[ℝ] ℝ :=
      (k.comp (triangleEval hp hp' q)).comp (ContinuousLinearMap.snd ℝ _ _) +
        α • ContinuousLinearMap.fst ℝ _ _
    exact bijective_prod_of_ne_zero L.toLinearMap f.toLinearMap hsurj hη
      (fun w hw => (hspan ⟨w, hw⟩).imp fun _ h => congrArg Subtype.val h) hk
  by_cases hη0 : η = 0
  · refine ⟨(0, 1), ⟨⟨by simp, mem_univ _⟩, by simp⟩, 0, 1, hbij _ _ _ ?_⟩
    have hc : c ≠ 0 := fun h => hne (Subtype.ext (Prod.ext h hη0))
    simpa using hc
  obtain ⟨q, hq, hnz⟩ : ∃ q ∈ ContactIndependence.triangleStrip, Punctured.rep η q ≠ 0 := by
    by_contra h
    push Not at h
    exact hη0 (eq_of_eqOn_rep hp hp' fun q hq => by
      rw [puncturedStrip_zero] at hq
      rw [h q hq, map_zero, Pi.zero_apply])
  obtain ⟨ℓ, hℓ⟩ := exists_dual_vector ℝ (Punctured.rep η q) (norm_ne_zero_iff.2 hnz)
  exact ⟨q, hq, ℓ, 0, hbij _ _ _ (by rw [zero_mul, add_zero, hℓ.2]; simpa using hnz)⟩

/-- **The coordinates of sign one orient the space**, where at every pair the linearised equation is
onto with a kernel of dimension one in some chart family. -/
theorem isOrientingFamily_positivePairCoordinates
    (hreg : ∀ u : A, ∃ Φ Ψ V W ρ R, IsTriangleChart Tα Tβ Tγ (x : X) y v Φ Ψ V W ρ R ∧
      ∃ ξ : Punctured.PuncturedSections d isSpaced_zero p,
        IsTriangleSection Φ ρ (Punctured.rep ξ) (ev u) ∧
        Function.Surjective (fderiv ℝ (pathEquation (p := p) Φ H) (τ u, ξ)) ∧
        Module.finrank ℝ (fderiv ℝ (pathEquation (p := p) Φ H) (τ u, ξ)).ker = 1) :
    GLUB.IsOrientingFamily (positivePairCoordinates o p H ψ τ ev) := by
  refine ⟨fun c hc => hc.1, fun c hc => hc.2.1, fun c hc => hc.2.2.1, fun u => ?_,
    fun c hc c' hc' u hu => ?_⟩
  · obtain ⟨Φ, Ψ, V, W, ρ, R, hch, ξ, hξ, hs, hk⟩ := hreg u
    obtain ⟨p₀, hp₀, ℓ, α, hb⟩ := exists_isCompletion hp hp' hs hk
    obtain ⟨U, hU, h⟩ :=
      exists_positivePairCoordinate_of_completion hH hA hp hp' (o := o) u hch hξ hp₀ hb
    exact ⟨_, h, hU⟩
  obtain ⟨Φ, Ψ, V, W, ρ, R, ξ, p₀, ℓ, α, hch, hξ, hp₀, hb, hs, he⟩ := hc.2.2.2 u hu.1
  obtain ⟨Φ', Ψ', V', W', ρ', R', ξ', p₁, ℓ', α', hch', hξ', hp₁, hb', hs', he'⟩ :=
    hc'.2.2.2 u hu.2
  obtain ⟨N, hN, hord⟩ := exists_nhds_pair_order_iff hH hA hp hp' u hch hch' hξ hξ' hp₀
    hp₁ hb hb' (hs'.trans hs.symm)
  refine ⟨_, inter_mem hN (he.and he'), fun a ha b hb'' => ?_⟩
  rw [ha.2.1, ha.2.2, hb''.2.1, hb''.2.2]
  exact hord a ha.1 b hb''.1

end FarFloer.Signs
