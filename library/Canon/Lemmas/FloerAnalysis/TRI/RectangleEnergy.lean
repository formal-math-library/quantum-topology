/-
Finite energy and the uniform energy bound for holomorphic rectangles.
-/
import Canon.Lemmas.FloerAnalysis.TRI.EnergyBound
import Canon.Lemmas.FloerAnalysis.TRI.FiniteEnergy
import Canon.Lemmas.FloerAnalysis.TRI.RectangleDomains
import Canon.Lemmas.FloerAnalysis.TRI.RectangleEnds
import Canon.Lemmas.FloerAnalysis.TRI.TriangleEnergy

/-!
# The energy of rectangles

A map of the disc that is smooth off the vertices `-i`, `stripMap (c i)`, `stripMap (c' i)`, `i` of
a rectangle and converges exponentially in the coordinates of their ends has finite energy.  In an
admissible multi-diagram the rectangles of finite energy that do not wind about the basepoints,
connect four given generators and are holomorphic for structures tamed with one constant have
bounded energy, and the bound depends neither on the modulus nor on the structures.

## Main results

* `FloerAnalysis.exists_nhds_puncturePoint_energy_ne_top`: finite energy at a puncture.
* `FloerAnalysis.energy_ball_ne_top_of_rectangleEnds`: finite energy of a rectangle.
* `FloerAnalysis.MultiAnalyticData.exists_energy_bound_rectangle`: the uniform bound.
-/

open Complex Metric Set Filter Function HeegaardFloer SymmetricProductSpace
open scoped Manifold ContDiff Topology ENNReal NNReal Real

noncomputable section

namespace FloerAnalysis

section Finite

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E fun x : M => TangentSpace 𝓘(ℝ, E) x}
  {f : ℂ → M}

/-- On the open strip the point with a coordinate at a puncture is the image of the point of the
strip with that coordinate. -/
theorem puncturePoint_eq_stripMap_cornerInv (c : ℝ) {w : ℂ} (hw : w ∈ complexStrip) :
    puncturePoint c w = stripMap (cornerInv c w) :=
  puncturePoint_eq (by rw [cornerExp_cornerInv (exp_neg_ne_one hw), sub_sub_cancel])

/-- The vertex of a puncture has a neighbourhood meeting the open disc in finite energy when the
map converges exponentially in its end. -/
theorem exists_nhds_puncturePoint_energy_ne_top [FiniteDimensional ℝ E] (c : ℝ)
    (hsm : MDifferentiableOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f (ball 0 1)) {x : M}
    (h : ConvergesExponentially 𝓘(ℝ, E)
      (fun p : ℝ × ℝ => f (puncturePoint c ((p.1 : ℂ) - (p.2 : ℂ) * I))) x) :
    ∃ U : Set ℂ, IsOpen U ∧ stripMap (c * I) ∈ U ∧ energy G (U ∩ ball 0 1) f ≠ ⊤ := by
  have hmem : ∀ w ∈ complexStrip, cornerInv c w ∈ complexStrip := fun w hw => mapsTo_cornerInv hw
  obtain ⟨R, hR⟩ := energy_image_end_ne_top (G := G) (φ := puncturePoint c)
    (fun w hw => differentiableAt_puncturePoint c (Ioo_subset_Icc_self hw))
    (fun w hw => by
      rw [puncturePoint_eq_stripMap_cornerInv c hw, mem_ball_zero_iff]
      exact norm_stripMap_lt (hmem w hw).1 (hmem w hw).2)
    (fun a ha b hb e => by
      rw [puncturePoint_eq_stripMap_cornerInv c ha, puncturePoint_eq_stripMap_cornerInv c hb] at e
      have e' := congrArg stripInv e
      rw [stripInv_stripMap (Ioo_subset_Icc_self (hmem a ha)),
        stripInv_stripMap (Ioo_subset_Icc_self (hmem b hb))] at e'
      rw [← cornerMap_cornerInv (c := c) ha, ← cornerMap_cornerInv (c := c) hb, e'])
    (σ := -1) (Or.inr rfl) hsm (x := x) (by
      convert h using 4
      push_cast
      ring)
  have hv : stripMap ((c : ℂ) * I) ∈ closedBall (0 : ℂ) 1 \ {-I, I} := by
    refine ⟨(heightPoint c).2, ?_⟩
    simp only [mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨stripMap_ne_neg_I (exp_pi_I_mul_add_I_ne_zero (by simp) (by simp)),
      stripMap_ne_I (by simp)⟩
  have hsub : ball (0 : ℂ) 1 ⊆ closedBall 0 1 \ {-I, I} := fun z hz =>
    ⟨ball_subset_closedBall hz, fun hzv => by
      simp only [mem_insert_iff, mem_singleton_iff] at hzv
      rcases hzv with rfl | rfl <;> simp at hz⟩
  have hlim : Tendsto (fun z => ‖cornerExp c (stripInv z) - 1‖) (𝓝[ball 0 1] stripMap (c * I))
      (𝓝 0) := by
    have hc : Continuous fun z => ‖cornerExp c z - 1‖ := by
      simp only [cornerExp]
      fun_prop
    have h1 := (hc.tendsto _).comp ((continuousOn_stripInv _ hv).mono hsub)
    rw [stripInv_stripMap (by simp)] at h1
    simpa [cornerExp, Function.comp_def] using h1
  refine exists_nhds_energy_ne_top hR
    (((hlim.eventually (eventually_lt_nhds (Real.exp_pos (-(π * R))))).and
      eventually_mem_nhdsWithin).mono fun z hz => ?_)
  have hn : ‖z‖ < 1 := mem_ball_zero_iff.1 hz.2
  set w := stripInv z with hw
  have hws : w ∈ complexStrip := ⟨re_stripInv_pos hn, re_stripInv_lt_one hn⟩
  have hne : cornerExp c w - 1 ≠ 0 := fun e => by
    have := im_cornerExp_pos (c := c) hws
    rw [sub_eq_zero.1 e] at this
    simp at this
  have hlog : Real.log ‖cornerExp c w - 1‖ < -(π * R) :=
    (Real.log_lt_iff_lt_exp (norm_pos_iff.2 hne)).2 hz.1
  refine ⟨cornerMap c w, ⟨mapsTo_cornerMap hws, ?_⟩, ?_⟩
  · rw [im_cornerMap]
    have : Real.log ‖cornerExp c w - 1‖ / π < -R :=
      (div_lt_iff₀ Real.pi_pos).2 (by linarith)
    linarith
  · rw [puncturePoint_eq_stripMap_cornerInv c (mapsTo_cornerMap hws), cornerInv_cornerMap hws,
      stripMap_stripInv hn]

/-- **Finite energy of rectangles.**  A map of the closed disc that is smooth off the four
vertices of a rectangle and converges exponentially in the coordinates of their ends has finite
energy on the open disc. -/
theorem energy_ball_ne_top_of_rectangleEnds [FiniteDimensional ℝ E] {c c' : ℝ}
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ f
      (closedBall 0 1 \ {-I, stripMap (c * I), stripMap (c' * I), I})) {x y z v : M}
    (hx : ConvergesExponentially 𝓘(ℝ, E) (fun p => cornerForm 1 f (p.1, -p.2)) x)
    (hy : ConvergesExponentially 𝓘(ℝ, E)
      (fun p : ℝ × ℝ => f (puncturePoint c ((p.1 : ℂ) - (p.2 : ℂ) * I))) y)
    (hz : ConvergesExponentially 𝓘(ℝ, E)
      (fun p : ℝ × ℝ => f (puncturePoint c' ((p.1 : ℂ) - (p.2 : ℂ) * I))) z)
    (hv : ConvergesExponentially 𝓘(ℝ, E) (cornerForm 1 f) v) :
    energy G (ball 0 1) f ≠ ⊤ := by
  have hside : ∀ c : ℝ, ‖stripMap (c * I)‖ = 1 := fun c => norm_stripMap_of_re_eq_zero (by simp)
  have hVb : Disjoint ({-I, stripMap (c * I), stripMap (c' * I), I} : Set ℂ) (ball 0 1) :=
    disjoint_left.2 fun w hw hwb => by
      simp only [mem_insert_iff, mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> simp [hside] at hwb
  have hsm : MDifferentiableOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f (ball 0 1) :=
    (hf.mono fun w hw => ⟨ball_subset_closedBall hw, fun hwv =>
      disjoint_left.1 hVb hwv hw⟩).mdifferentiableOn (by simp)
  refine energy_ball_ne_top_of_finite (Set.toFinite _) hVb hf fun w hw => ?_
  simp only [mem_insert_iff, mem_singleton_iff] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · obtain ⟨U, hU, hwU, he⟩ := exists_nhds_discChart_energy_ne_top (G := G) (r := 1) norm_one
      (Or.inr rfl) hsm (x := x) (by simpa using hx)
    exact ⟨U, hU, by simpa using hwU, he⟩
  · exact exists_nhds_puncturePoint_energy_ne_top c hsm hy
  · exact exists_nhds_puncturePoint_energy_ne_top c' hsm hz
  · obtain ⟨U, hU, hwU, he⟩ := exists_nhds_discChart_energy_ne_top (G := G) (r := 1) norm_one
      (Or.inl rfl) hsm (x := v) (by simpa using hv)
    exact ⟨U, hU, by simpa using hwU, he⟩

end Finite

namespace MultiAnalyticData

variable {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D) {a b e o : Fin n}

/-- The boundary values of a rectangle are tuples of points of the circles. -/
theorem mem_circles_of_boundaryIn {x y z v : SymmetricProductSpace D.Surface D.d} {l m : ℝ}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : BoundaryIn (rectangleBoundary l m (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve e)) (torus (range ∘ D.curve o)) x y z v) u)
    {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) {q : Fin D.d → D.Surface}
    (hq : SymmetricProductSpace.mk q = diskExtension u ζ) (k : Fin D.d) :
    q k ∈ ⋃ i, familySet D.curve i := by
  have hb := sphere_subset_closedBall hζ
  rw [diskExtension, dif_pos hb] at hq
  have key : ∀ i, u ⟨ζ, hb⟩ ∈ torus (range ∘ D.curve i) → q k ∈ ⋃ i, familySet D.curve i := by
    rintro i ⟨p, hp, hpq⟩
    obtain ⟨σ, rfl⟩ := (mk_eq_mk_iff p q).1 (hpq.trans hq.symm)
    exact mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨σ k, hp (σ k)⟩⟩
  obtain ⟨-, -, -, -, h5, h6, h7, h8⟩ := hu ⟨ζ, hb⟩ (mem_sphere_zero_iff_norm.1 hζ)
  rcases le_total 0 ζ.re with hr | hr
  · exact key a (h5 hr)
  · rcases le_total ζ.im l with hl | hl
    · exact key b (h6 hr hl)
    · rcases le_total ζ.im m with hm | hm
      · exact key e (h7 hr hl hm)
      · exact key o (h8 hr hm)

variable (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
  fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)

/-- Rectangles of finite energy that are holomorphic for structures tamed with the constant `C` have
energy at most a multiple of each bound on their windings at the marked points. -/
theorem exists_energy_le_rectangle (C : ℝ≥0) :
    ∃ K : ℝ≥0, ∀ (M : ℕ) (x : D.Generator a b) (y : D.Generator b e) (z : D.Generator e o)
      (v : D.Generator a o) (l m : ℝ) (J : ℂ → ∀ p : SymmetricProductSpace D.Surface D.d,
        TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
      (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
      BoundaryIn (rectangleBoundary l m (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b))
        (torus (range ∘ D.curve e)) (torus (range ∘ D.curve o)) x.1 y.1 z.1 v.1) u →
      (∀ ζ ∈ ball (0 : ℂ) 1, IsTamedField Δ.metric G Δ.nearDiagonal C (J ζ) ∧
        ∀ p ∈ Δ.nearDiagonal, ∀ w : Fin D.d → ℂ, J ζ p w = I • w) →
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) ∞ (diskExtension u) (ball 0 1) →
      (∀ ζ ∈ ball (0 : ℂ) 1, planeDeriv (diskExtension u) ζ I =
        J ζ (diskExtension u ζ) (planeDeriv (diskExtension u) ζ 1)) →
      energy G (ball 0 1) (diskExtension u) ≠ ⊤ →
      (∀ p ∈ Δ.marked, ∀ k, HasDiscWinding SymmetricProductSpace.mk p (diskExtension u) k →
        k ≤ (M : ℤ)) →
      energy G (ball 0 1) (diskExtension u) ≤ (K * M : ℝ≥0) := by
  obtain ⟨hV, hdiag, hB, hg⟩ := Δ.data_conditions
  obtain ⟨K, hK⟩ := exists_energy_le_of_windings (g := Δ.metric) G hg
  refine ⟨C * K, fun M x y z v l m J u hu hJ hsm hhol hfin hmarked => ?_⟩
  have hsame : (⋃ i, familySet D.curve i) = ⋃ i, ⋃ c, range (D.curve i c) := rfl
  have hdom := fun {p} (hp : p ∉ ⋃ i, familySet D.curve i) {k : ℤ} hk =>
    discWinding_nonneg_and_le (N := ⋃ i, familySet D.curve i) (B := Δ.marked)
      (hsame ▸ Δ.meetsEveryRegion) hV hB (fun ζ hζ => (hJ ζ hζ).2) hsm hhol
      (fun ζ hζ q hq => mem_circles_of_boundaryIn hu hζ hq) hp (n := k) hk
  rw [ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_natCast]
  refine hK Δ.nearDiagonal C J u hV hdiag hsm hJ hhol _ (isChartNull_circles D)
    (fun ζ hζ q hq => mem_circles_of_boundaryIn hu hζ hq) ⟨1, by simp, ?_⟩ hfin M
    fun p hp k hk => (hdom hp hk).2 M fun q hq _ k' hk' => hmarked q hq k' hk'
  have h1 : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  obtain ⟨-, -, -, -, h5, -⟩ := hu ⟨1, h1⟩ (by simp)
  obtain ⟨q, hq, hqv⟩ := h5 (by simp)
  rw [diskExtension, dif_pos h1, ← hqv, nodup_points_mk]
  exact not_not.1 fun hn => disjoint_left.1 (Δ.disjoint_closure a)
    (subset_closure (hdiag ⟨q, hn, rfl⟩)) ⟨q, hq, rfl⟩

/-- **The energy bound for rectangles.**  In an admissible diagram the rectangles of finite energy
of every modulus that connect four given generators, do not wind about the basepoints and are
holomorphic for structures tamed with the constant `C` have bounded energy. -/
theorem exists_energy_bound_rectangle (hadm : D.IsAdmissible) (hab : a ≠ b) (hbe : b ≠ e)
    (heo : e ≠ o) (hao : a ≠ o) (C : ℝ≥0) (x : D.Generator a b) (y : D.Generator b e)
    (z : D.Generator e o) (v : D.Generator a o) :
    ∃ A : ℝ≥0, ∀ (l m : ℝ) (J : ℂ → ∀ p : SymmetricProductSpace D.Surface D.d,
        TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
      (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
      -1 < l ∧ l < m ∧ m < 1 →
      BoundaryIn (rectangleBoundary l m (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b))
        (torus (range ∘ D.curve e)) (torus (range ∘ D.curve o)) x.1 y.1 z.1 v.1) u →
      (∀ q, HasDiscWinding SymmetricProductSpace.mk (D.w q) (diskExtension u) 0) →
      (∀ ζ ∈ ball (0 : ℂ) 1, IsTamedField Δ.metric G Δ.nearDiagonal C (J ζ) ∧
        ∀ p ∈ Δ.nearDiagonal, ∀ w : Fin D.d → ℂ, J ζ p w = I • w) →
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) ∞ (diskExtension u) (ball 0 1) →
      (∀ ζ ∈ ball (0 : ℂ) 1, planeDeriv (diskExtension u) ζ I =
        J ζ (diskExtension u ζ) (planeDeriv (diskExtension u) ζ 1)) →
      energy G (ball 0 1) (diskExtension u) ≠ ⊤ →
      energy G (ball 0 1) (diskExtension u) ≤ A := by
  obtain ⟨hV, -, hB, -⟩ := Δ.data_conditions
  obtain ⟨K, hK⟩ := Δ.exists_energy_le_rectangle G (a := a) (b := b) (e := e) (o := o) C
  obtain ⟨M, hM⟩ := Δ.exists_winding_bound_rectangle hadm hab hbe heo hao x y z v
  refine ⟨K * M, fun l m J u h hu hw hJ hsm hhol hfin => hK M x y z v l m J u hu hJ hsm hhol hfin
    (hM l m u h hu hw fun p hp k hk => ?_)⟩
  exact (discWinding_nonneg_and_le (N := ⋃ i, familySet D.curve i) (B := Δ.marked)
    Δ.meetsEveryRegion hV hB (fun ζ hζ => (hJ ζ hζ).2) hsm hhol
    (fun ζ hζ q hq => mem_circles_of_boundaryIn hu hζ hq) (Δ.marked_finite_and_off.2 p hp) hk).1

end MultiAnalyticData

end FloerAnalysis
