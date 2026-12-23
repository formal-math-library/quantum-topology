/-
The three charts of a sequence of holomorphic triangles of a multi-diagram are bounded.
-/
import Canon.Lemmas.FloerAnalysis.CPT.EnergyStrip
import Canon.Lemmas.FloerAnalysis.EN.Conformal
import Canon.Lemmas.FloerAnalysis.TRI.BoundedChart
import Canon.Lemmas.FloerAnalysis.TRI.TriangleBounds
import Canon.Lemmas.FloerAnalysis.TRI.TriangleLimit
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRegularity

/-!
# The charts of a sequence of triangles

Along a converging sequence of families over the triangle, holomorphic triangles of `w`-free
classes with bounded energy satisfy in each of the three charts the hypotheses of compactness.

## Main results

* `FloerAnalysis.energy_ball_comp_rotation`: the energy is invariant under rotations.
* `FloerAnalysis.exists_forall_dirichletIntegral_cornerForm_le`: the energy bounds the Dirichlet
  integral in every chart.
* `FloerAnalysis.MultiAnalyticData.exists_isBoundedChart_of_small`: the three charts, from small
  energy in small discs.
* `FloerAnalysis.MultiAnalyticData.exists_isBoundedChart_triangles`: the three charts.
-/

open Bundle Set Filter Metric MeasureTheory Complex HeegaardFloer
open scoped Manifold ContDiff Topology Real NNReal ENNReal

noncomputable section

namespace FloerAnalysis

/-! ### Energy in a turned chart -/

section Turned

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  (G : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E fun x : X => TangentSpace 𝓘(ℝ, E) x)

omit [FiniteDimensional ℝ E] in
/-- The energy on the open disc is invariant under rotations. -/
theorem energy_ball_comp_rotation {r : ℂ} (hr : ‖r‖ = 1) {v : ℂ → X}
    (hv : MDifferentiableOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) v (ball 0 1)) :
    energy G (ball 0 1) (v ∘ (r * ·)) = energy G (ball 0 1) v := by
  have hr0 : r ≠ 0 := norm_pos_iff.1 (hr ▸ one_pos)
  rw [EN.energy_comp_of_hasDerivAt measurableSet_ball (φ' := fun _ => r)
    (fun z _ => by simpa using (hasDerivAt_id z).const_mul r)
    (mul_right_injective₀ hr0).injOn
    fun z hz => (hv _ (by simpa [hr] using hz)).mdifferentiableAt
      (isOpen_ball.mem_nhds (by simpa [hr] using hz))]
  congr 1
  ext z
  refine ⟨?_, fun hz => ⟨r⁻¹ * z, by simpa [hr] using hz, by field_simp⟩⟩
  rintro ⟨w, hw, rfl⟩
  simpa [hr] using hw

/-- In every chart the Dirichlet integral is at most a constant times the energy. -/
theorem exists_forall_dirichletIntegral_cornerForm_le [CompactSpace X] {e : X → W}
    (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e) :
    ∃ C : ℝ≥0, ∀ (r : Circle) (u : C(closedBall (0 : ℂ) 1, X)),
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (diskExtension u) (ball 0 1) →
      dirichletIntegral (e ∘ cornerForm (r : ℂ) (diskExtension u)) univ ≤
        C * energy G (ball 0 1) (diskExtension u) := by
  obtain ⟨C, hC⟩ := exists_forall_dirichletIntegral_stripForm_le G he isCompact_univ
  refine ⟨C, fun r u hu => ?_⟩
  set ur : C(closedBall (0 : ℂ) 1, X) := u.comp ⟨fun z => ⟨(r : ℂ) * z, by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, one_mul]
    exact mem_closedBall_zero_iff.1 z.2⟩, by fun_prop⟩ with hur
  have hd : MDifferentiableOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) (ball 0 1) := fun z hz =>
    ((hu.contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt
      (by simp)).mdifferentiableWithinAt
  have heq : EqOn (diskExtension u ∘ ((r : ℂ) * ·)) (diskExtension ur) (ball 0 1) := fun z hz => by
    rw [Function.comp_apply, StripDisc.diskExtension_apply (ball_subset_closedBall hz),
      StripDisc.diskExtension_apply (by simpa [Circle.norm_coe] using ball_subset_closedBall hz)]
    rfl
  have hmd : MDifferentiableOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u ∘ ((r : ℂ) * ·)) (ball 0 1) := by
    refine hd.comp ?_ fun z hz => by simpa [Circle.norm_coe] using hz
    exact mdifferentiableOn_iff_differentiableOn.2 ((differentiableOn_id.const_mul _))
  have h := hC ur _ heq (mapsTo_univ _ _) hmd
  rw [energy_ball_comp_rotation G (Circle.norm_coe r) hd] at h
  refine le_of_eq_of_le (setLIntegral_congr_fun (measurableSet_Ioo.prod MeasurableSet.univ)
    fun p hp => ?_) h
  congr 3
  refine (Filter.EventuallyEq.fderiv_eq ?_)
  filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds hp] with q hq
  have hb : stripMap ((q.1 : ℂ) + q.2 * I) ∈ ball (0 : ℂ) 1 :=
    StripDisc.stripMap_mem_ball (by simpa using hq.1)
  simp only [Function.comp_apply, cornerForm, discChart, stripForm]
  exact congrArg e (heq hb)

end Turned

namespace MultiAnalyticData

open FamilySpace (Family familyDomain familyCoefficients)

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D)

variable {i j l : Fin N} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  {Jab Jbc Jac : ℕ → ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {Jab' Jbc' Jac' : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {T : ℝ} {J : ℕ → Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {J' : Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hfam : ∀ n, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric (Jab n) (Jbc n) (Jac n) T (J n))
  (hfam' : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric Jab' Jbc' Jac' T J')
  (hJ : Tendsto J atTop (𝓝 J'))

include hfam hfam' hJ in
/-- The coefficients converge at every point of the punctured triangle. -/
theorem tendsto_chartCoeff_triangles (x : SymmetricProductSpace D.Surface D.d)
    {g : ℝ × ℝ → ℂ} {z : ℝ × ℝ} (hz : g z ∈ puncturedTriangle) {y : Fin D.d → ℂ}
    (hy : y ∈ (chartAt (Fin D.d → ℂ) x).target) :
    Tendsto (fun p : ℕ × (Fin D.d → ℂ) =>
        chartCoeff (chartAt (Fin D.d → ℂ) x) (fun q => J p.1 (g q)) (z, p.2))
      (atTop ×ˢ 𝓝 y)
      (𝓝 (chartCoeff (chartAt (Fin D.d → ℂ) x) (fun q => J' (g q)) (z, y))) := by
  set Q : Set (Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) :=
    {F | ∀ p, ContDiffOn ℝ ∞ (familyCoefficients F p) (familyDomain (Fin D.d → ℂ) p)}
  have hQ : ∀ n, J n ∈ Q := fun n => contDiffOn_coefficients_family (hfam n).1
  have hQ' : J' ∈ Q := contDiffOn_coefficients_family hfam'.1
  simp only [chartCoeff_chartAt_family]
  have hy' : ((g z, y) : ℂ × (Fin D.d → ℂ)) ∈ familyDomain (Fin D.d → ℂ) x := ⟨hz, by simpa⟩
  have hev : ∀ᶠ p : ℕ × (Fin D.d → ℂ) in atTop ×ˢ 𝓝 y,
      ((g z, p.2) : ℂ × (Fin D.d → ℂ)) ∈ familyDomain (Fin D.d → ℂ) x :=
    (tendsto_snd.eventually ((chartAt (Fin D.d → ℂ) x).open_target.eventually_mem hy)).mono
      fun p hp => ⟨hz, by simpa⟩
  refine ((FamilySpace.continuousOn_familyCoefficients (Q := Q) (fun F hF => hF) x)
    ((⟨J', hQ'⟩ : Q), (g z, y)) ⟨mem_univ _, hy'⟩).tendsto.comp
    (f := fun p : ℕ × (Fin D.d → ℂ) => ((⟨J p.1, hQ p.1⟩ : Q), (g z, p.2))) ?_
  refine tendsto_nhdsWithin_iff.2 ⟨?_, hev.mono fun p hp => ⟨mem_univ _, hp⟩⟩
  exact ((tendsto_subtype_rng.2 hJ : Tendsto (fun n => (⟨J n, hQ n⟩ : Q)) atTop
    (𝓝 ⟨J', hQ'⟩)).comp tendsto_fst).prodMk_nhds
    (tendsto_const_nhds.prodMk_nhds tendsto_snd)

include hfam hfam' hJ in
/-- The values along a segment of the triangle converge to those of the limit, as paths. -/
theorem tendsto_path_triangles {r : ℂ} {t : ℝ}
    {Pn : ℕ → ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
    {P : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
    (hmem : ∀ s ∈ Icc (0 : ℝ) 1, discChart r ((s : ℂ) + t * I) ∈ puncturedTriangle)
    (hPn : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, J n (discChart r ((s : ℂ) + t * I)) = Pn n s)
    (hP : ∀ s ∈ Icc (0 : ℝ) 1, J' (discChart r ((s : ℂ) + t * I)) = P s)
    (p : SymmetricProductSpace D.Surface D.d) (z : ℝ × ℝ)
    (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (q : Fin D.d → ℂ)
    (hq : q ∈ (chartAt (Fin D.d → ℂ) p).target) :
    Tendsto (fun a : ℕ × (Fin D.d → ℂ) =>
        chartCoeff (chartAt (Fin D.d → ℂ) p) (fun z => Pn a.1 z.1) (z, a.2))
      (atTop ×ˢ 𝓝 q)
      (𝓝 (chartCoeff (chartAt (Fin D.d → ℂ) p) (fun z => P z.1) (z, q))) := by
  have h := Δ.tendsto_chartCoeff_triangles hfam hfam' hJ p
    (g := fun w : ℝ × ℝ => discChart r ((w.1 : ℂ) + t * I)) (z := z) (hmem _ hz.1) hq
  simp only [chartCoeff] at h ⊢
  rw [← hP _ hz.1]
  exact h.congr fun a => by rw [hPn _ _ hz.1]

/-- In the three charts a family is, beyond its corner size, the path of the vertex there. -/
theorem eq_path_of_mem_ends
    {P₁ P₂ P₃ : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
    {F : Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hF : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric P₁ P₂ P₃ T F)
    {z : ℝ × ℝ} (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    (z.2 < -T → z.2 < 0 → F (discChart 1 (z.1 + z.2 * I)) = P₁ z.1) ∧
      (z.2 < -T → z.2 < 0 → F (discChart (-I) (z.1 + z.2 * I)) = P₂ z.1) ∧
      (T < z.2 → 0 < z.2 → F (discChart 1 (z.1 + z.2 * I)) = P₃ z.1) := by
  have hw := re_coord_mem hz
  have hrot : I * discChart (-I) (z.1 + z.2 * I) = stripMap (z.1 + z.2 * I) := by
    rw [discChart]; linear_combination -stripMap ((z.1 : ℂ) + z.2 * I) * I_mul_I
  have hsc : stripCoordinate (discChart 1 (z.1 + z.2 * I)) = z.1 := by
    simpa using stripCoordinate_inv_mul_discChart (r := 1) norm_one hw
  have hne : z.2 ≠ 0 → discChart 1 (z.1 + z.2 * I) ∈ puncturedTriangle := fun h0 => by
    refine ⟨mem_closedBall_zero_iff.2 (norm_discChart_le norm_one hw), ?_⟩
    rw [discChart, one_mul]
    exact stripMap_notMem_vertices hw fun h => h0 (by simpa using congrArg Complex.im h)
  refine ⟨fun h h0 => ?_, fun h h0 => ?_, fun h h0 => ?_⟩
  · rw [hF.2.2.1 _ (hne h0.ne) (by
      rw [discChart, one_mul]; exact stripMap_mem_incomingEnd hw (by rw [im_coord]; exact h)), hsc]
  · rw [hF.2.2.2.1 _ ⟨mem_closedBall_zero_iff.2 (norm_discChart_le (by simp) hw),
        discChart_notMem_vertices hw (by rw [im_coord]; exact h0)⟩ (by
      rw [hrot]; exact stripMap_mem_incomingEnd hw (by rw [im_coord]; exact h)), hrot]
    exact congrArg P₂ (by simpa [discChart] using hsc)
  · rw [hF.2.2.2.2 _ (hne h0.ne') (by
      rw [discChart, one_mul]; exact stripMap_mem_outgoingEnd hw (by rw [im_coord]; exact h)), hsc]

variable {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
  {ψ : ℕ → TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) x.1 y.1 v.1}
  {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  (G : ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
    fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)

include Δ in
/-- A path of the data is one of almost complex structures with tamed corners at every generator
of the pair, and its coefficients are continuous. -/
theorem path_facts {P : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (hP : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric P)
    {a b : Fin N} (hab : a ≠ b) :
    (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ (p : SymmetricProductSpace D.Surface D.d)
        (w : TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p), P z.1 p (P z.1 p w) = -w) ∧
      (∀ (p : SymmetricProductSpace D.Surface D.d), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
        ∀ y ∈ (chartAt (Fin D.d → ℂ) p).target,
          Tendsto (fun q : ℕ × (Fin D.d → ℂ) =>
              chartCoeff (chartAt (Fin D.d → ℂ) p) (fun z => P z.1) (z, q.2))
            (atTop ×ˢ 𝓝 y)
            (𝓝 (chartCoeff (chartAt (Fin D.d → ℂ) p) (fun z => P z.1) (z, y)))) ∧
      ∀ p ∈ torus (range ∘ D.curve b) ∩ torus (range ∘ D.curve a),
        IsTamedCorner (E := Fin D.d → ℂ) (torus (range ∘ D.curve b)) (torus (range ∘ D.curve a))
          (fun (_ : Unit) (z : ℝ × ℝ) => P z.1) p := by
  refine ⟨fun z hz => hP.1.1 z.1 hz.1, fun p z hz y hy => ?_, fun p hp => ?_⟩
  · have h := continuousOn_chartCoeff_pathFamily (P := fun _ : Unit => P) continuous_const
      (fun _ => hP.1) (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Fin D.d → ℂ)) p) z.2
    refine (h ((), (z.1, y)) ⟨mem_univ _, hz.1, hy⟩).tendsto.comp
      (f := fun q : ℕ × (Fin D.d → ℂ) => (((), (z.1, q.2)) : Unit × (ℝ × (Fin D.d → ℂ)))) ?_
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds tendsto_snd), ?_⟩
    exact (tendsto_snd.eventually ((chartAt (Fin D.d → ℂ) p).open_target.eventually_mem hy)).mono
      fun q hq => ⟨mem_univ _, hz.1, hq⟩
  · exact (Δ.pairData a b hab).isTamedCorner (J := fun _ : Unit => P) continuous_const
      (fun _ => hP) ⟨p, hp.2, hp.1⟩

include hij hjl hil hfam hfam' hJ in
/-- **The three charts are bounded without energy in small discs.**  Triangles of bounded energy,
holomorphic for converging families, have three bounded charts as soon as none of the charts has
energy in small discs, whatever their classes. -/
theorem exists_isBoundedChart_of_small
    (hab : ∀ n, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (Jab n))
    (hbc : ∀ n, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (Jbc n))
    (hac : ∀ n, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (Jac n))
    (hab' : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab')
    (hbc' : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc')
    (hac' : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac')
    (hu : ∀ n, u n ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (J n) (ψ n))
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e)
    {A : ℝ≥0} (hA : ∀ n, energy G (ball 0 1) (diskExtension (u n)) ≤ A)
    (hs₁ : ∀ η > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ n,
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ s ≤ ρ, closedBall z δ ⊆ lowerDomain →
        ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s,
          ENNReal.ofReal (‖fderiv ℝ (e ∘ cornerForm 1 (diskExtension (u n))) w‖ ^ 2) ≤
            ENNReal.ofReal η)
    (hs₂ : ∀ η > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ n,
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ s ≤ ρ, closedBall z δ ⊆ cornerDomain →
        ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s,
          ENNReal.ofReal (‖fderiv ℝ (e ∘ cornerForm (-I) (diskExtension (u n))) w‖ ^ 2) ≤
            ENNReal.ofReal η)
    (hs₃ : ∀ η > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ n,
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ s ≤ ρ, closedBall z δ ⊆ upperDomain →
        ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s,
          ENNReal.ofReal (‖fderiv ℝ (e ∘ cornerForm 1 (diskExtension (u n))) w‖ ^ 2) ≤
            ENNReal.ofReal η) :
    ∃ T' A' : ℝ,
      IsBoundedChart (torus (range ∘ D.curve j)) (torus (range ∘ D.curve i)) e 1 (-1) lowerDomain
          T' A' J J' Jab' u ∧
        IsBoundedChart (torus (range ∘ D.curve l)) (torus (range ∘ D.curve j)) e circleNegI (-1)
          cornerDomain T' A' J J' Jbc' u ∧
        IsBoundedChart (torus (range ∘ D.curve l)) (torus (range ∘ D.curve i)) e 1 1 upperDomain
          T' A' J J' Jac' u := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨C, hC⟩ := exists_forall_dirichletIntegral_cornerForm_le G (he i j hij).contMDiff
  have hen : ∀ (r : Circle) n,
      dirichletIntegral (e ∘ cornerForm (r : ℂ) (diskExtension (u n))) univ ≤
        ENNReal.ofReal ((C * A : ℝ≥0) : ℝ) := fun r n => by
    obtain ⟨-, -, hsm, -⟩ := hu n
    rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_mul]
    exact (hC r (u n) hsm).trans (by gcongr; exact hA n)
  have hsol : ∀ n, _ := fun n => Δ.isStripSolution_triangle (hfam n) (hu n)
    (Δ.triangle_regularity hij hjl hil (hab n) (hbc n) (hac n) (hfam n) (hu n)).1
  -- the families as one compact family
  have hcpt := isCompact_iff_compactSpace.1 hJ.isCompact_insert_range
  set K : ↥(insert J' (range J)) → Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) :=
    Subtype.val
  set m : ℕ → ↥(insert J' (range J)) := fun n => ⟨J n, mem_insert_of_mem _ (mem_range_self n)⟩
  have hpaths : ∀ o, ∃ P₁ P₂ P₃, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j)
      (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric P₁ P₂ P₃ T (K o) := by
    rintro ⟨F, rfl | ⟨n, rfl⟩⟩
    exacts [⟨_, _, _, hfam'⟩, ⟨_, _, _, hfam n⟩]
  choose P₁ P₂ P₃ hK using hpaths
  have hF₁ := (Δ.isLocalStructureFamily_lower continuous_subtype_val hK j i).comp m
  have hF₂ := (Δ.isLocalStructureFamily_corner continuous_subtype_val hK l j).comp m
  have hF₃ := (Δ.isLocalStructureFamily_upper continuous_subtype_val hK l i).comp m
  set T' : ℝ := |T| + 2
  have hT' : T < T' ∧ 2 ≤ T' := ⟨by linarith [le_abs_self T], by linarith [abs_nonneg T]⟩
  have hball : ∀ {z w : ℝ × ℝ}, w ∈ closedBall z 1 → |w.2 - z.2| ≤ 1 := fun hw => by
    rw [mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq] at hw
    exact hw.2
  have hsc : ∀ {r : ℂ} (hr : ‖r‖ = 1) {z : ℝ × ℝ}, z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) →
      stripCoordinate (r⁻¹ * discChart r (z.1 + z.2 * I)) = z.1 := fun hr z hz => by
    rw [stripCoordinate_inv_mul_discChart hr (re_coord_mem hz), re_coord]
  have hav₁ := fun p (hp : p ∈ lowerDomain ∩ Icc (0 : ℝ) 1 ×ˢ univ) =>
    show discChart 1 (p.1 + p.2 * I) ∉ triangleVertices from by
      rw [discChart, one_mul]
      refine stripMap_notMem_vertices (re_coord_mem hp.2) fun h => ?_
      rcases hp.1 with h' | h'
      · exact absurd (congrArg Complex.re h) (by simpa using h'.ne')
      · exact absurd (congrArg Complex.im h) (by simpa using h'.ne)
  have hav₃ := fun p (hp : p ∈ upperDomain ∩ Icc (0 : ℝ) 1 ×ˢ univ) =>
    show discChart 1 (p.1 + p.2 * I) ∉ triangleVertices from by
      rw [discChart, one_mul]
      refine stripMap_notMem_vertices (re_coord_mem hp.2) fun h => ?_
      rcases hp.1 with h' | h'
      · exact absurd (congrArg Complex.re h) (by simpa using h'.ne')
      · exact absurd (congrArg Complex.im h) (by simpa using h'.ne')
  have hav₂ : ∀ p ∈ cornerDomain ∩ Icc (0 : ℝ) 1 ×ˢ univ,
      discChart (-I) (p.1 + p.2 * I) ∉ triangleVertices := fun p hp =>
    discChart_notMem_vertices (re_coord_mem hp.2) (by rw [im_coord]; exact hp.1)
  have hpt : ∀ {r : ℂ} (hr : ‖r‖ = 1) {D' : Set (ℝ × ℝ)},
      (∀ p ∈ D' ∩ Icc (0 : ℝ) 1 ×ˢ univ, discChart r (p.1 + p.2 * I) ∉ triangleVertices) →
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), z ∈ D' →
        discChart r (z.1 + z.2 * I) ∈ puncturedTriangle := fun hr _ hav z hz hzD =>
    ⟨mem_closedBall_zero_iff.2 (norm_discChart_le hr (re_coord_mem hz)), hav z ⟨hzD, hz⟩⟩
  obtain ⟨hsq₁, hc₁, hk₁⟩ := Δ.path_facts hab' hij
  obtain ⟨hsq₂, hc₂, hk₂⟩ := Δ.path_facts hbc' hjl
  obtain ⟨hsq₃, hc₃, hk₃⟩ := Δ.path_facts hac' hil
  have hw₁ : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), T' ≤ -1 * z.2 →
      closedBall z 1 ⊆ lowerDomain := fun z _ h w hw =>
    Or.inr (by linarith [(abs_le.1 (hball hw)).2])
  have hw₂ : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), T' ≤ -1 * z.2 →
      closedBall z 1 ⊆ cornerDomain := fun z _ h w hw =>
    show w.2 < 0 by linarith [(abs_le.1 (hball hw)).2]
  have hw₃ : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), T' ≤ 1 * z.2 →
      closedBall z 1 ⊆ upperDomain := fun z _ h w hw =>
    Or.inr (by linarith [(abs_le.1 (hball hw)).1])
  have hmem : ∀ z : ℝ × ℝ, z ∈ closedBall z 1 := fun z => mem_closedBall_self zero_le_one
  have hI : ‖(-I : ℂ)‖ = 1 := by simp
  have hp₁ := fun {F Q Q₂ Q₃} (hF : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j)
      (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric Q Q₂ Q₃ T F) z hz
      (h : T' ≤ -1 * z.2) => (Δ.eq_path_of_mem_ends hF (z := z) hz).1
      (show z.2 < -T by linarith) (show z.2 < 0 by linarith)
  have hp₂ := fun {F Q₁ Q Q₃} (hF : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j)
      (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric Q₁ Q Q₃ T F) z hz
      (h : T' ≤ -1 * z.2) => (Δ.eq_path_of_mem_ends hF (z := z) hz).2.1
      (show z.2 < -T by linarith) (show z.2 < 0 by linarith)
  have hp₃ := fun {F Q₁ Q₂ Q} (hF : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j)
      (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric Q₁ Q₂ Q T F) z hz
      (h : T' ≤ 1 * z.2) => (Δ.eq_path_of_mem_ends hF (z := z) hz).2.2
      (show T < z.2 by linarith) (show 0 < z.2 by linarith)
  have hline : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, ((s, t) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) :=
    fun s hs t => ⟨hs, mem_univ _⟩
  have hneg : T' ≤ -1 * (-T') := by linarith
  have hpos : T' ≤ 1 * T' := by linarith
  have hconv₁ := Δ.tendsto_path_triangles hfam hfam' hJ (r := 1) (t := -T') (Pn := Jab) (P := Jab')
    (fun s hs => hpt norm_one hav₁ (s, -T') (hline s hs (-T'))
      (hw₁ _ (hline s hs (-T')) hneg (hmem _)))
    (fun n s hs => hp₁ (hfam n) (s, -T') (hline s hs (-T')) hneg)
    (fun s hs => hp₁ hfam' (s, -T') (hline s hs (-T')) hneg)
  have hconv₂ := Δ.tendsto_path_triangles hfam hfam' hJ (r := -I) (t := -T') (Pn := Jbc) (P := Jbc')
    (fun s hs => hpt hI hav₂ (s, -T') (hline s hs (-T')) (hw₂ _ (hline s hs (-T')) hneg (hmem _)))
    (fun n s hs => hp₂ (hfam n) (s, -T') (hline s hs (-T')) hneg)
    (fun s hs => hp₂ hfam' (s, -T') (hline s hs (-T')) hneg)
  have hconv₃ := Δ.tendsto_path_triangles hfam hfam' hJ (r := 1) (t := T') (Pn := Jac) (P := Jac')
    (fun s hs => hpt norm_one hav₃ (s, T') (hline s hs T') (hw₃ _ (hline s hs T') hpos (hmem _)))
    (fun n s hs => hp₃ (hfam n) (s, T') (hline s hs T') hpos)
    (fun s hs => hp₃ hfam' (s, T') (hline s hs T') hpos)
  refine ⟨T', ((C * A : ℝ≥0) : ℝ), ?_, ?_, ?_⟩
  · exact ⟨he i j hij, Or.inr rfl, isOpen_lowerDomain, hav₁, hw₁, fun n => (hsol n).2.1, hF₁,
      hs₁, hen 1,
      fun p z hz hzD y hy => Δ.tendsto_chartCoeff_triangles hfam hfam' hJ p
        (hpt norm_one hav₁ z hz hzD) hy,
      ⟨Jab, fun n => hp₁ (hfam n), hconv₁⟩, hsq₁, hc₁, hk₁⟩
  · exact ⟨he j l hjl, Or.inr rfl, isOpen_cornerDomain, hav₂, hw₂, fun n => (hsol n).2.2, hF₂,
      hs₂, hen circleNegI,
      fun p z hz hzD y hy => Δ.tendsto_chartCoeff_triangles hfam hfam' hJ p
        (hpt hI hav₂ z hz hzD) hy,
      ⟨Jbc, fun n => hp₂ (hfam n), hconv₂⟩, hsq₂, hc₂, hk₂⟩
  · exact ⟨he i l hil, Or.inl rfl, isOpen_upperDomain, hav₃, hw₃, fun n => (hsol n).1, hF₃,
      hs₃, hen 1,
      fun p z hz hzD y hy => Δ.tendsto_chartCoeff_triangles hfam hfam' hJ p
        (hpt norm_one hav₃ z hz hzD) hy,
      ⟨Jac, fun n => hp₃ (hfam n), hconv₃⟩, hsq₃, hc₃, hk₃⟩


include hij hjl hil hfam hfam' hJ in
/-- **The three charts of a sequence of triangles are bounded.**  The paths at the vertices may
vary along the sequence. -/
theorem exists_isBoundedChart_triangles
    (hab : ∀ n, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (Jab n))
    (hbc : ∀ n, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (Jbc n))
    (hac : ∀ n, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (Jac n))
    (hab' : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab')
    (hbc' : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc')
    (hac' : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac')
    (hu : ∀ n, u n ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (J n) (ψ n))
    (hfree : ∀ n, IsWFreeTriangle D.w (ψ n))
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e)
    {A : ℝ≥0} (hA : ∀ n, energy G (ball 0 1) (diskExtension (u n)) ≤ A) :
    ∃ T' A' : ℝ,
      IsBoundedChart (torus (range ∘ D.curve j)) (torus (range ∘ D.curve i)) e 1 (-1) lowerDomain
          T' A' J J' Jab' u ∧
        IsBoundedChart (torus (range ∘ D.curve l)) (torus (range ∘ D.curve j)) e circleNegI (-1)
          cornerDomain T' A' J J' Jbc' u ∧
        IsBoundedChart (torus (range ∘ D.curve l)) (torus (range ∘ D.curve i)) e 1 1 upperDomain
          T' A' J J' Jac' u := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have hsol : ∀ n, _ := fun n => Δ.isStripSolution_triangle (hfam n) (hu n)
    (Δ.triangle_regularity hij hjl hil (hab n) (hbc n) (hac n) (hfam n) (hu n)).1
  -- the families as one compact family
  have hcpt := isCompact_iff_compactSpace.1 hJ.isCompact_insert_range
  set K : ↥(insert J' (range J)) → Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) :=
    Subtype.val
  set m : ℕ → ↥(insert J' (range J)) := fun n => ⟨J n, mem_insert_of_mem _ (mem_range_self n)⟩
  have hpaths : ∀ o, ∃ P₁ P₂ P₃, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j)
      (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric P₁ P₂ P₃ T (K o) := by
    rintro ⟨F, rfl | ⟨n, rfl⟩⟩
    exacts [⟨_, _, _, hfam'⟩, ⟨_, _, _, hfam n⟩]
  choose P₁ P₂ P₃ hK using hpaths
  have hsmall : ∀ {a b : Fin N}, a ≠ b → ∀ {r : ℂ}, ‖r‖ = 1 → ∀ {U : Set (ℝ × ℝ)},
      IsPreconnected (U ∩ Ioo (0 : ℝ) 1 ×ˢ univ) → (∃ q ∈ U, q.1 = 0 ∨ q.1 = 1) →
      (∀ n, IsStripSolution (torus (range ∘ D.curve b)) (torus (range ∘ D.curve a))
        (fun p => J n (discChart r (p.1 + p.2 * I))) U (cornerForm r (diskExtension (u n)))) →
      ∀ η > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ n,
        ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ s ≤ ρ, closedBall z δ ⊆ U →
          ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s,
            ENNReal.ofReal (‖fderiv ℝ (e ∘ cornerForm r (diskExtension (u n))) w‖ ^ 2) ≤
              ENNReal.ofReal η := fun hne _ hr _ hUc hedge hs η hη δ hδ => by
    obtain ⟨ρ, hρ, h⟩ := Δ.exists_small_energy_triangle continuous_subtype_val hK
      (he i j hij).contMDiff hne hr hUc hedge hδ hη
    exact ⟨ρ, hρ, fun n => h (m n) x y v (ψ n) (hfree n) (u n) (hu n) (hs n)⟩
  obtain ⟨hedge₃, hedge₁, hedge₂⟩ := exists_edge_mem_domains
  exact Δ.exists_isBoundedChart_of_small hij hjl hil hfam hfam' hJ G hab hbc hac hab' hbc' hac'
    hu he hA
    (hsmall hij norm_one isPreconnected_lowerDomain_inter hedge₁ fun n => (hsol n).2.1)
    (hsmall hjl (by simp) isPreconnected_cornerDomain_inter hedge₂ fun n => (hsol n).2.2)
    (hsmall hil norm_one isPreconnected_upperDomain_inter hedge₃ fun n => (hsol n).1)

end MultiAnalyticData

end FloerAnalysis
