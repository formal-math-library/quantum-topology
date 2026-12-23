/-
Charts of the symmetric product in which two crossing tori are linear subspaces.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.TorusFraming

/-!
# Flat charts

Near every point there is a smooth chart in which each of two tori of crossing families of
circles is empty or a real linear subspace.  Near a common point one adds the two parametrisations
by angles: as the tori are transverse this gives coordinates, and in them the tori are `ℝ^d` and
`i ℝ^d`.

## Main definitions

* `FloerAnalysis.Orientation.IsFlatIn`: a set is empty or linear in a chart.
* `FloerAnalysis.Orientation.HasFlatCharts`: every point has a chart in which two sets are flat.

## Main results

* `FloerAnalysis.Orientation.mem_maximalAtlas_trans`: a chart followed by a diffeomorphism.
* `FloerAnalysis.Orientation.hasFlatCharts_tori`: crossing tori have flat charts.
* `FloerAnalysis.Orientation.hasFlatCharts_of_analyticDiagram`: so do those of a diagram.
-/

open Set Filter Function HeegaardFloer HeegaardFloer.ClassMaslov HeegaardFloer.CurveFamily
open FloerAnalysis.IndexBridge
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ}

section Defs

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- In the chart the set is empty or a real linear subspace. -/
def IsFlatIn (T : Set X) (χ : OpenPartialHomeomorph X (Fin d → ℂ)) : Prop :=
  Disjoint T χ.source ∨ ∃ L : Submodule ℝ (Fin d → ℂ), ∀ z ∈ χ.source, z ∈ T ↔ χ z ∈ L

/-- Every point has a smooth chart in which both sets are flat; at a common point it is centred at
the origin and has a convex image. -/
def HasFlatCharts (Tα Tβ : Set X) : Prop :=
  ∀ x : X, ∃ χ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d → ℂ) ∞ X, x ∈ χ.source ∧
    IsFlatIn Tα χ ∧ IsFlatIn Tβ χ ∧ (x ∈ Tα ∩ Tβ → χ x = 0 ∧ Convex ℝ χ.target)

/-- A chart of the maximal atlas followed by a diffeomorphism between open sets is one. -/
theorem mem_maximalAtlas_trans [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    {c : OpenPartialHomeomorph X (Fin d → ℂ)}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d → ℂ) ∞ X)
    {e : OpenPartialHomeomorph (Fin d → ℂ) (Fin d → ℂ)}
    (he : ContDiffOn ℝ ∞ e e.source) (he' : ContDiffOn ℝ ∞ e.symm e.target) :
    c ≫ₕ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d → ℂ) ∞ X := by
  have hmem : e ∈ contDiffGroupoid ∞ 𝓘(ℝ, Fin d → ℂ) := by
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Function.comp_id, Function.id_comp, Set.preimage_id, Set.range_id, Set.inter_univ]
    exact ⟨he, he'⟩
  rw [IsManifold.mem_maximalAtlas_iff, mem_maximalAtlas_iff]
  intro e' he''
  have h := (mem_maximalAtlas_iff.1 hc) e' he''
  refine ⟨?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc]
    exact (contDiffGroupoid ∞ 𝓘(ℝ, Fin d → ℂ)).trans
      ((contDiffGroupoid ∞ 𝓘(ℝ, Fin d → ℂ)).symm hmem) h.1
  · rw [← OpenPartialHomeomorph.trans_assoc]
    exact (contDiffGroupoid ∞ 𝓘(ℝ, Fin d → ℂ)).trans h.2 hmem

omit [ChartedSpace (Fin d → ℂ) X] in
/-- A chart whose inverse is a map `Φ` followed by the inverse of a chart `c` flattens a set that
near the point is parametrised by `P`, when `P` read in `c` is `Φ` on a linear subspace. -/
theorem exists_flatNhds {x : X} {c χ : OpenPartialHomeomorph X (Fin d → ℂ)} {T : Set X}
    {Φ : (Fin d → ℂ) → Fin d → ℂ} (hsrc : x ∈ χ.source) (hx : χ x = 0)
    (hχ : ∀ w ∈ χ.target, χ.symm w = c.symm (Φ w))
    {P : (Fin d → ℝ) → X} (hP : ∀ ψ, P ψ ∈ T) (hPc : ∀ᶠ ψ in 𝓝 0, P ψ ∈ c.source)
    (hnear : ∀ N ∈ 𝓝 (0 : Fin d → ℝ), ∀ᶠ z in 𝓝[T] x, ∃ ψ ∈ N, P ψ = z)
    {j : (Fin d → ℝ) →L[ℝ] (Fin d → ℂ)} {π : (Fin d → ℂ) →L[ℝ] (Fin d → ℝ)}
    (hπ : ∀ ψ, π (j ψ) = ψ) (hΦ : ∀ ψ, Φ (j ψ) = c (P ψ)) :
    ∃ O ∈ 𝓝 x, ∀ z ∈ χ.source ∩ O, z ∈ T ↔ χ z ∈ LinearMap.range (j : (Fin d → ℝ) →ₗ[ℝ] _) := by
  have h0t : (0 : Fin d → ℂ) ∈ χ.target := hx ▸ χ.map_source hsrc
  have hN : {ψ | P ψ ∈ c.source ∧ j ψ ∈ χ.target} ∈ 𝓝 (0 : Fin d → ℝ) :=
    hPc.and (j.continuous.continuousAt.preimage_mem_nhds
      (χ.open_target.mem_nhds (by rwa [map_zero])))
  obtain ⟨O₁, hO₁, hxO₁, hO₁T⟩ := mem_nhdsWithin.1 (hnear _ hN)
  have hO₂ : {z | π (χ z) ∈ {ψ | P ψ ∈ c.source ∧ j ψ ∈ χ.target}} ∈ 𝓝 x :=
    (π.continuous.continuousAt.comp (χ.continuousAt hsrc)).preimage_mem_nhds (by
      rwa [comp_apply, hx, map_zero])
  refine ⟨O₁ ∩ _, inter_mem (hO₁.mem_nhds hxO₁) hO₂, fun z hz => ⟨fun hzT => ?_, ?_⟩⟩
  · obtain ⟨ψ, ⟨hψc, hψt⟩, rfl⟩ := hO₁T ⟨hz.2.1, hzT⟩
    have h : χ.symm (j ψ) = P ψ := by rw [hχ _ hψt, hΦ, c.left_inv hψc]
    exact ⟨ψ, by rw [← h, χ.right_inv hψt]; rfl⟩
  · rintro ⟨ψ, hψ⟩
    have hψ' : π (χ z) = ψ := by rw [← hψ]; exact hπ ψ
    obtain ⟨hψc, hψt⟩ : P ψ ∈ c.source ∧ j ψ ∈ χ.target := hψ' ▸ hz.2.2
    have h : χ.symm (j ψ) = P ψ := by rw [hχ _ hψt, hΦ, c.left_inv hψc]
    rw [← χ.left_inv hz.1, ← hψ]
    exact h ▸ hP ψ

end Defs

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]

/-- Angles near given ones parametrise a neighbourhood in the torus. -/
theorem eventually_exists_angles {c : Fin d → Circle → S} (hc : IsCurveFamily c) (φ : Fin d → ℝ)
    {N : Set (Fin d → ℝ)} (hN : N ∈ 𝓝 (0 : Fin d → ℝ)) :
    ∀ᶠ z in 𝓝[torus (range ∘ c)] torusPoint c φ, ∃ ψ ∈ N, torusPoint c (φ + ψ) = z := by
  have hrange : (range fun σ : Fin d → Circle => SymmetricProductSpace.mk fun k => c k (σ k)) =
      torus (range ∘ c) := Subset.antisymm
    (range_subset_iff.2 fun σ => ⟨_, fun k => ⟨σ k, rfl⟩, rfl⟩)
    fun z hz => exists_param_of_mem_torus hz
  have hopen : IsOpenMap fun (ψ : Fin d → ℝ) k => Circle.exp ((φ + ψ) k) :=
    (IsOpenMap.piMap (fun _ => isLocalHomeomorph_circleExp.isOpenMap)
      (Eventually.of_forall fun _ => Circle.exp_surjective)).comp
      (Homeomorph.addLeft φ).isOpenMap
  have himg := image_mem_map (m := fun σ : Fin d → Circle => SymmetricProductSpace.mk fun k =>
    c k (σ k)) (hopen.image_mem_nhds hN)
  rw [(isClosedEmbedding_torusParam hc).isInducing.map_nhds_eq, hrange] at himg
  simp only [add_zero] at himg
  filter_upwards [himg] with z hz
  obtain ⟨σ, ⟨ψ, hψ, rfl⟩, rfl⟩ := hz
  exact ⟨ψ, hψ, rfl⟩

section Charts

variable {a b : Fin d → Circle → S}

/-- The real part, componentwise. -/
def rePart : (Fin d → ℂ) →L[ℝ] (Fin d → ℝ) :=
  ContinuousLinearMap.pi fun k => Complex.reCLM.comp (ContinuousLinearMap.proj k)

/-- The imaginary part, componentwise. -/
def imPart : (Fin d → ℂ) →L[ℝ] (Fin d → ℝ) :=
  ContinuousLinearMap.pi fun k => Complex.imCLM.comp (ContinuousLinearMap.proj k)

/-- Real vectors. -/
def ofRealPi : (Fin d → ℝ) →L[ℝ] (Fin d → ℂ) :=
  ContinuousLinearMap.pi fun k => Complex.ofRealCLM.comp (ContinuousLinearMap.proj k)

theorem rePart_ofRealPi (ψ : Fin d → ℝ) : rePart (ofRealPi ψ) = ψ := by
  funext k
  simp [rePart, ofRealPi]

theorem imPart_ofRealPi (ψ : Fin d → ℝ) : imPart (ofRealPi ψ) = 0 := by
  funext k
  simp [imPart, ofRealPi]

theorem rePart_I_smul_ofRealPi (ψ : Fin d → ℝ) : rePart (Complex.I • ofRealPi ψ) = 0 := by
  funext k
  simp [rePart, ofRealPi]

theorem imPart_I_smul_ofRealPi (ψ : Fin d → ℝ) : imPart (Complex.I • ofRealPi ψ) = ψ := by
  funext k
  simp [imPart, ofRealPi]

/-- Coordinates from the sum of a parametrisation in real directions and a map in imaginary ones:
a chart centred at the point whose inverse is that sum read in the chart at the point. -/
theorem exists_sumChart {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] (x : X) {Φ : (Fin d → ℂ) → Fin d → ℂ}
    {U : Set (Fin d → ℂ)} (hU : IsOpen U) (h0 : (0 : Fin d → ℂ) ∈ U)
    (hΦ0 : Φ 0 = chartAt (Fin d → ℂ) x x) (hΦ : ContDiffOn ℝ ∞ Φ U)
    (hinj : Function.Injective (fderiv ℝ Φ 0)) :
    ∃ χ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d → ℂ) ∞ X, x ∈ χ.source ∧ χ x = 0 ∧
      ∀ w ∈ χ.target, χ.symm w = (chartAt (Fin d → ℂ) x).symm (Φ w) := by
  obtain ⟨H, hH0, -, hHΦ, hHs, hHs'⟩ := TorusChart.exists_localDiffeo hU h0 hΦ hinj
  refine ⟨chartAt (Fin d → ℂ) x ≫ₕ H.symm,
    mem_maximalAtlas_trans (IsManifold.chart_mem_maximalAtlas x) hHs' (by simpa using hHs),
    ⟨mem_chart_source _ x, ?_⟩, ?_, fun w _ => ?_⟩
  · show chartAt (Fin d → ℂ) x x ∈ H.target
    rw [← hΦ0, ← hHΦ]
    exact H.map_source hH0
  · show H.symm (chartAt (Fin d → ℂ) x x) = 0
    rw [← hΦ0, ← hHΦ, H.left_inv hH0]
  · show (chartAt (Fin d → ℂ) x).symm (H w) = _
    rw [hHΦ]

/-- Shrinking a centred chart to a round image. -/
theorem exists_ballChart {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {χ : OpenPartialHomeomorph X (Fin d → ℂ)}
    (hχ : χ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d → ℂ) ∞ X) {x : X} (hx : x ∈ χ.source)
    (hx0 : χ x = 0) {O : Set X} (hO : O ∈ 𝓝 x) :
    ∃ χ' ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d → ℂ) ∞ X, x ∈ χ'.source ∧
      χ'.source ⊆ χ.source ∩ O ∧ (∀ z, χ' z = χ z) ∧ χ' x = 0 ∧ Convex ℝ χ'.target := by
  have himg : χ '' (χ.source ∩ O) ∈ 𝓝 (χ x) := χ.image_mem_nhds hx
    (inter_mem (χ.open_source.mem_nhds hx) hO)
  rw [hx0] at himg
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 himg
  refine ⟨χ ≫ₕ OpenPartialHomeomorph.ofSet (Metric.ball (0 : Fin d → ℂ) ε) Metric.isOpen_ball,
    mem_maximalAtlas_trans hχ contDiffOn_id (by simpa using contDiffOn_id), ?_,
    fun z hz => ?_, fun z => rfl, hx0, ?_⟩
  · exact ⟨hx, by simpa [hx0] using (Metric.mem_ball_self hε : (0 : Fin d → ℂ) ∈ Metric.ball 0 ε)⟩
  · obtain ⟨hzs, hzb⟩ := hz
    obtain ⟨z', hz', he⟩ := hball hzb
    exact χ.injOn hz'.1 hzs he ▸ hz'
  · have : (χ ≫ₕ OpenPartialHomeomorph.ofSet (Metric.ball (0 : Fin d → ℂ) ε)
        Metric.isOpen_ball).target = Metric.ball 0 ε := by
      rw [OpenPartialHomeomorph.trans_target]
      refine inter_eq_left.2 fun w hw => ?_
      obtain ⟨z, hz, rfl⟩ := hball hw
      exact χ.map_source hz.1
    rw [this]
    exact convex_ball 0 ε

variable (ha : IsCurveFamily a)
  (has : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))

include ha has in
/-- The parametrisation by angles, moved to the origin and read in the chart at a point, is smooth
near the origin. -/
theorem exists_smooth_param (φ : Fin d → ℝ) (L : (Fin d → ℂ) →L[ℝ] (Fin d → ℝ)) :
    ∃ U : Set (Fin d → ℂ), IsOpen U ∧ (0 : Fin d → ℂ) ∈ U ∧
      ContDiffOn ℝ ∞ (fun w => chartAt (Fin d → ℂ) (torusPoint a φ) (torusPoint a (φ + L w))) U ∧
      ∀ w ∈ U, torusPoint a (φ + L w) ∈ (chartAt (Fin d → ℂ) (torusPoint a φ)).source := by
  have hcont : Continuous fun w => torusPoint a (φ + L w) :=
    (continuous_torusPoint ha).comp (continuous_const.add L.continuous)
  refine ⟨_, (chartAt (Fin d → ℂ) (torusPoint a φ)).open_source.preimage hcont, ?_,
    (contDiffOn_chartAt_torusPoint ha has _).comp
      (contDiff_const.add L.contDiff).contDiffOn fun w hw => hw, fun w hw => hw⟩
  show torusPoint a (φ + L 0) ∈ (chartAt (Fin d → ℂ) (torusPoint a φ)).source
  rw [map_zero, add_zero]
  exact mem_chart_source _ _

include ha has in
/-- A point of the first torus that is not in the closed set `B` has a chart flat in both. -/
theorem exists_flatChart_of_notMem {B : Set (SymmetricProductSpace S d)} (hB : IsClosed B)
    {x : SymmetricProductSpace S d} (hx : x ∈ torus (range ∘ a)) (hxB : x ∉ B) :
    ∃ χ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S d), x ∈ χ.source ∧
      IsFlatIn (torus (range ∘ a)) χ ∧ IsFlatIn B χ := by
  obtain ⟨σ, rfl⟩ := exists_param_of_mem_torus hx
  choose φ hφ using fun k => Circle.exp_surjective (σ k)
  obtain rfl : (fun k => Circle.exp (φ k)) = σ := funext hφ
  change torusPoint a φ ∉ B at hxB
  obtain ⟨A, hA, hAv⟩ := exists_hasFDerivAt_torusPoint ha φ
  obtain ⟨U, hU, hU0, hUs, hUc⟩ := exists_smooth_param ha has φ rePart
  set G : (Fin d → ℝ) → Fin d → ℂ :=
    fun ψ => chartAt (Fin d → ℂ) (torusPoint a φ) (torusPoint a ψ) with hG
  set Φ : (Fin d → ℂ) → Fin d → ℂ :=
    fun w => G (φ + rePart w) + (Complex.I • A.comp imPart : _ →L[ℝ] Fin d → ℂ) w with hΦ
  have hd : HasFDerivAt Φ (A.comp rePart + Complex.I • A.comp imPart) 0 := by
    have h := (show HasFDerivAt G A (φ + rePart 0) by simpa using hA).comp (0 : Fin d → ℂ)
      (rePart.hasFDerivAt.const_add φ)
    exact h.add (Complex.I • A.comp imPart).hasFDerivAt
  have hinj : Function.Injective (fderiv ℝ Φ 0) := by
    rw [hd.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    simp only [add_apply, ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
      hAv] at hv
    have key : torusVector SymmetricProductSpace.mk a (fun k => Circle.exp (φ k)) v = 0 := by
      rw [← hv, add_comm, ← torusVector_add_smul]
      congr 1
      funext k
      simp only [rePart, imPart, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, Complex.reCLM_apply, Complex.imCLM_apply]
      conv_lhs => rw [← Complex.re_add_im (v k)]
      ring
    exact torusVector_injective (fun p hp => SymmetricProductSpace.bijective_mfderiv_mk hp) ha _
      (key.trans (by simp [torusVector, ← Pi.zero_def]))
  obtain ⟨χ₁, hχ₁, hx₁, h0, hχs⟩ := exists_sumChart (torusPoint a φ) hU hU0
    (Φ := Φ) (by simp [hΦ, hG]) (hUs.add (Complex.I • A.comp imPart).contDiff.contDiffOn) hinj
  obtain ⟨O, hO, hOT⟩ := exists_flatNhds hx₁ h0 hχs (T := torus (range ∘ a))
    (P := fun ψ => torusPoint a (φ + ψ)) (fun ψ => ⟨_, fun k => ⟨_, rfl⟩, rfl⟩)
    (((continuous_torusPoint ha).comp (continuous_const.add continuous_id)).continuousAt
      |>.preimage_mem_nhds ((chartAt (Fin d → ℂ) (torusPoint a φ)).open_source.mem_nhds
        (by simp)))
    (fun N hN => eventually_exists_angles ha φ hN) (j := ofRealPi) (π := rePart) rePart_ofRealPi
    fun ψ => by simp [hΦ, hG, rePart_ofRealPi, imPart_ofRealPi]
  obtain ⟨χ, hχ, hxχ, hsub, heq, -, -⟩ := exists_ballChart hχ₁ hx₁ h0
    (inter_mem hO (hB.isOpen_compl.mem_nhds hxB))
  exact ⟨χ, hχ, hxχ, Or.inr ⟨_, fun z hz => heq z ▸ hOT z ⟨(hsub hz).1, (hsub hz).2.1⟩⟩,
    Or.inl (disjoint_right.2 fun z hz => (hsub hz).2.2)⟩

end Charts

variable {a b : Fin d → Circle → S}

/-- **Flat charts.** The tori of two crossing families of smooth circles have flat charts. -/
theorem hasFlatCharts_tori (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    (has : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
    (hbs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b k (Circle.exp θ)) :
    HasFlatCharts (d := d) (torus (range ∘ a)) (torus (range ∘ b)) := by
  have hclosed : ∀ {c : Fin d → Circle → S}, IsCurveFamily c → IsClosed (torus (range ∘ c)) :=
    fun {c} hc => by
    rw [show torus (range ∘ c) = range fun σ : Fin d → Circle =>
        SymmetricProductSpace.mk fun k => c k (σ k) from
      Subset.antisymm (fun z hz => exists_param_of_mem_torus hz)
        (range_subset_iff.2 fun σ => ⟨_, fun k => ⟨σ k, rfl⟩, rfl⟩)]
    exact (isClosedEmbedding_torusParam hc).isClosed_range
  intro x
  by_cases hxa : x ∈ torus (range ∘ a)
  swap
  · by_cases hxb : x ∈ torus (range ∘ b)
    · obtain ⟨χ, hχ, hx, hfb, hfa⟩ := exists_flatChart_of_notMem hb hbs (hclosed ha) hxb hxa
      exact ⟨χ, hχ, hx, hfa, hfb, fun h => absurd h.1 hxa⟩
    · set O := (torus (range ∘ a) ∪ torus (range ∘ b))ᶜ with hO
      have hOo : IsOpen O := ((hclosed ha).union (hclosed hb)).isOpen_compl
      set c := chartAt (Fin d → ℂ) x
      refine ⟨c ≫ₕ OpenPartialHomeomorph.ofSet (c '' (c.source ∩ O))
          (c.isOpen_image_of_subset_source (c.open_source.inter hOo) inter_subset_left),
        mem_maximalAtlas_trans (IsManifold.chart_mem_maximalAtlas x) contDiffOn_id
          (by simpa using contDiffOn_id),
        ⟨mem_chart_source _ x, x, ⟨mem_chart_source _ x, fun h => h.elim hxa hxb⟩, rfl⟩,
        Or.inl (disjoint_right.2 fun z hz => ?_), Or.inl (disjoint_right.2 fun z hz => ?_),
        fun h => absurd h.1 hxa⟩ <;>
      · obtain ⟨hzs, z', hz', he⟩ := hz
        obtain rfl : z' = z := c.injOn hz'.1 hzs he
        exact fun h => hz'.2 (by first | exact Or.inl h | exact Or.inr h)
  by_cases hxb : x ∈ torus (range ∘ b)
  swap
  · obtain ⟨χ, hχ, hx, hfa, hfb⟩ := exists_flatChart_of_notMem ha has (hclosed hb) hxa hxb
    exact ⟨χ, hχ, hx, hfa, hfb, fun h => absurd h.2 hxb⟩
  -- a common point
  obtain ⟨σa, hσa⟩ := exists_param_of_mem_torus hxa
  obtain ⟨σb, hσb⟩ := exists_param_of_mem_torus hxb
  choose φa hφa using fun k => Circle.exp_surjective (σa k)
  choose φb hφb using fun k => Circle.exp_surjective (σb k)
  have hea : torusPoint a φa = x := by simp only [torusPoint, hφa]; exact hσa
  have heb : torusPoint b φb = x := by simp only [torusPoint, hφb]; exact hσb
  obtain ⟨A, hA, hAv⟩ := exists_hasFDerivAt_torusPoint ha φa
  obtain ⟨B, hB, hBv⟩ := exists_hasFDerivAt_torusPoint hb φb
  obtain ⟨U, hU, hU0, hUs, hUc⟩ := exists_smooth_param ha has φa rePart
  obtain ⟨U', hU', hU0', hUs', hUc'⟩ := exists_smooth_param hb hbs φb imPart
  rw [hea] at hA hUs hUc
  rw [heb] at hB hUs' hUc'
  set c := chartAt (Fin d → ℂ) x with hc
  set Φ : (Fin d → ℂ) → Fin d → ℂ := fun w =>
    c (torusPoint a (φa + rePart w)) + c (torusPoint b (φb + imPart w)) - c x with hΦ
  have hd : HasFDerivAt Φ (A.comp rePart + B.comp imPart) 0 := by
    have h1 := (show HasFDerivAt (fun ψ => c (torusPoint a ψ)) A (φa + rePart 0) by
      simpa using hA).comp (0 : Fin d → ℂ) (rePart.hasFDerivAt.const_add φa)
    have h2 := (show HasFDerivAt (fun ψ => c (torusPoint b ψ)) B (φb + imPart 0) by
      simpa using hB).comp (0 : Fin d → ℂ) (imPart.hasFDerivAt.const_add φb)
    exact (h1.add h2).sub_const (c x)
  have hinj : Function.Injective (fderiv ℝ Φ 0) := by
    rw [hd.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    simp only [add_apply, ContinuousLinearMap.comp_apply, hAv, hBv, hφa, hφb] at hv
    set P : Fin d → S := fun j => a j (σa j) with hP
    obtain ⟨π, hπ⟩ := (SymmetricProductSpace.mk_eq_mk_iff P fun j => b j (σb j)).1
      (hσa.trans hσb.symm)
    set va : Fin d → ℂ := fun k => velocity (a k) (σa k) with hva
    set vb : Fin d → ℂ := fun k => velocity (b (π.symm k)) (σb (π.symm k)) with hvb
    have him : ∀ k, (vb k / va k).im ≠ 0 := fun k => by
      have hk : a k (σa k) = b (π.symm k) (σb (π.symm k)) := by
        simpa using (congrFun hπ (π.symm k)).symm
      intro h
      refine (Index.im_div_ne_zero (hab k _ _ _ hk)).1 ?_
      rw [show va k / vb k = (vb k / va k)⁻¹ by rw [inv_div], Complex.inv_im, h]
      simp
    have hva0 : ∀ k, va k ≠ 0 := fun k h => him k (by simp [h])
    set w : Fin d → ℂ := fun k =>
      (rePart v k : ℂ) + vb k / va k * (imPart v (π.symm k) : ℂ) with hw
    have key : torusVector SymmetricProductSpace.mk a σa w = 0 := by
      rw [← hv]
      have hbw : torusVector SymmetricProductSpace.mk b σb (fun k => (imPart v k : ℂ)) =
          torusVector SymmetricProductSpace.mk a σa
            (fun k => vb k / va k * (imPart v (π.symm k) : ℂ)) := by
        rw [torusVector, torusVector, hπ, ← quotientDeriv_comp_perm
          (SymmetricProductSpace.contMDiff_mk.mdifferentiable one_ne_zero)
          SymmetricProductSpace.mk_eq_mk_iff P π]
        congr 1
        funext j
        simp only [comp_apply, Equiv.symm_apply_apply, hvb, hva]
        have h := hva0 (π j)
        simp only [hva] at h
        field_simp
      rw [hbw]
      simp only [hw, torusVector, ← map_add]
      congr 1
      funext k
      simp [add_mul]
    have hw0 : w = 0 := torusVector_injective
      (fun p hp => SymmetricProductSpace.bijective_mfderiv_mk hp) ha _
      (key.trans (by simp [torusVector, ← Pi.zero_def]))
    have h1 : ∀ k, imPart v (π.symm k) = 0 := fun k => by
      have := congrArg Complex.im (congrFun hw0 k)
      simp only [hw, Complex.add_im, Complex.ofReal_im, Complex.mul_im, mul_zero, zero_add,
        Pi.zero_apply, Complex.zero_im, Complex.ofReal_re] at this
      exact (mul_eq_zero.1 this).resolve_left (him k)
    have h2 : ∀ k, imPart v k = 0 := fun k => by simpa using h1 (π k)
    funext k
    refine Complex.ext ?_ (h2 k)
    have := congrArg Complex.re (congrFun hw0 k)
    simp only [hw, h1 k, Complex.ofReal_zero, mul_zero, add_zero, Complex.ofReal_re,
      Pi.zero_apply, Complex.zero_re] at this
    exact this
  obtain ⟨χ₁, hχ₁, hx₁, h0, hχs⟩ := exists_sumChart x (hU.inter hU') ⟨hU0, hU0'⟩ (Φ := Φ)
    (by simp [hΦ, hea, heb, hc])
    (((hUs.mono inter_subset_left).add (hUs'.mono inter_subset_right)).sub contDiffOn_const) hinj
  have hnear : ∀ {e : Fin d → Circle → S} (he : IsCurveFamily e) {φ : Fin d → ℝ},
      torusPoint e φ = x → (∀ᶠ ψ in 𝓝 (0 : Fin d → ℝ), torusPoint e (φ + ψ) ∈ c.source) ∧
        ∀ N ∈ 𝓝 (0 : Fin d → ℝ), ∀ᶠ z in 𝓝[torus (range ∘ e)] x,
          ∃ ψ ∈ N, torusPoint e (φ + ψ) = z := fun {e} he {φ} h =>
    ⟨((continuous_torusPoint he).comp (continuous_const.add continuous_id)).continuousAt
      |>.preimage_mem_nhds (c.open_source.mem_nhds (by simp [h, hc])),
      fun N hN => h ▸ eventually_exists_angles he φ hN⟩
  obtain ⟨O, hO, hOT⟩ := exists_flatNhds hx₁ h0 hχs (T := torus (range ∘ a))
    (P := fun ψ => torusPoint a (φa + ψ)) (fun ψ => ⟨_, fun k => ⟨_, rfl⟩, rfl⟩)
    (hnear ha hea).1 (hnear ha hea).2 (j := ofRealPi) (π := rePart) rePart_ofRealPi
    fun ψ => by simp [hΦ, rePart_ofRealPi, imPart_ofRealPi, heb, hc]
  obtain ⟨O', hO', hOT'⟩ := exists_flatNhds hx₁ h0 hχs (T := torus (range ∘ b))
    (P := fun ψ => torusPoint b (φb + ψ)) (fun ψ => ⟨_, fun k => ⟨_, rfl⟩, rfl⟩)
    (hnear hb heb).1 (hnear hb heb).2 (j := Complex.I • ofRealPi) (π := imPart)
    (fun ψ => imPart_I_smul_ofRealPi ψ)
    fun ψ => by simp [hΦ, rePart_I_smul_ofRealPi, imPart_I_smul_ofRealPi, hea, hc]
  obtain ⟨χ, hχ, hxχ, hsub, heq, hχ0, hconv⟩ := exists_ballChart hχ₁ hx₁ h0 (inter_mem hO hO')
  exact ⟨χ, hχ, hxχ, Or.inr ⟨_, fun z hz => heq z ▸ hOT z ⟨(hsub hz).1, (hsub hz).2.1⟩⟩,
    Or.inr ⟨_, fun z hz => heq z ▸ hOT' z ⟨(hsub hz).1, (hsub hz).2.2⟩⟩, fun _ => ⟨hχ0, hconv⟩⟩

/-- The tori of a diagram with analytic data have flat charts. -/
theorem hasFlatCharts_of_analyticDiagram {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o) :
    HasFlatCharts (d := D.genus + 1 - 1) (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) := by
  obtain ⟨ha, hb, hab⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram
    (a := D.lower) (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  have := SmoothEmbedding.isManifold_real D.Surface
  exact hasFlatCharts_tori ha hb hab
    (fun k => (SmoothEmbedding.contMDiff_and_deriv_ne_zero_of_isSmoothEmbedding_comp
      D.isDiagram.complexStructure.isEmbedding D.isDiagram.complexStructure.contMDiff
      D.isDiagram.complexStructure.injective_mfderiv (fun _ => rfl)
      (D.isDiagram.lower_isSmoothEmbedding k)).1)
    fun k => (SmoothEmbedding.contMDiff_and_deriv_ne_zero_of_isSmoothEmbedding_comp
      D.isDiagram.complexStructure.isEmbedding D.isDiagram.complexStructure.contMDiff
      D.isDiagram.complexStructure.injective_mfderiv (fun _ => rfl)
      (D.isDiagram.upper_isSmoothEmbedding k)).1

end FloerAnalysis.Orientation
