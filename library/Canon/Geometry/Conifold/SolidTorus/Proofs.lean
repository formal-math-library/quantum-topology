/-
Proof of the existence of the knot Lagrangian in the resolved conifold.
-/
import Canon.Geometry.Conifold.SolidTorus.Statements
import Canon.Lemmas.Geometry.Conifold.Transition
import Canon.Lemmas.Geometry.Conifold.Conormal
import Canon.Lemmas.Geometry.Conifold.EndLagrangian
import Canon.Lemmas.Geometry.Conifold.RelativeHomology
import Canon.Lemmas.Geometry.Conifold.SolidTorusTopology
import Canon.Lemmas.Geometry.Conifold.ChartIsotopy
import Canon.Lemmas.Geometry.Conifold.EndAsymptotic
import Canon.Lemmas.Geometry.Conifold.EndMaslov

/-!
# The knot Lagrangian in the resolved conifold: the proof

* `ConifoldTransition.exists_knotLagrangian_proved`
-/

open scoped Manifold ContDiff
open Real

noncomputable section

namespace ConifoldTransition

/-- **The Lagrangian of a knot in the resolved conifold.**

Route: the source describes the construction and cites no result for it. The conormal of the knot
(`IsKnotFrame.conormal_spec`) is shifted along a closed one-form
(`IsKnotFrame.displacedTorus_spec`), flows out to where the two symplectic forms nearly agree, and
is carried over by the transition (`transition_properties`). The small correction that makes it
Lagrangian is Moser's isotopy. In a chart around the end of the conormal
(`IsKnotFrame.exists_chart_radius`) the difference of the forms decays with all derivatives,
compared with the forms themselves (`exists_chartForms`). The chart contracts to a circle, so the
difference has a primitive, which decays too (`exists_primitive_derivBoundOn`), and so does the
isotopy (`MoserDecay.exists_isotopy`, assembled in `exists_chartIsotopy`); this gives the
asymptotics (`IsKnotFrame.isAsymptoticToCone_endTorus`). What the source takes for granted is proved
here: the Maslov class vanishes, since the volume form has no zero on Lagrangian frames
(`holomorphicVolume_ne_zero`) and its phase does not turn along the core
(`IsKnotFrame.exists_hasZeroMaslovClass_endTorus`); the solid torus is spin, as it is parallelisable
(`exists_spinStructure_circle_prod_complex`); and the relative homology comes from the exact
sequence of the pair (`isGeneratedBySphereAndDisc_of_isEmbedding`). -/
theorem exists_knotLagrangian_proved (a : ℝ) (ha : 0 < a)
    (η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
      ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ)
    (hη : IsKahlerForm η) (harea : zeroSectionArea η = a) (hinf : IsAsymptoticToConeForm η)
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    let γ : ℝ → EuclideanSpace ℝ (Fin 4) := fun t => (K 0 t : EuclideanSpace ℝ (Fin 4))
    let E₀ : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :=
      {x | x ∈ cotangentSphere ∧ x.2 ≠ 0}
    let U : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :=
      {x | x ∈ cotangentSphere ∧ ‖x.2‖ = 1}
    let S : Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 4)) :=
      Metric.sphere 0 1 ×ˢ Metric.sphere 0 1
    ((∃ (h : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →
          EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 4))
        (h' : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 4) →
          EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)),
        ContDiff ℝ ∞ h ∧ ContDiff ℝ ∞ h' ∧ Set.MapsTo h U S ∧ Set.MapsTo h' S U ∧
          Set.InvOn h' h U S) ∧
      ContDiffOn ℝ ∞ conifoldMap E₀ ∧
      Set.BijOn conifoldMap E₀ (resolvedConifold \ zeroSection) ∧
      (∃ Φ, ContDiffOn ℝ ∞ Φ (resolvedConifold \ zeroSection) ∧
        Set.InvOn Φ conifoldMap E₀ (resolvedConifold \ zeroSection)) ∧
      (∀ s, ∀ x ∈ E₀, conifoldMap (liouvilleFlow s x) = conifoldFlow s (conifoldMap x)) ∧
      (∀ x ∈ E₀, extDeriv (conifoldDiscrepancy η) x = 0) ∧
      fibreSpherePeriod (conifoldDiscrepancy η) = a ∧
      ∀ R : ℝ, 0 ≤ R → ¬ ∃ l : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →
          (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) [⋀^Fin 1]→L[ℝ] ℝ,
        ContDiffOn ℝ ∞ l {x | R < ‖x.2‖} ∧
          ∀ x ∈ cotangentSphere, R < ‖x.2‖ → ∀ u ∈ cotangentSphereTangent x,
            ∀ v ∈ cotangentSphereTangent x,
              extDeriv l x ![u, v] = (conifoldDiscrepancy η x + canonicalForm x) ![u, v]) ∧
    (∃ iN : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4),
      IsProperSolidTorus iN ∧ Set.range iN = conormal γ ∧
        IsLagrangianImmersion cotangentSphereTangent canonicalForm iN ∧
        IsExactPullback liouvilleOneForm iN ∧
        {x | x ∈ conormal γ ∧ x.2 = 0} = Set.range (fun t => (γ t, 0)) ∧
        {x | x ∈ conormal γ ∧ x.2 ≠ 0} = ⋃ s, liouvilleFlow s '' unitConormal γ) ∧
    ∃ (f : ℝ → ℝ) (iM : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)),
      ContDiff ℝ ∞ f ∧ Function.Periodic f (2 * π) ∧ (∫ t in (0 : ℝ)..(2 * π), f t) ≠ 0 ∧
      IsProperSolidTorus iM ∧ Set.range iM = displacedConormal γ f ∧
      IsLagrangianImmersion cotangentSphereTangent canonicalForm iM ∧
      ¬ IsExactPullback liouvilleOneForm iM ∧
      (∃ c > 0, ∀ x, c ≤ ‖(iM x).2‖) ∧
      (∀ R : ℝ, ∃ x ∈ Set.range iM, R ≤ ‖x.2‖ ∧
        ∃ s, 0 < s ∧ liouvilleFlow s x ∉ Set.range iM) ∧
      IsAsymptoticToCone (unitConormal γ) iM ∧
      ∀ ε > 0, ∃ T₀ : ℝ, ∀ T, T₀ ≤ T →
        ∃ F : ℝ → ℝ × ℂ → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ),
          ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℂ => F p.1 p.2) ∧
          (∀ x, F 0 x = conifoldMap (liouvilleFlow T (iM x))) ∧
          (∀ u ∈ Set.Icc (0 : ℝ) 1, IsProperSolidTorus (F u) ∧
            ∀ x, F u x ∈ resolvedConifold \ zeroSection ∧
              ‖conifoldFlow (-log ‖(liouvilleFlow T (iM x)).2‖) (F u x) -
                conifoldFlow (-log ‖(liouvilleFlow T (iM x)).2‖) (F 0 x)‖ ≤ ε) ∧
          IsLagrangianImmersion resolvedConifoldTangent η (F 1) ∧
          IsAsymptoticToConeInConifold (unitConormal γ)
            (fun x => F 1 (x.1, Real.exp (-T) • x.2)) ∧
          HasZeroMaslovClass (F 1) ∧
          (∃ j : Circle × ℂ → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ), Topology.IsEmbedding j ∧
            ∀ t v, j (Circle.exp t, v) = F 1 (t, v)) ∧
          (∃ (_ : ConnectedSpace (Circle × ℂ))
            (o : Manifold.Orientation ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ))
            (p₀ : Manifold.OrientedFrameBundle o), Nonempty (Manifold.SpinStructureB o p₀)) ∧
          ∀ (hP : zeroSection ⊆ resolvedConifold) (hL : Set.range (F 1) ⊆ resolvedConifold),
            IsGeneratedBySphereAndDisc resolvedConifold zeroSection (Set.range (F 1)) hP hL := by
  intro γ E₀ U S
  refine ⟨transition_properties a ha η hη harea, ?_⟩
  obtain ⟨T, e₁, e₂, hF⟩ := exists_isKnotFrame K
  refine ⟨hF.conormal_spec, fun t => ‖deriv γ t‖, displacedTorus γ T e₁ e₂ 1, ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hF.displacedTorus_spec
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, fun δ hδ => ?_⟩
  obtain ⟨r, ε, C, T₁, Φ, hr, -, hε, hε2, hC, himm, hinj, hΦ, hΦ0, hΦe, hΦi, hΦd, hΦC, hΦb,
    hpull⟩ := exists_chartIsotopy hη hinf hF
  have hℓ : ∀ x, chartRadial x = x.2.2.1 := fun x => rfl
  have hΦu : ∀ u, ContDiff ℝ ∞ (Φ u) := fun u =>
    hΦ.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨L, hL0, hL⟩ := hF.exists_endTorus_close hℓ hε.le hC
  obtain ⟨τ₀, hτ₀⟩ := hF.exists_hasZeroMaslovClass_endTorus hη hℓ hε (hΦu 1)
    (hΦb 1 (Set.right_mem_Icc.2 zero_le_one))
  have hdec : Filter.Tendsto (fun τ : ℝ => Real.exp (-ε * τ)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      ((Filter.tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hε)).2 Filter.tendsto_id)
  have hev : ∀ᶠ τ in Filter.atTop, 0 ≤ τ ∧ T₁ ≤ τ ∧ τ₀ ≤ τ ∧
      C * Real.exp (-ε * τ) < r ∧ L * Real.exp (-ε * τ) ≤ δ :=
    (Filter.eventually_ge_atTop 0).and ((Filter.eventually_ge_atTop T₁).and
      ((Filter.eventually_ge_atTop τ₀).and
        (((hdec.const_mul C).eventually (gt_mem_nhds (by simpa using hr))).and
          ((hdec.const_mul L).eventually (ge_mem_nhds (by simpa using hδ))))))
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.1 hev
  refine ⟨T₀, fun τ hτ => ?_⟩
  obtain ⟨hτ0, hτ1, hτ2, hτr, hτδ⟩ := hT₀ τ hτ
  have hsolid : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      IsProperSolidTorus (endTorus γ T e₁ e₂ (Φ u) τ) := fun u hu =>
    hF.isProperSolidTorus_endTorus hℓ hε.le hC himm hinj (hΦu u) (hΦe u) (hΦi u) (hΦd u)
      (hΦC u hu) hτ0 hτr
  have hone : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.right_mem_Icc.2 zero_le_one
  have hLag : IsLagrangianImmersion resolvedConifoldTangent η (endTorus γ T e₁ e₂ (Φ 1) τ) :=
    hF.isLagrangianImmersion_endTorus ((hΦu 1).differentiable (by simp)) hpull hη hτ1
      (hsolid 1 hone)
  have hid : ∀ x, endTorus γ T e₁ e₂ (Φ 0) τ x = endTorus γ T e₁ e₂ id τ x := fun x => by
    rw [show Φ 0 = id from funext hΦ0]
  obtain ⟨j, hj, hjF⟩ := IsProperSolidTorus.exists_isEmbedding (hsolid 1 hone)
  refine ⟨fun u => endTorus γ T e₁ e₂ (Φ u) τ, ?_, fun x => ?_, fun u hu => ⟨hsolid u hu,
    fun x => ⟨hF.endMap_mem _, ?_⟩⟩, hLag,
    hF.isAsymptoticToCone_endTorus hℓ hε (by linarith) (hΦu 1) (hΦe 1) (hΦb 1 hone),
    hτ₀ τ hτ2 (hsolid 1 hone) hLag, ⟨j, hj, hjF⟩, exists_spinStructure_circle_prod_complex,
    fun hP hLs => ?_⟩
  · exact hF.contDiff_endMap.comp (hΦ.comp (contDiff_fst.prodMk
      ((contDiff_endPoint τ).comp contDiff_snd)))
  · beta_reduce
    rw [hid, hF.endTorus_id]
  · beta_reduce
    rw [hF.log_norm_snd_endPoint, hid]
    exact (hL (Φ u) (hΦC u hu) τ hτ0 x).trans hτδ
  · have hrange : Set.range j = Set.range (endTorus γ T e₁ e₂ (Φ 1) τ) := by
      refine Set.Subset.antisymm ?_ ?_
      · rintro _ ⟨⟨z, v⟩, rfl⟩
        obtain ⟨t, rfl⟩ := Circle.exp_surjective z
        exact ⟨(t, v), (hjF t v).symm⟩
      · rintro _ ⟨x, rfl⟩
        exact ⟨(Circle.exp x.1, x.2), hjF x.1 x.2⟩
    have key : ∀ (A : Set ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ))), A = Set.range j →
        ∀ hA : A ⊆ resolvedConifold,
          IsGeneratedBySphereAndDisc resolvedConifold zeroSection A hP hA := by
      rintro A rfl hA
      exact isGeneratedBySphereAndDisc_of_isEmbedding j hj hP hA
    exact key _ hrange.symm hLs

end ConifoldTransition
