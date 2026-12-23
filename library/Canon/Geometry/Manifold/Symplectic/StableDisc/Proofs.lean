/-
Gromov compactness for pseudoholomorphic discs: the proof.
-/
import Canon.Geometry.Manifold.Symplectic.StableDisc.Statements
import Canon.Lemmas.Symplectic.GromovCompactness.Bridge.CurveSetting
import Canon.Lemmas.Symplectic.GromovCompactness.Homology.SmallNecks
import Canon.Lemmas.Symplectic.GromovCompactness.Homology.LimitClass
import Canon.Lemmas.Symplectic.GromovCompactness.Root.Children
import Canon.Lemmas.Symplectic.GromovCompactness.Root.DataEnergy
import Canon.Lemmas.Symplectic.GromovCompactness.Root.Stability
import Canon.Lemmas.Symplectic.GromovCompactness.Root.Stable
import Canon.Lemmas.Symplectic.GromovCompactness.Tree.Corollaries

/-!
# Gromov compactness for discs: proof

## Main results

* `exists_gromovLimit_disc_proved`.
-/

open Set Metric Filter Matrix JHolomorphic Symplectic.GromovCompactness
open scoped Manifold ContDiff Topology

noncomputable section

universe u v

/-- Gromov compactness for discs, proved.

Route: as in Frauenfelder and in McDuff and Salamon. The data give curves on sides of the plane by
`exists_isCurveSetting`. The a priori estimate, the energy quantum and `C^∞` compactness off
finitely many points are `IsCurveSetting.exists_quantum` and
`exists_subseq_limit`; removal of singularities is `exists_isHolomorphicOn_update`; the lemma on
long necks of small energy is `exists_neck`; soft rescaling gives the trees by
`exists_quantum_bubbleTree`, and the root is `exists_stableRoot`.
Departures: the manifold is embedded in a space `ℝ^N`, to which the form is extended; the root is
found on the half plane and recentred at most twice, so that no component is contracted; the class
adds up by cutting the discs at the necks
(`RootedData.eventually_discClass_eq_of_tendstoSmoothlyOn`). -/
theorem exists_gromovLimit_disc_proved {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Y : Type v} [TopologicalSpace Y] [CompactSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ, F) ∞ Y]
    (σ : SymplecticForm 𝓘(ℝ, E) M) (i : Y → M)
    (hi : σ.IsLagrangianEmbedding 𝓘(ℝ, F) i)
    (J : ℕ → ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (J' : ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (hJ : ∀ n, IsAlmostComplexStructure (J n)) (hJt : ∀ n, σ.IsTamed (J n))
    (hJ' : IsAlmostComplexStructure J') (hJt' : σ.IsTamed J')
    (hlim : Manifold.TendstoSmoothlyEndomorphism 𝓘(ℝ, E) J J' atTop)
    (u : ℕ → ℂ → M) (hu : ∀ n, IsDisc (J n) (range i) (u n))
    (C : ℝ) (hC : ∀ n, σ.area (u n) (closedBall 0 1) ≤ C) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ T : NodalDisc M,
      T.IsHolomorphic J' (range i) ∧ IsGromovLimit σ (fun n => u (k n)) T ∧
      (T.IsStable ∨ ∃ p ∈ range i, T.IsCollapsed p ∧
        ∀ U ∈ 𝓝 p, ∀ᶠ n in atTop, MapsTo (u (k n)) (sphere 0 1) U) ∧
      (∀ᶠ n in atTop, discClass (range i) (u (k n)) = T.homologyClass (range i)) ∧
      Tendsto (fun n => σ.area (u (k n)) (closedBall 0 1)) atTop (𝓝 (T.energy σ)) ∧
      (∀ a, (∀ α, ¬ T.IsConstant α ↔ α = Sum.inl a) →
        ∃ ψ : ℕ → GL (Fin 2) ℂ, (∀ n, IsDiscAutomorphism (ψ n)) ∧
          Manifold.TendstoSmoothlyOn 𝓘(ℝ, E)
            (fun n (z : ℂ) => u (k n) ((ψ n • (z : OnePoint ℂ)).elim 0 id)) (T.disc a) atTop
            (closedBall 0 1)) ∧
      ((∀ α, T.IsConstant α) → ∃ p : M, Manifold.TendstoSmoothlyOn 𝓘(ℝ, E)
        (fun n => u (k n)) (fun _ => p) atTop (closedBall 0 1)) := by
  classical
  obtain ⟨N, e, Ω, hset, hΩσ⟩ := exists_isCurveSetting hi hJ hJ' hJt hJt' hlim
  set Js := structuresWithLimit J J'
  obtain ⟨ħ₁, hħ₁, hroot⟩ := hset.exists_stableRoot
  obtain ⟨ħ₂, hħ₂, htrees⟩ := hset.exists_rootTrees
  have hħ : min ħ₁ ħ₂ ∈ Ioc 0 ħ₁ := ⟨lt_min hħ₁ hħ₂, min_le_left _ _⟩
  have hF₀ : IsDiscSequence (range i) e Ω Js id (fun n x => reparametrise (u n) cayleyGL x)
      (fun n => σ.area (u n) (closedBall 0 1)) C :=
    isDiscSequence_of_isDisc hset hΩσ tendsto_id hJt hu hC
  obtain ⟨ψ, A, w, w', B, mass, hψ, hA, hR, htri, hconst⟩ := hroot _ hħ id _ _ C hF₀
  obtain ⟨φ, D₀, hφ, hDw, -, hDB, -⟩ := htrees _ ⟨hħ.1, min_le_right _ _⟩ ψ _ _ C _ _ _ _
    ((hF₀.comp hψ.tendsto_atTop).comp_smul hA) hR
  -- the parameters at the root, as automorphisms of the disc
  set k : ℕ → ℕ := ψ ∘ φ
  set g : ℕ → GL (Fin 2) ℂ := fun n => cayleyGL * A (φ n) * cayleyGL
  have hg : ∀ n, IsDiscAutomorphism (g n) := fun n => (hA (φ n)).isDiscAutomorphism
  have heq : (fun n (x : OnePoint ℂ) => reparametrise (u (k n)) (g n * cayleyGL) x) =
      (fun n x => reparametrise (u (ψ n)) cayleyGL (A n • x)) ∘ φ := by
    funext n x
    simp only [Function.comp_apply, reparametrise, g, k, mul_smul, cayleyGL_smul_smul]
  obtain ⟨D, hDlim, hDpts⟩ : ∃ D : RootTrees (range i) e Ω (Js none) (min ħ₁ ħ₂)
      (fun n x => reparametrise (u (k n)) (g n * cayleyGL) x)
      (fun n => σ.area (u (k n)) (closedBall 0 1)), D.limit = w ∧ D.points = B := by
    rw [heq]
    exact ⟨D₀, hDw, hDB⟩
  have hF : IsDiscSequence (range i) e Ω Js k
      (fun n x => reparametrise (u (k n)) (g n * cayleyGL) x)
      (fun n => σ.area (u (k n)) (closedBall 0 1)) C := by
    rw [heq]
    exact ((hF₀.comp hψ.tendsto_atTop).comp_smul hA).comp hφ.tendsto_atTop
  have hJnone : IsAlmostComplexStructure (Js none) := hJ'
  have hσnone : σ.IsTamed (Js none) := hJt'
  have hG : ∀ n, MapsHalfSphere (g n * cayleyGL) := fun n => mapsHalfSphere_mul_cayleyGL (hg n)
  set ψT := D.pointTrees.param g
  have hauto : ∀ v, D.joined.isDisc v → ∀ n, IsDiscAutomorphism (ψT v n) := fun v hv n =>
    D.pointTrees.isDiscAutomorphism_param hg v hv n
  have hdisc := D.data_disc_convergence hset hF (u := fun n => u (k n)) fun n x => rfl
  have hsphere := D.data_sphere_convergence hset hF (u := fun n => u (k n)) fun n x => rfl
  have hinfty :=
    D.data_sphere_convergence_infty hset hF (u := fun n => u (k n)) fun n x => rfl
  have hcollapse : ∀ v, v ≠ D.joined.root →
      CollapsesTo (fun n => (ψT (D.joined.parent v) n)⁻¹ * ψT v n) atTop (D.joined.up v)
        (D.joined.down v) := fun v hv => D.pointTrees.collapsesTo_param v hv
  have hlimit : IsGromovLimit σ (fun n => u (k n)) D.joined.toNodalDisc :=
    D.joined.isGromovLimit_toNodalDisc σ ψT hauto hdisc
      (D.data_eventually_mem_closedDisc hg) hsphere hinfty hcollapse
      (D.data_energy hset hJnone hσnone hΩσ (fun n => hJt (k n)) (fun n => hu (k n)) hg
        (fun n x => rfl) fun n => rfl)
  have hstable : D.joined.toNodalDisc.IsStable ∨ ∃ p ∈ range i,
      D.joined.toNodalDisc.IsCollapsed p ∧
      ∀ U ∈ 𝓝 p, ∀ᶠ n in atTop, MapsTo (u (k n)) (sphere 0 1) U :=
    RootTrees.isStable_or_isCollapsed hset hG D (by rw [hDlim, hDpts]; exact htri)
  have hstable' : D.joined.toNodalDisc.IsStable ∨ ∃ p, D.joined.toNodalDisc.IsCollapsed p :=
    hstable.imp id fun ⟨p, _, hp, _⟩ => ⟨p, hp⟩
  have hhol := D.isHolomorphic_joined hset hJnone hσnone hΩσ
  refine ⟨k, hψ.comp hφ, D.joined.toNodalDisc, hhol, hlimit, hstable, ?_,
    D.tendsto_energy_joined hset hJnone hσnone hΩσ,
    fun a ha => hlimit.exists_tendstoSmoothlyOn_disc hstable' ha, fun hc => ?_⟩
  · obtain ⟨-, hfin⟩ := (hu 0)
    have : Nonempty Y := by
      obtain ⟨y, -⟩ := hfin (show (1 : ℂ) ∈ sphere (0 : ℂ) 1 by simp)
      exact ⟨y⟩
    have : T2Space Y := hi.1.isEmbedding.t2Space
    refine RootedData.eventually_discClass_eq_of_tendstoSmoothlyOn (F := F) (D := D.joined)
      (J' := J') hi.1.isEmbedding.continuous
      hi.1.isEmbedding.injective ?_ ?_ (fun n => ⟨(hu (k n)).1.1.continuousOn, (hu (k n)).2⟩)
      hauto hdisc hsphere hinfty hcollapse
      (D.exists_small_neck hset.target.isClosedEmbedding.isInducing hg fun n x => rfl)
    · intro v hv
      obtain ⟨α, rfl⟩ := D.joined.label.surjective v
      obtain ⟨j, rfl⟩ := (D.joined.isDisc_label_iff α).1 hv
      exact hhol.1 j
    · intro v hv
      obtain ⟨α | α, rfl⟩ := D.joined.label.surjective v
      · exact absurd (D.joined.isDisc_label_inl α) hv
      · exact hhol.2 α
  · obtain ⟨a, ha⟩ := D.joined.toNodalDisc.exists_forall_eq_inl hstable' hc
    have hall : ∀ x : D.joined.vertex, x = D.joined.label (Sum.inl a) := fun x =>
      (D.joined.label.apply_symm_apply x).symm.trans (congrArg D.joined.label (ha _))
    have hroot' : D.joined.label (Sum.inl a) = none := (hall none).symm
    have hpts : D.points = ∅ := Finset.eq_empty_of_forall_notMem fun z hz =>
      Option.some_ne_none _ ((hall (some ⟨⟨z, hz⟩, (D.tree ⟨z, hz⟩).root⟩)).trans hroot')
    obtain ⟨p, hp⟩ := hc (Sum.inl a)
    have hzero : energyOn Ω e halfPlane D.limit univ = 0 :=
      (D.exists_component_const_iff hset).1 ⟨p, fun z hz => by
        have := hp z hz
        simp only [hroot'] at this
        exact this⟩
    obtain ⟨A₀, hA₀⟩ := hconst (hDpts ▸ hpts) (hDlim ▸ hzero)
    refine exists_tendstoSmoothlyOn_const hstable' hc
      (φ := fun j => ψT (D.joined.label (Sum.inl j)))
      (fun j => hauto _ (D.joined.isDisc_label_inl j)) (fun j => ?_) fun j =>
        ⟨cayleyGL * A₀ * cayleyGL, Eventually.of_forall fun n => ?_⟩
    · rw [D.joined.nodes_toNodalDisc]
      exact hdisc _ (D.joined.isDisc_label_inl j)
    · obtain rfl : j = a := Sum.inl_injective (ha (Sum.inl j))
      show ψT (D.joined.label (Sum.inl j)) n = _
      rw [hroot']
      show cayleyGL * A (φ n) * cayleyGL = _
      rw [hA₀]
