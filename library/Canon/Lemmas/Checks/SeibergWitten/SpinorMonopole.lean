/-
The Seiberg-Witten moduli space of a spin-c structure, on its spinor bundle.
-/
import Canon.Lemmas.Checks.SeibergWitten.Irreducible
import Canon.Lemmas.Checks.SeibergWitten.SpincFrame
import Canon.Lemmas.Checks.SeibergWitten.SpinorOperator
import Canon.Lemmas.Checks.SeibergWittenValues.ClosedForms
import Canon.Lemmas.Checks.SeibergWittenValues.ModuliSum
import Canon.Lemmas.Manifold.ChernWeil.ComplexClass
import Canon.Lemmas.SeibergWitten.GaugeGroup.SmoothConjugation
import Canon.Lemmas.SeibergWitten.LinearizationFredholm.Flow

/-!
# Monopoles on the spinor bundle

Let `S` be the spinor bundle of a spin-c structure on a closed three-manifold, and `i η` a smooth
perturbation.  The monopoles are the pairs of a smooth section of `S` and a spin-c connection that
solve the perturbed Seiberg-Witten equations.  Modulo smooth maps to the circle they form the
moduli space, and this is the moduli space of the frame model, whose configurations are of class
`L²_1`.  So a suitable perturbation is one for which the moduli space of `S` is finite and its
points are irreducible and non-degenerate.

## Main definitions and results

* `Checks.SeibergWitten.SpinorMonopole lc e c η`: the monopoles on the spinor bundle.
* `Checks.SeibergWitten.SpinorMonopole.exists_equiv_moduliSpace`: the moduli spaces agree.
* `Checks.SeibergWitten.SpinorMonopole.isSuitable_iff`: suitable perturbations.
* `Checks.SeibergWitten.SpincStructure.isSuitable_iff`: the same for a spin-c structure.
-/

open Bundle Set Module Quaternion Manifold MeasureTheory SeibergWitten Manifold.FrameHodge
open Checks.SeibergWittenValues
open scoped Manifold ContDiff Topology InnerProductSpace

noncomputable section

namespace Checks.SeibergWitten

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  {S : M → Type*} [TopologicalSpace (TotalSpace F S)] [∀ x, NormedAddCommGroup (S x)]
  [∀ x, InnerProductSpace ℂ (S x)] [FiberBundle F S] [VectorBundle ℝ F S] [VectorBundle ℂ F S]
  [ContMDiffVectorBundle ∞ F S I]
  {g : ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x)}
  {lc : CovariantDerivative I E (fun x : M => TangentSpace I x)}
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {c : (x : M) → TangentSpace I x →ₗ[ℝ] S x →ₗ[ℂ] S x}
  {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
  {u : (x : M) → TangentSpace I x} {Φ : (x : M) → ℍ[ℝ] ≃ₗ[ℝ] S x}

variable (F lc e c η) in
/-- A *monopole* on the spinor bundle `S` for the perturbation `i η`: a smooth section and a spin-c
connection that solve the perturbed Seiberg-Witten equations. -/
structure SpinorMonopole where
  /-- The section. -/
  spinor : (x : M) → S x
  /-- The connection. -/
  connection : ComplexVectorBundle.Connection I F S
  /-- The section is smooth. -/
  contMDiff_spinor : CMDiff ∞ (T% spinor)
  /-- The connection is a spin-c connection. -/
  isDiracConnection : IsDiracConnection lc c connection
  /-- They solve the equations. -/
  exists_isSolution : ∃ K, connection.IsCurvatureTensor K ∧ IsSolution e c η connection K spinor

namespace SpinorMonopole

/-- Two monopoles are gauge equivalent when a smooth map to the circle carries the one to the
other. -/
def IsGaugeEquivalent (p q : SpinorMonopole F lc e c η) : Prop :=
  ∃ γ : M → ℂ, ContMDiff I 𝓘(ℝ, ℂ) ∞ γ ∧ (∀ x, ‖γ x‖ = 1) ∧
    IsGaugeTransform γ p.connection q.connection p.spinor q.spinor

/-- A monopole is irreducible when `1` is the only smooth map to the circle that fixes it. -/
def IsIrreducible (p : SpinorMonopole F lc e c η) : Prop :=
  ∀ γ : M → ℂ, ContMDiff I 𝓘(ℝ, ℂ) ∞ γ → (∀ x, ‖γ x‖ = 1) →
    IsGaugeTransform γ p.connection p.connection p.spinor p.spinor → ∀ x, γ x = 1

/-- A monopole is non-degenerate when its linearised operator with gauge fixing, which is elliptic
and self-adjoint, has no kernel. -/
def IsNondegenerate (he : IsLocalFrameOn I E ∞ e univ) (p : SpinorMonopole F lc e c η) : Prop :=
  ∀ (φ : (x : M) → S x) (θ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) (f : M → ℝ),
    CMDiff ∞ (T% φ) → IsSmoothForm I θ → ContMDiff I 𝓘(ℝ) ∞ f →
      (∀ x, linearizedOperator he c p.connection p.spinor φ θ f x = 0) → φ = 0 ∧ θ = 0 ∧ f = 0

/-- The gauge field of a monopole. -/
theorem exists_isGaugeField (p : SpinorMonopole F lc e c η) (hlc : IsLeviCivita g lc)
    (ho : ∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0)
    (h : IsFrameModel F he c u Φ) :
    ∃ a : M → Fin 3 → ℝ, IsGaugeField he u Φ p.connection a :=
  (p.isDiracConnection.existsUnique_gaugeField hlc ho h).exists

section Closed

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M]

/-- The configuration of the frame model of a monopole on the spinor bundle is a monopole. -/
theorem isMonopole_configuration (p : SpinorMonopole F lc e c η)
    (h : IsFrameModel F he c u Φ) (hη : ∀ i j, Continuous fun x => η x ![e i x, e j x])
    {a : M → Fin 3 → ℝ} (ha : IsGaugeField he u Φ p.connection a) :
    IsMonopole he u η (configuration h p.contMDiff_spinor ha.contMDiff) := by
  obtain ⟨K, hK, hs⟩ := p.exists_isSolution
  exact (ha.isMonopole_iff h hK p.contMDiff_spinor fun k => hη _ _).2 hs

/-- Every smooth solution of the equations of the frame model comes from a monopole on the spinor
bundle. -/
theorem exists_configuration_eq [I.Boundaryless] [FiniteDimensional ℂ F]
    (h : IsFrameModel F he c u Φ) (hlc : IsLeviCivita g lc)
    (ho : ∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0)
    (hη : ∀ i j, Continuous fun x => η x ![e i x, e j x]) {w : M → ℍ[ℝ] × (Fin 3 → ℝ)}
    (hw : ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ w) {C : Configuration he}
    (hC : ∀ᵐ x ∂frameVolume e, C.1 x = (w x, fun i => frameDeriv e i w x))
    (hm : IsMonopole he u η C) :
    ∃ (p : SpinorMonopole F lc e c η) (a : M → Fin 3 → ℝ)
      (ha : IsGaugeField he u Φ p.connection a),
      configuration h p.contMDiff_spinor ha.contMDiff = C := by
  have h1 : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => (w x).1 :=
    (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp hw
  have h2 : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ fun x => (w x).2 :=
    (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp hw
  obtain ⟨cov, hD, ha⟩ := h.exists_isDiracConnection ho _ hlc h2
  obtain ⟨K, hK⟩ := ChernWeil.exists_isCurvature (ComplexVectorBundle.Connection.hasLeibniz cov)
    cov.contMDiff
  have hK' := ComplexVectorBundle.Connection.isCurvatureTensor_iff_isCurvature.2 hK
  have hs := (h.contMDiff_iff _).2 h1
  have hCe : configuration h hs ha.contMDiff = C := by
    refine Subtype.ext (Lp.ext ?_)
    filter_upwards [coeFn_smoothJet he ((h.contMDiff_symm hs).prodMk_space ha.contMDiff), hC]
      with x hx hx'
    rw [configuration, hx, hx']
    simp
  exact ⟨⟨_, cov, hs, hD, K, hK', (ha.isMonopole_iff h hK' hs fun k => hη _ _).1 (hCe ▸ hm)⟩, _, ha,
    hCe⟩

/-- Monopoles on the spinor bundle are gauge equivalent when their configurations are. -/
theorem isGaugeEquivalent_iff (hE : finrank ℝ E = 3) {p q : SpinorMonopole F lc e c η}
    (h : IsFrameModel F he c u Φ) {a b : M → Fin 3 → ℝ}
    (ha : IsGaugeField he u Φ p.connection a) (hb : IsGaugeField he u Φ q.connection b) :
    p.IsGaugeEquivalent q ↔ GaugeEquivalent he u (configuration h p.contMDiff_spinor ha.contMDiff)
      (configuration h q.contMDiff_spinor hb.contMDiff) := by
  constructor
  · rintro ⟨γ, hγ, hγ1, hpq⟩
    exact ⟨γ, (ha.gaugeCarries_iff h hb hγ hγ1 _ _).2 hpq⟩
  · intro hpq
    obtain ⟨γ, hγ, hγ1, hv⟩ := exists_smooth_of_gaugeEquivalent hE
      ((h.contMDiff_symm p.contMDiff_spinor).prodMk_space ha.contMDiff)
      ((h.contMDiff_symm q.contMDiff_spinor).prodMk_space hb.contMDiff)
      (coeFn_smoothJet he _) (coeFn_smoothJet he _) hpq
    refine ⟨γ, hγ, hγ1, fun x => ?_, (ha.connection_eq_iff h hb hγ hγ1).2 fun x i => ?_⟩
    · have h1 := congrArg (Φ x) (hv x).1
      rwa [h.map_spinorSMul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
        ← Complex.inv_eq_conj (hγ1 x)] at h1
    · rw [Complex.inv_eq_conj (hγ1 x)]
      exact (hv x).2 i

/-- The linearised operator of a monopole has no smooth kernel when it has none in `L²_1`. -/
theorem isNondegenerate_iff (p : SpinorMonopole F lc e c η)
    (h : IsFrameModel F he c u Φ) {a : M → Fin 3 → ℝ}
    (ha : IsGaugeField he u Φ p.connection a) :
    p.IsNondegenerate he ↔ Function.Injective (linearization he u
      (fun x => ((configuration h p.contMDiff_spinor ha.contMDiff).1 x).1.1)
      (fun x => ((configuration h p.contMDiff_spinor ha.contMDiff).1 x).1.2)) := by
  have h1 := eigenspace_linearizationPath_eq_map h ha p.contMDiff_spinor 1 0
  simp only [linearizationPath, one_smul] at h1
  rw [← eigenspace_linearizationOperator_zero_eq_bot_iff, h1, Submodule.eq_bot_iff]
  constructor
  · rintro hN _ ⟨v, hv, rfl⟩
    obtain ⟨hd, hv⟩ := mem_eigenspace_linearizedPMap_iff.1 hv
    obtain ⟨e1, e2, e3⟩ := hN _ _ _ hd.1 hd.2.1 hd.2.2 fun x => by simpa using hv x
    rw [show v = 0 from Prod.ext e1 (Prod.ext e2 e3), map_zero]
  · intro h0 φ θ f hφ hθ hf hv
    have h2 := eq_zero_of_tripleClass_eq_zero h (v := (φ, θ, f)) ⟨hφ, hθ, hf⟩ (h0 _
      ⟨_, mem_eigenspace_linearizedPMap_iff.2 ⟨⟨hφ, hθ, hf⟩, fun x => by simpa using hv x⟩, rfl⟩)
    exact ⟨congrArg Prod.fst h2, congrArg (·.2.1) h2, congrArg (·.2.2) h2⟩

variable [I.Boundaryless] [FiniteDimensional ℂ F]

/-- Every monopole of the frame model is gauge equivalent to one that comes from the spinor
bundle. -/
theorem exists_gaugeEquivalent_configuration (hE : finrank ℝ E = 3)
    (h : IsFrameModel F he c u Φ) (hlc : IsLeviCivita g lc)
    (ho : ∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0)
    (hη : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => η x ![e i x, e j x]) {C : Configuration he}
    (hC : IsMonopole he u η C) :
    ∃ (p : SpinorMonopole F lc e c η) (a : M → Fin 3 → ℝ)
      (ha : IsGaugeField he u Φ p.connection a),
      GaugeEquivalent he u C (configuration h p.contMDiff_spinor ha.contMDiff) := by
  obtain ⟨w, C', hw, -, hC', hCC'⟩ := exists_smooth_gaugeEquivalent hE
    ⟨h.contMDiff_field, h.field_ne_zero⟩ hη hC
  obtain ⟨p, a, ha, rfl⟩ := exists_configuration_eq h hlc ho (fun i j => (hη i j).continuous) hw hC'
    ((hCC'.isMonopole_iff hE).1 hC)
  exact ⟨p, a, ha, hCC'⟩

/-- **The moduli space of the spinor bundle is that of the frame model.** -/
theorem exists_equiv_moduliSpace (hE : finrank ℝ E = 3)
    (h : IsFrameModel F he c u Φ) (hlc : IsLeviCivita g lc)
    (ho : ∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0)
    (hη : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => η x ![e i x, e j x]) :
    ∃ Ψ : Quot (IsGaugeEquivalent : SpinorMonopole F lc e c η → _ → Prop) ≃
        SeibergWittenValues.ModuliSpace he u η,
      ∀ (p : SpinorMonopole F lc e c η) (a : M → Fin 3 → ℝ)
        (ha : IsGaugeField he u Φ p.connection a), Ψ (Quot.mk _ p) =
          .mk (p.isMonopole_configuration h (fun i j => (hη i j).continuous) ha) := by
  have hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0 :=
    ⟨h.contMDiff_field, h.field_ne_zero⟩
  choose a ha using fun p : SpinorMonopole F lc e c η => p.exists_isGaugeField hlc ho h
  have hm := fun p => isMonopole_configuration p h (fun i j => (hη i j).continuous) (ha p)
  have hiff : ∀ p q, p.IsGaugeEquivalent q ↔ SeibergWittenValues.ModuliSpace.mk (hm p) =
      SeibergWittenValues.ModuliSpace.mk (hm q) := fun p q =>
    (isGaugeEquivalent_iff hE h (ha p) (ha q)).trans
      (SeibergWittenValues.ModuliSpace.mk_eq_mk_iff hE hu (hm p) (hm q)).symm
  refine ⟨Equiv.ofBijective (Quot.lift (fun p => SeibergWittenValues.ModuliSpace.mk (hm p))
    fun p q => (hiff p q).1) ⟨?_, ?_⟩, fun p b hb => ?_⟩
  · rintro ⟨p⟩ ⟨q⟩ hpq
    exact Quot.sound ((hiff p q).2 hpq)
  · rintro ⟨C, hC⟩
    obtain ⟨p, b, hb, hp⟩ := exists_gaugeEquivalent_configuration hE h hlc ho hη hC
    refine ⟨Quot.mk _ p, ((SeibergWittenValues.ModuliSpace.mk_eq_mk_iff hE hu hC (hm p)).2 ?_).symm⟩
    cases (p.isDiracConnection.existsUnique_gaugeField hlc ho h).unique hb (ha p)
    exact hp
  · cases (p.isDiracConnection.existsUnique_gaugeField hlc ho h).unique hb (ha p)
    rfl

/-- **Suitable perturbations.**  A smooth closed two-form is suitable when the moduli space of the
spinor bundle is finite and its points are irreducible and non-degenerate. -/
theorem isSuitable_iff [ConnectedSpace M] (hE : finrank ℝ E = 3)
    (h : IsFrameModel F he c u Φ) (hlc : IsLeviCivita g lc)
    (ho : ∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0)
    (hη : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => η x ![e i x, e j x]) (k : ℕ) :
    IsSuitable he u k η ↔ η ∈ closedTwoForms he k ∧
      Finite (Quot (IsGaugeEquivalent : SpinorMonopole F lc e c η → _ → Prop)) ∧
      ∀ p : SpinorMonopole F lc e c η, p.IsIrreducible ∧ p.IsNondegenerate he := by
  have hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0 :=
    ⟨h.contMDiff_field, h.field_ne_zero⟩
  have hcont := fun i j => (hη i j).continuous
  have hp : ∀ (p : SpinorMonopole F lc e c η) (a : M → Fin 3 → ℝ)
      (ha : IsGaugeField he u Φ p.connection a),
      (SeibergWitten.IsIrreducible he u (configuration h p.contMDiff_spinor ha.contMDiff) ∧
        SeibergWitten.IsNondegenerate he u η (configuration h p.contMDiff_spinor ha.contMDiff)) ↔
      p.IsIrreducible ∧ p.IsNondegenerate he := fun p a ha => by
    rw [isNondegenerate_iff_injective hE he hu, p.isNondegenerate_iff h ha,
      ha.isIrreducible_iff hE h p.contMDiff_spinor]
    exact ⟨fun h' => ⟨h'.1, h'.2.2.2⟩,
      fun h' => ⟨h'.1, p.isMonopole_configuration h hcont ha, h'⟩⟩
  obtain ⟨Ψ, -⟩ := exists_equiv_moduliSpace (lc := lc) hE h hlc ho hη
  rw [SeibergWittenValues.isSuitable_iff hE hu, Ψ.finite_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1.1, h2, fun p => ?_⟩
    obtain ⟨a, ha⟩ := p.exists_isGaugeField hlc ho h
    exact (hp p a ha).1 (h3 _ (p.isMonopole_configuration h hcont ha))
  · rintro ⟨h1, h2, h3⟩
    have h4 (C : Configuration he) (hC : IsMonopole he u η C) :
        SeibergWitten.IsIrreducible he u C ∧ SeibergWitten.IsNondegenerate he u η C := by
      obtain ⟨p, a, ha, hpC⟩ := exists_gaugeEquivalent_configuration (lc := lc) hE h hlc ho hη hC
      rw [hpC.isIrreducible_iff hE, hpC.isNondegenerate_iff hE]
      exact (hp p a ha).2 (h3 p)
    refine ⟨⟨h1, ?_⟩, h2, h4⟩
    rintro ⟨a, ha⟩
    refine (Checks.SeibergWitten.isIrreducible_iff hE hu.1 hu.2 _).1
      (h4 (reducibleConfiguration he a) ?_).1 ?_
    · filter_upwards [ha, reducibleConfiguration_ae he a] with x hx hxa
      rw [hxa, seibergWittenAt_reducible]
      exact Prod.ext rfl (funext fun i => by simp [hx i])
    · filter_upwards [reducibleConfiguration_ae he a] with x hxa
      rw [hxa]

end Closed

end SpinorMonopole

section Spinc

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M]
  {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {lc : CovariantDerivative (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {u : (x : M) → TangentSpace (𝓡 3) x} {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ}

/-- **Suitable perturbations of a spin-c structure.**  Let `S` be a spin-c structure of a closed
connected oriented Riemannian three-manifold, and `u` a smooth vector field that belongs to it.  In
the frame model of `u` the smooth two-form `η` is suitable exactly when it is closed and the moduli
space of `S`, the solutions `(s, A)` on its spinor bundle modulo gauge transformations, is finite
and its points are irreducible and non-degenerate. -/
theorem SpincStructure.isSuitable_iff (S : SpincStructure g o) (hlc : IsLeviCivita g lc)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hg : ∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M))
    (hu0 : ∀ x, u x ≠ 0) (hS : S.HasField u) (hη : IsSmoothForm (𝓡 3) η) (k : ℕ) :
    IsSuitable he u k η ↔ Manifold.extDeriv (𝓡 3) η = 0 ∧
      Finite (Quot (SpinorMonopole.IsGaugeEquivalent :
        SpinorMonopole (EuclideanSpace ℂ (Fin 2)) lc e S.clifford η → _ → Prop)) ∧
      ∀ p : SpinorMonopole (EuclideanSpace ℂ (Fin 2)) lc e S.clifford η,
        p.IsIrreducible ∧ p.IsNondegenerate he := by
  obtain ⟨Φ, h⟩ := (S.hasField_iff he hg ho hu hu0).1 hS
  have he' : ∀ i, ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, e i x⟩ : TangentBundle (𝓡 3) M) :=
    fun i => contMDiffOn_univ.1 (he.contMDiffOn i)
  rw [SpinorMonopole.isSuitable_iff finrank_euclideanSpace_fin h hlc hg
    (fun i j => hη.contMDiff_apply_vectorFields (he' i) (he' j)) k,
    SeibergWittenValues.mem_closedTwoForms_iff_extDeriv_eq_zero o he ho hη k]

end Spinc

end Checks.SeibergWitten
