/-
Goldman's ergodicity theorem for SU(2): proof.
-/
import Canon.Goldman.Ergodicity.Statements
import Canon.Lemmas.SU2Rep.Ergodicity.NullOrConull
import Canon.Lemmas.SU2Rep.LiouvilleInvariance
import Canon.Lemmas.SU2Rep.LocusTangent
import Canon.Lemmas.SU2Rep.SurfaceLocus
import Canon.Lemmas.WittenVolume.SU2Mass
import Canon.Surface.DehnNielsenBaer.Proofs

/-!
# Goldman's ergodicity theorem for `SU(2)`: proof

The mapping classes realise the square of every automorphism of the surface group, by the theorem
of Dehn, Nielsen and Baer, so an invariant set is invariant under the squares of all twists; such
a set is null or conull.
-/

open MeasureTheory
open Homeomorph (MappingClassGroup)
open scoped Manifold ContDiff Topology

noncomputable section

namespace Goldman

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [PathConnectedSpace S]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [PathConnectedSpace S] in
/-- The fundamental group of a closed surface, loops multiplied in the order of concatenation,
has standard generators. -/
private theorem exists_isStandardGenerators_concat {g : ℕ} (hS : Surface.IsOfType S g 0 0)
    (x : S) : ∃ a b : Fin g → FundamentalGroup.Concat S x, SU2Rep.IsStandardGenerators a b := by
  obtain ⟨a, b, hab⟩ := hS.exists_isStandardGenerators x
  exact ⟨_, _, hab.map_mulEquiv (MulEquiv.inv' (FundamentalGroup S x))⟩

/-- The square of every automorphism of the surface group is induced by an orientation-preserving
homeomorphism. -/
private theorem exists_homeomorphPreserves_eq_mul_self (oS : Manifold.Orientation (𝓡 2) S)
    {g : ℕ} (hS : Surface.IsOfType S g 0 0) (hg : 1 ≤ g) (x : S)
    (β : MulAut (FundamentalGroup.Concat S x)) :
    ∃ f : S ≃ₜ S, oS.HomeomorphPreserves oS f ∧
      MappingClassGroup.toOuterMulAut x (MappingClassGroup.mk f) = QuotientGroup.mk (β * β) := by
  obtain ⟨-, -, -, -, hidx, -, h⟩ :=
    Surface.range_orientationPreserving_toOuterMulAut_proved hg hS x
  exact (h oS (QuotientGroup.mk (β * β))).1 (Subgroup.mul_self_mem_of_index_two hidx
    (QuotientGroup.mk β))

/-- The total mass of the Liouville measure is finite and not zero. -/
private theorem liouvilleMeasure_univ_pos {Γ : Type} [Group Γ] {g : ℕ} {a b : Fin g → Γ}
    [MeasurableSpace (SU2Rep.RepSpace Γ)] [BorelSpace (SU2Rep.RepSpace Γ)]
    (hab : SU2Rep.IsStandardGenerators a b) (hg : 2 ≤ g) :
    SU2Rep.liouvilleMeasure g Γ Set.univ ≠ 0 ∧ SU2Rep.liouvilleMeasure g Γ Set.univ ≠ ⊤ := by
  rw [hab.liouvilleMeasure_univ hg]
  refine ⟨?_, ENNReal.ofReal_ne_top⟩
  rw [Ne, ENNReal.ofReal_eq_zero, not_le]
  refine div_pos (mul_pos two_pos (Summable.tsum_pos ?_ (fun n => by positivity) 0 (by simp)))
    (by positivity)
  refine (((summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 1).2
    (Real.summable_one_div_nat_pow.2 one_lt_two))).of_nonneg_of_le (fun n => by positivity)
    fun n => ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  exact pow_le_pow_right₀ (by simp) (by omega)

/-- At a class, a representation with its traces has the crossed homomorphisms modulo the
principal ones as tangent space. -/
private theorem exists_tangentMap {Γ : Type} [Group Γ] {n : ℕ}
    (hΓ : SU2Rep.HasTangentCharts Γ n) [SU2Rep.HasTraceCharts Γ n]
    (y : SU2Rep.irreducibleLocus Γ) (ρ : Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hy : ∀ δ, SU2Rep.RepSpace.trace δ y.1 = (Matrix.trace (ρ δ).1).re) :
    ∃ T : (Γ → SU2Rep.su2) →ₗ[ℝ] TangentSpace (𝓡 n) y,
      let Z := {u : Γ → SU2Rep.su2 |
        ∀ γ δ, (u (γ * δ)).1 = (u γ).1 + (ρ γ).1 * (u δ).1 * (ρ γ)⁻¹.1}
      Set.SurjOn T Z Set.univ ∧ ∀ u ∈ Z,
        (T u = 0 ↔ ∃ X : SU2Rep.su2, ∀ γ, (u γ).1 = (ρ γ).1 * X.1 * (ρ γ)⁻¹.1 - X.1) ∧
        ∀ δ, mfderiv (𝓡 n) 𝓘(ℝ, ℝ)
          (fun z : SU2Rep.irreducibleLocus Γ => SU2Rep.RepSpace.trace δ z.1) y (T u) =
            (Matrix.trace ((u δ).1 * (ρ δ).1)).re := by
  obtain ⟨_, hy'⟩ := y
  obtain ⟨σ, rfl, hσ⟩ := id hy'
  have hmk : SU2Rep.RepSpace.mk σ = SU2Rep.RepSpace.mk ρ := by
    obtain ⟨k, hk⟩ := SU2Rep.exists_conj_eq_of_forall_re_eq σ ρ fun δ => by
      have h := hy δ
      rw [SU2Rep.repSpaceTrace_mk, SU2Rep.re_trace_su2, SU2Rep.re_trace_su2] at h
      linarith
    exact Quotient.sound ⟨k, MonoidHom.ext hk⟩
  have hρ : SU2Rep.RepSpace.mk ρ ∈ SU2Rep.irreducibleLocus Γ := hmk ▸ hy'
  rw [show (⟨SU2Rep.RepSpace.mk σ, hy'⟩ : SU2Rep.irreducibleLocus Γ) = ⟨_, hρ⟩ from
    Subtype.ext hmk]
  refine ⟨(SU2Rep.tangentOfCocycle (n := n) hρ).comp
    (LinearMap.pi fun γ => SU2Rep.su2.subtype.comp (LinearMap.proj γ)), fun v _ => ?_,
    fun u hu => ?_⟩
  · obtain ⟨f, hf, rfl⟩ := hΓ.exists_tangentOfCocycle_eq hρ v
    exact ⟨fun γ => ⟨f γ, hf.1 γ⟩, hf.2, rfl⟩
  have hmem : (fun γ => (u γ).1) ∈ SU2Rep.cocycles ρ := ⟨fun γ => (u γ).2, hu⟩
  refine ⟨(hΓ.tangentOfCocycle_eq_zero_iff hρ hmem).trans ⟨?_, ?_⟩, fun δ => ?_⟩
  · rintro ⟨X, hX, hf⟩
    exact ⟨⟨X, hX⟩, fun γ => (congrFun hf γ).symm⟩
  · rintro ⟨X, hX⟩
    exact ⟨X.1, X.2, funext fun γ => (hX γ).symm⟩
  have hd : MDifferentiableAt (𝓡 n) (𝓡 1) (SU2Rep.traceCoord fun _ : Fin 1 => δ)
      (⟨_, hρ⟩ : SU2Rep.irreducibleLocus Γ) :=
    (SU2Rep.contMDiff_traceCoord_locus (n := n) fun _ : Fin 1 => δ).mdifferentiableAt (by simp)
  have hp := (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasMFDerivAt
    (x := SU2Rep.traceCoord (fun _ : Fin 1 => δ) (⟨_, hρ⟩ : SU2Rep.irreducibleLocus Γ))
  have e : mfderiv (𝓡 n) 𝓘(ℝ, ℝ)
      (fun z : SU2Rep.irreducibleLocus Γ => SU2Rep.RepSpace.trace δ z.1) ⟨_, hρ⟩ =
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp
        (mfderiv (𝓡 n) (𝓡 1) (SU2Rep.traceCoord fun _ : Fin 1 => δ) ⟨_, hρ⟩) :=
    (hp.comp _ hd.hasMFDerivAt).mfderiv
  rw [e]
  exact congrArg (fun u : EuclideanSpace ℝ (Fin 1) => u 0)
    (hΓ.mfderiv_traceCoord hρ (fun _ : Fin 1 => δ) hmem)

/-- The class of `ρ ∘ α⁻¹` is one for each class of `ρ` and does not change when `α` changes
within its outer class. -/
private theorem restriction_wellDefined {Γ : Type} [Group Γ] (α β : MulAut Γ)
    (h : (QuotientGroup.mk α : MulAut Γ ⧸ (MulAut.conj : Γ →* MulAut Γ).range) =
      QuotientGroup.mk β) (w : SU2Rep.RepSpace Γ) :
    (∃! z, SU2Rep.RepSpace.IsRestriction (α⁻¹ : MulAut _).toMonoidHom w z) ∧
      ∀ z, SU2Rep.RepSpace.IsRestriction (α⁻¹ : MulAut _).toMonoidHom w z →
        SU2Rep.RepSpace.IsRestriction (β⁻¹ : MulAut _).toMonoidHom w z := by
  obtain ⟨Φ, hΦ⟩ := SU2Rep.exists_homeomorph_comp α⁻¹
  refine ⟨?_, ?_⟩
  · obtain ⟨ρ, rfl⟩ := Quotient.exists_rep w
    refine ⟨_, ⟨ρ, rfl, rfl⟩, ?_⟩
    rintro z ⟨σ, hσ, rfl⟩
    rw [← hΦ, hσ]
    exact hΦ ρ
  rintro z ⟨ρ, rfl, rfl⟩
  obtain ⟨k, hk⟩ := QuotientGroup.eq.1 h
  refine ⟨ρ, rfl, Quotient.sound ⟨ρ k, MonoidHom.ext fun γ => ?_⟩⟩
  have e : (α⁻¹ : MulAut Γ) γ = k * (β⁻¹ : MulAut Γ) γ * k⁻¹ := by
    rw [← MulAut.conj_apply, hk]
    simp
  change ρ k * ρ ((β⁻¹ : MulAut Γ) γ) * (ρ k)⁻¹ = ρ ((α⁻¹ : MulAut Γ) γ)
  rw [e, map_mul, map_mul, map_inv]

/-- Goldman's ergodicity theorem for `SU(2)`.

Route: Goldman, *Ergodic theory on moduli spaces*, through Dehn twists and their flows; each fact
that is used with the lemma that stands for it.

* Mapping classes are the outer automorphisms that keep the orientation, by the theorem of Dehn,
  Nielsen and Baer (`Surface.range_orientationPreserving_toOuterMulAut_proved`).  Here only the
  squares of automorphisms are used.
* They preserve the measure (`SU2Rep.IsStandardGenerators.measure_image_comp_liouvilleMeasure`),
  whose mass is Witten's (`SU2Rep.IsStandardGenerators.liouvilleMeasure_univ`).
* The irreducible classes form a manifold with the first cohomology as tangent spaces
  (`SU2Rep.IsStandardGenerators.hasTraceCharts`, `SU2Rep.IsStandardGenerators.hasTangentCharts`).
* A twist flow keeps null sets (`SU2Rep.IsStandardGenerators.quasiMeasurePreserving_twistClass`).
  The square of the twist turns almost every circle of its flow by an irrational angle, so an
  invariant set is invariant under the flow up to null sets
  (`SU2Rep.IsStandardGenerators.twistClass_preimage_ae_eq`).
* Departure: in place of the commuting flows along a decomposition into pants, the flows along the
  curves of standard generators are shown to be transitive on irreducible classes
  (`SU2Rep.twistReach_of_relator_eq`), and density points give that the set is null or conull
  (`SU2Rep.IsStandardGenerators.null_or_conull_of_transitive`).  So the space of classes need not
  be known to be connected. -/
theorem mappingClassGroup_ergodic_su2_proved
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] [PathConnectedSpace S] (oS : Manifold.Orientation (𝓡 2) S) (g : ℕ)
    (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g) (x : S)
    [MeasurableSpace (SU2Rep.RepSpace (FundamentalGroup.Concat S x))]
    [BorelSpace (SU2Rep.RepSpace (FundamentalGroup.Concat S x))] :
    let μ : Measure (SU2Rep.RepSpace (FundamentalGroup.Concat S x)) :=
      ENNReal.ofReal ((4 * Real.pi ^ 2) ^ (3 * g - 3)) •
        SU2Rep.liouvilleMeasure g (FundamentalGroup.Concat S x)
    (∀ ρ : FundamentalGroup.Concat S x →* Matrix.specialUnitaryGroup (Fin 2) ℂ,
      SU2Rep.IsIrreducible ρ ↔ ∀ h : Matrix.specialUnitaryGroup (Fin 2) ℂ,
        (∀ γ, h * ρ γ * h⁻¹ = ρ γ) →
          (h : Matrix (Fin 2) (Fin 2) ℂ) = 1 ∨ (h : Matrix (Fin 2) (Fin 2) ℂ) = -1) ∧
    IsOpen (SU2Rep.irreducibleLocus (FundamentalGroup.Concat S x)) ∧
    Dense (SU2Rep.irreducibleLocus (FundamentalGroup.Concat S x)) ∧
    SU2Rep.HasTraceCharts (FundamentalGroup.Concat S x) (6 * g - 6) ∧
    (∀ ρ : FundamentalGroup.Concat S x →* Matrix.specialUnitaryGroup (Fin 2) ℂ,
      SU2Rep.IsIrreducible ρ → SU2Rep.h1 ρ = 6 * g - 6) ∧
    (∀ [SU2Rep.HasTraceCharts (FundamentalGroup.Concat S x) (6 * g - 6)]
      (y : SU2Rep.irreducibleLocus (FundamentalGroup.Concat S x))
      (ρ : FundamentalGroup.Concat S x →* Matrix.specialUnitaryGroup (Fin 2) ℂ),
      (∀ δ, SU2Rep.RepSpace.trace δ y.1 = (Matrix.trace (ρ δ).1).re) →
        ∃ T : (FundamentalGroup.Concat S x → SU2Rep.su2) →ₗ[ℝ] TangentSpace (𝓡 (6 * g - 6)) y,
          let Z := {u : FundamentalGroup.Concat S x → SU2Rep.su2 |
            ∀ γ δ, (u (γ * δ)).1 = (u γ).1 + (ρ γ).1 * (u δ).1 * (ρ γ)⁻¹.1}
          Set.SurjOn T Z Set.univ ∧ ∀ u ∈ Z,
            (T u = 0 ↔ ∃ X : SU2Rep.su2, ∀ γ, (u γ).1 = (ρ γ).1 * X.1 * (ρ γ)⁻¹.1 - X.1) ∧
            ∀ δ, mfderiv (𝓡 (6 * g - 6)) 𝓘(ℝ, ℝ)
              (fun z : SU2Rep.irreducibleLocus (FundamentalGroup.Concat S x) =>
                SU2Rep.RepSpace.trace δ z.1) y (T u) =
                (Matrix.trace ((u δ).1 * (ρ δ).1)).re) ∧
    μ Set.univ < ⊤ ∧ μ ≠ 0 ∧
    (∀ f : S ≃ₜ S, oS.HomeomorphPreserves oS f → ∀ α β : MulAut (FundamentalGroup.Concat S x),
      MappingClassGroup.toOuterMulAut x (MappingClassGroup.mk f) = QuotientGroup.mk α →
      MappingClassGroup.toOuterMulAut x (MappingClassGroup.mk f) = QuotientGroup.mk β →
        ∀ w, (∃! z, SU2Rep.RepSpace.IsRestriction (α⁻¹ : MulAut _).toMonoidHom w z) ∧
          ∀ z, SU2Rep.RepSpace.IsRestriction (α⁻¹ : MulAut _).toMonoidHom w z →
            SU2Rep.RepSpace.IsRestriction (β⁻¹ : MulAut _).toMonoidHom w z) ∧
    (∀ f : S ≃ₜ S, oS.HomeomorphPreserves oS f → ∀ α : MulAut (FundamentalGroup.Concat S x),
      MappingClassGroup.toOuterMulAut x (MappingClassGroup.mk f) = QuotientGroup.mk α →
        ∀ A : Set (SU2Rep.RepSpace (FundamentalGroup.Concat S x)), MeasurableSet A →
          μ {z | ∃ w ∈ A, SU2Rep.RepSpace.IsRestriction (α⁻¹ : MulAut _).toMonoidHom w z} = μ A) ∧
    ∀ A : Set (SU2Rep.RepSpace (FundamentalGroup.Concat S x)), MeasurableSet A →
      (∀ f : S ≃ₜ S, oS.HomeomorphPreserves oS f → ∀ α : MulAut (FundamentalGroup.Concat S x),
        MappingClassGroup.toOuterMulAut x (MappingClassGroup.mk f) = QuotientGroup.mk α →
          {z | ∃ w ∈ A, SU2Rep.RepSpace.IsRestriction (α⁻¹ : MulAut _).toMonoidHom w z} = A) →
      μ A = 0 ∨ μ Aᶜ = 0 := by
  intro μ
  obtain ⟨a, b, hab⟩ := exists_isStandardGenerators_concat hS x
  obtain ⟨h0, htop⟩ := liouvilleMeasure_univ_pos hab hg
  have hc : ENNReal.ofReal ((4 * Real.pi ^ 2) ^ (3 * g - 3)) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    positivity
  refine ⟨SU2Rep.isIrreducible_iff_forall_conj, hab.isOpen_irreducibleLocus,
    hab.dense_irreducibleLocus hg, hab.hasTraceCharts, fun _ hρ => hab.h1_eq hρ,
    fun y ρ hy => exists_tangentMap hab.hasTangentCharts y ρ hy, ?_, ?_,
    fun f _ α β hα hβ w => restriction_wellDefined α β (hα.symm.trans hβ) w,
    fun f _ α _ A _ => ?_, fun A hA hAinv => ?_⟩
  · simpa [μ, lt_top_iff_ne_top] using ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop
  · intro hμ
    have := congrArg (fun m : Measure _ => m Set.univ) hμ
    simp only [μ, Measure.coe_zero, Pi.zero_apply, Measure.smul_apply, smul_eq_mul,
      mul_eq_zero, hc, h0, or_self] at this
  · obtain ⟨Φ, hΦ⟩ := SU2Rep.exists_homeomorph_comp α⁻¹
    rw [SU2Rep.setOf_isRestriction_eq_image α⁻¹ hΦ]
    simp only [μ, Measure.smul_apply]
    rw [hab.measure_image_comp_liouvilleMeasure α⁻¹ hΦ]
  · have hsq : ∀ (α : MulAut (FundamentalGroup.Concat S x))
        (ρ : FundamentalGroup.Concat S x →* Matrix.specialUnitaryGroup (Fin 2) ℂ),
        SU2Rep.RepSpace.mk (ρ.comp (α * α).toMonoidHom) ∈ A ↔ SU2Rep.RepSpace.mk ρ ∈ A := by
      intro α ρ
      obtain ⟨f, hf, hfα⟩ := exists_homeomorphPreserves_eq_mul_self oS hS (by omega) x α⁻¹
      have h := hAinv f hf _ hfα
      obtain ⟨Φ, hΦ⟩ := SU2Rep.exists_homeomorph_comp (α * α)
      rw [show (α⁻¹ * α⁻¹)⁻¹ = α * α by simp, SU2Rep.setOf_isRestriction_eq_image _ hΦ] at h
      rw [← hΦ]
      conv_lhs => rw [← h]
      exact Φ.injective.mem_set_image
    simp only [μ, Measure.smul_apply, smul_eq_mul, mul_eq_zero, hc, false_or]
    exact hab.null_or_conull_of_forall_mulAut_sq hA hsq

end Goldman
