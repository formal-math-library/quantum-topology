/-
Tests for symplectic structures on spaces of classes of representations.
-/
import Canon.Lemmas.FurtherTheorems.GoldmanNaturality.ClassForm
import Canon.Lemmas.FurtherTheorems.GoldmanNaturality.QuotientSymplectic
import Canon.Lemmas.FurtherTheorems.GoldmanNaturality.UnitsExamples
import Canon.FurtherTheorems.GoldmanNaturality.SymplecticStructure

/-!
# Tests for `FurtherTheorems.GoldmanNaturality.IsSymplecticStructure`

* The cup product pairing of a closed oriented surface is a symplectic structure, and so is the
  standard area form on the representations of `ℤ × ℤ` in the real units.
* Conjugate representations have the same form, and on a manifold of classes the structure is a
  symplectic form.
* The zero form, any form on the representations of `ℤ` in the real units, a form that is not closed
  and a form that is not continuous are no symplectic structures.
-/

noncomputable section

namespace FurtherTheorems.GoldmanNaturality.SymplecticStructureSanity

open Filter Goldman Goldman.TorusLog groupCohomology
open scoped Manifold ContDiff Topology

/-- **Goldman's example.**  For a closed oriented surface the cup product on the fundamental class,
with a nondegenerate invariant form as pairing of the coefficients, is a symplectic structure. -/
theorem isSymplecticStructure_surface {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    (oS : Manifold.Orientation (𝓡 2) S) {g : ℕ} (hS : Surface.IsOfType S g 0 0) (hg : 1 ≤ g) {x : S}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {G : Type}
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (B : LieGroup.OrthogonalStructure 𝓘(ℝ, E) G)
    {c : (FundamentalGroup S x)ᵐᵒᵖ × (FundamentalGroup S x)ᵐᵒᵖ →₀ ℤ}
    (hc : IsFundamentalGroupCycle oS x c) :
    IsSymplecticStructure 𝓘(ℝ, E) fun (φ : (FundamentalGroup S x)ᵐᵒᵖ →* G) u v =>
      cupPairing 𝓘(ℝ, E) B.form φ c u v :=
  isSymplecticStructure_of_isFundamentalGroupCycle hS hg B hc

section General

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] {π : Type} [Group π]
  {σ : (π →* G) → (π → GroupLieAlgebra I G) → (π → GroupLieAlgebra I G) → ℝ}

/-- Conjugation carries the form at a representation to the form at its conjugate. -/
theorem apply_conj (h : IsSymplecticStructure I σ) (k : G) (φ : π →* G)
    (u v : cocycles₁ (Rep.of ((LieGroup.adRepresentation I G).comp φ)))
    (u' v' : cocycles₁ (Rep.of ((LieGroup.adRepresentation I G).comp
      ((MulAut.conj k).toMonoidHom.comp φ))))
    (hu : ∀ γ, u' γ = LieGroup.adRepresentation I G k (u γ))
    (hv : ∀ γ, v' γ = LieGroup.adRepresentation I G k (v γ)) :
    σ ((MulAut.conj k).toMonoidHom.comp φ) u' v' = σ φ u v :=
  tendsto_nhds_unique (h.tendsto (fun _ => k) (fun _ => φ) _ (fun _ => u) (fun _ => v) u' v'
    (fun _ => tendsto_const_nhds) (fun γ => (hu γ).symm ▸ tendsto_const_nhds)
    fun γ => (hv γ).symm ▸ tendsto_const_nhds) tendsto_const_nhds

end General

/-- **The smooth part.**  On a manifold of classes of representations of the group of a closed
surface, all with central infinitesimal centralisers, the structure is a symplectic form. -/
theorem exists_symplecticForm_quotient {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {G : Type} [TopologicalSpace G] [ChartedSpace E G] [Group G]
    [LieGroup 𝓘(ℝ, E) ∞ G] {π : Type} [Group π] {g : ℕ} (e : π ≃* SurfaceGroup g)
    (B : LieGroup.OrthogonalStructure 𝓘(ℝ, E) G)
    {σ : (π →* G) → (π → GroupLieAlgebra 𝓘(ℝ, E) G) → (π → GroupLieAlgebra 𝓘(ℝ, E) G) → ℝ}
    (h : IsSymplecticStructure 𝓘(ℝ, E) σ) {d : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M] [T2Space M]
    {U : Set (π →* G)} (hU : U ⊆ minimalInfinitesimalCentralizer 𝓘(ℝ, E) G π) {p : U → M}
    {Θ : ∀ φ : U, H1 (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp φ.1)) ≃ₗ[ℝ]
      TangentSpace (𝓡 d) (p φ)} (hΘ : IsTangentIdentification 𝓘(ℝ, E) (𝓡 d) U p Θ) :
    ∃ τ : SymplecticForm (𝓡 d) M, ∀ (φ : U)
      (u v : cocycles₁ (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp φ.1))),
        τ.toFun (p φ) ![Θ φ (H1π _ u), Θ φ (H1π _ v)] = σ φ.1 u v :=
  exists_symplecticForm e B hU h hΘ

section Torus

/-- **The torus.**  On the representations of `ℤ × ℤ` in the real units the form `dx ∧ dy`, in the
logarithms of the values at the generators, is a symplectic structure. -/
theorem isSymplecticStructure_torus : IsSymplecticStructure 𝓘(ℝ, ℝ) fun (_ : Z2 →* ℝˣ) u v =>
    @id ℝ (u genA) * @id ℝ (v genB) - @id ℝ (u genB) * @id ℝ (v genA) where
  exists_form φ := by
    obtain ⟨β, h1, h2, h3⟩ := exists_bilinForm_pairSum φ (ι := Unit) (m := fun _ => 1)
      (fun _ => one_ne_zero) (a := fun _ => genA) (b := fun _ => genB) (x := fun _ => winding 0)
      (y := fun _ => winding 1) (fun _ => winding_mul 0) (fun _ => winding_mul 1)
      (by simp [winding]) (by simp [winding]) (by simp [winding]) (by simp [winding])
      fun f hf h => additive_torus_eq_zero hf (h ()).1 (h ()).2
    exact ⟨β, h1, h2, fun u v => (h3 u v).trans ((pairSum_apply _ _ _ _ _).trans (by
      rw [Fintype.sum_unique, one_mul]
      rfl))⟩
  tendsto k φ φ₀ u v u₀ v₀ _ hu hv := by
    have hu' (γ) : Tendsto (fun n => @id ℝ (u n γ)) atTop (𝓝 (u₀ γ)) :=
      (hu γ).congr fun n => ad_eq (k n) _
    have hv' (γ) : Tendsto (fun n => @id ℝ (v n γ)) atTop (𝓝 (v₀ γ)) :=
      (hv γ).congr fun n => ad_eq (k n) _
    exact ((hu' genA).mul (hv' genB)).sub ((hu' genB).mul (hv' genA))
  closed n V ψ hV hψ := exists_closed_pair (mul_comm genA genB) hV hψ

/-- The form zero on a torus is degenerate. -/
theorem not_isSymplecticStructure_zero :
    ¬ IsSymplecticStructure 𝓘(ℝ, ℝ) fun (_ : Z2 →* ℝˣ) _ _ => 0 := fun h => by
  obtain ⟨β, -, hβ, h0⟩ := h.exists_form 1
  obtain ⟨u, hu⟩ := exists_cocycle_units (1 : Z2 →* ℝˣ) (winding_mul 0)
  have h1 := (H1π_units_eq_zero_iff 1 u).1 (hβ.1 _ fun ξ => by
    obtain ⟨v, rfl⟩ := (ModuleCat.epi_iff_surjective (H1π (unitsCoeff 1))).1 inferInstance ξ
    exact h0 u v) genA
  rw [hu] at h1
  simp [winding] at h1

/-- **Odd dimension.**  The representations of `ℤ` in the real units have one-dimensional tangent
spaces, so they carry no symplectic structure. -/
theorem not_isSymplecticStructure_int
    (σ : (Multiplicative ℤ →* ℝˣ) → (Multiplicative ℤ → GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) →
      (Multiplicative ℤ → GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) → ℝ) : ¬ IsSymplecticStructure 𝓘(ℝ, ℝ) σ :=
  fun h => by
  obtain ⟨β, ha, hβ, -⟩ := h.exists_form 1
  obtain ⟨u, hu⟩ := exists_cocycle_units (1 : Multiplicative ℤ →* ℝˣ)
    (f := fun γ => (γ.toAdd : ℝ)) fun γ δ => by simp
  have h1 := (H1π_units_eq_zero_iff 1 u).1 (hβ.1 _ fun ξ => by
    obtain ⟨v, rfl⟩ := (ModuleCat.epi_iff_surjective (H1π (unitsCoeff 1))).1 inferInstance ξ
    have hv : v = (@id ℝ (v (Multiplicative.ofAdd 1))) • u := Subtype.ext (funext fun γ => by
      have h2 := additive_zpow (cocycle_units_mul 1 v) (Multiplicative.ofAdd 1) γ.toAdd
      rw [← ofAdd_zsmul, zsmul_one] at h2
      refine h2.trans ((mul_comm _ _).trans ?_)
      exact congrArg (fun z : ℝ => @id ℝ (v (Multiplicative.ofAdd 1)) * z) (hu γ).symm)
    rw [hv, map_smul, map_smul, ha, smul_zero]) (Multiplicative.ofAdd 1)
  rw [hu] at h1
  simp at h1

/-- **Closedness.**  A nondegenerate form whose coefficient at one torus depends on the other torus
is not closed. -/
theorem not_isSymplecticStructure_scaled :
    ¬ IsSymplecticStructure 𝓘(ℝ, ℝ) scaledPairing := fun h => by
  let z : Fin 4 → Z2 × Z2 → ℝ := ![fun γ => winding 0 γ.1, fun γ => winding 1 γ.1,
    fun γ => winding 0 γ.2, fun γ => winding 1 γ.2]
  have hz (i : Fin 4) (γ δ : Z2 × Z2) : z i (γ * δ) = z i γ + z i δ := by
    fin_cases i
    exacts [winding_mul 0 γ.1 δ.1, winding_mul 1 γ.1 δ.1, winding_mul 0 γ.2 δ.2,
      winding_mul 1 γ.2 δ.2]
  obtain ⟨η, hη, hd, hv⟩ := h.closed 4 Set.univ (linRep hz) isOpen_univ
    fun γ => (contMDiff_linRep hz γ).contMDiffOn
  have hval (y v w : EuclideanSpace ℝ (Fin 4)) : η y ![v, w] =
      Real.exp (y 2) ^ 2 * (v 0 * w 1 - v 1 * w 0) + (v 2 * w 3 - v 3 * w 2) := by
    rw [hv y trivial, scaledPairing, areaPairing]
    simp only [velocity_linRep, linRep_apply]
    simp [Fin.sum_univ_four, z, winding]
  have hexp : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 4) => Real.exp (y 2) ^ 2) 0
      (EuclideanSpace.single 2 1) = 2 := by
    have h2 := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).hasFDerivAt (x := 0)).exp.pow 2
    exact (DFunLike.congr_fun h2.fderiv _).trans (by simp)
  have h0 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 4) => Real.exp (y 2) ^ 2) 0
      (EuclideanSpace.single 2 1) = 0 := by
    simpa [extDeriv_apply_cyclic ((hη.contDiffAt univ_mem).differentiableAt (by simp)), hval] using
      DFunLike.congr_fun (hd 0 trivial) ![EuclideanSpace.single 2 1, EuclideanSpace.single 0 1,
        EuclideanSpace.single 1 1]
  exact two_ne_zero (hexp.symm.trans h0)

/-- **Continuity.**  A form that jumps at the trivial representation is no symplectic structure. -/
theorem not_isSymplecticStructure_jump :
    ¬ IsSymplecticStructure 𝓘(ℝ, ℝ) jumpPairing := fun h => by
  choose u hu using fun (φ : Z2 × Signs →* ℝˣ) => exists_cocycle_units φ
    (f := fun γ => winding 0 γ.1) fun γ δ => winding_mul 0 γ.1 δ.1
  choose v hv using fun (φ : Z2 × Signs →* ℝˣ) => exists_cocycle_units φ
    (f := fun γ => winding 1 γ.1) fun γ δ => winding_mul 1 γ.1 δ.1
  have harea (φ : Z2 × Signs →* ℝˣ) : areaPairing (u φ) (v φ) = 1 := by
    rw [areaPairing, hu, hu, hv, hv]
    simp [winding]
  have h1 := h.tendsto 1 signRep 1 (fun n => u (signRep n)) (fun n => v (signRep n)) (u 1) (v 1)
    (fun γ => by simpa using tendsto_signRep γ)
    (fun γ => tendsto_const_nhds.congr fun n => (hu 1 γ).trans ((ad_eq _ _).trans (hu _ γ)).symm)
    (fun γ => tendsto_const_nhds.congr fun n => (hv 1 γ).trans ((ad_eq _ _).trans (hv _ γ)).symm)
  simp only [jumpPairing, harea, signRep_ne_one, if_false, MonoidHom.one_apply, implies_true,
    if_true, mul_one] at h1
  exact absurd (tendsto_nhds_unique h1 tendsto_const_nhds) (by norm_num)

end Torus

end FurtherTheorems.GoldmanNaturality.SymplecticStructureSanity

end
