/-
Contact forms with a linear Reeb flow near their short orbits.
-/
import Canon.Lemmas.EmbeddedContact.Flat.DisjointTubes
import Canon.Lemmas.EmbeddedContact.Flat.Gluing
import Canon.Lemmas.EmbeddedContact.Flat.LinearChange
import Canon.Lemmas.EmbeddedContact.Flat.NormalForm
import Canon.Lemmas.EmbeddedContact.Flat.SameOrbits
import Canon.Lemmas.EmbeddedContact.Flat.TubeExistence
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Contact forms with a linear Reeb flow near their short orbits

A contact form with nondegenerate Reeb dynamics can be changed near its finitely many short closed
orbits so that its Reeb flow is linear near them, in a normal form.  The short orbits stay the same.

## Main results

* `EmbeddedContact.Flat.exists_isContactTube_isNormalForm`: coordinates near an orbit with a
  quadratic part in normal form.
* `EmbeddedContact.Flat.exists_flattening`: the new contact forms.
-/

open Complex Filter Manifold3 Set Topology
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace EmbeddedContact.Flat

variable {H : ℝ × ℂ → ℝ}

/-- The quadratic part as a second derivative along a line. -/
theorem quadraticPart_eq_iteratedDeriv (hH : ContDiff ℝ ∞ H) (t : ℝ) (z : ℂ) :
    quadraticPart H (t, z) = iteratedDeriv 2 (fun s : ℝ => H (t, s • z)) 0 / 2 := by
  have h1 : ContDiff ℝ ∞ fun w => H (t, w) := hH.comp (contDiff_const.prodMk contDiff_id)
  have h2 := DFunLike.congr_fun ((ContinuousLinearMap.toSpanSingleton ℝ z).iteratedFDeriv_comp_right
    h1 0 (i := 2) (by simpa using WithTop.coe_le_coe.2 (le_top (a := (2 : ℕ∞))))) (fun _ => 1)
  rw [iteratedDeriv_eq_iteratedFDeriv]
  refine congrArg (· / 2) (Eq.trans ?_ h2.symm)
  simp

/-- The quadratic part after a linear change of coordinates. -/
theorem quadraticPart_linearChange (hH : ContDiff ℝ ∞ H) {K : ℝ × ℂ → ℝ} (hK : ContDiff ℝ ∞ K)
    {A A' : ℂ →L[ℝ] ℂ} {t : ℝ} (h : ∀ z, K (t, z) = H (t, A z) - ⟪I * A z, A' z⟫ / 2) (z : ℂ) :
    quadraticPart K (t, z) = quadraticPart H (t, A z) - ⟪I * A z, A' z⟫ / 2 := by
  have h1 : (fun s : ℝ => K (t, s • z)) =
      (fun s : ℝ => H (t, s • A z)) - fun s => s ^ 2 * (⟪I * A z, A' z⟫ / 2) := funext fun s => by
    rw [h, map_smul, map_smul, mul_smul_comm, real_inner_smul_left, real_inner_smul_right]
    exact congrArg (H (t, s • A z) - ·) (by ring)
  have h2 : ContDiff ℝ (2 : ℕ) fun s : ℝ => H (t, s • A z) :=
    (hH.comp (by fun_prop : ContDiff ℝ ∞ fun s : ℝ => (t, s • A z))).of_le
      (by simpa using WithTop.coe_le_coe.2 (le_top (a := (2 : ℕ∞))))
  have h3 (c : ℝ) : iteratedDeriv 2 (fun s : ℝ => s ^ 2 * c) 0 = 2 * c := by
    simp
  rw [quadraticPart_eq_iteratedDeriv hH, quadraticPart_eq_iteratedDeriv hK, h1,
    iteratedDeriv_sub h2.contDiffAt (by fun_prop), h3]
  ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {T ρ : ℝ} {Ψ : ℝ × ℂ → M}

/-- **Coordinates in normal form**: near a nondegenerate orbit there are coordinates in which the
linearised Reeb flow is in normal form. -/
theorem exists_isContactTube_isNormalForm [T2Space M] [CompactSpace M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) {γ : ℝ → M} (hγ : IsReebOrbit α γ T) :
    ∃ ρ Ψ H, IsContactTube α T ρ Ψ H ∧ (∀ t, Ψ (t, 0) = γ t) ∧
      ∃ B, IsNormalForm T B ∧ ∀ p, quadraticPart H p = ⟪p.2, B p.1 p.2⟫ / 2 := by
  obtain ⟨ρ, Ψ, H, h, hΨ⟩ := exists_isContactTube hα hn.choose_spec.1 hγ
  obtain ⟨Φ, hΦ0, hΦ⟩ := LinearEquationLine.exists_solution
    ((contDiff_hessian h.contDiff).continuous.const_smul I)
  obtain ⟨U, hU, hUp, hUd, B, hB, hUB⟩ := exists_isNormalForm hγ.1 (contDiff_hessian h.contDiff)
    (periodic_hessian h.periodic) (fun t v w => (inner_hessian_right h.contDiff t v w).symm) hΦ0 hΦ
    fun k hk v hv => h.eq_zero_of_isNondegenerateReeb hα hn hγ.1 hΦ0 (fun t v => by
      rw [gradient_quadraticPart h.contDiff]
      exact (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp_hasDerivAt t (hΦ t)) hk hv
  obtain ⟨ρ', h'⟩ := h.exists_comp hγ.1 hU hUp hUd
  refine ⟨ρ', _, _, h', fun t => ?_, B, hB, fun p => ?_⟩
  · rw [map_zero, hΨ]
  · have h1 : deriv U p.1 p.2 = I * hessian H p.1 (U p.1 p.2) - U p.1 (I * B p.1 p.2) :=
      eq_sub_of_add_eq (hUB p.1 p.2).symm
    rw [quadraticPart_linearChange (A := U p.1) (A' := deriv U p.1) h.contDiff h'.contDiff
        fun _ => rfl,
      quadraticPart_eq h.contDiff, h1, inner_sub_right, inner_I_mul_I_mul, inner_I_mul_map, hUd,
      one_mul, inner_I_mul_I_mul]
    ring

/-- **Flattenings**: a contact form with nondegenerate Reeb dynamics can be changed near its
finitely many short orbits so that the Reeb flow is linear near them, and the short orbits stay the
same. -/
theorem exists_flattening [T2Space M] [CompactSpace M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (L : ℝ) :
    ∃ (n : ℕ) (γ : Fin n → ℝ → M) (T ρ : Fin n → ℝ) (Ψ : Fin n → ℝ × ℂ → M)
      (H : Fin n → ℝ × ℂ → ℝ),
      (∀ i, IsReebOrbit α (γ i) (T i) ∧ T i < L ∧ (∀ t, Ψ i (t, 0) = γ i t) ∧
        IsContactTube α (T i) (ρ i) (Ψ i) (H i) ∧ ∃ B, IsNormalForm (T i) B ∧
          ∀ p, quadraticPart (H i) p = ⟪p.2, B p.1 p.2⟫ / 2) ∧
      (Pairwise fun i j => Disjoint (Ψ i '' {p | ‖p.2‖ < ρ i}) (Ψ j '' {p | ‖p.2‖ < ρ j})) ∧
      (∀ γ' T', IsReebOrbit α γ' T' → T' < L → ∃ i, range γ' = range (γ i)) ∧
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ α', IsContactForm o α' ∧
        (∀ i, IsContactTube α' (T i) (ρ i) (Ψ i) (flattened δ (H i))) ∧
        (∀ x, (∀ i, x ∉ Ψ i '' {p | ‖p.2‖ ≤ 2 * δ}) → α' x = α x) ∧
        ∀ γ' T', T' < L → (IsReebOrbit α' γ' T' ↔ IsReebOrbit α γ' T') := by
  obtain ⟨n, T, r, Ψ, H, -, h, hd, hL⟩ := exists_disjoint_tubes hα hn L
    (P := fun T _ H => ∃ B, IsNormalForm T B ∧ ∀ p, quadraticPart H p = ⟪p.2, B p.1 p.2⟫ / 2)
    fun γ T hγ => exists_isContactTube_isNormalForm hα hn hγ
  refine ⟨n, fun i t => Ψ i (t, 0), T, fun _ => r, Ψ, H, fun i =>
    ⟨(h i).1, (h i).2.1, fun _ => rfl, (h i).2.2.1, (h i).2.2.2⟩, hd, hL, ?_⟩
  filter_upwards [eventually_exists_isContactForm hα (fun i => (h i).1.1) (fun i => (h i).2.2.1) hd,
    eventually_isReebOrbit_iff hα hn (fun i => (h i).1.1) (fun i => (h i).2.2.1) hL]
    with δ ⟨α', h1, h2, h3⟩ h4
  exact ⟨α', h1, h2, h3, h4 α' h1 h2 h3⟩

end EmbeddedContact.Flat
