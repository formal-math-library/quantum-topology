import Canon.Lemmas.SU2Rep.LocusDimension

/-!
# The dimension of the cohomology of a surface group in `su(2)`

Goldman computes the dimension of the crossed homomorphisms of the fundamental group `π` of a
closed oriented surface of genus `g` at *every* representation `ρ`, in a Lie group `G` whose Lie
algebra has an invariant non-degenerate form: it is `(2 g - 1) dim G + dim ζ(ρ)`, where `ζ(ρ)` is
the centraliser of the image of `ρ`.  Here this is proved for `G = SU(2)` and the definitions
`SU2Rep.cocycles`, `SU2Rep.h0` and `SU2Rep.h1` of the library.

## Main statements

* `Checks.SurfaceCohomology.finrank_range_relatorDiff_add`: the differential of the relator at `ρ`
  has rank `3 - h⁰(ρ)`.
* `Checks.SurfaceCohomology.finrank_cocycles_add_three`: `dim Z¹ + 3 = 6 g + h⁰(ρ)`.
* `Checks.SurfaceCohomology.h1_add_six`: `h¹(ρ) + 6 = 6 g + 2 h⁰(ρ)`.
-/

open Matrix SU2Rep

namespace Checks.SurfaceCohomology

/-- The differential at `ρ` of the relator of a surface group has rank `3 - h⁰(ρ)`: for the trace
form its image is the orthogonal complement of the invariants of `ρ`. -/
theorem finrank_range_relatorDiff_add {g : ℕ}
    (ρ : FreeGroup (Fin g ⊕ Fin g) →* specialUnitaryGroup (Fin 2) ℂ) :
    Module.finrank ℝ (LinearMap.range (relatorDiff ρ)) + h0 ρ = 3 := by
  -- the functional `z ↦ ∑ t, z t * X t`, where `X t` are the coordinates of `X`
  let Ψ : invariants ρ →ₗ[ℝ] Module.Dual ℝ (Fin 3 → ℝ) :=
    (Fintype.linearCombination ℝ (fun t : Fin 3 => (LinearMap.proj t : (Fin 3 → ℝ) →ₗ[ℝ] ℝ))) ∘ₗ
      LinearMap.pi su2CoordLin ∘ₗ (invariants ρ).subtype
  have hΨ : ∀ X z, Ψ X z = su2CoordLin 0 X.1 * z 0 + su2CoordLin 1 X.1 * z 1 +
      su2CoordLin 2 X.1 * z 2 := by
    intro X z
    simp [Ψ, Fintype.linearCombination_apply, Fin.sum_univ_three]
  have hinj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro X hX
    refine Subtype.ext (eq_zero_of_su2CoordLin_eq_zero X.2.1 fun t => ?_)
    have h := LinearMap.congr_fun hX (Pi.single t 1)
    rw [hΨ] at h
    fin_cases t <;> simpa using h
  have hrange : LinearMap.range Ψ = (LinearMap.range (relatorDiff ρ)).dualAnnihilator := by
    ext f
    rw [Submodule.mem_dualAnnihilator]
    constructor
    · rintro ⟨X, rfl⟩ z ⟨ξ, rfl⟩
      have h1 := re_trace_mul_freeCocycle_commutatorProd ρ X.1 (su2Family (Fin g ⊕ Fin g) ξ)
      have h2 : ∀ x, (ρ x)⁻¹.1 * X.1 * (ρ x).1 - X.1 = 0 := by
        intro x
        have := X.2.2 x⁻¹
        rw [map_inv, inv_inv] at this
        rw [this, sub_self]
      simp only [h2, zero_mul, trace_zero, Complex.zero_re] at h1
      have h3 := freeCocycle_mem_su2 ρ (su2Family_mem ξ)
        (commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j))
          (fun j : Fin g => FreeGroup.of (Sum.inr j)) g)
      rw [← su2Mat_su2CoordLin X.2.1, ← su2Mat_su2CoordLin h3, re_trace_su2Mat_mul] at h1
      have h4 : foxSum (fun j : Fin g => (FreeGroup.of (Sum.inl j) : FreeGroup (Fin g ⊕ Fin g)))
          (fun j : Fin g => FreeGroup.of (Sum.inr j)) (fun _ _ => 0) = 0 := by
        simp [foxSum]
      rw [h4] at h1
      rw [hΨ, relatorDiff_apply, relatorDiff_apply, relatorDiff_apply]
      linarith
    · intro hf
      set c : Fin 3 → ℝ := fun t => f fun j => if t = j then 1 else 0 with hc
      have hfc : ∀ z : Fin 3 → ℝ, f z = c 0 * z 0 + c 1 * z 1 + c 2 * z 2 := by
        intro z
        rw [LinearMap.pi_apply_eq_sum_univ f z, Fin.sum_univ_three]
        simp only [smul_eq_mul, hc]
        ring
      have hX : su2Mat (c 0) (c 1) (c 2) ∈ invariants ρ := by
        apply mem_invariants_of_re_trace_freeCocycle_eq_zero ρ (su2Mat_mem _ _ _)
        intro ξ hξ
        have e1 : su2Family (Fin g ⊕ Fin g) (fun p => su2CoordLin p.2 (ξ p.1)) = ξ := by
          funext i
          rw [su2Family_apply]
          exact su2Mat_su2CoordLin (hξ i)
        have h1 := hf _ ⟨fun p => su2CoordLin p.2 (ξ p.1), rfl⟩
        rw [hfc] at h1
        simp only [relatorDiff_apply, e1] at h1
        have hZ := freeCocycle_mem_su2 ρ hξ
          (commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j))
            (fun j : Fin g => FreeGroup.of (Sum.inr j)) g)
        rw [← su2Mat_su2CoordLin hZ, re_trace_su2Mat_mul]
        linarith
      refine ⟨⟨_, hX⟩, LinearMap.ext fun z => ?_⟩
      rw [hΨ, hfc z]
      simp only [su2CoordLin_su2Mat c]
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range (relatorDiff ρ))
  rw [← hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun] at h
  exact h

/-- **Goldman's dimension formula** for `SU(2)`.  At every representation `ρ` of a surface group of
genus `g` the crossed homomorphisms form a space of dimension `3 (2 g - 1) + h⁰(ρ)`. -/
theorem finrank_cocycles_add_three {Γ : Type*} [Group Γ] {g : ℕ}
    {a b : Fin g → Γ} (hab : IsStandardGenerators a b)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    Module.finrank ℝ (cocycles ρ) + 3 = 6 * g + h0 ρ := by
  set π : FreeGroup (Fin g ⊕ Fin g) →* Γ := FreeGroup.lift (Sum.elim a b)
  have hgen : Subgroup.closure (Set.range (Sum.elim a b)) = ⊤ := by
    rw [← MonoidHom.range_eq_top.2 hab.1, FreeGroup.range_lift_eq_closure]
  -- the coordinates of the values on the generators
  let Φ : cocycles ρ →ₗ[ℝ] ((Fin g ⊕ Fin g) × Fin 3 → ℝ) :=
    LinearMap.pi fun p => su2CoordLin p.2 ∘ₗ
      LinearMap.proj (R := ℝ) (φ := fun _ : Γ => Matrix (Fin 2) (Fin 2) ℂ)
        (Sum.elim a b p.1) ∘ₗ (cocycles ρ).subtype
  have hval : ∀ f : cocycles ρ,
      su2Family (Fin g ⊕ Fin g) (Φ f) = fun k => f.1 (Sum.elim a b k) := fun f =>
    funext fun k => su2Mat_su2CoordLin (f.2.1 _)
  have hinj : Function.Injective Φ := by
    intro f f' h
    refine cocyclesEval_injective ρ hgen (funext fun k => Subtype.ext ?_)
    have e := congrArg (fun ξ => su2Family (Fin g ⊕ Fin g) ξ k) h
    simp only [hval] at e
    exact e
  have hrange : LinearMap.range Φ = LinearMap.ker (relatorDiff (ρ.comp π)) := by
    ext ξ
    rw [LinearMap.mem_ker]
    constructor
    · rintro ⟨f, rfl⟩
      funext t
      rw [relatorDiff_apply, hval,
        ((hab.exists_mem_cocycles_iff ρ _).1 ⟨f.1, f.2, fun _ => rfl⟩).2, map_zero]
      rfl
    · intro hξ
      obtain ⟨f, hf, hfX⟩ := (hab.exists_mem_cocycles_iff ρ _).2 ⟨su2Family_mem ξ,
        eq_zero_of_su2CoordLin_eq_zero (freeCocycle_mem_su2 _ (su2Family_mem ξ) _)
          fun t => congrFun hξ t⟩
      exact ⟨⟨f, hf⟩, funext fun p => (congrArg (su2CoordLin p.2) (hfX p.1)).trans
        (su2CoordLin_su2Family ξ p.1 p.2)⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker (relatorDiff (ρ.comp π))
  have h2 := finrank_range_relatorDiff_add (ρ.comp π)
  rw [h0, invariants_comp_of_surjective ρ π hab.1, ← h0] at h2
  rw [← hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card] at h1
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] at h1
  omega

/-- The first cohomology of a surface group of genus `g` in `su(2)`, twisted by any representation
`ρ`, has dimension `6 g - 6 + 2 h⁰(ρ)`. -/
theorem h1_add_six {Γ : Type*} [Group Γ] {g : ℕ} {a b : Fin g → Γ}
    (hab : IsStandardGenerators a b) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    h1 ρ + 6 = 6 * g + 2 * h0 ρ := by
  have := hab.finite_cocycles ρ
  have h2 := h1_add_three ρ
  have h3 := finrank_cocycles_add_three hab ρ
  omega

end Checks.SurfaceCohomology
