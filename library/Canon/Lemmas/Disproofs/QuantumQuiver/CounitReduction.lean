/-
The reduction of the quantum differential operators of one arrow at the counit.
-/
import Canon.Lemmas.ShortProofs.QuiverReduction.FrobeniusVariety
import Canon.Lemmas.ShortProofs.QuiverReductionTests.SheafEmpty
import Canon.Lemmas.ShortProofs.QuiverReductionTests.SheafExample

/-!
# One arrow between lines: the reduction at the counit is zero

Take one arrow between two lines and `θ = (1, -1)`.  Over `1` the multiplicative quiver variety is
one point and that point is stable.  The two quantum moment maps of the algebra of differential
operators multiply to `q²`, so at scalars with another product, as at the counit, the left ideal
that they generate is everything.  The sheaf of algebras is then zero, and zero is not an Azumaya
algebra at a point: scalars with product one do not do for the Azumaya property at the stable
points, nor do arbitrary non-zero ones.

## Main results

* `Disproofs.QuantumQuiver.arrow_momentIdeal_eq_top`: the left ideal is everything.
* `Disproofs.QuantumQuiver.arrow_not_isAzumayaOn`: the sheaf is not Azumaya on the stable
  locus.
* `Disproofs.QuantumQuiver.exists_not_isAzumayaOn_counit`: the same at the counit, with a
  stable point and the sheaf.
-/

noncomputable section

open QuantumGroup AlgebraicGeometry SourceTargetQuiver CategoryTheory Opposite
  ShortProofs.AlgebraSheaf ShortProofs.QuiverSections ShortProofs.QuiverReductionTests

namespace Disproofs.QuantumQuiver

variable {q : ℂˣ} {ℓ : ℕ}

/-- At scalars whose product is not `q²` the quantum moment ideal of one arrow between lines is
everything. -/
theorem arrow_momentIdeal_eq_top (ξ : Fin 2 → ℂ) (h : ξ 0 * ξ 1 ≠ (q : ℂ) ^ 2) :
    DetLocalizedQuantumQuiverAlgebra.momentIdeal q (parallelArrows 1) (fun _ => 1) ξ = ⊤ := by
  let D := DetLocalizedQuantumQuiverAlgebra q (parallelArrows 1) fun _ => 1
  let G := DetLocalizedQuantumQuiverAlgebra.gen q (parallelArrows 1) fun _ => 1
  let μ : Fin 2 → D := fun v =>
    DetLocalizedQuantumQuiverAlgebra.momentMap q (parallelArrows 1) (fun _ => 1) v 0 0
  let x : D := G (.inl 0) 0 0
  let y : D := G (.inr 0) 0 0
  let c : ℂ := q - ↑q⁻¹
  have hL := DetLocalizedQuantumQuiverAlgebra.isLocalizedFamily_gen (q := q)
    (Q := parallelArrows 1) (d := fun _ => 1)
  have hyx : y * x = (q : ℂ) ^ 2 • (x * y) + (q : ℂ) • 1 := by
    have h := congrArg ((q : ℂ) • ·) (congrFun (congrFun (hL.edge 0 (by simp)).dx
      ((0 : Fin 1), (0 : Fin 1))) ((0 : Fin 1), (0 : Fin 1)))
    simp [glRMatrix, Matrix.mul_apply, Fintype.sum_prod_type, Algebra.algebraMap_eq_smul_one,
      smul_smul, smul_add, QuiverFrobenius.flipMat] at h
    rw [pow_two]
    exact h
  have h1 : (1 + c • (x * y)) * μ 0 = 1 := by
    have h := congrFun (congrFun (hL.source_mul 0) (0 : Fin 1)) (0 : Fin 1)
    simpa [Matrix.mul_apply, sourceFactor, μ, DetLocalizedQuantumQuiverAlgebra.momentMap_eq,
      momentProduct, arrowMoment, atVertexMatrix, x, y, G, c] using h
  have h2 : μ 1 = (q : ℂ) ^ 2 • (1 + c • (x * y)) := by
    have hc : c * (q : ℂ) = (q : ℂ) ^ 2 - 1 := by rw [sub_mul, Units.inv_mul, pow_two]
    have : μ 1 = 1 + c • (y * x) := by
      simp [μ, DetLocalizedQuantumQuiverAlgebra.momentMap_eq, momentProduct, arrowMoment,
        atVertexMatrix, targetFactor, Matrix.mul_apply, x, y, G, c]
    rw [this, hyx]
    match_scalars
    all_goals first | linear_combination hc | ring
  have hJ : ∀ v, μ v - ξ v • 1 ∈
      DetLocalizedQuantumQuiverAlgebra.momentIdeal q (parallelArrows 1) (fun _ => 1) ξ := fun v =>
    Ideal.subset_span ⟨v, (0 : Fin 1), (0 : Fin 1), by simp [μ]⟩
  have h3 := Ideal.add_mem _ (Ideal.mul_mem_left _ (μ 1) (hJ 0))
    (Ideal.mul_mem_left _ (ξ 0 • 1) (hJ 1))
  refine Ideal.eq_top_of_isUnit_mem _ h3 ?_
  have hu := (isUnit_iff_ne_zero.2 (sub_ne_zero.2 h.symm)).map (algebraMap ℂ D)
  rw [Algebra.algebraMap_eq_smul_one] at hu
  convert hu using 1
  have h4 : μ 1 * μ 0 = (q : ℂ) ^ 2 • 1 := by rw [h2, smul_mul_assoc, h1]
  simp only [mul_sub, smul_one_mul, mul_smul_comm, mul_one, smul_smul]
  rw [h4, sub_add_sub_cancel, mul_comm (ξ 1)]
  simp only [Algebra.smul_def, mul_one, ← map_sub]

variable {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [Fintype Q.I₀] [LinearOrder Q.I₁]
  [Fintype Q.I₁] {d : Q.I₀ → ℕ} {ξ : Q.I₀ → ℂˣ} {θ : Q.I₀ → ℤ}

omit [Fintype Q.I₀] in
/-- Where the quantum moment ideal is everything, the sheaf of algebras has no sections but zero. -/
theorem subsingleton_sections_of_eq_top (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ)
    (h : reductionIdeal (Q := Q) (d := d) q ξ = ⊤) {m : ℕ}
    (f : (FramedCoordinateRing.action Q d).semiInvariants (reductionFibre ℓ ξ) θ m) :
    Subsingleton (FrobeniusSections hℓ hℓ1 hq ξ θ f) := by
  have h1 : localizedIdeal (frobeniusImage hℓ hℓ1 hq ξ θ f) (reductionIdeal q ξ) = ⊤ := by
    refine (Ideal.eq_top_iff_one _).2 (Submodule.subset_span ⟨1, h ▸ trivial, ?_⟩)
    simp
  have : Subsingleton (CentralLocalization (frobeniusImage hℓ hℓ1 hq ξ θ f) ⧸
      localizedIdeal (frobeniusImage hℓ hℓ1 hq ξ θ f) (reductionIdeal q ξ)) :=
    Submodule.Quotient.subsingleton_iff.2 h1
  have : Subsingleton (Module.End (CentralLocalization (frobeniusImage hℓ hℓ1 hq ξ θ f))
      (CentralLocalization (frobeniusImage hℓ hℓ1 hq ξ θ f) ⧸
        localizedIdeal (frobeniusImage hℓ hℓ1 hq ξ θ f) (reductionIdeal q ξ)))ᵐᵒᵖ :=
    MulOpposite.unop_injective.subsingleton
  exact inferInstanceAs (Subsingleton (frobeniusFractions hℓ hℓ1 hq ξ θ f))

/-- **The reduction of one arrow need not be Azumaya at the stable points.**  Let `ξ ^ ℓ = 1`, so
that the variety for `θ = (1, -1)` is one stable point.  Unless `ξ₀ ξ₁ = q²` the sheaf of algebras
attached to the reduction is zero there, so not Azumaya. -/
theorem arrow_not_isAzumayaOn (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ)
    (ξ : Fin 2 → ℂˣ) (hξ : ∀ v, ξ v ^ ℓ = 1) (hne : ξ 0 * ξ 1 ≠ q ^ 2)
    (A : TopCat.Sheaf RingCat (frobeniusVariety (parallelArrows 1) (fun _ => 1)
      (fun v => (ξ v : ℂ) ^ ℓ) (![1, -1] : Fin 2 → ℤ)))
    (ι : (frobeniusVariety (parallelArrows 1) (fun _ => 1)
      (fun v => (ξ v : ℂ) ^ ℓ) (![1, -1] : Fin 2 → ℤ)).ringCatSheaf ⟶ A)
    (hA : IsFrobeniusReductionSheaf (Q := parallelArrows 1) (d := fun _ => 1) hℓ hℓ1 hq ξ
      (![1, -1] : Fin 2 → ℤ) A ι) :
    ¬ IsAzumayaOn A ι (frobeniusStableLocus (parallelArrows 1) (fun _ => 1) (fun v => (ξ v : ℂ) ^ ℓ)
      (![1, -1] : Fin 2 → ℤ)) := by
  rintro ⟨hc, -, haz⟩
  obtain ⟨-, ⟨P⟩, hf⟩ := variety_arrow ℓ ξ hξ
  obtain ⟨-, e, -⟩ := hA
  have hne' : (ξ 0 : ℂ) * ξ 1 ≠ (q : ℂ) ^ 2 := by exact_mod_cast hne
  have hsec := subsingleton_sections_of_eq_top hℓ hℓ1 hq
    (arrow_momentIdeal_eq_top (fun v => (ξ v : ℂ)) hne') (coordClass ℓ ξ (0 : Fin 1))
  have hA0 := (e 1 (coordClass ℓ ξ (0 : Fin 1)) one_pos).injective.subsingleton
  have haff : IsAffineOpen (basicLocus (coordClass ℓ ξ (0 : Fin 1))) :=
    Proj.isAffineOpen_basicOpen _ _ (GlModuleAlgebra.homogeneous_mem _ _ _ _ _) one_pos
  have haz' := haz ⟨_, haff⟩ (by rw [(stableLocus_arrow hξ).1]; exact le_top)
  let _ := sectionsAlgebra A ι hc (basicLocus (coordClass ℓ ξ (0 : Fin 1)))
  have : Nonempty (basicLocus (coordClass ℓ ξ (0 : Fin 1))) := ⟨⟨P, hf ▸ trivial⟩⟩
  obtain ⟨a, b, hab⟩ := exists_pair_ne Γ(frobeniusVariety (parallelArrows 1)
    (fun _ => 1) (fun v => (ξ v : ℂ) ^ ℓ) (![1, -1] : Fin 2 → ℤ),
    basicLocus (coordClass ℓ ξ (0 : Fin 1)))
  exact hab (haz'.toFaithfulSMul.eq_of_smul_eq_smul fun c => Subsingleton.elim _ _)

/-- **At the counit the Azumaya property fails.**  For one arrow between lines, `ξ = 1` and
`θ = (1, -1)` the variety is not empty, all its points are stable, and the sheaf of algebras
attached to the reduction exists but is not Azumaya there. -/
theorem exists_not_isAzumayaOn_counit (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    (hq : IsPrimitiveRoot (q : ℂ) ℓ) :
    let ξ : Fin 2 → ℂˣ := 1
    let M := frobeniusVariety (parallelArrows 1) (fun _ => 1)
      (fun v => (ξ v : ℂ) ^ ℓ) (![1, -1] : Fin 2 → ℤ)
    let Ms : M.Opens := frobeniusStableLocus (parallelArrows 1) (fun _ => 1)
      (fun v => (ξ v : ℂ) ^ ℓ) (![1, -1] : Fin 2 → ℤ)
    Nonempty M ∧ Ms = ⊤ ∧ ∃ (A : TopCat.Sheaf RingCat M) (ι : M.ringCatSheaf ⟶ A),
      IsFrobeniusReductionSheaf (Q := parallelArrows 1) (d := fun _ => 1) hℓ hℓ1 hq ξ
        (![1, -1] : Fin 2 → ℤ) A ι ∧ ¬ IsAzumayaOn A ι Ms := by
  intro ξ M Ms
  have hξ : ∀ v, ξ v ^ ℓ = 1 := fun v => one_pow ℓ
  have hne : ξ 0 * ξ 1 ≠ q ^ 2 := fun h => by
    have h2 : (q : ℂ) ^ 2 = 1 := by simpa [ξ] using congrArg Units.val h.symm
    have h3 := Nat.le_of_dvd two_pos (hq.dvd_of_pow_eq_one 2 h2)
    obtain ⟨k, hk⟩ := hℓ
    lia
  obtain ⟨A, ι, hA⟩ := exists_isReductionSheaf (Q := parallelArrows 1) (d := fun _ => 1)
    (hℓ := hℓ) (hℓ1 := hℓ1) (hq := hq) (ξ := ξ) (θ := (![1, -1] : Fin 2 → ℤ))
  exact ⟨(variety_arrow ℓ ξ hξ).2.1, (stableLocus_arrow hξ).1, A, ι, hA,
    arrow_not_isAzumayaOn hℓ hℓ1 hq ξ hξ hne A ι hA⟩

end Disproofs.QuantumQuiver

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
