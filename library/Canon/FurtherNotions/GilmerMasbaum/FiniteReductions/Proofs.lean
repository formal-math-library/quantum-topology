/-
The quantum representations of surfaces with banded points modulo the powers of `1 - ζ`.
-/
import Canon.Bridge.Proofs.WRT.PointVectors
import Canon.Lemmas.RingTheory.Lattice.ReducedBasis
import Canon.Lemmas.RingTheory.Lattice.StableReduction
import Canon.Lemmas.StatementNotions.WRT.RibbonRepresentation
import Canon.Lemmas.WRT.IntegralResidueField
import Canon.FurtherNotions.GilmerMasbaum.FiniteReductions.Statements
import Canon.WRT.IntegralLattice.Proofs.Freeness
import Canon.WRT.IntegralLattice.Proofs.Invariance

/-!
# Reductions modulo the powers of `1 - ζ`

The extended mapping class group of a surface with coloured banded points acts by mapping cylinders
and keeps the free lattice of the surface, so it acts on the lattice modulo every power of `1 - ζ`.

## Main results

* `FurtherNotions.GilmerMasbaum.image_rationalForm_eq`: the representation keeps the rational form.
* `FurtherNotions.GilmerMasbaum.exists_reducedRepresentation_proved`: the theorem.
-/

open BordismB BordismB.ClosedOrientedManifold Set WRT WRT.PointStateSpace

noncomputable section

namespace FurtherNotions.GilmerMasbaum

/-- The quantum representation of a surface with banded points keeps the rational form. -/
theorem image_rationalForm_eq {p : ℕ} {A : ℂˣ} {S : ExtendedSurface} {P : BandedPoints S}
    {ρ : extendedMappingClassGroup P →* (PointStateSpace p A P ≃ₗ[ℂ] PointStateSpace p A P)}
    (hρ : StatementNotions.IsRibbonQuantumRepresentation p A P ρ) (φ : extendedMappingClassGroup P) :
    ρ φ '' (rationalForm p A P : Set (PointStateSpace p A P)) = rationalForm p A P := by
  have key : ∀ φ, ∀ x ∈ rationalForm p A P, ρ φ x ∈ rationalForm p A P := by
    rintro ⟨⟨f⟩, n⟩ x hx
    obtain ⟨g, hgP, hfg⟩ := StatementNotions.exists_isotopic_isCarried f
    rw [show ((Quot.mk _ f, n) : extendedMappingClassGroup P) = (StatementNotions.RibbonClass.mk g, n)
      from Prod.ext (Quot.sound hfg) rfl]
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h h' => ?_) (fun r _ _ h => ?_) hx
    · rintro _ ⟨F, rfl⟩
      exact Submodule.subset_span ⟨_, (StatementNotions.apply_mk_of_isCarried hgP (hρ g n) F).symm⟩
    · rw [map_add]
      exact add_mem h h'
    · rw [← LinearEquiv.coe_coe, LinearMap.map_smul_of_tower]
      exact Submodule.smul_mem _ r h
  refine Subset.antisymm (image_subset_iff.2 (key φ)) fun y hy => ⟨ρ φ⁻¹ y, key _ y hy, ?_⟩
  rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]
  rfl

/-- **Reductions of the quantum representation modulo the powers of `h = 1 - ζ`.**

Route: as in the source, the extended mapping class group acts on the reductions because it acts
on the lattice.  It acts on `V_p` by mapping cylinders
(`StatementNotions.exists_isRibbonQuantumRepresentation`) and carries the lattice onto itself
(`WRT.existsUnique_operator_image_lattices`), so it acts on the lattice modulo every ideal
(`Submodule.exists_monoidHom_quotient_smul_top`).  Departure: the source reads the reductions off
its graph-like basis of the lattice.  Here the lattice is free by `WRT.exists_basis_lattice_proved`,
which finds no explicit basis, and the images of any basis are a basis of the reduction
(`Submodule.exists_basis_quotient_smul_top`).  The ranks are right as `h` is no unit
(`WRT.not_isUnit_one_sub`), and for `p ≡ 3 (mod 4)` every element of `O_p` is an integer modulo `h`
(`WRT.isPrime_span_one_sub`). -/
theorem exists_reducedRepresentation_proved (p : ℕ) (hp : p.Prime) (hp₅ : 5 ≤ p) (A : ℂˣ)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (S : ExtendedSurface)
    [ConnectedSpace S.surface.carrier] (P : BandedPoints S)
    (hP : ∀ i, Even (P.colour i) ∧ P.colour i + 3 ≤ p) :
    let O := integralRing p A
    let V := PointStateSpace p A P
    let Λ := lattice p A P
    let n := Module.finrank (coefficientField p A) (rationalForm p A P)
    Module.Finite (coefficientField p A) (rationalForm p A P) ∧
    Nonempty (Module.Basis (Fin n) O Λ) ∧
    ∃ ρ : extendedMappingClassGroup P →* (V ≃ₗ[ℂ] V),
      StatementNotions.IsRibbonQuantumRepresentation p A P ρ ∧
      (∀ φ, ρ φ '' (rationalForm p A P : Set V) = rationalForm p A P ∧ ρ φ '' (Λ : Set V) = Λ) ∧
      ∃ h : O, (h : ℂ) = 1 - (A : ℂ) ^ 2 ∧ ∀ N : ℕ, 1 ≤ N →
        let I := Ideal.span {h ^ N}
        let Q := Λ ⧸ I • (⊤ : Submodule O Λ)
        Finite Q ∧ Module.Free (O ⧸ I) Q ∧ Module.finrank (O ⧸ I) Q = n ∧
        (∀ (ι : Type) (b : Module.Basis ι O Λ), ∃ b' : Module.Basis ι (O ⧸ I) Q,
          ∀ i, b' i = Submodule.Quotient.mk (b i)) ∧
        (∃ ρ' : extendedMappingClassGroup P →* (Q ≃ₗ[O ⧸ I] Q),
          ∀ (φ : extendedMappingClassGroup P) (x y : Λ), ρ φ (x : V) = y →
            ρ' φ (Submodule.Quotient.mk x) = Submodule.Quotient.mk y) ∧
        (N = 1 → p % 4 = 3 → I.IsPrime ∧ Nonempty (O ⧸ I ≃+* ZMod p)) := by
  intro O V Λ n
  have : Fact p.Prime := ⟨hp⟩
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨m, b, hb, hbK⟩ := exists_basis_lattice_proved p hp hp₅ A hA S P hP
  have hΛ : connectedLattice p A P = Λ := (lattice_eq_span_connected p A P).symm
  rw [hΛ] at hb
  have hliK : LinearIndependent (coefficientField p A) b := b.linearIndependent.restrict_scalars
    fun r s h => Subtype.ext (by simpa [Subfield.smul_def] using h)
  have hliO : LinearIndependent O b := b.linearIndependent.restrict_scalars
    fun r s h => Subtype.ext (by simpa [Subring.smul_def] using h)
  have hn : n = m := by
    show Module.finrank (coefficientField p A) (rationalForm p A P) = m
    rw [← hbK, finrank_span_eq_card hliK, Fintype.card_fin]
  have e : Module.Basis (Fin n) O Λ :=
    ((Module.Basis.span hliO).map (LinearEquiv.ofEq _ _ hb)).reindex (finCongr hn.symm)
  obtain ⟨ρ, hρ⟩ := StatementNotions.exists_isRibbonQuantumRepresentation
    (hasUniqueValues (by omega) hA) P
  have hρΛ : ∀ φ, ρ φ '' (Λ : Set V) = Λ := by
    rintro ⟨⟨f⟩, k⟩
    exact ((existsUnique_operator_image_lattices hp hodd hA f.1.2 f.2 k).2 _ (hρ f k)).1
  refine ⟨hbK ▸ Module.Finite.span_of_finite _ (finite_range b), ⟨e⟩, ρ, hρ,
    fun φ => ⟨image_rationalForm_eq hρ φ, hρΛ φ⟩,
    1 - ⟨(A : ℂ) ^ 2, sq_mem_integralRing hA⟩, rfl, fun N hN => ?_⟩
  set h : O := 1 - ⟨(A : ℂ) ^ 2, sq_mem_integralRing hA⟩
  intro I Q
  have hI : I ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    refine pow_ne_zero N fun h0 => ?_
    have h1 : (A : ℂ) ^ 2 = 1 := (sub_eq_zero.1 (congrArg Subtype.val h0)).symm
    have := Nat.le_of_dvd two_pos (hA.dvd_of_pow_eq_one 2 h1)
    omega
  have : Nontrivial (O ⧸ I) := Ideal.Quotient.nontrivial_iff.2 fun h1 =>
    not_isUnit_one_sub hA rfl ((isUnit_pow_iff (by omega)).1 (Ideal.span_singleton_eq_top.1 h1))
  have := finite_quotient_integralRing_of_ne_bot hA I hI
  obtain ⟨e', -⟩ := Submodule.exists_basis_quotient_smul_top e I
  refine ⟨Submodule.finite_quotient_smul_top ?_ I, .of_basis e', ?_,
    fun ι b => Submodule.exists_basis_quotient_smul_top b I,
    Submodule.exists_monoidHom_quotient_smul_top ρ hρΛ I, ?_⟩
  · exact hb ▸ Submodule.fg_span (finite_range b)
  · rw [Module.finrank_eq_card_basis e', Fintype.card_fin]
  · rintro rfl h3
    have := isPrime_span_one_sub hA h3 (h := h) rfl
    rwa [← pow_one h] at this

end FurtherNotions.GilmerMasbaum
