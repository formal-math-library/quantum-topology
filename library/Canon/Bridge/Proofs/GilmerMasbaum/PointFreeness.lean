/-
Freeness of the lattice of a surface with banded points from dual systems of tests.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.ClosedValueRing
import Canon.Bridge.Proofs.GilmerMasbaum.EmptyLattice
import Canon.Bridge.Proofs.GilmerMasbaum.PointTests
import Canon.Lemmas.GilmerMasbaum.PairedQuotients

/-!
# Freeness from dual systems

The spaces of banded points on one surface, of several colours, are separated by one space `W`
when their combinations of fillings map there with the values against the tests recovered by
functionals of `W`; then dual systems that fill `W` are bases.  A basis in the span over
`ℤ[ζ, 1/h]` of connected fillings whose coordinates are combinations over this ring of the values
against tests in one connected 3-manifold spans the lattice after a change over `O_p`: the values
of the tests on one connected filling share one factor `η ^ N κ ^ s` and lie in `η O_p`.

## Main results

* `WRT.PointStateSpace.exists_bases_of_tests`
* `WRT.PointStateSpace.exists_basis_lattice_of_coordinates`
-/

open scoped Manifold ContDiff
open BordismB Set Module

noncomputable section

namespace WRT

variable {p : ℕ} {A : ℂˣ} {S : ExtendedSurface}

namespace PointFilling

variable {P : BandedPoints S} {R : Subring ℂ}

/-- The values against the tests in one connected manifold on one connected filling lie in one
`η ^ N κ ^ s` times a subring with the parameter and its inverse. -/
theorem exists_uniform_testValue (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    (hR : (A : ℂ) ∈ R) (hR' : ((A⁻¹ : ℂˣ) : ℂ) ∈ R) [Nonempty S.surface.carrier]
    (F : PointFilling P) (hF : ConnectedSpace F.2.1.toBordismB.carrier)
    (E' : {E' : ExtendedSurface // IsEmpty E'.surface.carrier}) (N : ExtendedBordismB S E'.1)
    (hN : ConnectedSpace N.toBordismB.carrier) :
    ∃ (n : ℕ) (s : ℤ), ∀ K : {K : Set N.toBordismB.carrier //
        P.IsTangle N.toBordismB.inCollar K},
      ∃ x ∈ R, PointFilling.testValue p A ⟨E', N, K⟩ F =
        eta p A ^ n * kappa p A ^ s * x := by
  have : IsEmpty F.1.1.surface.carrier := F.1.2
  have : IsEmpty E'.1.surface.carrier := E'.2
  by_cases h : ∃ (K : {K : Set N.toBordismB.carrier // P.IsTangle N.toBordismB.inCollar K})
      (z : ℂ), F.IsGluedValue p A N K.1 z
  · obtain ⟨K₀, z₀, X, LX, j₁, j₂, ⟨hg, β, hβ, hw⟩, -, -⟩ := h
    have : ConnectedSpace X.toBordismB.carrier :=
      connectedSpace_of_isGluing ⟨hg, β, hβ, hw⟩ hF hN
    obtain ⟨n, s, hv⟩ := exists_value_mem_of_connected hp hA hR hR' X
    refine ⟨n, s, fun K => ?_⟩
    by_cases hK : ∃ z, F.IsGluedValue p A N K.1 z
    · obtain ⟨z, hz⟩ := hK
      rw [testValue_eq hp hA (t := (⟨E', N, K⟩ : Test P)) hz]
      obtain ⟨X', LX', i₁, i₂, ⟨hg', β', hβ', hw'⟩, hLX', hz'⟩ := hz
      obtain ⟨ψ, hψ₁, hψ₂⟩ := hg'.exists_comparison hg
      set Ψ := (hg'.isLocalDiffeomorph_comparison hg hψ₁ hψ₂).diffeomorphOfBijective
        (hg'.bijective_comparison hg hψ₁ hψ₂)
      obtain ⟨L, hL⟩ := Skein.OtherBridge.exists_framedLink_preimage Ψ.symm.isLocalDiffeomorph
        Ψ.symm.injective
        ((show range Ψ.symm = univ from Ψ.symm.surjective.range_eq) ▸ isClosed_univ) LX'
      refine hv L z (hz'.of_diffeomorph Ψ (hg'.preserves_comparison hg hψ₁ hψ₂)
        (by rw [hw, hw', hβ.eq (k := 1) hβ']) ?_)
      exact hL.trans (Ψ.toEquiv.image_eq_preimage_symm _).symm
    · exact ⟨0, zero_mem _, by
        rw [testValue_eq_zero (t := (⟨E', N, K⟩ : Test P)) hK, mul_zero]⟩
  · push Not at h
    exact ⟨0, 0, fun K => ⟨0, zero_mem _, by
      rw [testValue_eq_zero (t := (⟨E', N, K⟩ : Test P)) (not_exists.2 (h K)), mul_zero]⟩⟩

/-- The value of a connected test on a connected filling lies in `η O_p`. -/
theorem exists_testValue_eq_eta_mul [Fact p.Prime] (hp2 : p ≠ 2)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) [Nonempty S.surface.carrier]
    (F : PointFilling P) (hF : ConnectedSpace F.2.1.toBordismB.carrier) (t : Test P)
    (ht : ConnectedSpace t.2.1.toBordismB.carrier) :
    ∃ o ∈ integralRing p A, PointFilling.testValue p A t F = eta p A * o := by
  by_cases h : ∃ z, F.IsGluedValue p A t.2.1 t.2.2.1 z
  · obtain ⟨z, hz⟩ := h
    rw [testValue_eq (by have := (Fact.out : p.Prime).two_le; omega) hA hz]
    obtain ⟨X, LX, j₁, j₂, hg, -, hv⟩ := hz
    exact KirbyColour.exists_eq_eta_mul_of_isExtendedValue hA hp2 (coe_mem_integralRing hp2 hA)
      I_mem_integralRing (connectedSpace_of_isGluing hg hF ht) hv
  · exact ⟨0, zero_mem _, by rw [testValue_eq_zero h, mul_zero]⟩

/-- The values of tests lie in the coefficient field. -/
theorem testValue_mem_coefficientField [Fact p.Prime] (hp2 : p ≠ 2)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (F : PointFilling P) (t : Test P) :
    PointFilling.testValue p A t F ∈ coefficientField p A := by
  by_cases h : ∃ z, F.IsGluedValue p A t.2.1 t.2.2.1 z
  · obtain ⟨z, hz⟩ := h
    rw [testValue_eq (by have := (Fact.out : p.Prime).two_le; omega) hA hz]
    obtain ⟨X, LX, j₁, j₂, -, -, hv⟩ := hz
    exact mem_coefficientField_of_isExtendedValue hp2 hA hv
  · rw [testValue_eq_zero h]
    exact zero_mem _

end PointFilling

namespace PointStateSpace

open PointFilling

/-- **Bases from dual systems.**  Let the combinations of fillings of several systems of banded
points map to one space `W` so that, for every test of one of them, a functional of `W` gives
its value, up to a nonzero factor, after a change that keeps the vectors, and zero on the other
systems.  Then dual systems as many in all as the dimension of `W` are bases. -/
theorem exists_bases_of_tests (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    {I : Type*} [Fintype I] (P : I → BandedPoints S)
    {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (Λ : ∀ i, (PointFilling (P i) →₀ ℂ) →ₗ[ℂ] W)
    (act : ∀ i, (PointFilling (P i) →₀ ℂ) →ₗ[ℂ] PointFilling (P i) →₀ ℂ)
    (hact : ∀ i a, mkLinear p A (P i) (act i a) = mkLinear p A (P i) a)
    (hΛ : ∀ j (t : Test (P j)), ∃ (ev : W →ₗ[ℂ] ℂ) (s : ℂ), s ≠ 0 ∧
      (∀ a, ev (Λ j a) = s * testEval p A t (act j a)) ∧ ∀ i ≠ j, ∀ a, ev (Λ i a) = 0)
    {κ : I → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (X : ∀ i, κ i → PointStateSpace p A (P i))
    (Y : ∀ i, κ i → PointStateSpace p A (P i) →ₗ[ℂ] ℂ)
    (u : ∀ i, κ i → ℂ) (hu : ∀ i j, u i j ≠ 0)
    (hXY : ∀ i j j', Y i j (X i j') = if j = j' then u i j else 0)
    (hcard : finrank ℂ W ≤ ∑ i, Fintype.card (κ i)) (i : I) :
    ∃ b : Basis (κ i) ℂ (PointStateSpace p A (P i)),
      (∀ j, b j = X i j) ∧ ∀ v j, b.repr v j = (u i j)⁻¹ * Y i j v := by
  classical
  refine GilmerMasbaum.exists_bases_of_separated (fun i => mkLinear p A (P i))
    (fun i => mkLinear_surjective) Λ (fun a ha j => ?_) X Y u hu hXY hcard i
  rw [← hact j (a j)]
  refine mkLinear_eq_zero_of_testEval hp hA fun t => ?_
  obtain ⟨ev, s, hs, he, h0⟩ := hΛ j t
  have h := congrArg ev ha
  rw [map_sum, map_zero, Finset.sum_eq_single j (fun i _ hi => h0 i hi _) (by simp), he] at h
  exact (mul_eq_zero.1 h).resolve_left hs

/-- **Freeness from coordinates.**  A basis of the space in the span over `ℤ[ζ, 1/h]` of the
connected fillings, whose coordinates are, up to one `η κ ^ k`, combinations over this ring of the
values against tests in one connected manifold, gives a basis spanning the lattice and the
rational form. -/
theorem exists_basis_lattice_of_coordinates [Fact p.Prime] (hp2 : p ≠ 2)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) [ConnectedSpace S.surface.carrier] (P : BandedPoints S)
    {ι : Type*} [Fintype ι] (b : Basis ι ℂ (PointStateSpace p A P))
    (hb : ∀ i, b i ∈ Submodule.span (localizedRing A)
      {v | ∃ F : PointFilling P, ConnectedSpace F.2.1.toBordismB.carrier ∧ mk p A F = v})
    (E' : {E' : ExtendedSurface // IsEmpty E'.surface.carrier}) (N : ExtendedBordismB S E'.1)
    (hN : ConnectedSpace N.toBordismB.carrier) (k : ℤ) {J : ι → Type*} [∀ i, Fintype (J i)]
    (r : ∀ i, J i → localizedRing A)
    (K : ∀ i, J i → {K : Set N.toBordismB.carrier // P.IsTangle N.toBordismB.inCollar K})
    (hrepr : ∀ F i, b.repr (mk p A F) i =
      (eta p A * kappa p A ^ k)⁻¹ *
        ∑ j, (r i j : ℂ) * PointFilling.testValue p A ⟨E', N, K i j⟩ F) :
    ∃ (n : ℕ) (e : Basis (Fin n) ℂ (PointStateSpace p A P)),
      Submodule.span (integralRing p A) (range e) = lattice p A P ∧
        Submodule.span (coefficientField p A) (range e) = rationalForm p A P := by
  classical
  have hp3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  obtain ⟨u, hu⟩ := KirbyColour.exists_unit_eq_eta_mul hp2 hA (coe_mem_integralRing hp2 hA)
    I_mem_integralRing
  obtain ⟨w, hw⟩ := KirbyColour.exists_unit_eq_kappa hp2 hA (coe_mem_integralRing hp2 hA)
    I_mem_integralRing
  set h : ℂ := 1 - (A : ℂ) ^ 2
  set d := (p - 3) / 2
  have hne : h ≠ 0 := one_sub_sq_ne_zero (Fact.out : p.Prime).one_lt hA
  have hhO : h ∈ integralRing p A := sub_mem (one_mem _) (sq_mem_integralRing hA)
  have hη : eta p A ≠ 0 := fun h0 => u.ne_zero (Subtype.ext (by
    rw [hu, h0, zero_mul]; rfl))
  have hκ : kappa p A ≠ 0 := fun h0 => w.ne_zero (Subtype.ext (by rw [hw, h0]; rfl))
  rw [lattice_eq_span_connected]
  set G := {v | ∃ F : PointFilling P, ConnectedSpace F.2.1.toBordismB.carrier ∧ mk p A F = v}
  -- up to a unit the coordinates lie in the ring
  have hunit : ∀ v ∈ G, ∃ ε : (integralRing p A)ˣ,
      ∀ i, ((ε : integralRing p A) : ℂ) * b.repr v i ∈ localizedRing A := by
    rintro _ ⟨F, hF, rfl⟩
    obtain ⟨n, s, hv⟩ := exists_uniform_testValue hp3 hA (coe_mem_localizedRing hp2 hA)
      (inv_mem_localizedRing hp2 hA) F hF E' N hN
    refine ⟨(u ^ n * w ^ s)⁻¹ * (u * w ^ k), fun i => ?_⟩
    choose x hx e using fun j => hv (K i j)
    have he : ∀ ε : (integralRing p A)ˣ,
        (((ε⁻¹ : (integralRing p A)ˣ) : integralRing p A) : ℂ) =
          ((ε : integralRing p A) : ℂ)⁻¹ := fun ε =>
      eq_inv_of_mul_eq_one_left (by rw [← Subring.coe_mul, Units.inv_mul, Subring.coe_one])
    have hwz : ∀ z : ℤ, (((w ^ z : (integralRing p A)ˣ) : integralRing p A) : ℂ) =
        kappa p A ^ z := fun z => by
      rw [← hw, coe_units_zpow]
    rw [Units.val_mul, Subring.coe_mul, he, Units.val_mul, Units.val_pow_eq_pow_val,
      Subring.coe_mul, Subring.coe_pow, hu, hwz, Units.val_mul, Subring.coe_mul, hu, hwz, hrepr]
    have key : ((eta p A * h ^ d) ^ n * kappa p A ^ s)⁻¹ * (eta p A * h ^ d * kappa p A ^ k) *
        ((eta p A * kappa p A ^ k)⁻¹ *
          ∑ j, (r i j : ℂ) * PointFilling.testValue p A ⟨E', N, K i j⟩ F) =
        (h ^ d) * h⁻¹ ^ (d * n) * ∑ j, (r i j : ℂ) * x j := by
      simp only [e, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, inv_pow, pow_mul]
      field_simp
    rw [key]
    refine mul_mem (mul_mem (pow_mem (closure_sq_le_localizedRing
      (sub_mem (one_mem _) (Subring.subset_closure rfl))) _)
      (pow_mem inv_one_sub_sq_mem_localizedRing _)) (sum_mem fun j _ => ?_)
    exact mul_mem (r i j).2 (hx j)
  -- one power of `h` makes them integral
  choose l hl using fun i j => (mem_localizedRing_iff hne).1 (r i j).2
  let M := Finset.univ.sup fun i => Finset.univ.sup (l i)
  have hbound : ∀ v ∈ G, ∀ i, h ^ M * b.repr v i ∈ integralRing p A := by
    rintro _ ⟨F, hF, rfl⟩ i
    choose o ho e using fun j => exists_testValue_eq_eta_mul hp2 hA F hF
      (⟨E', N, K i j⟩ : Test P) hN
    rw [hrepr, Finset.mul_sum, Finset.mul_sum]
    refine sum_mem fun j _ => ?_
    obtain ⟨l', hl'⟩ := Nat.exists_eq_add_of_le' (show l i j ≤ M from
      (Finset.le_sup (f := l i) (Finset.mem_univ j)).trans
        (Finset.le_sup (f := fun i => Finset.univ.sup (l i)) (Finset.mem_univ i)))
    rw [hl', show h ^ (l' + l i j) * ((eta p A * kappa p A ^ k)⁻¹ *
        ((r i j : ℂ) * PointFilling.testValue p A ⟨E', N, K i j⟩ F)) =
        h ^ l' * (h ^ l i j * (r i j : ℂ)) * (kappa p A ^ (-k) * o j) by
      rw [e j, pow_add, zpow_neg]
      field_simp]
    exact mul_mem (mul_mem (pow_mem hhO _) ((closure_sq_le_integralRing hA) (hl i j)))
      (mul_mem (kappa_zpow_mem_integralRing hp2 hA _) (ho j))
  obtain ⟨n, e, hspan, hrat⟩ := exists_basis_span_eq_of_localized hp2 hA b G hunit hbound hb
  refine ⟨n, e, hspan, le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)⟩
  · rintro _ ⟨i, rfl⟩
    have hi : e i ∈ Submodule.span (integralRing p A) G :=
      hspan ▸ Submodule.subset_span ⟨i, rfl⟩
    generalize e i = v at hi ⊢
    induction hi using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨F, -, rfl⟩ := hv
      exact Submodule.subset_span ⟨F, rfl⟩
    | zero => exact zero_mem _
    | add _ _ _ _ hx hy => exact add_mem hx hy
    | smul c v _ ih =>
      exact Submodule.smul_mem _ (⟨c, Subfield.subset_closure c.2⟩ : coefficientField p A) ih
  · rintro _ ⟨F, rfl⟩
    refine hrat _ fun i => ?_
    rw [hrepr]
    exact mul_mem (inv_mem (mul_mem (eta_mem_coefficientField hp2 hA)
      (Subfield.subset_closure (kappa_zpow_mem_integralRing hp2 hA _))))
      (sum_mem fun j _ => mul_mem (localizedRing_le_coefficientField hA (r i j).2)
        (testValue_mem_coefficientField hp2 hA F _))

end PointStateSpace

end WRT

end
