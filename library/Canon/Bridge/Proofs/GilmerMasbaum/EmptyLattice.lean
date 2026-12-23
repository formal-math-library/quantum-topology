/-
The integral lattice of a surface without banded points is free and full.
-/
import Canon.Bridge.Proofs.BHMV.StateSpaceEquiv
import Canon.Bridge.Proofs.GilmerMasbaum.HandlebodyBasis
import Canon.Bridge.Proofs.GilmerMasbaum.LatticeTransfer
import Canon.Lemmas.GilmerMasbaum.LatticeFree
import Canon.Lemmas.WRT.ClosedValueIntegral
import Canon.Lemmas.WRT.PointStateSpace.Empty
import Canon.WRT.IntegralLattice

/-!
# The lattice of a surface without banded points

For a prime `p ≥ 5` and a connected surface the vectors of connected fillings have, up to one
unit of `O_p` each, coordinates in `ℤ[ζ, 1/h]` in one basis, and one power of `h = 1 - ζ` makes
them integral, as the values on connected closed manifolds lie in `η O_p`.  So the lattice is
free on a basis of the space, and its span over the coefficient field holds all vectors.

## Main results

* `WRT.exists_basis_lattice_empty`.
-/

open scoped Manifold ContDiff
open BordismB Set Module

noncomputable section

namespace WRT

variable {p : ℕ} {A : ℂˣ}

/-- A gluing of two connected bordisms along a non-empty surface is connected. -/
theorem connectedSpace_of_isGluing {S E E' : ExtendedSurface} [Nonempty S.surface.carrier]
    {M : ExtendedBordismB E S} {N : ExtendedBordismB S E'} {X : ExtendedBordismB E E'}
    {j₁ : M.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : N.toBordismB.carrier → X.toBordismB.carrier} (h : M.IsGluing N X j₁ j₂)
    (hM : ConnectedSpace M.toBordismB.carrier) (hN : ConnectedSpace N.toBordismB.carrier) :
    ConnectedSpace X.toBordismB.carrier := by
  obtain ⟨⟨⟨hc₁, hc₂⟩, -, ⟨hu, heq⟩, -⟩, -⟩ := h
  obtain ⟨y⟩ := ‹Nonempty S.surface.carrier›
  rw [connectedSpace_iff_univ, ← hu]
  refine (isConnected_range hc₁).union ⟨_, mem_range_self
    (M.toBordismB.outCollar (Manifold.halfLineMk 0, y)), ?_⟩ (isConnected_range hc₂)
  exact ⟨_, ((heq _ (N.toBordismB.inCollar (Manifold.halfLineMk 0, y))).2 ⟨y, rfl, rfl⟩).symm⟩

/-- A power of a unit of a subring, as a complex number. -/
theorem coe_units_zpow (O : Subring ℂ) (w : Oˣ) (n : ℤ) :
    (((w ^ n : Oˣ) : O) : ℂ) = ((w : O) : ℂ) ^ n := by
  have h := congrArg Units.val (map_zpow (Units.map (O.subtype : O →* ℂ)) w n)
  rw [Units.val_zpow_eq_zpow_val] at h
  exact h

variable [hp : Fact p.Prime]

/-- The constant `η` lies in the coefficient field. -/
theorem eta_mem_coefficientField (hp2 : p ≠ 2) (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) :
    eta p A ∈ coefficientField p A := by
  obtain ⟨u, hu⟩ := KirbyColour.exists_unit_eq_eta_mul hp2 hA (coe_mem_integralRing hp2 hA)
    I_mem_integralRing
  have hne := pow_ne_zero ((p - 3) / 2) (one_sub_sq_ne_zero (A := A) hp.out.one_lt hA)
  rw [show eta p A = ((u : integralRing p A) : ℂ) / (1 - (A : ℂ) ^ 2) ^ ((p - 3) / 2) by
    rw [hu, mul_div_cancel_right₀ _ hne]]
  exact div_mem (Subfield.subset_closure (SetLike.coe_mem _))
    (pow_mem (Subfield.subset_closure (sub_mem (one_mem (integralRing p A)) (sq_mem_integralRing hA))) _)

/-- The powers of `κ` lie in `O_p`. -/
theorem kappa_zpow_mem_integralRing (hp2 : p ≠ 2) (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (n : ℤ) :
    kappa p A ^ n ∈ integralRing p A := by
  obtain ⟨w, hw⟩ := KirbyColour.exists_unit_eq_kappa hp2 hA (coe_mem_integralRing hp2 hA)
    I_mem_integralRing
  rw [← hw, ← coe_units_zpow]
  exact SetLike.coe_mem _

/-- The values on closed extended manifolds lie in the coefficient field. -/
theorem mem_coefficientField_of_isExtendedValue (hp2 : p ≠ 2)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) {E E' : ExtendedSurface} {X : ExtendedBordismB E E'}
    {L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier} {z : ℂ}
    (hz : IsExtendedValue p A X L z) : z ∈ coefficientField p A := by
  obtain ⟨-, -, n, U, v, -, -, -, hval, rfl⟩ := hz
  refine mul_mem (Subfield.subset_closure (kappa_zpow_mem_integralRing hp2 hA _))
    (prod_mem fun i _ => ?_)
  obtain ⟨oU, Λ, -, -, D, o, f, c, -, hv⟩ := hval i
  obtain ⟨x, hx, e⟩ := KirbyColour.exists_pairDiagramValue_eq_eta_mul hA hp2
    (coe_mem_integralRing hp2 hA) I_mem_integralRing o f c
  rw [hv, e]
  exact mul_mem (eta_mem_coefficientField hp2 hA) (Subfield.subset_closure hx)

omit hp in
/-- A value of `θ` on a composite is the value of a closed extended bordism, connected when the
two parts and the surface are. -/
theorem exists_isExtendedValue_comp (hp3 : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    {θ : Canon.LinkedBordism Canon.ExtendedSurface.empty Canon.ExtendedSurface.empty → ℂ}
    (hθ : ∀ W, Canon.LinkedBordism.IsThetaValue p A W (θ W)) {S : ExtendedSurface}
    [Nonempty S.surface.carrier]
    (x : Canon.LinkedBordism Canon.ExtendedSurface.empty S.toOther)
    (y : Canon.LinkedBordism S.toOther Canon.ExtendedSurface.empty) :
    ∃ (E E' : ExtendedSurface) (X : ExtendedBordismB E E')
      (L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier),
      IsExtendedValue p A X L (θ (x.comp y)) ∧
        (ConnectedSpace x.bordism.carrier → ConnectedSpace y.bordism.carrier →
          ConnectedSpace X.toBordismB.carrier) := by
  obtain ⟨⟨⟨E, hE⟩, M, L⟩, hx⟩ := exists_fillingLinked_isEquivalent x
  obtain ⟨E', hE', N, K, hy⟩ := exists_test_isEquivalent y
  have hxy := thetaValue_congr hp3 hA hθ (hx.comp hy)
  obtain ⟨X, LX, j₁, j₂, hg, -, hv⟩ := (isGluedValue_iff hp3 hA hθ).2 hxy.symm
  refine ⟨E, E', X, LX, hv, fun hcx hcy => connectedSpace_of_isGluing hg ?_ ?_⟩
  · obtain ⟨-, φ, -⟩ := hx
    let ψ : M.toBordismB.carrier ≃ₜ x.bordism.carrier :=
      M.toBordismB.toOtherDiffeomorph.toHomeomorph.trans φ.toHomeomorph
    exact ψ.symm.surjective.connectedSpace ψ.symm.continuous
  · obtain ⟨-, φ, -⟩ := hy
    let ψ : N.toBordismB.carrier ≃ₜ y.bordism.carrier :=
      N.toBordismB.toOtherDiffeomorph.toHomeomorph.trans φ.toHomeomorph
    exact ψ.symm.surjective.connectedSpace ψ.symm.continuous

/-- **The lattice of a connected surface without banded points is free and full.** -/
theorem exists_basis_lattice_empty (hp₅ : 5 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    (S : ExtendedSurface) [ConnectedSpace S.surface.carrier] :
    ∃ (n : ℕ) (b : Basis (Fin n) ℂ (PointStateSpace p A (BandedPoints.empty S))),
      Submodule.span (integralRing p A) (range b) =
          PointStateSpace.lattice p A (BandedPoints.empty S) ∧
        Submodule.span (coefficientField p A) (range b) =
          PointStateSpace.rationalForm p A (BandedPoints.empty S) := by
  classical
  obtain ⟨m, rfl⟩ := hp.out.odd_of_ne_two (by omega)
  have hp2 : 2 * m + 1 ≠ 2 := by omega
  have hp3 : 3 ≤ 2 * m + 1 := by omega
  choose θ hθ using fun W =>
    ((Canon.exists_bhmv_tqft_proved _ hp3 A hA).1 W).exists
  have : ConnectedSpace S.toOther.surface.carrier := ‹ConnectedSpace S.surface.carrier›
  have : Nonempty S.surface.carrier := inferInstance
  obtain ⟨n, b, hbG, hunit, k, hbound⟩ := Canon.bhmvSpace.exists_basis_integral
    (R := localizedRing A) (by omega) hA (coe_mem_localizedRing hp2 hA)
    (inv_mem_localizedRing hp2 hA) (fun _ hd => inv_sub_inv_mem_localizedRing hp2 hA hd) hθ
    S.toOther
  obtain ⟨u, hu⟩ := KirbyColour.exists_unit_eq_eta_mul hp2 hA (coe_mem_integralRing hp2 hA)
    I_mem_integralRing
  obtain ⟨w, hw⟩ := KirbyColour.exists_unit_eq_kappa hp2 hA (coe_mem_integralRing hp2 hA)
    I_mem_integralRing
  set h : ℂ := 1 - (A : ℂ) ^ 2 with hh
  set d := (2 * m + 1 - 3) / 2
  have hne : h ≠ 0 := one_sub_sq_ne_zero hp.out.one_lt hA
  have hhO : h ∈ integralRing (2 * m + 1) A := sub_mem (one_mem _) (sq_mem_integralRing hA)
  simp only [← eta_eq_so3Eta, ← kappa_eq_bhmvKappa] at hunit hbound
  have hη : eta (2 * m + 1) A ≠ 0 := fun h0 => u.ne_zero (Subtype.ext (by
    rw [hu, h0, zero_mul]; rfl))
  have hκ : kappa (2 * m + 1) A ≠ 0 := fun h0 => w.ne_zero (Subtype.ext (by rw [hw, h0]; rfl))
  -- the generators
  let G : Set (Canon.bhmvSpace θ S.toOther) := {v | ∃ x : Canon.LinkedBordism
    Canon.ExtendedSurface.empty S.toOther,
      ConnectedSpace x.bordism.carrier ∧ v = Canon.bhmvSpace.vector θ x}
  have hG₁ : ∀ v ∈ G, ∃ ε : (integralRing (2 * m + 1) A)ˣ,
      ∀ i, ((ε : integralRing (2 * m + 1) A) : ℂ) * b.repr v i ∈ localizedRing A := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨N, s, hr⟩ := hunit x hx
    refine ⟨(u ^ N * w ^ s)⁻¹, fun i => ?_⟩
    obtain ⟨r, hr, e⟩ := hr i
    have he : ∀ ε : (integralRing (2 * m + 1) A)ˣ,
        (((ε⁻¹ : (integralRing (2 * m + 1) A)ˣ) : integralRing (2 * m + 1) A) : ℂ) =
          ((ε : integralRing (2 * m + 1) A) : ℂ)⁻¹ := fun ε =>
      eq_inv_of_mul_eq_one_left (by rw [← Subring.coe_mul, Units.inv_mul, Subring.coe_one])
    have hws : (((w ^ s : (integralRing (2 * m + 1) A)ˣ) : integralRing (2 * m + 1) A) : ℂ) =
        kappa (2 * m + 1) A ^ s := by
      rw [← hw, coe_units_zpow]
    rw [he, Units.val_mul, Units.val_pow_eq_pow_val, Subring.coe_mul, Subring.coe_pow, hu, hws, e,
      show (((eta (2 * m + 1) A * h ^ d) ^ N * kappa (2 * m + 1) A ^ s))⁻¹ *
        (eta (2 * m + 1) A ^ N * kappa (2 * m + 1) A ^ s * r) = h⁻¹ ^ (d * N) * r by
      rw [mul_pow, inv_pow, pow_mul]; field_simp]
    exact mul_mem (pow_mem inv_one_sub_sq_mem_localizedRing _) hr
  have hint : ∀ F ∈ Submodule.span (localizedRing A) {f : Canon.bhmvSpace θ S.toOther →ₗ[ℂ] ℂ |
      ∃ y : Canon.LinkedBordism S.toOther Canon.ExtendedSurface.empty,
        ConnectedSpace y.bordism.carrier ∧ f = Canon.bhmvSpace.evaluate θ y},
      ∃ j, ∀ v ∈ G, ∃ o ∈ integralRing (2 * m + 1) A, h ^ j * F v = eta (2 * m + 1) A * o := by
    intro F hF
    induction hF using Submodule.span_induction with
    | mem F hF =>
      obtain ⟨y, hy, rfl⟩ := hF
      refine ⟨0, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨E, E', X, L, hv, hX⟩ := exists_isExtendedValue_comp hp3 hA hθ x y
      rw [pow_zero, one_mul, Canon.bhmvSpace.evaluate_vector]
      exact KirbyColour.exists_eq_eta_mul_of_isExtendedValue hA hp2
        (coe_mem_integralRing hp2 hA) I_mem_integralRing (hX hx hy) hv
    | zero => exact ⟨0, fun v _ => ⟨0, zero_mem _, by simp⟩⟩
    | add F F' _ _ ih ih' =>
      obtain ⟨j, hj⟩ := ih
      obtain ⟨j', hj'⟩ := ih'
      refine ⟨j + j', fun v hv => ?_⟩
      obtain ⟨o, ho, e⟩ := hj v hv
      obtain ⟨o', ho', e'⟩ := hj' v hv
      exact ⟨h ^ j' * o + h ^ j * o', add_mem (mul_mem (pow_mem hhO _) ho)
        (mul_mem (pow_mem hhO _) ho'), by
          rw [LinearMap.add_apply, pow_add]; linear_combination h ^ j' * e + h ^ j * e'⟩
    | smul r F _ ih =>
      obtain ⟨j, hj⟩ := ih
      obtain ⟨l, hl⟩ := (mem_localizedRing_iff hne).1 r.2
      refine ⟨j + l, fun v hv => ?_⟩
      obtain ⟨o, ho, e⟩ := hj v hv
      exact ⟨h ^ l * r * o, mul_mem ((closure_sq_le_integralRing hA) hl) ho, by
        rw [LinearMap.smul_apply, Subring.smul_def, smul_eq_mul, pow_add]
        linear_combination (h ^ l * (r : ℂ)) * e⟩
  choose F hF hFv using hbound
  choose j hj using fun i => hint _ (hF i)
  have hG₂ : ∀ v ∈ G, ∀ i, h ^ Finset.univ.sup j * b.repr v i ∈ integralRing (2 * m + 1) A := by
    intro v hv i
    obtain ⟨o, ho, e⟩ := hj i v hv
    obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le' (Finset.le_sup (f := j) (Finset.mem_univ i))
    rw [hl, show h ^ (l + j i) * b.repr v i = h ^ l * (kappa (2 * m + 1) A ^ (-k) * o) by
      rw [hFv, pow_add, zpow_neg]
      field_simp
      linear_combination e]
    exact mul_mem (pow_mem hhO _) (mul_mem (kappa_zpow_mem_integralRing hp2 hA _) ho)
  obtain ⟨n', e, hspan, hrat⟩ := exists_basis_span_eq_of_localized hp2 hA b G hG₁ hG₂ hbG
  -- every vector has coordinates in the coefficient field
  have hK : ∀ x, Canon.bhmvSpace.vector θ x ∈
      Submodule.span (coefficientField (2 * m + 1) A) (range e) := fun x => hrat _ fun i => by
    rw [hFv]
    refine mul_mem (inv_mem (mul_mem (eta_mem_coefficientField hp2 hA)
      (Subfield.subset_closure (kappa_zpow_mem_integralRing hp2 hA _)))) ?_
    have hFi := hF i
    generalize F i = f at hFi
    induction hFi using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨y, -, rfl⟩ := hf
      obtain ⟨E, E', X, L, hv, -⟩ := exists_isExtendedValue_comp hp3 hA hθ x y
      rw [Canon.bhmvSpace.evaluate_vector]
      exact mem_coefficientField_of_isExtendedValue hp2 hA hv
    | zero => exact zero_mem _
    | add _ _ _ _ a a' => exact add_mem a a'
    | smul r _ _ a => exact mul_mem (localizedRing_le_coefficientField hA r.2) a
  -- to the space with banded points
  obtain ⟨Φ, hmk, hΦG⟩ := PointStateSpace.exists_linearEquiv_map_connectedSpan hp3 hA hθ S
  refine ⟨n', e.map Φ, ?_, ?_⟩
  · have hrange : range (e.map Φ) =
        (Φ.toLinearMap.restrictScalars (integralRing (2 * m + 1) A)) '' range e := by
      rw [← range_comp]; exact congrArg range (funext fun i => Basis.map_apply e Φ i)
    rw [hrange, ← Submodule.map_span, hspan]
    exact hΦG
  · have hrange : range (e.map Φ) =
        (Φ.toLinearMap.restrictScalars (coefficientField (2 * m + 1) A)) '' range e := by
      rw [← range_comp]; exact congrArg range (funext fun i => Basis.map_apply e Φ i)
    rw [hrange, ← Submodule.map_span]
    refine le_antisymm ?_ (Submodule.span_le.2 ?_)
    · rintro _ ⟨v, hv, rfl⟩
      induction hv using Submodule.span_induction with
      | mem v hv =>
        have hv' : v ∈ Submodule.span (integralRing (2 * m + 1) A) G :=
          hspan ▸ Submodule.subset_span hv
        clear hv
        induction hv' using Submodule.span_induction with
        | mem v hv =>
          obtain ⟨x, -, rfl⟩ := hv
          obtain ⟨⟨⟨E, hE⟩, M, L⟩, heq⟩ := exists_fillingLinked_isEquivalent x
          rw [← vector_congr hp3 hA hθ heq]
          refine Submodule.subset_span ⟨_, (hmk E hE M L
            ((PointStateSpace.isTangle_empty_outCollar_iff M L).2 ⟨L, rfl⟩)).symm⟩
        | zero => rw [map_zero]; exact zero_mem _
        | add _ _ _ _ a a' => rw [map_add]; exact add_mem a a'
        | smul r v _ a =>
          exact (LinearEquiv.map_smul Φ (r : ℂ) v).symm ▸ Submodule.smul_mem _
            (⟨r, Subfield.subset_closure r.2⟩ : coefficientField (2 * m + 1) A) a
      | zero => rw [map_zero]; exact zero_mem _
      | add _ _ _ _ a a' => rw [map_add]; exact add_mem a a'
      | smul r v _ a => rw [map_smul]; exact Submodule.smul_mem _ r a
    · rintro _ ⟨⟨⟨E, hE⟩, M, L, hL⟩, rfl⟩
      obtain ⟨L', rfl⟩ := (PointStateSpace.isTangle_empty_outCollar_iff M L).1 hL
      exact ⟨_, hK (fillingLinked M L'), hmk E hE M L' hL⟩

end WRT

end
