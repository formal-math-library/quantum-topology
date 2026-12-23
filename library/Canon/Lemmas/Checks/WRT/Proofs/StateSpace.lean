/-
The state spaces of the Kauffman bracket theory are quotients by the pairing of gluings.
-/
import Canon.AlgebraicTopology.TQFT.NonSemisimple.UniversalConstruction
import Canon.Bridge.Proofs.Bordism.GluedLinks
import Canon.Bridge.Proofs.WRT.PointVectors
import Canon.Export.TQFT.SpanVectorAvoiding.Proofs
import Canon.Lemmas.WRT.AnomalyFactor
import Canon.Lemmas.WRT.WittenValue

/-!
# The pairing behind the state spaces of the Kauffman bracket theory

The definition of `WRT.StateSpace` works with values of the invariant as a relation, over all
choices of values.  At a root of unity of order `2p`, for `p ≥ 3`, every gluing has exactly one
value.  So gluing is a pairing of the 3-manifolds with boundary `S` and of those with the opposite
boundary, and the state space is what the universal construction makes of it.  The weights and
the framed links of the generators do not enlarge it.

## Main results

* `Checks.WRT.existsUnique_isGluedValue`: every gluing has exactly one value.
* `Checks.WRT.exists_linearEquiv_space`: the state space is the universal construction of the
  pairing by gluing.
* `Checks.WRT.mk_weight_add`: a change of the weight by `k` multiplies a vector by `κ ^ k`.
* `Checks.WRT.span_range_mk`: for connected `S` the framed links in any one connected 3-manifold
  span the space.
-/

open scoped Manifold ContDiff
open BordismB WRT Set

noncomputable section

namespace Checks.WRT

variable {p : ℕ} {A : ℂˣ} {E S E' : ExtendedSurface}

/-- At a root of unity of order `2p` the constant `η`, the value of the 3-sphere, is not zero. -/
theorem eta_ne_zero (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) : eta p A ≠ 0 := by
  refine div_ne_zero (fun h => ?_) (mul_ne_zero Complex.I_ne_zero ?_)
  · have h1 : (A : ℂ) ^ 2 * ((A⁻¹ : ℂˣ) : ℂ) ^ 2 = 1 := by
      rw [← mul_pow, Units.mul_inv, one_pow]
    have h4 : (A : ℂ) ^ 4 = 1 := by linear_combination (A : ℂ) ^ 2 * h + h1
    have := Nat.le_of_dvd (by norm_num) (hA.dvd_of_pow_eq_one 4 h4)
    omega
  · exact_mod_cast Real.sqrt_ne_zero'.2 (by exact_mod_cast (by omega : 0 < p))

/-- At a root of unity of order `2p` the constant `κ`, by which the weight acts, is not zero. -/
theorem kappa_ne_zero (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) : kappa p A ≠ 0 := by
  rcases Nat.even_or_odd' p with ⟨r, rfl | rfl⟩
  · have hA4 : IsPrimitiveRoot (A : ℂ) (4 * r) := by rwa [← mul_assoc] at hA
    have hl : levelColours (2 * r) = Finset.range (r - 1) := by simp [levelColours]
    rw [kappa, hl]
    exact mul_ne_zero (eta_ne_zero hp hA) (colouredStabilizer_one_ne_zero A (by omega) hA4)
  · exact _root_.WRT.kappa_ne_zero (odd_two_mul_add_one r) hp A hA

/-- **Every gluing has exactly one value.**  Two extended bordisms with framed links have a
gluing, it is unique up to diffeomorphism, and the invariant has exactly one value on it. -/
theorem existsUnique_isGluedValue (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier] (M : ExtendedBordismB E S)
    (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier) (N : ExtendedBordismB S E')
    (K : Skein.FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier) :
    ∃! z, IsGluedValue p A M L N K z := by
  obtain ⟨X, LX, j₁, j₂, hg, hL⟩ := ExtendedBordismB.exists_gluing_links M N L K
  obtain ⟨z, hz, -⟩ := existsUnique_isExtendedValue hp hA X LX
  refine ⟨z, ⟨X, LX, j₁, j₂, hg, hL, hz⟩, ?_⟩
  rintro y ⟨X', LX', i₁, i₂, ⟨hg', β', hβ', hw'⟩, hL', hy⟩
  obtain ⟨hg, β, hβ, hw⟩ := hg
  obtain ⟨ψ, hψ₁, hψ₂⟩ := hg.exists_comparison hg'
  refine hasUniqueValues hp hA _ _ X' LX' y z hy (hz.of_diffeomorph
    ((hg.isLocalDiffeomorph_comparison hg' hψ₁ hψ₂).diffeomorphOfBijective
      (hg.bijective_comparison hg' hψ₁ hψ₂)) (hg.preserves_comparison hg' hψ₁ hψ₂)
    (by rw [hw, hw', hβ.eq (k := 1) hβ']) ?_)
  show (LX' : Set X'.toBordismB.carrier) = ψ '' (LX : Set X.toBordismB.carrier)
  rw [hL', hL, image_union, image_image, image_image]
  simp only [hψ₁, hψ₂]

/-- The compact oriented 3-manifolds with the opposite boundary of `S`, with a weight and a framed
link, against which the generators of the state space are paired. -/
abbrev Cofilling (S : ExtendedSurface) : Type 1 :=
  Σ (E' : {E' : ExtendedSurface // IsEmpty E'.surface.carrier}) (N : ExtendedBordismB S E'.1),
    Skein.FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier

/-- The value of the invariant on the gluing of two 3-manifolds with framed links along `S`. -/
def gluedValue (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (N : Cofilling S)
    (M : Filling S) : ℂ :=
  have := M.1.2
  have := N.1.2
  (existsUnique_isGluedValue hp hA M.2.1 M.2.2 N.2.1 N.2.2).choose

/-- The values on the gluing of two 3-manifolds with framed links are this one number. -/
theorem isGluedValue_iff (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (N : Cofilling S)
    (M : Filling S) (z : ℂ) :
    IsGluedValue p A M.2.1 M.2.2 N.2.1 N.2.2 z ↔ z = gluedValue hp hA N M := by
  have := M.1.2
  have := N.1.2
  obtain ⟨h, hu⟩ := (existsUnique_isGluedValue hp hA M.2.1 M.2.2 N.2.1 N.2.2).choose_spec
  exact ⟨hu z, fun hz => hz ▸ h⟩

/-- **The subspace divided out** is the right kernel of the pairing by gluing. -/
theorem stateKernel_eq_ker (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    (S : ExtendedSurface) : stateKernel p A S =
      LinearMap.ker (UniversalConstruction.pairing
        (gluedValue hp hA : Cofilling S → Filling S → ℂ)).flip := by
  ext a
  simp only [stateKernel, Submodule.mem_iInf, LinearMap.mem_ker]
  refine ⟨fun h => Finsupp.lhom_ext fun N c => ?_, fun h E' N K z => ?_⟩
  · have h0 := h N.1 N.2.1 N.2.2 ⟨gluedValue hp hA N, fun M => .inl ((isGluedValue_iff ..).2 rfl)⟩
    rw [LinearMap.flip_apply, UniversalConstruction.pairing, Finsupp.linearCombination_single,
      LinearMap.smul_apply, h0, smul_zero, LinearMap.zero_apply]
  · have h0 := LinearMap.congr_fun h (Finsupp.single (⟨E', N, K⟩ : Cofilling S) 1)
    rw [LinearMap.flip_apply, UniversalConstruction.pairing, Finsupp.linearCombination_single,
      one_smul, LinearMap.zero_apply] at h0
    rwa [show z.1 = gluedValue hp hA (⟨E', N, K⟩ : Cofilling S) from funext fun M =>
      (z.2 M).elim (isGluedValue_iff hp hA ⟨E', N, K⟩ M _).1 fun hno =>
        absurd ⟨_, (isGluedValue_iff hp hA ⟨E', N, K⟩ M _).2 rfl⟩ hno.1]

/-- **The state space is the universal construction** for the pairing by gluing, with the same
generators. -/
theorem exists_linearEquiv_space (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    (S : ExtendedSurface) :
    ∃ e : StateSpace p A S ≃ₗ[ℂ]
        UniversalConstruction.space (gluedValue hp hA : Cofilling S → Filling S → ℂ),
      ∀ (E : ExtendedSurface) [IsEmpty E.surface.carrier] (M : ExtendedBordismB E S)
        (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier),
        e (StateSpace.mk p A M L) = Submodule.Quotient.mk
          (Finsupp.single (⟨⟨E, inferInstance⟩, M, L⟩ : Filling S) (1 : ℂ)) :=
  ⟨Submodule.quotEquivOfEq _ _ (stateKernel_eq_ker hp hA S), fun _ _ _ _ => rfl⟩

/-- A generator whose pairings are `c` times those of another one gives `c` times its vector. -/
theorem mk_single_eq_smul (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) {M M' : Filling S}
    {c : ℂ} (h : ∀ N, gluedValue hp hA N M' = c * gluedValue hp hA N M) :
    (stateKernel p A S).mkQ (Finsupp.single M' 1) =
      c • (stateKernel p A S).mkQ (Finsupp.single M 1) := by
  rw [← map_smul, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    stateKernel_eq_ker hp hA, LinearMap.mem_ker]
  refine Finsupp.lhom_ext fun N d => ?_
  simp [UniversalConstruction.pairing, h]

/-- **The weight only rescales a vector**: a change by `k` multiplies it by `κ ^ k`. -/
theorem mk_weight_add (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    [IsEmpty E.surface.carrier] (M : ExtendedBordismB E S)
    (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier) (k : ℤ) :
    StateSpace.mk p A (⟨M.toBordismB, M.weight + k⟩ : ExtendedBordismB E S) L =
      kappa p A ^ k • StateSpace.mk p A M L := by
  refine mk_single_eq_smul hp hA fun N => ?_
  obtain ⟨X, LX, j₁, j₂, ⟨hB, β, hβ, hw⟩, hL, hE, hE', m, U, v, h1, h2, h3, h4, hz⟩ :=
    (isGluedValue_iff hp hA N ⟨⟨E, inferInstance⟩, M, L⟩ _).2 rfl
  refine ((isGluedValue_iff hp hA N
    ⟨⟨E, inferInstance⟩, ⟨M.toBordismB, M.weight + k⟩, L⟩ _).1 ⟨⟨X.toBordismB, X.weight + k⟩, LX,
      j₁, j₂, ⟨hB, β, hβ, ?_⟩, hL, hE, hE', m, U, v, h1, h2, h3, h4, ?_⟩).symm
  · change X.weight + k = M.weight + k + N.2.1.weight - _
    rw [hw]
    change M.weight + N.2.1.weight - _ + k = _
    ring
  · rw [hz, ← mul_assoc, ← zpow_add₀ (kappa_ne_zero hp hA), add_comm]

/-- **One 3-manifold is enough**: the framed links in any one connected 3-manifold with connected
boundary `S` span the state space. -/
theorem span_range_mk (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    [ConnectedSpace S.surface.carrier] [IsEmpty E.surface.carrier] (M : ExtendedBordismB E S)
    [ConnectedSpace M.toBordismB.carrier] :
    Submodule.span ℂ (range (StateSpace.mk p A M)) = ⊤ := by
  obtain ⟨z₀⟩ : Nonempty M.toBordismB.carrier := inferInstance
  rw [eq_top_iff, ← Export.bhmvSpace_span_vector_avoiding_eq_top_proved p hp A hA S E M z₀]
  refine Submodule.span_mono ?_
  rintro _ ⟨L, -, rfl⟩
  exact mem_range_self L

end Checks.WRT
