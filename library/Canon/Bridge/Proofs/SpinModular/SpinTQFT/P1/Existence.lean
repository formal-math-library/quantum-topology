/-
The spin theory of quantum sl₂ at levels k ≡ 2 mod 4 on bordisms with p₁-structure.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.P1.Anomaly
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.P1.Caps
import Canon.Lemmas.Bordism.P1.DefectIntegral
import Canon.Lemmas.Bordism.P1.Proofs.ExchangeInvariant
import Canon.Lemmas.WRT.WittenValue

/-!
# The spin theory of `sl₂` on bordisms with `p₁`-structure

The spin theory on bordisms with weights changes by a power of one number with the weight.  Minus a
third of the Hirzebruch defect of closed manifolds with `p₁`-structure satisfies the exchange rule
of the weights, so it gives scalars on all bordisms with `p₁`-structure that take this anomaly away.

## Main results

* `WRT.exists_spinP1TQFT`: the theory and its numbers.
-/

open scoped Manifold ContDiff
open BordismB

noncomputable section

namespace BordismB.SpinP1Bordism

variable {M : Type} [TopologicalSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {p₀ : Manifold.OrientedFrameBundle o}
  {σ : Manifold.SpinStructureB o p₀}

/-- The defect of a closed bordism is that of the manifold. -/
theorem IsClosedManifold.defect_eq [T2Space M] {α : Manifold.P1Lift o 0} {s : ℝ}
    {X : SpinP1Bordism SpinP1Surface.empty SpinP1Surface.empty} (h : X.IsClosedManifold σ α)
    (hs : IsHirzebruchDefect α s) : X.toP1Cobordism.defect = s := by
  obtain ⟨-, Φ, ⟨-, hΦ, -⟩, β, hαβ, hβ⟩ := h
  have hc : ContMDiff (𝓡 3) (𝓡∂ (2 + 1)) 1 Φ := Φ.contMDiff.of_le (by simp)
  have hs' := hs.of_homotopic (Manifold.P1Lift.homotopic_equivalence.symm hαβ)
  rw [show β = X.p1Structure.comap hΦ hc X.p1Structure.add_finrank from
    Manifold.P1Lift.ext_toFun (funext fun x => LinearMap.ext fun u => hβ x u)] at hs'
  exact ((isHirzebruchDefect_iff_eq Φ hΦ hc).1 hs').symm

/-- A closed spin manifold with a `p₁`-structure is a closed bordism. -/
theorem exists_isClosedManifold {X : SpinBordism SpinSurface.empty SpinSurface.empty}
    (h : X.IsSpinManifold σ) (α : Manifold.P1Lift o 0) :
    ∃ X : SpinP1Bordism SpinP1Surface.empty SpinP1Surface.empty, X.IsClosedManifold σ α := by
  have : IsEmpty SpinP1Surface.empty.manifold.carrier := ExtendedSurface.isEmpty_surface_empty
  obtain ⟨hX, Φ, hσ⟩ := h
  have hΦ : o.Preserves X.toBordismB.orientation Φ := hσ.choose_spec.1
  have hΦ' : X.toBordismB.orientation.Preserves o Φ.symm := hΦ.diffeomorph_symm
  have hc : ContMDiff (𝓡 3) (𝓡∂ (2 + 1)) 1 Φ := Φ.contMDiff.of_le (by simp)
  have hc' : ContMDiff (𝓡∂ (2 + 1)) (𝓡 3) 1 Φ.symm := Φ.symm.contMDiff.of_le (by simp)
  refine ⟨⟨X.toBordismB, α.comap hΦ' hc' (by simp), fun y => isEmptyElim y, fun y => isEmptyElim y,
    X.spin, X.restricts_in, X.restricts_out⟩, hX, Φ, hσ, α,
    Manifold.P1Lift.homotopic_equivalence.refl α, fun x u => ?_⟩
  have hid : ∀ (e : M → M), e = id → ∀ (h : o.Preserves o e) (hc : ContMDiff (𝓡 3) (𝓡 3) 1 e),
      α.comap h hc α.add_finrank = α := by
    rintro _ rfl h hc
    exact α.comap_id h hc
  have hs : ⇑Φ.symm ∘ ⇑Φ = id := funext Φ.symm_apply_apply
  have hp : o.Preserves o (⇑Φ.symm ∘ ⇑Φ) := hs ▸ fun x => o.preservesAt_id x
  have h := α.comap_comap hΦ hΦ' hp hc hc' α.add_finrank (by simp)
  exact (congrArg (fun β => β.toFun x u) (h.trans (hid _ hs hp _))).symm

end BordismB.SpinP1Bordism

namespace WRT

/-- The constant `η ⟨ω⟩_{U₊}` is not zero. -/
theorem exists_units_eq_kappa {k : ℕ} {A : ℂˣ} (hA : orderOf A = 4 * (k + 2)) :
    ∃ Δ : ℂˣ, (Δ : ℂ) = kappa (2 * (k + 2)) A := by
  have hA' : IsPrimitiveRoot (A : ℂ) (4 * (k + 2)) :=
    IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.iff_orderOf.2 hA)
  have hl : levelColours (2 * (k + 2)) = Finset.range (k + 2 - 1) := by simp [levelColours]
  have hκ : kappa (2 * (k + 2)) A ≠ 0 := by
    rw [kappa, hl]
    exact mul_ne_zero (eta_ne_zero_of_orderOf hA) (colouredStabilizer_one_ne_zero A (by omega) hA')
  exact ⟨Units.mk0 _ hκ, rfl⟩

/-- **The spin theory of quantum `sl₂` on bordisms with `p₁`-structure.**  Its number of a closed
connected manifold is `c κ^(-h) η z`, for the spin part `z` of the invariant and the defect `h`. -/
theorem exists_spinP1TQFT (k : ℕ) (hk4 : k % 4 = 2) (A : ℂˣ) (hA : orderOf A = 4 * (k + 2)) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ κ : ℂˣ, (κ : ℂ) ^ 3 = kappa (2 * (k + 2)) A → ∃ Z : SpinP1TQFT,
      ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
        (o : Manifold.Orientation (𝓡 3) M) (p₀ : Manifold.OrientedFrameBundle o)
        (α : Manifold.P1Lift o 0),
        (∃! h : ℤ, IsHirzebruchDefect α h) ∧
        (∀ σ : Manifold.SpinStructureB o p₀,
          ∃ X : SpinP1Bordism SpinP1Surface.empty SpinP1Surface.empty, X.IsClosedManifold σ α) ∧
        (∀ (σ : Manifold.SpinStructureB o p₀)
          (X : SpinP1Bordism SpinP1Surface.empty SpinP1Surface.empty) (h : ℤ) (z : ℂ),
          X.IsClosedManifold σ α → IsHirzebruchDefect α h → IsSpinPartValue (k + 2) A σ z →
            Z.closedValue X = c * ((κ ^ (-h) : ℂˣ) * (eta (2 * (k + 2)) A * z))) ∧
        ∀ X : Manifold.SpinStructureB o p₀ →
            SpinP1Bordism SpinP1Surface.empty SpinP1Surface.empty,
          (∀ σ, (X σ).IsClosedManifold σ α) →
            ∀ (h : ℤ) (z : ℂ), IsHirzebruchDefect α h → IsPairValue (2 * (k + 2)) A M o ∅ z →
              ∑ᶠ σ, Z.closedValue (X σ) = c * ((κ ^ (-h) : ℂˣ) * z) := by
  obtain ⟨Z, c, hc, hZ, h⟩ := exists_spinExtendedTQFT_isWeightScalar k hk4 A hA
  have hη := eta_ne_zero_of_orderOf hA
  refine ⟨c / eta (2 * (k + 2)) A, div_ne_zero hc hη, fun κ hκ => ?_⟩
  obtain ⟨l, hl⟩ : ∃ l, Complex.exp l = κ := ⟨_, Complex.exp_log κ.ne_zero⟩
  obtain ⟨C, hC⟩ := P1Cobordism.exists_p1Scalars_of_caps P1Cobordism.isExchangeInvariant_defect
    (fun S => (nonempty_p1Cobordism_from_empty S).some)
    (fun S => (nonempty_p1Cobordism_to_empty S).some) (3 * l)
  have lag (S : BordismB.ClosedOrientedManifold 2) : S.Lagr :=
    ⟨_, S.exists_isLagrangianB.choose_spec⟩
  rw [← hκ, ← hl, ← Complex.exp_nat_mul] at hZ
  have key : ∀ {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      {o : Manifold.Orientation (𝓡 3) M} {p₀ : Manifold.OrientedFrameBundle o}
      {α : Manifold.P1Lift o 0} {σ : Manifold.SpinStructureB o p₀}
      {X : SpinP1Bordism SpinP1Surface.empty SpinP1Surface.empty} {s : ℤ} {z : ℂ},
      X.IsClosedManifold σ α → IsHirzebruchDefect α s → IsSpinPartValue (k + 2) A σ z →
        (C.theory hZ lag).closedValue X =
          c / eta (2 * (k + 2)) A * ((κ ^ (-s) : ℂˣ) * (eta (2 * (k + 2)) A * z)) := by
    intro M _ _ _ _ _ _ o p₀ α σ X s z hX hs hz
    have hexp : Complex.exp (3 * l * ((-((s : ℝ) / 3) : ℝ) : ℂ)) = (κ ^ (-s) : ℂˣ) := by
      rw [Units.val_zpow_eq_zpow_val, ← hl, ← Complex.exp_int_mul]
      push_cast
      ring_nf
    obtain ⟨hX', Φ, hσ, -⟩ := id hX
    rw [mul_left_comm _ (eta _ A), ← mul_assoc (c / _), div_mul_cancel₀ _ hη,
      C.closedValue_theory hZ lag, (h M o p₀ σ).2 X.toSpinBordism z ⟨hX', Φ, hσ⟩ hz, ← hexp,
      ← hX.defect_eq hs, mul_left_comm]
    exact congrArg (fun w => c * (w * z)) (hC X.toP1Cobordism)
  refine ⟨C.theory hZ lag, fun M _ _ _ _ _ _ o p₀ α => ⟨?_, fun σ => ?_,
    fun σ X s z hX hs hz => key hX hs hz, fun X hX s τ hs hτ => ?_⟩⟩
  · obtain ⟨s, hs, hu⟩ := existsUnique_isHirzebruchDefect α
    obtain ⟨n, rfl⟩ := hs.exists_int_eq
    exact ⟨n, hs, fun m hm => by exact_mod_cast hu m hm⟩
  · obtain ⟨X, hX⟩ := (h M o p₀ σ).1
    exact SpinP1Bordism.exists_isClosedManifold hX α
  · obtain ⟨-, hex, -, hsum⟩ := spinParts_of_orderOf k hk4 A hA o p₀
    choose t ht using fun σ => (hex σ).exists
    rw [(hsum t ht τ).1 hτ, ← smul_eq_mul (κ ^ (-s) : ℂˣ).val, smul_finsum,
      ← smul_eq_mul (c / _), smul_finsum]
    exact finsum_congr fun σ => key (hX σ) hs (ht σ)

end WRT

end
