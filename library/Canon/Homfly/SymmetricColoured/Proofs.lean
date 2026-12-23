/-
The symmetrically coloured HOMFLY-PT invariants of a knot are q-holonomic: proof.
-/
import Canon.Homfly.SymmetricColoured.Statements
import Canon.Lemmas.Homfly.SymmetricColoured.Reduced

/-!
# Proof that the symmetrically coloured HOMFLY-PT invariants are q-holonomic

* `Homfly.exists_recursion_symmetricColouredHomfly_proved`: the recursion and its normal form.
-/

noncomputable section

namespace Homfly

open Polynomial QuantumGroup
open scoped Manifold

/-- **Symmetrically coloured HOMFLY-PT invariants are q-holonomic.**

Route: Garoufalidis, Lauda and Lê close a braid (Alexander's theorem,
`Homfly.SymColour.exists_word_of_framing_eq_zero`), take from Wenzl that one function of `q` and `a`
has the invariants of all `U_q(sl_N)` as values (`Homfly.SymColour.existsUnique_isReduced`,
`Homfly.SymColour.specialises_reduced`), evaluate webs by skew Howe duality and cite that multisums
of `q`-proper functions are `q`-holonomic (`QHolonomic.IsQMultisum.hasGrowth`,
`Homfly.SymColour.exists_recurrence_of_hasGrowth`). Departure: no webs, no skew Howe duality, no
braiding by divided powers, no exchange of rows and columns. Alternating sums of traces on weight
spaces, Weyl's character formula inverted, write the invariant of `S^r` as a sum over partitions of
such multisums (`Homfly.SymColour.exists_recurrence_reducedColouredSum`); the values of `U_q(sl_N)`
determine it (`Homfly.SymColour.eq_of_forall_exists_specialises`). A primitive operator that kills
almost all terms kills all, as `S^r` and `S^(N - r)` agree at `a = q ^ (-N)` by transposition and
the reflection of the Dynkin diagram (`Homfly.SymColour.isRecursion_of_eventually`). -/
theorem exists_recursion_symmetricColouredHomfly_proved
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    (∃! P, IsReducedSymmetricColouredHomfly K P) ∧
      ∀ P, IsReducedSymmetricColouredHomfly K P →
      let t : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
      let Specializes : (ℕ → AQField) → Prop := fun P' =>
        ∀ N : ℕ, 2 ≤ N → ∀ C : CartanDatum (Fin (N - 1)),
          C.cartan = CartanMatrix.A (N - 1) → (∀ i, C.d i = 1) →
        ∀ (r : ℕ) (y y₀ : RatFunc ℚ),
          QuantumInvariant.IsLinkValue C t ⟨K.toSphere, fun _ => 0⟩
            (fun _ j => if (j : ℕ) = 0 then (r : ℤ) else 0) y →
          QuantumInvariant.IsLinkValue C t ⟨Knot.unknot.toSphere, fun _ => 0⟩
            (fun _ j => if (j : ℕ) = 0 then (r : ℤ) else 0) y₀ →
          let φ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] RatFunc ℚ :=
            MvPolynomial.aeval ![((t ^ (N * N) : (RatFunc ℚ)ˣ) : RatFunc ℚ), ↑(t ^ N)]
          ∃ p d : MvPolynomial (Fin 2) ℚ, φ d ≠ 0 ∧
            P' r * algebraMap (MvPolynomial (Fin 2) ℚ) AQField d =
              algebraMap (MvPolynomial (Fin 2) ℚ) AQField p ∧
            φ p / φ d * y₀ = y
      Specializes P ∧ (∀ P', Specializes P' → P' = P) ∧ P 0 = 1 ∧
      (K.IsotopicB Knot.unknot → ∀ r, P r = 1) ∧
      let Least : AQField[X][X] → Prop := fun α =>
        α ≠ 0 ∧ QHolonomic.IsRecursion (AQField.q : AQField) P α ∧
          ∀ β, β ≠ 0 → QHolonomic.IsRecursion (AQField.q : AQField) P β →
            α.natDegree ≤ β.natDegree
      let inF : (MvPolynomial (Fin 2) ℚ)[X][X] → AQField[X][X] := fun γ =>
        γ.map (mapRingHom (algebraMap (MvPolynomial (Fin 2) ℚ) AQField))
      QHolonomic.recursionIdeal (AQField.q : AQField) (fun n : Unit → ℕ => P (n ())) ≠ ⊥ ∧
      (∃ α, α ≠ 0 ∧ QHolonomic.IsRecursion (AQField.q : AQField) P α) ∧
      (∀ α β, Least α → Least β → ∃ u v : AQField[X], u ≠ 0 ∧ v ≠ 0 ∧ C u * α = C v * β) ∧
      (∃ γ : (MvPolynomial (Fin 2) ℚ)[X][X], γ.IsPrimitive ∧ Least (inF γ) ∧
        γ.map (mapRingHom (MvPolynomial.aeval (R := ℚ)
          ![(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ), 1]).toRingHom) ≠ 0) ∧
      ∀ γ γ' : (MvPolynomial (Fin 2) ℚ)[X][X], γ.IsPrimitive → γ'.IsPrimitive →
        Least (inF γ) → Least (inF γ') → ∃ c : ℚ, c ≠ 0 ∧ γ' = c • γ := by
  classical
  refine ⟨SymColour.existsUnique_isReduced K, fun P hP => ?_⟩
  intro t Specializes
  have ht : ¬ IsOfFinOrder t :=
    QuantumInvariant.not_isOfFinOrder_of_transcendental _ SymColour.transcendental_t.1
  have hφ : ∀ n : ℕ, (MvPolynomial.aeval ![((t ^ ((n + 1) * (n + 1)) : (RatFunc ℚ)ˣ) : RatFunc ℚ),
      ↑(t ^ (n + 1))] : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] RatFunc ℚ) =
      SymColour.powHom (t ^ (n + 1)) ((n + 1 : ℕ) : ℤ) := fun n => by
    rw [SymColour.powHom, zpow_natCast, ← pow_mul]
  have hspec : Specializes P := by
    intro N hN C hC hd r y y₀ hy hy₀ φ
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    obtain rfl : C = CartanDatum.typeA n := by
      obtain ⟨cartan, d, h1, h2, h3, h4⟩ := C
      obtain rfl : cartan = CartanMatrix.A n := hC
      obtain rfl : d = fun _ => 1 := funext hd
      rfl
    obtain ⟨⟨p, d, hd', he, hv⟩, hne⟩ := SymColour.specialises_reduced hP hy hy₀
    rw [← hφ] at hd' hv
    refine ⟨p, d, hd', he, ?_⟩
    rw [hv, mul_div_cancel_right₀ _ hd', div_mul_cancel₀ _ hne]
  refine ⟨hspec, fun P' hP' => funext fun r => ?_, SymColour.reduced_zero hP,
    SymColour.reduced_eq_one hP, ?_⟩
  · refine SymColour.eq_of_forall_exists_specialises (L := RatFunc ℚ) fun B => ?_
    have hdom : (CartanDatum.typeA (B + 1)).IsDominant
        fun j : Fin (B + 1) => if (j : ℕ) = 0 then (r : ℤ) else 0 := fun j => by
      simp only
      split_ifs <;> simp
    obtain ⟨y, hy⟩ := QuantumInvariant.exists_isLinkValue (CartanDatum.typeA (B + 1)) t
      (CartanDatum.isFiniteType_typeA _) ht ⟨K.toSphere, fun _ => 0⟩
      (fun _ j => if (j : ℕ) = 0 then (r : ℤ) else 0) fun _ => hdom
    obtain ⟨y₀, hy₀⟩ := QuantumInvariant.exists_isLinkValue (CartanDatum.typeA (B + 1)) t
      (CartanDatum.isFiniteType_typeA _) ht ⟨Knot.unknot.toSphere, fun _ => 0⟩
      (fun _ j => if (j : ℕ) = 0 then (r : ℤ) else 0) fun _ => hdom
    obtain ⟨h, hne⟩ := SymColour.specialises_reduced hP hy hy₀
    obtain ⟨p, d, hd, he, hv⟩ :=
      hP' (B + 2) (by omega) (CartanDatum.typeA (B + 1)) rfl (fun _ => rfl) r y y₀ hy hy₀
    refine ⟨t ^ (B + 1 + 1), ((B + 1 + 1 : ℕ) : ℤ), y / y₀, ?_, by omega, ?_, h⟩
    · rw [Units.val_pow_eq_pow_val]
      exact SymColour.transcendental_t.2.pow (Nat.succ_pos _)
    · rw [← hφ]
      refine ⟨p, d, hd, he, ?_⟩
      rw [← hv, mul_div_cancel_right₀ _ hne, div_mul_cancel₀ _ hd]
  intro Least inF
  obtain ⟨α₀, h₀, hrec₀⟩ := SymColour.exists_recursion_reduced hP
  have huniq : ∀ α β, Least α → Least β →
      ∃ u v : AQField[X], u ≠ 0 ∧ v ≠ 0 ∧ C u * α = C v * β := fun α β hα hβ =>
    SymColour.recursion_C_mul_eq hα.2.1 hβ.2.1 hα.1 hβ.1 hα.2.2 (hβ.2.2 α hα.1 hα.2.1)
  refine ⟨SymColour.recursionIdeal_ne_bot_of_isRecursion SymColour.pow_q_injective h₀ hrec₀,
    ⟨α₀, h₀, hrec₀⟩, huniq, ?_, fun γ γ' hγ hγ' hl hl' => ?_⟩
  · have hex : ∃ m, ∃ α : AQField[X][X],
        α ≠ 0 ∧ QHolonomic.IsRecursion (AQField.q : AQField) P α ∧ α.natDegree = m :=
      ⟨_, α₀, h₀, hrec₀, rfl⟩
    obtain ⟨α, hα, hrec, hdeg⟩ := Nat.find_spec hex
    obtain ⟨c, γ, hc, hγ, rfl⟩ :=
      SymColour.exists_isPrimitive (R := MvPolynomial (Fin 2) ℚ) hα
    obtain ⟨n₀, hev⟩ := SymColour.eventually_of_C_mul SymColour.pow_q_injective hc hrec
    refine ⟨γ, hγ, ⟨right_ne_zero_of_mul hα, SymColour.isRecursion_of_eventually
      (fun N hN => SymColour.transcendental_negInvPow hN)
      (SymColour.exists_specialises_reflect hP) hev, fun β hβ hβrec => ?_⟩,
      SymColour.map_aeval_one_ne_zero hγ⟩
    calc (inF γ).natDegree = _ := (natDegree_C_mul hc).symm
      _ ≤ β.natDegree := hdeg.trans_le (Nat.find_le ⟨β, hβ, hβrec, rfl⟩)
  · obtain ⟨u, v, hu, hv, he⟩ := huniq _ _ hl hl'
    obtain ⟨r, hr, rfl⟩ := SymColour.exists_isUnit_mul_eq hγ hγ' hu hv he
    obtain ⟨c, hc, rfl⟩ := SymColour.exists_eq_C_of_isUnit hr
    exact ⟨c, hc, by rw [Algebra.smul_def]; rfl⟩

end Homfly
