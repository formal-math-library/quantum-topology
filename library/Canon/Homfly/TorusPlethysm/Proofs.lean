/-
The formula of Morton and Manchón for the satellites of torus knots: proof.
-/
import Canon.Homfly.TorusPlethysm.Statements
import Canon.Lemmas.Homfly.Annulus.TuraevClosure
import Canon.Lemmas.Homfly.AnnulusMulLaws
import Canon.Lemmas.Homfly.PlaneValue.Functional
import Canon.Lemmas.Homfly.Satellite.TorusTubeValue
import Canon.Lemmas.Homfly.TorusPlethysm.AdamsVanishing
import Canon.Lemmas.Homfly.TorusPlethysm.Clauses
import Canon.Lemmas.Homfly.TorusPlethysm.Coefficients
import Canon.Lemmas.Homfly.TorusPlethysm.SatelliteDescent
import Canon.Lemmas.Homfly.TorusPlethysm.Specialisation
import Canon.Lemmas.Homfly.TorusPlethysm.Values

/-!
# Satellites of torus knots in the skein of the annulus: proof

The coefficients embed into a field in which `s` is transcendental and `v` is transcendental over
a subfield with `w`; there the closures of braids are Turaev's polynomial algebra, so all
identities between closed braids descend.  The satellite of the torus knot is the closure of the
torus braid with the pattern, which the seminormal form evaluates, and the values at
`v = s ^ (-N)` are read off the Markov trace.

## Main results

* `Homfly.Annulus.pushMap_idempotentClosure_torusKnot_proved`.
-/

noncomputable section

namespace Homfly.Annulus

open MvPolynomial TorusPlethysm

/-- **The satellites along a tube around a torus knot**, as a linear map. -/
theorem exists_satelliteMap {m : ℕ} (hm : 0 < m) {n : ℤ} (hmn : IsCoprime (m : ℤ) n)
    {E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hE : IsEmbeddingFamily (fun _ => region) region fun _ : Fin 1 => E)
    (hT : IsTorusKnotTube m n E)
    {R : Type*} [CommRing R] (v : Rˣ) (z : R) :
    ∃ Φ : ClosedSkein region 1 v z →ₗ[R] ClosedSkein region 1 v z,
      (∀ a, Φ a = ClosedSkein.pushMap hE 1 v z fun _ => a) ∧
      ∀ (l : ℕ) (β : Braid.BraidGroup l) (hl : l ≤ m * l),
        Φ (braidClosure 1 v z β) = ((v ^ (-(n * l)) : Rˣ) : R) • braidClosure 1 v z
          (Braid.torusBraid (m * l) (l * n) * SkeinAlgebra.castBraid hl β) := by
  refine ⟨(MultilinearMap.ofSubsingleton R _ _ (0 : Fin 1)).symm
    (ClosedSkein.pushMap hE 1 v z), fun a => rfl, fun l β hl => ?_⟩
  show ClosedSkein.pushMap hE 1 v z (fun _ => _) = _
  rw [hT.pushMap_braidClosure hm hmn hE, one_mul, inv_zpow']

-- the instances that are found with the imports of the statement alone
attribute [local instance 1100] ConditionallyCompletePartialOrderSup.toSupSet
  AddMonoidAlgebra.instModule

/-- Proof of `Homfly.Annulus.pushMap_idempotentClosure_torusKnot`.

Route: of the results that Morton and Manchón cite, Turaev's polynomial algebra of closed braids is
`Homfly.Annulus.polynomialMap_closure_injective`, the basis `Q_λ` and its isomorphism with the Schur
functions `Homfly.TorusPlethysm.linearIndependent_and_span_eq`, the framing factor of Aiston and
Morton `Homfly.TorusPlethysm.apply_idempotentClosure_twist`, the Homfly polynomial
`Homfly.planeValue`, and the integral traces of Rosso and Jones, with their values as coefficients
of plethysms, `HeckeAlgebraB.ContentRep.exists_torusPlethysm_schur`.
Departure: they compare both sides at every `v = s^(-N)` through coloured invariants and Turaev's
trace formula for satellites, and read the traces off the characters of an `m`-cycle and the hook
expansion of the power sum; none of this is used.  Here the closure of the torus braid with the
pattern is evaluated in the seminormal form of the Hecke algebra
(`Homfly.Annulus.exists_closure_torusBraid_mul`) and descends to the coefficients
(`Homfly.TorusPlethysm.apply_idempotentClosure`); the values at `v = s^(-N)` are those of the Markov
trace (`Homfly.TorusPlethysm.apply_pushMap_idempotentClosure`). -/
theorem pushMap_idempotentClosure_torusKnot_proved (m : ℕ) (hm : 0 < m) (n : ℤ)
    (hmn : Int.gcd m n = 1) (R : Type*) [CommRing R] [Algebra (MvPolynomial (Fin 2) ℤ) R]
    [IsLocalization (Submonoid.closure
      (Set.range (X : Fin 2 → MvPolynomial (Fin 2) ℤ) ∪
        Set.range fun r : ℕ => (X 1 : MvPolynomial (Fin 2) ℤ) ^ (2 * m * (r + 1)) - 1)) R]
    (v w : Rˣ) (hv : (v : R) = algebraMap (MvPolynomial (Fin 2) ℤ) R (X 0))
    (hw : (w : R) = algebraMap (MvPolynomial (Fin 2) ℤ) R (X 1)) :
    let x : Rˣ := 1
    let s : Rˣ := w ^ m
    let z : R := (s : R) - ↑s⁻¹
    let κ : YoungDiagram → ℤ := fun μ => 2 * μ.contentSum
    let twist : YoungDiagram → Rˣ := fun μ => v ^ (-(μ.cells.card : ℤ)) * s ^ κ μ
    let e : ClosedSkein region x v z := ClosedSkein.mk x v z (ClosedLink.empty region)
    let M := mul x v z
    let Map := EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)
    let reg : Fin 1 → Set ℂ := fun _ => region
    (∀ a b c, M a b = M b a ∧ M (M a b) c = M a (M b c) ∧ M e a = a) ∧
    (∃ Q : YoungDiagram → ClosedSkein region x v z,
      ∀ μ, IsIdempotentClosure x v s μ (Q μ)) ∧
    (∃ E : Map, IsTorusKnotTube m n E) ∧
    (∃ E : Map, IsTorusKnotTube 1 1 E) ∧
    (∃! X₀ : ClosedSkein Set.univ x v z →ₗ[R] R, IsFramedHomflyPolynomial x v z X₀) ∧
    (∃! ψ, SymmetricFunction.IsPowerSumPlethysm m ψ) ∧
    ∀ Q : YoungDiagram → ClosedSkein region x v z,
      (∀ μ, IsIdempotentClosure x v s μ (Q μ)) →
    (LinearIndependent R Q ∧
      Submodule.span R (Set.range Q) = ⨆ k : ℕ, closureSpan x v z k ∧
      ∃ f : MvPolynomial ℕ R →ₗ[R] ClosedSkein region x v z,
        f 1 = e ∧ (∀ p q, f (p * q) = M (f p) (f q)) ∧
        Function.Injective f ∧ LinearMap.range f = ⨆ k : ℕ, closureSpan x v z k ∧
        ∀ μ, f (SymmetricFunction.schur R μ) = Q μ) ∧
    (∀ (E : Map)
      (hE : IsEmbeddingFamily reg region (fun _ : Fin 1 => E)), IsTorusKnotTube 1 1 E →
      ∀ μ, ClosedSkein.pushMap hE x v z (fun _ => Q μ) =
        (twist μ : R) • Q μ) ∧
    ∀ X₀ : ClosedSkein Set.univ x v z →ₗ[R] R, IsFramedHomflyPolynomial x v z X₀ →
    ∃ hI : IsEmbeddingFamily reg Set.univ
        (fun _ : Fin 1 => (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))),
    let ev : YoungDiagram → R := fun μ => X₀ (ClosedSkein.pushMap hI x v z (fun _ => Q μ))
    let u : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
    let dimq : ℕ → YoungDiagram → RatFunc ℚ := fun N μ =>
      RatFunc.eval (algebraMap ℚ (RatFunc ℚ)) (RatFunc.X ^ (m * N))
        (QuantumGroup.slQuantumDimension N μ)
    let IsSpec : ℕ → (R →+* RatFunc ℚ) → Prop := fun N φ =>
      φ w = ((u ^ N : (RatFunc ℚ)ˣ) : RatFunc ℚ) ∧
      φ v = ((u ^ (-((m : ℤ) * N ^ 2)) : (RatFunc ℚ)ˣ) : RatFunc ℚ)
    (∀ N : ℕ, 0 < N → ∃ φ, IsSpec N φ ∧ ∀ μ, φ (ev μ) = dimq N μ ∧
      (μ.colLen 0 ≤ N → φ (twist μ : R) =
        (((QuantumGroup.slDatum N).twistScalar (u ^ m) (μ.slWeight N) *
          u ^ ((m : ℤ) * μ.cells.card ^ 2) : (RatFunc ℚ)ˣ) : RatFunc ℚ))) ∧
    ∀ lam, ∃ c : YoungDiagram →₀ ℤ,
      (∀ μ ∈ c.support, μ.cells.card = m * lam.cells.card) ∧
      (∀ ψ, SymmetricFunction.IsPowerSumPlethysm m ψ →
        ψ (SymmetricFunction.schur ℤ lam) =
          c.sum (fun μ a => a • SymmetricFunction.schur ℤ μ)) ∧
      (∀ N : ℕ, 0 < N →
        let cN := (c.filter (·.colLen 0 ≤ N)).mapDomain (·.slWeight N)
        if lam.colLen 0 ≤ N then
          (QuantumGroup.slDatum N).IsAdamsExpansion m (lam.slWeight N) cN else cN = 0) ∧
      let T : YoungDiagram → R := fun μ =>
        ((v ^ (-(n * lam.cells.card)) * w ^ (n * κ μ) : Rˣ) : R)
      ∀ (E : Map)
        (hE : IsEmbeddingFamily reg region (fun _ : Fin 1 => E)), IsTorusKnotTube m n E →
      ClosedSkein.pushMap hE x v z (fun _ => Q lam) =
        c.sum (fun μ a => ((a : R) * T μ) • Q μ) ∧
      ∃ hE' : IsEmbeddingFamily reg Set.univ (fun _ : Fin 1 => E),
      let P : R := X₀ (ClosedSkein.pushMap hE' x v z (fun _ => Q lam))
      P = c.sum (fun μ a => (a : R) * T μ * ev μ) ∧
      ∀ (N : ℕ) (φ : R →+* RatFunc ℚ), 0 < N → IsSpec N φ →
        φ P = ((u ^ (n * (m : ℤ) ^ 2 * lam.cells.card ^ 2) : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
          c.sum fun μ a => (a : RatFunc ℚ) *
            (((QuantumGroup.slDatum N).twistScalar u (μ.slWeight N) ^ n : (RatFunc ℚ)ˣ) :
              RatFunc ℚ) * dimq N μ := by
  intro x s z κ twist e M Map reg
  subst x
  have hcop : IsCoprime (m : ℤ) n := Int.isCoprime_iff_gcd_eq_one.2 hmn
  have hsz : IsUnit z := TorusPlethysm.isUnit_sub_inv (m := m) hw
  have ht : HeckeAlgebraB.ContentRep.Admissible (s * s) := TorusPlethysm.admissible_sq (m := m) hw
  obtain ⟨K, iF, iC, σ, hinj, hst, k, hwk, hvk⟩ := exists_embedding hv hw hm
  set v' : Kˣ := Units.map (σ : R →* K) v
  set s' : Kˣ := Units.map (σ : R →* K) s
  have hs' : σ s = (s' : K) := rfl
  have h : ParamMap σ 1 v z 1 v' ((s' : K) - ((s'⁻¹ : Kˣ) : K)) := by
    refine ⟨by simp, rfl, ?_⟩
    rw [show z = (s : R) - ((s⁻¹ : Rˣ) : R) from rfl, map_sub, ← map_inv]
    rfl
  have hs'w : (s' : K) = σ w ^ m := by simp [s', s]
  have hst' : Transcendental ℤ (s' : K) := hs'w ▸ hst
  have hz' : IsUnit ((s' : K) - ((s'⁻¹ : Kˣ) : K)) := h.map_z ▸ hsz.map σ
  have hK : ∀ f : MvPolynomial ℕ K →ₗ[K] ClosedSkein region 1 v' ((s' : K) - ((s'⁻¹ : Kˣ) : K)),
      (∀ p q, f (p * q) = mul 1 v' _ (f p) (f q)) →
      f 1 = ClosedSkein.mk 1 v' _ (ClosedLink.empty region) →
      (∀ j, f (X j) = braidClosure 1 v' _
        ((List.finRange (j + 1 - 1)).map (Braid.BraidGroup.σ (n := j + 1))).prod) →
      Function.Injective f := fun f hmul hf1 hX =>
    polynomialMap_closure_injective hmul hf1 hX hz' (φ := RingHom.id K)
      Function.injective_id (x' := 1) (v' := v') (s' := s') rfl rfl
      (by rw [RingHom.id_apply, Units.val_inv_eq_inv_val]) hvk hst' k.one_mem
      (hs'w ▸ pow_mem hwk m)
  let V : ClosedSkein Set.univ 1 v z →ₗ[R] R := planeValue 1 v hsz
  obtain ⟨zi, hzi⟩ := hsz.exists_left_inv
  have hspan := exists_mk_eq_smul_empty (1 : Rˣ) v z hzi
  have hV1 : V (ClosedSkein.mk 1 v z (ClosedLink.empty Set.univ)) = 1 :=
    planeValue_empty 1 v hsz
  refine ⟨fun a b c => ⟨mul_comm' a b, mul_assoc' a b c, empty_mul a⟩,
    ⟨fun μ => (exists_isIdempotentClosure 1 v s ht μ).choose,
      fun μ => (exists_isIdempotentClosure 1 v s ht μ).choose_spec⟩,
    ⟨torusTube m n, isTorusKnotTube_torusTube hm hcop⟩,
    ⟨torusTube 1 1, isTorusKnotTube_torusTube Nat.one_pos isCoprime_one_right⟩,
    ⟨V, ⟨hV1, fun a => ?_⟩, fun X hX => ?_⟩, SymmetricFunction.existsUnique_isPowerSumPlethysm hm,
    fun Q hQ => ⟨linearIndependent_and_span_eq h hs' hst' hinj hK ht hQ, fun E hE hT μ => ?_,
      fun X₀ hX₀ => ?_⟩⟩
  · induction a using ClosedSkein.induction_mk with
    | zero => rw [map_zero, zero_smul]
    | add a b ha hb => rw [map_add, add_smul, ha, hb]
    | smul r L =>
      obtain ⟨c, hc⟩ := hspan L
      simp only [hc, map_smul, hV1, smul_eq_mul, mul_one, smul_smul]
  · refine LinearMap.ext fun y => ?_
    induction y using ClosedSkein.induction_mk with
    | zero => simp only [map_zero]
    | add a b ha hb => simp only [map_add, ha, hb]
    | smul r L =>
      obtain ⟨c, hc⟩ := hspan L
      simp only [hc, map_smul, hX.1, hV1]
  · obtain ⟨Φ, hΦE, hΦ⟩ := exists_satelliteMap Nat.one_pos
      isCoprime_one_right hE hT v z
    rw [← hΦE]
    exact apply_idempotentClosure_twist h hs' hst'
      (injOn_map_iSup_closureSpan h hinj hK) hQ hΦ μ
  have hI := isEmbeddingFamily_id_univ
  refine ⟨hI, ?_⟩
  intro ev u dimq IsSpec
  have hvalue : ∀ {N : ℕ}, 0 < N → ∀ {φ}, IsSpec N φ → ∀ μ, φ (ev μ) = dimq N μ :=
    fun hN φ hφ μ => map_value_eq_slQuantumDimension hm hN hsz rfl hφ.1 hφ.2 hX₀.1 hI
      (hQ μ)
  refine ⟨fun N hN => ?_, fun lam => ?_⟩
  · obtain ⟨φ, hφ⟩ := exists_specialisation hv hw hm hN u rfl
    refine ⟨φ, hφ, fun μ => ⟨hvalue hN hφ μ, fun hμ => ?_⟩⟩
    rw [← zpow_twist_eq_twistScalar m hN hμ u]
    have e1 : Units.map (φ : R →* RatFunc ℚ) v = u ^ (-((m : ℤ) * N ^ 2)) := Units.ext hφ.2
    have e2 : Units.map (φ : R →* RatFunc ℚ) w = u ^ N := Units.ext hφ.1
    show ((Units.map (φ : R →* RatFunc ℚ) (twist μ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) = _
    simp only [twist, s, κ, map_mul, map_zpow, map_pow, e1, e2]
    rfl
  obtain ⟨c, hcard, hc⟩ := SymmetricFunction.exists_isPowerSumPlethysm_schur_eq hm lam
  obtain ⟨ψ, hψ, -⟩ := SymmetricFunction.existsUnique_isPowerSumPlethysm hm
  refine ⟨c, hcard, hc, fun N hN => ?_, ?_⟩
  · intro cN
    split_ifs with hlam
    · exact isAdamsExpansion_mapDomain_filter hm hN hlam c hψ (hc ψ hψ)
    · exact mapDomain_filter_eq_zero hm hN (not_le.1 hlam) c hψ (hc ψ hψ)
  intro T E hE hT
  obtain ⟨Φ, hΦE, hΦ⟩ := exists_satelliteMap hm hcop hE hT v z
  have hsat : ClosedSkein.pushMap hE 1 v z (fun _ => Q lam) =
      c.sum (fun μ a => ((a : R) * T μ) • Q μ) := by
    rw [← hΦE]
    exact apply_idempotentClosure h hs' hst' (injOn_map_iSup_closureSpan h hinj hK) hQ hm rfl
      hcop hΦ hψ lam (hc ψ hψ)
  refine ⟨hsat, hE.of_subset (fun _ _ => by simp [thickening]), ?_⟩
  intro P
  have hP : P = c.sum (fun μ a => (a : R) * T μ * ev μ) := by
    let L : ClosedSkein region 1 v z →ₗ[R] R := X₀ ∘ₗ
      (MultilinearMap.ofSubsingleton R _ _ (0 : Fin 1)).symm (ClosedSkein.pushMap hI 1 v z)
    show X₀ _ = _
    rw [← ClosedSkein.pushMap_id_pushMap hE hI, hsat]
    show L _ = _
    simp only [Finsupp.sum, map_sum, map_smul, smul_eq_mul]
    rfl
  refine ⟨hP, fun N φ hN hφ => ?_⟩
  rw [hP, map_finsuppSum, Finsupp.mul_sum]
  refine Finsupp.sum_congr fun μ hμ => ?_
  rw [map_mul, map_mul, map_intCast, hvalue hN hφ μ]
  rcases le_or_gt (μ.colLen 0) N with hcol | hcol
  · have e1 : Units.map (φ : R →* RatFunc ℚ) v = u ^ (-((m : ℤ) * N ^ 2)) := Units.ext hφ.2
    have e2 : Units.map (φ : R →* RatFunc ℚ) w = u ^ N := Units.ext hφ.1
    have eT : φ (T μ) = (((u ^ (n * (m : ℤ) ^ 2 * (lam.cells.card : ℤ) ^ 2)) *
        (QuantumGroup.slDatum N).twistScalar u (μ.slWeight N) ^ n : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
      rw [← zpow_term_eq_twistScalar hN hcol (hcard μ hμ) u n]
      show ((Units.map (φ : R →* RatFunc ℚ)
        (v ^ (-(n * lam.cells.card)) * w ^ (n * κ μ)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) = _
      simp only [κ, map_mul, map_zpow, e1, e2]
      rfl
    rw [eT, Units.val_mul]
    ring
  · have h0 : dimq N μ = 0 := by
      simp only [dimq, QuantumGroup.slQuantumDimension, if_neg (not_le.2 hcol), RatFunc.eval_zero]
    rw [h0]
    ring

end Homfly.Annulus
