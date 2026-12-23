/-
Proof of the agreement of the cable invariants with the DAHA-Jones values.
-/
import Canon.EllipticHall.CableInvariant.Statements
import Canon.Lemmas.FurtherTheory.EllipticHall.CableValue
import Canon.Lemmas.SkeinStructure.Deformation.MacdonaldExists
import Canon.Lemmas.SkeinStructure.EllipticHall.RankValue
import Canon.Lemmas.SkeinStructure.Interface.Macdonald
import Canon.Lemmas.SkeinStructure.Macdonald.Degrees
import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-!
# Cable invariants and DAHA-Jones values

The proof of `EllipticHall.HallAlgebra.eval_cable_eq_iteratedJonesValue`.
-/

noncomputable section

namespace EllipticHall.HallAlgebra

open MvPolynomial SymmetricFunction DAHA.TypeA SkeinStructure SkeinStructure.Deformation

/-- Route: the map of Schiffmann and Vasserot to the spherical DAHA is only used through its action
on the symmetric Laurent polynomials in `N` variables
(`SkeinStructure.Deformation.exists_finiteRankRep`): `u_x` acts by the image of the power sum
`∑ X_j^d` under a word with the primitive vector of `x` as first column, times a monomial over
`q^(-d/2) - q^(d/2)`.  Their action on symmetric functions, diagonal on the basis of Macdonald
functions (`SkeinStructure.Macdonald.exists_macdonaldFamily`), is the limit of these in `N`, not
quoted (`SkeinStructure.Deformation.exists_isMacdonaldRepresentation`).  Departure: the action of
`SL₂(ℤ)` on the Hall algebra, by Burban and Schiffmann, is not used, as the generators on a ray
commute and so symmetric functions are placed on it by their power sums
(`SkeinStructure.existsUnique_isRayMap`).  The projections intertwine every `u_z` off the vertical
line (`SkeinStructure.projection_rayElement`), as Macdonald functions project to Macdonald
polynomials (`SkeinStructure.Macdonald.isMacdonaldPolynomial_projection`).  An iterated cabling is
then a monomial times the iterate of Cherednik's maps, and Macdonald's principal specialisation at
`a = t^N` is the value at `(1, t, …, t^(N-1))` of the projection
(`SkeinStructure.principalSpecialization_eval_rank`, `DAHA.TypeA.evalRho_eq_smul_evalPow`), which is
not zero at a Macdonald polynomial (`SkeinStructure.evalRho_ne_zero_of_isMacdonaldPolynomial`): the
monomial is `r^a (r v^n)^b` (`SkeinStructure.eval_cabling`), so `(α, β, γ) = (a + b, -b, b)` in
powers of `r`, `v` and `v^N`. -/
theorem eval_cable_eq_iteratedJonesValue_proved {K : Type*} [Field K] [CharZero K]
    (r v : Kˣ) (hrv : AlgebraicIndependent ℚ ![(r : K), (v : K)]) :
    let q : K := ((r ^ 2 : Kˣ) : K)
    let t : K := ((v ^ 2 : Kˣ) : K)
    let c : ℕ → K := fun k => q⁻¹ ^ k - 1
    let ε : MvPolynomial ℕ K →ₐ[K] Polynomial K := principalSpecialization t Polynomial.X
    Function.Surjective modularImage ∧
    (∀ μ, ∃! P, IsMacdonaldFunction q t μ P) ∧
    (∀ (n : ℕ) (μ : YoungDiagram), μ.colLen 0 ≤ n + 1 →
      ∃! P, IsMacdonaldPolynomial (n := n) (r ^ 2) v μ P) ∧
    (∀ x : {x : ℤ × ℤ // x ≠ 0}, 0 < (x : ℤ × ℤ).1 → Int.gcd (x : ℤ × ℤ).1 (x : ℤ × ℤ).2 = 1 →
      ∃! φ : MvPolynomial ℕ K →ₐ[K] nonnegative q t, IsRayMap c x φ) ∧
    (∃! ρ, IsMacdonaldRepresentation q t ρ) ∧
    ∀ (l : ℕ) (m nS n' : Fin l → ℤ) (x : Fin l → {x : ℤ × ℤ // x ≠ 0}),
      (∀ i, 1 ≤ m i ∧ Int.gcd (m i) (nS i) = 1) →
      (∀ i : Fin l, (i : ℕ) = 0 → n' i = nS i) →
      (∀ i j : Fin l, (j : ℕ) + 1 = i → n' i = nS i - m i * m j * nS j) →
      (∀ i, (x i : ℤ × ℤ) = (m i, n' i)) →
      ∀ d : ℕ,
      ∃ α β γ : ℤ, ∀ μ : YoungDiagram, μ.cells.card = d →
      ∀ P, IsMacdonaldFunction q t μ P →
        ∃ g, IsCableValue q t (List.ofFn (α := {x : ℤ × ℤ // x ≠ 0}) x) P g ∧
          (∀ g', IsCableValue q t (List.ofFn (α := {x : ℤ × ℤ // x ≠ 0}) x) P g' → g' = g) ∧
          ∀ n : ℕ, μ.colLen 0 ≤ n + 1 →
          ∀ PN, ∀ hPN : IsMacdonaldPolynomial (n := n) (r ^ 2) v μ PN,
          ∀ gs, ∀ hgs : List.Forall₂ IsCableWord (List.ofFn fun i => (m i, n' i)) gs,
            iteratedJonesValue n r v hPN List.Forall₂.nil ≠ 0 ∧
              (ε P).eval (t ^ (n + 1)) ≠ 0 ∧
              (ε g).eval (t ^ (n + 1)) / (ε P).eval (t ^ (n + 1)) =
                ((r ^ α * v ^ β * (v ^ (n + 1)) ^ γ : Kˣ) : K) *
                  (iteratedJonesValue n r v hPN hgs /
                    iteratedJonesValue n r v hPN List.Forall₂.nil) := by
  intro q t c ε
  have hq : q = (r : K) ^ 2 := Units.val_pow_eq_pow_val r 2
  have ht : t = (v : K) ^ 2 := Units.val_pow_eq_pow_val v 2
  -- the parameters
  have hinj : Function.Injective
      (aeval ![(r : K), (v : K)] : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] K).toRingHom :=
    algebraicIndependent_iff_injective_aeval.1 hrv
  set f : FractionRing (MvPolynomial (Fin 2) ℚ) →+* K := IsFractionRing.lift hinj
  have hfr : f (algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 0)) = r := by
    simp [f, IsFractionRing.lift_algebraMap]
  have hfv : f (algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 1)) = v := by
    simp [f, IsFractionRing.lift_algebraMap]
  have hgen : IndependentParameters (r ^ 2) v :=
    Macdonald.independentParameters_of_ringHom f hfr hfv
  have hord : ∀ k : ℤ, k ≠ 0 → (r ^ 2) ^ k ≠ 1 ∧ (v ^ 2) ^ k ≠ 1 := fun k hk =>
    zpow_sq_ne_one f hfr hfv hk
  have hα : ∀ i, 0 < i → alpha q t i ≠ 0 := fun i hi => by
    rw [hq, ht]
    exact alpha_ne_zero f hfr hfv hi
  have hq1 : q⁻¹ - 1 ≠ 0 := fun e => (hord 1 one_ne_zero).1 (Units.ext (by
    rw [zpow_one]; exact inv_eq_one.1 (sub_eq_zero.1 e)))
  -- the Macdonald functions
  obtain ⟨P, hP, hspan, hli, -⟩ := Macdonald.exists_macdonaldFamily hgen
  rw [← hq, ← ht] at hP
  have hspan' : Submodule.span K {F | ∃ μ, IsMacdonaldFunction q t μ F} = ⊤ := by
    rw [hq, ht]
    exact Macdonald.span_isMacdonaldFunction hgen
  obtain ⟨ρ, hρ⟩ : ∃ ρ, IsMacdonaldRepresentation q t ρ := by
    rw [hq, ht]
    exact exists_isMacdonaldRepresentation f hfr hfv
  refine ⟨modularImage_surjective, fun μ => ⟨P μ, (hP μ _).2 rfl, fun F hF => (hP μ F).1 hF⟩,
    fun n μ hn => ?_, fun x hx _ => existsUnique_isRayMap hρ.not_root c x hx.le,
    ⟨ρ, hρ, fun ρ' h => FurtherTheory.eq_of_isMacdonaldRepresentation h hρ⟩, ?_⟩
  · obtain ⟨D, -, -⟩ := exists_integral_macdonaldData hgen
    exact ⟨_, D.isMacdonald μ n hn, fun F hF => hF.unique hgen (D.isMacdonald μ n hn)⟩
  intro l m nS n' x hm h0 h1 hx d
  set e : ℤ × ℤ := SkeinStructure.rankExponent d
    ((List.ofFn (α := Index) x).map Subtype.val) with he
  refine ⟨e.1 + e.2, -e.2, e.2, fun μ hμ F hF => ?_⟩
  have hval := eval_cabling (r := r) (v := v)
    (fun k hk e => (hord k (by omega)).1 (Units.ext (by simp [← pow_mul, e])))
    (fun k hk e => (hord k (by omega)).2 (Units.ext (by simp [e])))
    hα hspan' hρ (List.ofFn (α := Index) x) d
  -- the vectors are primitive
  have hxs : ∀ y ∈ List.ofFn (α := Index) x, 0 < (y : ℤ × ℤ).1 ∧ deg (y : ℤ × ℤ) = 1 := by
    intro y hy
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
    rw [hx i]
    refine ⟨(hm i).1, ?_⟩
    obtain hi | ⟨j, hj⟩ : (i : ℕ) = 0 ∨ ∃ j : Fin l, (j : ℕ) + 1 = i := by
      rcases Nat.eq_zero_or_pos i with hi | hi
      exacts [.inl hi, .inr ⟨⟨i - 1, by omega⟩, by simp; omega⟩]
    · rw [h0 i hi]
      exact (hm i).2
    · rw [h1 i j hj, deg, mul_assoc, Int.gcd_sub_mul_left_right]
      exact (hm i).2
  obtain ⟨φ, hφ⟩ := FurtherTheory.exists_isRayMap hρ c
  have hφ := fun y hy => hφ y (hxs y hy).1.le
  refine ⟨_, (FurtherTheory.isCableValue_iff hρ hxs hφ).2 rfl,
    fun g' => (FurtherTheory.isCableValue_iff hρ hxs hφ).1, fun n hn PN hPN gs hgs => ?_⟩
  have hF' : IsMacdonaldFunction ((r : K) ^ 2) ((v : K) ^ 2) μ F := by rw [← hq, ← ht]; exact hF
  obtain rfl : PN = projection K n F :=
    hPN.unique hgen (Macdonald.isMacdonaldPolynomial_projection hgen hF' hn)
  have hne := evalRho_ne_zero_of_isMacdonaldPolynomial hgen hPN
  have hhom : IsWeightedHomogeneous partWeight F d :=
    hμ ▸ isWeightedHomogeneous_of_isMacdonaldFunction hF
  obtain ⟨Φ, hΦ⟩ := exists_finiteRankRep (n := n) f hfr hfv
  have hB : ∀ ν, Module.Basis.mk hli hspan.ge ν = P ν := fun ν => Module.Basis.mk_apply _ _ ν
  have hu := fun (z : Index) (hz : 0 < (z : ℤ × ℤ).1) (a : MvPolynomial ℕ K) =>
    projection_rayElement (fun k hk => (hord k hk).1) (fun k hk => (hord k hk).2) hα hρ
      (Module.Basis.mk hli hspan.ge) (fun ν => by rw [hB]; exact (hP ν _).2 rfl)
      (projection K n) (by simpa using projection_powerSum (K := K) (n := n) one_pos)
      (fun ν hν => by
        rw [hB]; exact projection_eq_zero_of_isMacdonaldFunction ((hP ν _).2 rfl) hν)
      (fun ν hν k _ => by
        rw [hB]
        exact Macdonald.polynomialRep_projection hgen (by rw [← hq, ← ht]; exact (hP ν _).2 rfl)
          hν (simpleSwap_powerSumVars k))
      (symmetricLaurent K n) (fun a i => simpleSwap_projection i a)
      Φ (fun y p => (congrArg (fun T => (T p : Laurent K n)) (hΦ y)).trans (by
        simp [rayScalar, rayCharacter, coe_rayOperator])) z hz a
  have hlist : List.Forall₂ (fun (y : Index) g => 0 < (y : ℤ × ℤ).1 ∧
      (y : ℤ × ℤ) = ((modularImage g).1 0 0, (modularImage g).1 1 0))
      (List.ofFn (α := Index) x) gs := by
    rw [show (List.ofFn fun i => (m i, n' i)) =
      (List.ofFn (α := Index) x).map Subtype.val by simp [List.map_ofFn, Function.comp_def, hx],
      List.forall₂_map_left_iff] at hgs
    exact hgs.imp fun _ _ h => h
  have hgD := isWeightedHomogeneous_cabling hα hq1 hspan' hρ (fun y hy => (hxs y hy).1.le) hφ hhom
  obtain ⟨hne', hεne, hW⟩ := hval n (projection K n) (fun k hk => projection_powerSum hk)
    (fun j => by simp [projection]) hu gs hlist φ hφ F hhom hne
    (Macdonald.projection_mem_degreePart hhom) (Macdonald.projection_mem_degreePart hgD)
  have hmon : r ^ (e.1 + e.2) * v ^ (-e.2) * (v ^ (n + 1)) ^ e.2 =
      r ^ e.1 * (r * v ^ n) ^ e.2 := by
    rw [mul_zpow, zpow_add, pow_succ, mul_zpow, zpow_neg]
    simp only [mul_assoc, mul_left_comm]
    rw [inv_mul_cancel, mul_one]
  refine ⟨?_, by simpa only [ε, ht] using hεne, ?_⟩
  · simpa [iteratedJonesValue] using hne'
  · rw [hmon]
    simpa only [ε, ht, iteratedJonesValue, List.foldr_nil, he] using hW

end EllipticHall.HallAlgebra
