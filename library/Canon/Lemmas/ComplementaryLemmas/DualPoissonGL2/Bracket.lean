import Canon.Lemmas.ComplementaryLemmas.DualPoissonGL2.Commuting
import Canon.Lemmas.ComplementaryLemmas.DualPoissonGL2.Coordinates

/-!
# The Poisson bracket on pairs of triangular matrices

On the pairs of an upper and a lower triangular matrix of size two with inverse diagonals there is
a Poisson bracket that is compatible with the multiplication.

## Main results

* `ComplementaryLemmas.BorelPair.exists_poissonAlgebra`: the bracket.
* `ComplementaryLemmas.BorelPair.exists_poissonHopfAlgebra`: the multiplication is a Poisson map.
* `ComplementaryLemmas.BorelPair.IsStandard.ne_zero`, `ComplementaryLemmas.BorelPair.not_isCocomm`: neither is the
  bracket zero nor is the multiplication commutative.
-/

noncomputable section

open TensorProduct

namespace ComplementaryLemmas.BorelPair

/-- The values of the bracket on the coordinates. -/
structure IsStandard {Q : Type} [CommRing Q] [Algebra ℚ Q] (X : BorelPair Q)
    (B : Q →ₗ[ℚ] Q →ₗ[ℚ] Q) : Prop where
  a_d : B X.a X.d = 0
  a_b : B X.a X.b = -(algebraMap ℚ Q (1 / 2) * (X.a * X.b))
  a_c : B X.a X.c = algebraMap ℚ Q (1 / 2) * (X.a * X.c)
  d_b : B X.d X.b = algebraMap ℚ Q (1 / 2) * (X.d * X.b)
  d_c : B X.d X.c = -(algebraMap ℚ Q (1 / 2) * (X.d * X.c))
  b_c : B X.b X.c = X.a * X.d' - X.d * X.a'

/-- The bracket is not zero. -/
theorem IsStandard.ne_zero {Q : Type} [CommRing Q] [Algebra ℚ Q] {X : BorelPair Q}
    {B : Q →ₗ[ℚ] Q →ₗ[ℚ] Q} (hB : X.IsStandard B) : B ≠ 0 := fun h => by
  obtain ⟨φ, ha, -, hb, -⟩ := X.exists_hom (1 : ℚ) 0 (one_mul 1) (one_mul (1 : ℚ))
  have h1 := congrArg φ hB.a_b
  rw [h, LinearMap.zero_apply, LinearMap.zero_apply] at h1
  simp [ha, hb] at h1

/-- **The bracket on pairs of triangular matrices.** -/
theorem exists_poissonAlgebra {Q : Type} [CommRing Q] [Algebra ℚ Q] (X : BorelPair Q) :
    ∃ B : PoissonAlgebra ℚ Q, X.IsStandard B.bracket := by
  obtain ⟨H, Ha, Hd, Hb, Hc⟩ := X.exists_derivation (algebraMap ℚ Q (1 / 2) * X.a)
    (-(algebraMap ℚ Q (1 / 2) * X.d)) 0 0
  obtain ⟨P, Pa, Pd, Pb, Pc⟩ := X.exists_derivation 0 0 1 0
  obtain ⟨N, Na, Nd, Nb, Nc⟩ := X.exists_derivation 0 0 0 1
  have comm : ∀ D E : Derivation ℚ Q Q, E (D X.a) = D (E X.a) → E (D X.d) = D (E X.d) →
      E (D X.b) = D (E X.b) → E (D X.c) = D (E X.c) → ∀ x, E (D x) = D (E x) := by
    intro D E ha hd hb hc x
    have h := X.eq_zero (AlgHom.id ℚ Q)
      (F := E.toLinearMap ∘ₗ D.toLinearMap - D.toLinearMap ∘ₗ E.toLinearMap)
      (fun x y => by simp; ring) (by simp [ha]) (by simp [hd]) (by simp [hb]) (by simp [hc])
    exact sub_eq_zero.1 (LinearMap.congr_fun h x)
  have inv : ∀ (D : Derivation ℚ Q Q) {x x' : Q}, x * x' = 1 → D x = 0 → D x' = 0 :=
    fun D x x' h hx => by
      rw [D.leibniz_of_mul_eq_one (a := x') (b := x) (by rw [mul_comm, h]), hx, smul_zero]
  obtain ⟨B, hB⟩ := exists_poissonAlgebra_of_derivations H P N
    (comm H P (by simp [Ha, Pa]) (by simp [Hd, Pd]) (by simp [Hb, Pb]) (by simp [Hc, Pc]))
    (comm H N (by simp [Ha, Na]) (by simp [Hd, Nd]) (by simp [Hb, Nb]) (by simp [Hc, Nc]))
    (comm P N (by simp [Pa, Na]) (by simp [Pd, Nd]) (by simp [Pb, Nb]) (by simp [Pc, Nc]))
    (-X.b) X.c (X.a * X.d' - X.d * X.a') (by
      simp [Pa, Pd, Pb, Na, Nd, Nc, Hb, Hc, inv P X.a_mul Pa, inv P X.d_mul Pd, inv N X.a_mul Na,
        inv N X.d_mul Nd])
  refine ⟨B, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [hB, Ha, Hd, Hb, Hc, Pa, Pd, Pb, Pc, Na, Nd, Nb, Nc] <;> ring

/-- The multiplication of pairs of triangular matrices, on the coordinates. -/
structure IsMultiplicative {Q : Type} [CommRing Q] [HopfAlgebra ℚ Q] (X : BorelPair Q) :
    Prop where
  a : Coalgebra.comul (R := ℚ) X.a = X.a ⊗ₜ X.a
  d : Coalgebra.comul (R := ℚ) X.d = X.d ⊗ₜ X.d
  b : Coalgebra.comul (R := ℚ) X.b = X.a ⊗ₜ X.b + X.b ⊗ₜ X.d
  c : Coalgebra.comul (R := ℚ) X.c = X.c ⊗ₜ X.a' + X.d' ⊗ₜ X.c

/-- The multiplication is not commutative. -/
theorem not_isCocomm {Q : Type} [CommRing Q] [HopfAlgebra ℚ Q] {X : BorelPair Q}
    (hX : X.IsMultiplicative) : ¬ Coalgebra.IsCocomm ℚ Q := fun h => by
  obtain ⟨φ, φa, φd, φb, -⟩ := X.exists_hom (0 : ℚ) 0 (one_mul 1)
    (by norm_num : (2 : ℚ) * (1 / 2) = 1)
  obtain ⟨ψ, ψa, ψd, ψb, -⟩ := X.exists_hom (1 : ℚ) 0 (one_mul 1) (one_mul (1 : ℚ))
  have h1 : TensorProduct.comm ℚ Q Q (Coalgebra.comul X.b) = Coalgebra.comul X.b :=
    LinearMap.congr_fun h.comm_comp_comul X.b
  rw [hX.b, map_add, TensorProduct.comm_tmul, TensorProduct.comm_tmul] at h1
  have h2 := congrArg
    (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map φ.toLinearMap ψ.toLinearMap) h1
  simp [φa, φd, φb, ψa, ψd, ψb] at h2

/-- **The multiplication of pairs of triangular matrices is a Poisson map.** -/
theorem exists_poissonHopfAlgebra {Q : Type} [CommRing Q] [HopfAlgebra ℚ Q] (X : BorelPair Q)
    (hX : X.IsMultiplicative) : ∃ B : PoissonHopfAlgebra ℚ Q, X.IsStandard B.bracket := by
  obtain ⟨B, hB⟩ := X.exists_poissonAlgebra
  have hT : B.tensorBracket = (B.tensorProduct B).bracket := by
    refine TensorProduct.ext' fun x y => TensorProduct.ext' fun x' y' => ?_
    show _ = PoissonAlgebra.tensorProductBracket B B _ _
    rw [PoissonAlgebra.tensorProductBracket_tmul, add_comm]
    simp [PoissonAlgebra.tensorBracket]
  have hTt : ∀ x y x' y', (B.tensorProduct B).bracket (x ⊗ₜ y) (x' ⊗ₜ y') =
      B.bracket x x' ⊗ₜ (y * y') + (x * x') ⊗ₜ B.bracket y y' := fun x y x' y' =>
    PoissonAlgebra.tensorProductBracket_tmul B B x x' y y'
  let Δ : Q →ₗ[ℚ] Q ⊗[ℚ] Q := Coalgebra.comul
  let E : Q →ₗ[ℚ] Q →ₗ[ℚ] Q ⊗[ℚ] Q :=
    B.bracket.compr₂ Δ - (B.tensorProduct B).bracket.compl₁₂ Δ Δ
  have hE : ∀ x y, E x y = Δ (B.bracket x y) - (B.tensorProduct B).bracket (Δ x) (Δ y) :=
    fun x y => rfl
  -- the comultiplication and the bracket on the coordinates and their inverses
  let L : Q →ₐ[ℚ] Q ⊗[ℚ] Q := Algebra.TensorProduct.includeLeft
  let R : Q →ₐ[ℚ] Q ⊗[ℚ] Q := Algebra.TensorProduct.includeRight
  have e : ∀ x y : Q, x ⊗ₜ[ℚ] y = L x * R y := fun x y => by simp [L, R]
  have hm : ∀ x y, Δ (x * y) = Δ x * Δ y := Bialgebra.comul_mul
  have hk : ∀ k : ℚ, Δ (algebraMap ℚ Q k) = algebraMap ℚ (Q ⊗[ℚ] Q) k := fun k =>
    (Bialgebra.comulAlgHom ℚ Q).commutes k
  have ha : Δ X.a = L X.a * R X.a := hX.a.trans (e _ _)
  have hd : Δ X.d = L X.d * R X.d := hX.d.trans (e _ _)
  have hb : Δ X.b = L X.a * R X.b + L X.b * R X.d := by rw [← e, ← e]; exact hX.b
  have hc : Δ X.c = L X.c * R X.a' + L X.d' * R X.c := by rw [← e, ← e]; exact hX.c
  have hinv : ∀ {x x' : Q}, x * x' = 1 → Δ x = L x * R x → Δ x' = L x' * R x' := by
    intro x x' h h1
    have h2 : Δ x * Δ x' = 1 := by rw [← hm, h]; exact Bialgebra.comul_one
    have h3 : L x * L x' = 1 := by rw [← map_mul, h, map_one]
    have h4 : R x * R x' = 1 := by rw [← map_mul, h, map_one]
    rw [h1] at h2
    linear_combination (-(Δ x')) * R x * R x' * h3 - Δ x' * h4 + L x' * R x' * h2
  have anti := B.bracket_skew_and_leibniz.1
  have inv : ∀ (y : Q) {x x' : Q}, x * x' = 1 → B.bracket y x' = -(x' * x' * B.bracket y x) :=
    fun y x x' h => by
      have h1 := B.leibniz y x x'
      have h2 : B.bracket y 1 = 0 := by simpa using B.leibniz y 1 1
      rw [h, h2] at h1
      linear_combination (-B.bracket y x') * h - x' * h1
  have hT' : ∀ x y x' y', (B.tensorProduct B).bracket (L x * R y) (L x' * R y') =
      L (B.bracket x x') * R (y * y') + L (x * x') * R (B.bracket y y') := fun x y x' y' => by
    rw [← e, ← e, hTt, e, e]
  have hda : B.bracket X.d X.a = 0 := by rw [anti X.a X.d, hB.a_d, neg_zero]
  have hba : B.bracket X.b X.a = algebraMap ℚ Q (1 / 2) * (X.a * X.b) := by
    rw [anti X.a X.b, hB.a_b, neg_neg]
  have hbd : B.bracket X.b X.d = -(algebraMap ℚ Q (1 / 2) * (X.d * X.b)) := by
    rw [anti X.d X.b, hB.d_b]
  have h0 : E = 0 := by
    refine X.bracket_eq_zero (Bialgebra.comulAlgHom ℚ Q) (fun x y => ?_) (fun x y z => ?_) ?_ ?_ ?_
      ?_ ?_ ?_
    · rw [hE, hE, B.bracket_skew_and_leibniz.1 x y,
        (B.tensorProduct B).bracket_skew_and_leibniz.1 (Δ x) (Δ y), map_neg]
      abel
    · show E x (y * z) = Δ y * E x z + Δ z * E x y
      simp only [hE, B.leibniz, hm, map_add, (B.tensorProduct B).leibniz]
      ring
    · simp only [hE, ha, hd, hT', hB.a_d, map_zero, zero_mul, mul_zero, add_zero, sub_zero]
    · simp only [hE, ha, hb, hT', hB.a_d, hB.a_b, B.bracket_self, hm, hk, map_add, map_mul,
        map_neg, map_zero, AlgHom.commutes]
      ring
    · simp only [hE, ha, hc, hT', hB.a_d, hB.a_c, B.bracket_self, inv _ X.a_mul, inv _ X.d_mul,
        hm, hk, map_add, map_mul, map_neg, map_zero, AlgHom.commutes]
      ring
    · simp only [hE, hd, hb, hT', hda, hB.d_b, B.bracket_self, hm, hk, map_add, map_mul,
        map_zero, AlgHom.commutes]
      ring
    · simp only [hE, hd, hc, hT', hda, hB.d_c, B.bracket_self, inv _ X.a_mul, inv _ X.d_mul,
        hm, hk, map_add, map_mul, map_neg, map_zero, AlgHom.commutes]
      ring
    · have h3 : L X.d * L X.d' = 1 := by rw [← map_mul, X.d_mul, map_one]
      have h4 : R X.a * R X.a' = 1 := by rw [← map_mul, X.a_mul, map_one]
      simp only [hE, hb, hc, hT', hB.a_c, hB.b_c, hB.a_d, hB.d_c, hda, hba, hbd, inv _ X.a_mul,
        inv _ X.d_mul, hm, map_add, map_sub, map_mul, map_neg, map_zero, AlgHom.commutes,
        LinearMap.add_apply, hinv X.a_mul ha, hinv X.d_mul hd, ha, hd]
      linear_combination (algebraMap ℚ (Q ⊗[ℚ] Q) (1 / 2) * L X.a * L X.c * R X.b * R X.a') * h4 -
        (algebraMap ℚ (Q ⊗[ℚ] Q) (1 / 2) * L X.b * L X.d' * R X.d * R X.c) * h3
  refine ⟨⟨B, fun x y => ?_⟩, hB⟩
  rw [hT]
  exact sub_eq_zero.1 (LinearMap.congr_fun (LinearMap.congr_fun h0 x) y)

end ComplementaryLemmas.BorelPair

end
