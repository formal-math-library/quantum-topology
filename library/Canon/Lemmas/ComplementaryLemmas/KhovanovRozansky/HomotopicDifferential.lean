import Canon.Topology.Knot.KhovanovRozansky.Basic

/-!
# Complexes of factorizations with homotopic differentials

Two complexes of graded factorizations with the same terms, whose differentials differ by the
boundary of a homotopy, have the same homology and the same reduced homology, and their tensor
products are again such a pair.

## Main definitions

* `ComplementaryLemmas.FactorizationComplex.IsHomotopy`: a homotopy, as a matrix.
* `ComplementaryLemmas.FactorizationComplex.HomotopicD`: the same terms and homotopic differentials.

## Main results

* `ComplementaryLemmas.FactorizationComplex.HomotopicD.tensor`, `…HomotopicD.tensorList`: tensor products.
* `ComplementaryLemmas.FactorizationComplex.HomotopicD.homologyPiece`,
  `…HomotopicD.reducedHomology`: the homologies agree.
-/

universe u

open Kronecker

namespace ComplementaryLemmas.FactorizationComplex

section

variable {R : Type u} [CommRing R] {σ : Type*} [SetLike σ R]
  {𝒜 : ℤ → σ} {δ : ℤ} {w w' : R}

/-- The matrix `H` raises the cohomological degree by one, changes the parity and lowers the
internal degree by the degree of the differential of the factorizations. -/
def IsHomotopy (M : FactorizationComplex 𝒜 δ w) (H : Matrix M.ι M.ι R) : Prop :=
  ∀ i j, (M.hdeg i ≠ M.hdeg j + 1 ∨ M.parity i ≠ M.parity j + 1 → H i j = 0) ∧
    H i j ∈ 𝒜 (M.deg j - M.deg i - δ)

/-- A complex `M` of factorizations, and one with the same terms whose differential `D'` differs
from that of `M` by the boundary `d H + H d` of a homotopy. -/
inductive HomotopicD (M : FactorizationComplex 𝒜 δ w) : FactorizationComplex 𝒜 δ w → Prop
  /-- The complex with the terms of `M` and the differential `D'`. -/
  | mk (D' : Matrix M.ι M.ι R)
      (h₀ : ∀ i j, M.hdeg i ≠ M.hdeg j + 1 ∨ M.parity i ≠ M.parity j → D' i j = 0)
      (h₁ : ∀ i j, D' i j ∈ 𝒜 (M.deg j - M.deg i)) (h₂ : D' * D' = 0) (h₃ : D' * M.d = M.d * D')
      (H : Matrix M.ι M.ι R) (hH : IsHomotopy M H) (e : D' = M.D + (M.d * H + H * M.d)) :
      HomotopicD M ⟨M.toGradedFactorization, M.hdeg, M.d_hdeg, D', h₀, h₁, h₂, h₃⟩

end

variable {R : Type u} [CommRing R] {σ : Type*} [SetLike σ R] [AddSubgroupClass σ R]
  {𝒜 : ℤ → σ} {δ : ℤ} {w w' : R}

namespace HomotopicD

/-- Every complex is homotopic to itself. -/
theorem refl (M : FactorizationComplex 𝒜 δ w) : HomotopicD M M :=
  .mk M.D M.D_eq_zero M.D_mem M.D_mul_D M.D_mul_d 0
    (fun _ _ => ⟨fun _ => rfl, zero_mem _⟩) (by simp)

omit [AddSubgroupClass σ R] in
/-- The relation does not see the name of the potential. -/
theorem congrPotential {M N : FactorizationComplex 𝒜 δ w} (h : HomotopicD M N) (e : w = w') :
    HomotopicD (M.congrPotential e) (N.congrPotential e) := by
  subst e
  exact h

/-- Tensor products of complexes with homotopic differentials have homotopic differentials. -/
theorem tensor {M M' : FactorizationComplex 𝒜 δ w} {N N' : FactorizationComplex 𝒜 δ w'}
    (hM : HomotopicD M M') (hN : HomotopicD N N') : HomotopicD (M.tensor N) (M'.tensor N') := by
  obtain ⟨D', h₀, h₁, h₂, h₃, H, hH, e⟩ := hM
  obtain ⟨E', g₀, g₁, g₂, g₃, K, hK, f⟩ := hN
  let M' : FactorizationComplex 𝒜 δ w :=
    ⟨M.toGradedFactorization, M.hdeg, M.d_hdeg, D', h₀, h₁, h₂, h₃⟩
  let N' : FactorizationComplex 𝒜 δ w' :=
    ⟨N.toGradedFactorization, N.hdeg, N.d_hdeg, E', g₀, g₁, g₂, g₃⟩
  refine HomotopicD.mk (M := M.tensor N) (M'.tensor N').D (M'.tensor N').D_eq_zero
    (M'.tensor N').D_mem (M'.tensor N').D_mul_D (M'.tensor N').D_mul_d
    (H ⊗ₖ (1 : Matrix N.ι N.ι R) + (M.sign * M.hsign) ⊗ₖ K) ?_ ?_
  · have hT : ∀ i, (M.sign * M.hsign) i i = 1 ∨ (M.sign * M.hsign) i i = -1 := by
      intro i
      rw [FreeFactorization.sign, FactorizationComplex.hsign, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_apply_eq]
      split_ifs <;> simp
    have hT' : ∀ i j, i ≠ j → (M.sign * M.hsign) i j = 0 := by
      intro i j h
      rw [FreeFactorization.sign, FactorizationComplex.hsign, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_apply_ne _ h]
    rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
    change (M.hdeg x₁ + N.hdeg x₂ ≠ M.hdeg y₁ + N.hdeg y₂ + 1 ∨
        M.parity x₁ + N.parity x₂ ≠ M.parity y₁ + N.parity y₂ + 1 →
          H x₁ y₁ * (1 : Matrix N.ι N.ι R) x₂ y₂ + (M.sign * M.hsign) x₁ y₁ * K x₂ y₂ = 0) ∧
      H x₁ y₁ * (1 : Matrix N.ι N.ι R) x₂ y₂ + (M.sign * M.hsign) x₁ y₁ * K x₂ y₂ ∈
        𝒜 (M.deg y₁ + N.deg y₂ - (M.deg x₁ + N.deg x₂) - δ)
    refine ⟨fun h => ?_, add_mem ?_ ?_⟩
    · have e₁ : H x₁ y₁ * (1 : Matrix N.ι N.ι R) x₂ y₂ = 0 := by
        by_cases h2 : x₂ = y₂
        · rw [(hH x₁ y₁).1 ?_, zero_mul]
          rcases h with h | h
          · exact .inl fun h' => h (by rw [h', h2]; ring)
          · exact .inr fun h' => h (by rw [h', h2]; ring)
        · rw [Matrix.one_apply_ne h2, mul_zero]
      have e₂ : (M.sign * M.hsign) x₁ y₁ * K x₂ y₂ = 0 := by
        by_cases h1 : x₁ = y₁
        · rw [(hK x₂ y₂).1 ?_, mul_zero]
          rcases h with h | h
          · exact .inl fun h' => h (by rw [h', h1]; ring)
          · exact .inr fun h' => h (by rw [h', h1]; ring)
        · rw [hT' _ _ h1, zero_mul]
      rw [e₁, e₂, add_zero]
    · by_cases h2 : x₂ = y₂
      · have e : M.deg y₁ + N.deg y₂ - (M.deg x₁ + N.deg y₂) - δ = M.deg y₁ - M.deg x₁ - δ := by
          ring
        rw [h2, Matrix.one_apply_eq, mul_one, e]
        exact (hH x₁ y₁).2
      · rw [Matrix.one_apply_ne h2, mul_zero]
        exact zero_mem _
    · by_cases h1 : x₁ = y₁
      · have e : M.deg y₁ + N.deg y₂ - (M.deg y₁ + N.deg x₂) - δ = N.deg y₂ - N.deg x₂ - δ := by
          ring
        rw [h1, e]
        rcases hT y₁ with h | h
        · rw [h, one_mul]
          exact (hK x₂ y₂).2
        · rw [h, neg_one_mul]
          exact neg_mem (hK x₂ y₂).2
      · rw [hT' _ _ h1, zero_mul]
        exact zero_mem _
  · have hdH : M.sign * H + H * M.sign = 0 := by
      have h := M.sign_mul_mul_sign M.toFreeFactorization H 1 fun i j h => (hH i j).1 (.inr h)
      rw [if_neg one_ne_zero] at h
      have h' := congrArg (· * M.sign) h
      simp only [Matrix.mul_assoc, M.sign_mul_sign, Matrix.mul_one, Matrix.neg_mul] at h'
      rw [h', neg_add_cancel]
    have hhd : M.hsign * M.d = M.d * M.hsign := by
      ext i j
      simp only [FactorizationComplex.hsign, Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases h : M.hdeg i = M.hdeg j
      · rw [h, mul_comm]
      · rw [M.d_hdeg i j h, zero_mul, mul_zero]
    have hsh : M.hsign * M.sign = M.sign * M.hsign := by
      rw [FactorizationComplex.hsign, FreeFactorization.sign, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul_diagonal]
      congr 1
      ext i
      exact mul_comm _ _
    change D' ⊗ₖ (1 : Matrix N.ι N.ι R) + M.hsign ⊗ₖ E' =
      M.D ⊗ₖ (1 : Matrix N.ι N.ι R) + M.hsign ⊗ₖ N.D +
        ((M.d ⊗ₖ (1 : Matrix N.ι N.ι R) + M.sign ⊗ₖ N.d) *
          (H ⊗ₖ (1 : Matrix N.ι N.ι R) + (M.sign * M.hsign) ⊗ₖ K) +
        (H ⊗ₖ (1 : Matrix N.ι N.ι R) + (M.sign * M.hsign) ⊗ₖ K) *
          (M.d ⊗ₖ (1 : Matrix N.ι N.ι R) + M.sign ⊗ₖ N.d))
    have e₁ : M.sign * (M.sign * M.hsign) = M.hsign := M.sign_mul_sign_mul _
    have e₂ : M.sign * M.hsign * M.sign = M.hsign := by rw [Matrix.mul_assoc, hsh, e₁]
    have e₃ : M.d * (M.sign * M.hsign) = -(M.sign * M.hsign * M.d) := by
      rw [M.d_mul_sign_mul, Matrix.mul_assoc, hhd]
    have e₄ : M.sign * H = -(H * M.sign) := eq_neg_of_add_eq_zero_left hdH
    have hneg : ∀ (A : Matrix M.ι M.ι R) (B : Matrix N.ι N.ι R), (-A) ⊗ₖ B = -(A ⊗ₖ B) :=
      fun A B => Matrix.ext fun i j => neg_mul _ _
    rw [e, f]
    simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one, e₁, e₂, e₃, e₄, Matrix.add_kronecker, Matrix.kronecker_add, hneg]
    abel

/-- Tensor products along a list of complexes with homotopic differentials have homotopic
differentials. -/
theorem tensorList {ι : Type} (w : ι → R) {M N : ∀ i, FactorizationComplex 𝒜 δ (w i)}
    (h : ∀ i, HomotopicD (M i) (N i)) (l : List ι) :
    HomotopicD (FactorizationComplex.tensorList w M l) (FactorizationComplex.tensorList w N l) := by
  induction l with
  | nil => exact refl _
  | cons i l ih => exact ((h i).tensor ih).congrPotential _

end HomotopicD

section Homology

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] {𝒜 : ℤ → Submodule k R}
  {δ : ℤ} {w : R} [SetLike.GradedMonoid 𝒜]

/-- A homotopy takes the elements of cohomological degree `h`, parity `s` and internal degree `m`
to those of cohomological degree `h + 1`, of the other parity and of internal degree `m - δ`. -/
theorem IsHomotopy.toLin'_mem {M : FactorizationComplex 𝒜 δ w} {H : Matrix M.ι M.ι R}
    (hH : IsHomotopy M H) {h : ℤ} {s : ZMod 2} {m : ℤ} {x : M.ι → R}
    (hx : x ∈ M.gradedPart h s m) :
    Matrix.toLin' H x ∈ M.gradedPart (h + 1) (s + 1) (m - δ) := by
  refine Submodule.mem_pi.2 fun b _ => ?_
  rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  have hx' := fun c => Submodule.mem_pi.1 hx c (Set.mem_univ c)
  split_ifs with hb
  · refine Submodule.sum_mem _ fun c _ => ?_
    have hc := hx' c
    split_ifs at hc with hc'
    · have := SetLike.GradedMul.mul_mem (hH b c).2 hc
      rwa [show M.deg c - M.deg b - δ + (m - M.deg c) = m - δ - M.deg b by ring] at this
    · rw [(Submodule.mem_bot k).1 hc, mul_zero]
      exact zero_mem _
  · refine (Submodule.mem_bot k).2 (Finset.sum_eq_zero fun c _ => ?_)
    have hc := hx' c
    split_ifs at hc with hc'
    · rw [(hH b c).1 (by
        by_contra hn
        rw [not_or, not_not, not_not] at hn
        exact hb ⟨by rw [hn.1, hc'.1], by rw [hn.2, hc'.2]⟩), zero_mul]
    · rw [(Submodule.mem_bot k).1 hc, mul_zero]

/-- Two subquotients of a module with the same numerator and denominator. -/
theorem nonempty_subquotient_equiv {V : Type*} [AddCommGroup V] [Module k V]
    {S S' T T' : Submodule k V} (hS : S = S') (hT : T = T') :
    Nonempty ((↥S ⧸ T.comap S.subtype) ≃ₗ[k] (↥S' ⧸ T'.comap S'.subtype)) := by
  subst hS hT
  exact ⟨.refl _ _⟩

namespace HomotopicD

variable {M N : FactorizationComplex 𝒜 δ w}

/-- Complexes with the same terms and homotopic differentials have the same homology. -/
theorem homologyPiece (h : HomotopicD M N) (i : ℤ) (e : ZMod 2) (j : ℤ) :
    Nonempty (M.homologyPiece i e j ≃ₗ[k] N.homologyPiece i e j) := by
  obtain ⟨D', h₀, h₁, h₂, h₃, H, hH, eD⟩ := h
  have key : ∀ {x : M.ι → R}, Matrix.toLin' M.d x = 0 →
      Matrix.toLin' D' x = Matrix.toLin' M.D x + Matrix.toLin' M.d (Matrix.toLin' H x) := by
    intro x hx
    rw [eD, map_add, map_add, Matrix.toLin'_mul, Matrix.toLin'_mul, LinearMap.add_apply,
      LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, hx, map_zero, add_zero]
  refine nonempty_subquotient_equiv ?_ ?_
  · refine Submodule.ext fun x => and_congr_right fun hx => ?_
    change Matrix.toLin' M.D x ∈ (M.gradedPart (i + 1) (e + 1) (j - δ)).map
        ((Matrix.toLin' M.d).restrictScalars k) ↔
      Matrix.toLin' D' x ∈ (M.gradedPart (i + 1) (e + 1) (j - δ)).map
        ((Matrix.toLin' M.d).restrictScalars k)
    rw [key hx.2]
    exact (Submodule.add_mem_iff_left _
      (Submodule.mem_map.2 ⟨Matrix.toLin' H x, hH.toLin'_mem hx.1, rfl⟩)).symm
  · have hmem : ∀ y ∈ M.gradedPart (i - 1) e j,
        Matrix.toLin' M.d (Matrix.toLin' H y) ∈ (M.gradedPart i (e + 1) (j - δ)).map
          ((Matrix.toLin' M.d).restrictScalars k) := fun y hy =>
      ⟨Matrix.toLin' H y, by
        have := hH.toLin'_mem hy
        rwa [sub_add_cancel] at this, rfl⟩
    refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_)
    · rintro _ ⟨y, hy, rfl⟩
      change Matrix.toLin' M.D y ∈ _
      rw [eq_sub_of_add_eq (key hy.2).symm]
      exact sub_mem (Submodule.mem_sup_right ⟨y, hy, rfl⟩) (Submodule.mem_sup_left (hmem y hy.1))
    · rintro _ ⟨y, hy, rfl⟩
      change Matrix.toLin' D' y ∈ _
      rw [key hy.2]
      exact add_mem (Submodule.mem_sup_right ⟨y, hy, rfl⟩) (Submodule.mem_sup_left (hmem y hy.1))

/-- Complexes with the same terms and homotopic differentials have the same homology, in both
parities together. -/
theorem homologyPieces (h : HomotopicD M N) (i j : ℤ) :
    Nonempty ((M.homologyPiece i 0 j × M.homologyPiece i 1 j) ≃ₗ[k]
      (N.homologyPiece i 0 j × N.homologyPiece i 1 j)) :=
  (h.homologyPiece i 0 j).elim fun e₀ => (h.homologyPiece i 1 j).elim fun e₁ =>
    ⟨e₀.prodCongr e₁⟩

/-- Complexes with the same terms and homotopic differentials have the same reduced homology. -/
theorem reducedHomology (h : HomotopicD M N) (t : R) (a : ℤ) (ht : t ∈ 𝒜 a) (i : ℤ) (e : ZMod 2)
    (j : ℤ) :
    Nonempty (M.reducedHomology t a ht i e j ≃ₗ[k] N.reducedHomology t a ht i e j) := by
  obtain ⟨D', h₀, h₁, h₂, h₃, H, hH, eD⟩ := h
  let N : FactorizationComplex 𝒜 δ w :=
    ⟨M.toGradedFactorization, M.hdeg, M.d_hdeg, D', h₀, h₁, h₂, h₃⟩
  have key : ∀ {i i' : ℤ} (hi : i' = i + 1),
      M.reducedD t a ht hi e j = N.reducedD t a ht hi e j := by
    rintro i _ rfl
    refine LinearMap.ext fun x => ?_
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    refine (Submodule.Quotient.eq _).2 ?_
    change Matrix.toLin' M.D x - Matrix.toLin' D' x ∈ M.reducedRel t a ht (i + 1) e j
    have hx' : Matrix.toLin' M.d x = 0 := hx.2
    have e₁ : Matrix.toLin' M.D x - Matrix.toLin' D' x =
        -Matrix.toLin' M.d (Matrix.toLin' H x) := by
      rw [eD, map_add, map_add, Matrix.toLin'_mul, Matrix.toLin'_mul, LinearMap.add_apply,
        LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, hx', map_zero, add_zero,
        sub_add_cancel_left]
    rw [e₁]
    exact neg_mem (Submodule.mem_sup_left ⟨Matrix.toLin' H x, hH.toLin'_mem hx.1, rfl⟩)
  exact nonempty_subquotient_equiv (congrArg LinearMap.ker (key rfl))
    (congrArg LinearMap.range (key (sub_add_cancel i 1).symm))

/-- Complexes with the same terms and homotopic differentials have the same reduced homology, in
both parities together. -/
theorem reducedHomologies (h : HomotopicD M N) (t : R) (a : ℤ) (ht : t ∈ 𝒜 a) (i j : ℤ) :
    Nonempty ((M.reducedHomology t a ht i 0 j × M.reducedHomology t a ht i 1 j) ≃ₗ[k]
      (N.reducedHomology t a ht i 0 j × N.reducedHomology t a ht i 1 j)) :=
  (h.reducedHomology t a ht i 0 j).elim fun e₀ => (h.reducedHomology t a ht i 1 j).elim fun e₁ =>
    ⟨e₀.prodCongr e₁⟩

end HomotopicD

end Homology

end ComplementaryLemmas.FactorizationComplex
