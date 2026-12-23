import Canon.Lemmas.Checks.Cluster.SkewMatrices
import Canon.Lemmas.Cluster.LogCanonicalSeeds
import Canon.Lemmas.Cluster.PoissonPairExists
import Canon.Lemmas.Poisson.DerivationFamily

/-!
# The space of the Poisson brackets compatible with a cluster algebra

For an exchange matrix with `n ≥ 1` columns of full rank among `m` rows, whose principal part is
skew-symmetrizable and connected, the compatible Poisson brackets form a vector space of dimension
`1 + (m - n).choose 2`.  When every variable is exchangeable the compatible bracket is therefore
unique up to a factor.

## Main results

* `Checks.CompatibleBracket.exists_submodule_finrank`: the dimension of the space of the compatible
  brackets.
* `Checks.CompatibleBracket.exists_bracket_eq_smul`: uniqueness up to a factor for a square exchange
  matrix.
-/

open Cluster Matrix

namespace Checks

namespace CompatibleBracket

section Matrices

variable {K : Type*} [Field K] {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
  [DecidableEq κ]

variable (K) in
/-- The skew-symmetric matrices `Ω` for which `Bᵀ Ω` is a diagonal matrix followed by zero
columns. -/
def pairMatrices (f : κ → ι) (B : Matrix ι κ ℤ) : Submodule K (Matrix ι ι K) where
  carrier := {Ω | Ωᵀ = -Ω ∧ ∃ d, IsPoissonPair f B (fun i j => Ω i j) d}
  add_mem' {Ω Ω'} h h' := by
    obtain ⟨h, d, hd⟩ := h
    obtain ⟨h', d', hd'⟩ := h'
    refine ⟨by rw [transpose_add, h, h', neg_add], d + d', fun l j => ?_⟩
    have e := congrArg₂ (· + ·) (hd l j) (hd' l j)
    simp only [← Finset.sum_add_distrib, ← mul_add] at e
    refine e.trans ?_
    split_ifs <;> simp
  zero_mem' := ⟨by simp, 0, fun l j => by simp⟩
  smul_mem' c Ω h := by
    obtain ⟨h, d, hd⟩ := h
    refine ⟨by rw [transpose_smul, h, smul_neg], c • d, fun l j => ?_⟩
    have e := congrArg (c * ·) (hd l j)
    simp only [Finset.mul_sum, mul_ite, mul_zero] at e
    rw [Pi.smul_apply, smul_eq_mul, ← e]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (B i l : K) * (c * Ω i j) = _
    ring

/-- For a connected exchange matrix of full column rank with at least one column, the coefficient
matrices of the compatible brackets form a space of dimension `1 + (m - n).choose 2`. -/
theorem finrank_pairMatrices [CharZero K] {f : κ → ι} (B : Matrix ι κ ℤ)
    (hrank : (B.map (Int.cast : ℤ → K)).rank = Fintype.card κ) (d₀ : κ → K) (h₀ : ∀ l, d₀ l ≠ 0)
    (hd₀ : ∀ l m, d₀ l * (B (f l) m : K) = -(d₀ m * (B (f m) l : K))) (k₀ : κ)
    (hconn : ∀ k, Relation.ReflTransGen (fun a b => B (f a) b ≠ 0) k₀ k) :
    Module.finrank K (pairMatrices K f B) =
      1 + (Fintype.card ι - Fintype.card κ).choose 2 := by
  let φ : pairMatrices K f B →ₗ[K] K :=
    { toFun := fun Ω => ∑ i, (B i k₀ : K) * Ω.1 i (f k₀)
      map_add' := fun Ω Ω' => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => mul_add _ _ _
      map_smul' := fun c Ω => by
        rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        change (B i k₀ : K) * (c * Ω.1 i (f k₀)) = _
        ring }
  have hφ : Function.Surjective φ := fun c => by
    obtain ⟨Ω, hs, -, hΩ⟩ := exists_isPoissonPair (f := f) B hrank (fun l => c / d₀ k₀ * d₀ l)
      fun l m => by rw [mul_assoc, hd₀ l m]; ring
    refine ⟨⟨of Ω, by ext i j; exact hs j i, _, hΩ⟩, (hΩ k₀ (f k₀)).trans ?_⟩
    rw [if_pos rfl]
    exact div_mul_cancel₀ _ (h₀ k₀)
  have hker : (LinearMap.ker φ).map (pairMatrices K f B).subtype =
      skewMatricesKer (B.map (Int.cast : ℤ → K)) := by
    ext Ω
    constructor
    · rintro ⟨⟨Ω, hs, d, hd⟩, h0, rfl⟩
      have hdk : d k₀ = 0 := by
        have h := hd k₀ (f k₀)
        rw [if_pos rfl] at h
        exact h.symm.trans h0
      have hd0 : ∀ k, d k = 0 := fun k => by
        induction hconn k with
        | refl => exact hdk
        | @tail a b _ hab ih =>
          have hsym := hd.symmetrizer (fun i j => congrFun (congrFun hs j) i) b a
          have hba : (B (f b) a : K) ≠ 0 := fun h => hab <| by
            have := hd₀ a b
            rw [h, mul_zero, neg_zero] at this
            exact_mod_cast (mul_eq_zero.1 this).resolve_left (h₀ a)
          rw [ih, zero_mul, neg_zero] at hsym
          exact (mul_eq_zero.1 hsym).resolve_right hba
      refine ⟨hs, ?_⟩
      ext l j
      have h := hd l j
      rw [hd0 l, ite_self] at h
      exact h
    · rintro ⟨hs, h0⟩
      have h0' : ∀ l j, ∑ i, (B i l : K) * Ω i j = 0 := fun l j => congrFun (congrFun h0 l) j
      refine ⟨⟨Ω, hs, 0, fun l j => ?_⟩, h0' k₀ (f k₀), rfl⟩
      rw [h0' l j, Pi.zero_apply, ite_self]
  have h1 := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.2 hφ, finrank_top, Module.finrank_self,
    ← Submodule.finrank_map_subtype_eq, hker, finrank_skewMatricesKer _ hrank] at h1
  exact h1.symm

end Matrices

section Brackets

variable {K F ι : Type*} [Field K] [Field F] [Algebra K F]

/-- Two derivations of a field that agree on generators are equal. -/
theorem derivation_eq {x : ι → F} (hx : IntermediateField.adjoin K (Set.range x) = ⊤)
    (D D' : Derivation K F F) (h : ∀ i, D (x i) = D' (x i)) (a : F) : D a = D' a := by
  have ha : a ∈ IntermediateField.adjoin K (Set.range x) := hx ▸ IntermediateField.mem_top
  induction ha using IntermediateField.adjoin_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact h i
  | algebraMap r => rw [D.map_algebraMap, D'.map_algebraMap]
  | add y z _ _ hy hz => rw [map_add, map_add, hy, hz]
  | inv y _ hy => rw [Derivation.leibniz_inv, Derivation.leibniz_inv, hy]
  | mul y z _ _ hy hz => rw [Derivation.leibniz, Derivation.leibniz, hy, hz]

variable (K F) in
/-- The alternating bilinear maps that are derivations in the second argument. -/
def biderivations : Submodule K (F →ₗ[K] F →ₗ[K] F) where
  carrier := {β | (∀ a, β a a = 0) ∧ ∀ a b c, β a (b * c) = β a b * c + b * β a c}
  add_mem' {β γ} h h' := ⟨fun a => by simp [h.1, h'.1], fun a b c => by
    simp only [LinearMap.add_apply, h.2, h'.2]
    ring⟩
  zero_mem' := by simp
  smul_mem' r β h := ⟨fun a => by simp [h.1], fun a b c => by
    simp only [LinearMap.smul_apply, h.2, smul_add, smul_mul_assoc, mul_smul_comm]⟩

/-- Such a bilinear map changes sign with its arguments. -/
theorem swap_of_mem_biderivations {β : F →ₗ[K] F →ₗ[K] F} (hβ : β ∈ biderivations K F) (a b : F) :
    β a b = -β b a := by
  have := hβ.1 (a + b)
  simp only [map_add, LinearMap.add_apply, hβ.1, zero_add, add_zero] at this
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans this)

/-- Such a bilinear map is determined by its values on generators of the field. -/
theorem eq_of_mem_biderivations {x : ι → F} (hx : IntermediateField.adjoin K (Set.range x) = ⊤)
    {β γ : F →ₗ[K] F →ₗ[K] F} (hβ : β ∈ biderivations K F) (hγ : γ ∈ biderivations K F)
    (h : ∀ i j, β (x i) (x j) = γ (x i) (x j)) : β = γ := by
  have hD : ∀ {δ : F →ₗ[K] F →ₗ[K] F}, δ ∈ biderivations K F → ∀ a b c,
      δ a (b * c) = b • δ a c + c • δ a b := fun h a b c => by
    rw [h.2, smul_eq_mul, smul_eq_mul]
    ring
  have h1 : ∀ i b, β (x i) b = γ (x i) b := fun i =>
    derivation_eq hx (Derivation.mk' (β (x i)) (hD hβ _)) (Derivation.mk' (γ (x i)) (hD hγ _)) (h i)
  refine LinearMap.ext fun a => LinearMap.ext fun b => ?_
  refine derivation_eq hx (Derivation.mk' (β a) (hD hβ _)) (Derivation.mk' (γ a) (hD hγ _))
    (fun i => ?_) b
  change β a (x i) = γ a (x i)
  rw [swap_of_mem_biderivations hβ, swap_of_mem_biderivations hγ, h1]

/-- The bracket of a Poisson algebra is alternating and a derivation in the second argument. -/
theorem bracket_mem_biderivations (P : PoissonAlgebra K F) : P.bracket ∈ biderivations K F :=
  ⟨P.bracket_self, P.leibniz⟩

variable {m : ℕ} {ex : Finset (Fin m)}

variable (K) in
/-- The alternating bilinear maps, derivations in the second argument, whose values on the family
`x` are those of a compatible coefficient matrix. -/
def pairBrackets (x : Fin m → F) (B : Matrix (Fin m) ex ℤ) : Submodule K (F →ₗ[K] F →ₗ[K] F) where
  carrier := {β | β ∈ biderivations K F ∧ ∃ Ω ∈ pairMatrices K (fun j : ex => (j : Fin m)) B,
    ∀ i j, β (x i) (x j) = Ω i j • (x i * x j)}
  add_mem' {β γ} h h' := by
    obtain ⟨h, Ω, hΩ, e⟩ := h
    obtain ⟨h', Ω', hΩ', e'⟩ := h'
    refine ⟨add_mem h h', Ω + Ω', add_mem hΩ hΩ', fun i j => ?_⟩
    rw [LinearMap.add_apply, LinearMap.add_apply, e, e', Matrix.add_apply, add_smul]
  zero_mem' := ⟨zero_mem _, 0, zero_mem _, fun i j => by simp⟩
  smul_mem' c β h := by
    obtain ⟨h, Ω, hΩ, e⟩ := h
    refine ⟨Submodule.smul_mem _ c h, c • Ω, Submodule.smul_mem _ c hΩ, fun i j => ?_⟩
    rw [LinearMap.smul_apply, LinearMap.smul_apply, e, Matrix.smul_apply, smul_assoc]

/-- For free generators of the field and an exchange matrix without a zero column, these are the
brackets compatible with the cluster algebra. -/
theorem mem_pairBrackets_iff [CharZero K] {x : Fin m → F} (hx : AlgebraicIndependent K x)
    (hxt : IntermediateField.adjoin K (Set.range x) = ⊤) {B : Matrix (Fin m) ex ℤ}
    (hB : (principalPart B).IsSkewSymmetrizable) (hne : ∀ k, ∃ i, B i k ≠ 0)
    {β : F →ₗ[K] F →ₗ[K] F} :
    β ∈ pairBrackets K x B ↔
      ∃ P : PoissonAlgebra K F, P.IsClusterCompatible x B ∧ P.bracket = β := by
  constructor
  · rintro ⟨h, Ω, ⟨hs, d, hd⟩, e⟩
    have hs' : ∀ i j, Ω i j = -Ω j i := fun i j => congrFun (congrFun hs j) i
    have hdiag : ∀ i, Ω i i = 0 := fun i => by
      have h2 : (2 : K) * Ω i i = 0 := by
        rw [two_mul]
        exact add_eq_zero_iff_eq_neg.2 (hs' i i)
      exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
    obtain ⟨P, hP⟩ := PoissonAlgebra.exists_bracket_eq_smul_mul hx hxt (fun i j => Ω i j) hs' hdiag
    refine ⟨P, SkewSymmetrizableSeed.isClusterCompatible_of_pair ⟨hs, hP⟩ hd hB, ?_⟩
    exact eq_of_mem_biderivations hxt (bracket_mem_biderivations P) h fun i j => by rw [hP, e]
  · rintro ⟨P, hP, rfl⟩
    obtain ⟨Ω, hΩ⟩ := hP _ Relation.ReflTransGen.refl
    refine ⟨bracket_mem_biderivations P, Ω, ⟨hΩ.1, fun l => ∑ i, (B i l : K) * Ω i l,
      fun l j => ?_⟩, hΩ.2⟩
    split_ifs with hl
    · rw [← hl]
    · exact SkewSymmetrizableSeed.sum_mul_eq_zero_of_isClusterCompatible hx hΩ hP hne l (Ne.symm hl)

/-- For free generators of the field these bilinear maps correspond to the coefficient matrices. -/
theorem finrank_pairBrackets [CharZero K] {x : Fin m → F} (hx : AlgebraicIndependent K x)
    (hxt : IntermediateField.adjoin K (Set.range x) = ⊤) (B : Matrix (Fin m) ex ℤ) :
    Module.finrank K (pairBrackets K x B) =
      Module.finrank K (pairMatrices K (fun j : ex => (j : Fin m)) B) := by
  let e : (F →ₗ[K] F →ₗ[K] F) →ₗ[K] Fin m → Fin m → F :=
    { toFun := fun β i j => β (x i) (x j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let μ : Matrix (Fin m) (Fin m) K →ₗ[K] Fin m → Fin m → F :=
    { toFun := fun Ω i j => Ω i j • (x i * x j)
      map_add' := fun Ω Ω' => funext fun i => funext fun j => add_smul _ _ _
      map_smul' := fun c Ω => funext fun i => funext fun j => smul_assoc c (Ω i j) (x i * x j) }
  have h1 : Function.Injective (e ∘ₗ (pairBrackets K x B).subtype) := fun β γ h =>
    Subtype.ext (eq_of_mem_biderivations (K := K) hxt β.2.1 γ.2.1 fun i j =>
      congrFun (congrFun h i) j)
  have h2 : Function.Injective
      (μ ∘ₗ (pairMatrices K (fun j : ex => (j : Fin m)) B).subtype) := fun Ω Ω' h =>
    Subtype.ext (Matrix.ext fun i j => smul_left_injective K
      (mul_ne_zero (hx.ne_zero i) (hx.ne_zero j)) (congrFun (congrFun h i) j))
  have h : LinearMap.range (e ∘ₗ (pairBrackets K x B).subtype) =
      LinearMap.range (μ ∘ₗ (pairMatrices K (fun j : ex => (j : Fin m)) B).subtype) := by
    ext w
    constructor
    · rintro ⟨⟨β, -, Ω, hΩ, hβ⟩, rfl⟩
      exact ⟨⟨Ω, hΩ⟩, funext fun i => funext fun j => (hβ i j).symm⟩
    · rintro ⟨⟨Ω, hΩ⟩, rfl⟩
      have hs : ∀ i j, Ω i j = -Ω j i := fun i j => congrFun (congrFun hΩ.1 j) i
      obtain ⟨P, hP⟩ := PoissonAlgebra.exists_bracket_eq_smul_mul hx hxt (fun i j => Ω i j) hs
        fun i => by
          have h2 : (2 : K) * Ω i i = 0 := by
            rw [two_mul]
            exact add_eq_zero_iff_eq_neg.2 (hs i i)
          exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
      exact ⟨⟨P.bracket, bracket_mem_biderivations P, Ω, hΩ, hP⟩,
        funext fun i => funext fun j => hP i j⟩
  rw [← LinearMap.finrank_range_of_inj h1, h, LinearMap.finrank_range_of_inj h2]

/-- **The compatible Poisson brackets form a vector space** of dimension `1 + (m - n).choose 2`, for
a cluster algebra with `m` variables, of which `n ≥ 1` are exchangeable, and an exchange matrix of
rank `n` with connected principal part. -/
theorem exists_submodule_finrank [CharZero K] {x : Fin m → F} (hx : AlgebraicIndependent K x)
    (hxt : IntermediateField.adjoin K (Set.range x) = ⊤) (hex : ex.Nonempty)
    {B : Matrix (Fin m) ex ℤ} (hB : (principalPart B).IsSkewSymmetrizable)
    (hrank : (B.map (Int.cast : ℤ → K)).rank = ex.card)
    (hconn : ∀ a b : ex, Relation.ReflTransGen (fun i j : ex => B i j ≠ 0) a b) :
    ∃ W : Submodule K (F → F → F),
      (∀ β, β ∈ W ↔ ∃ P : PoissonAlgebra K F, P.IsClusterCompatible x B ∧
        ∀ a b, P.bracket a b = β a b) ∧
        Module.finrank K W = 1 + (m - ex.card).choose 2 := by
  have hrank' : (B.map (Int.cast : ℤ → K)).rank = Fintype.card ex := by rw [hrank, Fintype.card_coe]
  let c : (F →ₗ[K] F →ₗ[K] F) →ₗ[K] F → F → F :=
    { toFun := fun β a b => β a b
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hc : Function.Injective (c ∘ₗ (pairBrackets K x B).subtype) := fun β γ h =>
    Subtype.ext (LinearMap.ext fun a => LinearMap.ext fun b => congrFun (congrFun h a) b)
  have hmem := fun β => mem_pairBrackets_iff (β := β) hx hxt hB
    (exists_entry_ne_zero_of_rank B hrank')
  refine ⟨LinearMap.range (c ∘ₗ (pairBrackets K x B).subtype), fun β => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨⟨γ, hγ⟩, rfl⟩
    obtain ⟨P, hP, rfl⟩ := (hmem γ).1 hγ
    exact ⟨P, hP, fun _ _ => rfl⟩
  · rintro ⟨P, hP, h⟩
    exact ⟨⟨P.bracket, (hmem _).2 ⟨P, hP, rfl⟩⟩, funext fun a => funext fun b => h a b⟩
  obtain ⟨d, hd, hdB⟩ := hB
  obtain ⟨k, hk⟩ := hex
  rw [LinearMap.finrank_range_of_inj hc, finrank_pairBrackets hx hxt,
    finrank_pairMatrices B hrank' (fun l => (d l : K))
    (fun l => Int.cast_ne_zero.2 (hd l).ne') (fun l l' => by exact_mod_cast hdB l l') ⟨k, hk⟩
    (hconn ⟨k, hk⟩), Fintype.card_fin, Fintype.card_coe]

/-- **The compatible Poisson bracket is unique up to a factor** when at most one variable is not
exchangeable, for an exchange matrix of full rank with connected principal part. -/
theorem exists_bracket_eq_smul [CharZero K] {x : Fin m → F} (hx : AlgebraicIndependent K x)
    (hxt : IntermediateField.adjoin K (Set.range x) = ⊤) (hex : ex.Nonempty)
    {B : Matrix (Fin m) ex ℤ} (hB : (principalPart B).IsSkewSymmetrizable)
    (hrank : (B.map (Int.cast : ℤ → K)).rank = ex.card)
    (hconn : ∀ a b : ex, Relation.ReflTransGen (fun i j : ex => B i j ≠ 0) a b)
    (hm : m ≤ ex.card + 1) {P Q : PoissonAlgebra K F} (hP : P.IsClusterCompatible x B)
    (hQ : Q.IsClusterCompatible x B) (h0 : P.bracket ≠ 0) : ∃ c : K, Q.bracket = c • P.bracket := by
  obtain ⟨W, hW, hfin⟩ := exists_submodule_finrank hx hxt hex hB hrank hconn
  rw [Nat.choose_eq_zero_of_lt (by omega), add_zero] at hfin
  have hP' : (fun a b => P.bracket a b) ∈ W := (hW _).2 ⟨P, hP, fun _ _ => rfl⟩
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨_, hP'⟩ : W) fun h => h0 <|
    LinearMap.ext fun a => LinearMap.ext fun b =>
      congrFun (congrFun (congrArg Subtype.val h) a) b).1 hfin
    ⟨fun a b => Q.bracket a b, (hW _).2 ⟨Q, hQ, fun _ _ => rfl⟩⟩
  exact ⟨c, LinearMap.ext fun a => LinearMap.ext fun b =>
    (congrFun (congrFun (congrArg Subtype.val hc) a) b).symm⟩

end Brackets

end CompatibleBracket

end Checks
