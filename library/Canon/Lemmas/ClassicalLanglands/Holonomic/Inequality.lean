import Canon.Lemmas.ClassicalLanglands.Holonomic.WeylAction
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Order.OrderIsoNat

/-!
# Filtrations by finite-dimensional subspaces and Bernstein's inequality

A filtration of a Weyl module is an exhaustive increasing family of finite-dimensional subspaces
moved one step by each generator. Bernstein's inequality says that on a nonzero module such a
filtration grows at least like `j ^ n`; modules with a filtration of exactly this growth
(`WeylAction.IsHolonomic`) therefore have bounded chains of invariant subspaces.
-/

noncomputable section

open MvPolynomial

variable {k : Type*} [Field k] {n : ℕ} {M : Type*} [AddCommGroup M] [Module k M]

namespace WeylAction

variable (W : WeylAction k n M)

/-- An exhaustive filtration by finite-dimensional subspaces on which generators have degree 1. -/
structure IsFiltration (F : ℕ → Submodule k M) : Prop where
  mono : Monotone F
  finite : ∀ j, Module.Finite k (F j)
  X_mem : ∀ i j, ∀ m ∈ F j, W.X i m ∈ F (j + 1)
  D_mem : ∀ i j, ∀ m ∈ F j, W.D i m ∈ F (j + 1)
  exhaustive : ∀ m, ∃ j, m ∈ F j

/-- Some filtration grows at most like the `n`-th power of the index. -/
def IsHolonomic : Prop :=
  ∃ F c, W.IsFiltration F ∧ ∀ j, Module.finrank k (F j) ≤ c * (j + 1) ^ n

/-- A subspace stable under all generators. -/
structure IsInvariant (N : Submodule k M) : Prop where
  X_mem : ∀ i, ∀ m ∈ N, W.X i m ∈ N
  D_mem : ∀ i, ∀ m ∈ N, W.D i m ∈ N

/-- The action on an invariant subspace. -/
def restrict (N : Submodule k M) (hN : W.IsInvariant N) : WeylAction k n N where
  X i := (W.X i).restrict (hN.X_mem i)
  D i := (W.D i).restrict (hN.D_mem i)
  commute_X i j := LinearMap.restrict_commute (W.commute_X i j) _ _
  commute_D i j := LinearMap.restrict_commute (W.commute_D i j) _ _
  commutator i j := LinearMap.ext fun m => Subtype.ext <| by
    have h := LinearMap.congr_fun (W.commutator i j) (m : M)
    split_ifs with hij <;> simpa [hij] using h

/-- The action on the quotient by an invariant subspace. -/
def quotient (N : Submodule k M) (hN : W.IsInvariant N) : WeylAction k n (M ⧸ N) where
  X i := N.mapQ N (W.X i) (hN.X_mem i)
  D i := N.mapQ N (W.D i) (hN.D_mem i)
  commute_X i j := Submodule.linearMap_qext _ <| LinearMap.ext fun m => by
    simpa using congrArg N.mkQ (LinearMap.congr_fun (W.commute_X i j).eq m)
  commute_D i j := Submodule.linearMap_qext _ <| LinearMap.ext fun m => by
    simpa using congrArg N.mkQ (LinearMap.congr_fun (W.commute_D i j).eq m)
  commutator i j := Submodule.linearMap_qext _ <| LinearMap.ext fun m => by
    have h := congrArg N.mkQ (LinearMap.congr_fun (W.commutator i j) m)
    split_ifs with hij <;> simpa [hij] using h

@[simp]
theorem restrict_X (N : Submodule k M) (hN : W.IsInvariant N) (i : Fin n) (m : N) :
    ((W.restrict N hN).X i m : M) = W.X i m := rfl

@[simp]
theorem restrict_D (N : Submodule k M) (hN : W.IsInvariant N) (i : Fin n) (m : N) :
    ((W.restrict N hN).D i m : M) = W.D i m := rfl

@[simp]
theorem quotient_X (N : Submodule k M) (hN : W.IsInvariant N) (i : Fin n) (m : M) :
    (W.quotient N hN).X i (Submodule.Quotient.mk m) = Submodule.Quotient.mk (W.X i m) := rfl

@[simp]
theorem quotient_D (N : Submodule k M) (hN : W.IsInvariant N) (i : Fin n) (m : M) :
    (W.quotient N hN).D i (Submodule.Quotient.mk m) = Submodule.Quotient.mk (W.D i m) := rfl

variable {W}

/-- A filtration induces one on an invariant subspace. -/
theorem IsFiltration.restrict {F : ℕ → Submodule k M} (hF : W.IsFiltration F)
    {N : Submodule k M} (hN : W.IsInvariant N) :
    (W.restrict N hN).IsFiltration fun j => (F j).comap N.subtype where
  mono _ _ h := Submodule.comap_mono (hF.mono h)
  finite j := by
    have := hF.finite j
    exact Module.Finite.of_injective (N.subtype.restrict (q := F j) fun _ h => h)
      fun a b h => Subtype.ext (Subtype.ext (congrArg Subtype.val h :))
  X_mem i j m hm := hF.X_mem i j m hm
  D_mem i j m hm := hF.D_mem i j m hm
  exhaustive m := hF.exhaustive m

/-- A filtration induces one on the quotient by an invariant subspace. -/
theorem IsFiltration.quotient {F : ℕ → Submodule k M} (hF : W.IsFiltration F)
    {N : Submodule k M} (hN : W.IsInvariant N) :
    (W.quotient N hN).IsFiltration fun j => (F j).map N.mkQ where
  mono _ _ h := Submodule.map_mono (hF.mono h)
  finite j := have := hF.finite j; inferInstance
  X_mem i j := by rintro _ ⟨m, hm, rfl⟩; exact ⟨_, hF.X_mem i j m hm, rfl⟩
  D_mem i j := by rintro _ ⟨m, hm, rfl⟩; exact ⟨_, hF.D_mem i j m hm, rfl⟩
  exhaustive q := by
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective N q
    exact (hF.exhaustive m).imp fun j hj => ⟨m, hj, rfl⟩

/-- Invariant subspaces of holonomic modules are holonomic. -/
theorem IsHolonomic.restrict (h : W.IsHolonomic) {N : Submodule k M} (hN : W.IsInvariant N) :
    (W.restrict N hN).IsHolonomic := by
  obtain ⟨F, c, hF, hc⟩ := h
  refine ⟨_, c, hF.restrict hN, fun j => le_trans ?_ (hc j)⟩
  have := hF.finite j
  exact LinearMap.finrank_le_finrank_of_injective
    (f := N.subtype.restrict (q := F j) fun _ h => h)
    fun a b h => Subtype.ext (Subtype.ext (congrArg Subtype.val h :))

/-- Quotients of holonomic modules are holonomic. -/
theorem IsHolonomic.quotient (h : W.IsHolonomic) {N : Submodule k M} (hN : W.IsInvariant N) :
    (W.quotient N hN).IsHolonomic := by
  obtain ⟨F, c, hF, hc⟩ := h
  refine ⟨_, c, hF.quotient hN, fun j => le_trans ?_ (hc j)⟩
  have := hF.finite j
  exact Submodule.finrank_map_le _ _

section

variable {σ : Type*} {F : ℕ → Submodule k M} {T : σ → Module.End k M}
  (hT : ∀ i j, Commute (T i) (T j))

/-- A monomial in commuting operators of degree one has the degree of the monomial. -/
theorem commutingEval_monomial_mem (h : ∀ i j, ∀ m ∈ F j, T i m ∈ F (j + 1)) (s : σ →₀ ℕ) :
    ∀ j, ∀ m ∈ F j, commutingEval (k := k) T hT (monomial s 1) m ∈
      F (j + s.sum fun _ e => e) := by
  have hpow : ∀ (i : σ) (e j : ℕ), ∀ m ∈ F j, (T i ^ e) m ∈ F (j + e) := by
    intro i e
    induction e with
    | zero => intro j m hm; simpa using hm
    | succ e ih => intro j m hm; rw [pow_succ', Module.End.mul_apply]; exact h i _ _ (ih j m hm)
  induction s using Finsupp.induction with
  | zero => intro j m hm; simpa using hm
  | single_add i e s hi he ih =>
    intro j m hm
    rw [monomial_single_add, map_mul, map_pow, commutingEval_X, Module.End.mul_apply,
      Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl,
      add_comm e, ← add_assoc]
    exact hpow i e _ _ (ih j m hm)

end

/-- The operator of a polynomial has at most the total degree of the polynomial. -/
theorem IsFiltration.op_mem {F : ℕ → Submodule k M} (hF : W.IsFiltration F)
    {p : MvPolynomial (Fin n ⊕ Fin n) k} {d j : ℕ} (hp : ∀ s ∈ p.support, (s.sum fun _ e => e) ≤ d)
    {m : M} (hm : m ∈ F j) : W.op p m ∈ F (j + d) := by
  rw [p.as_sum, map_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun s hs => ?_
  obtain ⟨⟨a, b⟩, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective s
  have hsum : (Finsupp.sumFinsuppEquivProdFinsupp.symm (a, b)).sum (fun _ e => e) =
      a.sum (fun _ e => e) + b.sum (fun _ e => e) := by
    simp [Finsupp.sumFinsuppEquivProdFinsupp_symm_apply, Finsupp.sum_sumElim, Function.comp_def]
  have h := rename_monomial_mul_rename_monomial (k := k)
    (Finsupp.sumFinsuppEquivProdFinsupp.symm (a, b))
  rw [Equiv.apply_symm_apply] at h
  rw [← mul_one (coeff _ p), ← smul_eq_mul, ← smul_monomial, map_smul, LinearMap.smul_apply, ← h,
    op_mul, Module.End.mul_apply]
  refine Submodule.smul_mem _ _ (hF.mono ?_ (commutingEval_monomial_mem W.commute_X hF.X_mem a _ _
    (commutingEval_monomial_mem W.commute_D hF.D_mem b j m hm)))
  have := hp _ hs
  omega

/-- Differentiation lowers the degree by one. -/
theorem sum_le_of_mem_support_pderiv {σ : Type*} {p : MvPolynomial σ k} {d : ℕ} {i : σ}
    (hp : ∀ s ∈ p.support, (s.sum fun _ e => e) ≤ d + 1) :
    ∀ s ∈ (pderiv i p).support, (s.sum fun _ e => e) ≤ d := by
  intro s hs
  rw [MvPolynomial.mem_support_iff, coeff_pderiv] at hs
  have := hp _ (MvPolynomial.mem_support_iff.2 (left_ne_zero_of_mul hs))
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
    at this
  omega

/-- A nonzero polynomial of degree at most `d` does not kill the `(j₀ + d)`-th step. -/
theorem IsFiltration.eq_zero_of_op_eq_zero [CharZero k] {F : ℕ → Submodule k M}
    (hF : W.IsFiltration F) {j₀ : ℕ} (h₀ : F j₀ ≠ ⊥) :
    ∀ (d : ℕ) (p : MvPolynomial (Fin n ⊕ Fin n) k),
      (∀ s ∈ p.support, (s.sum fun _ e => e) ≤ d) →
      (∀ m ∈ F (j₀ + d), W.op p m = 0) → p = 0 := by
  intro d
  induction d with
  | zero =>
    intro p hp h
    obtain ⟨m, hm, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h₀
    have hpC : p = MvPolynomial.C (coeff 0 p) := eq_C_of_pderiv_eq_zero fun i => by
      ext s
      rw [coeff_pderiv, coeff_zero]
      by_contra hne
      have := hp _ (MvPolynomial.mem_support_iff.2 (left_ne_zero_of_mul hne))
      simp [Finsupp.sum_add_index'] at this
    have := h m hm
    rw [hpC, op_C] at this
    rw [hpC, (smul_eq_zero.1 this).resolve_right hm0, map_zero]
  | succ d ih =>
    intro p hp h
    have hder : ∀ i, pderiv i p = 0 := fun i => by
      refine ih _ (sum_le_of_mem_support_pderiv hp) fun m hm => ?_
      have h1 := h m (hF.mono (by omega) hm)
      rcases i with i | i
      · rw [← D_commutator_op, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, h1,
          map_zero, h _ (hF.D_mem i _ m hm), sub_self]
      · rw [← op_commutator_X, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, h1,
          map_zero, h _ (hF.X_mem i _ m hm), sub_self]
    refine ih p (fun s hs => ?_) fun m hm => h m (hF.mono (by omega) hm)
    rw [eq_C_of_pderiv_eq_zero hder] at hs
    simp only [MvPolynomial.mem_support_iff, coeff_C, ne_eq, ite_eq_right_iff, not_forall] at hs
    obtain ⟨rfl, -⟩ := hs
    simp

/-- Bernstein's lower bound: past a fixed index, step `4 n i` has dimension at least
`(i + 1) ^ n`. -/
theorem IsFiltration.exists_pow_le_finrank [CharZero k] {F : ℕ → Submodule k M}
    (hF : W.IsFiltration F) [Nontrivial M] :
    ∃ J, ∀ i b, J + 4 * n * i ≤ b → (i + 1) ^ n ≤ Module.finrank k (F b) := by
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  obtain ⟨J, hJ⟩ := hF.exhaustive m
  have h₀ : F J ≠ ⊥ := fun h => hm ((Submodule.eq_bot_iff _).1 h m hJ)
  refine ⟨J, fun i b hb => ?_⟩
  have := hF.finite b
  have := hF.finite (J + 2 * n * i)
  let P := MvPolynomial.restrictDegree (Fin n ⊕ Fin n) k i
  have hdeg : ∀ p ∈ P, ∀ s ∈ p.support, (s.sum fun _ e => e) ≤ 2 * n * i := by
    intro p hp s hs
    refine (Finset.sum_le_sum fun a _ => (mem_restrictDegree _ _ _).1 hp s hs a).trans ?_
    rw [Finset.sum_const, smul_eq_mul]
    refine Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans (le_of_eq ?_))
    simp [two_mul]
  let φ : P →ₗ[k] (F (J + 2 * n * i) →ₗ[k] F b) :=
    { toFun := fun p => ((W.op p).comp (F _).subtype).codRestrict (F b) fun m =>
        hF.mono (by nlinarith) (hF.op_mem (hdeg p p.2) m.2)
      map_add' := fun p q => LinearMap.ext fun m => Subtype.ext <| by simp
      map_smul' := fun a p => LinearMap.ext fun m => Subtype.ext <| by simp }
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun p hp => Subtype.ext <| hF.eq_zero_of_op_eq_zero h₀ _ _ (hdeg p p.2) fun m hm =>
      congrArg Subtype.val (LinearMap.congr_fun hp ⟨m, hm⟩)
  have hP : Module.finrank k P = ((i + 1) ^ n) ^ 2 := by
    have e : {s : Fin n ⊕ Fin n →₀ ℕ | ∀ a, s a ≤ i} ≃ (Fin n ⊕ Fin n → Fin (i + 1)) :=
      { toFun := fun s a => ⟨s.1 a, Nat.lt_succ_of_le (s.2 a)⟩
        invFun := fun f => ⟨Finsupp.equivFunOnFinite.symm fun a => (f a : ℕ),
          fun a => Nat.le_of_lt_succ (f a).2⟩
        left_inv := fun s => Subtype.ext <| Finsupp.ext fun a => rfl
        right_inv := fun f => rfl }
    change Module.finrank k (restrictSupport k {s : Fin n ⊕ Fin n →₀ ℕ | ∀ a, s a ≤ i}) = _
    rw [Module.finrank_eq_nat_card_basis (basisRestrictSupport k _), Nat.card_congr e]
    simp [← pow_mul, mul_two, Nat.card_eq_fintype_card]
  have h := LinearMap.finrank_le_finrank_of_injective hφ
  rw [hP, Module.finrank_linearMap] at h
  refine (Nat.pow_le_pow_iff_left two_ne_zero).1 (h.trans ?_)
  rw [sq]
  exact Nat.mul_le_mul_right _ (Submodule.finrank_mono (hF.mono (by nlinarith)))

/-- Bernstein's inequality: a nonzero module has no filtration of growth below `n`. -/
theorem IsFiltration.le_of_finrank_le [CharZero k] [Nontrivial M] {F : ℕ → Submodule k M}
    (hF : W.IsFiltration F) {c d : ℕ} (hc : ∀ j, Module.finrank k (F j) ≤ c * (j + 1) ^ d) :
    n ≤ d := by
  obtain ⟨J, hJ⟩ := hF.exists_pow_le_finrank
  by_contra! hdn
  set K := c * (4 * n + J + 1) ^ d
  have h1 : (K + 1) ^ (d + 1) ≤ K * (K + 1) ^ d := calc
    (K + 1) ^ (d + 1) ≤ (K + 1) ^ n := Nat.pow_le_pow_right K.succ_pos hdn
    _ ≤ c * (J + 4 * n * K + 1) ^ d := (hJ K _ le_rfl).trans (hc _)
    _ ≤ c * ((4 * n + J + 1) * (K + 1)) ^ d :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) d)
    _ = K * (K + 1) ^ d := by rw [mul_pow, ← mul_assoc]
  rw [pow_succ'] at h1
  have := Nat.le_of_mul_le_mul_right h1 (pow_pos K.succ_pos d)
  omega

/-- The lower bound for a proper step in a chain of invariant subspaces. -/
theorem IsFiltration.exists_pow_add_finrank_le [CharZero k] {F : ℕ → Submodule k M}
    (hF : W.IsFiltration F) {N N' : Submodule k M} (hN : W.IsInvariant N)
    (hN' : W.IsInvariant N') (hlt : N < N') :
    ∃ J, ∀ i b, J + 4 * n * i ≤ b → (i + 1) ^ n + Module.finrank k ↥(F b ⊓ N) ≤
      Module.finrank k ↥(F b ⊓ N') := by
  have hQ : (W.quotient N hN).IsInvariant (N'.map N.mkQ) :=
    ⟨fun i => by rintro _ ⟨m, hm, rfl⟩; exact ⟨_, hN'.X_mem i m hm, rfl⟩,
     fun i => by rintro _ ⟨m, hm, rfl⟩; exact ⟨_, hN'.D_mem i m hm, rfl⟩⟩
  have : Nontrivial (N'.map N.mkQ) := by
    obtain ⟨m, hm, hm'⟩ := SetLike.exists_of_lt hlt
    exact nontrivial_of_ne ⟨_, ⟨m, hm, rfl⟩⟩ 0 fun h =>
      hm' ((Submodule.Quotient.mk_eq_zero N).1 (congrArg Subtype.val h))
  obtain ⟨J, hJ⟩ := ((hF.quotient hN).restrict hQ).exists_pow_le_finrank
  refine ⟨J, fun i b hb => ?_⟩
  have := hF.finite b
  let g : ↥(F b ⊓ N') →ₗ[k] M ⧸ N := N.mkQ.comp (F b ⊓ N').subtype
  have hg := g.finrank_range_add_finrank_ker
  have hker : LinearMap.ker g = (F b ⊓ N).comap (F b ⊓ N').subtype := by
    ext x
    simp only [g, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply,
      Submodule.mem_inf, iff_and_self]
    exact fun _ => x.2.1
  have hker' : Module.finrank k (LinearMap.ker g) = Module.finrank k ↥(F b ⊓ N) := by
    rw [hker]
    exact (Submodule.comapSubtypeEquivOfLe (inf_le_inf_left _ hlt.le)).finrank_eq
  refine hg ▸ hker' ▸ Nat.add_le_add_right ((hJ i b hb).trans ?_) _
  refine LinearMap.finrank_le_finrank_of_injective
    (f := (N'.map N.mkQ).subtype.restrict (q := LinearMap.range g) fun x hx => ?_)
    fun a b h => Subtype.ext (Subtype.ext (congrArg Subtype.val h :))
  obtain ⟨y, hy, hyx⟩ := hx
  obtain ⟨z, hz, hzx⟩ := x.2
  refine ⟨⟨y, hy, ?_⟩, hyx⟩
  have hsub : y - z ∈ N := (Submodule.Quotient.eq N).1 (hyx.trans hzx.symm)
  simpa using add_mem (hlt.le hsub) hz

/-- Chains of invariant subspaces of a holonomic module have bounded length. -/
theorem IsHolonomic.exists_length_bound [CharZero k] (h : W.IsHolonomic) :
    ∃ L, ∀ (l : ℕ) (N : ℕ → Submodule k M), (∀ a, W.IsInvariant (N a)) →
      (∀ a < l, N a < N (a + 1)) → l ≤ L := by
  obtain ⟨F, c, hF, hc⟩ := h
  refine ⟨c * (4 * n + 1) ^ n, fun l N hN hlt => ?_⟩
  choose J hJ using fun a : Fin l => hF.exists_pow_add_finrank_le (hN a) (hN (a + 1)) (hlt a a.2)
  set K := Finset.univ.sup J
  set b := K + 4 * n * K
  have := hF.finite b
  have key : ∀ a ≤ l, a * (K + 1) ^ n ≤ Module.finrank k ↥(F b ⊓ N a) := by
    intro a
    induction a with
    | zero => simp
    | succ a ih =>
      intro ha
      rw [Nat.succ_mul, add_comm]
      refine le_trans ?_ (hJ ⟨a, ha⟩ K b
        (Nat.add_le_add_right (Finset.le_sup (f := J) (Finset.mem_univ ⟨a, ha⟩)) _))
      exact Nat.add_le_add_left (ih (by omega)) _
  have h2 : l * (K + 1) ^ n ≤ c * (4 * n + 1) ^ n * (K + 1) ^ n := calc
    l * (K + 1) ^ n ≤ Module.finrank k ↥(F b ⊓ N l) := key l le_rfl
    _ ≤ Module.finrank k (F b) := Submodule.finrank_mono inf_le_left
    _ ≤ c * (b + 1) ^ n := hc b
    _ ≤ c * ((4 * n + 1) * (K + 1)) ^ n :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simp only [b]; nlinarith) n)
    _ = c * (4 * n + 1) ^ n * (K + 1) ^ n := by rw [mul_pow, mul_assoc]
  exact Nat.le_of_mul_le_mul_right h2 (pow_pos K.succ_pos n)

/-- Invariant subspaces of a holonomic module satisfy the ascending chain condition. -/
theorem IsHolonomic.wellFoundedGT [CharZero k] (h : W.IsHolonomic) :
    WellFoundedGT {N : Submodule k M // W.IsInvariant N} := by
  obtain ⟨L, hL⟩ := h.exists_length_bound
  exact ⟨RelEmbedding.wellFounded_iff_isEmpty.2 ⟨fun f => Nat.not_succ_le_self L <|
    hL (L + 1) (fun i => (f i).1) (fun i => (f i).2) fun i _ => f.map_rel_iff.2 i.lt_succ_self⟩⟩

/-- Invariant subspaces of a holonomic module satisfy the descending chain condition. -/
theorem IsHolonomic.wellFoundedLT [CharZero k] (h : W.IsHolonomic) :
    WellFoundedLT {N : Submodule k M // W.IsInvariant N} := by
  obtain ⟨L, hL⟩ := h.exists_length_bound
  exact ⟨RelEmbedding.wellFounded_iff_isEmpty.2 ⟨fun f => Nat.not_succ_le_self L <|
    hL (L + 1) (fun i => (f (L + 1 - i)).1) (fun i => (f _).2) fun i hi =>
      f.map_rel_iff.2 (show L + 1 - (i + 1) < L + 1 - i by omega)⟩⟩

end WeylAction
