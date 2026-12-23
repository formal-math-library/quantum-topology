import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.GrowthToDimension
import Canon.Lemmas.RingTheory.MvPolynomial.BoundedSpan
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Growth from the dimension of the characteristic variety

Let `M` be spanned over `D` by finitely many `v i` and let the characteristic variety of `M` have
dimension at most `d`. Write operators with a degree `e` in the generators of `R` and an order
`p`. The relations between the symbols form a finitely generated bigraded module; so for a large
`N` an operator of bidegree `(e, p)` whose symbol kills the generators gives elements written with
operators of order `< p` and no larger weight `e + N * p`. The filtration by this weight is then
no larger than the graded module, and has growth `d`. Its part in a subspace grows no faster than
the symbols of the elements of the subspace.
-/

noncomputable section

open MvPolynomial Module

/-- An image is no larger than another image together with the image of its kernel. -/
theorem Submodule.finrank_map_le_finrank_map_add {k V W W' : Type*} [Field k] [AddCommGroup V]
    [Module k V] [AddCommGroup W] [Module k W] [AddCommGroup W'] [Module k W']
    (p : Submodule k V) [Module.Finite k p] (f : V →ₗ[k] W) (g : V →ₗ[k] W') :
    finrank k (p.map f) ≤ finrank k (p.map g) + finrank k ((p ⊓ LinearMap.ker g).map f) := by
  have := Submodule.finrank_map_le_finrank_map p (f := f.prod g) (f' := f) fun x hx =>
    congrArg Prod.fst hx.2
  refine this.trans ?_
  have e := LinearMap.finrank_range_add_finrank_ker
    ((LinearMap.snd k W W').domRestrict (p.map (f.prod g)))
  rw [LinearMap.range_domRestrict] at e
  have h1 : (p.map (f.prod g)).map (LinearMap.snd k W W') = p.map g := by
    rw [← Submodule.map_comp, LinearMap.snd_prod]
  have h2 : finrank k (LinearMap.ker ((LinearMap.snd k W W').domRestrict (p.map (f.prod g)))) ≤
      finrank k ((p ⊓ LinearMap.ker g).map f) := by
    refine LinearMap.finrank_le_finrank_of_injective (f :=
      { toFun := fun x => ⟨x.1.1.1, ?_⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }) ?_
    · obtain ⟨⟨_, y, hy, rfl⟩, hx⟩ := x
      exact ⟨y, ⟨hy, hx⟩, rfl⟩
    · intro a b hab
      exact Subtype.ext (Subtype.ext (Prod.ext (congrArg Subtype.val hab :)
        ((show a.1.1.2 = 0 from a.2).trans (show b.1.1.2 = 0 from b.2).symm)))
  rw [h1] at e
  omega

/-- The image of a product of copies of `p` is no larger than copies of its image under a map
with smaller kernel. -/
theorem Submodule.finrank_map_pi_le {k V W Q ι : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [AddCommGroup Q] [Module k Q] [Fintype ι] [DecidableEq ι]
    (f : (ι → V) →ₗ[k] Q) (p : Submodule k V) [Module.Finite k p] (q : V →ₗ[k] W)
    (hker : ∀ i x, q x = 0 → f (Pi.single i x) = 0) {B : ℕ} (hB : finrank k (p.map q) ≤ B) :
    Module.Finite k ((Submodule.pi Set.univ fun _ : ι => p).map f) ∧
      finrank k ((Submodule.pi Set.univ fun _ : ι => p).map f) ≤ Fintype.card ι * B := by
  let P : (∀ i, p.map (f.comp (LinearMap.single k (fun _ => V) i))) →ₗ[k] Q :=
    LinearMap.lsum k _ k fun i => Submodule.subtype _
  have hle : (Submodule.pi Set.univ fun _ : ι => p).map f ≤ LinearMap.range P := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨fun i => ⟨f (Pi.single i (x i)), x i, hx i trivial, rfl⟩, ?_⟩
    simp [P, ← map_sum, Finset.univ_sum_single]
  refine ⟨Submodule.finiteDimensional_of_le hle, (Submodule.finrank_mono hle).trans
    ((LinearMap.finrank_range_le P).trans ?_)⟩
  rw [Module.finrank_pi_fintype, ← smul_eq_mul (Fintype.card ι), ← Finset.card_univ,
    ← Finset.sum_const]
  exact Finset.sum_le_sum fun i _ =>
    le_trans (Submodule.finrank_map_le_finrank_map p fun x hx => hker i x hx.2) hB

/-- Let `L` be a filtration whose steps are covered by subspaces `U P`, with what dies under `π`
already lying lower. The part of `L` in a subspace `V` is no larger than a space holding all
`π x` for `x` in `U P` and in `V` up to lower terms, when the `π (U P)` are independent. -/
theorem Submodule.finrank_count_inf_le {k V W Q : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [AddCommGroup Q] [Module k Q]
    (L : ℕ → Submodule k W) (f : V →ₗ[k] W) (π : V →ₗ[k] Q) (U : ℕ → Submodule k V)
    (hU : ∀ p, Module.Finite k (U p)) (part : ℕ → Q →+ Q) {T : Submodule k Q} [Module.Finite k T]
    (Y : Submodule k W) (h0 : L 0 = ⊥) (hsucc : ∀ P, L (P + 1) ≤ L P ⊔ (U P).map f)
    (hlow : ∀ P, ∀ x ∈ U P, π x = 0 → f x ∈ L P)
    (hpart : ∀ p q, ∀ x ∈ U p, part q (π x) = if p = q then π x else 0)
    (hT : ∀ p, ∀ x ∈ U p, f x ∈ L p ⊔ Y → π x ∈ T) (P : ℕ) :
    Module.Finite k (L P) ∧ finrank k ↥(L P ⊓ Y) ≤ finrank k T := by
  classical
  let Z : ℕ → Submodule k V := fun p => U p ⊓ (L p ⊔ Y).comap f
  have hZ : ∀ p, Module.Finite k (Z p) := fun p =>
    have := hU p
    Submodule.finiteDimensional_of_le inf_le_left
  suffices h : Module.Finite k (L P) ∧
      finrank k ↥(L P ⊓ Y) ≤ finrank k ↥((Finset.range P).sup fun p => (Z p).map π) by
    have hle : (Finset.range P).sup (fun p => (Z p).map π) ≤ T := Finset.sup_le fun p _ => by
      rintro _ ⟨x, hx, rfl⟩
      exact hT p x hx.1 hx.2
    exact h.imp_right fun h => h.trans (Submodule.finrank_mono hle)
  induction P with
  | zero =>
    rw [h0, bot_inf_eq]
    exact ⟨inferInstance, by simp⟩
  | succ P ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have := hU P
    have hfin : Module.Finite k (L (P + 1)) := Submodule.finiteDimensional_of_le (hsucc P)
    refine ⟨hfin, ?_⟩
    have : Module.Finite k ↥((Finset.range P).sup fun p => (Z p).map π) :=
      Submodule.finiteDimensional_finset_sup _ _
    rw [Finset.range_add_one, Finset.sup_insert]
    have hdisj : (Z P).map π ⊓ ((Finset.range P).sup fun p => (Z p).map π) = ⊥ := by
      rw [eq_bot_iff]
      rintro z ⟨⟨x, hx, rfl⟩, hz⟩
      have h2 : part P (π x) = 0 := by
        generalize π x = z at hz ⊢
        rw [SetLike.mem_coe, Finset.sup_eq_iSup, iSup_subtype'] at hz
        induction hz using Submodule.iSup_induction' with
        | mem q y hy =>
          obtain ⟨y, hy, rfl⟩ := hy
          rw [hpart q.1 P y hy.1, if_neg (Finset.mem_range.1 q.2).ne]
        | zero => exact map_zero _
        | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
      rw [Submodule.mem_bot, ← h2, hpart P P x hx.1, if_pos rfl]
    have e1 := Submodule.finrank_sup_add_finrank_inf_eq ((Z P).map π)
      ((Finset.range P).sup fun p => (Z p).map π)
    rw [hdisj, finrank_bot, add_zero] at e1
    have : Module.Finite k ↥(L (P + 1) ⊓ Y) := Submodule.finiteDimensional_of_le inf_le_left
    -- modulo lower terms
    have e2 : finrank k ↥(L (P + 1) ⊓ Y) ≤
        finrank k ((L (P + 1) ⊓ Y).map (L P).mkQ) + finrank k ↥(L P ⊓ Y) := by
      refine (Submodule.finrank_map_le_finrank_map_add _ LinearMap.id (L P).mkQ).trans' ?_ |>.trans
        (Nat.add_le_add_left (Submodule.finrank_mono ?_) _)
      · rw [Submodule.map_id]
      · rw [Submodule.map_id, Submodule.ker_mkQ]
        exact fun x hx => ⟨hx.2, hx.1.2⟩
    have e3 : (L (P + 1) ⊓ Y).map (L P).mkQ ≤ (Z P).map ((L P).mkQ ∘ₗ f) := by
      rintro _ ⟨a, ⟨ha, haY⟩, rfl⟩
      obtain ⟨l, hl, _, ⟨x, hx, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (hsucc P ha)
      refine ⟨x, ⟨hx, ?_⟩, ?_⟩
      · show f x ∈ L P ⊔ Y
        rw [← neg_add_cancel_left l (f x)]
        exact Submodule.add_mem_sup (neg_mem hl) haY
      · rw [map_add, (Submodule.Quotient.mk_eq_zero _).2 hl |> fun h => (h : (L P).mkQ l = 0),
          zero_add]
        rfl
    have := hZ P
    have e4 : finrank k ((Z P).map ((L P).mkQ ∘ₗ f)) ≤ finrank k ((Z P).map π) :=
      Submodule.finrank_map_le_finrank_map _ fun x hx =>
        (Submodule.Quotient.mk_eq_zero _).2 (hlow P x hx.1.1 hx.2)
    have e5 := Submodule.finrank_mono e3
    omega

namespace DifferentialFrame

variable {k R D : Type*} [Field k] [CommRing R] [Algebra k R] [Ring D] [Algebra k D]
  {n : ℕ} (Φ : DifferentialFrame R D n) {σ : Type*} (g : σ → R)
  {M : Type*} [AddCommGroup M] [Module k M] [Module D M] [IsScalarTower k D M]
  {ι : Type*} [Fintype ι]

/-- The bidegree of a variable: degree in the generators of `R`, and order. -/
def bidegree (σ : Type*) (n : ℕ) : Option σ ⊕ Fin n → ℕ × ℕ :=
  Sum.elim (fun _ => (1, 0)) fun _ => (0, 1)

variable (k n) in
/-- Symbols of polynomials in the homogenised generators of `R` and in the derivations. -/
def symbolEval : MvPolynomial (Option σ ⊕ Fin n) k →ₐ[k] MvPolynomial (Fin n) R :=
  aeval (Sum.elim (fun o => C (o.elim 1 g)) X)

@[simp]
theorem symbolEval_X_inl (o : Option σ) :
    symbolEval k n g (X (Sum.inl o)) = C (o.elim 1 g) := by simp [symbolEval]

@[simp]
theorem symbolEval_X_inr (i : Fin n) : symbolEval k n g (X (Sum.inr i)) = X i := by
  simp [symbolEval]

/-- Monomials in the two kinds of variables, built one variable at a time. -/
theorem monomial_induction {P : (Option σ ⊕ Fin n →₀ ℕ) → Prop} (h0 : P 0)
    (h1 : ∀ v a, P a → P (Finsupp.single v 1 + a)) (a : Option σ ⊕ Fin n →₀ ℕ) : P a := by
  induction a using Finsupp.induction with
  | zero => exact h0
  | single_add v m a _ hm ih =>
    clear hm
    induction m with
    | zero => simpa using ih
    | succ m ihm => rw [Nat.add_comm, Finsupp.single_add, add_assoc]; exact h1 _ _ ihm

theorem X_mul_monomial (v : Option σ ⊕ Fin n) (a : Option σ ⊕ Fin n →₀ ℕ) :
    X v * monomial a (1 : k) = monomial (Finsupp.single v 1 + a) 1 := by
  rw [X, monomial_mul, one_mul]

theorem isWeightedHomogeneous_inl (o : Option σ) :
    IsWeightedHomogeneous (bidegree σ n) (X (Sum.inl o) : MvPolynomial _ k) (1, 0) :=
  isWeightedHomogeneous_X k (bidegree σ n) (Sum.inl o)

theorem isWeightedHomogeneous_inr (i : Fin n) :
    IsWeightedHomogeneous (bidegree σ n) (X (Sum.inr i) : MvPolynomial _ k) (0, 1) :=
  isWeightedHomogeneous_X k (bidegree σ n) (Sum.inr i)

/-- The symbol of a polynomial of bidegree `(e, p)` has degree `p`. -/
theorem isHomogeneous_symbolEval {d : ℕ × ℕ} {b : MvPolynomial (Option σ ⊕ Fin n) k}
    (hb : IsWeightedHomogeneous (bidegree σ n) b d) : (symbolEval k n g b).IsHomogeneous d.2 := by
  have key : ∀ a, (symbolEval k n g (monomial a 1)).IsHomogeneous
      (Finsupp.weight (bidegree σ n) a).2 := by
    refine monomial_induction ?_ fun v a ih => ?_
    · simpa using isHomogeneous_one (Fin n) R
    · rw [← X_mul_monomial, map_mul, map_add, Finsupp.weight_single, one_nsmul, Prod.snd_add]
      refine IsHomogeneous.mul ?_ ih
      rcases v with o | i
      · simpa [bidegree] using isHomogeneous_C (Fin n) (o.elim 1 g)
      · simpa [bidegree] using isHomogeneous_X R i
  induction hb using IsWeightedHomogeneous.induction_on with
  | zero => simpa using isHomogeneous_zero (Fin n) R _
  | add p q _ _ hp hq => rw [map_add]; exact hp.add hq
  | monomial a r ha =>
    rw [show monomial a r = r • monomial a 1 by simp [smul_monomial], map_smul, ← ha]
    exact (homogeneousSubmodule (Fin n) R _).smul_of_tower_mem r (key a)

/-- The total degree of a polynomial of bidegree `(e, p)` is `e + p`. -/
theorem weightedHomogeneousSubmodule_le_restrictTotalDegree (e p : ℕ) :
    weightedHomogeneousSubmodule k (bidegree σ n) (e, p) ≤
      restrictTotalDegree (Option σ ⊕ Fin n) k (e + p) := fun b hb => by
  rw [mem_restrictTotalDegree, totalDegree, Finset.sup_le_iff]
  intro a ha
  have key : ∀ a : Option σ ⊕ Fin n →₀ ℕ, (a.sum fun _ m => m) =
      (Finsupp.weight (bidegree σ n) a).1 + (Finsupp.weight (bidegree σ n) a).2 := by
    refine monomial_induction (by simp) fun u a ih => ?_
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl,
      ih, map_add, Finsupp.weight_single, one_nsmul]
    rcases u with o | i <;> simp [bidegree] <;> omega
  rw [key, hb (mem_support_iff.1 ha)]

/-- Every function is, as a symbol, a polynomial of some pure degree in the homogenised
generators. -/
theorem exists_symbolEval_eq_C (hg : Algebra.adjoin k (Set.range g) = ⊤) (r : R) :
    ∃ e, ∀ e' ≥ e, ∃ b : MvPolynomial (Option σ ⊕ Fin n) k,
      IsWeightedHomogeneous (bidegree σ n) b (e', 0) ∧ symbolEval k n g b = C r := by
  have hpad : ∀ m, IsWeightedHomogeneous (bidegree σ n)
      (X (Sum.inl none) ^ m : MvPolynomial _ k) (m, 0) := fun m => by
    simpa using (isWeightedHomogeneous_inl (k := k) (n := n) (σ := σ) none).pow m
  have hr : r ∈ Algebra.adjoin k (Set.range g) := hg ▸ trivial
  induction hr using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨s, rfl⟩ := hx
    refine ⟨1, fun e he => ⟨X (Sum.inl none) ^ (e - 1) * X (Sum.inl (some s)), ?_, by simp⟩⟩
    simpa [Nat.sub_add_cancel he] using (hpad (e - 1)).mul (isWeightedHomogeneous_inl (some s))
  | algebraMap c =>
    refine ⟨0, fun e _ => ⟨C c * X (Sum.inl none) ^ e, (hpad e).C_mul c, ?_⟩⟩
    simp [IsScalarTower.algebraMap_apply k R (MvPolynomial (Fin n) R)]
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨max a b, fun e he => ?_⟩
    obtain ⟨p, hp, hp'⟩ := ha e (le_trans (le_max_left _ _) he)
    obtain ⟨q, hq, hq'⟩ := hb e (le_trans (le_max_right _ _) he)
    exact ⟨p + q, hp.add hq, by rw [map_add, hp', hq', map_add]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨a + b, fun e he => ?_⟩
    obtain ⟨p, hp, hp'⟩ := ha a le_rfl
    obtain ⟨q, hq, hq'⟩ := hb (e - a) (by omega)
    refine ⟨p * q, ?_, by rw [map_mul, hp', hq', map_mul]⟩
    simpa [Nat.add_sub_cancel' (show a ≤ e by omega)] using hp.mul hq

/-- The derivations of the frame move the operators of bidegree `(e, p)` past themselves into
those of bidegree `(e + c, p)`. -/
theorem exists_commutator_eq (hk : ∀ c, Φ.coeff (algebraMap k R c) = algebraMap k D c)
    (hg : Algebra.adjoin k (Set.range g) = ⊤) [Finite σ] :
    ∃ c, ∀ (i : Fin n) (d : ℕ × ℕ) (b : MvPolynomial (Option σ ⊕ Fin n) k),
      IsWeightedHomogeneous (bidegree σ n) b d → ∃ b',
        IsWeightedHomogeneous (bidegree σ n) b' (d + (c, 0)) ∧
        Φ.op i * Φ.nf (symbolEval k n g b) - Φ.nf (symbolEval k n g b) * Φ.op i =
          Φ.nf (symbolEval k n g b') := by
  have := Fintype.ofFinite σ
  choose e he using fun (i : Fin n) (o : Option σ) =>
    exists_symbolEval_eq_C (n := n) g hg (Φ.der i (o.elim 1 g))
  refine ⟨Finset.univ.sup fun p : Fin n × Option σ => e p.1 p.2, fun i d b hb => ?_⟩
  set c := Finset.univ.sup fun p : Fin n × Option σ => e p.1 p.2
  have key : ∀ a, ∃ b', IsWeightedHomogeneous (bidegree σ n) b'
        (Finsupp.weight (bidegree σ n) a + (c, 0)) ∧
      Φ.op i * Φ.nf (symbolEval k n g (monomial a 1)) -
        Φ.nf (symbolEval k n g (monomial a 1)) * Φ.op i = Φ.nf (symbolEval k n g b') := by
    refine monomial_induction ⟨0, isWeightedHomogeneous_zero k _ _, by simp⟩ fun v a ih => ?_
    obtain ⟨b', hb', hbeq⟩ := ih
    rw [← X_mul_monomial, map_mul, map_add, Finsupp.weight_single, one_nsmul]
    rcases v with o | u
    · obtain ⟨q, hq, hq'⟩ := he i o (c + 1) (Nat.le_succ_of_le
        (Finset.le_sup (f := fun p : Fin n × Option σ => e p.1 p.2) (Finset.mem_univ (i, o))))
      refine ⟨q * monomial a 1 + X (Sum.inl o) * b', ?_, ?_⟩
      · refine IsWeightedHomogeneous.add ?_ ?_
        · convert hq.mul (isWeightedHomogeneous_monomial (bidegree σ n) a (1 : k) rfl) using 1
          ext <;> simp [bidegree, add_comm]
          omega
        · simpa [bidegree, add_assoc] using (isWeightedHomogeneous_inl o).mul hb'
      · simp only [map_add, map_mul, hq', symbolEval_X_inl, nf_C_mul]
        rw [← hbeq, ← mul_assoc, Φ.op_coeff]
        noncomm_ring
    · refine ⟨b' * X (Sum.inr u), ?_, ?_⟩
      · simpa [bidegree, add_comm, add_left_comm] using hb'.mul (isWeightedHomogeneous_inr u)
      · simp only [map_mul, symbolEval_X_inr]
        rw [mul_comm (X u) _, nf_mul_X, nf_mul_X, ← hbeq, sub_mul,
          mul_assoc, mul_assoc, mul_assoc, (Φ.op_commute i u).eq]
  induction hb using IsWeightedHomogeneous.induction_on with
  | zero => exact ⟨0, isWeightedHomogeneous_zero k _ _, by simp⟩
  | add p q _ _ hp hq =>
    obtain ⟨p', hp1, hp2⟩ := hp
    obtain ⟨q', hq1, hq2⟩ := hq
    refine ⟨p' + q', hp1.add hq1, ?_⟩
    rw [map_add, map_add, map_add, map_add, ← hp2, ← hq2, mul_add, add_mul]
    abel
  | monomial a r ha =>
    obtain ⟨b', hb', hbeq⟩ := key a
    refine ⟨C r * b', ha ▸ hb'.C_mul r, ?_⟩
    rw [show monomial a r = r • monomial a 1 by simp [smul_monomial], C_mul']
    simp only [map_smul, Φ.nf_smul hk, mul_smul_comm, smul_mul_assoc, ← smul_sub, hbeq]

variable (hk : ∀ c, Φ.coeff (algebraMap k R c) = algebraMap k D c) (v : ι → M)

/-- The element written by a family of coefficients with respect to `v`. -/
def combination : (ι → MvPolynomial (Option σ ⊕ Fin n) k) →ₗ[k] M where
  toFun x := ∑ i, Φ.nf (symbolEval k n g (x i)) • v i
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Φ.nf_smul hk, Finset.smul_sum]

/-- The families of bidegree `(e, p)`. -/
abbrev bihomogeneous (k : Type*) [Field k] (σ ι : Type*) (n e p : ℕ) :
    Submodule k (ι → MvPolynomial (Option σ ⊕ Fin n) k) :=
  Submodule.pi Set.univ fun _ => weightedHomogeneousSubmodule k (bidegree σ n) (e, p)

/-- The elements written with operators of bidegree `(e, p)`. -/
def bilevel (e p : ℕ) : Submodule k M :=
  (bihomogeneous k σ ι n e p).map (Φ.combination g hk v)

/-- Padding with the homogenising variable. -/
theorem bilevel_le {e e' p : ℕ} (h : e ≤ e') :
    Φ.bilevel g hk v e p ≤ Φ.bilevel g hk v e' p := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨fun i => X (Sum.inl none) ^ (e' - e) * x i, fun i _ => ?_, by simp [combination]⟩
  have := ((isWeightedHomogeneous_inl (k := k) (n := n) (σ := σ) none).pow (e' - e)).mul
    (hx i trivial)
  simpa [Nat.sub_add_cancel h] using this

theorem coeff_smul_mem_bilevel (o : Option σ) {e p : ℕ} {m : M}
    (hm : m ∈ Φ.bilevel g hk v e p) :
    Φ.coeff (o.elim 1 g) • m ∈ Φ.bilevel g hk v (e + 1) p := by
  obtain ⟨x, hx, rfl⟩ := hm
  refine ⟨fun i => X (Sum.inl o) * x i, fun i _ => ?_, ?_⟩
  · simpa [add_comm] using (isWeightedHomogeneous_inl o).mul (hx i trivial)
  · simp [combination, nf_C_mul, Finset.smul_sum, mul_smul]

/-- Multiplying by a symbol of a derivation differs from applying it by an operator of the same
order. -/
theorem exists_combination_X_mul (hg : Algebra.adjoin k (Set.range g) = ⊤) [Finite σ] :
    ∃ c, ∀ (i : Fin n) (e p : ℕ), ∀ x ∈ bihomogeneous k σ ι n e p,
      Φ.op i • Φ.combination g hk v x -
          Φ.combination g hk v (fun l => X (Sum.inr i) * x l) ∈
        Φ.bilevel g hk v (e + c) p := by
  obtain ⟨c, hc⟩ := Φ.exists_commutator_eq g hk hg
  refine ⟨c, fun i e p x hx => ?_⟩
  choose y hy hyeq using fun l => hc i (e, p) (x l) (hx l trivial)
  refine ⟨y, fun l _ => by simpa using hy l, ?_⟩
  simp only [combination, LinearMap.coe_mk, AddHom.coe_mk, map_mul, symbolEval_X_inr, ← hyeq,
    Finset.smul_sum, smul_smul, ← Finset.sum_sub_distrib, sub_smul]
  simp [mul_comm (X i), nf_mul_X]

/-- The part of a coefficient family of bidegree `(e, p)`. -/
def bicomponent (e p : ℕ) : (ι → MvPolynomial (Option σ ⊕ Fin n) k) →ₗ[k]
    ι → MvPolynomial (Option σ ⊕ Fin n) k :=
  (weightedHomogeneousComponent (bidegree σ n) (e, p)).compLeft ι

omit [Fintype ι] in
theorem bicomponent_mem (e p : ℕ) (x : ι → MvPolynomial (Option σ ⊕ Fin n) k) :
    bicomponent e p x ∈ bihomogeneous k σ ι n e p :=
  fun i _ => weightedHomogeneousComponent_mem _ (x i) _

/-- The component of a multiple by a variable. -/
theorem component_X_mul (u : Option σ ⊕ Fin n) (d : ℕ × ℕ)
    (b : MvPolynomial (Option σ ⊕ Fin n) k) :
    weightedHomogeneousComponent (bidegree σ n) (bidegree σ n u + d) (X u * b) =
      X u * weightedHomogeneousComponent (bidegree σ n) d b := by
  classical
  ext a
  simp only [coeff_weightedHomogeneousComponent, coeff_X_mul']
  by_cases ha : u ∈ a.support
  · obtain ⟨a', rfl⟩ : ∃ a', a = Finsupp.single u 1 + a' :=
      ⟨a - Finsupp.single u 1, (add_tsub_cancel_of_le
        (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 ha)))).symm⟩
    simp [ha, Finsupp.weight_single, add_right_inj]
  · simp [ha]

theorem component_X_mul_eq_zero (u : Option σ ⊕ Fin n) (d : ℕ × ℕ) (hd : ¬ bidegree σ n u ≤ d)
    (b : MvPolynomial (Option σ ⊕ Fin n) k) :
    weightedHomogeneousComponent (bidegree σ n) d (X u * b) = 0 := by
  classical
  ext a
  rw [coeff_weightedHomogeneousComponent, coeff_X_mul', coeff_zero]
  split_ifs with h1 h2 <;> try rfl
  refine absurd ?_ hd
  obtain ⟨a', rfl⟩ : ∃ a', a = Finsupp.single u 1 + a' :=
    ⟨a - Finsupp.single u 1, (add_tsub_cancel_of_le
      (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 h2)))).symm⟩
  rw [map_add, Finsupp.weight_single, one_nsmul] at h1
  exact h1 ▸ ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩

/-- The families whose components all land in a stable system of subspaces. -/
def componentsIn {c : ℕ} (W : ℕ → ℕ → Submodule k M)
    (hc : ∀ (i : Fin n) (e p : ℕ), ∀ x ∈ bihomogeneous k σ ι n e p,
      Φ.op i • Φ.combination g hk v x -
          Φ.combination g hk v (fun l => X (Sum.inr i) * x l) ∈
        Φ.bilevel g hk v (e + c) p)
    (hcoeff : ∀ o e p, ∀ m ∈ W e p, Φ.coeff ((o : Option σ).elim 1 g) • m ∈ W (e + 1) p)
    (hop : ∀ i e p, ∀ m ∈ W e p, Φ.op i • m ∈ W e (p + 1))
    (hlow : ∀ e p, Φ.bilevel g hk v (e + c) p ≤ W e (p + 1)) :
    Submodule (MvPolynomial (Option σ ⊕ Fin n) k) (ι → MvPolynomial (Option σ ⊕ Fin n) k) where
  carrier := {x | ∀ e p, Φ.combination g hk v (bicomponent e p x) ∈ W e p}
  zero_mem' e p := by simp
  add_mem' {x y} hx hy e p := by
    simp only [map_add]
    exact add_mem (hx e p) (hy e p)
  smul_mem' b x hx := by
    induction b using MvPolynomial.induction_on generalizing x with
    | C r =>
      intro e p
      rw [← MvPolynomial.algebraMap_eq, algebraMap_smul, map_smul, map_smul]
      exact Submodule.smul_mem _ r (hx e p)
    | add s t hs ht =>
      intro e p
      rw [add_smul, map_add, map_add]
      exact add_mem (hs x hx e p) (ht x hx e p)
    | mul_X s u hs =>
      rw [mul_smul]
      refine hs _ fun e p => ?_
      by_cases hle : bidegree σ n u ≤ (e, p)
      · obtain ⟨⟨e', p'⟩, hd⟩ : ∃ d, (e, p) = bidegree σ n u + d :=
          ⟨(e - (bidegree σ n u).1, p - (bidegree σ n u).2),
            Prod.ext (Nat.add_sub_cancel' hle.1).symm (Nat.add_sub_cancel' hle.2).symm⟩
        have hcomp : bicomponent e p ((X u : MvPolynomial (Option σ ⊕ Fin n) k) • x) =
            fun l => X u * bicomponent e' p' x l := funext fun l => by
          show weightedHomogeneousComponent _ (e, p) (X u * x l) = _
          rw [hd, component_X_mul]
          rfl
        rw [hcomp]
        rcases u with o | i
        · simp only [bidegree, Sum.elim_inl, Prod.mk_add_mk, Prod.mk.injEq, zero_add] at hd
          obtain ⟨rfl, rfl⟩ := hd
          have := hcoeff o e' p _ (hx e' p)
          rw [Nat.add_comm]
          simpa [combination, nf_C_mul, Finset.smul_sum, mul_smul] using this
        · simp only [bidegree, Sum.elim_inr, Prod.mk_add_mk, Prod.mk.injEq, zero_add] at hd
          obtain ⟨rfl, rfl⟩ := hd
          rw [Nat.add_comm, ← sub_sub_cancel (Φ.op i • Φ.combination g hk v (bicomponent e p' x))
            (Φ.combination g hk v _)]
          exact sub_mem (hop i e p' _ (hx e p')) (hlow e p' (hc i e p' _ (bicomponent_mem e p' x)))
      · have : bicomponent e p ((X u : MvPolynomial (Option σ ⊕ Fin n) k) • x) = 0 :=
          funext fun l => component_X_mul_eq_zero u _ hle _
        rw [this, map_zero]
        exact zero_mem _

/-- The elements written with operators of order `< p` and weight at most `j`. -/
def weightLevel (N j p : ℕ) : Submodule k M :=
  ⨆ q, ⨆ (_ : q < p ∧ N * q ≤ j), Φ.bilevel g hk v (j - N * q) q

theorem bilevel_le_weightLevel {N j p e q : ℕ} (hq : q < p) (he : e + N * q ≤ j) :
    Φ.bilevel g hk v e q ≤ Φ.weightLevel g hk v N j p :=
  (Φ.bilevel_le g hk v (by omega)).trans
    (le_iSup₂_of_le q ⟨hq, by omega⟩ le_rfl)

theorem weightLevel_le_iff {N j p : ℕ} {W : Submodule k M} :
    Φ.weightLevel g hk v N j p ≤ W ↔
      ∀ q, q < p → N * q ≤ j → Φ.bilevel g hk v (j - N * q) q ≤ W := by
  simp [weightLevel, iSup_le_iff]

theorem coeff_smul_mem_weightLevel (o : Option σ) {N j p : ℕ} {m : M}
    (hm : m ∈ Φ.weightLevel g hk v N j p) :
    Φ.coeff (o.elim 1 g) • m ∈ Φ.weightLevel g hk v N (j + 1) p := by
  have : Φ.weightLevel g hk v N j p ≤
      (Φ.weightLevel g hk v N (j + 1) p).comap
        (Algebra.lsmul k k M (Φ.coeff (o.elim 1 g))) :=
    (Φ.weightLevel_le_iff g hk v).2 fun q hq hqj y hy =>
      Φ.bilevel_le_weightLevel g hk v (e := j - N * q + 1) hq (by omega)
        (Φ.coeff_smul_mem_bilevel g hk v o hy)
  exact this hm

theorem op_smul_mem_weightLevel {c : ℕ}
    (hc : ∀ (i : Fin n) (e p : ℕ), ∀ x ∈ bihomogeneous k σ ι n e p,
      Φ.op i • Φ.combination g hk v x -
          Φ.combination g hk v (fun l => X (Sum.inr i) * x l) ∈
        Φ.bilevel g hk v (e + c) p)
    (i : Fin n) {N j p : ℕ} (hN : c ≤ N) {m : M} (hm : m ∈ Φ.weightLevel g hk v N j p) :
    Φ.op i • m ∈ Φ.weightLevel g hk v N (j + N) (p + 1) := by
  have : Φ.weightLevel g hk v N j p ≤
      (Φ.weightLevel g hk v N (j + N) (p + 1)).comap (Algebra.lsmul k k M (Φ.op i : D)) :=
    (Φ.weightLevel_le_iff g hk v).2 fun q hq hqj y hy => by
      obtain ⟨x, hx, rfl⟩ := hy
      show Φ.op i • Φ.combination g hk v x ∈ Φ.weightLevel g hk v N (j + N) (p + 1)
      rw [← sub_add_cancel (Φ.op i • Φ.combination g hk v x)
        (Φ.combination g hk v fun l => X (Sum.inr i) * x l)]
      refine add_mem (Φ.bilevel_le_weightLevel g hk v (q := q) (e := j - N * q + c) (by omega)
        (by omega) (hc i _ _ x hx)) ?_
      refine Φ.bilevel_le_weightLevel g hk v (q := q + 1) (e := j - N * q) (by omega)
        (by rw [Nat.mul_succ]; omega) ⟨_, fun l _ => ?_, rfl⟩
      simpa [add_comm] using (isWeightedHomogeneous_inr i).mul (hx l trivial)
  exact this hm

variable (hv : Submodule.span D (Set.range v) = ⊤)

omit [Fintype ι] in
theorem apply_mem_level_one (i : ι) : v i ∈ (Φ.spanFiltration _ hv).level 1 :=
  AddSubgroup.subset_closure ⟨1, Φ.one_mem_orderLT, v i, ⟨i, rfl⟩, (one_smul D _).symm⟩

theorem bilevel_le_level (e p : ℕ) :
    Φ.bilevel g hk v e p ≤ (Φ.spanFiltration _ hv).levelSubspace hk (p + 1) := by
  rintro _ ⟨x, hx, rfl⟩
  exact sum_mem fun i _ => AddSubgroup.subset_closure ⟨_, Φ.nf_mem_orderLT
    (isHomogeneous_mem_polyLT (isHomogeneous_symbolEval g (hx i trivial))), v i, ⟨i, rfl⟩, rfl⟩

/-- The elements of order `< p` have bounded weight. -/
theorem exists_mem_weightLevel (hg : Algebra.adjoin k (Set.range g) = ⊤) {p : ℕ} {m : M}
    (hm : m ∈ (Φ.spanFiltration _ hv).level p) :
    ∃ E, ∀ (N e : ℕ), E ≤ e → m ∈ Φ.weightLevel g hk v N (e + N * (p - 1)) p := by
  classical
  induction hm using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨P, hP, _, ⟨i, rfl⟩, rfl⟩ := hx
    obtain ⟨s, hs, rfl⟩ := hP
    refine polyLT_induction (P := fun s => ∃ E, ∀ (N e : ℕ), E ≤ e →
      Φ.nf s • v i ∈ Φ.weightLevel g hk v N (e + N * (p - 1)) p) ⟨0, fun N e _ => by simp⟩
      ?_ (fun α r hα => ?_) hs
    · rintro a b ⟨E, hE⟩ ⟨E', hE'⟩
      refine ⟨max E E', fun N e he => ?_⟩
      rw [map_add, add_smul]
      exact add_mem (hE N e (le_trans (le_max_left _ _) he))
        (hE' N e (le_trans (le_max_right _ _) he))
    · obtain ⟨E, hE⟩ := exists_symbolEval_eq_C (n := n) g hg r
      obtain ⟨b, hb, hb'⟩ := hE E le_rfl
      have key : ∀ a : Fin n →₀ ℕ, ∃ q : MvPolynomial (Option σ ⊕ Fin n) k,
          IsWeightedHomogeneous (bidegree σ n) q (0, a.degree) ∧
          symbolEval k n g q = monomial a 1 := by
        intro a
        refine ⟨monomial (a.mapDomain Sum.inr) 1, isWeightedHomogeneous_monomial _ _ _ ?_, ?_⟩
        · simp only [Finsupp.weight_apply, Finsupp.sum_mapDomain_index_inj Sum.inr_injective]
          simp [bidegree, Finsupp.sum, Finsupp.degree_apply, Prod.ext_iff, Prod.fst_sum,
            Prod.snd_sum]
        · rw [← rename_monomial, symbolEval, aeval_rename]
          simp [monomial_eq]
      obtain ⟨q, hq, hq'⟩ := key α
      refine ⟨E, fun N e he => ?_⟩
      refine Φ.bilevel_le_weightLevel g hk v (e := E) hα ?_
        ⟨Pi.single i (b * q), fun l _ => ?_, ?_⟩
      · have := Nat.mul_le_mul_left N (show α.degree ≤ p - 1 by omega)
        omega
      · rcases eq_or_ne l i with rfl | hl
        · simpa using hb.mul hq
        · simp [hl]
      · show ∑ l, Φ.nf _ • v l = _
        rw [Finset.sum_eq_single i (fun l _ hl => by simp [hl]) (by simp), Pi.single_eq_same,
          map_mul, hb', hq', C_mul_monomial, mul_one]
  | zero => exact ⟨0, fun N e _ => zero_mem _⟩
  | add a b _ _ ha hb =>
    obtain ⟨E, hE⟩ := ha
    obtain ⟨E', hE'⟩ := hb
    exact ⟨max E E', fun N e he => add_mem (hE N e (le_trans (le_max_left _ _) he))
      (hE' N e (le_trans (le_max_right _ _) he))⟩
  | neg a _ ha => exact ha.imp fun E hE N e he => neg_mem (hE N e he)

/-- For large `N`, what is written in bidegree `(e, p)` and has order `< p` is written with order
`< p` and weight at most `e + N * p`. -/
theorem exists_bilevel_inf_level_le [Finite σ] (hg : Algebra.adjoin k (Set.range g) = ⊤)
    {c : ℕ} (hc : ∀ (i : Fin n) (e p : ℕ), ∀ x ∈ bihomogeneous k σ ι n e p,
      Φ.op i • Φ.combination g hk v x -
          Φ.combination g hk v (fun l => X (Sum.inr i) * x l) ∈
        Φ.bilevel g hk v (e + c) p) :
    ∃ N, c ≤ N ∧ 1 ≤ N ∧ ∀ e p,
      Φ.bilevel g hk v e p ⊓ (Φ.spanFiltration _ hv).levelSubspace hk p ≤
        Φ.weightLevel g hk v N (e + N * p) p := by
  classical
  set G := Φ.spanFiltration _ hv
  let H := Φ.componentsIn g hk v (fun _ p => G.levelSubspace hk p) hc
    (fun o _ p m hm => by
      rcases p with _ | p
      · rw [Filtration.mem_levelSubspace, G.level_zero, AddSubgroup.mem_bot] at hm
        simp [hm]
      · simpa using G.smul_mem_succ (a := 0) (Φ.coeff_mem_orderLT _) hm)
    (fun i _ p m hm => by
      rcases p with _ | p
      · rw [Filtration.mem_levelSubspace, G.level_zero, AddSubgroup.mem_bot] at hm
        simp [hm]
      · simpa [Nat.add_comm 1] using G.smul_mem_succ (Φ.op_mem_orderLT i) hm)
    (fun e p => Φ.bilevel_le_level g hk v hv (e + c) p)
  have hfin : ∀ x ∈ H, ∃ N₀, ∀ N ≥ N₀, ∀ e p,
      Φ.combination g hk v (bicomponent e p x) ∈ Φ.weightLevel g hk v N (e + N * p) p := by
    intro x hx
    choose E hE using fun d : ℕ × ℕ => Φ.exists_mem_weightLevel g hk v hv hg (hx d.1 d.2)
    let T := Finset.univ.biUnion fun i => (x i).support.image (Finsupp.weight (bidegree σ n))
    refine ⟨T.sup E, fun N hN e p => ?_⟩
    by_cases hd : (e, p) ∈ T
    · rcases p with _ | p
      · have h := hx e 0
        rw [Filtration.mem_levelSubspace, G.level_zero, AddSubgroup.mem_bot] at h
        rw [h]
        exact zero_mem _
      have := hE (e, p + 1) N (e + N) (((Finset.le_sup hd).trans hN).trans (Nat.le_add_left _ _))
      simp only [Nat.add_sub_cancel] at this
      rwa [Nat.mul_succ, ← add_assoc, add_right_comm]
    · have h0 : bicomponent e p x = 0 := funext fun i =>
        weightedHomogeneousComponent_eq_zero_of_notMem _ _ _ fun h =>
          hd (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, h⟩)
      rw [h0, map_zero]
      exact zero_mem _
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian H
  choose N₀ hN₀ using fun x : S => hfin x (hS ▸ Submodule.subset_span x.2)
  refine ⟨(Finset.univ.sup N₀ ⊔ c) ⊔ 1, le_sup_right.trans le_sup_left, le_sup_right, ?_⟩
  set N := (Finset.univ.sup N₀ ⊔ c) ⊔ 1 with hNdef
  have hcN : c ≤ N := le_sup_right.trans le_sup_left
  have hle : H ≤ Φ.componentsIn g hk v (fun e p => Φ.weightLevel g hk v N (e + N * p) p) hc
      (fun o e p m hm => by
        rw [Nat.add_right_comm]
        exact Φ.coeff_smul_mem_weightLevel g hk v o hm)
      (fun i e p m hm => by
        rw [Nat.mul_succ, ← add_assoc]
        exact Φ.op_smul_mem_weightLevel g hk v hc i hcN hm)
      (fun e p => Φ.bilevel_le_weightLevel g hk v p.lt_succ_self
        (by rw [Nat.mul_succ]; omega)) := by
    rw [← hS, Submodule.span_le]
    exact fun x hx => hN₀ ⟨x, hx⟩ N
      ((Finset.le_sup (Finset.mem_univ _)).trans (le_sup_left.trans le_sup_left))
  rintro e p _ ⟨⟨x, hx, rfl⟩, hxp⟩
  have hcomp : ∀ e' p', bicomponent e' p' x = if e' = e ∧ p' = p then x else 0 := fun e' p' => by
    funext i
    show weightedHomogeneousComponent _ (e', p') (x i) = _
    rw [weightedHomogeneousComponent_of_mem (hx i trivial)]
    simp only [Prod.mk.injEq]
    split_ifs <;> rfl
  have hxH : x ∈ H := fun e' p' => by
    rw [hcomp]
    split_ifs with h
    · rw [h.2]; exact hxp
    · rw [map_zero]; exact zero_mem _
  have := hle hxH e p
  rwa [hcomp, if_pos ⟨rfl, rfl⟩] at this

/-- The dimension of the combinations of elements of a submodule of the graded module grows with the
dimension of the support of the submodule. -/
theorem exists_finrank_boundedSpan_inf_le [Finite σ] (hg : Algebra.adjoin k (Set.range g) = ⊤)
    {Q : Type*} [AddCommGroup Q] [Module (MvPolynomial (Fin n) R) Q] [Module k Q]
    [IsScalarTower k (MvPolynomial (Fin n) R) Q] (η : ι → Q) {d : ℕ}
    (T : Submodule (MvPolynomial (Fin n) R) Q) (hd : ringKrullDim
      (MvPolynomial (Fin n) R ⧸ Module.annihilator (MvPolynomial (Fin n) R) T) ≤ d) :
    ∃ b, ∀ j, Module.Finite k ↥(boundedSpan (symbolEval k n g) η j ⊓ T.restrictScalars k) ∧
      finrank k ↥(boundedSpan (symbolEval k n g) η j ⊓ T.restrictScalars k) ≤ b * (j + 1) ^ d := by
  classical
  obtain ⟨κ, _, t, ht⟩ := exists_boundedSpan_inf_le (symbolEval k n g) η T
  set I := (Module.annihilator (MvPolynomial (Fin n) R) T).comap (symbolEval k n g)
  have hψ : Function.Surjective (symbolEval k n g) := fun s => by
    obtain ⟨b, rfl⟩ := aeval_symbol_surjective (n := n) hg s
    refine ⟨rename (Sum.map some id) b, ?_⟩
    rw [symbolEval, aeval_rename]
    congr 2
    ext u : 1
    rcases u with u | u <;> rfl
  have hI : ringKrullDim (MvPolynomial (Option σ ⊕ Fin n) k ⧸ I) ≤ d :=
    le_trans (le_of_eq (ringKrullDim_eq_of_ringEquiv (RingEquiv.ofBijective
      (Ideal.quotientMap _ (symbolEval k n g).toRingHom le_rfl)
      ⟨Ideal.quotientMap_injective, Ideal.quotientMap_surjective hψ⟩))) hd
  obtain ⟨b, hb⟩ := exists_finrank_map_restrictTotalDegree_le I hI
  refine ⟨Fintype.card κ * b, fun j => ?_⟩
  obtain ⟨h1, h2⟩ := Submodule.finrank_map_pi_le
    (MvPolynomial.combination (symbolEval k n g) fun l => (t l : Q)) _
    (Ideal.Quotient.mkₐ k I).toLinearMap (fun i x hx => Finset.sum_eq_zero fun l _ => by
      rcases eq_or_ne l i with rfl | hl
      · rw [Pi.single_eq_same]
        exact congrArg Subtype.val (Module.mem_annihilator.1
          ((Ideal.Quotient.eq_zero_iff_mem (I := I)).1 hx : symbolEval k n g x ∈ _) (t l))
      · simp [hl]) (hb j)
  have h1 : Module.Finite k (boundedSpan (symbolEval k n g) (fun l => (t l : Q)) j) := h1
  have := Submodule.finiteDimensional_of_le (ht j)
  exact ⟨this, (Submodule.finrank_mono (ht j)).trans (h2.trans_eq (mul_assoc _ _ _).symm)⟩

include hk in
/-- A module spanned by finitely many elements has a growth filtration with dimensions growing like
those of the symbols: its part in a subspace whose symbols lie in `T` grows with the dimension of
the support of `T`. -/
theorem exists_growthFiltration_inf_le [Finite σ] (hg : Algebra.adjoin k (Set.range g) = ⊤)
    {d : ℕ} : ∀ T : Submodule (MvPolynomial (Fin n) R) (Φ.spanFiltration _ hv).Gr, ringKrullDim
      (MvPolynomial (Fin n) R ⧸ Module.annihilator (MvPolynomial (Fin n) R) T) ≤ d →
    ∃ (F : ℕ → Submodule k M) (c : ℕ), Φ.IsGrowthFiltration k g F ∧ ∀ Y : Submodule k M,
      (∀ (p : ℕ) (x : (Φ.spanFiltration _ hv).level (p + 1)), (x : M) ∈ Y →
        (Φ.spanFiltration _ hv).cls p x ∈ T) → ∀ j, finrank k ↥(F j ⊓ Y) ≤ c * (j + 1) ^ d := by
  classical
  obtain ⟨c, hc⟩ := Φ.exists_combination_X_mul g hk v hg
  obtain ⟨N, hcN, hN, hkey⟩ := Φ.exists_bilevel_inf_level_le g hk v hv hg hc
  set G := Φ.spanFiltration _ hv
  intro T hd
  let := Module.compHom G.Gr (algebraMap k (MvPolynomial (Fin n) R))
  have : IsScalarTower k (MvPolynomial (Fin n) R) G.Gr :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let η : ι → G.Gr := fun i => G.cls 0 ⟨v i, Φ.apply_mem_level_one v hv i⟩
  let π := MvPolynomial.combination (symbolEval k n g) η
  -- the symbol of an element of bidegree `(e, p)`
  have hπ : ∀ e p, ∀ x ∈ bihomogeneous k σ ι n e p, ∃ h,
      π x = G.cls p ⟨Φ.combination g hk v x, h⟩ := by
    intro e p x hx
    refine ⟨Φ.bilevel_le_level g hk v hv e p ⟨x, hx, rfl⟩, ?_⟩
    have h1 : ∀ i, Φ.nf (symbolEval k n g (x i)) • v i ∈ G.level (p + 1) := fun i =>
      AddSubgroup.subset_closure ⟨_, Φ.nf_mem_orderLT (isHomogeneous_mem_polyLT
        (isHomogeneous_symbolEval g (hx i trivial))), v i, ⟨i, rfl⟩, rfl⟩
    rw [G.cls_congr rfl (y := ∑ i, ⟨_, h1 i⟩) (by simp [combination]), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [G.smul_cls (isHomogeneous_symbolEval g (hx i trivial))]
    exact G.cls_congr (add_zero p) rfl
  have hUfin : ∀ e p, Module.Finite k (bihomogeneous k σ ι n e p) := fun e p => by
    have := Submodule.finiteDimensional_of_le
      (weightedHomogeneousSubmodule_le_restrictTotalDegree (k := k) (σ := σ) (n := n) e p)
    exact Module.Finite.of_injective
      ({ toFun := fun x i => ⟨x.1 i, x.2 i trivial⟩
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } :
        bihomogeneous k σ ι n e p →ₗ[k] ι → weightedHomogeneousSubmodule k (bidegree σ n) (e, p))
      fun a b hab => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun hab i))
  obtain ⟨b, hb⟩ := exists_finrank_boundedSpan_inf_le g hg η T hd
  -- the count
  set U : ℕ → ℕ → Submodule k (ι → MvPolynomial (Option σ ⊕ Fin n) k) := fun j p =>
    if N * p ≤ j then bihomogeneous k σ ι n (j - N * p) p else ⊥ with hUdef
  have hU : ∀ {j p x}, x ∈ U j p → N * p ≤ j ∧ x ∈ bihomogeneous k σ ι n (j - N * p) p ∨ x = 0 := by
    intro j p x hx
    by_cases hp : N * p ≤ j
    · rw [hUdef] at hx
      simp only [hp, if_true] at hx
      exact Or.inl ⟨hp, hx⟩
    · rw [hUdef] at hx
      simp only [hp, if_false, Submodule.mem_bot] at hx
      exact Or.inr hx
  have hlevel : ∀ j p, Φ.weightLevel g hk v N j p ≤ G.levelSubspace hk p := fun j p =>
    (Φ.weightLevel_le_iff g hk v).2 fun q hq _ =>
      (Φ.bilevel_le_level g hk v hv _ q).trans (G.mono' (Nat.succ_le_of_lt hq))
  have hcount : ∀ (Y : Submodule k M), (∀ (p : ℕ) (x : G.level (p + 1)), (x : M) ∈ Y →
      G.cls p x ∈ T) → ∀ j P, Module.Finite k (Φ.weightLevel g hk v N j P) ∧
      finrank k ↥(Φ.weightLevel g hk v N j P ⊓ Y) ≤ b * (j + 1) ^ d := by
    intro Y hY j P
    have := (hb j).1
    refine (Submodule.finrank_count_inf_le (fun P => Φ.weightLevel g hk v N j P)
      (Φ.combination g hk v) π (U j) (fun p => ?_) G.part
      (T := boundedSpan (symbolEval k n g) η j ⊓ T.restrictScalars k) Y ?_ ?_ ?_ ?_ ?_ P).imp_right
      fun h => h.trans (hb j).2
    · have := hUfin (j - N * p) p
      by_cases hp : N * p ≤ j
      · rw [show U j p = bihomogeneous k σ ι n (j - N * p) p from if_pos hp]
        infer_instance
      · rw [show U j p = ⊥ from if_neg hp]
        infer_instance
    · exact eq_bot_iff.2 ((Φ.weightLevel_le_iff g hk v).2 fun q hq => absurd hq q.not_lt_zero)
    · intro Q
      refine (Φ.weightLevel_le_iff g hk v).2 fun q hq hqj => ?_
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hq) with h | rfl
      · exact (Φ.bilevel_le_weightLevel g hk v h (by omega)).trans le_sup_left
      · rw [hUdef]
        simp only [hqj, if_true]
        exact le_sup_right
    · intro Q x hx hx0
      rcases hU hx with ⟨hQ, hx'⟩ | rfl
      · obtain ⟨h, e⟩ := hπ _ _ x hx'
        rw [e, G.cls_eq_zero_iff] at hx0
        have := hkey _ _ ⟨⟨x, hx', rfl⟩, hx0⟩
        rwa [Nat.sub_add_cancel hQ] at this
      · rw [map_zero]; exact zero_mem _
    · intro p q x hx
      rcases hU hx with ⟨-, hx'⟩ | rfl
      · obtain ⟨h, e⟩ := hπ _ _ x hx'
        rw [e, G.part_cls]
      · simp
    · intro p x hx hxY
      rcases hU hx with ⟨hp, hx'⟩ | rfl
      · refine ⟨⟨x, fun i _ => ?_, rfl⟩, ?_⟩
        · have hdeg := weightedHomogeneousSubmodule_le_restrictTotalDegree _ _ (hx' i trivial)
          show x i ∈ restrictTotalDegree (Option σ ⊕ Fin n) k j
          rw [mem_restrictTotalDegree] at hdeg ⊢
          have : p ≤ N * p := Nat.le_mul_of_pos_left p (by omega)
          omega
        · obtain ⟨h, e⟩ := hπ _ _ x hx'
          obtain ⟨l, hl, y, hy, hly⟩ := Submodule.mem_sup.1 hxY
          have hl' := hlevel j p hl
          have hy' : y ∈ G.level (p + 1) := by
            rw [← add_sub_cancel_left l y, hly]
            exact sub_mem h (G.mono' p.le_succ hl')
          show π x ∈ T
          have h1 : Φ.combination g hk v x - y ∈ G.level p := by
            rw [← hly, add_sub_cancel_right]
            exact hl'
          rw [e, (G.cls_eq_cls_iff (j := p) ⟨_, h⟩ ⟨y, hy'⟩).2 h1]
          exact hY p _ hy
      · rw [map_zero]; exact zero_mem _
  refine ⟨fun j => Φ.weightLevel g hk v N (N * j) (N * j + 1), b * N ^ d,
    ⟨fun a a' h => ?_, fun j => (hcount ⊥ (fun p x hx => ?_) _ _).1, fun s j m hm => ?_,
      fun i j m hm => ?_, fun m => ?_⟩, fun Y hY j => ?_⟩
  · have := Nat.mul_le_mul_left N h
    exact (Φ.weightLevel_le_iff g hk v).2 fun q hq hqj =>
      Φ.bilevel_le_weightLevel g hk v (by omega) (by omega)
  · rw [(G.cls_eq_zero_iff x).2 (by rw [(Submodule.mem_bot k).1 hx]; exact zero_mem _)]
    exact zero_mem _
  · have h1 := Φ.coeff_smul_mem_weightLevel g hk v (some s) hm
    refine (Φ.weightLevel_le_iff g hk v).2 (fun q hq hqj => ?_) h1
    exact Φ.bilevel_le_weightLevel g hk v (by rw [Nat.mul_succ]; omega)
      (by rw [Nat.mul_succ]; omega)
  · have h1 := Φ.op_smul_mem_weightLevel g hk v hc i hcN hm
    refine (Φ.weightLevel_le_iff g hk v).2 (fun q hq hqj => ?_) h1
    exact Φ.bilevel_le_weightLevel g hk v (by rw [Nat.mul_succ]; omega)
      (by rw [Nat.mul_succ]; omega)
  · obtain ⟨p, hp⟩ := G.exhaustive m
    obtain ⟨E, hE⟩ := Φ.exists_mem_weightLevel g hk v hv hg hp
    refine ⟨E + p, (Φ.weightLevel_le_iff g hk v).2 (fun q hq hqj => ?_) (hE N E le_rfl)⟩
    have h1 := Nat.mul_le_mul_left N (show p - 1 ≤ p by omega)
    have h2 : E ≤ N * E := Nat.le_mul_of_pos_left E (by omega)
    have h3 : p ≤ N * p := Nat.le_mul_of_pos_left p (by omega)
    refine Φ.bilevel_le_weightLevel g hk v ?_ ?_ <;> rw [Nat.mul_add] <;> omega
  · refine (hcount Y hY _ _).2.trans ?_
    rw [mul_assoc _ (N ^ d), ← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) d)

include hk in
/-- A module spanned by finitely many elements has growth `d` if the characteristic variety
defined by the filtration they span has dimension at most `d`. -/
theorem hasGrowth_of_spanFiltration [Finite σ] (hg : Algebra.adjoin k (Set.range g) = ⊤) {d : ℕ}
    (hd : ringKrullDim (MvPolynomial (Fin n) R ⧸
      Module.annihilator (MvPolynomial (Fin n) R) (Φ.spanFiltration _ hv).Gr) ≤ d) :
    Φ.HasGrowth k g M d := by
  obtain ⟨F, c, hF, hc⟩ := Φ.exists_growthFiltration_inf_le g hk v hv hg (d := d) ⊤ (by
    rwa [Submodule.topEquiv.annihilator_eq])
  refine ⟨F, c, hF, fun j => ?_⟩
  have h1 := hc ⊤ (fun _ _ _ => trivial) j
  rwa [inf_top_eq] at h1

end DifferentialFrame
