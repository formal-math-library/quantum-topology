import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.SymbolBridge
import Mathlib.Algebra.Ring.Opposite
import Mathlib.RingTheory.Ideal.Height

/-!
# The transposed frame

Right modules over a ring with a differential frame are left modules over the opposite ring, which
has the transposed frame: the same functions and derivations, the operators changed in sign. The
order is the same, and the principal symbols differ by the sign of the fibre coordinates.
-/

noncomputable section

open MvPolynomial

universe u v

namespace DifferentialFrame

variable {R : Type u} {D : Type v} [CommRing R] [Ring D] {n : ℕ}

variable (R n) in
/-- The automorphism `ξ ↦ -ξ` of the symbol algebra. -/
def signFlip : MvPolynomial (Fin n) R ≃ₐ[R] MvPolynomial (Fin n) R :=
  AlgEquiv.ofAlgHom (aeval fun i => -X i) (aeval fun i => -X i)
    (MvPolynomial.algHom_ext fun i => by simp) (MvPolynomial.algHom_ext fun i => by simp)

theorem signFlip_X (i : Fin n) : signFlip R n (X i) = -X i :=
  aeval_X _ _

theorem signFlip_signFlip (s : MvPolynomial (Fin n) R) : signFlip R n (signFlip R n s) = s :=
  (signFlip R n).symm_apply_apply s

theorem signFlip_monomial (α : Fin n →₀ ℕ) (c : R) :
    signFlip R n (monomial α c) = monomial α ((-1 : ℤ) ^ α.degree • c) := by
  induction hd : α.degree generalizing α with
  | zero =>
    obtain rfl : α = 0 := (Finsupp.degree_eq_zero_iff α).1 hd
    simp [← C_apply, signFlip]
  | succ k ih =>
    obtain ⟨β, i, rfl⟩ := exists_eq_add_single (show α ≠ 0 by rintro rfl; simp at hd)
    rw [map_add, Finsupp.degree_single] at hd
    rw [show monomial (β + Finsupp.single i 1) c = monomial β c * X i by
        rw [X, monomial_mul, mul_one],
      map_mul, ih β (by omega), signFlip_X, mul_neg, X, monomial_mul, mul_one, ← map_neg,
      pow_succ, mul_neg_one, neg_smul]

theorem signFlip_homogeneousComponent (a : ℕ) (s : MvPolynomial (Fin n) R) :
    homogeneousComponent a (signFlip R n s) = signFlip R n (homogeneousComponent a s) := by
  induction s using MvPolynomial.induction_on' with
  | monomial α c =>
    rw [signFlip_monomial, homogeneousComponent_of_mem (isHomogeneous_monomial _ rfl),
      homogeneousComponent_of_mem (isHomogeneous_monomial _ rfl)]
    split_ifs with h
    · rw [signFlip_monomial]
    · rw [map_zero]
  | add p q hp hq => simp only [map_add, hp, hq]

theorem signFlip_mem_polyLT {d : ℕ} {s : MvPolynomial (Fin n) R} (hs : s ∈ polyLT R n d) :
    signFlip R n s ∈ polyLT R n d := by
  refine polyLT_induction (P := fun s => signFlip R n s ∈ polyLT R n d)
    (by rw [map_zero]; exact zero_mem _) (fun p q hp hq => by rw [map_add]; exact add_mem hp hq)
    (fun α c hα => ?_) hs
  rw [signFlip_monomial]
  exact monomial_mem_polyLT _ hα

theorem evalCommuting_single (op : Fin n → D) (h : ∀ i j, Commute (op i) (op j)) (i : Fin n) :
    monomialHom op h (Multiplicative.ofAdd (Finsupp.single i 1)) = op i := by
  show evalCommuting op h (monomial (Finsupp.single i 1) 1) = op i
  simp [evalCommuting, ← X_pow_eq_monomial]

variable (Φ : DifferentialFrame R D n)

/-- Functions as elements of the opposite ring. -/
def transposeCoeff : R →+* Dᵐᵒᵖ :=
  Φ.coeff.toOpposite fun x y => (Commute.all x y).map Φ.coeff

/-- The derivations as elements of the opposite ring, with their sign changed. -/
def transposeOp (i : Fin n) : Dᵐᵒᵖ := MulOpposite.op (-Φ.op i)

theorem transposeOp_commute (i j : Fin n) : Commute (Φ.transposeOp i) (Φ.transposeOp j) :=
  (Φ.op_commute i j).neg_left.neg_right.op

theorem unop_monomialHom_transpose (α : Fin n →₀ ℕ) :
    (monomialHom Φ.transposeOp Φ.transposeOp_commute (Multiplicative.ofAdd α)).unop =
      (-1 : ℤ) ^ α.degree • Φ.opMonomial α := by
  induction hd : α.degree generalizing α with
  | zero =>
    obtain rfl : α = 0 := (Finsupp.degree_eq_zero_iff α).1 hd
    simp [opMonomial_zero]
  | succ k ih =>
    obtain ⟨β, i, rfl⟩ := exists_eq_add_single (show α ≠ 0 by rintro rfl; simp at hd)
    rw [map_add, Finsupp.degree_single] at hd
    rw [ofAdd_add, map_mul, evalCommuting_single, MulOpposite.unop_mul, ih β (by omega),
      transposeOp, MulOpposite.unop_op, opMonomial_add, opMonomial_single, pow_succ, mul_neg_one,
      neg_smul, neg_mul, mul_smul_comm]
    have h : Commute (Φ.op i) (Φ.opMonomial β) := by
      rw [← Φ.opMonomial_single i, Commute, SemiconjBy, ← opMonomial_add, ← opMonomial_add,
        add_comm]
    rw [h.eq]

/-- The operator with coefficients to the right of the signed monomials. -/
def signedRightNormalForm : MvPolynomial (Fin n) R →+ D :=
  (MulOpposite.opAddEquiv : D ≃+ Dᵐᵒᵖ).symm.toAddMonoidHom.comp
    (normalFormHom Φ.transposeCoeff Φ.transposeOp Φ.transposeOp_commute)

theorem signedRightNormalForm_monomial (α : Fin n →₀ ℕ) (c : R) :
    Φ.signedRightNormalForm (monomial α c) =
      ((-1 : ℤ) ^ α.degree • Φ.opMonomial α) * Φ.coeff c := by
  show MulOpposite.unop (AddMonoidAlgebra.liftNC (Φ.transposeCoeff : R →+ Dᵐᵒᵖ)
    (monomialHom Φ.transposeOp Φ.transposeOp_commute) (AddMonoidAlgebra.single α c)) = _
  rw [AddMonoidAlgebra.liftNC_single, MulOpposite.unop_mul, unop_monomialHom_transpose]
  rfl

theorem signedRightNormalForm_sub_mem {d : ℕ} {s : MvPolynomial (Fin n) R}
    (hs : s ∈ polyLT R n (d + 1)) :
    Φ.signedRightNormalForm s - Φ.nf (signFlip R n s) ∈ Φ.orderLT d := by
  refine polyLT_induction (P := fun s =>
    Φ.signedRightNormalForm s - Φ.nf (signFlip R n s) ∈ Φ.orderLT d) (by simp) ?_
    (fun α c hα => ?_) hs
  · intro p q hp hq
    convert add_mem hp hq using 1
    simp only [map_add]
    abel
  rw [signedRightNormalForm_monomial, signFlip_monomial, nf_monomial, map_zsmul, smul_mul_assoc,
    smul_mul_assoc, ← smul_sub]
  refine zsmul_mem (Φ.commutator_coeff_mem ?_ c) _
  have h := Φ.mul_opMonomial_mem Φ.one_mem_orderLT α
  rw [one_mul] at h
  exact Φ.orderLT_mono (by omega) h

theorem signedRightNormalForm_mem {d : ℕ} {s : MvPolynomial (Fin n) R} (hs : s ∈ polyLT R n d) :
    Φ.signedRightNormalForm s ∈ Φ.orderLT d := by
  rcases d with _ | d
  · rw [polyLT_zero, Submodule.mem_bot] at hs
    rw [hs, map_zero]
    exact zero_mem _
  · have h := add_mem (Φ.orderLT_mono (Nat.le_succ d) (Φ.signedRightNormalForm_sub_mem hs))
      (Φ.nf_mem_orderLT (signFlip_mem_polyLT hs))
    rwa [sub_add_cancel] at h

theorem exists_signedRightNormalForm_eq (d : ℕ) : ∀ {P : D}, P ∈ Φ.orderLT d →
    ∃ s ∈ polyLT R n d, Φ.signedRightNormalForm s = P := by
  induction d with
  | zero =>
    intro P hP
    rw [orderLT_zero, AddSubgroup.mem_bot] at hP
    exact ⟨0, zero_mem _, by rw [map_zero, hP]⟩
  | succ d ih =>
    intro P hP
    have hs : signFlip R n (Φ.nf.symm P) ∈ polyLT R n (d + 1) :=
      signFlip_mem_polyLT (Φ.mem_orderLT.1 hP)
    have h := Φ.signedRightNormalForm_sub_mem hs
    rw [signFlip_signFlip, AddEquiv.apply_symm_apply] at h
    obtain ⟨t, ht, hte⟩ := ih h
    exact ⟨_, sub_mem hs (polyLT_mono (Nat.le_succ d) ht), by
      rw [map_sub, hte, sub_sub_cancel]⟩

theorem eq_zero_of_signedRightNormalForm_eq_zero (d : ℕ) : ∀ {s : MvPolynomial (Fin n) R},
    s ∈ polyLT R n d → Φ.signedRightNormalForm s = 0 → s = 0 := by
  induction d with
  | zero =>
    intro s hs _
    rwa [polyLT_zero, Submodule.mem_bot] at hs
  | succ d ih =>
    intro s hs h0
    have h := Φ.signedRightNormalForm_sub_mem hs
    rw [h0, zero_sub, neg_mem_iff, mem_orderLT, AddEquiv.symm_apply_apply] at h
    have := signFlip_mem_polyLT h
    rw [signFlip_signFlip] at this
    exact ih this h0

/-- The transposed frame of the opposite ring. -/
def transpose : DifferentialFrame R Dᵐᵒᵖ n where
  coeff := Φ.transposeCoeff
  der := Φ.der
  op := Φ.transposeOp
  op_commute := Φ.transposeOp_commute
  op_coeff i f := MulOpposite.unop_injective <| by
    show Φ.coeff f * -Φ.op i = -Φ.op i * Φ.coeff f + Φ.coeff (Φ.der i f)
    rw [neg_mul, Φ.op_coeff]
    noncomm_ring
  normalForm_bijective := by
    have hinj : Function.Injective Φ.signedRightNormalForm := (injective_iff_map_eq_zero _).2
      fun s hs => Φ.eq_zero_of_signedRightNormalForm_eq_zero _ (mem_polyLT_totalDegree s) hs
    refine ⟨fun a b h => hinj (congrArg MulOpposite.unop h), fun P => ?_⟩
    obtain ⟨d, hd⟩ := Φ.exists_mem_orderLT P.unop
    obtain ⟨s, -, hs⟩ := Φ.exists_signedRightNormalForm_eq _ hd
    exact ⟨s, MulOpposite.unop_injective hs⟩

theorem unop_transpose_nf (s : MvPolynomial (Fin n) R) :
    (Φ.transpose.nf s).unop = Φ.signedRightNormalForm s := rfl

/-- The transposed frame has the same order. -/
theorem mem_transpose_orderLT {d : ℕ} {P : Dᵐᵒᵖ} :
    P ∈ Φ.transpose.orderLT d ↔ P.unop ∈ Φ.orderLT d := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact Φ.signedRightNormalForm_mem hs
  · intro h
    obtain ⟨s, hs, hse⟩ := Φ.exists_signedRightNormalForm_eq d h
    exact ⟨s, hs, MulOpposite.unop_injective hse⟩

/-- The symbols of the transposed frame differ by the sign of the fibre coordinates. -/
theorem transpose_symbol {a : ℕ} {P : Dᵐᵒᵖ} (hP : P.unop ∈ Φ.orderLT (a + 1)) :
    Φ.transpose.symbol a P = signFlip R n (Φ.symbol a P.unop) := by
  obtain ⟨s, hs, hse⟩ := Φ.exists_signedRightNormalForm_eq _ hP
  have h2 := Φ.symbol_eq_zero (Φ.signedRightNormalForm_sub_mem hs)
  rw [map_sub, sub_eq_zero, Φ.symbol_apply a (Φ.nf _), AddEquiv.symm_apply_apply, hse,
    signFlip_homogeneousComponent] at h2
  rw [h2, signFlip_signFlip, symbol_apply,
    show P = Φ.transpose.nf s from MulOpposite.unop_injective hse.symm, AddEquiv.symm_apply_apply]

end DifferentialFrame

namespace FilteredAlgebra.SymbolRing

variable {D S : Type*} [Ring D] [CommRing S] {ι : Type*}

/-- A change of symbols by an automorphism carries the module of symbols and its annihilator
along. -/
theorem mem_annihilator_symbolSpan_iff {F F' : SymbolRing D S} (θ : S ≃+* S)
    (hpiece : ∀ p x, x ∈ F.piece p ↔ x ∈ F'.piece p)
    (hsymb : ∀ p, ∀ x ∈ F.piece p, F'.symbol p x = θ (F.symbol p x))
    (d : ι → ℤ) (K : Submodule D (ι → D)) (s : S) :
    θ s ∈ Module.annihilator S ((ι → S) ⧸ F'.symbolSpan d K) ↔
      s ∈ Module.annihilator S ((ι → S) ⧸ F.symbolSpan d K) := by
  have hθ : ∀ v, v ∈ F.symbolSpan d K ↔ θ ∘ v ∈ F'.symbolSpan d K := by
    intro v
    constructor
    · intro hv
      induction hv using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨p, x, hK, hx, rfl⟩ := hv
        refine Submodule.subset_span ⟨p, x, hK, F'.mem_piecePi.2 fun i =>
          (hpiece _ _).1 (F.mem_piecePi.1 hx i), funext fun i => ?_⟩
        exact hsymb _ _ (F.mem_piecePi.1 hx i)
      | zero =>
        rw [show (θ ∘ (0 : ι → S)) = 0 from funext fun _ => map_zero θ]
        exact zero_mem _
      | add v w _ _ hv hw =>
        rw [show (θ ∘ (v + w)) = θ ∘ v + θ ∘ w from funext fun _ => map_add θ _ _]
        exact add_mem hv hw
      | smul r v _ hv =>
        rw [show (θ ∘ (r • v)) = θ r • (θ ∘ v) from funext fun _ => map_mul θ _ _]
        exact Submodule.smul_mem _ _ hv
    · intro hv
      obtain ⟨w, rfl⟩ : ∃ w, v = θ.symm ∘ w := ⟨θ ∘ v, funext fun i => (θ.symm_apply_apply _).symm⟩
      rw [show θ ∘ θ.symm ∘ w = w from funext fun i => θ.apply_symm_apply _] at hv
      induction hv using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨p, x, hK, hx, rfl⟩ := hv
        have hx' : x ∈ F.piecePi d p :=
          F.mem_piecePi.2 fun i => (hpiece _ _).2 (F'.mem_piecePi.1 hx i)
        refine Submodule.subset_span ⟨p, x, hK, hx', funext fun i => ?_⟩
        simp [symbolPi, hsymb _ _ (F.mem_piecePi.1 hx' i)]
      | zero =>
        rw [show (θ.symm ∘ (0 : ι → S)) = 0 from funext fun _ => map_zero θ.symm]
        exact zero_mem _
      | add v w _ _ hv hw =>
        rw [show (θ.symm ∘ (v + w)) = θ.symm ∘ v + θ.symm ∘ w from
          funext fun _ => map_add θ.symm _ _]
        exact add_mem hv hw
      | smul r v _ hv =>
        rw [show (θ.symm ∘ (r • v)) = θ.symm r • (θ.symm ∘ v) from
          funext fun _ => map_mul θ.symm _ _]
        exact Submodule.smul_mem _ _ hv
  simp only [Module.mem_annihilator, (Submodule.Quotient.mk_surjective _).forall,
    ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, hθ]
  constructor
  · intro h v
    have := h (θ ∘ v)
    rwa [show (θ ∘ (s • v)) = θ s • (θ ∘ v) from funext fun _ => map_mul θ _ _]
  · intro h v
    have := h (θ.symm ∘ v)
    rwa [show (θ ∘ (s • θ.symm ∘ v)) = θ s • v from funext fun _ => by simp] at this

end FilteredAlgebra.SymbolRing

namespace DifferentialFrame

variable {R : Type u} {D : Type v} [CommRing R] [Ring D] {n : ℕ} (Φ : DifferentialFrame R D n)

open FilteredAlgebra in
/-- Flipping the signs of the variables carries the support for the transposed frame into the
support for the opposite filtered ring. -/
theorem annihilator_op_le_comap_signFlip {m : ℕ} {d : Fin m → ℤ}
    {K : Submodule Dᵐᵒᵖ (Fin m → Dᵐᵒᵖ)} {q : Ideal (MvPolynomial (Fin n) R)}
    (hle : Module.annihilator (MvPolynomial (Fin n) R)
      ((Fin m → MvPolynomial (Fin n) R) ⧸ Φ.transpose.symbolRing.symbolSpan d K) ≤ q) :
    Module.annihilator (MvPolynomial (Fin n) R)
      ((Fin m → MvPolynomial (Fin n) R) ⧸ Φ.symbolRing.op.symbolSpan d K) ≤
        q.comap (signFlip R n).toRingEquiv := fun s hs => by
  refine hle ((SymbolRing.mem_annihilator_symbolSpan_iff (F := Φ.symbolRing.op)
    (F' := Φ.transpose.symbolRing) (signFlip R n).toRingEquiv
    (fun p x => (Φ.mem_transpose_orderLT).symm) (fun p x hx => ?_) d K s).2 hs)
  rw [SymbolRing.mem_op_piece, symbolRing_piece] at hx
  rw [symbolRing_symbol, SymbolRing.op_symbol, symbolRing_symbol]
  exact Φ.transpose_symbol (Φ.orderLT_mono (by omega) hx)

end DifferentialFrame
