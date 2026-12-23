import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Induced
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Lift

/-!
# An induced module tensored with a flat connection

Let `D` be a ring with a differential frame over `R` and `N` an `R`-module with commuting
operators `∇ i` obeying the Leibniz rules of the derivations of the frame. The tensor product over
`R` of a `D`-module `E` and `N` carries the commuting operators `∂ i ⊗ 1 + 1 ⊗ ∇ i`. For the
induced module `E = D ⊗[R] Q` it is the polynomial group on `Q ⊗[R] N` whose variables are these
operators: the projection formula `(D ⊗ Q) ⊗ N = D ⊗ (Q ⊗ N)`.

The inverse map is found without filtrations: the additive maps from `N` to the polynomial group
form a `D`-module, a function acting on the source and `∂ i` by commutation with `∇ i`.

## Main results

* `DifferentialFrame.tensorOp`, `DifferentialFrame.tensorOp_commute`: the tensor connection.
* `DifferentialFrame.inducedTwistEquiv`: the polynomial description.
* `DifferentialFrame.inducedTwistEquiv_tensorOp`: the operators become the variables.
-/

noncomputable section

open MvPolynomial TensorProduct

universe u v w

namespace DifferentialFrame

variable {R D : Type u} [CommRing R] [Ring D] {n : ℕ} (Φ : DifferentialFrame R D n)
  {N : Type w} [AddCommGroup N] [Module R N] {nabla : Fin n → N →+ N}

section Tensor

variable (hleib : ∀ i (r : R) (s : N), nabla i (r • s) = Φ.der i r • s + r • nabla i s)
  (hcomm : ∀ i j (s : N), nabla i (nabla j s) = nabla j (nabla i s))
  {E : Type v} [AddCommGroup E] [Module D E] [Module R E]
  (hE : ∀ (r : R) (e : E), Φ.coeff r • e = r • e)

/-- The operator `∂ i ⊗ 1 + 1 ⊗ ∇ i` on the tensor product of a `D`-module and `N`. -/
def tensorOp (i : Fin n) : E ⊗[R] N →+ E ⊗[R] N :=
  liftAddHom
    (AddMonoidHom.mk'
      (fun e => AddMonoidHom.mk' (fun s => (Φ.op i • e) ⊗ₜ[R] s + e ⊗ₜ[R] nabla i s)
        fun s s' => by rw [map_add, tmul_add, tmul_add]; abel)
      fun e e' => AddMonoidHom.ext fun s => by
        simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, smul_add, add_tmul]
        abel)
    fun r e s => by
      have h : Φ.op i • r • e = r • Φ.op i • e + Φ.der i r • e := by
        rw [← hE r e, smul_smul, Φ.op_coeff, add_smul, mul_smul, hE, hE]
      simp only [AddMonoidHom.mk'_apply, h, add_tmul, hleib, tmul_add, ← smul_tmul (R := R)]
      abel

/-- The tensor connection on a pure tensor. -/
@[simp]
theorem tensorOp_tmul (i : Fin n) (e : E) (s : N) :
    Φ.tensorOp hleib hE i (e ⊗ₜ[R] s) = (Φ.op i • e) ⊗ₜ[R] s + e ⊗ₜ[R] nabla i s :=
  rfl

include hcomm in
/-- The operators of the tensor connection commute. -/
theorem tensorOp_commute (i j : Fin n) (x : E ⊗[R] N) :
    Φ.tensorOp hleib hE i (Φ.tensorOp hleib hE j x) =
      Φ.tensorOp hleib hE j (Φ.tensorOp hleib hE i x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul e s =>
    simp only [tensorOp_tmul, map_add, smul_smul, (Φ.op_commute i j).eq, hcomm i j]
    abel
  | add x y hx hy => simp only [map_add, hx, hy]

end Tensor

section Induced

variable (hleib : ∀ i (r : R) (s : N), nabla i (r • s) = Φ.der i r • s + r • nabla i s)
  (hcomm : ∀ i j (s : N), nabla i (nabla j s) = nabla j (nabla i s))
  (Q : Type u) [AddCommGroup Q] [Module R Q]

/-- The induced module, with functions acting on the left. -/
def InducedLeft : Type u :=
  Φ.RightModule ⊗[R] Q

instance : AddCommGroup (Φ.InducedLeft Q) :=
  inferInstanceAs (AddCommGroup (Φ.RightModule ⊗[R] Q))

instance : Module D (Φ.InducedLeft Q) :=
  inferInstanceAs (Module D (Φ.RightModule ⊗[R] Q))

instance : Module R (Φ.InducedLeft Q) :=
  Module.compHom _ Φ.coeff

/-- Functions act through the operators of order zero. -/
theorem inducedLeft_smul (r : R) (e : Φ.InducedLeft Q) : Φ.coeff r • e = r • e :=
  rfl

variable {Q} in
/-- The generator of the induced module given by an element. -/
def inducedGen : Q →+ Φ.InducedLeft Q :=
  (TensorProduct.mk R Φ.RightModule Q (Φ.toRight 1)).toAddMonoidHom

/-- The generators are linear over the functions. -/
theorem inducedGen_smul (r : R) (q : Q) : Φ.inducedGen (r • q) = r • Φ.inducedGen q := by
  change Φ.toRight 1 ⊗ₜ[R] (r • q) = Φ.coeff r • (Φ.toRight 1 ⊗ₜ[R] q)
  rw [← smul_tmul, TensorProduct.smul_tmul', smul_toRight, one_mul]
  congr 1
  exact (mul_one (Φ.coeff r)).symm

/-- The generators generate the induced module under the operators of the frame. -/
theorem inducedLeft_induction {motive : Φ.InducedLeft Q → Prop}
    (gen : ∀ q, motive (Φ.inducedGen q))
    (add : ∀ e e', motive e → motive e' → motive (e + e'))
    (op : ∀ i e, motive e → motive (Φ.op i • e)) (e : Φ.InducedLeft Q) : motive e := by
  have mono : ∀ (α : Fin n →₀ ℕ) (e : Φ.InducedLeft Q), motive e →
      motive (Φ.opMonomial α • e) := by
    intro α
    induction α using Finsupp.induction_linear with
    | zero => intro e he; rwa [opMonomial_zero, one_smul]
    | add f g hf hg => intro e he; rw [opMonomial_add, mul_smul]; exact hf _ (hg _ he)
    | single i b =>
      induction b with
      | zero => intro e he; rwa [Finsupp.single_zero, opMonomial_zero, one_smul]
      | succ b ih =>
        intro e he
        rw [add_comm b, Finsupp.single_add, opMonomial_add, opMonomial_single, mul_smul]
        exact op i _ (ih _ he)
  obtain ⟨y, rfl⟩ := (Φ.bijective_tmul_opMonomial Q).2 e
  induction y using Finsupp.induction_linear with
  | zero =>
    rw [map_zero]
    have h := gen 0
    rwa [map_zero] at h
  | add f g hf hg => rw [map_add]; exact add _ _ hf hg
  | single α q =>
    rw [Finsupp.liftAddHom_apply_single]
    have h := mono α _ (gen q)
    have e : Φ.opMonomial α • Φ.inducedGen q =
        (Φ.toRight (Φ.opMonomial α) ⊗ₜ[R] q : Φ.InducedLeft Q) := by
      change (Φ.opMonomial α • Φ.toRight 1) ⊗ₜ[R] q = _
      congr 1
      exact mul_one (Φ.opMonomial α)
    rw [e] at h
    exact h

/-- The polynomial group on `Q ⊗[R] N`. -/
abbrev TwistPoly (R : Type u) [CommRing R] (n : ℕ) (Q : Type u) [AddCommGroup Q] [Module R Q]
    (N : Type w) [AddCommGroup N] [Module R N] : Type (max u w) :=
  (Fin n →₀ ℕ) →₀ Q ⊗[R] N

/-- The shift of exponents. -/
def polyShift (α : Fin n →₀ ℕ) : TwistPoly R n Q N →+ TwistPoly R n Q N :=
  Finsupp.mapDomain.addMonoidHom (α + ·)

/-- Shifts add up. -/
theorem polyShift_add (α β : Fin n →₀ ℕ) (t : TwistPoly R n Q N) :
    polyShift Q (α + β) t = polyShift Q α (polyShift Q β t) := by
  change Finsupp.mapDomain _ t = Finsupp.mapDomain _ (Finsupp.mapDomain _ t)
  rw [← Finsupp.mapDomain_comp]
  congr 1
  funext γ
  exact add_assoc α β γ

/-- A function acts on maps out of `N` through the source. -/
def sourceAct : R →+* AddMonoid.End (N →+ TwistPoly R n Q N) where
  toFun r := AddMonoidHom.mk' (fun h => h.comp (DistribSMul.toAddMonoidHom N r))
    fun _ _ => rfl
  map_one' := AddMonoidHom.ext fun h => AddMonoidHom.ext fun s => by
    change h ((1 : R) • s) = h s
    rw [one_smul]
  map_mul' r r' := AddMonoidHom.ext fun h => AddMonoidHom.ext fun s => by
    change h ((r * r') • s) = h (r' • r • s)
    rw [smul_smul, mul_comm r]
  map_zero' := AddMonoidHom.ext fun h => AddMonoidHom.ext fun s => by
    change h ((0 : R) • s) = 0
    rw [zero_smul, map_zero]
  map_add' r r' := AddMonoidHom.ext fun h => AddMonoidHom.ext fun s => by
    change h ((r + r') • s) = h (r • s) + h (r' • s)
    rw [add_smul, map_add]

variable (nabla) in
/-- The operator of the frame on maps out of `N`: the commutator with `∇ i`. -/
def commutatorAct (i : Fin n) : AddMonoid.End (N →+ TwistPoly R n Q N) :=
  AddMonoidHom.mk'
    (fun h => (polyShift Q (Finsupp.single i 1)).comp h - h.comp (nabla i))
    fun h h' => AddMonoidHom.ext fun s => by
      simp only [AddMonoidHom.add_apply, AddMonoidHom.sub_apply, AddMonoidHom.coe_comp,
        Function.comp_apply, map_add]
      abel

include hcomm in
/-- The commutators commute. -/
theorem commutatorAct_commute (i j : Fin n) :
    Commute (commutatorAct nabla Q i) (commutatorAct (R := R) nabla Q j) :=
  AddMonoidHom.ext fun h => AddMonoidHom.ext fun s => by
    change polyShift Q _ (polyShift Q _ (h s) - h (nabla j s)) -
        (polyShift Q _ (h (nabla i s)) - h (nabla j (nabla i s))) =
      polyShift Q _ (polyShift Q _ (h s) - h (nabla i s)) -
        (polyShift Q _ (h (nabla j s)) - h (nabla i (nabla j s)))
    rw [map_sub, map_sub, ← polyShift_add, ← polyShift_add,
      add_comm (Finsupp.single i 1) (Finsupp.single j 1), hcomm i j]
    abel

include hleib in
/-- The commutators obey the rule of the frame with the functions. -/
theorem commutatorAct_sourceAct (i : Fin n) (f : R) :
    commutatorAct nabla Q i * sourceAct (R := R) (N := N) Q f =
      sourceAct Q f * commutatorAct nabla Q i + sourceAct Q (Φ.der i f) :=
  AddMonoidHom.ext fun h => AddMonoidHom.ext fun s => by
    change polyShift Q _ (h (f • s)) - h (f • nabla i s) =
      polyShift Q _ (h (f • s)) - h (nabla i (f • s)) + h (Φ.der i f • s)
    rw [hleib, map_add]
    abel

/-- Operators act on the maps out of `N`. -/
def homAct : D →+* AddMonoid.End (N →+ TwistPoly R n Q N) :=
  Φ.lift (sourceAct Q) (commutatorAct nabla Q) (commutatorAct_commute hcomm Q)
    (Φ.commutatorAct_sourceAct hleib Q)

variable {Q} in
/-- An element of `Q` as a map out of `N`. -/
def genHom : Q →+ (N →+ TwistPoly R n Q N) :=
  AddMonoidHom.mk'
    (fun q => (Finsupp.singleAddHom 0).comp (TensorProduct.mk R Q N q).toAddMonoidHom)
    fun q q' => AddMonoidHom.ext fun s => by
      change Finsupp.single 0 ((q + q') ⊗ₜ[R] s) = _
      rw [add_tmul, Finsupp.single_add]
      rfl

/-- The induced module maps to the maps out of `N`. -/
def inducedHom : Φ.InducedLeft Q →+ (N →+ TwistPoly R n Q N) :=
  liftAddHom (M := Φ.RightModule) (N := Q)
    (AddMonoidHom.mk' (fun P => (Φ.homAct hleib hcomm Q (Φ.toRight.symm P)).comp genHom)
      fun P P' => AddMonoidHom.ext fun q => by
        change Φ.homAct hleib hcomm Q (Φ.toRight.symm P + Φ.toRight.symm P') (genHom q) = _
        rw [map_add]
        rfl)
    fun r P q => by
      change Φ.homAct hleib hcomm Q (Φ.toRight.symm P * Φ.coeff r) (genHom q) =
        Φ.homAct hleib hcomm Q (Φ.toRight.symm P) (genHom (r • q))
      rw [map_mul]
      change Φ.homAct hleib hcomm Q (Φ.toRight.symm P)
        (Φ.homAct hleib hcomm Q (Φ.coeff r) (genHom q)) = _
      congr 1
      rw [homAct, lift_coeff]
      refine AddMonoidHom.ext fun s => ?_
      change Finsupp.single 0 (q ⊗ₜ[R] (r • s)) = Finsupp.single 0 ((r • q) ⊗ₜ[R] s)
      rw [smul_tmul]

/-- The map out of the induced module commutes with the operators. -/
theorem inducedHom_smul (P : D) (e : Φ.InducedLeft Q) :
    Φ.inducedHom hleib hcomm Q (P • e) =
      Φ.homAct hleib hcomm Q P (Φ.inducedHom hleib hcomm Q e) := by
  induction e using TensorProduct.induction_on with
  | zero =>
    change Φ.inducedHom hleib hcomm Q (P • (0 : Φ.InducedLeft Q)) =
      Φ.homAct hleib hcomm Q P (Φ.inducedHom hleib hcomm Q (0 : Φ.InducedLeft Q))
    rw [smul_zero, map_zero, map_zero]
  | tmul T q =>
    change Φ.homAct hleib hcomm Q (P * Φ.toRight.symm T) (genHom q) = _
    rw [map_mul]
    rfl
  | add x y hx hy =>
    let x' : Φ.InducedLeft Q := x
    let y' : Φ.InducedLeft Q := y
    change Φ.inducedHom hleib hcomm Q (P • (x' + y')) =
      Φ.homAct hleib hcomm Q P (Φ.inducedHom hleib hcomm Q (x' + y'))
    rw [smul_add, map_add, map_add, map_add]
    exact congrArg₂ (· + ·) hx hy

/-- The value on a generator. -/
theorem inducedHom_gen (q : Q) (s : N) :
    Φ.inducedHom hleib hcomm Q (Φ.inducedGen q) s = Finsupp.single 0 (q ⊗ₜ[R] s) := by
  change Φ.homAct hleib hcomm Q (Φ.toRight.symm (Φ.toRight 1)) (genHom q) s = _
  rw [Equiv.symm_apply_apply, map_one]
  rfl

/-- The polynomial coordinates. -/
def twistCoord : Φ.InducedLeft Q ⊗[R] N →+ TwistPoly R n Q N :=
  liftAddHom (Φ.inducedHom hleib hcomm Q) fun r e s => by
    change Φ.inducedHom hleib hcomm Q (Φ.coeff r • e) s =
      Φ.inducedHom hleib hcomm Q e (r • s)
    rw [inducedHom_smul, homAct, lift_coeff]
    rfl

/-- The polynomial coordinates turn the tensor connection into the variables. -/
theorem twistCoord_tensorOp (i : Fin n) (x : Φ.InducedLeft Q ⊗[R] N) :
    Φ.twistCoord hleib hcomm Q (Φ.tensorOp hleib (Φ.inducedLeft_smul Q) i x) =
      polyShift Q (Finsupp.single i 1) (Φ.twistCoord hleib hcomm Q x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul e s =>
    rw [tensorOp_tmul, map_add]
    change Φ.inducedHom hleib hcomm Q (Φ.op i • e) s +
        Φ.inducedHom hleib hcomm Q e (nabla i s) =
      polyShift Q _ (Φ.inducedHom hleib hcomm Q e s)
    rw [inducedHom_smul, homAct, lift_op]
    exact sub_add_cancel _ _
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The operators of the tensor connection as a representation of the exponents. -/
def tensorMonomial :
    Multiplicative (Fin n →₀ ℕ) →* AddMonoid.End (Φ.InducedLeft Q ⊗[R] N) :=
  monomialHom (D := AddMonoid.End (Φ.InducedLeft Q ⊗[R] N))
    (fun i => Φ.tensorOp hleib (Φ.inducedLeft_smul Q) i) fun i j =>
      AddMonoidHom.ext (Φ.tensorOp_commute hleib hcomm (Φ.inducedLeft_smul Q) i j)

/-- The exponent of one variable gives its operator. -/
theorem tensorMonomial_single (i : Fin n) (x : Φ.InducedLeft Q ⊗[R] N) :
    Φ.tensorMonomial hleib hcomm Q (Multiplicative.ofAdd (Finsupp.single i 1)) x =
      Φ.tensorOp hleib (Φ.inducedLeft_smul Q) i x :=
  DFunLike.congr_fun (monomialHom_single_one (A := AddMonoid.End (Φ.InducedLeft Q ⊗[R] N))
    _ _ i) x

/-- The coefficients of exponent zero. -/
def twistBase : Q ⊗[R] N →+ Φ.InducedLeft Q ⊗[R] N :=
  liftAddHom
    (AddMonoidHom.mk'
      (fun q => (TensorProduct.mk R (Φ.InducedLeft Q) N (Φ.inducedGen q)).toAddMonoidHom)
      fun q q' => AddMonoidHom.ext fun s => by
        change Φ.inducedGen (q + q') ⊗ₜ[R] s = _
        rw [map_add, add_tmul]
        rfl)
    fun r q s => by
      change Φ.inducedGen (r • q) ⊗ₜ[R] s = Φ.inducedGen q ⊗ₜ[R] (r • s)
      rw [inducedGen_smul, smul_tmul]

/-- The summand of an exponent. -/
def twistInj (α : Fin n →₀ ℕ) : Q ⊗[R] N →+ Φ.InducedLeft Q ⊗[R] N :=
  (Φ.tensorMonomial hleib hcomm Q (Multiplicative.ofAdd α)).comp (Φ.twistBase Q)

/-- The polynomial group maps to the tensor product. -/
def ofTwistPoly : TwistPoly R n Q N →+ Φ.InducedLeft Q ⊗[R] N :=
  Finsupp.liftAddHom (Φ.twistInj hleib hcomm Q)

/-- The map from the polynomial group turns the variables into the tensor connection. -/
theorem ofTwistPoly_polyShift (i : Fin n) (t : TwistPoly R n Q N) :
    Φ.ofTwistPoly hleib hcomm Q (polyShift Q (Finsupp.single i 1) t) =
      Φ.tensorOp hleib (Φ.inducedLeft_smul Q) i (Φ.ofTwistPoly hleib hcomm Q t) := by
  induction t using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single α x =>
    change Finsupp.liftAddHom _ (Finsupp.mapDomain _ (Finsupp.single α x)) = _
    rw [Finsupp.mapDomain_single, Finsupp.liftAddHom_apply_single, ofTwistPoly,
      Finsupp.liftAddHom_apply_single]
    change Φ.tensorMonomial hleib hcomm Q _ (Φ.twistBase Q x) =
      Φ.tensorOp hleib _ i (Φ.tensorMonomial hleib hcomm Q _ (Φ.twistBase Q x))
    rw [ofAdd_add, map_mul]
    exact Φ.tensorMonomial_single hleib hcomm Q i _

/-- The polynomial coordinates of a shifted element. -/
theorem twistCoord_tensorMonomial (α : Fin n →₀ ℕ) (x : Φ.InducedLeft Q ⊗[R] N) :
    Φ.twistCoord hleib hcomm Q (Φ.tensorMonomial hleib hcomm Q (Multiplicative.ofAdd α) x) =
      polyShift Q α (Φ.twistCoord hleib hcomm Q x) := by
  have h0 : ∀ t : TwistPoly R n Q N, polyShift Q 0 t = t := fun t => by
    change Finsupp.mapDomain _ t = t
    simp only [zero_add]
    exact Finsupp.mapDomain_id
  induction α using Finsupp.induction_linear generalizing x with
  | zero => rw [ofAdd_zero, map_one, h0]; rfl
  | add f g hf hg =>
    rw [ofAdd_add, map_mul, polyShift_add, ← hg, ← hf]
    rfl
  | single i b =>
    induction b generalizing x with
    | zero => rw [Finsupp.single_zero, ofAdd_zero, map_one, h0]; rfl
    | succ b ih =>
      rw [add_comm b, Finsupp.single_add, ofAdd_add, map_mul, polyShift_add, ← ih x]
      change Φ.twistCoord hleib hcomm Q (Φ.tensorMonomial hleib hcomm Q _ _) = _
      rw [tensorMonomial_single]
      exact Φ.twistCoord_tensorOp hleib hcomm Q i _

/-- The tensor product of an induced module and `N` as a polynomial group on `Q ⊗[R] N`. -/
def inducedTwistEquiv : Φ.InducedLeft Q ⊗[R] N ≃+ TwistPoly R n Q N where
  toFun := Φ.twistCoord hleib hcomm Q
  invFun := Φ.ofTwistPoly hleib hcomm Q
  map_add' := map_add _
  left_inv x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul e s =>
      induction e using Φ.inducedLeft_induction Q generalizing s with
      | gen q =>
        change Φ.ofTwistPoly hleib hcomm Q (Φ.inducedHom hleib hcomm Q _ s) = _
        rw [inducedHom_gen, ofTwistPoly, Finsupp.liftAddHom_apply_single]
        change Φ.tensorMonomial hleib hcomm Q _ (Φ.twistBase Q _) = _
        rw [ofAdd_zero, map_one]
        rfl
      | add e e' he he' => rw [add_tmul, map_add, map_add, he, he']
      | op i e he =>
        have h : (Φ.op i • e) ⊗ₜ[R] s =
            Φ.tensorOp hleib (Φ.inducedLeft_smul Q) i (e ⊗ₜ[R] s) - e ⊗ₜ[R] nabla i s :=
          (eq_sub_of_add_eq rfl)
        rw [h, map_sub, map_sub, twistCoord_tensorOp, ofTwistPoly_polyShift, he, he]
  right_inv t := by
    induction t using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp only [map_add, hf, hg]
    | single α x =>
      rw [ofTwistPoly, Finsupp.liftAddHom_apply_single]
      change Φ.twistCoord hleib hcomm Q
        (Φ.tensorMonomial hleib hcomm Q _ (Φ.twistBase Q x)) = _
      rw [twistCoord_tensorMonomial]
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, Finsupp.single_add, hx, hy]
      | tmul q s =>
        change polyShift Q α (Φ.inducedHom hleib hcomm Q (Φ.inducedGen q) s) = _
        rw [inducedHom_gen]
        change Finsupp.mapDomain _ (Finsupp.single 0 _) = _
        rw [Finsupp.mapDomain_single, add_zero]

/-- The coordinates of a summand. -/
theorem inducedTwistEquiv_twistInj (α : Fin n →₀ ℕ) (x : Q ⊗[R] N) :
    Φ.inducedTwistEquiv hleib hcomm Q (Φ.twistInj hleib hcomm Q α x) = Finsupp.single α x :=
  ((Φ.inducedTwistEquiv hleib hcomm Q).symm_apply_eq.1
    (Finsupp.liftAddHom_apply_single _ _ _)).symm

/-- The operators of the tensor connection become the variables. -/
theorem inducedTwistEquiv_tensorOp (i : Fin n) (x : Φ.InducedLeft Q ⊗[R] N) :
    Φ.inducedTwistEquiv hleib hcomm Q (Φ.tensorOp hleib (Φ.inducedLeft_smul Q) i x) =
      polyShift Q (Finsupp.single i 1) (Φ.inducedTwistEquiv hleib hcomm Q x) :=
  Φ.twistCoord_tensorOp hleib hcomm Q i x

end Induced

end DifferentialFrame

end
