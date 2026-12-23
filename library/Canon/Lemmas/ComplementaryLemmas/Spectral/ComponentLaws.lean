import Canon.AlgebraicTopology.Spectrum.EInfinityRing.RingSpace

/-!
# The laws of path components

An action of an `E∞` operad makes the path components of a space a commutative monoid, because any
two operations with the same number of inputs are joined by a path. So the path components of an
`E∞` ring space form a commutative semiring.

## Main results

* `ComplementaryLemmas.joined_ops`: operations with the same number of inputs are joined by a path.
* `ComplementaryLemmas.pi0Add_assoc`, `ComplementaryLemmas.pi0Mul_assoc`, `ComplementaryLemmas.pi0Mul_pi0Add` and the
  other laws of a commutative semiring.
-/

universe u

open EInfinityRingSpace

namespace ComplementaryLemmas

variable {P : Operad.EInfinityPair.{u}} (A : EInfinityRingSpace P)

section Operad

variable {C : Operad.{u}} (hC : C.IsEInfinity)
include hC

/-- Two operations of an `E∞` operad with the same number of inputs are joined by a path. -/
theorem joined_ops {n : ℕ} (c c' : C.ops n) : Joined c c' := by
  obtain ⟨g, ⟨H⟩, -⟩ := hC.2 n
  exact ⟨(H.evalAt c).symm.trans (H.evalAt c')⟩

variable (θ : C.UnbasedAlgebra A.carrier)

/-- Two operations of an `E∞` operad with the same number of inputs agree on path components. -/
theorem mk_act_eq {n : ℕ} (c c' : C.ops n) (a : Fin n → A.carrier) :
    ZerothHomotopy.mk (θ.act c a) = ZerothHomotopy.mk (θ.act c' a) := by
  obtain ⟨γ⟩ := joined_ops hC c c'
  exact ZerothHomotopy.sound (γ.map (f := fun d => θ.act d a)
    ((θ.continuous_act n).comp (continuous_id.prodMk continuous_const)))

variable (c : C.ops 2)

private theorem pi0Op_comm (x y : ZerothHomotopy A.carrier) :
    A.pi0Op θ c x y = A.pi0Op θ c y x := by
  induction x with | mk a => ?_
  induction y with | mk b => ?_
  have h : θ.act (C.relabel (Equiv.swap 0 1) c) ![a, b] = θ.act c ![b, a] :=
    (θ.act_relabel _ _ _).trans (congrArg (θ.act c) (funext fun i => by fin_cases i <;> rfl))
  exact (mk_act_eq A hC θ c _ ![a, b]).trans (congrArg ZerothHomotopy.mk h)

private theorem pi0Op_unit (x : ZerothHomotopy A.carrier) :
    A.pi0Op θ c x (.mk (θ.act (default : C.ops 0) Fin.elim0)) = x := by
  induction x with | mk a => ?_
  let d : ∀ i, C.ops (![1, 0] i) := Fin.cons (α := fun i => C.ops (![1, 0] i)) C.one
    (Fin.cons (α := fun i : Fin 1 => C.ops (![1, 0] i.succ)) (default : C.ops 0) fun i => i.elim0)
  have e : ∑ i, ![1, 0] i = 1 := Fin.sum_univ_two _
  have h : θ.act (C.relabel (finCongr e) (C.comp ![1, 0] c d)) (fun _ => a) =
      θ.act c ![a, θ.act (default : C.ops 0) Fin.elim0] := by
    rw [θ.act_relabel, Function.comp_def, θ.act_comp]
    congr 1
    funext i
    fin_cases i
    exacts [θ.act_one _, congrArg (θ.act (default : C.ops 0)) (funext fun l => l.elim0)]
  exact (congrArg ZerothHomotopy.mk h.symm).trans ((mk_act_eq A hC θ _ C.one _).trans
    (congrArg ZerothHomotopy.mk (θ.act_one _)))

private theorem pi0Op_assoc (x y z : ZerothHomotopy A.carrier) :
    A.pi0Op θ c (A.pi0Op θ c x y) z = A.pi0Op θ c x (A.pi0Op θ c y z) := by
  induction x with | mk a => ?_
  induction y with | mk b => ?_
  induction z with | mk e => ?_
  let d : ∀ i, C.ops (![2, 1] i) := Fin.cons (α := fun i => C.ops (![2, 1] i)) c
    (Fin.cons (α := fun i : Fin 1 => C.ops (![2, 1] i.succ)) C.one fun i => i.elim0)
  let d' : ∀ i, C.ops (![1, 2] i) := Fin.cons (α := fun i => C.ops (![1, 2] i)) C.one
    (Fin.cons (α := fun i : Fin 1 => C.ops (![1, 2] i.succ)) c fun i => i.elim0)
  have s : ∑ i, ![2, 1] i = 3 := Fin.sum_univ_two _
  have s' : ∑ i, ![1, 2] i = 3 := Fin.sum_univ_two _
  have h : θ.act (C.relabel (finCongr s) (C.comp ![2, 1] c d)) ![a, b, e] =
      θ.act c ![θ.act c ![a, b], e] := by
    rw [θ.act_relabel, θ.act_comp]
    congr 1
    funext i
    fin_cases i
    exacts [congrArg (θ.act c) (funext fun l => by fin_cases l <;> rfl), θ.act_one _]
  have h' : θ.act (C.relabel (finCongr s') (C.comp ![1, 2] c d')) ![a, b, e] =
      θ.act c ![a, θ.act c ![b, e]] := by
    rw [θ.act_relabel, θ.act_comp]
    congr 1
    funext i
    fin_cases i
    exacts [θ.act_one _, congrArg (θ.act c) (funext fun l => by fin_cases l <;> rfl)]
  exact (congrArg ZerothHomotopy.mk h.symm).trans ((mk_act_eq A hC θ _ _ _).trans
    (congrArg ZerothHomotopy.mk h'))

end Operad

private theorem update_one (a v : A.carrier) : Function.update ![a, a] 1 v = ![a, v] :=
  funext fun i => by fin_cases i <;> rfl

private theorem pi0Op_distrib (g : P.mul.ops 2) (c : P.add.ops 2)
    (x y z : ZerothHomotopy A.carrier) :
    A.pi0Op A.mulAct g x (A.pi0Op A.addAct c y z) =
      A.pi0Op A.addAct c (A.pi0Op A.mulAct g x y) (A.pi0Op A.mulAct g x z) := by
  induction x with | mk a => ?_
  induction y with | mk b => ?_
  induction z with | mk e => ?_
  have h := A.act_distrib 1 g c ![a, a] ![b, e]
  simp only [update_one] at h
  refine (congrArg ZerothHomotopy.mk h).trans ((mk_act_eq A P.isEInfinity_add A.addAct _ c _).trans
    (congrArg ZerothHomotopy.mk (congrArg (A.addAct.act c) (funext fun l => ?_))))
  fin_cases l <;> rfl

private theorem pi0Op_zero (g : P.mul.ops 2) (x : ZerothHomotopy A.carrier) :
    A.pi0Op A.mulAct g x A.pi0Zero = A.pi0Zero := by
  induction x with | mk a => ?_
  have h := A.act_distrib 1 g default ![a, a] Fin.elim0
  rw [update_one, Subsingleton.elim (P.distrib 1 g default) default] at h
  exact congrArg ZerothHomotopy.mk
    (h.trans (congrArg (A.addAct.act default) (Subsingleton.elim _ _)))

theorem pi0Add_comm (x y : ZerothHomotopy A.carrier) : A.pi0Add x y = A.pi0Add y x :=
  pi0Op_comm A P.isEInfinity_add A.addAct _ x y

theorem pi0Add_pi0Zero (x : ZerothHomotopy A.carrier) : A.pi0Add x A.pi0Zero = x :=
  pi0Op_unit A P.isEInfinity_add A.addAct _ x

theorem pi0Add_assoc (x y z : ZerothHomotopy A.carrier) :
    A.pi0Add (A.pi0Add x y) z = A.pi0Add x (A.pi0Add y z) :=
  pi0Op_assoc A P.isEInfinity_add A.addAct _ x y z

theorem pi0Mul_comm (x y : ZerothHomotopy A.carrier) : A.pi0Mul x y = A.pi0Mul y x :=
  pi0Op_comm A P.isEInfinity_mul A.mulAct _ x y

theorem pi0Mul_pi0One (x : ZerothHomotopy A.carrier) : A.pi0Mul x A.pi0One = x :=
  pi0Op_unit A P.isEInfinity_mul A.mulAct _ x

theorem pi0Mul_assoc (x y z : ZerothHomotopy A.carrier) :
    A.pi0Mul (A.pi0Mul x y) z = A.pi0Mul x (A.pi0Mul y z) :=
  pi0Op_assoc A P.isEInfinity_mul A.mulAct _ x y z

theorem pi0Mul_pi0Add (x y z : ZerothHomotopy A.carrier) :
    A.pi0Mul x (A.pi0Add y z) = A.pi0Add (A.pi0Mul x y) (A.pi0Mul x z) :=
  pi0Op_distrib A _ _ x y z

theorem pi0Mul_pi0Zero (x : ZerothHomotopy A.carrier) : A.pi0Mul x A.pi0Zero = A.pi0Zero :=
  pi0Op_zero A _ x

end ComplementaryLemmas
