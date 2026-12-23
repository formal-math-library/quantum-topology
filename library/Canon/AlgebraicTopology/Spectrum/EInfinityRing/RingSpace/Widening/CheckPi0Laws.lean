import Canon.AlgebraicTopology.Spectrum.EInfinityRing.RingSpace

universe u

open EInfinityRingSpace

namespace RingSpaceSanity

/-- Two points of `C(n)` of an `E∞` operad are joined by a path (`C(n)` is contractible). -/
theorem eInfinity_ops_joined {C : Operad.{u}} (hC : C.IsEInfinity) (n : ℕ) (c c' : C.ops n) :
    Joined c c' := by
  obtain ⟨g, ⟨H⟩, -⟩ := hC.2 n
  exact ⟨(H.evalAt c).symm.trans (H.evalAt c')⟩

/-- For an `E∞` operad `C` acting on `A`, `pi0Op θ c` does not depend on `c ∈ C(2)`. -/
theorem pi0Op_eq_of_eInfinity {Q : Operad.EInfinityPair.{u}} (A : EInfinityRingSpace Q)
    {C : Operad.{u}} (hC : C.IsEInfinity) (θ : C.UnbasedAlgebra A.carrier) (c c' : C.ops 2) :
    A.pi0Op θ c = A.pi0Op θ c' := by
  funext x y
  induction x with | mk a => ?_
  induction y with | mk b => ?_
  obtain ⟨γ⟩ := eInfinity_ops_joined hC 2 c c'
  exact ZerothHomotopy.sound (γ.map (f := fun d => θ.act d ![a, b])
    ((θ.continuous_act 2).comp (continuous_id.prodMk continuous_const)))

/-- The operation that an `E∞` operad induces on `π₀ A` is commutative. -/
theorem pi0Op_comm_of_eInfinity {Q : Operad.EInfinityPair.{u}} (A : EInfinityRingSpace Q)
    {C : Operad.{u}} (hC : C.IsEInfinity) (θ : C.UnbasedAlgebra A.carrier) (c : C.ops 2)
    (x y : ZerothHomotopy A.carrier) : A.pi0Op θ c x y = A.pi0Op θ c y x := by
  induction x with | mk a => ?_
  induction y with | mk b => ?_
  have h : θ.act c ![b, a] = θ.act (C.relabel (Equiv.swap 0 1) c) ![a, b] := by
    rw [θ.act_relabel]
    congr 1
    funext i
    fin_cases i <;> rfl
  change ZerothHomotopy.mk (θ.act c ![a, b]) = ZerothHomotopy.mk (θ.act c ![b, a])
  rw [h]
  exact congrFun (congrFun (pi0Op_eq_of_eInfinity A hC θ c (C.relabel (Equiv.swap 0 1) c))
    (.mk a)) (.mk b)

/-- The class of `θ₀(∗)` is a right unit for the operation that an `E∞` operad induces on
`π₀ A`. -/
theorem pi0Op_unit_right_of_eInfinity {Q : Operad.EInfinityPair.{u}} (A : EInfinityRingSpace Q)
    {C : Operad.{u}} (hC : C.IsEInfinity) (θ : C.UnbasedAlgebra A.carrier) (c : C.ops 2)
    (x : ZerothHomotopy A.carrier) :
    A.pi0Op θ c x (.mk (θ.act (default : C.ops 0) Fin.elim0)) = x := by
  induction x with | mk a => ?_
  let js : Fin 2 → ℕ := ![1, 0]
  let d : ∀ i, C.ops (js i) :=
    Fin.cons (α := fun i => C.ops (js i)) C.one
      (Fin.cons (α := fun i : Fin 1 => C.ops (js i.succ)) (default : C.ops 0) fun i => i.elim0)
  have hjs : ∑ i, js i = 1 := by rw [Fin.sum_univ_two]; rfl
  let e : Fin (∑ i, js i) ≃ Fin 1 := finCongr hjs
  have h1 : θ.act (C.relabel e (C.comp js c d)) (fun _ => a) =
      θ.act c ![a, θ.act (default : C.ops 0) Fin.elim0] := by
    rw [θ.act_relabel, Function.comp_def, θ.act_comp]
    congr 1
    funext i
    fin_cases i
    · exact θ.act_one _
    · exact congrArg (θ.act (default : C.ops 0)) (funext fun l => l.elim0)
  change ZerothHomotopy.mk (θ.act c ![a, θ.act (default : C.ops 0) Fin.elim0]) =
    ZerothHomotopy.mk a
  rw [← h1]
  obtain ⟨γ⟩ := eInfinity_ops_joined hC 1 (C.relabel e (C.comp js c d)) C.one
  refine ZerothHomotopy.sound ((γ.map (f := fun d => θ.act d fun _ => a)
    ((θ.continuous_act 1).comp (continuous_id.prodMk continuous_const))).trans ?_)
  rw [θ.act_one]

/-- The operation that an `E∞` operad induces on `π₀ A` is associative. -/
theorem pi0Op_assoc_of_eInfinity {Q : Operad.EInfinityPair.{u}} (A : EInfinityRingSpace Q)
    {C : Operad.{u}} (hC : C.IsEInfinity) (θ : C.UnbasedAlgebra A.carrier) (c : C.ops 2)
    (x y z : ZerothHomotopy A.carrier) :
    A.pi0Op θ c (A.pi0Op θ c x y) z = A.pi0Op θ c x (A.pi0Op θ c y z) := by
  induction x with | mk a => ?_
  induction y with | mk b => ?_
  induction z with | mk e => ?_
  let w : Fin 3 → A.carrier := ![a, b, e]
  let js : Fin 2 → ℕ := ![2, 1]
  let d : ∀ i, C.ops (js i) :=
    Fin.cons (α := fun i => C.ops (js i)) c
      (Fin.cons (α := fun i : Fin 1 => C.ops (js i.succ)) C.one fun i => i.elim0)
  have hjs : ∑ i, js i = 3 := by rw [Fin.sum_univ_two]; rfl
  let e1 : Fin (∑ i, js i) ≃ Fin 3 := finCongr hjs
  have h1 : θ.act (C.relabel e1 (C.comp js c d)) w = θ.act c ![θ.act c ![a, b], e] := by
    rw [θ.act_relabel, θ.act_comp]
    congr 1
    funext i
    fin_cases i
    · show θ.act c _ = θ.act c ![a, b]
      congr 1
      funext l
      fin_cases l
      · rfl
      · rfl
    · exact (θ.act_one _).trans rfl
  let js' : Fin 2 → ℕ := ![1, 2]
  let d' : ∀ i, C.ops (js' i) :=
    Fin.cons (α := fun i => C.ops (js' i)) C.one
      (Fin.cons (α := fun i : Fin 1 => C.ops (js' i.succ)) c fun i => i.elim0)
  have hjs' : ∑ i, js' i = 3 := by rw [Fin.sum_univ_two]; rfl
  let e2 : Fin (∑ i, js' i) ≃ Fin 3 := finCongr hjs'
  have h2 : θ.act (C.relabel e2 (C.comp js' c d')) w = θ.act c ![a, θ.act c ![b, e]] := by
    rw [θ.act_relabel, θ.act_comp]
    congr 1
    funext i
    fin_cases i
    · exact (θ.act_one _).trans rfl
    · show θ.act c _ = θ.act c ![b, e]
      congr 1
      funext l
      fin_cases l
      · rfl
      · rfl
  change ZerothHomotopy.mk (θ.act c ![θ.act c ![a, b], e]) =
    ZerothHomotopy.mk (θ.act c ![a, θ.act c ![b, e]])
  rw [← h1, ← h2]
  obtain ⟨γ⟩ := eInfinity_ops_joined hC 3 (C.relabel e1 (C.comp js c d))
    (C.relabel e2 (C.comp js' c d'))
  exact ZerothHomotopy.sound (γ.map (f := fun d => θ.act d w)
    ((θ.continuous_act 3).comp (continuous_id.prodMk continuous_const)))

/-- Multiplication distributes over addition on `π₀ A`, for any chosen `g ∈ G(2)`,
`c ∈ C(2)`: `[a]·([b] + [e]) = [a]·[b] + [a]·[e]`, from the distributive law of `A`. -/
theorem pi0Op_distrib_of_eInfinity {Q : Operad.EInfinityPair.{u}} (A : EInfinityRingSpace Q)
    (g : Q.mul.ops 2) (c : Q.add.ops 2) (x y z : ZerothHomotopy A.carrier) :
    A.pi0Op A.mulAct g x (A.pi0Op A.addAct c y z) =
      A.pi0Op A.addAct c (A.pi0Op A.mulAct g x y) (A.pi0Op A.mulAct g x z) := by
  induction x with | mk a => ?_
  induction y with | mk b => ?_
  induction z with | mk e => ?_
  have hu : ∀ v : A.carrier, Function.update ![a, a] 1 v = ![a, v] := fun v => by
    funext i
    fin_cases i <;> rfl
  have h := A.act_distrib 1 g c ![a, a] ![b, e]
  simp only [hu] at h
  change ZerothHomotopy.mk (A.mulAct.act g ![a, A.addAct.act c ![b, e]]) =
    A.pi0Op A.addAct c (.mk (A.mulAct.act g ![a, b])) (.mk (A.mulAct.act g ![a, e]))
  rw [h, pi0Op_eq_of_eInfinity A Q.isEInfinity_add A.addAct c (Q.distrib 1 g c)]
  refine congrArg ZerothHomotopy.mk (congrArg (A.addAct.act _) (funext fun l => ?_))
  fin_cases l <;> rfl

/-- `[a]·[0] = [0]` on `π₀ A`, for any chosen `g ∈ G(2)`. -/
theorem pi0Op_mul_zero {Q : Operad.EInfinityPair.{u}} (A : EInfinityRingSpace Q)
    (g : Q.mul.ops 2) (x : ZerothHomotopy A.carrier) :
    A.pi0Op A.mulAct g x A.pi0Zero = A.pi0Zero := by
  induction x with | mk a => ?_
  have hu : ∀ v : A.carrier, Function.update ![a, a] 1 v = ![a, v] := fun v => by
    funext i
    fin_cases i <;> rfl
  have h := A.act_distrib 1 g (default : Q.add.ops 0) ![a, a] Fin.elim0
  rw [hu] at h
  change ZerothHomotopy.mk (A.mulAct.act g ![a, A.zero]) = ZerothHomotopy.mk A.zero
  refine congrArg ZerothHomotopy.mk (h.trans ?_)
  rw [Subsingleton.elim (Q.distrib 1 g default) default]
  exact congrArg (A.addAct.act default) (Subsingleton.elim _ _)

/-- Commutativity of the addition of `π₀ A`, `[a] + [b] = [b] + [a]`, for every `E∞` ring space
(as asserted in the source). -/
theorem pi0Add_comm {Q : Operad.EInfinityPair.{u}} (A : EInfinityRingSpace Q)
    (x y : ZerothHomotopy A.carrier) : A.pi0Add x y = A.pi0Add y x :=
  pi0Op_comm_of_eInfinity A Q.isEInfinity_add A.addAct _ x y

/-- Right unit of the addition of `π₀ A`, `x + [0] = x`, for every `E∞` ring space. -/
theorem pi0Add_pi0Zero {Q : Operad.EInfinityPair.{u}} (A : EInfinityRingSpace Q)
    (x : ZerothHomotopy A.carrier) : A.pi0Add x A.pi0Zero = x :=
  pi0Op_unit_right_of_eInfinity A Q.isEInfinity_add A.addAct _ x

/-- Commutativity of the multiplication of `π₀ A`, `[a]·[b] = [b]·[a]`, for every `E∞` ring
space. -/
theorem pi0Mul_comm {Q : Operad.EInfinityPair.{u}} (A : EInfinityRingSpace Q)
    (x y : ZerothHomotopy A.carrier) : A.pi0Mul x y = A.pi0Mul y x :=
  pi0Op_comm_of_eInfinity A Q.isEInfinity_mul A.mulAct _ x y

/-- Right unit of the multiplication of `π₀ A`, `x · [1] = x`, for every `E∞` ring space. -/
theorem pi0Mul_pi0One {Q : Operad.EInfinityPair.{u}} (A : EInfinityRingSpace Q)
    (x : ZerothHomotopy A.carrier) : A.pi0Mul x A.pi0One = x :=
  pi0Op_unit_right_of_eInfinity A Q.isEInfinity_mul A.mulAct _ x

/-- Associativity of the addition of `π₀ A`, `(x + y) + z = x + (y + z)`, for every `E∞` ring
space. -/
theorem pi0Add_assoc {Q : Operad.EInfinityPair.{u}} (A : EInfinityRingSpace Q)
    (x y z : ZerothHomotopy A.carrier) :
    A.pi0Add (A.pi0Add x y) z = A.pi0Add x (A.pi0Add y z) :=
  pi0Op_assoc_of_eInfinity A Q.isEInfinity_add A.addAct _ x y z

/-- Associativity of the multiplication of `π₀ A`, `(x·y)·z = x·(y·z)`, for every `E∞` ring
space. -/
theorem pi0Mul_assoc {Q : Operad.EInfinityPair.{u}} (A : EInfinityRingSpace Q)
    (x y z : ZerothHomotopy A.carrier) :
    A.pi0Mul (A.pi0Mul x y) z = A.pi0Mul x (A.pi0Mul y z) :=
  pi0Op_assoc_of_eInfinity A Q.isEInfinity_mul A.mulAct _ x y z

/-- Distributivity on `π₀ A`, `x·(y + z) = x·y + x·z`, for every `E∞` ring space. -/
theorem pi0Mul_pi0Add {Q : Operad.EInfinityPair.{u}} (A : EInfinityRingSpace Q)
    (x y z : ZerothHomotopy A.carrier) :
    A.pi0Mul x (A.pi0Add y z) = A.pi0Add (A.pi0Mul x y) (A.pi0Mul x z) :=
  pi0Op_distrib_of_eInfinity A _ _ x y z

/-- Multiplication by zero on `π₀ A`, `x·[0] = [0]`, for every `E∞` ring space. -/
theorem pi0Mul_pi0Zero {Q : Operad.EInfinityPair.{u}} (A : EInfinityRingSpace Q)
    (x : ZerothHomotopy A.carrier) : A.pi0Mul x A.pi0Zero = A.pi0Zero :=
  pi0Op_mul_zero A _ x

end RingSpaceSanity
