import Canon.AlgebraicGeometry.Spectral.ZariskiSpectrum
import Canon.Lemmas.HomotopyGroup.BoxLoop

/-!
# The homotopy groups of a ring space are modules

Let `A` be an `E∞` ring space and let the ring `R` be its `π₀`. The homotopy groups `πₙ(A, 0)` with
`n ≥ 1` are modules over `R`: the class of `a` acts on the class of a loop `p` by the class of the
loop of the products `a · p(t)`. By the argument of Eckmann and Hilton the class of the pointwise
sum of two loops at zero is the product of their classes, so the groups are abelian, for `n = 1`
too, and the action is additive in `a`.

## Main results

* `ComplementaryLemmas.Spectral.homotopyClass_add`: pointwise sums of loops represent the products of their
  classes.
* `ComplementaryLemmas.Spectral.homotopyModule R n`: the module `πₙ₊₁(A, 0)` over `R`.
-/

universe u

open scoped unitInterval Topology Topology.Homotopy

namespace ComplementaryLemmas.Spectral

/-! ### Operations on generalized loops -/

section Loops

open GenLoop

variable {N X : Type*} [TopologicalSpace X] {x : X}

/-- A family of maps of the cube that is constant on the boundary joins loops of the same class. -/
theorem homotopyClass_eq_of_family {p q : Ω^ N X x} (F : C(I × (N → I), X))
    (h₀ : ∀ t, F (0, t) = p t) (h₁ : ∀ t, F (1, t) = q t)
    (hb : ∀ s, ∀ t ∈ Cube.boundary N, F (s, t) = x) : homotopyClass p = homotopyClass q :=
  Homotopic.homotopyClass_eq
    ⟨{ toContinuousMap := F, map_zero_left := h₀, map_one_left := h₁,
       prop' := fun s t ht => (hb s t ht).trans (p.2 t ht).symm }⟩

/-- The loop of the values of a binary operation on two loops. -/
def mapLoop₂ (m : C(X × X, X)) (hm : m (x, x) = x) (p q : Ω^ N X x) : Ω^ N X x :=
  ⟨m.comp (p.1.prodMk q.1), fun t ht =>
    (congrArg₂ (fun a b => m (a, b)) (p.2 t ht) (q.2 t ht)).trans hm⟩

/-- The class of the values of a binary operation depends only on the classes of the loops. -/
theorem homotopyClass_mapLoop₂_congr (m : C(X × X, X)) (hm : m (x, x) = x) {p p' q q' : Ω^ N X x}
    (hp : homotopyClass p = homotopyClass p') (hq : homotopyClass q = homotopyClass q') :
    homotopyClass (mapLoop₂ m hm p q) = homotopyClass (mapLoop₂ m hm p' q') := by
  obtain ⟨F⟩ := homotopyClass_eq_iff.1 hp
  obtain ⟨G⟩ := homotopyClass_eq_iff.1 hq
  refine homotopyClass_eq_of_family (m.comp (F.toContinuousMap.prodMk G.toContinuousMap))
    (fun t => ?_) (fun t => ?_) fun s t ht => ?_
  · exact congrArg₂ (fun a b => m (a, b)) (F.apply_zero t) (G.apply_zero t)
  · exact congrArg₂ (fun a b => m (a, b)) (F.apply_one t) (G.apply_one t)
  · refine (congrArg₂ (fun a b => m (a, b)) (F.eq_fst s ht) (G.eq_fst s ht)).trans ?_
    exact (congrArg₂ (fun a b => m (a, b)) (p.2 t ht) (q.2 t ht)).trans hm

variable [DecidableEq N]

/-- The values of a binary operation on two concatenations form a concatenation. -/
theorem mapLoop₂_transAt (m : C(X × X, X)) (hm : m (x, x) = x) (i : N) (p p' q q' : Ω^ N X x) :
    mapLoop₂ m hm (transAt i p p') (transAt i q q') =
      transAt i (mapLoop₂ m hm p q) (mapLoop₂ m hm p' q') := by
  refine GenLoop.ext _ _ fun t => ?_
  change m (transAt i p p' t, transAt i q q' t) = _
  simp only [transAt, coe_copy]
  split_ifs <;> rfl

/-- The argument of Eckmann and Hilton: if the constant loop is a unit up to homotopy for a binary
operation on the space, then the operation induces the multiplication of the homotopy groups, and
this is commutative. -/
theorem homotopyClass_mapLoop₂ [Nonempty N] (m : C(X × X, X)) (hm : m (x, x) = x)
    (hr : ∀ p : Ω^ N X x, homotopyClass (mapLoop₂ m hm p const) = homotopyClass p)
    (hl : ∀ p : Ω^ N X x, homotopyClass (mapLoop₂ m hm const p) = homotopyClass p)
    (p q : Ω^ N X x) :
    homotopyClass (mapLoop₂ m hm p q) = homotopyClass p * homotopyClass q ∧
      homotopyClass (mapLoop₂ m hm p q) = homotopyClass q * homotopyClass p := by
  obtain ⟨i⟩ := (inferInstance : Nonempty N)
  constructor
  · rw [homotopyClass_mapLoop₂_congr m hm (p := p) (p' := transAt i const p) (q := q)
      (q' := transAt i q const), mapLoop₂_transAt, homotopyClass_transAt, hr, hl]
    · rw [homotopyClass_transAt, homotopyClass_const, mul_one]
    · rw [homotopyClass_transAt, homotopyClass_const, one_mul]
  · rw [homotopyClass_mapLoop₂_congr m hm (p := p) (p' := transAt i p const) (q := q)
      (q' := transAt i const q), mapLoop₂_transAt, homotopyClass_transAt, hr, hl]
    · rw [homotopyClass_transAt, homotopyClass_const, one_mul]
    · rw [homotopyClass_transAt, homotopyClass_const, mul_one]

end Loops

/-- A pair of continuous functions is continuous. -/
theorem continuous_vecPair {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X] {f g : Y → X}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun y => ![f y, g y] :=
  hf.matrixVecCons (hg.matrixVecCons continuous_const)

/-! ### Operations of an operad on its algebras -/

section Operad

variable {C : Operad.{u}} {X : Type*} [TopologicalSpace X] (θ : C.UnbasedAlgebra X)

/-- Any two operations of an `E∞` operad with the same number of arguments are joined by a path. -/
theorem joined_ops (hC : C.IsEInfinity) {k : ℕ} (c c' : C.ops k) : Joined c c' := by
  obtain ⟨_, ⟨H⟩, -⟩ := hC.2 k
  exact ⟨(H.evalAt c).symm.trans (H.evalAt c')⟩

/-- An operation sends the base points to the base point. -/
theorem act_base {k : ℕ} (c : C.ops k) : θ.act c (fun _ => θ.base) = θ.base := by
  let e : Fin (∑ _i : Fin k, 0) ≃ Fin 0 := finCongr (by simp)
  have h := θ.act_relabel e (C.comp (fun _ : Fin k => 0) c fun _ => default) Fin.elim0
  rw [θ.act_comp, Subsingleton.elim (C.relabel _ _) default, θ.act_zero] at h
  refine Eq.trans (congrArg (θ.act c) (funext fun i => ?_)) h.symm
  exact θ.act_zero.symm.trans (congrArg (θ.act default) (Subsingleton.elim _ _))

/-- A binary operation with the base point as second argument is a unary operation. -/
theorem exists_act_base_right (c : C.ops 2) :
    ∃ d : C.ops 1, ∀ x, θ.act c ![x, θ.base] = θ.act d fun _ => x := by
  let js : Fin 2 → ℕ := ![1, 0]
  let d : ∀ i, C.ops (js i) :=
    Fin.cons (α := fun i => C.ops (js i)) C.one
      (Fin.cons (α := fun i : Fin 1 => C.ops (js i.succ)) (default : C.ops 0) fun i => i.elim0)
  let e : Fin (∑ i, js i) ≃ Fin 1 := finCongr (by rw [Fin.sum_univ_two]; rfl)
  refine ⟨C.relabel e (C.comp js c d), fun x => ?_⟩
  rw [θ.act_relabel, Function.comp_def, θ.act_comp]
  refine congrArg (θ.act c) (funext fun i => Eq.symm ?_)
  fin_cases i
  · exact θ.act_one _
  · exact (congrArg (θ.act (default : C.ops 0)) (funext fun l => l.elim0)).trans θ.act_zero

/-- A binary operation with the base point as first argument is a unary operation. -/
theorem exists_act_base_left (c : C.ops 2) :
    ∃ d : C.ops 1, ∀ x, θ.act c ![θ.base, x] = θ.act d fun _ => x := by
  obtain ⟨d, hd⟩ := exists_act_base_right θ (C.relabel (Equiv.swap 0 1) c)
  refine ⟨d, fun x => Eq.trans ?_ (hd x)⟩
  rw [θ.act_relabel]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- A composite of two binary operations, bracketed to the left, is a ternary operation. -/
theorem exists_act_left (c c' : C.ops 2) :
    ∃ e : C.ops 3, ∀ x y z, θ.act c ![θ.act c' ![x, y], z] = θ.act e ![x, y, z] := by
  let js : Fin 2 → ℕ := ![2, 1]
  let d : ∀ i, C.ops (js i) :=
    Fin.cons (α := fun i => C.ops (js i)) c'
      (Fin.cons (α := fun i : Fin 1 => C.ops (js i.succ)) C.one fun i => i.elim0)
  let e : Fin (∑ i, js i) ≃ Fin 3 := finCongr (by rw [Fin.sum_univ_two]; rfl)
  refine ⟨C.relabel e (C.comp js c d), fun x y z => ?_⟩
  rw [θ.act_relabel, θ.act_comp]
  refine congrArg (θ.act c) (funext fun i => Eq.symm ?_)
  fin_cases i
  · refine congrArg (θ.act c') (funext fun l => ?_)
    fin_cases l <;> rfl
  · exact (θ.act_one _).trans rfl

/-- A composite of two binary operations, bracketed to the right, is a ternary operation. -/
theorem exists_act_right (c c' : C.ops 2) :
    ∃ e : C.ops 3, ∀ x y z, θ.act c ![x, θ.act c' ![y, z]] = θ.act e ![x, y, z] := by
  let js : Fin 2 → ℕ := ![1, 2]
  let d : ∀ i, C.ops (js i) :=
    Fin.cons (α := fun i => C.ops (js i)) C.one
      (Fin.cons (α := fun i : Fin 1 => C.ops (js i.succ)) c' fun i => i.elim0)
  let e : Fin (∑ i, js i) ≃ Fin 3 := finCongr (by rw [Fin.sum_univ_two]; rfl)
  refine ⟨C.relabel e (C.comp js c d), fun x y z => ?_⟩
  rw [θ.act_relabel, θ.act_comp]
  refine congrArg (θ.act c) (funext fun i => Eq.symm ?_)
  fin_cases i
  · exact (θ.act_one _).trans rfl
  · refine congrArg (θ.act c') (funext fun l => ?_)
    fin_cases l <;> rfl

end Operad

/-! ### The homotopy groups of a ring space -/

section RingSpace

open GenLoop

variable {P : Operad.EInfinityPair.{u}} (A : EInfinityRingSpace P)

/-- A product with a factor zero is zero. -/
theorem mulAct_eq_zero {k : ℕ} (g : P.mul.ops k) (x : Fin k → A.carrier) (i : Fin k)
    (hx : x i = A.zero) : A.mulAct.act g x = A.zero := by
  have h := A.act_distrib i g (default : P.add.ops 0) x Fin.elim0
  rw [show A.addAct.act default Fin.elim0 = A.zero from rfl, ← hx, Function.update_eq_self] at h
  rw [h, Subsingleton.elim (P.distrib i g default) default]
  exact congrArg (A.addAct.act default) (Subsingleton.elim _ _)

/-- A sum of zeros is zero. -/
theorem addAct_zero {k : ℕ} (c : P.add.ops k) : A.addAct.act c (fun _ => A.zero) = A.zero := by
  rw [show A.zero = A.addAct.base from A.addAct.act_zero]
  exact act_base A.addAct c

/-- The class of the unit is a right unit of `π₀`. -/
theorem pi0Mul_pi0One (x : ZerothHomotopy A.carrier) : A.pi0Mul x A.pi0One = x := by
  induction x with | mk a => ?_
  obtain ⟨d, hd⟩ := exists_act_base_right A.mulAct
    (Classical.choice ((P.isEInfinity_mul.2 2).elim fun g _ => ⟨g PUnit.unit⟩))
  obtain ⟨γ⟩ := joined_ops P.isEInfinity_mul d P.mul.one
  have h := γ.map (f := fun c => A.mulAct.act c fun _ => a)
    ((A.mulAct.continuous_act 1).comp (continuous_id.prodMk continuous_const))
  rw [← hd, A.mulAct.act_one, ← A.mulAct.act_zero] at h
  exact ZerothHomotopy.sound h

section Scalars

variable {N : Type*}

/-- The product of an element of a ring space and a loop at zero. -/
def scaleLoop (g : P.mul.ops 2) (a : A.carrier) (p : Ω^ N A.carrier A.zero) :
    Ω^ N A.carrier A.zero :=
  ⟨⟨fun t => A.mulAct.act g ![a, p t], (A.mulAct.continuous_act 2).comp
      (continuous_const.prodMk (continuous_vecPair continuous_const p.1.continuous))⟩,
    fun t ht => mulAct_eq_zero A g _ 1 (p.2 t ht)⟩

/-- The class of the product depends on the path component of the element and the class of the loop,
not on the operation. -/
theorem homotopyClass_scaleLoop_congr (g g' : P.mul.ops 2) {a a' : A.carrier} (ha : Joined a a')
    {p p' : Ω^ N A.carrier A.zero} (hp : homotopyClass p = homotopyClass p') :
    homotopyClass (scaleLoop A g a p) = homotopyClass (scaleLoop A g' a' p') := by
  obtain ⟨γ⟩ := joined_ops P.isEInfinity_mul g g'
  obtain ⟨α⟩ := ha
  obtain ⟨F⟩ := homotopyClass_eq_iff.1 hp
  refine homotopyClass_eq_of_family ⟨fun x => A.mulAct.act (γ x.1) ![α x.1, F x],
    (A.mulAct.continuous_act 2).comp ((γ.continuous.comp continuous_fst).prodMk
      (continuous_vecPair (α.continuous.comp continuous_fst) F.continuous))⟩
    (fun t => ?_) (fun t => ?_) fun s t ht => ?_
  · change A.mulAct.act (γ 0) ![α 0, F (0, t)] = A.mulAct.act g ![a, p t]
    rw [γ.source, α.source, F.apply_zero]
    rfl
  · change A.mulAct.act (γ 1) ![α 1, F (1, t)] = A.mulAct.act g' ![a', p' t]
    rw [γ.target, α.target, F.apply_one]
    rfl
  · exact mulAct_eq_zero A _ _ 1 ((F.eq_fst s ht).trans (p.2 t ht))

/-- The product of an element of `π₀` and an element of a homotopy group. -/
noncomputable def piSMul (x : ZerothHomotopy A.carrier) (y : HomotopyGroup N A.carrier A.zero) :
    HomotopyGroup N A.carrier A.zero :=
  let g : P.mul.ops 2 := Classical.choice ((P.isEInfinity_mul.2 2).elim fun g _ => ⟨g PUnit.unit⟩)
  Quotient.map₂ (sa := pathSetoid A.carrier) (scaleLoop A g)
    (fun _ _ ha _ _ hp => homotopyClass_eq_iff.1
      (homotopyClass_scaleLoop_congr A g g ha (homotopyClass_eq_iff.2 hp))) x y

/-- The product of the classes of an element and a loop is the class of their product, for every
operation. -/
theorem piSMul_mk (g : P.mul.ops 2) (a : A.carrier) (p : Ω^ N A.carrier A.zero) :
    piSMul A (.mk a) (homotopyClass p) = homotopyClass (scaleLoop A g a p) :=
  homotopyClass_scaleLoop_congr A _ g (.refl a) rfl

/-- The unit of `π₀` acts as the identity. -/
theorem pi0One_piSMul (z : HomotopyGroup N A.carrier A.zero) : piSMul A A.pi0One z = z := by
  obtain ⟨g⟩ : Nonempty (P.mul.ops 2) := (P.isEInfinity_mul.2 2).elim fun g _ => ⟨g PUnit.unit⟩
  induction z using Quotient.inductionOn with | h p => ?_
  refine (piSMul_mk A g A.one p).trans ?_
  obtain ⟨d, hd⟩ := exists_act_base_left A.mulAct g
  have h1 : A.one = A.mulAct.base := A.mulAct.act_zero
  obtain ⟨γ⟩ := joined_ops P.isEInfinity_mul d P.mul.one
  refine homotopyClass_eq_of_family
    ⟨fun x => A.mulAct.act (γ x.1) fun _ => p x.2, (A.mulAct.continuous_act 1).comp
      ((γ.continuous.comp continuous_fst).prodMk
        (continuous_pi fun _ => p.1.continuous.comp continuous_snd))⟩
    (fun t => ?_) (fun t => ?_) fun s t ht => ?_
  · refine (congrArg (fun d => A.mulAct.act d fun _ => p t) γ.source).trans ?_
    rw [← hd, ← h1]
    rfl
  · exact (congrArg (fun d => A.mulAct.act d fun _ => p t) γ.target).trans (A.mulAct.act_one _)
  · exact mulAct_eq_zero A _ _ 0 (p.2 t ht)

/-- The action of `π₀` is associative. -/
theorem piSMul_pi0Mul (x y : ZerothHomotopy A.carrier) (z : HomotopyGroup N A.carrier A.zero) :
    piSMul A (A.pi0Mul x y) z = piSMul A x (piSMul A y z) := by
  let g : P.mul.ops 2 := Classical.choice ((P.isEInfinity_mul.2 2).elim fun g _ => ⟨g PUnit.unit⟩)
  induction x with | mk a => ?_
  induction y with | mk b => ?_
  induction z using Quotient.inductionOn with | h p => ?_
  change homotopyClass (scaleLoop A g (A.mulAct.act g ![a, b]) p) =
    homotopyClass (scaleLoop A g a (scaleLoop A g b p))
  obtain ⟨e, he⟩ := exists_act_left A.mulAct g g
  obtain ⟨e', he'⟩ := exists_act_right A.mulAct g g
  obtain ⟨γ⟩ := joined_ops P.isEInfinity_mul e e'
  refine homotopyClass_eq_of_family
    ⟨fun x => A.mulAct.act (γ x.1) ![a, b, p x.2], (A.mulAct.continuous_act 3).comp
      ((γ.continuous.comp continuous_fst).prodMk (continuous_const.matrixVecCons
        (continuous_vecPair continuous_const (p.1.continuous.comp continuous_snd))))⟩
    (fun t => ?_) (fun t => ?_) fun s t ht => ?_
  · refine (congrArg (fun d => A.mulAct.act d ![a, b, p t]) γ.source).trans ?_
    exact (he a b (p t)).symm
  · refine (congrArg (fun d => A.mulAct.act d ![a, b, p t]) γ.target).trans ?_
    exact (he' a b (p t)).symm
  · exact mulAct_eq_zero A _ _ 2 (p.2 t ht)

end Scalars

variable {N : Type*} [DecidableEq N] [Nonempty N]

/-- The pointwise sum of two loops at zero represents the product of their classes, in either
order. -/
theorem homotopyClass_add (c : P.add.ops 2) (p q r : Ω^ N A.carrier A.zero)
    (hr : ∀ t, r t = A.addAct.act c ![p t, q t]) :
    homotopyClass r = homotopyClass p * homotopyClass q ∧
      homotopyClass r = homotopyClass q * homotopyClass p := by
  have hz : A.zero = A.addAct.base := A.addAct.act_zero
  let m : C(A.carrier × A.carrier, A.carrier) :=
    ⟨fun x => A.addAct.act c ![x.1, x.2], (A.addAct.continuous_act 2).comp
      (continuous_const.prodMk (continuous_vecPair continuous_fst continuous_snd))⟩
  have hm : m (A.zero, A.zero) = A.zero := by
    refine (congrArg (A.addAct.act c) (funext fun i => ?_)).trans (addAct_zero A c)
    fin_cases i <;> rfl
  have key : ∀ (d : P.add.ops 1) (p p' : Ω^ N A.carrier A.zero),
      (∀ t, p' t = A.addAct.act d fun _ => p t) → homotopyClass p' = homotopyClass p := by
    intro d p p' h
    obtain ⟨γ⟩ := joined_ops P.isEInfinity_add d P.add.one
    refine homotopyClass_eq_of_family
      ⟨fun x => A.addAct.act (γ x.1) fun _ => p x.2, (A.addAct.continuous_act 1).comp
        ((γ.continuous.comp continuous_fst).prodMk
          (continuous_pi fun _ => p.1.continuous.comp continuous_snd))⟩
      (fun t => ?_) (fun t => ?_) fun s t ht => ?_
    · exact (congrArg (fun d => A.addAct.act d fun _ => p t) γ.source).trans (h t).symm
    · exact (congrArg (fun d => A.addAct.act d fun _ => p t) γ.target).trans (A.addAct.act_one _)
    · exact (congrArg (A.addAct.act (γ s)) (funext fun _ => p.2 t ht)).trans (addAct_zero A _)
  have hp := homotopyClass_mapLoop₂ (N := N) m hm
    (fun p => by
      obtain ⟨d, hd⟩ := exists_act_base_right A.addAct c
      refine key d p _ fun t => ?_
      rw [← hd, ← hz]
      rfl)
    (fun p => by
      obtain ⟨d, hd⟩ := exists_act_base_left A.addAct c
      refine key d p _ fun t => ?_
      rw [← hd, ← hz]
      rfl) p q
  obtain rfl : r = mapLoop₂ m hm p q := GenLoop.ext _ _ hr
  exact hp

/-- The homotopy groups of a ring space are commutative. -/
theorem mul_comm_homotopyGroup (a b : HomotopyGroup N A.carrier A.zero) : a * b = b * a := by
  induction a using Quotient.inductionOn with | h p => ?_
  induction b using Quotient.inductionOn with | h q => ?_
  obtain ⟨c⟩ : Nonempty (P.add.ops 2) := (P.isEInfinity_add.2 2).elim fun g _ => ⟨g PUnit.unit⟩
  have hm : A.addAct.act c ![A.zero, A.zero] = A.zero := by
    refine (congrArg (A.addAct.act c) (funext fun i => ?_)).trans (addAct_zero A c)
    fin_cases i <;> rfl
  let r : Ω^ N A.carrier A.zero :=
    ⟨⟨fun t => A.addAct.act c ![p t, q t], (A.addAct.continuous_act 2).comp
        (continuous_const.prodMk (continuous_vecPair p.1.continuous q.1.continuous))⟩,
      fun t ht => (congrArg₂ (fun a b => A.addAct.act c ![a, b]) (p.2 t ht) (q.2 t ht)).trans hm⟩
  have h := homotopyClass_add A c p q r fun _ => rfl
  exact h.1.symm.trans h.2

/-- An element of `π₀` acts on a homotopy group by a homomorphism. -/
theorem piSMul_mul (x : ZerothHomotopy A.carrier) (y z : HomotopyGroup N A.carrier A.zero) :
    piSMul A x (y * z) = piSMul A x y * piSMul A x z := by
  obtain ⟨g⟩ : Nonempty (P.mul.ops 2) := (P.isEInfinity_mul.2 2).elim fun g _ => ⟨g PUnit.unit⟩
  obtain ⟨i⟩ := (inferInstance : Nonempty N)
  induction x with | mk a => ?_
  induction y using Quotient.inductionOn with | h p => ?_
  induction z using Quotient.inductionOn with | h q => ?_
  change piSMul A (.mk a) (homotopyClass p * homotopyClass q) =
    piSMul A (.mk a) (homotopyClass p) * piSMul A (.mk a) (homotopyClass q)
  have h : scaleLoop A g a (transAt i q p) =
      transAt i (scaleLoop A g a q) (scaleLoop A g a p) := by
    refine GenLoop.ext _ _ fun t => ?_
    change A.mulAct.act g ![a, transAt i q p t] = _
    simp only [transAt, coe_copy]
    split_ifs <;> rfl
  rw [← homotopyClass_transAt i, piSMul_mk A g, piSMul_mk A g, piSMul_mk A g, h,
    homotopyClass_transAt]

/-- A sum in `π₀` acts on a homotopy group by the sum of the actions. -/
theorem piSMul_pi0Add (x y : ZerothHomotopy A.carrier) (z : HomotopyGroup N A.carrier A.zero) :
    piSMul A (A.pi0Add x y) z = piSMul A x z * piSMul A y z := by
  obtain ⟨g⟩ : Nonempty (P.mul.ops 2) := (P.isEInfinity_mul.2 2).elim fun g _ => ⟨g PUnit.unit⟩
  let c : P.add.ops 2 := Classical.choice ((P.isEInfinity_add.2 2).elim fun g _ => ⟨g PUnit.unit⟩)
  induction x with | mk a => ?_
  induction y with | mk b => ?_
  induction z using Quotient.inductionOn with | h p => ?_
  change piSMul A (.mk (A.addAct.act c ![a, b])) (homotopyClass p) =
    piSMul A (.mk a) (homotopyClass p) * piSMul A (.mk b) (homotopyClass p)
  rw [piSMul_mk A g, piSMul_mk A g, piSMul_mk A g]
  refine (homotopyClass_add A (P.distrib 0 g c) _ _ _ fun t => ?_).1
  have hu : ∀ v : A.carrier, Function.update ![a, p t] 0 v = ![v, p t] := fun v => by
    funext i
    fin_cases i <;> rfl
  have h := A.act_distrib 0 g c ![a, p t] ![a, b]
  simp only [hu] at h
  refine h.trans (congrArg (A.addAct.act _) (funext fun l => ?_))
  fin_cases l <;> rfl

/-! ### The module -/

variable (N) in
/-- The homotopy groups of a ring space are abelian groups. -/
noncomputable abbrev piAddCommGroup :
    AddCommGroup (Additive (HomotopyGroup N A.carrier A.zero)) :=
  letI : CommGroup (HomotopyGroup N A.carrier A.zero) :=
    { HomotopyGroup.group N with mul_comm := mul_comm_homotopyGroup A }
  Additive.addCommGroup

variable {A} (R : A.Pi0Ring)

omit [DecidableEq N] [Nonempty N] in
/-- The unit of the ring `π₀` is the class of the unit. -/
theorem pi0Ring_equiv_one : R.equiv 1 = A.pi0One := by
  have h := pi0Mul_pi0One A (R.equiv 1)
  obtain ⟨e, he⟩ := R.equiv.surjective A.pi0One
  rw [← he, ← R.map_mul, one_mul] at h
  rw [← he, h]

variable (N) in
/-- The homotopy groups of a ring space are modules over the ring `π₀`. -/
noncomputable abbrev piModule :
    letI := piAddCommGroup A N
    Module R.ring (Additive (HomotopyGroup N A.carrier A.zero)) :=
  letI := piAddCommGroup A N
  have smul_add : ∀ (r : R.ring) (x y : Additive (HomotopyGroup N A.carrier A.zero)),
      Additive.ofMul (piSMul A (R.equiv r) (x + y).toMul) =
        Additive.ofMul (piSMul A (R.equiv r) x.toMul) +
          Additive.ofMul (piSMul A (R.equiv r) y.toMul) :=
    fun r x y => piSMul_mul A (R.equiv r) x.toMul y.toMul
  have add_smul : ∀ (r s : R.ring) (x : Additive (HomotopyGroup N A.carrier A.zero)),
      Additive.ofMul (piSMul A (R.equiv (r + s)) x.toMul) =
        Additive.ofMul (piSMul A (R.equiv r) x.toMul) +
          Additive.ofMul (piSMul A (R.equiv s) x.toMul) := fun r s x => by
    rw [R.map_add]
    exact piSMul_pi0Add A _ _ _
  { smul := fun r x => Additive.ofMul (piSMul A (R.equiv r) x.toMul)
    one_smul := fun x => by
      change Additive.ofMul (piSMul A (R.equiv 1) x.toMul) = x
      rw [pi0Ring_equiv_one]
      exact pi0One_piSMul A _
    mul_smul := fun r s x => by
      change Additive.ofMul (piSMul A (R.equiv (r * s)) x.toMul) = _
      rw [R.map_mul]
      exact piSMul_pi0Mul A _ _ _
    smul_zero := fun r => by
      have h := smul_add r 0 0
      rw [add_zero] at h
      exact left_eq_add.1 h
    smul_add := smul_add
    add_smul := add_smul
    zero_smul := fun x => by
      have h := add_smul 0 0 x
      rw [add_zero] at h
      exact left_eq_add.1 h }

/-- The homotopy groups `πₙ₊₁` of a ring space, as modules over a ring `π₀`. -/
noncomputable def homotopyModule (n : ℕ) : A.HomotopyModule R n :=
  letI := piAddCommGroup A (Fin (n + 1))
  letI := piModule (Fin (n + 1)) R
  { mod := ModuleCat.of R.ring (Additive (HomotopyGroup (Fin (n + 1)) A.carrier A.zero))
    equiv := Additive.toMul
    map_add := fun _ _ => rfl
    map_smul := fun a c γ γ' h => by
      have hγ : γ' = scaleLoop A c a γ := GenLoop.ext _ _ h
      subst hγ
      change piSMul A (R.equiv (R.equiv.symm (.mk a))) (homotopyClass γ) = _
      rw [Equiv.apply_symm_apply]
      exact piSMul_mk A c a γ }

end RingSpace

end ComplementaryLemmas.Spectral
