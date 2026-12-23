import Canon.AlgebraicTopology.Spectrum.EInfinityRing.RingSpace
import Canon.AlgebraicTopology.HigherStack.Basic.Sanity

universe u

open scoped BigOperators Topology Topology.Homotopy
open unitInterval EInfinityRingSpace

namespace RingSpaceSanity

/-- A commutative topological semiring regarded as an `E∞` ring space over any operad
pair, `θ(c; y) = ∑ yᵢ`, `ξ(g; x) = ∏ xᵢ`. -/
def ofTopSemiringAux (P : Operad.EInfinityPair.{u}) (R : Type u) [CommSemiring R]
    [TopologicalSpace R] [ContinuousAdd R] [ContinuousMul R] : EInfinityRingSpace P where
  carrier := R
  addAct :=
    { base := 0
      toAlgebra :=
        { act := fun _ y => ∑ i, y i
          continuous_act := fun _ =>
            continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_snd
          act_zero := Fin.sum_univ_zero _
          act_one := fun y => Fin.sum_univ_one y
          act_comp := fun _ _ _ y =>
            (Equiv.sum_comp finSigmaFinEquiv y).symm.trans (Fintype.sum_sigma _)
          act_relabel := fun e _ y => (Equiv.sum_comp e y).symm } }
  mulAct :=
    { base := 1
      toAlgebra :=
        { act := fun _ x => ∏ i, x i
          continuous_act := fun _ =>
            continuous_finsetProd _ fun i _ => (continuous_apply i).comp continuous_snd
          act_zero := Fin.prod_univ_zero _
          act_one := fun x => Fin.prod_univ_one x
          act_comp := fun _ _ _ x =>
            (Equiv.prod_comp finSigmaFinEquiv x).symm.trans (Fintype.prod_sigma _)
          act_relabel := fun e _ x => (Equiv.prod_comp e x).symm } }
  act_distrib := fun i _ _ x y => by
    show ∏ l, Function.update x i (∑ m, y m) l = ∑ m, ∏ l, Function.update x i (y m) l
    simp only [Finset.prod_update_of_mem (Finset.mem_univ i), Finset.sum_mul]

/-- In a space with the discrete topology, joined points are equal. -/
theorem eq_of_joined_discrete {X : Type*} [TopologicalSpace X] [DiscreteTopology X] {a b : X}
    (h : Joined a b) : a = b := by
  obtain ⟨γ⟩ := h
  simpa using PreconnectedSpace.constant inferInstance γ.continuous (x := 0) (y := 1)

/-- Pairs `(n, z) ∈ ℕ × S¹`. -/
def NatCircle : Type := ℕ × Circle

namespace NatCircle

/-- The pair `(n, z)`. -/
def mk (n : ℕ) (z : Circle) : NatCircle := (n, z)

/-- The first entry `n`. -/
def deg (x : NatCircle) : ℕ := Prod.fst x

/-- The second entry `z`. -/
def ang (x : NatCircle) : Circle := Prod.snd x

theorem ext' {x y : NatCircle} (h1 : x.deg = y.deg) (h2 : x.ang = y.ang) : x = y :=
  Prod.ext h1 h2

noncomputable instance : TopologicalSpace NatCircle :=
  inferInstanceAs (TopologicalSpace (ℕ × Circle))

theorem continuous_deg : Continuous deg := continuous_fst

theorem continuous_ang : Continuous ang := continuous_snd

theorem continuous_mk {X : Type*} [TopologicalSpace X] {f : X → ℕ} {g : X → Circle}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => mk (f x) (g x) :=
  hf.prodMk hg

noncomputable instance : CommSemiring NatCircle where
  add x y := mk (x.deg + y.deg) (x.ang * y.ang)
  add_assoc x y z := ext' (Nat.add_assoc _ _ _) (mul_assoc _ _ _)
  zero := mk 0 1
  zero_add x := ext' (Nat.zero_add _) (one_mul _)
  add_zero x := ext' (Nat.add_zero _) (mul_one _)
  add_comm x y := ext' (Nat.add_comm _ _) (mul_comm _ _)
  nsmul n x := mk (n * x.deg) (x.ang ^ n)
  nsmul_zero x := ext' (Nat.zero_mul _) (pow_zero _)
  nsmul_succ n x := ext' (Nat.succ_mul _ _) (pow_succ _ _)
  mul x y := mk (x.deg * y.deg) (x.ang ^ y.deg * y.ang ^ x.deg)
  left_distrib x y z := ext' (Nat.mul_add _ _ _) (by
    show x.ang ^ (y.deg + z.deg) * (y.ang * z.ang) ^ x.deg =
      x.ang ^ y.deg * y.ang ^ x.deg * (x.ang ^ z.deg * z.ang ^ x.deg)
    rw [pow_add, mul_pow, mul_mul_mul_comm])
  right_distrib x y z := ext' (Nat.add_mul _ _ _) (by
    show (x.ang * y.ang) ^ z.deg * z.ang ^ (x.deg + y.deg) =
      x.ang ^ z.deg * z.ang ^ x.deg * (y.ang ^ z.deg * z.ang ^ y.deg)
    rw [pow_add, mul_pow, mul_mul_mul_comm])
  zero_mul x := ext' (Nat.zero_mul _) (by
    show (1 : Circle) ^ x.deg * x.ang ^ 0 = 1
    rw [one_pow, pow_zero, one_mul])
  mul_zero x := ext' (Nat.mul_zero _) (by
    show x.ang ^ 0 * (1 : Circle) ^ x.deg = 1
    rw [one_pow, pow_zero, one_mul])
  mul_assoc x y z := ext' (Nat.mul_assoc _ _ _) (by
    show (x.ang ^ y.deg * y.ang ^ x.deg) ^ z.deg * z.ang ^ (x.deg * y.deg) =
      x.ang ^ (y.deg * z.deg) * (y.ang ^ z.deg * z.ang ^ y.deg) ^ x.deg
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_assoc,
      Nat.mul_comm z.deg x.deg, Nat.mul_comm y.deg x.deg])
  one := mk 1 1
  one_mul x := ext' (Nat.one_mul _) (by
    show (1 : Circle) ^ x.deg * x.ang ^ 1 = x.ang
    rw [one_pow, pow_one, one_mul])
  mul_one x := ext' (Nat.mul_one _) (by
    show x.ang ^ 1 * (1 : Circle) ^ x.deg = x.ang
    rw [one_pow, pow_one, mul_one])
  mul_comm x y := ext' (Nat.mul_comm _ _) (mul_comm _ _)

theorem continuous_pow_nat : Continuous fun q : Circle × ℕ => q.1 ^ q.2 :=
  continuous_prod_of_discrete_right.2 fun n => continuous_pow n

instance : ContinuousAdd NatCircle :=
  ⟨continuous_mk ((continuous_deg.comp continuous_fst).add (continuous_deg.comp continuous_snd))
    ((continuous_ang.comp continuous_fst).mul (continuous_ang.comp continuous_snd))⟩

instance : ContinuousMul NatCircle :=
  ⟨continuous_mk ((continuous_deg.comp continuous_fst).mul (continuous_deg.comp continuous_snd))
    ((continuous_pow_nat.comp ((continuous_ang.comp continuous_fst).prodMk
        (continuous_deg.comp continuous_snd))).mul
      (continuous_pow_nat.comp ((continuous_ang.comp continuous_snd).prodMk
        (continuous_deg.comp continuous_fst))))⟩

/-- The pairs with `z = 1` when `n = 0`, a subsemiring. -/
def sub : Subsemiring NatCircle where
  carrier := {x | x.deg = 0 → x.ang = 1}
  mul_mem' {a b} ha hb h := by
    show a.ang ^ b.deg * b.ang ^ a.deg = 1
    rcases Nat.mul_eq_zero.1 h with h0 | h0
    · rw [ha h0, h0, one_pow, pow_zero, one_mul]
    · rw [hb h0, h0, one_pow, pow_zero, one_mul]
  one_mem' _ := rfl
  add_mem' {a b} ha hb h := by
    show a.ang * b.ang = 1
    rw [ha (Nat.add_eq_zero_iff.1 h).1, hb (Nat.add_eq_zero_iff.1 h).2, one_mul]
  zero_mem' _ := rfl

instance : ContinuousAdd sub :=
  ⟨continuous_induced_rng.2 (continuous_add.comp
    (continuous_subtype_val.prodMap continuous_subtype_val))⟩

instance : ContinuousMul sub :=
  ⟨continuous_induced_rng.2 (continuous_mul.comp
    (continuous_subtype_val.prodMap continuous_subtype_val))⟩

end NatCircle

/-- Probe off the grouplike regime, for `pi0Add`: there is an `E∞` ring space (`ℕ`,
discrete) in which the class `[1]` of `π₀ A` has no additive inverse, so `π₀ A` is not a group
under `pi0Add` in the module's generality. -/
theorem exists_pi0Add_no_inverse (P : Operad.EInfinityPair.{0}) :
    ∃ A : EInfinityRingSpace P, ∃ x : ZerothHomotopy A.carrier,
      ∀ y, A.pi0Add x y ≠ A.pi0Zero := by
  refine ⟨ofTopSemiringAux P ℕ, .mk (1 : ℕ), fun y h => ?_⟩
  induction y with | mk m => ?_
  have h' : ZerothHomotopy.mk (X := ℕ) (∑ i : Fin 2, ![(1 : ℕ), m] i) =
      ZerothHomotopy.mk (X := ℕ) (∑ i : Fin 0, (Fin.elim0 i : ℕ)) := h
  have e := eq_of_joined_discrete (Quotient.exact h')
  rw [Fin.sum_univ_two, Fin.sum_univ_zero] at e
  exact absurd e (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; omega)

/-- `πₙ` (`n ≥ 1`) of `NatCircle.sub` at `0` is trivial: the component of `0` is a
point. -/
theorem NatCircle.sub_pi_zero_subsingleton {n : ℕ} (hn : 1 ≤ n) :
    Subsingleton (π_ n NatCircle.sub 0) := by
  have hb : (fun _ => 0 : I^(Fin n)) ∈ Cube.boundary (Fin n) := ⟨⟨0, hn⟩, Or.inl rfl⟩
  have key : ∀ (r : Ω^ (Fin n) NatCircle.sub 0) t, r t = 0 := fun r t => by
    have hd : (r t).1.deg = (r fun _ => 0).1.deg :=
      PreconnectedSpace.constant inferInstance
        (NatCircle.continuous_deg.comp (continuous_subtype_val.comp r.1.continuous))
    rw [GenLoop.boundary r _ hb] at hd
    exact Subtype.ext (NatCircle.ext' hd ((r t).2 hd))
  refine ⟨fun a b => ?_⟩
  obtain ⟨p, rfl⟩ := Quotient.exists_rep a
  obtain ⟨q, rfl⟩ := Quotient.exists_rep b
  have : p = q := GenLoop.ext p q fun t => (key p t).trans (key q t).symm
  rw [this]

/-- `π₁` of `NatCircle.sub` at `1` is not trivial: the component of `1` is a circle. -/
theorem NatCircle.sub_pi_one_not_subsingleton : ¬ Subsingleton (π_ 1 NatCircle.sub 1) := by
  intro hs
  apply HigherStack.not_subsingleton_pi_one_circle
  let ι : C(Circle, NatCircle.sub) :=
    ⟨fun z => ⟨NatCircle.mk 1 z, fun h => absurd h one_ne_zero⟩,
      (NatCircle.continuous_mk continuous_const continuous_id).subtype_mk _⟩
  let ρ : C(NatCircle.sub, Circle) :=
    ⟨fun x => x.1.ang, NatCircle.continuous_ang.comp continuous_subtype_val⟩
  let lift : Ω^ (Fin 1) Circle 1 → Ω^ (Fin 1) NatCircle.sub 1 := fun r =>
    ⟨ι.comp r.1, fun t ht => (congrArg ι (r.2 t ht)).trans rfl⟩
  refine ⟨fun a b => ?_⟩
  obtain ⟨p, rfl⟩ := Quotient.exists_rep a
  obtain ⟨q, rfl⟩ := Quotient.exists_rep b
  have hH : GenLoop.Homotopic (lift p) (lift q) :=
    Quotient.exact (hs.elim (Quotient.mk' (lift p)) (Quotient.mk' (lift q)))
  have h2 := ContinuousMap.HomotopicRel.comp_continuousMap hH ρ
  have ep : ρ.comp (lift p).1 = p.1 := ContinuousMap.ext fun _ => rfl
  have eq : ρ.comp (lift q).1 = q.1 := ContinuousMap.ext fun _ => rfl
  rw [ep, eq] at h2
  exact Quotient.sound h2

/-- `πₙ` (`n ≥ 1`) of a discrete space is trivial at every point. -/
theorem discrete_pi_subsingleton {X : Type*} [TopologicalSpace X] [DiscreteTopology X] {n : ℕ}
    (hn : 1 ≤ n) (x : X) : Subsingleton (π_ n X x) := by
  have hb : (fun _ => 0 : I^(Fin n)) ∈ Cube.boundary (Fin n) := ⟨⟨0, hn⟩, Or.inl rfl⟩
  have key : ∀ (r : Ω^ (Fin n) X x) t, r t = x := fun r t =>
    (PreconnectedSpace.constant inferInstance r.1.continuous).trans (GenLoop.boundary r _ hb)
  refine ⟨fun a b => ?_⟩
  obtain ⟨p, rfl⟩ := Quotient.exists_rep a
  obtain ⟨q, rfl⟩ := Quotient.exists_rep b
  have : p = q := GenLoop.ext p q fun t => (key p t).trans (key q t).symm
  rw [this]

/-- The cast `ℕ → NatCircle.sub` sends `n` to `(n, 1)`. -/
theorem NatCircle.natCast_sub (n : ℕ) :
    ((n : NatCircle.sub) : NatCircle) = NatCircle.mk n 1 := by
  induction n
  · rfl
  · rename_i n ih
    rw [Nat.cast_succ, Subsemiring.coe_add, ih]
    exact NatCircle.ext' rfl (mul_one 1)

end RingSpaceSanity
