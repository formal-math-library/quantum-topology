import Canon.AlgebraicTopology.Spectrum.EInfinityRing.Adic
import Canon.Lemmas.HomotopyGroup.LoopCurry

/-!
# The zeroth homotopy of a ring as a module over itself

Let `A` be an `E∞` ring space and `M` a homotopy module over `A` that is `A` regarded as a module
over itself. Then `π₀M` is `π₀A` with its addition and its multiplication.

## Main definitions

* `ComplementaryLemmas.HomotopyModule.raiseEquiv`: the homotopy groups of the spaces of an infinite loop
  sequence are those of the next space in one degree more.

## Main results

* `ComplementaryLemmas.HomotopyModule.exists_pi0Equiv`
-/

universe u v

open scoped unitInterval Topology Topology.Homotopy

noncomputable section

namespace ComplementaryLemmas.HomotopyModule

section Sequence

variable {S : InfiniteLoopSequence.{u}} {i m : ℕ}

/-- A cube of a space of an infinite loop sequence, as a cube of one more dimension of the next
space. -/
def raise (γ : Ω^ (Fin m) (S.space i) (S.base i)) :
    Ω^ (Fin (m + 1)) (S.space (i + 1)) (S.base (i + 1)) :=
  GenLoop.ofLoops ⟨⟨fun t => S.toLoop i (γ t), (S.toLoop i).continuous.comp γ.1.continuous⟩,
    fun t ht => (congrArg (S.toLoop i) (γ.2 t ht)).trans (S.toLoop_base i)⟩

/-- Homotopic cubes are raised to homotopic cubes, and conversely. -/
theorem homotopic_raise_iff {γ γ' : Ω^ (Fin m) (S.space i) (S.base i)} :
    GenLoop.Homotopic (raise γ) (raise γ') ↔ GenLoop.Homotopic γ γ' := by
  refine ⟨fun h => ?_, fun h => GenLoop.ofLoops_homotopic
    (ContinuousMap.HomotopicRel.comp_continuousMap h ⟨S.toLoop i, (S.toLoop i).continuous⟩)⟩
  have h1 := GenLoop.toLoops_homotopic h
  rw [raise, raise, GenLoop.toLoops_ofLoops, GenLoop.toLoops_ofLoops] at h1
  have h2 := ContinuousMap.HomotopicRel.comp_continuousMap h1
    ⟨(S.toLoop i).symm, (S.toLoop i).symm.continuous⟩
  have h3 (γ : Ω^ (Fin m) (S.space i) (S.base i)) : ContinuousMap.comp
      ⟨(S.toLoop i).symm, (S.toLoop i).symm.continuous⟩
      ⟨fun t => S.toLoop i (γ t), (S.toLoop i).continuous.comp γ.1.continuous⟩ = γ.1 :=
    ContinuousMap.ext fun t => (S.toLoop i).symm_apply_apply _
  rwa [h3, h3] at h2

/-- Every cube of positive dimension is raised from a cube. -/
theorem exists_raise_eq (δ : Ω^ (Fin (m + 1)) (S.space (i + 1)) (S.base (i + 1))) :
    ∃ γ, raise γ = δ :=
  ⟨⟨⟨fun t => (S.toLoop i).symm (GenLoop.toLoops δ t),
    (S.toLoop i).symm.continuous.comp (GenLoop.toLoops δ).1.continuous⟩, fun t ht =>
      (congrArg (S.toLoop i).symm (((GenLoop.toLoops δ).2 t ht).trans (S.toLoop_base i).symm)).trans
        ((S.toLoop i).symm_apply_apply _)⟩,
    (congrArg GenLoop.ofLoops (GenLoop.ext _ _ fun _ => (S.toLoop i).apply_symm_apply _)).trans
      (GenLoop.ofLoops_toLoops δ)⟩

variable (S i m) in
/-- The homotopy groups of a space of an infinite loop sequence are those of the next space in one
degree more. -/
def raiseEquiv : π_ m (S.space i) (S.base i) ≃ π_ (m + 1) (S.space (i + 1)) (S.base (i + 1)) :=
  Equiv.ofBijective (Quotient.map raise fun _ _ => homotopic_raise_iff.2) ⟨by
    rintro ⟨γ⟩ ⟨γ'⟩ h
    exact Quotient.sound (homotopic_raise_iff.1 (Quotient.exact h)), by
    rintro ⟨δ⟩
    obtain ⟨γ, h⟩ := exists_raise_eq δ
    exact ⟨⟦γ⟧, congrArg _ h⟩⟩

variable (S) in
/-- The path components of the first space of an infinite loop sequence are the second homotopy
group of the third space. -/
def pi2Equiv : ZerothHomotopy (S.space 0) ≃ π_ 2 (S.space 2) (S.base 2) :=
  HomotopyGroup.pi0EquivZerothHomotopy.symm.trans ((raiseEquiv S 0 0).trans (raiseEquiv S 1 1))

/-- The square of a point of the first space, whose class is the second homotopy class of the
point. -/
def square (y : S.space 0) : Ω^ (Fin 2) (S.space 2) (S.base 2) :=
  raise (i := 1) (raise (i := 0) ((genLoopHomeoOfIsEmpty (Fin 0) (S.base 0)).symm y))

/-- The value of the square at a point. -/
theorem square_apply (y : S.space 0) (t : Fin 2 → I) :
    square y t = S.toLoop 1 (S.toLoop 0 y (t 0)) (t 1) := rfl

/-- The bijection takes concatenations of loops to products. -/
theorem pi2Equiv_trans {y y₁ y₂ : S.space 0}
    (h : Joined (S.toLoop 0 y) ((S.toLoop 0 y₁).trans (S.toLoop 0 y₂))) :
    pi2Equiv S (.mk y) = pi2Equiv S (.mk y₁) * pi2Equiv S (.mk y₂) := by
  have h1 := h.map (S.toLoop 0).symm.continuous
  rw [(S.toLoop 0).symm_apply_apply] at h1
  refine (congrArg (pi2Equiv S) (Quotient.sound h1)).trans (Eq.trans ?_ (mul_comm _ _))
  refine Eq.trans (congrArg (Quotient.mk _) (GenLoop.ext _ _ fun t => ?_))
    (HomotopyGroup.mul_spec (i := 0) (p := square y₂) (q := square y₁)).symm
  change square ((S.toLoop 0).symm _) t = _
  rw [square_apply, (S.toLoop 0).apply_symm_apply]
  have h0 (s : I) : Function.update t 0 s 0 = s := Function.update_self ..
  have h1 (s : I) : Function.update t 0 s 1 = t 1 := Function.update_of_ne one_ne_zero _ _
  simp only [GenLoop.transAt, GenLoop.coe_copy, Path.trans_apply, square_apply, h0, h1]
  split_ifs with ht
  · rw [Set.projIcc_of_mem _ ((unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨(t 0).2.1, ht⟩)]
  · rw [Set.projIcc_of_mem _
      (unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 ht).le, (t 0).2.2⟩)]

end Sequence

section Operad

variable {C : Operad.{u}} (hC : C.IsEInfinity) {X : Type v} [TopologicalSpace X]
  (θ : C.UnbasedAlgebra X)

include hC in
/-- All operations of an `E∞` operad with the same number of arguments take an argument to the same
path component. -/
theorem joined_act {n : ℕ} (c c' : C.ops n) (y : Fin n → X) : Joined (θ.act c y) (θ.act c' y) := by
  obtain ⟨g, ⟨H⟩, -⟩ := hC.2 n
  have h (c : C.ops n) : Joined (g PUnit.unit) c := ⟨(H.evalAt c : Path _ _)⟩
  exact ((h c).symm.trans (h c')).map
    ((θ.continuous_act n).comp (continuous_id.prodMk continuous_const))

include hC in
/-- The base point is a unit for every binary operation of an `E∞` operad, up to a path. -/
theorem joined_act_base (c : C.ops 2) (y : X) :
    Joined (θ.act c ![y, θ.act (default : C.ops 0) Fin.elim0]) y := by
  have h : ∑ i, ![1, 0] i = 1 := rfl
  let d : ∀ i : Fin 2, C.ops (![1, 0] i)
    | 0 => C.one
    | 1 => (default : C.ops 0)
  have h1 := joined_act hC θ (C.relabel (finCongr h) (C.comp ![1, 0] c d)) C.one ![y]
  rw [θ.act_relabel, θ.act_comp, θ.act_one] at h1
  refine (congrArg (fun x => Joined (θ.act c x) y) (funext fun i => ?_)).mpr h1
  match i with
  | 0 => exact ((θ.act_one fun l => ![y] (finCongr h (finSigmaFinEquiv ⟨0, l⟩))).trans
      (congrArg ![y] (Subsingleton.elim _ 0))).symm
  | 1 => exact congrArg (θ.act (default : C.ops 0)) (Subsingleton.elim _ _)

end Operad

section Module

variable {P : Operad.EInfinityPair.{u}} {A : EInfinityRingSpace P} {M : A.RingSpaceHomotopyModule}

/-- **The zeroth homotopy of a ring as a module over itself is the zeroth homotopy of the ring, with
its addition and its multiplication.** -/
theorem exists_pi0Equiv (hM : M.IsSelf) :
    ∃ φ : ZerothHomotopy A.carrier ≃ π_ 2 (M.seq.space 2) (M.seq.base 2),
      (∀ x y, φ (A.pi0Add x y) = φ x * φ y) ∧
      ∀ (a b : A.carrier) (γ γ' : Ω^ (Fin 2) (M.seq.space 2) (M.seq.base 2)), φ (.mk b) = ⟦γ⟧ →
        (∀ t, γ' t = M.act 2 (a, γ t)) → φ (A.pi0Mul (.mk a) (.mk b)) = ⟦γ'⟧ := by
  obtain ⟨e, c, he, -, ⟨H⟩, -⟩ := hM
  have hact (a b : A.carrier) : Joined (M.act 0 (a, e b)) (e (A.mulMap c (a, b))) :=
    ⟨(H.evalAt (a, b) : Path _ _)⟩
  have hone (a : A.carrier) : Joined (M.act 0 (a, e A.one)) (e a) :=
    (hact a A.one).trans ((joined_act_base P.isEInfinity_mul A.mulAct c a).map e.continuous)
  refine ⟨(Equiv.ofBijective _ he.1).trans (pi2Equiv M.seq), ?_, fun a b γ γ' hγ hγ' => ?_⟩
  · rintro ⟨a⟩ ⟨b⟩
    obtain ⟨K⟩ := M.act_add 0
      (Classical.choice ((P.isEInfinity_add.2 2).elim fun g _ => ⟨g PUnit.unit⟩))
    have h (a : A.carrier) := (hone a).map (M.seq.toLoop 0).continuous
    refine pi2Equiv_trans ((h _).symm.trans
      (Joined.trans ⟨(K.evalAt (a, b, e A.one) : Path _ _)⟩ ?_))
    exact ((h a).prod (h b)).map Path.continuous_trans
  · have h (c' : P.mul.ops 2) : Joined (e (A.mulAct.act c' ![a, b])) (M.act 0 (a, e b)) :=
      ((joined_act P.isEInfinity_mul A.mulAct c' c ![a, b]).map e.continuous).trans (hact a b).symm
    refine (congrArg (pi2Equiv M.seq) (Quotient.sound (h _))).trans (Quotient.sound ?_)
    have h1 := ContinuousMap.HomotopicRel.comp_continuousMap (Quotient.exact hγ)
      ⟨fun y => M.act 2 (a, y), (M.act 2).continuous.comp (by fun_prop)⟩
    have h2 : (square (M.act 0 (a, e b))).1 = ContinuousMap.comp
        ⟨fun y => M.act 2 (a, y), (M.act 2).continuous.comp (by fun_prop)⟩ (square (e b)).1 :=
      ContinuousMap.ext fun t => by
        change square (M.act 0 (a, e b)) t = M.act 2 (a, square (e b) t)
        rw [square_apply, square_apply, ← M.toLoop_act]
        exact congrArg (fun y => M.seq.toLoop 1 y (t 1)) (M.toLoop_act 0 a (e b) (t 0))
    have h3 : γ'.1 = ContinuousMap.comp
        ⟨fun y => M.act 2 (a, y), (M.act 2).continuous.comp (by fun_prop)⟩ γ.1 :=
      ContinuousMap.ext hγ'
    change (square (M.act 0 (a, e b))).1.HomotopicRel γ'.1 _
    rw [h2, h3]
    exact h1

end Module

end ComplementaryLemmas.HomotopyModule
