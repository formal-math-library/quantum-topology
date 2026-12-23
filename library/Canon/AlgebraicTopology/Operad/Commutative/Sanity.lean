import Canon.AlgebraicTopology.Operad.Commutative
import Mathlib.Analysis.InnerProductSpace.PiL2

universe u v w

open CategoryTheory
open scoped BigOperators

namespace UnreducedOperad

/-- Over the commutative operad `[∗; x, y] = [∗; y, x]` in `CX`: `Σ₂`-orbits are taken.
Catalogue: ht-con-free-algebra-over-an-operad. -/
theorem freeAlgebra_comm_swap (X : TopCat.{0}) (x y : X) :
    (SigmaObject.analyticMk Operad.comm.toUnreducedOperad.toSigmaObject (n := 2) PUnit.unit
        ![x, y] : Operad.comm.toUnreducedOperad.freeAlgebra.obj X) =
      SigmaObject.analyticMk _ (n := 2) PUnit.unit ![y, x] :=
  Quot.sound ⟨Equiv.swap 0 1, rfl, by
    funext i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Function.comp_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_right]⟩

/-- Over the associative operad `[1; true, false] ≠ [1; false, true]` in `C(Bool)`: `Σ₂` acts on
`C(2)` too, so `CX` is the free monoid, not the symmetric product.
Catalogue: ht-con-free-algebra-over-an-operad. -/
theorem freeAlgebra_associative_ne :
    (Quot.mk _ ⟨2, (1 : Equiv.Perm (Fin 2)), ![true, false]⟩ :
        Operad.associative.toUnreducedOperad.freeAlgebra.obj (TopCat.of Bool)) ≠
      Quot.mk _ ⟨2, (1 : Equiv.Perm (Fin 2)), ![false, true]⟩ := by
  intro h
  have h' : (Quot.mk _ ⟨2, (1 : Equiv.Perm (Fin 2)), ![true, false]⟩ :
      Quot fun a b : Σ n, Equiv.Perm (Fin n) × (Fin n → Bool) ↦ ∃ e : Fin b.1 ≃ Fin a.1,
        a.2.1 = Operad.associative.relabel e b.2.1 ∧ b.2.2 = a.2.2 ∘ e) =
      Quot.mk _ ⟨2, (1 : Equiv.Perm (Fin 2)), ![false, true]⟩ := h
  have hresp : ∀ a b : Σ n, Equiv.Perm (Fin n) × (Fin n → Bool),
      (∃ e : Fin b.1 ≃ Fin a.1, a.2.1 = Operad.associative.relabel e b.2.1 ∧ b.2.2 = a.2.2 ∘ e) →
        List.ofFn (a.2.2 ∘ a.2.1) = List.ofFn (b.2.2 ∘ b.2.1) := by
    rintro ⟨m, o, y⟩ ⟨n, o', y'⟩ ⟨e, h1, h2⟩
    dsimp only at e h1 h2 ⊢
    subst h1
    rw [h2, ← List.map_ofFn, ← List.map_ofFn, ← List.map_map]
    exact congrArg (List.map y) (Equiv.Perm.ofFn_ofWord _ ((List.isWord_ofFn o').map e))
  have key : List.ofFn (![true, false] ∘ ⇑(1 : Equiv.Perm (Fin 2))) =
      List.ofFn (![false, true] ∘ ⇑(1 : Equiv.Perm (Fin 2))) :=
    congrArg (Quot.lift _ hresp) h'
  exact absurd key (by decide)

/-- `C(∅) = C(0)`: over the commutative operad the free algebra on the empty space is a point.
Catalogue: ht-con-free-algebra-over-an-operad. -/
theorem freeAlgebra_comm_empty :
    Nonempty (Operad.comm.toUnreducedOperad.freeAlgebra.obj (TopCat.of PEmpty.{1})) ∧
      Subsingleton (Operad.comm.toUnreducedOperad.freeAlgebra.obj (TopCat.of PEmpty.{1})) := by
  refine ⟨⟨SigmaObject.analyticMk _ (n := 0) PUnit.unit Fin.elim0⟩, ⟨?_⟩⟩
  rintro ⟨⟨_ | n, c, y⟩⟩ ⟨⟨_ | m, c', y'⟩⟩
  · exact congrArg (Quot.mk _) (congrArg (Sigma.mk 0) (Prod.ext rfl (funext fun i ↦ i.elim0)))
  · exact PEmpty.elim (y' 0)
  · exact PEmpty.elim (y 0)
  · exact PEmpty.elim (y 0)

/-- The orbit map `⊔ₙ C(n) × Xⁿ → CX` is an open quotient map: it is the quotient by the
`Σₙ`-actions, which act by homeomorphisms.
Catalogue: ht-con-free-algebra-over-an-operad. -/
theorem freeAlgebra_isOpenQuotientMap (C : UnreducedOperad.{u}) (X : TopCat.{u}) :
    IsOpenQuotientMap fun a : Σ n, C.ops n × (Fin n → X) ↦
      (Quot.mk _ a : C.freeAlgebra.obj X) := by
  refine ⟨Quot.exists_rep, continuous_quot_mk, fun U hU ↦ ?_⟩
  refine isQuotientMap_quot_mk.isOpen_preimage.1 (isOpen_sigma_iff.2 fun n ↦ ?_)
  have hc (e : Equiv.Perm (Fin n)) : Continuous fun p : C.ops n × (Fin n → X) ↦
      (⟨n, C.relabel e p.1, p.2 ∘ e.symm⟩ : Σ n, C.ops n × (Fin n → X)) :=
    continuous_sigmaMk.comp (((C.continuous_relabel e).comp continuous_fst).prodMk
      (continuous_pi fun i ↦ (continuous_apply (e.symm i)).comp continuous_snd))
  have key : Sigma.mk n ⁻¹' ((fun a : Σ n, C.ops n × (Fin n → X) ↦
      (Quot.mk _ a : C.freeAlgebra.obj X)) ⁻¹'
        ((fun a ↦ (Quot.mk _ a : C.freeAlgebra.obj X)) '' U)) =
      ⋃ e : Equiv.Perm (Fin n), (fun p : C.ops n × (Fin n → X) ↦
        (⟨n, C.relabel e p.1, p.2 ∘ e.symm⟩ : Σ n, C.ops n × (Fin n → X))) ⁻¹' U := by
    ext ⟨c, y⟩
    refine ⟨fun ⟨⟨m, c', y'⟩, hb, hq⟩ ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨e, h1, h2⟩ := (freeAlgebraSetoid C X).iseqv.eqvGen_iff.1 (Quot.eqvGen_exact hq)
      obtain rfl := Fin.equiv_iff_eq.mp ⟨e⟩
      refine Set.mem_iUnion.2 ⟨e, ?_⟩
      have h1' : C.relabel e c = c' := h1.symm
      have hy : y ∘ e.symm = y' := by
        change y = y' ∘ e at h2
        rw [h2, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
      change (⟨n, C.relabel e c, y ∘ e.symm⟩ : Σ n, C.ops n × (Fin n → X)) ∈ U
      rwa [h1', hy]
    · obtain ⟨e, he⟩ := Set.mem_iUnion.1 h
      refine ⟨_, he, Quot.sound ⟨e, rfl, ?_⟩⟩
      change y = (y ∘ e.symm) ∘ e
      rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
  exact (congrArg IsOpen key).mpr (isOpen_iUnion fun e ↦ hU.preimage (hc e))

/-- `θ` on classes in the free `C`-space:
`θ(c; [d₁; y₁], …, [dₙ; yₙ]) = [γ(c; d₁, …, dₙ); y₁, …, yₙ]`.
Catalogue: ht-con-free-algebra-over-an-operad. -/
theorem Algebra.free_act_mk (C : UnreducedOperad.{u}) (X : TopCat.{u}) {n : ℕ} (c : C.ops n)
    (w : Fin n → Σ j, C.ops j × (Fin j → X)) :
    (Algebra.free C X).act c (fun i ↦ (Quot.mk _ (w i) : C.freeAlgebra.obj X)) =
      Quot.mk _ ⟨_, C.comp (fun i ↦ (w i).1) c (fun i ↦ (w i).2.1),
        fun m ↦ (w (finSigmaFinEquiv.symm m).1).2.2 (finSigmaFinEquiv.symm m).2⟩ := by
  let _ : Setoid (Σ j, C.ops j × (Fin j → X)) := freeAlgebraSetoid C X
  change Quotient.lift _ _ (Quotient.finChoice fun i ↦ ⟦w i⟧) = _
  rw [Quotient.finChoice_eq]
  rfl

/-- Over the commutative operad the free `Com`-space is the free commutative monoid:
`θ(∗; [∗; x], [∗; y]) = [∗; x, y]`.
Catalogue: ht-con-free-algebra-over-an-operad. -/
theorem Algebra.free_comm_act_pair (X : TopCat.{0}) (x y : X) :
    (Algebra.free Operad.comm.toUnreducedOperad X).act (n := 2) PUnit.unit
        ![SigmaObject.analyticMk _ (n := 1) PUnit.unit ![x],
          SigmaObject.analyticMk _ (n := 1) PUnit.unit ![y]] =
      SigmaObject.analyticMk _ (n := 2) PUnit.unit ![x, y] := by
  have hw : ![SigmaObject.analyticMk Operad.comm.toUnreducedOperad.toSigmaObject (X := X)
        (n := 1) PUnit.unit ![x], SigmaObject.analyticMk _ (n := 1) PUnit.unit ![y]] =
      fun i ↦ (Quot.mk _ (![⟨1, PUnit.unit, ![x]⟩, ⟨1, PUnit.unit, ![y]⟩] i) :
        Operad.comm.toUnreducedOperad.freeAlgebra.obj X) := by
    funext i; fin_cases i <;> rfl
  refine (congrArg ((Algebra.free Operad.comm.toUnreducedOperad X).act (n := 2) PUnit.unit)
    hw).trans ((Algebra.free_act_mk _ X _ _).trans (Quot.sound ⟨finCongr rfl, rfl, ?_⟩))
  funext i; fin_cases i <;> rfl

/-- The uniqueness half of freeness: two maps of `C`-spaces `CX ⟶ A` that agree after the unit
`η : X → CX` are equal.
Catalogue: ht-con-free-algebra-over-an-operad. -/
theorem Algebra.free_hom_ext (C : UnreducedOperad.{u}) (X : TopCat.{u}) (A : Algebra.{u, u} C)
    (f g : Algebra.free C X ⟶ A)
    (h : C.freeAlgebraUnit.app X ≫ TopCat.ofHom f.toFun =
      C.freeAlgebraUnit.app X ≫ TopCat.ofHom g.toFun) : f = g := by
  have hη (x : X) : f.toFun (C.freeAlgebraUnit.app X x) = g.toFun (C.freeAlgebraUnit.app X x) :=
    congrArg (fun k : X ⟶ A.X ↦ k x) h
  have hz {n : ℕ} (c : C.ops n) (y : Fin n → X) : (Quot.mk _ ⟨n, c, y⟩ : C.freeAlgebra.obj X) =
      (Algebra.free C X).act c fun i ↦ C.freeAlgebraUnit.app X (y i) := by
    have hq : (Quot.mk _ ⟨_, C.comp (fun _ ↦ 1) c (fun _ ↦ C.one),
        fun m ↦ y (finSigmaFinEquiv.symm m).1⟩ : C.freeAlgebra.obj X) = Quot.mk _ ⟨n, c, y⟩ := by
      refine Quot.sound ⟨(Equiv.sigmaUnique (Fin n) fun _ ↦ Fin 1).symm.trans finSigmaFinEquiv,
        C.comp_one c, ?_⟩
      funext i
      simp only [Function.comp_apply, Equiv.trans_apply, Equiv.symm_apply_apply,
        Equiv.sigmaUnique_symm_apply]
    exact hq.symm.trans (Algebra.free_act_mk C X c fun i ↦ ⟨1, C.one, fun _ ↦ y i⟩).symm
  have hfg {n : ℕ} (c : C.ops n) (y : Fin n → X) :
      f.toFun (Quot.mk _ ⟨n, c, y⟩) = g.toFun (Quot.mk _ ⟨n, c, y⟩) := by
    rw [hz c y]
    exact (f.map_act c _).trans ((congrArg (A.act c) (funext fun i ↦ hη (y i))).trans
      (g.map_act c _).symm)
  have hfg' : f.toFun = g.toFun := by
    ext z
    induction z using Quot.ind with
    | mk a => exact hfg a.2.1 a.2.2
  cases f; cases g
  congr

/-- A `Com`-space is commutative: `θ(∗; x, y) = θ(∗; y, x)`.
Catalogue: ht-con-free-algebra-over-an-operad. -/
theorem comm_algebra_act_swap (A : Algebra.{0, w} Operad.comm.toUnreducedOperad) (x y : A.X) :
    A.act (n := 2) PUnit.unit ![x, y] = A.act (n := 2) PUnit.unit ![y, x] := by
  have h := A.act_relabel (Equiv.swap 0 1) PUnit.unit ![x, y]
  have hs : (![x, y] ∘ Equiv.swap (0 : Fin 2) 1) = ![y, x] := by
    funext i; fin_cases i <;> simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue,
      Fin.zero_eta, Fin.mk_one, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [hs] at h
  exact h

/-- A `Com`-space is unital: `θ(∗; x, θ(∗)) = x` with `θ(∗) ∈ X` the nullary operation.
Catalogue: ht-con-free-algebra-over-an-operad. -/
theorem comm_algebra_unit (A : Algebra.{0, w} Operad.comm.toUnreducedOperad) (x : A.X) :
    A.act (n := 2) PUnit.unit ![x, A.act (n := 0) PUnit.unit ![]] = x := by
  have h1 := A.act_comp ![1, 0] PUnit.unit (fun _ ↦ PUnit.unit) fun _ ↦ x
  have h2 := A.act_relabel (finCongr (show ∑ i, (![1, 0] : Fin 2 → ℕ) i = 1 by decide))
    PUnit.unit fun _ ↦ x
  have h3 := A.act_one fun _ ↦ x
  refine (congrArg (A.act (n := 2) PUnit.unit) ?_).trans (h1.symm.trans (h2.symm.trans h3))
  funext i
  fin_cases i
  · exact h3.symm
  · exact congrArg (A.act (n := 0) PUnit.unit) (funext fun l ↦ (l : Fin 0).elim0)

/-- In `X ⊔_C Y` the nullary operations of the two sides agree, `θ_X(c₀) = θ_Y(c₀)`.
Catalogue: ht-con-coproduct-of-c-algebras-as-a-coequalizer-in-spaces. -/
theorem coprod_nullary (C : UnreducedOperad.{u}) (A B : Algebra.{u, u} C) (c₀ : C.ops 0) :
    (Quot.mk _ (SigmaObject.analyticMk C.toSigmaObject C.one fun _ ↦
        Sum.inl (A.act c₀ Fin.elim0)) : A.coprod B) =
      Quot.mk _ (SigmaObject.analyticMk C.toSigmaObject C.one fun _ ↦
        Sum.inr (B.act c₀ Fin.elim0)) :=
  (Quot.sound ⟨1, fun _ ↦ 0, C.one, fun _ ↦ c₀, fun _ ↦ Sum.inl Fin.elim0, rfl, rfl⟩).trans
    ((congrArg (Quot.mk _) (congrArg (SigmaObject.analyticMk C.toSigmaObject
      (C.comp (fun _ : Fin 1 ↦ 0) C.one fun _ ↦ c₀))
        (funext fun m ↦ absurd m.isLt (by
          simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_const_zero,
            not_lt_zero, not_false_eq_true])))).trans
    (Quot.sound ⟨1, fun _ ↦ 0, C.one, fun _ ↦ c₀, fun _ ↦ Sum.inr Fin.elim0, rfl, rfl⟩).symm)

/-- `Bool` pointed at `false` as a `P`-space, `θ(∗) = false`.
Catalogue: ht-con-coproduct-of-c-algebras-as-a-coequalizer-in-spaces. -/
def boolPointedAlgebra : Algebra.{0, 0} Operad.pointed.{0}.toUnreducedOperad where
  X := TopCat.of Bool
  act {n} _ y := if h : n = 0 then false else y ⟨0, Nat.pos_of_ne_zero h⟩
  continuous_act n := by
    by_cases h : n = 0
    · simp only [dif_pos h]; exact continuous_const
    · simp only [dif_neg h]; exact (continuous_apply _).comp continuous_snd
  act_one _ := dif_neg one_ne_zero
  act_comp {k} js c d y := by
    have hk : k ≤ 1 := (c : {_x : PUnit.{1} // k ≤ 1}).2
    interval_cases k
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, dite_true]
    · have hs : ∑ i, js i = js ⟨0, Nat.one_pos⟩ := Fin.sum_univ_one js
      dsimp only
      split_ifs <;> first | rfl | (exfalso; omega)
  act_relabel {m n} e c y := by
    obtain rfl := Fin.equiv_iff_eq.mp ⟨e⟩
    have hm : m ≤ 1 := (c : {_x : PUnit.{1} // m ≤ 1}).2
    interval_cases m
    · rfl
    · exact congrArg y (Subsingleton.elim _ _)

/-- Whether `[c; z] ∈ P(Bool ⊔ Bool)` has an entry `inl true` (a non-basepoint on the left).
Catalogue: ht-con-coproduct-of-c-algebras-as-a-coequalizer-in-spaces. -/
def hasInlTrue (a : Σ n, Operad.pointed.{0}.ops n × (Fin n → Bool ⊕ Bool)) : Bool :=
  decide (∃ i, a.2.2 i = Sum.inl true)

/-- The coproduct does not collapse too much: for `A = B = (Bool, false)` over `P`,
`[1; inl true] ≠ [1; inr true]` in `A ⊔_P B` (only the basepoints are identified).
Catalogue: ht-con-coproduct-of-c-algebras-as-a-coequalizer-in-spaces. -/
theorem coprod_pointed_inl_ne_inr :
    (Quot.mk _ (SigmaObject.analyticMk _ Operad.pointed.{0}.one fun _ ↦ Sum.inl true) :
        boolPointedAlgebra.coprod boolPointedAlgebra) ≠
      Quot.mk _ (SigmaObject.analyticMk _ Operad.pointed.{0}.one fun _ ↦ Sum.inr true) := by
  have h0 : ∀ a b : Σ n, Operad.pointed.{0}.ops n × (Fin n → Bool ⊕ Bool),
      (∃ e : Fin b.1 ≃ Fin a.1, a.2.1 = Operad.pointed.relabel e b.2.1 ∧ b.2.2 = a.2.2 ∘ e) →
        hasInlTrue a = hasInlTrue b := by
    rintro ⟨m, c, y⟩ ⟨n, c', y'⟩ ⟨e, -, h2⟩
    change y' = y ∘ e at h2
    change decide (∃ i, y i = _) = decide (∃ i, y' i = _)
    rw [h2]
    exact decide_eq_decide.2 ⟨fun ⟨i, hi⟩ ↦ ⟨e.symm i, by simpa only [Function.comp_apply,
      Equiv.apply_symm_apply] using hi⟩, fun ⟨i, hi⟩ ↦ ⟨e i, hi⟩⟩
  have hθ : ∀ {j : ℕ} (d : Operad.pointed.{0}.ops j) (x : Fin j → Bool),
      boolPointedAlgebra.act d x = true ↔ ∃ l, x l = true := by
    intro j d x
    have hj : j ≤ 1 := (d : {_x : PUnit.{1} // j ≤ 1}).2
    interval_cases j
    · exact ⟨fun h ↦ absurd h (by simp only [boolPointedAlgebra, ↓reduceDIte, Bool.false_eq_true,
      not_false_eq_true]), fun ⟨l, _⟩ ↦ l.elim0⟩
    · exact ⟨fun h ↦ ⟨0, h⟩, fun ⟨l, hl⟩ ↦ (congrArg x (Subsingleton.elim _ _)).trans hl⟩
  let Φ₁ : boolPointedAlgebra.coprod boolPointedAlgebra → Bool := by
    refine Quot.lift (Quot.lift hasInlTrue h0) ?_
    rintro _ _ ⟨k, js, c, d, z, rfl, rfl⟩
    change decide (∃ i, _) = decide (∃ m, _)
    refine decide_eq_decide.2 ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
    · dsimp only at hi
      rcases hz : z i with x | x <;> rw [hz] at hi
      · obtain ⟨l, hl⟩ := (hθ (d i) x).1 (Sum.inl_injective hi)
        refine ⟨finSigmaFinEquiv ⟨i, l⟩, ?_⟩
        dsimp only
        rw [Equiv.symm_apply_apply, hz]
        exact congrArg Sum.inl hl
      · exact absurd hi Sum.inr_ne_inl
    · obtain ⟨⟨i, l⟩, rfl⟩ := finSigmaFinEquiv.surjective m
      dsimp only at hm
      rw [Equiv.symm_apply_apply] at hm
      refine ⟨i, ?_⟩
      dsimp only
      rcases hz : z i with x | x <;> rw [hz] at hm
      · exact congrArg Sum.inl ((hθ (d i) x).2 ⟨l, Sum.inl_injective hm⟩)
      · exact absurd hm Sum.inr_ne_inl
  intro h
  have h' := congrArg Φ₁ h
  change hasInlTrue ⟨1, Operad.pointed.one, fun _ ↦ Sum.inl true⟩ =
    hasInlTrue ⟨1, Operad.pointed.one, fun _ ↦ Sum.inr true⟩ at h'
  revert h'
  decide

/-- A `P`-space is determined by its basepoint `θ(∗)`: `θ(c; y)` is `θ(∗)` in arity `0` and `y₀` in
arity `1` (half of `T[P] ≅ T_*`).
Catalogue: ht-con-the-operad-p-with-free-algebra-functor-x-x-and-t-p-t. -/
theorem pointed_algebra_act (A : Algebra.{u, w} Operad.pointed.{u}.toUnreducedOperad) {n : ℕ}
    (c : Operad.pointed.{u}.ops n) (y : Fin n → A.X) :
    A.act c y = if h : n = 0 then A.act (n := 0) (default : Operad.pointed.{u}.ops 0) Fin.elim0
      else y ⟨0, Nat.pos_of_ne_zero h⟩ := by
  have hc : n ≤ 1 := (c : {_x : PUnit.{u + 1} // n ≤ 1}).2
  interval_cases n
  · rw [dif_pos rfl, show c = default from Subtype.ext rfl,
      show y = Fin.elim0 from funext fun i ↦ i.elim0]
  · rw [dif_neg one_ne_zero]
    exact (congrArg (fun c' ↦ A.act c' y)
      (Subtype.ext rfl : c = Operad.pointed.{u}.one)).trans (A.act_one y)

/-- Every pointed space `(X, x₀)` is a `P`-space with `θ(∗) = x₀` (the other half of
`T[P] ≅ T_*`). Catalogue: ht-con-the-operad-p-with-free-algebra-functor-x-x-and-t-p-t. -/
theorem pointed_algebra_exists (X : TopCat.{u}) (x₀ : X) :
    ∃ A : Algebra.{u, u} Operad.pointed.{u}.toUnreducedOperad,
      A.X = X ∧ HEq (A.act (default : Operad.pointed.{u}.ops 0) Fin.elim0) x₀ := by
  refine ⟨{ X := X
            act := fun {n} _ y ↦ if h : n = 0 then x₀ else y ⟨0, Nat.pos_of_ne_zero h⟩
            continuous_act := ?_
            act_one := fun _ ↦ dif_neg one_ne_zero
            act_comp := ?_
            act_relabel := ?_ }, rfl, HEq.rfl⟩
  · intro n
    by_cases h : n = 0
    · simp only [dif_pos h]; exact continuous_const
    · simp only [dif_neg h]; exact (continuous_apply _).comp continuous_snd
  · intro k js c d y
    have hk : k ≤ 1 := (c : {_x : PUnit.{u + 1} // k ≤ 1}).2
    interval_cases k
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, ↓reduceDIte]
    · have hj : js ⟨0, Nat.one_pos⟩ ≤ 1 :=
        (d ⟨0, Nat.one_pos⟩ : {_x : PUnit.{u + 1} // js ⟨0, Nat.one_pos⟩ ≤ 1}).2
      have hs : ∑ i, js i = js ⟨0, Nat.one_pos⟩ := Fin.sum_univ_one js
      dsimp only
      split_ifs <;> first | rfl | (exfalso; omega)
  · intro m n e c y
    obtain rfl := Fin.equiv_iff_eq.mp ⟨e⟩
    have hm : m ≤ 1 := (c : {_x : PUnit.{u + 1} // m ≤ 1}).2
    interval_cases m
    · rfl
    · exact congrArg y (Subsingleton.elim _ _)

/-- An `oM`-space is a left `M`-module: `(m m')·x = m·(m'·x)`.
Catalogue: ht-con-operad-associated-to-a-monoid. -/
theorem ofMonoid_act_mul {M : Type u} [TopologicalSpace M] [Monoid M] [ContinuousMul M]
    (A : Algebra.{u, w} (ofMonoid M)) (m m' : M) (x : A.X) :
    A.act (n := 1) (⟨m * m', rfl⟩ : {_m : M // 1 = 1}) (fun _ ↦ x) =
      A.act (n := 1) (⟨m, rfl⟩ : {_m : M // 1 = 1})
        (fun _ ↦ A.act (n := 1) (⟨m', rfl⟩ : {_m : M // 1 = 1}) fun _ ↦ x) := by
  have h1 := A.act_comp (fun _ : Fin 1 ↦ 1) (⟨m, rfl⟩ : {_m : M // 1 = 1})
    (fun _ ↦ (⟨m', rfl⟩ : {_m : M // 1 = 1})) fun _ ↦ x
  have h2 := A.act_relabel (finCongr (show ∑ _ : Fin 1, 1 = 1 by
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_const,
        Finset.card_singleton, smul_eq_mul, mul_one]))
    ((ofMonoid M).comp (fun _ : Fin 1 ↦ 1) (⟨m, rfl⟩ : {_m : M // 1 = 1})
      fun _ ↦ (⟨m', rfl⟩ : {_m : M // 1 = 1})) fun _ ↦ x
  exact h2.trans h1

/-- `oM(0) = ∅`: the empty space is an `oM`-space (no basepoint is forced).
Catalogue: ht-con-operad-associated-to-a-monoid. -/
theorem ofMonoid_empty_algebra (M : Type u) [TopologicalSpace M] [Monoid M] [ContinuousMul M] :
    ∃ A : Algebra.{u, 0} (ofMonoid M), IsEmpty A.X :=
  ⟨{ X := TopCat.of PEmpty
     act := fun {n} c y ↦ if h : n = 0 then
        (zero_ne_one (h.symm.trans (c : {_m : M // n = 1}).2)).elim
      else y ⟨0, Nat.pos_of_ne_zero h⟩
     continuous_act := fun _ ↦ continuous_of_const fun _ _ ↦ Subsingleton.elim (α := PEmpty) _ _
     act_one := fun _ ↦ Subsingleton.elim (α := PEmpty) _ _
     act_comp := fun _ _ _ _ ↦ Subsingleton.elim (α := PEmpty) _ _
     act_relabel := fun _ _ _ ↦ Subsingleton.elim (α := PEmpty) _ _ },
    inferInstanceAs (IsEmpty PEmpty)⟩

/-- Every operad is a pushforward of itself along the identity functor.
Catalogue: ht-con-pushforward-of-an-operad-along-a-strong-monoidal-functor. -/
theorem pushforward_id (C : UnreducedOperad.{u}) : Nonempty (Pushforward (𝟭 TopCat.{u}) C C) :=
  ⟨{ e := fun _ ↦ Homeomorph.refl _
     map_one := fun _ ↦ rfl
     map_relabel := fun _ _ ↦ rfl
     map_comp := fun _ _ ↦ rfl }⟩

/-- The functor `X ↦ X ⊔ X` on spaces; it does not preserve the point (`∗ ↦ ∗ ⊔ ∗`).
Catalogue: ht-con-pushforward-of-an-operad-along-a-strong-monoidal-functor. -/
def doubleFunctor : TopCat.{u} ⥤ TopCat.{u} where
  obj X := TopCat.of (X ⊕ X)
  map f := TopCat.ofHom ⟨Sum.map f f, f.hom.continuous.sumMap f.hom.continuous⟩
  map_id _ := by ext (_ | _) <;> rfl
  map_comp _ _ := by ext (_ | _) <;> rfl

/-- No operad is a pushforward of any `C` along `X ↦ X ⊔ X`: `F(∗)` has two points, which
`F(const 1)` sends to different summands, so the unit condition fails.
Catalogue: ht-con-pushforward-of-an-operad-along-a-strong-monoidal-functor. -/
theorem pushforward_double_isEmpty (C D : UnreducedOperad.{u}) :
    IsEmpty (Pushforward doubleFunctor C D) :=
  ⟨fun P ↦ Sum.inl_ne_inr (a := C.one) (b := C.one)
    ((P.map_one (Sum.inl PUnit.unit)).symm.trans (P.map_one (Sum.inr PUnit.unit)))⟩

/-- The composition of the pushforward along the identity functor is that of `C`:
`γ_{F(C)}(c; d) = γ_C(c; d)` for `F = 𝟭`.
Catalogue: ht-con-pushforward-of-an-operad-along-a-strong-monoidal-functor. -/
theorem pushforward_id_comp (C : UnreducedOperad.{u}) {k : ℕ} (js : Fin k → ℕ) (c : C.ops k)
    (d : ∀ i, C.ops (js i)) : (pushforward (𝟭 TopCat.{u}) C).comp js c d = C.comp js c d :=
  (Pushforward.ofPreservesFiniteProducts (𝟭 TopCat.{u}) C).map_comp js (c, d)

/-- `o(ℝ, ·)` is not a pushforward of `o(ℝ, +)` along the identity functor: the composition law
makes `a ↦ e(a)` a homeomorphism `ℝ → ℝ` with `e(a + b) = e(a) e(b)` and `e(0) = 1`, hence with
positive values only, so not surjective.
Catalogue: ht-con-pushforward-of-an-operad-along-a-strong-monoidal-functor. -/
theorem pushforward_ofMonoid_multiplicative_isEmpty :
    IsEmpty (Pushforward (𝟭 TopCat.{0}) (ofMonoid ℝ) (ofMonoid (Multiplicative ℝ))) := by
  refine ⟨fun P ↦ ?_⟩
  let f : ℝ → ℝ := fun a ↦
    (show {_m : ℝ // 1 = 1} from P.e 1 ⟨Multiplicative.ofAdd a, rfl⟩).1
  have key {n : ℕ} (hn : n = 1) (x : (ofMonoid (Multiplicative ℝ)).ops n) :
      f (Multiplicative.toAdd x.1) = (show {_m : ℝ // n = 1} from P.e n x).1 := by
    subst hn; rfl
  have hmul' (u v : (ofMonoid (Multiplicative ℝ)).ops 1) :
      f (Multiplicative.toAdd u.1 + Multiplicative.toAdd v.1) =
        (show {_m : ℝ // 1 = 1} from P.e 1 u).1 * (show {_m : ℝ // 1 = 1} from P.e 1 v).1 := by
    have h := P.map_comp (fun _ : Fin 1 ↦ 1)
      ((P.e 1 u, fun _ ↦ P.e 1 v) : (ofMonoid ℝ).ops 1 × ∀ _ : Fin 1, (ofMonoid ℝ).ops 1)
    have h' : f (Multiplicative.toAdd ((ofMonoid (Multiplicative ℝ)).comp (fun _ : Fin 1 ↦ 1)
        ((P.e 1).symm (P.e 1 u)) fun _ ↦ (P.e 1).symm (P.e 1 v)).1) =
          (show {_m : ℝ // 1 = 1} from P.e 1 u).1 * (show {_m : ℝ // 1 = 1} from P.e 1 v).1 :=
      (key (Fin.sum_univ_one _) _).trans
        (congrArg (fun w : {_m : ℝ // ∑ _ : Fin 1, 1 = 1} ↦ w.1) h)
    rw [(P.e 1).symm_apply_apply u, (P.e 1).symm_apply_apply v] at h'
    exact h'
  have hmul (a b : ℝ) : f (a + b) = f a * f b := hmul' ⟨.ofAdd a, rfl⟩ ⟨.ofAdd b, rfl⟩
  have h0 : f 0 = 1 := congrArg (fun z : {_m : ℝ // 1 = 1} ↦ z.1) (P.map_one PUnit.unit)
  have hpos (a : ℝ) : 0 < f a := by
    have hsq : f a = f (a / 2) * f (a / 2) := by rw [← hmul, add_halves]
    have hne : f a ≠ 0 := fun h ↦ by
      have := hmul a (-a)
      rw [add_neg_cancel, h0, h, zero_mul] at this
      exact one_ne_zero this
    exact lt_of_le_of_ne (hsq ▸ mul_self_nonneg _) (Ne.symm hne)
  let y : (𝟭 TopCat.{0}).obj (TopCat.of ((ofMonoid ℝ).ops 1)) :=
    show {_m : ℝ // 1 = 1} from ⟨-1, rfl⟩
  have hneg : f (Multiplicative.toAdd ((P.e 1).symm y).1) = -1 :=
    (key rfl _).trans (congrArg (fun z : {_m : ℝ // 1 = 1} ↦ z.1) ((P.e 1).apply_symm_apply y))
  have := hpos (Multiplicative.toAdd ((P.e 1).symm y).1)
  rw [hneg] at this
  norm_num at this

/-- The additive monoid `(ℝ, +)` as a `Com`-space, `θ(∗; y₁, …, yₙ) = y₁ + ⋯ + yₙ`: a commutative
topological monoid is an algebra over the commutative operad (so `θ(∗) = 0`).
Catalogue: ht-con-free-algebra-over-an-operad. -/
noncomputable def realAddAlgebra : Algebra.{0, 0} Operad.comm.toUnreducedOperad where
  X := TopCat.of ℝ
  act _ y := ∑ i, (y i : ℝ)
  continuous_act _ := continuous_finsetSum _ fun i _ ↦ (continuous_apply i).comp continuous_snd
  act_one y := Fin.sum_univ_one (y · : Fin 1 → ℝ)
  act_comp js _ _ y := (finSigmaFinEquiv.sum_comp (y · : Fin (∑ i, js i) → ℝ)).symm.trans
    (Fintype.sum_sigma _)
  act_relabel e _ y := (e.sum_comp (y · : _ → ℝ)).symm

/-- Doubling `x ↦ 2x` is a map of `Com`-spaces `(ℝ, +) → (ℝ, +)`: `2 ∑ yᵢ = ∑ 2yᵢ`.
Catalogue: ht-con-free-algebra-over-an-operad. -/
noncomputable def realDoubleHom : Algebra.Hom realAddAlgebra realAddAlgebra where
  toFun := (⟨fun x : ℝ ↦ 2 * x, continuous_const_mul 2⟩ : C(ℝ, ℝ))
  map_act _ y := Finset.mul_sum (R := ℝ) Finset.univ y 2

/-- `C^δ`: the operad `C` with every `C(n)` given the discrete topology.
Catalogue: ht-con-pushforward-of-an-operad-along-a-strong-monoidal-functor. -/
def discretize (C : UnreducedOperad.{u}) : UnreducedOperad.{u} :=
  { C with
    top := fun _ ↦ ⊥
    continuous_relabel := fun _ ↦ continuous_bot
    continuous_comp := fun {k} js ↦ by
      let _ : ∀ n, TopologicalSpace (C.ops n) := fun _ ↦ ⊥
      have : ∀ n, DiscreteTopology (C.ops n) := fun _ ↦ ⟨rfl⟩
      exact continuous_of_discreteTopology }

/-- The pushforward of the operad `oℝ` of the multiplicative monoid `ℝ` along the discretization
functor `Top → Top`, `X ↦ X^δ` (strong monoidal for `×`): the operad `(oℝ)^δ = o(ℝ^δ)`.
Catalogue: ht-con-pushforward-of-an-operad-along-a-strong-monoidal-functor. -/
def discretePushforward :
    Pushforward (forget TopCat.{0} ⋙ TopCat.discrete) (ofMonoid ℝ) (discretize (ofMonoid ℝ)) where
  e _ := { toEquiv := Equiv.refl _, continuous_toFun := continuous_bot,
           continuous_invFun := continuous_bot }
  map_one _ := rfl
  map_relabel _ _ := rfl
  map_comp _ _ := rfl

end UnreducedOperad

namespace Operad

/-- Blumberg–Hill Remark 5.8: for a subgroup `H ≤ G` and `ρ : H → Σₙ`, the graph
`{(h, ρ h)} ≤ G × Σₙ` fixes a point of `Map(G, Σₙ)` (an `H`-equivariant `f : G → Σₙ`).
Catalogue: ht-def-barratt-eccles-operad. -/
theorem barrattEccles_graph_fixed {G : Type} [Group G] [Finite G] [TopologicalSpace G]
    [DiscreteTopology G] {n : ℕ} (H : Subgroup G) (ρ : H →* Equiv.Perm (Fin n)) :
    ∃ f : (barrattEccles G).ops n, ∀ h : H, (h : G) • (barrattEccles G).relabel (ρ h) f = f := by
  have hrel (σ τ : Equiv.Perm (Fin n)) : associative.relabel σ τ = σ * τ :=
    Equiv.Perm.ext_ofFn ((Equiv.Perm.ofFn_ofWord _ ((List.isWord_ofFn τ).map σ)).trans
      (by rw [List.map_ofFn]; rfl))
  let r : G → G := fun x ↦ (Quotient.mk (QuotientGroup.rightRel H) x).out
  have hr (x : G) : x * (r x)⁻¹ ∈ H :=
    (QuotientGroup.rightRel_apply).1 (Quotient.mk_out (s := QuotientGroup.rightRel H) x)
  have hr' (h : H) (x : G) : r (h * x) = r x :=
    congrArg Quotient.out (Quotient.sound (s := QuotientGroup.rightRel H)
      ((QuotientGroup.rightRel_apply).2 (by
        simp only [mul_inv_rev, mul_inv_cancel_left, inv_mem_iff, SetLike.coe_mem])))
  refine ⟨fun x ↦ ρ ⟨x * (r x)⁻¹, hr x⟩, fun h ↦ funext fun x ↦ ?_⟩
  change associative.relabel (ρ h) (ρ ⟨(h : G)⁻¹ * x * (r ((h : G)⁻¹ * x))⁻¹, hr _⟩) =
    ρ ⟨x * (r x)⁻¹, hr x⟩
  rw [hrel, ← map_mul]
  congr 1
  apply Subtype.ext
  have := hr' h⁻¹ x
  simp only [Subgroup.coe_inv] at this
  simp only [Subgroup.coe_mul, this, mul_assoc, mul_inv_cancel_left]

/-- Degenerate: for `G` trivial the Barratt–Eccles operad is arity-wise the associative operad:
`f ↦ f(1)` is a bijection `Map(1, Σₙ) → Σₙ` carrying relabelling and `γ` to those of `Σ_*`.
Catalogue: ht-def-barratt-eccles-operad. -/
theorem barrattEccles_unit (n : ℕ) :
    Function.Bijective (fun f : (barrattEccles Unit).ops n ↦ f ()) ∧
      (∀ {m : ℕ} (e : Fin m ≃ Fin n) (f : (barrattEccles Unit).ops m),
        (barrattEccles Unit).relabel e f () = associative.relabel e (f ())) ∧
      ∀ (js : Fin n → ℕ) (f : (barrattEccles Unit).ops n)
        (d : ∀ i, (barrattEccles Unit).ops (js i)),
        (barrattEccles Unit).comp js f d () = associative.comp js (f ()) fun i ↦ d i () :=
  ⟨(Equiv.funUnique Unit _).bijective, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- Each `Σₙ` acts freely on `Map(G, Σₙ)`. Catalogue: ht-def-barratt-eccles-operad. -/
theorem barrattEccles_isSigmaFree (G : Type) [Group G] [Finite G] [TopologicalSpace G]
    [DiscreteTopology G] : (barrattEccles G).toOperad.IsSigmaFree := by
  intro n g f hf
  have h1 : associative.relabel g (f 1) = f 1 := congrFun hf 1
  have h2 : g * f 1 = f 1 := (Equiv.Perm.ext_ofFn (by
    rw [Equiv.Perm.coe_mul, ← List.map_ofFn]
    exact (Equiv.Perm.ofFn_ofWord _ ((List.isWord_ofFn (f 1)).map g)).symm)).trans h1
  exact mul_right_cancel (h2.trans (one_mul _).symm)

/-- `Oₙ = i_*(Map(G, Σₙ))` is chaotic: exactly one morphism between any two objects.
Catalogue: ht-def-barratt-eccles-operad. -/
theorem barrattEcclesCat_chaotic (G : Type) [Group G] [Finite G] [TopologicalSpace G]
    [DiscreteTopology G] (n : ℕ) (a b : barrattEcclesCat G n) :
    Nonempty (a ⟶ b) ∧ Subsingleton (a ⟶ b) :=
  ⟨⟨⟨⟩⟩, ⟨fun _ _ ↦ rfl⟩⟩

/-- Any two objects of `Oₙ = i_*(Map(G, Σₙ))` are isomorphic (`Oₙ` is contractible).
Catalogue: ht-def-barratt-eccles-operad. -/
theorem barrattEcclesCat_iso (G : Type) [Group G] [Finite G] [TopologicalSpace G]
    [DiscreteTopology G] (n : ℕ) (a b : barrattEcclesCat G n) : Nonempty (a ≅ b) :=
  ⟨⟨⟨⟩, ⟨⟩, rfl, rfl⟩⟩

end Operad
