import Canon.AlgebraicTopology.Operad.SymmetricSequence

open CategoryTheory SigmaObject

namespace SigmaObject.Sanity

/-- The constant Σ-object `n ↦ A` with the trivial action. -/
def constSeq (A : Type) [TopologicalSpace A] : SigmaObject.{0} where
  obj _ := A
  relabel _ := id
  continuous_relabel _ := continuous_id
  relabel_refl _ := rfl
  relabel_trans _ _ _ := rfl

/-- The Σ-object `n ↦ Aⁿ`, `Σₙ` permuting the coordinates. -/
def powSeq (A : Type) [TopologicalSpace A] : SigmaObject.{0} where
  obj n := Fin n → A
  relabel e f := f ∘ e.symm
  continuous_relabel e := continuous_pi fun i ↦ continuous_apply (e.symm i)
  relabel_refl _ := rfl
  relabel_trans _ _ _ := rfl

/-- A point in arity `r`, empty in every other arity. -/
def pointAt (r : ℕ) : SigmaObject.{0} where
  obj n := {_x : PUnit.{1} // n = r}
  relabel e x := ⟨x.1, (Fin.equiv_iff_eq.mp ⟨e⟩).symm.trans x.2⟩
  continuous_relabel _ := continuous_of_discreteTopology
  relabel_refl _ := rfl
  relabel_trans _ _ _ := rfl

/-- Negating every coordinate, a map of Σ-objects `Bool^• → Bool^•`. -/
def negPow : powSeq Bool ⟶ powSeq Bool :=
  ⟨fun _ ↦ ⟨fun f i ↦ !f i, continuous_pi fun i ↦
    (continuous_of_discreteTopology (f := not)).comp (continuous_apply i)⟩, fun _ _ ↦ rfl⟩

/-- Relabelling along `e` and then along `e⁻¹` is the identity (the relabellings form an action). -/
theorem relabel_symm_relabel (C : SigmaObject.{0}) {m n : ℕ} (e : Fin m ≃ Fin n) (c : C.obj m) :
    C.relabel e.symm (C.relabel e c) = c := by
  rw [← C.relabel_trans, Equiv.self_trans_symm, C.relabel_refl]

/-- The Σ-object of the endomorphism operad acts by `(fσ)(y) = f(σy)`. -/
theorem toSigmaObject_end_relabel (X : Type) [TopologicalSpace X] [LocallyCompactSpace X]
    {m n : ℕ} (e : Fin m ≃ Fin n) (f : C(Fin m → X, X)) (y : Fin n → X) :
    (show C(Fin n → X, X) from (UnreducedOperad.End X).toSigmaObject.relabel e f) y = f (y ∘ e) :=
  rfl

/-- Not every Σ-object is an operad's: `pointAt 2` is empty in arity `1`, where an operad has
its unit. -/
theorem not_exists_operad_ops_eq_pointAt_two :
    ¬ ∃ C : UnreducedOperad.{0}, ∀ n, C.ops n = (pointAt 2).obj n := by
  rintro ⟨C, h⟩
  exact absurd (cast (h 1) C.one).2 (by decide)

/-- `I[n]` is empty for `n ≠ 1`. -/
theorem unit_obj_isEmpty {n : ℕ} (h : n ≠ 1) : IsEmpty (unit.{0}.obj n) :=
  ⟨fun x ↦ h (Subtype.property x)⟩

/-- `F_I(X) ≅ X`: `x ↦ [∗; x]` is a bijection `X → F_I(X)`. -/
theorem analytic_unit_bijective (X : TopCat.{0}) :
    Function.Bijective fun x : X ↦ analyticMk unit (⟨⟨⟩, rfl⟩ : unit.obj 1) (fun _ ↦ x) := by
  refine ⟨fun x x' h ↦ ?_, fun z ↦ ?_⟩
  · let g : (analytic.obj unit).obj X → X := Quot.lift
      (fun a ↦ a.2.2 ⟨0, by have h : a.1 = 1 := Subtype.property a.2.1; omega⟩) (by
        rintro ⟨n, ⟨⟨⟩, hn⟩, y⟩ ⟨m, ⟨⟨⟩, hm⟩, y'⟩ ⟨e, -, h'⟩
        subst hn hm
        dsimp only at h' ⊢
        rw [h']
        exact congrArg y (Subsingleton.elim _ _))
    exact congrArg g h
  · induction z using Quot.ind with
    | mk a =>
      obtain ⟨n, ⟨⟨⟩, rfl⟩, y⟩ := a
      exact ⟨y 0, congrArg (analyticMk unit _) (funext fun i ↦ congrArg y (Subsingleton.elim _ _))⟩

/-- `F_C(∅)` is nonempty exactly when `C[0]` is (the `n = 0` summand `C[0] × ∅⁰`). -/
theorem analytic_obj_empty_nonempty_iff (C : SigmaObject.{0}) :
    Nonempty ((analytic.obj C).obj (TopCat.of PEmpty.{1})) ↔ Nonempty (C.obj 0) := by
  refine ⟨fun ⟨z⟩ ↦ ?_, fun ⟨c⟩ ↦ ⟨analyticMk C (n := 0) c Fin.elim0⟩⟩
  induction z using Quot.ind with
  | mk a =>
    obtain ⟨n, c, y⟩ := a
    cases n with
    | zero => exact ⟨c⟩
    | succ n => exact (y 0).elim

/-- For the commutative Σ-object, `F(X) = ⊔ Xⁿ/Σₙ`: `[∗; (t, f)] = [∗; (f, t)]` in `F(Bool)`. -/
theorem analytic_constSeq_swap :
    analyticMk (constSeq PUnit) (X := TopCat.of Bool) PUnit.unit ![true, false] =
      analyticMk (constSeq PUnit) PUnit.unit ![false, true] :=
  Quot.sound ⟨Equiv.swap 0 1, rfl, by funext i; fin_cases i <;> rfl⟩

/-- The coefficients are permuted too: `[(t, f); (∗, ∗)] = [(f, t); (∗, ∗)]` in `F_{Bool^•}(∗)`. -/
theorem analytic_powSeq_swap :
    analyticMk (powSeq Bool) (X := TopCat.of PUnit.{1}) ![true, false] (fun _ ↦ PUnit.unit) =
      analyticMk (powSeq Bool) ![false, true] (fun _ ↦ PUnit.unit) :=
  Quot.sound ⟨Equiv.swap 0 1, by funext i; fin_cases i <;> rfl, rfl⟩

/-- The image `ρ(Fin m) ⊆ Fin d` of the first block, an invariant of `[c, d; ρ]`. -/
def firstBlock {C D : SigmaObject.{0}} {d : ℕ} : (C.tensor D).obj d → Set (Fin d) :=
  Quot.lift (fun a ↦ Set.range fun i : Fin a.1.1.1 ↦ a.1.2 (finSumFinEquiv (Sum.inl i))) (by
    rintro ⟨⟨⟨m', n'⟩, ρ⟩, q⟩ ⟨⟨⟨m, n⟩, ρ'⟩, p⟩ ⟨e, ⟨f, g, he, -⟩, hρ⟩
    dsimp only at hρ he ⊢
    simp only [hρ, he, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
      Sum.map_inl]
    exact (f.surjective.range_comp fun i ↦ ρ (finSumFinEquiv (Sum.inl i))).symm)

/-- `(C ⊗ D)[2]` is not quotiented by all of `Σ₂`: for `m = n = 1` the two shuffles differ. -/
theorem tensor_constSeq_ne :
    tensorMk (C := constSeq PUnit) (D := constSeq PUnit) (m := 1) (n := 1) PUnit.unit PUnit.unit
      (Equiv.refl (Fin 2)) ≠ tensorMk (m := 1) (n := 1) PUnit.unit PUnit.unit (Equiv.swap 0 1) := by
  intro h
  have h0 : (0 : Fin 2) ∈ firstBlock (tensorMk (C := constSeq PUnit) (D := constSeq PUnit)
      (m := 1) (n := 1) PUnit.unit PUnit.unit (Equiv.refl (Fin 2))) := ⟨0, rfl⟩
  rw [h] at h0
  obtain ⟨i, hi⟩ := h0
  fin_cases i
  exact absurd hi (by decide)

/-- `(C ⊗ D)[2]` is quotiented by `Σ₂ × Σ₀`: for `m = 2` the two orderings agree. -/
theorem tensor_constSeq_eq :
    tensorMk (C := constSeq PUnit) (D := constSeq PUnit) (m := 2) (n := 0) PUnit.unit PUnit.unit
      (Equiv.refl (Fin 2)) = tensorMk (m := 2) (n := 0) PUnit.unit PUnit.unit (Equiv.swap 0 1) :=
  Quot.sound ⟨_, ⟨Equiv.swap 0 1, Equiv.refl _, rfl, rfl⟩, by ext i; fin_cases i <;> rfl⟩

/-- `C ∘ D` is `C` outside: `(Comm ∘ P₂)[1] = ∅`, all blocks of `P₂` having size `2`. -/
theorem composition_isEmpty : IsEmpty (((constSeq PUnit).composition (pointAt 2)).obj 1) := by
  refine ⟨fun z ↦ ?_⟩
  induction z using Quot.ind with
  | mk a =>
    obtain ⟨⟨⟨k, js⟩, ρ⟩, c, d⟩ := a
    have hjs : ∀ i, js i = 2 := fun i ↦ Subtype.property (d i)
    have h1 : ∑ i, js i = 1 := Fin.equiv_iff_eq.mp ⟨ρ⟩
    simp only [hjs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    omega

/-- … while `(P₂ ∘ Comm)[1] ≠ ∅`: `[∗; ∗, ∗]` with blocks of sizes `1, 0`. -/
theorem composition_nonempty : Nonempty (((pointAt 2).composition (constSeq PUnit)).obj 1) :=
  ⟨compositionMk ![1, 0] (⟨⟨⟩, rfl⟩ : {_x : PUnit.{1} // 2 = 2})
    (fun _ ↦ PUnit.unit) (finCongr (by simp only [Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]))⟩

/-- `Σₖ` acts on the outer coefficient: `[(t, f); ∗, ∗] = [(f, t); ∗, ∗]` in
`(Bool^• ∘ Comm)[0]`. -/
theorem composition_outer_swap (ρ ρ' : Fin (∑ _ : Fin 2, 0) ≃ Fin 0) :
    compositionMk (C := powSeq Bool) (D := constSeq PUnit) (fun _ : Fin 2 ↦ 0) ![true, false]
      (fun _ ↦ PUnit.unit) ρ =
      compositionMk (fun _ : Fin 2 ↦ 0) ![false, true] (fun _ ↦ PUnit.unit) ρ' :=
  Quot.sound ⟨_, ⟨Equiv.swap 0 1, fun _ ↦ Equiv.refl _, rfl,
    by funext i; fin_cases i <;> rfl, fun _ ↦ rfl⟩, Equiv.ext fun x ↦ absurd x.2
      (by simp only [Finset.sum_const_zero, Nat.not_lt_zero, not_false_eq_true])⟩

/-- `Σ_{i₁}` acts on the inner coefficients: `[∗; (t, f)] = [∗; (f, t)] · ρ'` for some `ρ'`. -/
theorem composition_inner_swap :
    ∃ ρ' : Fin (∑ _ : Fin 1, 2) ≃ Fin (∑ _ : Fin 1, 2),
      compositionMk (C := constSeq PUnit) (D := powSeq Bool) (fun _ : Fin 1 ↦ 2) PUnit.unit
        (fun _ ↦ ![true, false]) (Equiv.refl _) =
      compositionMk (fun _ : Fin 1 ↦ 2) PUnit.unit (fun _ ↦ ![false, true]) ρ' :=
  ⟨(finSigmaFinEquiv.symm.trans ((Equiv.sigmaCongr (β₂ := fun _ : Fin 1 ↦ Fin 2)
      (Equiv.refl (Fin 1)) fun _ ↦ Equiv.swap 0 1).trans finSigmaFinEquiv)).trans (Equiv.refl _),
    Quot.sound ⟨_, ⟨Equiv.refl _, fun _ ↦ Equiv.swap 0 1, rfl, rfl,
    fun _ ↦ by funext i; fin_cases i <;> rfl⟩, rfl⟩⟩

/-- The action of `∘` on maps is `[c; d₁, …, dₖ; ρ] ↦ [φ c; ψ d₁, …, ψ dₖ; ρ]` on generators:
for the coordinate negation of `Bool^•`, `[(t, f); (t), (f); ρ] ↦ [(f, t); (f), (t); ρ]`. -/
theorem compositionMap_compositionMk {n : ℕ} (ρ : Fin (∑ _ : Fin 2, 1) ≃ Fin n) :
    (compositionMap negPow negPow).app n
      (compositionMk (fun _ : Fin 2 ↦ 1) ![true, false] ![![true], ![false]] ρ) =
      compositionMk (fun _ : Fin 2 ↦ 1) ![false, true] ![![false], ![true]] ρ :=
  congrArg₂ (fun c d ↦ compositionMk (C := powSeq Bool) (D := powSeq Bool) (fun _ : Fin 2 ↦ 1)
    c d ρ) (by funext i; fin_cases i <;> rfl) (by funext i j; fin_cases i <;> fin_cases j <;> rfl)

/-- `∘` preserves identities: `𝟙 C ∘ 𝟙 D = 𝟙 (C ∘ D)`. -/
theorem compositionMap_id (C D : SigmaObject.{0}) :
    compositionMap (𝟙 C) (𝟙 D) = 𝟙 (C.composition D) :=
  Hom.ext <| funext fun _ ↦ ContinuousMap.ext fun x ↦ by induction x using Quot.ind; rfl

/-- `∘` preserves composition: `(φ ≫ φ') ∘ (ψ ≫ ψ') = (φ ∘ ψ) ≫ (φ' ∘ ψ')`. -/
theorem compositionMap_comp {C C' C'' D D' D'' : SigmaObject.{0}} (φ : C ⟶ C') (φ' : C' ⟶ C'')
    (ψ : D ⟶ D') (ψ' : D' ⟶ D'') :
    compositionMap (φ ≫ φ') (ψ ≫ ψ') = compositionMap φ ψ ≫ compositionMap φ' ψ' :=
  Hom.ext <| funext fun _ ↦ ContinuousMap.ext fun x ↦ by induction x using Quot.ind; rfl

/-- The one-point Σ-object (the commutative operad) is a `∘`-monoid. -/
theorem compMonoid_constSeq_punit : Nonempty (constSeq PUnit).CompMonoid :=
  ⟨{ one := ⟨fun _ ↦ ContinuousMap.const _ PUnit.unit, fun _ _ ↦ rfl⟩
     mul := ⟨fun _ ↦ ContinuousMap.const _ PUnit.unit, fun _ _ ↦ rfl⟩
     one_mul _ := rfl
     mul_one _ := rfl
     mul_assoc _ _ _ _ _ := rfl }⟩

/-- A Σ-object empty in arity `1` carries no `∘`-monoid (no unit `I → C`). -/
theorem compMonoid_pointAt_two_isEmpty : IsEmpty (pointAt 2).CompMonoid :=
  ⟨fun M ↦ absurd (Subtype.property (M.one.app 1 (⟨⟨⟩, rfl⟩ : {_x : PUnit.{1} // 1 = 1})))
    (by decide)⟩

/-- The unit law fails for the constantly-`false` multiplication on `n ↦ Bool`. -/
theorem compMonoid_mul_ne_const (M : (constSeq Bool).CompMonoid) :
    ¬ ∀ n x, M.mul.app n x = false := by
  intro h
  have := M.one_mul (j := 0) true
  rw [h] at this
  exact Bool.false_ne_true this

/-- The `∘`-monoid on the one-point Σ-object (the commutative operad). -/
def commMonoid : (constSeq PUnit).CompMonoid where
  one := ⟨fun _ ↦ ContinuousMap.const _ PUnit.unit, fun _ _ ↦ rfl⟩
  mul := ⟨fun _ ↦ ContinuousMap.const _ PUnit.unit, fun _ _ ↦ rfl⟩
  one_mul _ := rfl
  mul_one _ := rfl
  mul_assoc _ _ _ _ _ := rfl

instance (n : ℕ) : DiscreteTopology ((constSeq Bool).obj n) :=
  inferInstanceAs (DiscreteTopology Bool)

/-- `d₁ ∧ ⋯ ∧ dₖ`. -/
def allTrue {k : ℕ} (d : Fin k → Bool) : Bool :=
  decide (∀ i, d i = true)

/-- The `∘`-monoid on `n ↦ Bool` with `η = t` and `γ(c; d₁, …, dₖ) = c ∧ d₁ ∧ ⋯ ∧ dₖ`. -/
def andMonoid : (constSeq Bool).CompMonoid where
  one := ⟨fun _ ↦ ContinuousMap.const _ true, fun _ _ ↦ rfl⟩
  mul := ⟨fun _ ↦ ⟨Quot.lift (fun a ↦ (a.2.1 : Bool) && allTrue a.2.2) (by
      rintro ⟨⟨⟨k, js⟩, ρ⟩, c, d⟩ ⟨⟨⟨k', js'⟩, ρ'⟩, c', d'⟩ ⟨e, ⟨f, τ, -, h1, h2⟩, -⟩
      change c = c' at h1
      change ∀ i, d (f i) = d' i at h2
      have : (∀ i, d i = true) ↔ ∀ i, d' i = true :=
        ⟨fun h i ↦ (h2 i).symm.trans (h _), fun h i ↦ by
          obtain ⟨j, rfl⟩ := f.surjective i; exact (h2 j).trans (h j)⟩
      change (c && allTrue d) = (c' && allTrue d')
      rw [h1]
      exact congrArg (c' && ·) (decide_eq_decide.mpr this)),
    continuous_quot_lift _ continuous_of_discreteTopology⟩, fun _ x ↦ by
      induction x using Quot.ind; rfl⟩
  one_mul c := by
    change (true && allTrue fun _ : Fin 1 ↦ c) = c
    cases c <;> rfl
  mul_one c := by
    change (c && allTrue fun _ : Fin _ ↦ true) = c
    simp only [allTrue, implies_true, decide_true]
    exact Bool.and_true c
  mul_assoc js ls c d e := by
    change ((c && allTrue d) && allTrue e) =
      (c && allTrue fun i ↦ d i && allTrue fun l ↦ e (finSigmaFinEquiv ⟨i, l⟩))
    revert c d e
    intro (c : Bool) (d : ∀ i, Bool) (e : ∀ m, Bool)
    rw [Bool.eq_iff_iff]
    simp only [allTrue, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hc, hd⟩, he⟩
      exact ⟨hc, fun i ↦ ⟨hd i, fun l ↦ he _⟩⟩
    · rintro ⟨hc, h⟩
      refine ⟨⟨hc, fun i ↦ (h i).1⟩, fun m ↦ ?_⟩
      obtain ⟨⟨i, l⟩, rfl⟩ := finSigmaFinEquiv.surjective m
      exact (h i).2 l

/-- The Σ-map `∗ ↦ b` from the one-point Σ-object to `n ↦ Bool`. -/
def constMap (b : Bool) : constSeq PUnit ⟶ constSeq Bool :=
  ⟨fun _ ↦ ContinuousMap.const _ b, fun _ _ ↦ rfl⟩

/-- `∗ ↦ t` is a map of `∘`-monoids `Comm → (Bool, ∧)` in the category of `∘`-monoids. -/
theorem compMonoidHom_constMap_true :
    ∃ f : (⟨_, commMonoid⟩ : CompMonoidCat) ⟶ ⟨_, andMonoid⟩,
      CompMonoid.Hom.hom f = constMap true :=
  ⟨⟨constMap true, rfl, Hom.ext <| funext fun _ ↦ ContinuousMap.ext fun x ↦ by
    induction x using Quot.ind
    change true = (true && allTrue fun _ ↦ true)
    simp only [allTrue, implies_true, decide_true, Bool.and_self]⟩, rfl⟩

/-- `∗ ↦ f` is a Σ-map commuting with `μ` but not with `η`, so it is no map of `∘`-monoids. -/
theorem compMonoidHom_constMap_false :
    ¬ ∃ f : CompMonoid.Hom commMonoid andMonoid, f.hom = constMap false := by
  rintro ⟨f, hf⟩
  have := congrArg (fun φ ↦ Hom.app φ 1 (⟨⟨⟩, rfl⟩ : unit.obj 1)) f.one_hom
  rw [hf] at this
  exact Bool.false_ne_true this

end SigmaObject.Sanity
