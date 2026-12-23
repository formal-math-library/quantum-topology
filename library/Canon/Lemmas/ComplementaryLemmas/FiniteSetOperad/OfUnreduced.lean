/-
Topological operads with numbered inputs have finite sets of inputs.
-/
import Canon.Lemmas.ComplementaryLemmas.FiniteSetOperad.Unreduced
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Operads with numbered inputs as operads with sets of inputs

Every topological operad with numbered inputs comes from one with a space of operations for every
finite set of inputs, up to isomorphism: the operations with the set of inputs `S` are those with as
many inputs as `S` has elements, for a numbering of `S`.

* `ComplementaryLemmas.FiniteSetOperad.ofUnreduced`: the operad with sets of inputs.
* `ComplementaryLemmas.FiniteSetOperad.toUnreducedOfUnreduced`: the isomorphism.
-/

open CategoryTheory

namespace ComplementaryLemmas.FiniteSetOperad

variable (P : UnreducedOperad.{0})

/-- Two composites in an operad with numbered inputs are equal up to relabelling when their
operations are. -/
theorem relabel_unreduced_comp {k k' n : ℕ} (e : Fin k ≃ Fin k') {js : Fin k → ℕ} {js' : Fin k' → ℕ}
    (τ : ∀ i, Fin (js i) ≃ Fin (js' (e i))) {x : P.ops k} {y : ∀ i, P.ops (js i)}
    {y' : ∀ i, P.ops (js' i)} (hy : ∀ i, y' (e i) = P.relabel (τ i) (y i))
    (a : Fin (∑ i, js i) ≃ Fin n) (b : Fin (∑ i, js' i) ≃ Fin n)
    (h : ∀ i l, a (finSigmaFinEquiv ⟨i, l⟩) = b (finSigmaFinEquiv ⟨e i, τ i l⟩)) :
    P.relabel a (P.comp js x y) = P.relabel b (P.comp js' (P.relabel e x) y') := by
  rw [P.comp_relabel_left, funext hy, P.comp_relabel_right, ← P.relabel_trans, ← P.relabel_trans]
  refine congrArg (fun q ↦ P.relabel q _) (Equiv.ext fun s ↦ ?_)
  obtain ⟨⟨i, l⟩, rfl⟩ := finSigmaFinEquiv.surjective s
  rw [h]
  simp

variable {S S' T T' U : Type} [Finite S] [Finite S'] [Finite T] [Finite T'] [Finite U]

/-- A numbering of a finite set. -/
noncomputable abbrev number (S : Type) [Finite S] : S ≃ Fin (Nat.card S) := Finite.equivFin S

theorem number_symm_number {p : S → Prop} (q : {s // p s}) :
    ((number {s // p s}).symm (number {s // p s} q)).1 = q.1 := by
  rw [Equiv.symm_apply_apply]

/-- The numbers of the elements of the fibres of a map, as numbers of elements. -/
noncomputable def fiberNumber (φ : S → T) :
    Fin (∑ i, Nat.card {s // φ s = (number T).symm i}) ≃ Fin (Nat.card S) :=
  finSigmaFinEquiv.symm.trans ((Equiv.sigmaCongrRight fun _ ↦ (number _).symm).trans
    ((Equiv.sigmaCongrLeft (β := fun t ↦ {s // φ s = t}) (number T).symm).trans
      ((Equiv.sigmaFiberEquiv φ).trans (number S))))

theorem fiberNumber_apply (φ : S → T) (i) (l : Fin (Nat.card {s // φ s = (number T).symm i})) :
    fiberNumber φ (finSigmaFinEquiv ⟨i, l⟩) = number S ((number _).symm l).1 := by
  rw [fiberNumber, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

/-- Relabelling the operations with as many inputs as a set has elements. -/
noncomputable def relabelNumbers (e : S ≃ T) : P.ops (Nat.card S) → P.ops (Nat.card T) :=
  P.relabel ((number S).symm.trans (e.trans (number T)))

/-- The composite along a map of finite sets. -/
noncomputable def compNumbers (φ : S → T) (x : P.ops (Nat.card T))
    (y : ∀ t, P.ops (Nat.card {s // φ s = t})) : P.ops (Nat.card S) :=
  P.relabel (fiberNumber φ) (P.comp _ x fun i ↦ y ((number T).symm i))

theorem relabelNumbers_trans (e : S ≃ T) (f : T ≃ U) (x : P.ops (Nat.card S)) :
    relabelNumbers P (e.trans f) x = relabelNumbers P f (relabelNumbers P e x) := by
  rw [relabelNumbers, relabelNumbers, relabelNumbers, ← P.relabel_trans]
  exact congrArg (fun q ↦ P.relabel q x) (Equiv.ext fun i ↦ by simp)

/-- The relabelling of a composite. -/
theorem relabelNumbers_compNumbers {φ : S → T} {φ' : S' → T'} (e : S ≃ S') (f : T ≃ T')
    (h : ∀ s, φ' (e s) = f (φ s)) (x : P.ops (Nat.card T))
    (y : ∀ t, P.ops (Nat.card {s // φ s = t})) :
    relabelNumbers P e (compNumbers P φ x y) = compNumbers P φ' (relabelNumbers P f x) fun t ↦
      relabelNumbers P (e.subtypeEquiv fun s ↦ by rw [h, f.eq_symm_apply]) (y (f.symm t)) := by
  rw [relabelNumbers, compNumbers, ← P.relabel_trans]
  refine relabel_unreduced_comp P _ (fun i ↦ (number _).symm.trans
    ((e.subtypeEquiv fun s ↦ ?_).trans (number _))) (fun i ↦ ?_) _ _ fun i l ↦ ?_
  · rw [h]
    simp
  · have key : ∀ t₁ t₂ t' (_ : t₁ = t₂) (h₁ : ∀ s, φ s = t₁ ↔ φ' (e s) = t')
        (h₂ : ∀ s, φ s = t₂ ↔ φ' (e s) = t'),
          relabelNumbers P (e.subtypeEquiv h₁ : _ ≃ {s // φ' s = t'}) (y t₁) =
            relabelNumbers P (e.subtypeEquiv h₂ : _ ≃ {s // φ' s = t'}) (y t₂) := by
      rintro _ _ _ rfl _ _
      rfl
    exact key _ _ _ (by simp) _ _
  · rw [Equiv.trans_apply, fiberNumber_apply, fiberNumber_apply, Equiv.trans_apply,
      Equiv.symm_apply_apply]
    exact congrArg (number S') (number_symm_number (e.subtypeEquiv _ ((number _).symm l))).symm

/-- The unit. -/
noncomputable def oneNumber : P.ops (Nat.card Unit) :=
  P.relabel ((Equiv.ofUnique (Fin 1) Unit).trans (number Unit)) P.one

/-- The unit is a left unit. -/
theorem compNumbers_one_left (x : P.ops (Nat.card S)) :
    compNumbers P (fun _ : S ↦ ()) (oneNumber P)
      (fun _ ↦ relabelNumbers P (Equiv.subtypeUnivEquiv fun _ ↦ rfl).symm x) = x := by
  let a : Fin (∑ _ : Fin 1, Nat.card S) ≃ Fin (Nat.card S) :=
    finSigmaFinEquiv.symm.trans (Equiv.uniqueSigma fun _ : Fin 1 ↦ Fin (Nat.card S))
  refine (relabel_unreduced_comp P _ (js := fun _ ↦ Nat.card S) (fun i ↦ (number S).symm.trans
    ((Equiv.subtypeUnivEquiv fun _ ↦ rfl).symm.trans (number _))) (y := fun _ ↦ x) (fun i ↦ rfl)
      a _ fun i l ↦ ?_).symm.trans ?_
  · rw [fiberNumber_apply]
    refine Eq.trans ?_ (congrArg (number S) (number_symm_number _).symm)
    have h : a (finSigmaFinEquiv ⟨i, l⟩) = l := by
      obtain rfl := Subsingleton.elim i default
      rw [Equiv.trans_apply, Equiv.symm_apply_apply, ← Equiv.eq_symm_apply]
      rfl
    exact h.trans ((number S).apply_symm_apply l).symm
  · rw [P.one_comp, ← P.relabel_trans]
    refine (congrArg (fun q ↦ P.relabel q x) (Equiv.ext fun s ↦ ?_)).trans (P.relabel_refl x)
    rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply,
      Equiv.apply_symm_apply, Equiv.refl_apply]

/-- The unit is a right unit. -/
theorem compNumbers_one_right (x : P.ops (Nat.card S)) :
    compNumbers P (fun s : S ↦ s) x
      (fun s ↦ relabelNumbers P (Equiv.ofUnique Unit {t // t = s}) (oneNumber P)) = x := by
  let a : Fin (∑ _ : Fin (Nat.card S), 1) ≃ Fin (Nat.card S) :=
    finSigmaFinEquiv.symm.trans (Equiv.sigmaUnique (Fin (Nat.card S)) fun _ ↦ Fin 1)
  have h := relabel_unreduced_comp P (Equiv.refl _) (js := fun _ ↦ 1)
    (js' := fun i ↦ Nat.card {t : S // t = (number S).symm i})
    (fun i ↦ (Equiv.ofUnique (Fin 1) _).trans (number _)) (x := x) (y := fun _ ↦ P.one)
    (y' := fun i ↦ relabelNumbers P (Equiv.ofUnique Unit {t // t = (number S).symm i})
      (oneNumber P))
    (fun i ↦ by
      rw [relabelNumbers, oneNumber, ← P.relabel_trans]
      exact congrArg (fun q ↦ P.relabel q P.one) (Equiv.ext fun i ↦ by simp; rfl)) a
    (fiberNumber _) fun i l ↦ by
      rw [fiberNumber_apply]
      refine Eq.trans ?_ (congrArg (number S) (number_symm_number _).symm)
      have h : a (finSigmaFinEquiv ⟨i, l⟩) = i := by
        rw [Equiv.trans_apply, Equiv.symm_apply_apply]
        rfl
      refine h.trans (((congrArg (number S) ?_).trans ((number S).apply_symm_apply i)).symm)
      exact Subtype.property (p := fun t ↦ t = (number S).symm i) _
  rw [P.relabel_refl, P.comp_one, ← P.relabel_trans] at h
  refine h.symm.trans ?_
  refine (congrArg (fun q ↦ P.relabel q x) (Equiv.ext fun s ↦ ?_)).trans (P.relabel_refl x)
  simp [a]

/-- The composition is associative. -/
theorem compNumbers_assoc (φ : S → T) (ψ : T → U) (z : P.ops (Nat.card U))
    (y : ∀ u, P.ops (Nat.card {t // ψ t = u})) (x : ∀ t, P.ops (Nat.card {s // φ s = t})) :
    compNumbers P φ (compNumbers P ψ z y) x = compNumbers P (fun s ↦ ψ (φ s)) z fun u ↦
      compNumbers P (T := {t // ψ t = u}) (fun s : {s // ψ (φ s) = u} ↦ ⟨φ s.1, s.2⟩) (y u) fun t ↦
        relabelNumbers P (TopCat.OperadData.fiberEquiv φ ψ t) (x t.1) := by
  have e (i) (l : Fin (Nat.card {t // ψ t = (number U).symm i})) :
      (number T).symm (fiberNumber ψ (finSigmaFinEquiv ⟨i, l⟩)) = ((number _).symm l).1 := by
    rw [fiberNumber_apply, Equiv.symm_apply_apply]
  rw [compNumbers, compNumbers, P.comp_relabel_left, ← P.relabel_trans, P.comp_assoc,
    ← P.relabel_trans]
  let r (i) (s : {s // ψ (φ s) = (number U).symm i}) : {t // ψ t = (number U).symm i} :=
    ⟨φ s.1, s.2⟩
  let g i l : {s // φ s = (number T).symm (fiberNumber ψ (finSigmaFinEquiv ⟨i, l⟩))} ≃
      {s // r i s = (number {t // ψ t = (number U).symm i}).symm l} :=
    (Equiv.subtypeEquivRight fun s ↦ by rw [e i l]).trans (TopCat.OperadData.fiberEquiv φ ψ _)
  let σ i l := (number _).symm.trans ((g i l).trans (number _))
  let τ i := finSigmaFinEquiv.symm.trans ((Equiv.sigmaCongrRight (σ i)).trans
    (finSigmaFinEquiv.trans (fiberNumber (r i))))
  refine (relabel_unreduced_comp P (Equiv.refl _) τ (y' := fun i ↦ compNumbers P (r i) (y _) fun t ↦
    relabelNumbers P (TopCat.OperadData.fiberEquiv φ ψ t) (x t.1)) (fun i ↦ ?_) _
      (fiberNumber fun s ↦ ψ (φ s)) fun i q ↦ ?_).trans ?_
  · have h := relabel_unreduced_comp P (Equiv.refl _) (σ i) (x := y ((number U).symm i))
      (y := fun l ↦ x ((number T).symm (fiberNumber ψ (finSigmaFinEquiv ⟨i, l⟩))))
      (y' := fun l ↦ relabelNumbers P (TopCat.OperadData.fiberEquiv φ ψ ((number _).symm l))
        (x ((number _).symm l).1)) (fun l ↦ ?_) (τ i) (fiberNumber (r i)) fun l m ↦ ?_
    · rw [P.relabel_refl] at h
      exact h.symm
    · have key : ∀ t₁ t₂ (h : t₁ = t₂) (f : {s // φ s = t₂} ≃ {s // r i s = (number _).symm l}),
          relabelNumbers P f (x t₂) = relabelNumbers P
            ((Equiv.subtypeEquivRight fun s ↦ by rw [h]).trans f) (x t₁) := by
        rintro _ _ rfl f
        rfl
      exact key _ _ (e i l) _
    · rw [Equiv.trans_apply, Equiv.symm_apply_apply]
      rfl
  · obtain ⟨⟨l, m⟩, rfl⟩ := finSigmaFinEquiv.surjective q
    have hτ : τ i (finSigmaFinEquiv ⟨l, m⟩) =
        fiberNumber (r i) (finSigmaFinEquiv ⟨l, σ i l m⟩) := by
      rw [Equiv.trans_apply, Equiv.symm_apply_apply]
      rfl
    have h₁ : fiberNumber (fun s ↦ ψ (φ s)) (finSigmaFinEquiv ⟨i, τ i (finSigmaFinEquiv ⟨l, m⟩)⟩) =
        number S ((number _).symm m).1 := by
      rw [hτ, fiberNumber_apply, fiberNumber_apply, number_symm_number]
      exact congrArg (fun s ↦ number S s.1) (number_symm_number (g i l ((number _).symm m)))
    refine Eq.trans ?_ h₁.symm
    rw [← fiberNumber_apply]
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sigmaCongrRight_apply]
    rfl
  · rw [P.relabel_refl]
    rfl

/-- The operad with sets of inputs that an operad with numbered inputs defines. -/
noncomputable def ofUnreduced : TopCat.OperadData where
  ops S _ := TopCat.of (P.ops (Nat.card S))
  relabel e := ⟨relabelNumbers P e, P.continuous_relabel _⟩
  one := oneNumber P
  comp φ x y := compNumbers P φ x y
  continuous_comp {S T _ _} φ := (P.continuous_relabel _).comp
    ((P.continuous_comp fun i ↦ Nat.card {s // φ s = (number T).symm i}).comp
      (continuous_fst.prodMk (continuous_pi fun i ↦
        (continuous_apply ((number T).symm i)).comp continuous_snd)))
  relabel_refl x := by
    refine (congrArg (fun q ↦ P.relabel q x) (Equiv.ext fun s ↦ ?_)).trans (P.relabel_refl x)
    simp
  relabel_trans e f x := relabelNumbers_trans P e f x
  relabel_comp e f h x y := relabelNumbers_compNumbers P e f h x y
  one_comp x := compNumbers_one_left P x
  comp_one x := compNumbers_one_right P x
  comp_assoc φ ψ z y x := compNumbers_assoc P φ ψ z y x

/-- The summand with an index equal to `t`, as a fibre. -/
def fiberFstOf {A : T → Type} {i t : T} (h : i = t) : A i ≃ {s : Σ t, A t // s.1 = t} :=
  (fiberFst i).trans (Equiv.subtypeEquivRight (q := fun s : Σ t, A t ↦ s.1 = t) fun s ↦ by rw [h])

/-- The morphism from an operad with numbered inputs to the one of its operad with sets of
inputs. -/
noncomputable def toUnreducedOfUnreduced : UnreducedOperad.Hom P (toUnreduced (ofUnreduced P)) where
  app n := ⟨P.relabel (number (Fin n)), P.continuous_relabel _⟩
  map_one := by
    change _ = P.relabel _ (P.relabel _ P.one)
    rw [← P.relabel_trans]
    exact congrArg (fun q ↦ P.relabel q P.one) (Equiv.ext fun i ↦ by
      simpa using Subsingleton.elim i _)
  map_relabel e c := by
    change P.relabel _ (P.relabel _ _) = P.relabel _ (P.relabel _ _)
    rw [← P.relabel_trans, ← P.relabel_trans]
    exact congrArg (fun q ↦ P.relabel q c) (Equiv.ext fun i ↦ by simp)
  map_comp {k} js c d := by
    let g i := fiberFstOf (A := fun i ↦ Fin (js i)) ((number (Fin k)).symm_apply_apply i).symm
    have h := relabel_unreduced_comp P (number (Fin k)) (js := js)
      (js' := fun i ↦ Nat.card {s : Σ i, Fin (js i) // s.1 = (number (Fin k)).symm i})
      (fun i ↦ (g i).trans (number _)) (x := c) (y := d)
      (y' := fun i ↦ relabelNumbers P (fiberFst _)
        (P.relabel (number (Fin _)) (d ((number (Fin _)).symm i)))) (fun i ↦ ?_)
      (number (Fin (∑ i, js i))) ((fiberNumber Sigma.fst).trans ((number _).symm.trans
        (finSigmaFinEquiv.trans (number _)))) fun i l ↦ ?_
    · refine h.trans ?_
      rw [P.relabel_trans]
      rfl
    · have key : ∀ t (h : i = t), relabelNumbers P (fiberFst t) (P.relabel (number _) (d t)) =
          P.relabel ((fiberFstOf (A := fun i ↦ Fin (js i)) h).trans (number _)) (d i) := by
        rintro _ rfl
        rw [relabelNumbers, ← P.relabel_trans]
        exact congrArg (fun q ↦ P.relabel q (d i)) (Equiv.ext fun l ↦ by
          rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
          rfl)
      exact key _ ((number (Fin k)).symm_apply_apply i).symm
    · rw [Equiv.trans_apply, fiberNumber_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
      exact congrArg (fun s ↦ number _ (finSigmaFinEquiv s)) (number_symm_number (g i l)).symm

/-- **Every operad with numbered inputs comes from one with sets of inputs**: this morphism is an
isomorphism. -/
theorem isHomeomorph_toUnreducedOfUnreduced (n : ℕ) :
    IsHomeomorph ((toUnreducedOfUnreduced P).app n) :=
  let e := number (Fin n)
  Homeomorph.isHomeomorph
    { toFun := P.relabel e
      invFun := P.relabel e.symm
      left_inv x := by rw [← P.relabel_trans, e.self_trans_symm, P.relabel_refl]
      right_inv x := by rw [← P.relabel_trans, e.symm_trans_self, P.relabel_refl]
      continuous_toFun := P.continuous_relabel e
      continuous_invFun := P.continuous_relabel e.symm }

end ComplementaryLemmas.FiniteSetOperad
