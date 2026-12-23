import Canon.Lemmas.ComplementaryLemmas.SymmetricPairing.InjectionAction
import Canon.Lemmas.ComplementaryLemmas.SymmetricPairing.ProductLoop
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# The pairing of naive homotopy groups under a multimorphism

A multimorphism `b : (X¹, …, Xʳ) → Z` of symmetric spectra and an injection `φ : ℕ × {1, …, r} → ℕ`
give a multilinear map `π̂_{k₁}X¹ × ⋯ × π̂_{kᵣ}Xʳ → π̂_{k₁ + ⋯ + kᵣ}Z`.

## Main definitions

* `ComplementaryLemmas.Multimorphism.pairing`: this map.
-/

open OnePoint SymmetricSpectrum

noncomputable section

universe u

namespace ComplementaryLemmas

/-- An injection of the first `n` numbers extends to one of all numbers. -/
theorem exists_injectionMonoid {n : ℕ} (g : Fin n → ℕ) (hg : Function.Injective g) :
    ∃ f : InjectionMonoid, ∀ j, f.1 (j : Fin n) = g j := by
  let N := (Finset.univ.sup g) + 1
  refine ⟨⟨fun j => if h : j < n then g ⟨j, h⟩ else N + j, fun i j h => ?_⟩, fun j => dif_pos j.2⟩
  have hN : ∀ i, g i < N := fun i => Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))
  change dite _ _ _ = dite _ _ _ at h
  split_ifs at h with hi hj hj
  · exact congrArg Fin.val (hg h)
  · have := hN ⟨i, hi⟩
    omega
  · have := hN ⟨j, hj⟩
    omega
  · omega

/-- The action of an injection on the class of a loop depends on its values on the coordinates of
the level. -/
theorem injectionRep_congr {X : SymmetricSpectrum.{u}} {k : ℤ} (p : LoopRep X k)
    {f f' : InjectionMonoid} (h : ∀ j : Fin p.level, f.1 j = f'.1 j) :
    injectionRep X k f p.cls = injectionRep X k f' p.cls := by
  obtain ⟨m, g, hg⟩ := LoopRep.exists_agrees f p.level
  rw [injectionRep_cls f p m g fun j => hg (Fin.castAdd m j) j.2,
    injectionRep_cls f' p m g fun j => (hg (Fin.castAdd m j) j.2).trans (h j)]

/-- A permutation of the level coordinates acts on the class of a loop through the injections that
extend it, up to its sign. -/
theorem LoopRep.cls_perm {X : SymmetricSpectrum.{u}} {k : ℤ} (p : LoopRep X k)
    (β : Equiv.Perm (Fin p.level)) (g : InjectionMonoid) (hg : ∀ j, g.1 (j : Fin p.level) = β j) :
    (p.perm β).cls = ((Equiv.Perm.sign β : ℤˣ) : ℤ) • injectionRep X k g p.cls := by
  rw [injectionRep_cls g p 0 β fun j => (hg j).symm, smul_smul, ← Units.val_mul]
  exact ((congrArg (fun u : ℤˣ => (u : ℤ) • (p.perm β).cls) (Int.units_mul_self _)).trans
    (one_smul ℤ _)).symm

namespace Multimorphism

variable {r : ℕ} {X : Fin r → SymmetricSpectrum.{u}} {Z : SymmetricSpectrum.{u}}
  (b : Multimorphism X Z) (φ : ℕ × Fin r ↪ ℕ) {k : Fin r → ℤ}

/-- There is an injection of `ℕ` that puts the places of `r` blocks of lengths `dᵢ` in the order of
`φ`. -/
theorem exists_admissible (d : Fin r → ℕ) :
    ∃ f : InjectionMonoid, ∀ i (a : Fin (d i)), f.1 (finSigmaFinEquiv ⟨i, a⟩) = φ (a, i) := by
  have key : ∀ p q : Σ i, Fin (d i), ((p.2 : ℕ), p.1) = ((q.2 : ℕ), q.1) → p = q := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    obtain ⟨h, rfl⟩ := Prod.mk.inj h
    exact congrArg _ (Fin.ext h)
  obtain ⟨f, hf⟩ := exists_injectionMonoid
    (fun j => φ ((finSigmaFinEquiv.symm j).2, (finSigmaFinEquiv (n := d).symm j).1)) fun i j h =>
      finSigmaFinEquiv.symm.injective (key _ _ (φ.injective h))
  exact ⟨f, fun i a => by rw [hf, Equiv.symm_apply_apply]⟩

/-- The sign `(-1)^(∑_{i < j} dᵢkⱼ)` of the pairing. -/
def pairingSign (d : Fin r → ℕ) (k : Fin r → ℤ) : ℤˣ :=
  (∑ i, ∑ j, if i < j then (d i : ℤ) * k j else 0).negOnePow

/-- The value of the pairing on loops. -/
def pairingValue (p : ∀ i, LoopRep (X i) (k i)) : Z.naiveHomotopyGroup (∑ i, k i) :=
  (pairingSign (fun i => (p i).level) k : ℤ) •
    injectionRep Z _ (exists_admissible φ fun i => (p i).level).choose (b.mulRep p).cls

/-- The value of the pairing does not depend on the choice of the injection. -/
theorem pairingValue_eq (p : ∀ i, LoopRep (X i) (k i)) (f : InjectionMonoid)
    (hf : ∀ i (a : Fin (p i).level),
      f.1 (finSigmaFinEquiv (n := fun i => (p i).level) ⟨i, a⟩) = φ (a, i)) :
    b.pairingValue φ p = (pairingSign (fun i => (p i).level) k : ℤ) •
      injectionRep Z _ f (b.mulRep p).cls := by
  refine congrArg _ (injectionRep_congr (b.mulRep p) fun j => ?_)
  obtain ⟨⟨i, a⟩, rfl⟩ := finSigmaFinEquiv.surjective j
  exact ((exists_admissible φ fun i => (p i).level).choose_spec i a).trans (hf i a).symm

/-- The change of the sign when one factor is suspended. -/
theorem pairingSign_single (d m : Fin r → ℕ) (k : Fin r → ℤ) (i : Fin r)
    (hm : ∀ j, m j = if j = i then 1 else 0) :
    pairingSign (fun j => d j + m j) k =
      pairingSign d k * (∑ j, if i < j then k j else 0).negOnePow := by
  rw [pairingSign, pairingSign, ← Int.negOnePow_add]
  congr 1
  have h : ∀ l j, (if l < j then ((d l + m l : ℕ) : ℤ) * k j else 0) =
      (if l < j then (d l : ℤ) * k j else 0) + if l = i then if i < j then k j else 0 else 0 :=
    fun l j => by
      rw [hm]
      by_cases hl : l = i
      · subst hl
        simp only [if_true]
        split_ifs
        · push_cast
          ring
        · rfl
      · simp [hl]
  simp only [h, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => by simp

/-- The value of the pairing does not change when one factor is suspended. -/
theorem pairingValue_stab (p : ∀ i, LoopRep (X i) (k i)) (m : Fin r → ℕ) (i : Fin r)
    (hm : ∀ j, m j = if j = i then 1 else 0) :
    b.pairingValue φ (fun j => (p j).stab (m j)) = b.pairingValue φ p := by
  have hM : ∑ j, m j = 1 := by simp [hm]
  -- the injection for the suspended loops, and the insertion of the new level coordinate
  obtain ⟨f, hf⟩ := exists_admissible φ fun j => (p j).level + m j
  set β := blockInsert (fun j => (p j).level) m rfl hM with hβ
  obtain ⟨g, hg⟩ := exists_injectionMonoid (fun j => (β j : ℕ))
    (Fin.val_injective.comp β.injective)
  have h₁ := (((b.mulRep p).stab 1).cls_perm β g hg).trans
    (congrArg (fun x => ((Equiv.Perm.sign β : ℤˣ) : ℤ) • injectionRep Z _ g x)
      ((b.mulRep p).cls_stab 1))
  have h₂ := (b.cls_mulRep_stab p m hM).trans (congrArg _ h₁)
  rw [b.pairingValue_eq φ _ f hf, h₂, map_smul, map_smul, ← Module.End.mul_apply, ← map_mul,
    b.pairingValue_eq φ p (f * g), smul_smul, smul_smul]
  · have hs : Equiv.Perm.sign (blockInsert (fun j => (p j).dim) m rfl hM) *
        Equiv.Perm.sign β = (∑ j, if i < j then k j else 0).negOnePow := by
      rw [hβ, sign_blockInsert_single _ m i hm, sign_blockInsert_single _ m i hm, ← pow_add,
        ← zpow_natCast, ← Int.negOnePow_def, Int.negOnePow_eq_iff]
      refine ⟨placesAfter (fun j => (p j).level) i, ?_⟩
      rw [placesAfter, placesAfter]
      push_cast
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · rw [(p j).dim_eq]
        ring
      · rfl
    have hl := pairingSign_single (fun j => (p j).level) m k i hm
    rw [← Units.val_mul, ← Units.val_mul, mul_assoc, hs]
    exact congrArg (fun u : ℤˣ => (u : ℤ) • injectionRep Z _ (f * g) (b.mulRep p).cls)
      ((congrArg (· * _) hl).trans (by rw [mul_assoc, Int.units_mul_self, mul_one]))
  · intro j a
    have h := hg (Fin.castAdd 1 (finSigmaFinEquiv (n := fun i => (p i).level) ⟨j, a⟩))
    exact (congrArg f.1 (h.trans (blockInsert_castAdd (fun j => (p j).level) m rfl hM j a))).trans
      (hf j (Fin.castAdd (m j) a))

/-- The value of the pairing depends on the homotopy class of each loop. -/
theorem pairingValue_homotopic (p : ∀ i, LoopRep (X i) (k i)) (i : Fin r) {q : LoopRep (X i) (k i)}
    (h : (p i).Homotopic q) : b.pairingValue φ (Function.update p i q) = b.pairingValue φ p := by
  obtain ⟨l, hl, rfl⟩ := h
  have h₁ : Function.update p i { p i with loop := l } = fun j => ⟨(p j).level, (p j).dim,
      (p j).dim_eq, Function.update (fun j => (p j).loop) i l j⟩ := funext fun j => by
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self]
    · simp only [Function.update_of_ne hj]
  rw [h₁]
  refine congrArg (fun x => (pairingSign (fun i => (p i).level) k : ℤ) • injectionRep Z _
    (exists_admissible φ fun i => (p i).level).choose x) (LoopRep.cls_eq_of_homotopic
      (b.mulRep_homotopic (fun j => (p j).dim_eq) fun j => ?_)).symm
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self]
    exact hl
  · rw [Function.update_of_ne hj]

/-- The value of the pairing depends on the class of each loop. -/
theorem pairingValue_update (p : ∀ i, LoopRep (X i) (k i)) (i : Fin r) {q q' : LoopRep (X i) (k i)}
    (h : q.cls = q'.cls) :
    b.pairingValue φ (Function.update p i q) = b.pairingValue φ (Function.update p i q') := by
  refine LoopRep.eq_of_cls_eq (fun x => b.pairingValue φ (Function.update p i x)) (fun x => ?_)
    (fun x y hxy => ?_) h
  · refine Eq.trans (congrArg _ (funext fun j => ?_)) (b.pairingValue_stab φ (Function.update p i x)
      (fun j => if j = i then 1 else 0) i fun _ => rfl)
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self, if_true]
    · simp only [Function.update_of_ne hj, if_neg hj]
      rfl
  · have h := b.pairingValue_homotopic φ (Function.update p i x) i (q := y) (by
      rwa [Function.update_self])
    rw [Function.update_idem] at h
    exact h.symm

/-- The value of the pairing depends on the classes of the loops. -/
theorem pairingValue_congr {p q : ∀ i, LoopRep (X i) (k i)} (h : ∀ i, (p i).cls = (q i).cls) :
    b.pairingValue φ p = b.pairingValue φ q := by
  suffices ∀ s : Finset (Fin r), b.pairingValue φ (s.piecewise q p) = b.pairingValue φ p by
    rw [← this Finset.univ, Finset.piecewise_univ]
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.piecewise_empty]
  | insert a s ha ih =>
    rw [Finset.piecewise_insert, b.pairingValue_update φ _ a (h a).symm, ← ih]
    congr 1
    exact Function.update_eq_self_iff.2 (Finset.piecewise_eq_of_notMem _ _ _ ha).symm

/-- The value of the pairing on classes. -/
def pairingFun (x : ∀ i, (X i).naiveHomotopyGroup (k i)) : Z.naiveHomotopyGroup (∑ i, k i) :=
  b.pairingValue φ fun i => (LoopRep.exists_cls_eq (x i)).choose

/-- The value of the pairing on the classes of loops. -/
theorem pairingFun_cls (p : ∀ i, LoopRep (X i) (k i)) {x : ∀ i, (X i).naiveHomotopyGroup (k i)}
    (h : ∀ i, (p i).cls = x i) : b.pairingFun φ x = b.pairingValue φ p :=
  b.pairingValue_congr φ fun i => (LoopRep.exists_cls_eq (x i)).choose_spec.2.2.trans (h i).symm

/-- The pairing is additive in each variable. -/
theorem pairingFun_add (m : ∀ i, (X i).naiveHomotopyGroup (k i)) (i : Fin r)
    (x y : (X i).naiveHomotopyGroup (k i)) :
    b.pairingFun φ (Function.update m i (x + y)) =
      b.pairingFun φ (Function.update m i x) + b.pairingFun φ (Function.update m i y) := by
  obtain ⟨P, q, hd, hx, hy, hP⟩ : ∃ (P : ∀ j, LoopRep (X j) (k j))
      (q : GenLoop (Fin (P i).dim) ((X i).X (P i).level) ((X i).base (P i).level)),
        2 ≤ (P i).dim ∧ (P i).cls = x ∧ ((P i).withLoop q).cls = y ∧
          ∀ j, j ≠ i → (P j).cls = m j := by
    obtain ⟨p, q, hd, hx, hy⟩ := LoopRep.exists_cls_eq_pair x y
    refine ⟨Function.update (fun j => (LoopRep.exists_cls_eq (m j)).choose) i p, ?_⟩
    rw [Function.update_self]
    exact ⟨q, hd, hx, hy, fun j hj => by
      rw [Function.update_of_ne hj]
      exact (LoopRep.exists_cls_eq (m j)).choose_spec.2.2⟩
  -- the loops with another one in the place `i`
  let A : GenLoop (Fin (P i).dim) ((X i).X (P i).level) ((X i).base (P i).level) →
      ∀ j, LoopRep (X j) (k j) := fun w j => ⟨(P j).level, (P j).dim, (P j).dim_eq,
    Function.update (fun j => (P j).loop) i w j⟩
  have hA : ∀ w j, (A w j).cls = Function.update m i ((P i).withLoop w).cls j := fun w j => by
    by_cases hj : j = i
    · subst hj
      simp only [A, Function.update_self]
    · simp only [A, Function.update_of_ne hj]
      exact hP j hj
  have hA' : ∀ {w z}, ((P i).withLoop w).cls = z →
      b.pairingFun φ (Function.update m i z) = b.pairingValue φ (A w) := fun {w z} hw =>
    b.pairingFun_cls φ (A w) fun j => by rw [hA, hw]
  let c : Fin (P i).dim := ⟨0, by omega⟩
  rw [hA' (w := GenLoop.transAt c (P i).loop q) (((P i).cls_transAt q c).trans
    (congrArg₂ (· + ·) hx hy)), hA' (w := (P i).loop) hx, hA' hy]
  refine (congrArg (fun x => (pairingSign (fun i => (P i).level) k : ℤ) • injectionRep Z _
    (exists_admissible φ fun i => (P i).level).choose x) (b.cls_mulRep_transAt
      (fun j => (P j).dim_eq) (fun j => (P j).loop) i c (P i).loop q)).trans ?_
  rw [map_add, smul_add]
  rfl

/-- **The pairing of naive homotopy groups** under a multimorphism `b` and an injection `φ`. -/
def pairing (k : Fin r → ℤ) : MultilinearMap ℤ (fun i => (X i).naiveHomotopyGroup (k i))
    (Z.naiveHomotopyGroup (∑ i, k i)) where
  toFun := b.pairingFun φ
  map_update_add' {inst} m i x y := by
    obtain rfl : inst = instDecidableEqFin r := Subsingleton.elim _ _
    exact b.pairingFun_add φ m i x y
  map_update_smul' {inst} m i a x := by
    obtain rfl : inst = instDecidableEqFin r := Subsingleton.elim _ _
    exact map_zsmul (AddMonoidHom.mk' (fun x => b.pairingFun φ (Function.update m i x))
      (b.pairingFun_add φ m i)) a x

/-- The value of the pairing on the classes of loops `pᵢ` of level `dᵢ` is
`(-1)^(∑_{i < j} dᵢkⱼ) f · [b(p₁, …, pᵣ)]`, for each injection `f` that takes the places of the
blocks of lengths `dᵢ` to the values of `φ`. -/
theorem pairing_cls (p : ∀ i, LoopRep (X i) (k i)) (f : InjectionMonoid)
    (hf : ∀ i (a : Fin (p i).level),
      f.1 (finSigmaFinEquiv (n := fun i => (p i).level) ⟨i, a⟩) = φ (a, i)) :
    b.pairing φ k (fun i => (p i).cls) =
      ((∑ i, ∑ j, if i < j then ((p i).level : ℤ) * k j else 0).negOnePow : ℤ) •
        injectionRep Z _ f (b.mulRep p).cls :=
  (b.pairingFun_cls φ p fun _ => rfl).trans (b.pairingValue_eq φ p f hf)

end Multimorphism

end ComplementaryLemmas
