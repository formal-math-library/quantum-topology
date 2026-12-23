import Canon.Lemmas.ComplementaryLemmas.SymmetricPairing.BlockRow
import Canon.Lemmas.ComplementaryLemmas.SymmetricPairing.Degree

/-!
# Pairings of pairings

The pairings of naive homotopy groups under multimorphisms and injections compose: the pairing of
pairings is that of the composite multimorphism and the composite injection.

## Main results

* `ComplementaryLemmas.Multimorphism.IsComposite.pairing_pairing`: the composition law.
* `ComplementaryLemmas.iterMul_pairing_pairing`: the operad law for symmetric ring spectra.
-/

open OnePoint SymmetricSpectrum SymmetricRingSpectrum

noncomputable section

universe u

namespace ComplementaryLemmas

namespace Multimorphism

variable {r : ℕ} {s : Fin r → ℕ} {X : ∀ i, Fin (s i) → SymmetricSpectrum.{u}}
  {Y : Fin r → SymmetricSpectrum.{u}} {Z : SymmetricSpectrum.{u}}

/-- The multimorphism `e`, with its factors in one row, is the composite of `b` and the `cᵢ`. -/
def IsComposite (b : Multimorphism Y Z) (c : ∀ i, Multimorphism (X i) (Y i))
    (e : Multimorphism (fun q : Fin (∑ i, s i) =>
      X (finSigmaFinEquiv.symm q).1 (finSigmaFinEquiv.symm q).2) Z) : Prop :=
  ∀ (d : ∀ i, Fin (s i) → ℕ) (n : ℕ) (h : ∑ i, ∑ j, d i j = n)
    (h' : ∑ q : Fin (∑ i, s i), d (finSigmaFinEquiv.symm q).1 (finSigmaFinEquiv.symm q).2 = n)
    (x : ∀ i j, (X i j).X (d i j)),
    b.map (fun i => ∑ j, d i j) n h (fun i => (c i).map (d i) _ rfl (x i)) =
      e.map (fun q => d (finSigmaFinEquiv.symm q).1 (finSigmaFinEquiv.symm q).2) n h'
        fun q => x (finSigmaFinEquiv.symm q).1 (finSigmaFinEquiv.symm q).2

variable {b : Multimorphism Y Z} {c : ∀ i, Multimorphism (X i) (Y i)}
  {e : Multimorphism (fun q : Fin (∑ i, s i) =>
    X (finSigmaFinEquiv.symm q).1 (finSigmaFinEquiv.symm q).2) Z} {k : ∀ i, Fin (s i) → ℤ}

/-- The product of products of loops. -/
theorem IsComposite.mulRep (he : IsComposite b c e) (p : ∀ i j, LoopRep (X i j) (k i j)) :
    (b.mulRep fun i => (c i).mulRep (p i)) =
      (e.mulRep fun q => p (finSigmaFinEquiv.symm q).1 (finSigmaFinEquiv.symm q).2).inDegree
        (sum_row k) := by
  have hn := sum_row fun i j => (p i j).level
  have hd := sum_row fun i j => (p i j).dim
  rw [← e.mulRep'_eq _ hn hd]
  refine congrArg (fun q => (b.mulRep fun i => (c i).mulRep (p i)).withLoop q)
    (GenLoop.ext _ _ fun t => ?_)
  refine (he (fun i j => (p i j).level) _ rfl hn fun i j => (p i j).loop fun a =>
    t (finSigmaFinEquiv ⟨i, finSigmaFinEquiv ⟨j, a⟩⟩)).trans ?_
  refine congrArg (e.map _ _ hn) (funext fun q => ?_)
  refine congrArg (p (finSigmaFinEquiv.symm q).1 (finSigmaFinEquiv.symm q).2).loop
    (funext fun a => congrArg t (Fin.ext ?_))
  exact (finSigmaFinEquiv_row (fun i j => (p i j).dim) q a).symm

/-- The sign of the pairing of pairings. -/
theorem pairingSign_row (d : ∀ i, Fin (s i) → ℕ) (k : ∀ i, Fin (s i) → ℤ) :
    pairingSign (fun q => d (finSigmaFinEquiv.symm q).1 (finSigmaFinEquiv.symm q).2)
        (fun q => k (finSigmaFinEquiv.symm q).1 (finSigmaFinEquiv.symm q).2) =
      (∏ i, pairingSign (d i) (k i)) * pairingSign (fun i => ∑ j, d i j) fun i => ∑ j, k i j := by
  have h := sum_sum_row_lt (fun i j => (d i j : ℤ)) k
  have h' : ∏ i, pairingSign (d i) (k i) =
      (∑ i, ∑ j, ∑ j', if j < j' then (d i j : ℤ) * k i j' else 0).negOnePow :=
    (map_prod (⟨⟨fun n => Int.negOnePow n.toAdd, Int.negOnePow_zero⟩,
      fun m n => Int.negOnePow_add m.toAdd n.toAdd⟩ : Multiplicative ℤ →* ℤˣ)
        (fun i => Multiplicative.ofAdd (∑ j, ∑ j', if j < j' then (d i j : ℤ) * k i j' else 0))
          Finset.univ).symm
  rw [pairingSign, h, Int.negOnePow_add, h', mul_comm, pairingSign]
  push_cast
  rfl

/-- **The pairing of pairings** is the pairing under the composites. -/
theorem IsComposite.pairing_pairing (he : IsComposite b c e) (φ : ℕ × Fin r ↪ ℕ)
    (ψ : ∀ i, ℕ × Fin (s i) ↪ ℕ) (χ : ℕ × Fin (∑ i, s i) ↪ ℕ)
    (hχ : ∀ a i j, χ (a, finSigmaFinEquiv ⟨i, j⟩) = φ (ψ i (a, j), i))
    (x : ∀ i j, (X i j).naiveHomotopyGroup (k i j)) :
    b.pairing φ _ (fun i => (c i).pairing (ψ i) (k i) (x i)) = degreeCast Z (sum_row k)
      (e.pairing χ _ fun q => x (finSigmaFinEquiv.symm q).1 (finSigmaFinEquiv.symm q).2) := by
  obtain ⟨p, rfl⟩ : ∃ p : ∀ i j, LoopRep (X i j) (k i j), (fun i j => (p i j).cls) = x :=
    ⟨fun i => (exists_cls_eq_family (x i)).choose,
      funext fun i => (exists_cls_eq_family (x i)).choose_spec⟩
  choose f hf using fun i => exists_admissible (ψ i) fun j => (p i j).level
  let φ' : ℕ × Fin r ↪ ℕ := ⟨fun q => φ ((f q.2).1 q.1, q.2), fun q q' h => by
    have h := Prod.mk.inj (φ.injective h)
    obtain ⟨a, i⟩ := q
    obtain ⟨a', i'⟩ := q'
    obtain rfl : i = i' := h.2
    exact congrArg (fun a => (a, i)) ((f i).2 h.1)⟩
  obtain ⟨F, hF⟩ := exists_admissible φ' fun i => ∑ j, (p i j).level
  have h₁ (i) := (c i).pairing_cls (ψ i) (p i) (f i) (hf i)
  have h₂ := b.pairing_injectionRep φ f φ' (fun _ _ => rfl) fun i => ((c i).mulRep (p i)).cls
  have h₃ := b.pairing_cls φ' (fun i => (c i).mulRep (p i)) F hF
  have h₄ := e.pairing_cls χ
    (fun q => p (finSigmaFinEquiv.symm q).1 (finSigmaFinEquiv.symm q).2) F fun q a => by
      refine (congrArg F.1 (finSigmaFinEquiv_row (fun i j => (p i j).level) q a)).trans
        ((hF _ _).trans ?_)
      refine (congrArg (fun a => φ (a, _)) (hf _ _ a)).trans ((hχ _ _ _).symm.trans ?_)
      rw [Sigma.eta, Equiv.apply_symm_apply]
  have h₅ := congrArg LoopRep.cls (he.mulRep p)
  have h₆ := pairingSign_row (fun i j => (p i j).level) k
  rw [h₄]
  simp only [h₁]
  rw [(b.pairing φ _).map_smul_univ, h₂, h₃, h₅, cls_inDegree, injectionRep_degreeCast, smul_smul,
    map_zsmul]
  refine congrArg (· • _) (Eq.symm ((congrArg Units.val h₆).trans ?_))
  rw [Units.val_mul, Units.coe_prod]
  rfl

end Multimorphism

/-- A list in blocks. -/
theorem ofFn_row {M : Type*} : ∀ {r : ℕ} {s : Fin r → ℕ} (f : ∀ i, Fin (s i) → M),
    (List.ofFn fun q : Fin (∑ i, s i) =>
      f (finSigmaFinEquiv.symm q).1 (finSigmaFinEquiv.symm q).2) =
        (List.ofFn fun i => List.ofFn (f i)).flatten
  | 0, _, _ => rfl
  | r + 1, s, f => by
    rw [List.ofFn_congr (Fin.sum_univ_succ s), List.ofFn_add, List.ofFn_succ, List.flatten_cons,
      ← ofFn_row fun i => f i.succ]
    have h (p : Σ i, Fin (s i)) (q : Fin (∑ i, s i)) (hq : (q : ℕ) = finSigmaFinEquiv p) :
        f (finSigmaFinEquiv.symm q).1 (finSigmaFinEquiv.symm q).2 = f p.1 p.2 := by
      obtain rfl := Fin.ext hq
      rw [Equiv.symm_apply_apply]
    congr 2
    · funext j
      exact h ⟨0, j⟩ _ (RingPlaces.blocks_zero rfl j).symm
    · funext q
      obtain ⟨⟨i, j⟩, rfl⟩ := finSigmaFinEquiv.surjective q
      refine (h ⟨i.succ, j⟩ _ (RingPlaces.blocks_succ rfl rfl i j).symm).trans ?_
      rw [Equiv.symm_apply_apply]

namespace RingPlaces

variable {R : SymmetricRingSpectrum.{u}} {a b k : ℕ}

/-- A product at the level given by a sum. -/
theorem mk_mul (h : a + b = k) (x : R.R a) (y : R.R b) :
    (⟨k, R.μ a b k h x y⟩ : Σ n, R.R n) = ⟨a + b, R.μ a b _ rfl x y⟩ := by
  subst h
  rfl

variable (R) in
/-- The elements of all levels of a symmetric ring spectrum form a monoid. -/
abbrev elementMonoid : Monoid (Σ n, R.R n) where
  mul x y := ⟨x.1 + y.1, R.μ _ _ _ rfl x.2 y.2⟩
  one := ⟨0, R.ι₀ ((0 : Fin 0 → ℝ) : sphere 0)⟩
  mul_assoc x y z := (congrArg (Sigma.mk _) (mul_assoc rfl rfl rfl
    (Nat.add_assoc _ _ _).symm x.2 y.2 z.2)).trans (mk_mul _ _ _)
  one_mul x := (mk_mul _ _ _).symm.trans (congrArg (Sigma.mk _) (R.μ_unit_left _ x.2))
  mul_one x := congrArg (Sigma.mk _) (R.μ_unit_right _ x.2)

/-- The iterated products are those of the monoid. -/
theorem mk_prodAll : ∀ {r : ℕ} (d : Fin r → ℕ) (n : ℕ) (h : ∑ i, d i = n) (x : ∀ i, R.R (d i)),
    letI := elementMonoid R
    (⟨n, prodAll d n h x⟩ : Σ n, R.R n) = (List.ofFn fun i => (⟨d i, x i⟩ : Σ n, R.R n)).prod
  | 0, _, _, h, _ => by
    obtain rfl := h
    rfl
  | r + 1, d, n, h, x => by
    let := elementMonoid R
    rw [prodAll_succ d h rfl ((Fin.sum_univ_succ d).symm.trans h), List.ofFn_succ, List.prod_cons,
      ← mk_prodAll _ _ rfl, mk_mul]
    rfl

end RingPlaces

open RingPlaces

variable (R : SymmetricRingSpectrum.{u})

/-- The product of products is a product. -/
theorem isComposite_iterMul {r : ℕ} (s : Fin r → ℕ) :
    Multimorphism.IsComposite (iterMulMultimorphism R r) (fun i => iterMulMultimorphism R (s i))
      (iterMulMultimorphism R (∑ i, s i)) := fun d n h h' x => by
  let := elementMonoid R
  refine sigma_mk_injective (β := R.R) ((mk_prodAll (fun i => ∑ j, d i j) n h
    fun i => prodAll (d i) _ rfl (x i)).trans (Eq.trans ?_ (mk_prodAll _ n h' _).symm))
  rw [ofFn_row fun i j => (⟨d i j, x i j⟩ : Σ n, R.R n), List.prod_flatten, List.map_ofFn]
  congr 2
  exact funext fun i => mk_prodAll _ _ rfl _

variable {R}

/-- **The operad law** for the naive homotopy groups of a symmetric ring spectrum. -/
theorem iterMul_pairing_pairing {r : ℕ} {s : Fin r → ℕ} {k : ∀ i, Fin (s i) → ℤ}
    (φ : ℕ × Fin r ↪ ℕ) (ψ : ∀ i, ℕ × Fin (s i) ↪ ℕ) (χ : ℕ × Fin (∑ i, s i) ↪ ℕ)
    (hχ : ∀ a i j, χ (a, finSigmaFinEquiv ⟨i, j⟩) = φ (ψ i (a, j), i))
    (x : ∀ i j, (forgetToSpectrum.obj R).naiveHomotopyGroup (k i j)) :
    (iterMulMultimorphism R r).pairing φ _
        (fun i => (iterMulMultimorphism R (s i)).pairing (ψ i) (k i) (x i)) =
      degreeCast _ (sum_row k) ((iterMulMultimorphism R (∑ i, s i)).pairing χ _
        fun q => x (finSigmaFinEquiv.symm q).1 (finSigmaFinEquiv.symm q).2) :=
  (isComposite_iterMul R s).pairing_pairing φ ψ χ hχ x

end ComplementaryLemmas
