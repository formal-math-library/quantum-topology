import Canon.Lemmas.ComplementaryLemmas.SymmetricPairing.OperadLaw

/-!
# The unit laws for the pairings of naive homotopy groups

When all factors but one are the unit, the pairing of the naive homotopy groups of a symmetric ring
spectrum is the action of an injection on the remaining factor.

## Main results

* `ComplementaryLemmas.iterMul_pairing_of_unit`
-/

open OnePoint SymmetricRingSpectrum SymmetricSpectrum

universe u

noncomputable section

namespace ComplementaryLemmas

/-- A product with one factor that is not `1`. -/
theorem prod_ofFn_eq_single {M : Type*} [Monoid M] : ∀ {r : ℕ} (f : Fin r → M) (i : Fin r),
    (∀ j, j ≠ i → f j = 1) → (List.ofFn f).prod = f i
  | r + 1, f, i, h => by
    rw [List.ofFn_succ, List.prod_cons]
    induction i using Fin.cases with
    | zero =>
      refine (congrArg (f 0 * ·) (List.prod_eq_one fun x hx => ?_)).trans (mul_one _)
      obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hx
      exact h _ (Fin.succ_ne_zero j)
    | succ i =>
      rw [h 0 (Fin.succ_ne_zero i).symm, one_mul]
      exact prod_ofFn_eq_single _ i fun j hj => h _ ((Fin.succ_injective _).ne hj)

/-- Back and forth between equal degrees. -/
theorem degreeCast_symm {X : SymmetricSpectrum.{u}} {k l : ℤ} (h : k = l)
    (x : X.naiveHomotopyGroup k) : degreeCast X h.symm (degreeCast X h x) = x := by
  subst h
  rfl

/-- The only block that is not empty starts at the first place. -/
theorem placesBefore_eq_zero {r : ℕ} {d : Fin r → ℕ} {i : Fin r} (h : ∀ j, j ≠ i → d j = 0) :
    placesBefore d i = 0 :=
  Finset.sum_eq_zero fun j _ => by
    split_ifs with hj
    · exact h j hj.ne
    · rfl

open RingPlaces

variable {R : SymmetricRingSpectrum.{u}} {r : ℕ} {k : Fin r → ℤ}

/-- **The unit law**: when the factors but the `i`-th one are the unit, the pairing is the action of
the injection `a ↦ φ(a, i)`. -/
theorem iterMul_pairing_of_unit (i : Fin r) (hk : ∀ j, j ≠ i → k j = 0) (φ : ℕ × Fin r ↪ ℕ)
    (x : ∀ i, (forgetToSpectrum.obj R).naiveHomotopyGroup (k i))
    (hx : ∀ j (hj : j ≠ i), degreeCast _ (hk j hj) (x j) = ringOne R)
    (f : InjectionMonoid) (hf : ∀ a, f.1 a = φ (a, i)) :
    (iterMulMultimorphism R r).pairing φ k x =
      degreeCast _ (Fintype.sum_eq_single i hk).symm (injectionRep _ (k i) f (x i)) := by
  have h (j) : ∃ P : LoopRep (forgetToSpectrum.obj R) (k j), P.cls = x j ∧ (j ≠ i →
      P.level = 0 ∧ P.dim = 0 ∧ ∀ t, (⟨P.level, P.loop t⟩ : Σ n, R.R n) =
        ⟨0, R.ι₀ ((0 : Fin 0 → ℝ) : sphere 0)⟩) := by
    by_cases hj : j = i
    · exact ⟨(LoopRep.exists_cls_eq (x j)).choose,
        (LoopRep.exists_cls_eq (x j)).choose_spec.2.2, fun h => absurd hj h⟩
    · refine ⟨(unitLoop R).inDegree (hk j hj).symm, ?_, fun _ => ⟨rfl, rfl, fun _ => rfl⟩⟩
      exact (cls_inDegree _ _).trans ((congrArg _ (hx j hj).symm).trans (degreeCast_symm _ _))
  choose p hp hu using h
  obtain rfl := funext hp
  have hf' (j) (a : Fin (p j).level) :
      f.1 (finSigmaFinEquiv (n := fun j => (p j).level) ⟨j, a⟩) = φ (a, j) := by
    by_cases hj : j = i
    · subst hj
      rw [finSigmaFinEquiv_val, placesBefore_eq_zero fun j hj => (hu j hj).1, Nat.zero_add]
      exact hf a
    · exact (Fin.cast (hu j hj).1 a).elim0
  have hs : (∑ i, ∑ j, if i < j then ((p i).level : ℤ) * k j else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun l _ => ?_
    split_ifs with hjl
    · by_cases hj : j = i
      · rw [hk l (hj ▸ hjl.ne'), mul_zero]
      · rw [(hu j hj).1, Nat.cast_zero, zero_mul]
    · rfl
  have hm : (iterMulMultimorphism R r).mulRep p =
      (p i).inDegree (Fintype.sum_eq_single i hk).symm := by
    have hn := Fintype.sum_eq_single i fun j hj => (hu j hj).1
    have hd := Fintype.sum_eq_single i fun j hj => (hu j hj).2.1
    let := elementMonoid R
    rw [← (iterMulMultimorphism R r).mulRep'_eq p hn hd]
    refine congrArg (fun q => ((p i).inDegree (Fintype.sum_eq_single i hk).symm).withLoop q)
      (GenLoop.ext _ _ fun t => sigma_mk_injective (β := R.R) ((mk_prodAll _ _ hn _).trans
        ((prod_ofFn_eq_single _ i fun j hj => (hu j hj).2.2 _).trans ?_)))
    refine congrArg (fun s => (⟨(p i).level, (p i).loop s⟩ : Σ n, R.R n))
      (funext fun a => congrArg t (Fin.ext ?_))
    refine (finSigmaFinEquiv_val (fun j => (p j).dim) i a).trans ?_
    rw [placesBefore_eq_zero fun j hj => (hu j hj).2.1, Nat.zero_add]
  rw [Multimorphism.pairing_cls _ φ p f hf', hs, Int.negOnePow_zero, Units.val_one, one_smul, hm,
    cls_inDegree, injectionRep_degreeCast]

end ComplementaryLemmas
