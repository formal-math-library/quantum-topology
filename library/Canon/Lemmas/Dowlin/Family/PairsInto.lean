/-
Families that map, extended by a list of pairs, into a fixed family.
-/
import Canon.Lemmas.Dowlin.Family.GradedPieces
import Canon.Lemmas.Dowlin.PairChain

/-!
# Models with a list of pairs

`Dowlin.Family.PairsInto gT l F g` says that `F`, graded by `g` and extended by the pairs of `l`,
the first innermost, has a graded equivalence into a fixed family `T` graded by `gT`.  This is
kept under graded equivalences into `F` and, for pieces of a resolution, under the three steps to
the piece of one more block.  A generator of the pairs homology of `F` at the constant terms goes
to a generator in `T` of the same degree.
-/

open MvPolynomial Function Matrix LinearMap

namespace Dowlin

namespace Family

variable {K : Type*} [CommRing K] {σ : Type*} {m : ℕ} {τ : Type} [Fintype τ] [DecidableEq τ]

/-- `F`, extended by the pairs of `l`, maps by a graded equivalence into `T`. -/
def PairsInto (T : Family (MvPolynomial σ K) m τ) (gT : (Fin m → Bool) → τ → ℤ) :
    List (MvPolynomial σ K × MvPolynomial σ K × ℤ) →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι],
        Family (MvPolynomial σ K) m ι → ((Fin m → Bool) → ι → ℤ) → Prop
  | [], _, _, _, F, g => ∃ E : Equivalence F T, E.IsGraded g gT
  | p :: l, _, _, _, F, g =>
    IsTotalDegree p.2.2 (C p.1 : MvPolynomial (Fin m) (MvPolynomial σ K)) ∧
      IsTotalDegree (2 - p.2.2) (C p.2.1 : MvPolynomial (Fin m) (MvPolynomial σ K)) ∧
        PairsInto T gT l (F.pair p.1 p.2.1) fun c => Sum.elim (g c) fun x => g c x + p.2.2 - 1

/-- The signs of a pair of a twisted family. -/
theorem sumSign_mul_self {R : Type*} [CommRing R] {ι : Type} {u : ι → R}
    (hu : ∀ x, u x * u x = 1) (x : ι ⊕ ι) :
    Sum.elim u (fun y => -u y) x * Sum.elim u (fun y => -u y) x = 1 := by
  cases x <;> simp [hu]

variable {T : Family (MvPolynomial σ K) m τ} {gT : (Fin m → Bool) → τ → ℤ}
  {l : List (MvPolynomial σ K × MvPolynomial σ K × ℤ)}
  {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {F : Family (MvPolynomial σ K) m ι} {g : (Fin m → Bool) → ι → ℤ}

/-- The family of a model is graded. -/
theorem PairsInto.isGraded (h : PairsInto T gT l F g) : F.IsGraded g := by
  induction l generalizing ι with
  | nil =>
    obtain ⟨E, hE⟩ := h
    exact hE.source
  | cons p l ih =>
    have hp := ih h.2.2
    exact ⟨fun c x y => hp.mat c (.inl x) (.inl y), fun c j x => hp.gauge c j (.inl x), hp.slope⟩

/-- A model can be preceded by a graded equivalence. -/
theorem PairsInto.comp {F' : Family (MvPolynomial σ K) m ι'} {g' : (Fin m → Bool) → ι' → ℤ}
    {E : Equivalence F F'} (hE : E.IsGraded g g') (h : PairsInto T gT l F' g') :
    PairsInto T gT l F g := by
  induction l generalizing ι ι' with
  | nil =>
    obtain ⟨E', hE'⟩ := h
    exact ⟨E.trans E', hE.trans hE'⟩
  | cons p l ih => exact ⟨h.1, h.2.1, ih (hE.pair h.1 h.2.1) h.2.2⟩

/-- The negation of a twisted pair is the pair of the negation of the twisted family. -/
theorem negFamily_twist_pair {R : Type*} [CommRing R] (F : Family R m ι) (f f' : R) {u : ι → R}
    (hu : ∀ x, u x * u x = 1) :
    ((F.pair f f').twist (Sum.elim u fun y => -u y) (sumSign_mul_self hu)).negFamily =
      ((F.twist u hu).negFamily).pair f f' := by
  refine eq_of_data (fun c x y => ?_) rfl rfl fun i x => ?_
  · rcases x with x | x <;> rcases y with y | y <;>
      simp only [Family.negFamily, Family.twist, Family.pair, Matrix.neg_apply, mul_diagonal,
        diagonal_mul, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, Sum.elim_inl, Sum.elim_inr, Matrix.smul_apply, smul_eq_mul, map_neg,
        Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, neg_neg, neg_mul, mul_neg]
    all_goals split_ifs with hxy
    all_goals try ring
    all_goals
      subst hxy
      have h1 : (C (u x) : MvPolynomial (Fin m) R) * C (u x) = 1 := by rw [← C_mul, hu, C_1]
      first
        | linear_combination (C f) * h1
        | linear_combination (C f') * h1
  · cases x <;> rfl

section Step

variable {G : Family (MvPolynomial σ K) m τ} {g₀ : (Fin m → Bool) → τ → ℤ} {κ : MvPolynomial σ K}
  {crossing : Fin m → Bool} {k : ℕ} (hk : k + 1 ≤ m) {v : Fin (k + 1) → Bool}
  (hκ : IsTotalDegree 0 (C κ : MvPolynomial (Fin m) (MvPolynomial σ K)))
  (h : PairsInto (G.pieceFamily κ crossing k (Nat.le_of_succ_le hk) (v ∘ Fin.castSucc))
    (pieceGrading g₀ crossing k (Nat.le_of_succ_le hk)) l F g)

include hκ h

/-- A model of the next piece at a block with the bit of the crossing. -/
theorem PairsInto.succ_evalAt (hv : v (Fin.last k) = crossing ⟨k, hk⟩) :
    PairsInto (G.pieceFamily κ crossing (k + 1) hk v) (pieceGrading g₀ crossing (k + 1) hk) l
      (F.evalAt κ ⟨k, hk⟩ (!crossing ⟨k, hk⟩))
      fun c => g (update c ⟨k, hk⟩ (!crossing ⟨k, hk⟩)) := by
  induction l generalizing ι with
  | nil =>
    obtain ⟨E, hE⟩ := h
    exact hE.exists_succ_evalAt hk hκ hv
  | cons p l ih =>
    refine ⟨h.1, h.2.1, ?_⟩
    have hp := ih h.2.2
    rwa [evalAt_pair] at hp

/-- A model of the next piece at a negative block with the bit zero. -/
theorem PairsInto.succ_cone (hs : crossing ⟨k, hk⟩ = true) (hv : v (Fin.last k) = false) :
    PairsInto (G.pieceFamily κ crossing (k + 1) hk v) (pieceGrading g₀ crossing (k + 1) hk) l
      (F.cone κ ⟨k, hk⟩) (coneGrading g ⟨k, hk⟩) := by
  induction l generalizing ι with
  | nil =>
    obtain ⟨E, hE⟩ := h
    exact hE.exists_succ_cone hk hκ hs hv
  | cons p l ih =>
    refine ⟨h.1, h.2.1, ?_⟩
    obtain ⟨E, hE⟩ := (PairsInto.isGraded h).exists_equivalence_pair_cone (j := ⟨k, hk⟩) hκ h.1
      h.2.1
    exact (ih h.2.2).comp hE

/-- A model of the next piece at a positive block with the bit one. -/
theorem PairsInto.succ_negFamily_cone (hs : crossing ⟨k, hk⟩ = false)
    (hv : v (Fin.last k) = true) :
    PairsInto (G.pieceFamily κ crossing (k + 1) hk v) (pieceGrading g₀ crossing (k + 1) hk) l
      ((F.cone κ ⟨k, hk⟩).twist (Sum.elim (fun _ => 1) fun _ => -1) halfSign_mul_self).negFamily
      fun c x => coneGrading g ⟨k, hk⟩ c x - 1 := by
  induction l generalizing ι with
  | nil =>
    obtain ⟨E, hE⟩ := h
    exact hE.exists_succ_negFamily_cone hk hκ hs hv
  | cons p l ih =>
    refine ⟨h.1, h.2.1, ?_⟩
    obtain ⟨E, hE⟩ := (PairsInto.isGraded h).exists_equivalence_pair_cone (j := ⟨k, hk⟩) hκ h.1
      h.2.1
    have hd : ∀ x : (ι ⊕ ι) ⊕ (ι ⊕ ι), IsTotalDegree 0 (C (Sum.elim
        (Sum.elim (fun _ => 1) fun _ => -1) (fun y => -Sum.elim (fun _ => 1) (fun _ => -1) y) x :
          MvPolynomial σ K) : MvPolynomial (Fin m) (MvPolynomial σ K)) := by
      rintro ((x | x) | (x | x)) <;>
        simp only [Sum.elim_inl, Sum.elim_inr, map_neg, map_one, neg_neg]
      exacts [IsTotalDegree.one, IsTotalDegree.one.neg, IsTotalDegree.one.neg, IsTotalDegree.one]
    have hu : ∀ x : ι ⊕ ι, Sum.elim (fun _ => 1) (fun _ => -1) x *
        Sum.elim (fun _ => 1) (fun _ => -1) x = (1 : MvPolynomial σ K) := halfSign_mul_self
    have hE' := ((hE.twist (sumSign_mul_self hu) halfSign_mul_self hd
      Equivalence.IsGraded.isTotalDegree_halfSign).negFamily.add_const (-1))
    revert hE'
    generalize (E.twist _ (sumSign_mul_self hu) _ halfSign_mul_self).negFamily = E'
    revert E'
    rw [negFamily_twist_pair _ _ _ hu]
    intro E' hE'
    refine PairsInto.comp (E := E') ?_ (ih h.2.2)
    convert hE' using 2 with c c
    · funext x
      rcases x with x | x <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> ring
    · funext x
      ring

end Step

/-- **The generator in the target**: cyclic homology, every monomial of the generator of one
degree. -/
theorem PairsInto.exists_gen {σ : Type} [Fintype σ] {T : Family (MvPolynomial σ ℚ) m τ}
    {gT : (Fin m → Bool) → τ → ℤ} {l : List (MvPolynomial σ ℚ × MvPolynomial σ ℚ × ℤ)}
    {F : Family (MvPolynomial σ ℚ) m ι} {g : (Fin m → Bool) → ι → ℤ} {c : Fin m → Bool} {A : ℤ}
    {J : Ideal (MvPolynomial σ ℚ)} {e : ℤ} (h : PairsInto T gT l F g)
    (hH : HasPairsHomology l ((F.mat c).map constantCoeff).vecMulLinear
      (funProj fun x => 2 * g c x + A) ⊥ J e) :
    ∃ z : τ → MvPolynomial σ ℚ,
      IsCyclicHomology ((T.mat c).map constantCoeff).vecMulLinear ⊥ J z ∧
        ∀ y a, coeff a (z y) ≠ 0 → 2 * (gT c y - ∑ i, (a i : ℤ)) + A = e := by
  induction l generalizing ι with
  | nil =>
    obtain ⟨E, hE⟩ := h
    exact HasPairsHomology.exists_gen_of_equivalence hE hH
  | cons p l ih => exact ih h.2.2 (HasPairsHomology.pair hH)

end Family

end Dowlin
