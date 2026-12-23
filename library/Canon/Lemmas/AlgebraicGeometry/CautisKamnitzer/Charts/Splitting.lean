/-
The split line bundles on a stack chart.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Charts.Coordinates
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Correspondence
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Stack
import Mathlib.Data.Matrix.Mul

/-!
# Splitting two neighbouring members on a stack chart

If a chain is framed by stacks, the member `i + 1` is the member `i` plus the line of the last
column `g` of its frame matrix, and a form `c` kills the member `i` and is one on `g`.  For a
universal chain their coordinates have the weights of the new basis vector of the stack.

## Main results

* `CautisKamnitzer.splittingForm`
* `CautisKamnitzer.Chain.exists_splitting`
-/

noncomputable section

open LaurentPolynomial LaurentCoaction Submodule Matrix

namespace CautisKamnitzer

variable {A : Type} [CommRing A] {N n i : ℕ}

/-- The form reading off the coordinate at the new frame index. -/
def splittingForm (s : Fin i → Fin 2 × Fin N) (q : Fin 2 × Fin N)
    (M : Matrix (Fin 2 × Fin N) (Fin i) A) : Fin 2 × Fin N → A :=
  Pi.single q 1 - ∑ l, Pi.single (s l) (M q l)

/-- The value of the form. -/
theorem splittingForm_dotProduct (s : Fin i → Fin 2 × Fin N) (q : Fin 2 × Fin N)
    (M : Matrix (Fin 2 × Fin N) (Fin i) A) (v : Fin 2 × Fin N → A) :
    splittingForm s q M ⬝ᵥ v = v q - (M *ᵥ (v ∘ s)) q := by
  rw [splittingForm, sub_dotProduct, sum_dotProduct, single_dotProduct, one_mul]
  simp only [single_dotProduct]
  rfl

/-- Two nested frames split the larger of two submodules. -/
theorem splitting {S S' : Submodule A (Fin 2 × Fin N → A)} {s : Fin i → Fin 2 × Fin N}
    {s' : Fin (i + 1) → Fin 2 × Fin N} {M : Matrix (Fin 2 × Fin N) (Fin i) A}
    {M' : Matrix (Fin 2 × Fin N) (Fin (i + 1)) A} (hM : S.IsFrameMatrix s M)
    (hM' : S'.IsFrameMatrix s' M') (hle : S ≤ S') (hs : ∀ l, s' l.castSucc = s l) :
    (fun x => M' x (Fin.last i)) ∈ S' ∧
      splittingForm s (s' (Fin.last i)) M ⬝ᵥ (fun x => M' x (Fin.last i)) = 1 ∧
      (∀ v ∈ S, splittingForm s (s' (Fin.last i)) M ⬝ᵥ v = 0) ∧
      ∀ v ∈ S', v - (splittingForm s (s' (Fin.last i)) M ⬝ᵥ v) • (fun x => M' x (Fin.last i)) ∈
        S := by
  have hone (a b : Fin (i + 1)) : M' (s' a) b = (1 : Matrix (Fin (i + 1)) (Fin (i + 1)) A) a b :=
    congrFun (congrFun hM'.1 a) b
  set g := fun x => M' x (Fin.last i) with hgdef
  set c := splittingForm s (s' (Fin.last i)) M with hcdef
  have hgs : g ∘ s = 0 := funext fun l => by
    show M' (s l) (Fin.last i) = 0
    rw [← hs, hone, one_apply_ne (Fin.castSucc_lt_last l).ne]
  have hcg : c ⬝ᵥ g = 1 := by
    rw [hcdef, splittingForm_dotProduct, hgs, mulVec_zero, Pi.zero_apply, sub_zero]
    show M' (s' (Fin.last i)) (Fin.last i) = 1
    rw [hone, one_apply_eq]
  refine ⟨hM'.col_mem _, hcg, fun v hv => ?_, fun v hv => ?_⟩
  · rw [hcdef, splittingForm_dotProduct, hM.mem_iff.1 hv, sub_self]
  set z := v - (c ⬝ᵥ v) • g with hzdef
  have hz : c ⬝ᵥ z = 0 := by
    rw [hzdef, dotProduct_sub, dotProduct_smul, hcg, smul_eq_mul, mul_one, sub_self]
  have hzm : z ∈ S' := sub_mem hv (Submodule.smul_mem _ _ (hM'.col_mem _))
  have h0 : z - M *ᵥ (z ∘ s) = 0 := by
    refine hM'.eq_zero_of_comp (sub_mem hzm (hle (hM.mulVec_mem _))) (funext fun l => ?_)
    refine Fin.lastCases ?_ (fun l => ?_) l
    · rw [hcdef, splittingForm_dotProduct] at hz
      exact hz
    · show z (s' l.castSucc) - (M *ᵥ (z ∘ s)) (s' l.castSucc) = 0
      rw [hs, sub_eq_zero]
      exact (congrFun (hM.mulVec_comp (z ∘ s)) l).symm
  rw [sub_eq_zero.1 h0]
  exact hM.mulVec_mem _

/-- A vector and a form splitting two submodules split the forms vanishing on them. -/
theorem splitting_forms {S S' : Submodule A (Fin 2 × Fin N → A)} {g c : Fin 2 × Fin N → A}
    (hg : g ∈ S') (hs : ∀ z ∈ S', z - (c ⬝ᵥ z) • g ∈ S) :
    (∀ y, (∀ z ∈ S, y ⬝ᵥ z = 0) → ∀ z ∈ S', (y - (g ⬝ᵥ y) • c) ⬝ᵥ z = 0) ∧
      ∀ y, (∀ z ∈ S', y ⬝ᵥ z = 0) → g ⬝ᵥ y = 0 := by
  refine ⟨fun y hy z hz => ?_, fun y hy => (dotProduct_comm g y).trans (hy g hg)⟩
  have h := hy _ (hs z hz)
  rw [dotProduct_sub, dotProduct_smul, sub_eq_zero, smul_eq_mul] at h
  rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm g, h, mul_comm, sub_self]

namespace Chain

/-- The weight of the form. -/
theorem splittingForm_mem_piece {R : Type} [CommRing R] [Algebra ℂ R]
    {ρ : R →ₐ[ℂ] R[T;T⁻¹]} {e : Fin 2 × Fin N → ℤ} {s : Fin i → Fin 2 × Fin N}
    {q : Fin 2 × Fin N} {M : Matrix (Fin 2 × Fin N) (Fin i) R}
    (hM : ∀ l, M q l ∈ piece ρ (e q - e (s l))) (x : Fin 2 × Fin N) :
    splittingForm s q M x ∈ piece ρ (e q - e x) := by
  rw [splittingForm, Pi.sub_apply, Finset.sum_apply]
  refine sub_mem ?_ (sum_mem fun l _ => ?_)
  · rcases eq_or_ne x q with rfl | h
    · rw [Pi.single_eq_same, sub_self, mem_piece, map_one, map_one, one_mul, T_zero]
    · rw [Pi.single_eq_of_ne h]
      exact zero_mem _
  · rcases eq_or_ne x (s l) with rfl | h
    · rw [Pi.single_eq_same]
      exact hM l
    · rw [Pi.single_eq_of_ne h]
      exact zero_mem _

/-- **The splitting on a chart.** For a chain with a coaction which is framed by the stacks of
`w`, a vector and a form split the members `i` and `i + 1` after every base change, and have the
weights of the new basis vector. -/
theorem exists_splitting {R : Type} [CommRing R] [Algebra ℂ R] {U : Chain R N n}
    {ρ : R →ₐ[ℂ] R[T;T⁻¹]} {e : Fin 2 × Fin N → ℤ} {d : ℤ} (he : IsWeight e d)
    (hρ : U.map ρ.toRingHom = (U.map C).scale (he.isShiftCompatible (unitT R)))
    {w : ℕ → Fin 2} {hn : n ≤ N} (hU : U.IsFramedBy (stackFrame w hn)) (i : Fin n) :
    ∃ g c : Fin 2 × Fin N → R,
      (∀ x, g x ∈ piece ρ (e x - e (stackFrame w hn i.succ (Fin.last i)))) ∧
        (∀ x, c x ∈ piece ρ (e (stackFrame w hn i.succ (Fin.last i)) - e x)) ∧
          ∀ (R' : Type) [CommRing R'] (f : R →+* R'),
            f ∘ g ∈ (U.map f).member (i + 1) ∧ (f ∘ c) ⬝ᵥ (f ∘ g) = 1 ∧
              (∀ v ∈ (U.map f).member i, (f ∘ c) ⬝ᵥ v = 0) ∧
                ∀ v ∈ (U.map f).member (i + 1),
                  v - ((f ∘ c) ⬝ᵥ v) • (f ∘ g) ∈ (U.map f).member i := by
  obtain ⟨M, hM⟩ := hU i.castSucc
  obtain ⟨M', hM'⟩ := hU i.succ
  refine ⟨fun x => M' x (Fin.last i),
    splittingForm (stackFrame w hn i.castSucc) (stackFrame w hn i.succ (Fin.last i)) M,
    fun x => frameMatrix_mem_piece he hρ hM' x _,
    splittingForm_mem_piece fun l => frameMatrix_mem_piece he hρ hM _ l, fun R' _ f => ?_⟩
  have hle : (U.map f).space i.castSucc ≤ (U.map f).space i.succ := (U.map f).le_succ i
  have hc : f ∘ splittingForm (stackFrame w hn i.castSucc)
      (stackFrame w hn i.succ (Fin.last i)) M =
      splittingForm (stackFrame w hn i.castSucc) (stackFrame w hn i.succ (Fin.last i)) (M.map f) :=
    funext fun x => by
      simp [splittingForm, Pi.single_apply, apply_ite f]
  have h := splitting (i := i) (hM.coordMap f) (hM'.coordMap f) hle fun _ => rfl
  rw [hc, (U.map f).member_eq_space (Nat.succ_lt_succ i.2),
    (U.map f).member_eq_space (Nat.lt_succ_of_lt i.2)]
  exact h

end Chain

end CautisKamnitzer

end
