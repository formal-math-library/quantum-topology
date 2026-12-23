/-
Symbols of the elements with divisible defects of a complete algebra over a power series ring.
-/
import Canon.Lemmas.Export.QuantumGroup.DrinfeldLattice.Defects
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Symbols of elements with divisible defects

Let letters `x a` be primitive modulo `X`, with commutators in their span modulo `X`, and let
every element be, modulo `X`, a combination of words in them. Multiplying the legs of the defect
at all of `m` legs of a word of length at most `m` gives `m!` times the word, modulo shorter
words and `X`. Hence an element `X ^ p • u` with divisible defects is, modulo `X ^ (p + 1)`, a
combination of words of length at most `p` times `X ^ p`.

## Main statements

* `Export.DrinfeldLattice.contract_defect_word_mul`: the symbol of a word.
* `Export.DrinfeldLattice.exists_wordSpan_approx`: the approximation by short words.
-/

open PowerSeries
open scoped TensorProduct

noncomputable section

namespace Export.DrinfeldLattice

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]

variable (k A) in
/-- The product of the legs. -/
def contract (n : ℕ) : Power k A n →ₗ[k⟦X⟧] A :=
  Hadic.completionLinearLift k (PiTensorProduct.lift (MultilinearMap.mkPiAlgebraFin k⟦X⟧ n A))

/-- The product of the legs of a pure tensor. -/
theorem contract_pure {n : ℕ} (e : Fin n → A) : contract k A n (pure k e) = (List.ofFn e).prod := by
  rw [contract, pure, Hadic.completionLinearLift_toCompletion, PiTensorProduct.lift.tprod,
    MultilinearMap.mkPiAlgebraFin_apply]

variable {ι : Type*} (x : ι → A)

/-- The product of the letters of a list. -/
def word (l : List ι) : A := (l.map x).prod

/-- The empty word. -/
@[simp] theorem word_nil : word x [] = 1 := rfl

/-- A word with a first letter. -/
theorem word_cons (a : ι) (l : List ι) : word x (a :: l) = x a * word x l := by simp [word]

/-- Concatenation of words. -/
theorem word_append (l l' : List ι) : word x (l ++ l') = word x l * word x l' := by simp [word]

/-- The products of the words of a list. -/
theorem word_flatten (L : List (List ι)) : word x L.flatten = (L.map (word x)).prod := by
  induction L with
  | nil => rfl
  | cons l L ih => rw [List.flatten_cons, word_append, ih, List.map_cons, List.prod_cons]

variable (k) in
/-- The combinations of words of length at most `m`, modulo `X`. -/
def wordSpan (m : ℕ) : Submodule k⟦X⟧ A :=
  multiples k A 1 ⊔ Submodule.span k⟦X⟧ (word x '' {l | l.length ≤ m})

omit [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] in
/-- A short word is a combination of short words. -/
theorem word_mem_wordSpan {m : ℕ} {l : List ι} (h : l.length ≤ m) :
    word x l ∈ wordSpan k x m :=
  Submodule.mem_sup_right (Submodule.subset_span ⟨l, h, rfl⟩)

omit [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] in
/-- The word spans increase. -/
theorem wordSpan_mono {m m' : ℕ} (h : m ≤ m') : wordSpan k x m ≤ wordSpan k x m' :=
  sup_le_sup le_rfl (Submodule.span_mono (Set.image_mono fun _ hl => le_trans hl h))

omit [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] in
/-- Linear maps sending short words into a submodule with the multiples of `X`. -/
theorem map_wordSpan_le {m : ℕ} {W : Submodule k⟦X⟧ A} (f : A →ₗ[k⟦X⟧] A)
    (hX : multiples k A 1 ≤ W) (h : ∀ l : List ι, l.length ≤ m → f (word x l) ∈ W) {y : A}
    (hy : y ∈ wordSpan k x m) : f y ∈ W := by
  have : wordSpan k x m ≤ W.comap f := by
    refine sup_le (fun z hz => hX (map_mem_multiples f hz)) (Submodule.span_le.2 ?_)
    rintro _ ⟨l, hl, rfl⟩
    exact h l hl
  exact this hy

omit [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] in
/-- The multiples of `X` are in every word span. -/
theorem multiples_le_wordSpan (m : ℕ) : multiples k A 1 ≤ wordSpan k x m :=
  le_sup_left

/-- The condition that commutators of letters lie in the span of the letters modulo `X`. -/
def LieClosed (k : Type*) [CommRing k] [Algebra k⟦X⟧ A] : Prop :=
  ∀ a b, x a * x b - x b * x a ∈ multiples k A 1 ⊔ Submodule.span k⟦X⟧ (Set.range x)

variable {x}

omit [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] in
/-- A permutation changes a word by shorter words, modulo `X`. -/
theorem word_sub_word_of_perm (hL : LieClosed x k) {l l' : List ι} (h : l.Perm l') :
    word x l - word x l' ∈ wordSpan k x (l.length - 1) := by
  induction h with
  | nil => simp
  | @cons a l l' hp ih =>
    rw [word_cons, word_cons, ← mul_sub]
    rcases l with _ | ⟨b, l⟩
    · simp [hp.nil_eq.symm]
    · refine map_wordSpan_le x (LinearMap.mulLeft k⟦X⟧ (x a)) (multiples_le_wordSpan x _)
        (fun w hw => ?_) ih
      rw [LinearMap.mulLeft_apply, ← word_cons]
      exact word_mem_wordSpan x (by simp at hw ⊢; omega)
  | swap a b l =>
    rw [word_cons, word_cons, word_cons, word_cons, ← mul_assoc, ← mul_assoc, ← sub_mul]
    have key : multiples k A 1 ⊔ Submodule.span k⟦X⟧ (Set.range x) ≤
        (wordSpan k x (l.length + 1)).comap (LinearMap.mulRight k⟦X⟧ (word x l)) := by
      refine sup_le (fun z hz => multiples_le_wordSpan x _ (mul_right_mem_multiples hz _))
        (Submodule.span_le.2 ?_)
      rintro _ ⟨c, rfl⟩
      change x c * word x l ∈ wordSpan k x (l.length + 1)
      rw [← word_cons]
      exact word_mem_wordSpan x le_rfl
    simpa using key (hL b a)
  | @trans l₁ l₂ l₃ h₁₂ _ ih ih' =>
    rw [← sub_add_sub_cancel (word x l₁) (word x l₂) (word x l₃)]
    rw [← h₁₂.length_eq] at ih'
    exact add_mem ih ih'

variable {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {Δ : ∀ n, A →ₐ[k⟦X⟧] Power k A n}
  (hx : ∀ a, IsPrimModH ε Δ (x a))

include hx

omit [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] in
/-- The defects of a word at more legs than it has letters are divisible by `X`. -/
theorem defect_word_mem {n : ℕ} : ∀ (w : List ι) (S : Finset (Fin n)), w.length < S.card →
    defect ε Δ S (word x w) ∈ multiples k (Power k A n) 1
  | [], S, h => by
    rw [word_nil, defect_one ε Δ (Finset.card_pos.1 h)]
    exact zero_mem _
  | a :: w, S, h => by
    classical
    rw [word_cons, defect_mul]
    refine Submodule.sum_mem _ fun p hp => ?_
    have hc := Finset.card_union_le p.1 p.2
    rw [(Finset.mem_filter.1 hp).2] at hc
    by_cases h1 : 2 ≤ p.1.card
    · exact mul_right_mem_multiples (multiples_anti (by omega) ((hx a).mem n p.1)) _
    · rw [List.length_cons] at h
      exact mul_left_mem_multiples _ (defect_word_mem w p.2 (by omega))

omit [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] in
/-- The defect of a word with a first letter at as many legs as letters, modulo `X`. -/
theorem defect_word_cons_sub_mem {n : ℕ} (a : ι) (w : List ι)
    (S : Finset (Fin n)) (hS : S.card = w.length + 1) :
    defect ε Δ S (word x (a :: w)) -
        ∑ l ∈ S, defect ε Δ (S.erase l) (word x w) * leg k l (x a) ∈
      multiples k (Power k A n) 1 := by
  rw [word_cons, defect_mul]
  set F := (S.powerset ×ˢ S.powerset).filter (fun p => p.1 ∪ p.2 = S)
  have hsub : S.image (fun l => (({l} : Finset (Fin n)), S.erase l)) ⊆ F := by
    intro p hp
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hp
    simp only [F, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset,
      Finset.singleton_subset_iff]
    refine ⟨⟨hl, Finset.erase_subset _ _⟩, ?_⟩
    rw [← Finset.insert_eq, Finset.insert_erase hl]
  rw [← Finset.sum_sdiff hsub, Finset.sum_image (fun l _ l' _ e => by simpa using congrArg Prod.fst e),
    add_sub_assoc, ← Finset.sum_sub_distrib]
  refine add_mem (Submodule.sum_mem _ fun p hp => ?_) (Submodule.sum_mem _ fun l _ => ?_)
  · obtain ⟨hpF, hni⟩ := Finset.mem_sdiff.1 hp
    simp only [F, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hpF
    rcases p with ⟨B, C⟩
    obtain ⟨⟨hB, hC⟩, hBC⟩ := hpF
    by_cases h1 : 2 ≤ B.card
    · exact mul_right_mem_multiples (multiples_anti (by omega) ((hx a).mem n B)) _
    · refine mul_left_mem_multiples _ (defect_word_mem hx w C ?_)
      have hc := Finset.card_union_le B C
      rw [hBC] at hc
      by_contra hlt
      obtain ⟨l, rfl⟩ := Finset.card_eq_one.1 (show B.card = 1 by omega)
      refine hni (Finset.mem_image.2 ⟨l, Finset.singleton_subset_iff.1 hB, ?_⟩)
      have hd : S.erase l ⊆ C := fun y hy => by
        obtain ⟨hyl, hyS⟩ := Finset.mem_erase.1 hy
        rw [← hBC] at hyS
        simpa [hyl] using hyS
      have hl : l ∈ S := Finset.singleton_subset_iff.1 hB
      rw [Finset.eq_of_subset_of_card_le hd (by rw [Finset.card_erase_of_mem hl]; omega)]
  · have hcomm : defect ε Δ {l} (x a) * defect ε Δ (S.erase l) (word x w) =
        defect ε Δ (S.erase l) (word x w) * defect ε Δ {l} (x a) :=
      commute_qMap ε (by simp) _ _
    rw [hcomm, ← mul_sub]
    exact mul_left_mem_multiples _ ((hx a).single n l)

/-- The symbol of a word: multiplying the legs of its defect at as many legs as it has letters,
times words in the other legs, gives the factorial times the concatenation. -/
theorem contract_defect_word_mul (hL : LieClosed x k) {n : ℕ} :
    ∀ (w : List ι) (S : Finset (Fin n)) (e : Fin n → List ι), S.card = w.length →
      (∀ l ∈ S, e l = []) →
      contract k A n (defect ε Δ S (word x w) * pure k (fun l => word x (e l))) -
          w.length.factorial • word x (w ++ (List.ofFn e).flatten) ∈
        wordSpan k x ((w ++ (List.ofFn e).flatten).length - 1)
  | [], S, e, hS, _ => by
    classical
    obtain rfl : S = ∅ := Finset.card_eq_zero.1 hS
    have h1 : defect ε Δ (∅ : Finset (Fin n)) (1 : A) = 1 := by
      rw [defect, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one,
        show (1 : Power k A n) = pure k 1 by rw [pure, ← PiTensorProduct.one_def, map_one],
        qMap_pure]
      simp [pure, augUnit_apply, ← Pi.one_def]
    rw [word_nil, h1, one_mul, contract_pure, List.length_nil, Nat.factorial_zero, one_smul,
      List.nil_append, word_flatten, List.map_ofFn, Function.comp_def, sub_self]
    exact zero_mem _
  | a :: w, S, e, hS, he => by
    classical
    set N := ((a :: w) ++ (List.ofFn e).flatten).length - 1 with hN
    have hcongr := multiples_le_wordSpan x N (map_mem_multiples (contract k A n)
      (mul_right_mem_multiples (defect_word_cons_sub_mem hx a w S (by simpa using hS))
        (pure k fun l => word x (e l))))
    have hterm : ∀ l ∈ S,
        contract k A n (defect ε Δ (S.erase l) (word x w) * leg k l (x a) *
            pure k (fun j => word x (e j))) -
          w.length.factorial • word x ((a :: w) ++ (List.ofFn e).flatten) ∈ wordSpan k x N :=
      fun l hl => by
      set e' := Function.update e l [a]
      have hp : (fun j => Pi.mulSingle (M := fun _ => A) l (x a) j * word x (e j)) =
          fun j => word x (e' j) := funext fun j => by
        by_cases hj : j = l
        · subst hj; simp [e', he _ hl, word]
        · simp [e', hj]
      have hperm : (w ++ (List.ofFn e').flatten).Perm ((a :: w) ++ (List.ofFn e).flatten) := by
        have hflat : ∀ f : Fin n → List ι,
            (((List.ofFn f).flatten : List ι) : Multiset ι) = ∑ j, (f j : Multiset ι) := fun f => by
          have : ∀ L : List (List ι), ((L.flatten : List ι) : Multiset ι) =
              (L.map (fun b : List ι => Multiset.ofList b)).sum := fun L => by
            induction L with
            | nil => rfl
            | cons b L ih => simp [← Multiset.coe_add, ih]
          rw [this, List.map_ofFn, List.sum_ofFn, Function.comp_def]
        refine Multiset.coe_eq_coe.1 ?_
        rw [← Multiset.coe_add, ← Multiset.coe_add, hflat, hflat,
          Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ l),
          Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ l) (fun j => (e j : Multiset ι))]
        rw [Finset.sum_congr rfl fun j hj => by
          rw [show e' j = e j from Function.update_of_ne (by simpa using hj) _ _]]
        simp only [e', Function.update_self, he l hl, Multiset.coe_nil, zero_add,
          ← Multiset.cons_coe, ← Multiset.singleton_add]
        abel
      have ih := contract_defect_word_mul hL w (S.erase l) e'
        (by rw [Finset.card_erase_of_mem hl, hS]; rfl)
        fun j hj => by
          obtain ⟨hjl, hjS⟩ := Finset.mem_erase.1 hj
          simp [e', hjl, he j hjS]
      rw [hperm.length_eq, ← hN] at ih
      rw [mul_assoc, leg, pure_mul_pure, Pi.mul_def, hp]
      have hperm' := word_sub_word_of_perm (k := k) hL hperm
      rw [hperm.length_eq, ← hN] at hperm'
      convert add_mem ih (nsmul_mem hperm' w.length.factorial) using 1
      rw [smul_sub]
      abel
    have hsum := Submodule.sum_mem _ hterm
    rw [Finset.sum_sub_distrib, Finset.sum_const, hS, smul_smul, List.length_cons,
      ← Nat.factorial_succ, ← map_sum, ← Finset.sum_mul] at hsum
    convert add_mem hcongr hsum using 1
    rw [List.length_cons, sub_mul, map_sub]
    abel

variable (ε Δ) in
omit hx in
/-- The elements whose defects at all of the legs are divisible. -/
def lattice : Submodule k⟦X⟧ A :=
  ⨅ n, (multiples k (Power k A n) n).comap (defect ε Δ (Finset.univ : Finset (Fin n)))

omit hx [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] in
/-- Membership in the lattice. -/
theorem mem_lattice {v : A} : v ∈ lattice ε Δ ↔ ∀ n,
    defect ε Δ (Finset.univ : Finset (Fin n)) v ∈ multiples k (Power k A n) n := by
  simp [lattice]

omit hx [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] in
/-- The strong lattice is in the lattice. -/
theorem strongLattice_le_lattice : strongLattice ε Δ ≤ lattice ε Δ := fun v hv =>
  mem_lattice.2 fun n => by simpa using (mem_strongLattice ε Δ).1 hv n Finset.univ

/-- An element with divisible defects that is a multiple of `X ^ p` is, modulo `X ^ (p + 1)`, a
combination of `X ^ p` times words of at most `p` letters. -/
theorem exists_wordSpan_approx [Algebra ℚ k] (hL : LieClosed x k)
    (hgen : ∀ u : A, ∃ m, u ∈ wordSpan k x m) {v u : A} {p : ℕ}
    (hv : v ∈ lattice ε Δ) (hu : v = (X ^ p : k⟦X⟧) • u) :
    ∃ f ∈ Submodule.span k⟦X⟧ (word x '' {l | l.length ≤ p}),
      v - (X ^ p : k⟦X⟧) • f ∈ multiples k A (p + 1) := by
  classical
  let J : Submodule k⟦X⟧ A :=
    (multiples k A (p + 1)).comap (LinearMap.lsmul k⟦X⟧ A (X ^ p))
  have hJX : multiples k A 1 ≤ J := fun z hz => by
    obtain ⟨y, rfl⟩ := mem_multiples.1 hz
    exact mem_multiples.2 ⟨y, by rw [LinearMap.lsmul_apply, smul_smul, ← pow_add]⟩
  let op : ℕ → A →ₗ[k⟦X⟧] A := fun m =>
    contract k A m ∘ₗ defect ε Δ (Finset.univ : Finset (Fin m))
  have step : ∀ m, p ≤ m → u ∈ wordSpan k x (m + 1) ⊔ J → u ∈ wordSpan k x m ⊔ J := by
    intro m hm hum
    obtain ⟨f, hf, j, hj, e⟩ := Submodule.mem_sup.1 hum
    have hop : op (m + 1) u ∈ J := by
      change (X ^ p : k⟦X⟧) • op (m + 1) u ∈ multiples k A (p + 1)
      rw [← map_smul, ← hu]
      exact multiples_anti (by omega)
        (map_mem_multiples (contract k A (m + 1)) (mem_lattice.1 hv (m + 1)))
    have hopj : op (m + 1) j ∈ J := by
      change (X ^ p : k⟦X⟧) • op (m + 1) j ∈ multiples k A (p + 1)
      rw [← map_smul]
      exact map_mem_multiples _ hj
    have hopf : op (m + 1) f ∈ J := by
      rw [← e, map_add] at hop
      exact (Submodule.add_mem_iff_left _ hopj).1 hop
    let L : A →ₗ[k⟦X⟧] A := op (m + 1) - (m + 1).factorial • LinearMap.id
    have hdiff : L f ∈ wordSpan k x m := by
      refine map_wordSpan_le x L (multiples_le_wordSpan x m) (fun l hl => ?_) hf
      rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
      rcases hl.lt_or_eq with hlt | hle
      · refine sub_mem (multiples_le_wordSpan x m (map_mem_multiples (contract k A (m + 1))
          (defect_word_mem hx l (Finset.univ : Finset (Fin (m + 1)))
            (by rw [Finset.card_univ, Fintype.card_fin]; exact hlt)))) (nsmul_mem (word_mem_wordSpan x
            (by omega)) _)
      · have h := contract_defect_word_mul hx hL l (Finset.univ : Finset (Fin (m + 1)))
          (fun _ => []) (by simp [hle]) fun _ _ => rfl
        have h1 : (pure k fun _ : Fin (m + 1) => word x ([] : List ι)) = 1 := by
          rw [pure, show (fun _ : Fin (m + 1) => word x ([] : List ι)) = 1 from rfl,
            ← PiTensorProduct.one_def, map_one]
        have h2 : (List.ofFn fun _ : Fin (m + 1) => ([] : List ι)).flatten = [] := by simp
        rw [h1, mul_one, h2, List.append_nil, hle, Nat.add_sub_cancel] at h
        exact h
    have hfac : ((m + 1).factorial : k⟦X⟧) • f ∈ wordSpan k x m ⊔ J := by
      rw [Nat.cast_smul_eq_nsmul,
        show (m + 1).factorial • f = op (m + 1) f - L f by simp [L]]
      exact sub_mem (Submodule.mem_sup_right hopf) (Submodule.mem_sup_left hdiff)
    have hunit : IsUnit ((m + 1).factorial : k⟦X⟧) := by
      simpa using (IsUnit.mk0 ((m + 1).factorial : ℚ)
        (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))).map (algebraMap ℚ k⟦X⟧)
    obtain ⟨c, hc⟩ := hunit
    rw [← e]
    refine add_mem ?_ (Submodule.mem_sup_right hj)
    have := Submodule.smul_mem _ ((c⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) hfac
    rwa [smul_smul, ← hc, Units.inv_mul, one_smul] at this
  obtain ⟨m, hm⟩ := hgen u
  have down : ∀ d, u ∈ wordSpan k x (p + d) ⊔ J → u ∈ wordSpan k x p ⊔ J := by
    intro d
    induction d with
    | zero => exact id
    | succ d ih => exact fun h => ih (step (p + d) (Nat.le_add_right _ _) h)
  have hup : u ∈ wordSpan k x p ⊔ J :=
    down m (Submodule.mem_sup_left (wordSpan_mono x (Nat.le_add_left m p) hm))
  rw [wordSpan, sup_comm (multiples k A 1), sup_assoc, sup_eq_right.2 hJX] at hup
  obtain ⟨f, hf, j, hj, e⟩ := Submodule.mem_sup.1 hup
  refine ⟨f, hf, ?_⟩
  rw [hu, ← e, smul_add, add_sub_cancel_left]
  exact hj

end Export.DrinfeldLattice

end
