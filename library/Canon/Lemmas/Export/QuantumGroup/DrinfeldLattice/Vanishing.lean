/-
A vanishing criterion for functionals on the elements with divisible defects.
-/
import Canon.Lemmas.Export.QuantumGroup.DrinfeldLattice.Symbols
import Mathlib.Algebra.CharP.Basic
import Mathlib.Data.List.Perm.Basic

/-!
# Functionals that vanish on brackets

The letters are root letters `y r` and Cartan letters `h i`, with `[h i, y r] = γ r i • y r`, each
`γ r` non-zero. A functional that kills the multiples by `X` of the lattice, the rescaled
brackets, a layer of the lattice and the rescaled products of Cartan letters kills the lattice:
by descending induction on the layer and induction on the number of root letters, the bracket of
a root letter with a word expresses the word through words with fewer root letters.

## Main statements

* `Export.DrinfeldLattice.eq_zero_of_kills_brackets`: the criterion.
-/

open PowerSeries

noncomputable section

namespace Export.DrinfeldLattice

variable {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
  {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {Δ : ∀ n, A →ₐ[k⟦X⟧] Power k A n} {ι : Type*} {x : ι → A}

variable (k x) in
/-- A product of rescaled letters. -/
def scaled (l : List ι) : A := word (fun a => (X : k⟦X⟧) • x a) l

/-- A product of rescaled letters is a multiple of the word. -/
theorem scaled_eq : ∀ l : List ι, scaled k x l = (X ^ l.length : k⟦X⟧) • word x l
  | [] => by simp [scaled]
  | a :: l => by
    rw [scaled, word_cons, ← scaled, scaled_eq l, smul_mul_smul_comm, List.length_cons,
      ← pow_succ', word_cons]

/-- Concatenation of products of rescaled letters. -/
theorem scaled_append (l l' : List ι) : scaled k x (l ++ l') = scaled k x l * scaled k x l' :=
  word_append _ _ _

/-- A product of rescaled letters with a first letter. -/
theorem scaled_cons (a : ι) (l : List ι) :
    scaled k x (a :: l) = ((X : k⟦X⟧) • x a) * scaled k x l :=
  word_cons _ _ _

/-- Products of rescaled letters are in the strong lattice. -/
theorem scaled_mem (hx : ∀ a, IsPrimModH ε Δ (x a)) :
    ∀ l : List ι, scaled k x l ∈ strongLattice ε Δ
  | [] => one_mem_strongLattice ε Δ
  | a :: l => by
    rw [scaled_cons]
    exact mul_mem_strongLattice ε Δ (hx a).X_smul_mem (scaled_mem hx l)

/-- A product of rescaled letters is divisible by the power of their number. -/
theorem scaled_mem_multiples (l : List ι) : scaled k x l ∈ multiples k A l.length := by
  rw [scaled_eq]
  exact smul_mem_multiples _ _

/-- A permutation changes a product of rescaled letters by `X` times the strong lattice. -/
theorem exists_scaled_sub_of_perm (hx : ∀ a, IsPrimModH ε Δ (x a)) {l l' : List ι}
    (h : l.Perm l') :
    ∃ z ∈ strongLattice ε Δ, scaled k x l - scaled k x l' = (X : k⟦X⟧) • z := by
  induction h with
  | nil => exact ⟨0, zero_mem _, by simp⟩
  | cons a _ ih =>
    obtain ⟨z, hz, e⟩ := ih
    exact ⟨_, mul_mem_strongLattice ε Δ (hx a).X_smul_mem hz,
      by rw [scaled_cons, scaled_cons, ← mul_sub, e, mul_smul_comm]⟩
  | swap a b l =>
    refine ⟨_, mul_mem_strongLattice ε Δ ((hx b).commutator (hx a)).X_smul_mem (scaled_mem hx l),
      ?_⟩
    simp only [scaled_cons, smul_mul_assoc, mul_smul_comm, smul_smul, sub_mul, smul_sub, mul_assoc]
  | trans _ _ ih ih' =>
    obtain ⟨z, hz, e⟩ := ih
    obtain ⟨z', hz', e'⟩ := ih'
    exact ⟨_, add_mem hz hz', by rw [smul_add, ← e, ← e']; abel⟩

variable {R I : Type*} {y : R → A} {h : I → A} {γ : R → I → k}

/-- **Vanishing criterion**: a functional that kills the multiples by `X`, the rescaled brackets,
a layer and the rescaled products of Cartan letters vanishes on the lattice. -/
theorem eq_zero_of_kills_brackets [CharZero k] [Algebra ℚ k]
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
    (hx : ∀ a, IsPrimModH ε Δ (Sum.elim y h a)) (hL : LieClosed (Sum.elim y h) k)
    (hgen : ∀ u : A, ∃ m, u ∈ wordSpan k (Sum.elim y h) m)
    (hweight : ∀ r i, h i * y r - y r * h i = (C (γ r i) : k⟦X⟧) • y r)
    (hγ : ∀ r, ∃ i, γ r i ≠ 0)
    (ψ : A →+ k) (hψ : ∀ (c : k) v, ψ ((C c : k⟦X⟧) • v) = c * ψ v)
    (h0 : ∀ v ∈ lattice ε Δ, ψ ((X : k⟦X⟧) • v) = 0)
    (hbr : ∀ a ∈ lattice ε Δ, ∀ b ∈ lattice ε Δ, ∀ z,
      (X : k⟦X⟧) • z = a * b - b * a → ψ z = 0)
    (hcont : ∃ N, ∀ v ∈ lattice ε Δ, v ∈ multiples k A N → ψ v = 0)
    (hcartan : ∀ l : List I, ψ (scaled k (Sum.elim y h) (l.map Sum.inr)) = 0)
    {v : A} (hv : v ∈ lattice ε Δ) : ψ v = 0 := by
  classical
  set x := Sum.elim y h with hxdef
  obtain ⟨N, hN⟩ := hcont
  have hstrong : ∀ {z}, z ∈ strongLattice ε Δ → z ∈ lattice ε Δ := fun hz =>
    strongLattice_le_lattice hz
  have hscal : ∀ (c : k⟦X⟧) z, z ∈ lattice ε Δ → ψ (c • z) = constantCoeff c * ψ z :=
    fun c z hz => by
    conv_lhs => rw [eq_X_mul_shift_add_const c]
    rw [add_smul, mul_smul, map_add, h0 _ (Submodule.smul_mem _ _ hz), zero_add, hψ]
  suffices key : ∀ m j, N ≤ j + m → ∀ v ∈ lattice ε Δ, v ∈ multiples k A j → ψ v = 0 from
    key N 0 (by omega) v hv (mem_multiples.2 ⟨v, by simp⟩)
  intro m
  induction m with
  | zero => exact fun j hj v hv hvj => hN v hv (multiples_anti (by omega) hvj)
  | succ m ih =>
    intro j hj v hv hvj
    have hnext := ih (j + 1) (by omega)
    let P : List (R ⊕ I) → A := scaled k x
    have hperm : ∀ l l' : List (R ⊕ I), l.Perm l' → ψ (P l) = ψ (P l') := fun l l' hp => by
      obtain ⟨z, hz, e⟩ := exists_scaled_sub_of_perm hx hp
      rw [← sub_eq_zero, ← map_sub, e]
      exact h0 z (hstrong hz)
    suffices hall : ∀ c, ∀ l : List (R ⊕ I), l.countP Sum.isLeft < c → l.length = j →
        ψ (P l) = 0 by
      obtain ⟨u, hu⟩ := mem_multiples.1 hvj
      obtain ⟨f, hf, hfv⟩ := exists_wordSpan_approx hx hL hgen hv hu
      let W : Submodule k⟦X⟧ A :=
        { carrier := {z | (X ^ j : k⟦X⟧) • z ∈ lattice ε Δ ∧ ψ ((X ^ j : k⟦X⟧) • z) = 0}
          zero_mem' := by simp
          add_mem' := fun {a b} ha hb =>
            ⟨by rw [smul_add]; exact add_mem ha.1 hb.1, by rw [smul_add, map_add, ha.2, hb.2, add_zero]⟩
          smul_mem' := fun c z hz =>
            ⟨by rw [smul_comm]; exact Submodule.smul_mem _ _ hz.1,
              by rw [smul_comm, hscal c _ hz.1, hz.2, mul_zero]⟩ }
      have hfW : f ∈ W := by
        refine Submodule.span_le.2 ?_ hf
        rintro _ ⟨l, hl, rfl⟩
        have e : (X ^ j : k⟦X⟧) • word x l = (X ^ (j - l.length) : k⟦X⟧) • P l := by
          simp only [P]
          rw [scaled_eq, smul_smul, ← pow_add, Nat.sub_add_cancel hl]
        refine ⟨by rw [e]; exact Submodule.smul_mem _ _ (hstrong (scaled_mem hx l)), ?_⟩
        rw [e, hscal _ _ (hstrong (scaled_mem hx l))]
        rcases (show l.length ≤ j from hl).lt_or_eq with hlt | heq
        · rw [map_pow, constantCoeff_X, zero_pow (by omega), zero_mul]
        · rw [hall _ l (Nat.lt_succ_self _) heq, mul_zero]
      have hrest := hnext _ (sub_mem hv hfW.1) hfv
      rwa [map_sub, hfW.2, sub_zero] at hrest
    intro c
    induction c with
    | zero => exact fun l hl => absurd hl (Nat.not_lt_zero _)
    | succ c ihc =>
      intro l hl hlen
      set L := l.filter fun a => !a.isLeft with hLdef
      set S := l.filter Sum.isLeft with hSdef
      have hSL : (S ++ L).Perm l := List.filter_append_perm _ l
      have hcount : S.length ≤ c := by
        rw [hSdef, ← List.countP_eq_length_filter]; omega
      obtain ⟨M, hM⟩ : ∃ M : List I, L = M.map Sum.inr := by
        refine ⟨l.filterMap Sum.getRight?, ?_⟩
        rw [hLdef]
        clear * -
        induction l with
        | nil => rfl
        | cons a l ih => cases a <;> simpa [List.filter_cons, List.filterMap_cons] using ih
      rcases hS : S with _ | ⟨r₀, T⟩
      · rw [← hperm _ _ hSL, hS, List.nil_append, hM]
        exact hcartan M
      · rw [← hperm _ _ hSL, hS]
        obtain ⟨r, rfl⟩ : ∃ r, r₀ = Sum.inl r := by
          have := List.of_mem_filter (hSdef ▸ hS ▸ List.mem_cons_self : r₀ ∈ l.filter Sum.isLeft)
          cases r₀ with
          | inl r => exact ⟨r, rfl⟩
          | inr i => simp at this
        have hTroot : T.countP Sum.isLeft = T.length := List.countP_eq_length.2 fun b hb =>
          List.of_mem_filter (hSdef ▸ hS ▸ List.mem_cons_of_mem _ hb : b ∈ l.filter Sum.isLeft)
        rw [hS, List.length_cons] at hcount
        obtain ⟨i, hi⟩ := hγ r
        -- the derivation by the root letter
        let δ : A → A := fun u => y r * u - u * y r
        have hδmul : ∀ a b, δ (a * b) = δ a * b + a * δ b := fun a b => by
          simp only [δ, sub_mul, mul_sub, mul_assoc]; abel
        have hδH : ∀ n : I, δ ((X : k⟦X⟧) • h n) =
            (C (-γ r n) : k⟦X⟧) • ((X : k⟦X⟧) • y r) := fun n => by
          simp only [δ, mul_smul_comm, smul_mul_assoc, ← smul_sub]
          rw [← neg_sub (h n * y r), hweight, map_neg, neg_smul, smul_neg, smul_comm]
        -- a bracket applied factor by factor
        have hderiv : ∀ (M A' B : List (R ⊕ I)), (∀ M₁ b M₂, M = M₁ ++ b :: M₂ →
            ψ (P (A' ++ M₁) * δ ((X : k⟦X⟧) • x b) * P (M₂ ++ B)) = 0) →
            ψ (P A' * δ (P M) * P B) = 0 := by
          intro M
          induction M with
          | nil => intro A' B _; simp [P, δ, scaled]
          | cons b M ihM =>
            intro A' B hM'
            rw [show P (b :: M) = ((X : k⟦X⟧) • x b) * P M from scaled_cons _ _, hδmul, mul_add,
              add_mul, map_add]
            have t1 := hM' [] b M rfl
            rw [List.append_nil, show P (M ++ B) = P M * P B from scaled_append _ _] at t1
            have t2 := ihM (A' ++ [b]) B fun M₁ b' M₂ eM => by
              have := hM' (b :: M₁) b' M₂ (by rw [eM]; rfl)
              simpa using this
            rw [show P (A' ++ [b]) = P A' * ((X : k⟦X⟧) • x b) by simp [P, scaled, word]] at t2
            simp only [mul_assoc] at t1 t2 ⊢
            rw [t1, t2, add_zero]
        -- a bracket with a root letter inside a product with fewer root letters
        have hsubst : ∀ (A' B : List (R ⊕ I)) (b : R ⊕ I), (A' ++ B).length + 1 = j →
            (A' ++ B).countP Sum.isLeft + 1 < c →
            ψ (P A' * δ ((X : k⟦X⟧) • x b) * P B) = 0 := by
          intro A' B b hlAB hcAB
          obtain ⟨u, hu, f, hf, e⟩ := Submodule.mem_sup.1 (hL (Sum.inl r) b)
          let W : Submodule k⟦X⟧ A :=
            { carrier := {z | (X : k⟦X⟧) • z ∈ strongLattice ε Δ ∧
                ψ (P A' * ((X : k⟦X⟧) • z) * P B) = 0}
              zero_mem' := by simp
              add_mem' := fun {a b} ha hb =>
                ⟨by rw [smul_add]; exact add_mem ha.1 hb.1, by
                  rw [smul_add, mul_add, add_mul, map_add, ha.2, hb.2, add_zero]⟩
              smul_mem' := fun c z hz =>
                ⟨by rw [smul_comm]; exact Submodule.smul_mem _ _ hz.1, by
                  rw [smul_comm, mul_smul_comm, smul_mul_assoc, hscal c _ (hstrong
                    (mul_mem_strongLattice ε Δ (mul_mem_strongLattice ε Δ (scaled_mem hx A') hz.1)
                      (scaled_mem hx B))), hz.2, mul_zero]⟩ }
          have hfW : f ∈ W := by
            refine Submodule.span_le.2 ?_ hf
            rintro _ ⟨b', rfl⟩
            refine ⟨(hx b').X_smul_mem, ?_⟩
            rw [show P A' * ((X : k⟦X⟧) • x b') * P B = P (A' ++ b' :: B) by
              simp [P, scaled, word, mul_assoc]]
            refine ihc _ ?_ ?_
            · simp only [List.countP_append, List.countP_cons] at hcAB ⊢
              split <;> omega
            · simp only [List.length_append, List.length_cons] at hlAB ⊢
              omega
          have hδ : δ ((X : k⟦X⟧) • x b) = (X : k⟦X⟧) • u + (X : k⟦X⟧) • f := by
            rw [← smul_add, e]
            simp only [δ, mul_smul_comm, smul_mul_assoc, ← smul_sub]
            rfl
          have hu2 : (X : k⟦X⟧) • u ∈ strongLattice ε Δ := by
            have hmem := ((hx (Sum.inl r)).commutator (hx b)).X_smul_mem
            rw [← e, smul_add] at hmem
            exact (Submodule.add_mem_iff_left _ hfW.1).1 hmem
          rw [hδ, mul_add, add_mul, map_add, hfW.2, add_zero]
          refine hnext _ (hstrong (mul_mem_strongLattice ε Δ
            (mul_mem_strongLattice ε Δ (scaled_mem hx A') hu2) (scaled_mem hx B)))
            (multiples_anti (le_of_eq ?_) (mul_mem_multiples (mul_mem_multiples
              (scaled_mem_multiples A') (show (X : k⟦X⟧) • u ∈ multiples k A 2 from ?_))
              (scaled_mem_multiples B)))
          · simp only [List.length_append] at hlAB
            omega
          · obtain ⟨w, rfl⟩ := mem_multiples.1 hu
            exact mem_multiples.2 ⟨w, by rw [smul_smul, pow_one, ← sq]⟩
        suffices hM' : ∀ s p, ∀ M : List I, M.length = s → p + M.length + T.length + 1 = j →
            ψ (P (Sum.inl r :: (List.replicate p (Sum.inr i) ++ M.map Sum.inr ++ T))) = 0 by
          have := hM' M.length 0 M rfl (by
            have := hSL.length_eq
            rw [hS, hM] at this
            simp only [List.length_append, List.length_cons, List.length_map] at this
            omega)
          rw [List.replicate_zero, List.nil_append, ← hM] at this
          rw [← this]
          exact hperm _ _ (List.Perm.cons _ List.perm_append_comm)
        intro s
        induction s using Nat.strong_induction_on with
        | _ s ihs =>
          intro p M hMs hlen'
          set A₀ : List (R ⊕ I) := List.replicate (p + 1) (Sum.inr i) with hA₀
          have hPapp : ∀ a b : List (R ⊕ I), P (a ++ b) = P a * P b := fun a b => scaled_append a b
          have hzero : ψ (δ (P (A₀ ++ M.map Sum.inr ++ T))) = 0 :=
            hbr _ (hstrong (hx (Sum.inl r)).X_smul_mem) _ (hstrong (scaled_mem hx _)) _ (by
              simp only [δ, smul_sub, smul_mul_assoc, mul_smul_comm]; rfl)
          rw [hPapp, hPapp, hδmul, hδmul, add_mul, map_add, map_add] at hzero
          have t3 : ψ (P A₀ * P (M.map Sum.inr) * δ (P T)) = 0 := by
            have := hderiv T (A₀ ++ M.map Sum.inr) [] fun T₁ b T₂ eT => by
              refine hsubst _ _ _ ?_ ?_
              · simp [A₀, eT] at hlen' ⊢; omega
              · have hc' : T.countP Sum.isLeft = T₁.countP Sum.isLeft + (b :: T₂).countP Sum.isLeft :=
                  by rw [eT, List.countP_append]
                have hb : b.isLeft = true := by
                  rcases Bool.eq_false_or_eq_true b.isLeft with h' | h'
                  · exact h'
                  · exfalso
                    have hlt := List.countP_eq_length.1 hTroot b (by simp [eT])
                    simp [h'] at hlt
                rw [List.countP_cons, hb, hTroot] at hc'
                simp [A₀, List.countP_replicate, List.countP_map, Function.comp_def] at hc' ⊢
                omega
            simpa [hPapp, P, scaled] using this
          have t2 : ψ (P A₀ * δ (P (M.map Sum.inr)) * P T) = 0 := by
            refine hderiv _ A₀ T fun M₁ b M₂ eM => ?_
            obtain ⟨M₁', M₂'', rfl, rfl, hb⟩ := List.map_eq_append_iff.1 eM
            obtain ⟨n, M₂', rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 hb
            rw [show x (Sum.inr n) = h n from rfl, hδH, mul_smul_comm, smul_mul_assoc, hψ]
            refine mul_eq_zero_of_right _ ?_
            have := ihs (M₁' ++ M₂').length (by simp at hMs ⊢; omega) (p + 1) (M₁' ++ M₂') rfl
              (by simp at hlen' ⊢; omega)
            rw [← this, show P (A₀ ++ M₁'.map Sum.inr) * ((X : k⟦X⟧) • y r) *
              P (M₂'.map Sum.inr ++ T) =
                P (A₀ ++ M₁'.map Sum.inr ++ Sum.inl r :: (M₂'.map Sum.inr ++ T)) by
                simp [P, scaled, word, x, mul_assoc]]
            refine hperm _ _ (List.perm_middle.trans ?_)
            simp [A₀]
          have t1 : ∀ n, ∀ B B' : List (R ⊕ I), ψ
            (P B * δ (P (List.replicate (n + 1) (Sum.inr i))) * P B') =
              -(((n + 1 : ℕ) : k) * γ r i) *
                ψ (P (Sum.inl r :: (B ++ List.replicate n (Sum.inr i) ++ B'))) := by
            intro n
            induction n with
            | zero =>
              intro B B'
              rw [show P (List.replicate 1 (Sum.inr i)) = (X : k⟦X⟧) • h i by
                simp [P, scaled, word, x], hδH, mul_smul_comm, smul_mul_assoc, hψ,
                show P B * ((X : k⟦X⟧) • y r) * P B' = P (B ++ Sum.inl r :: B') by
                  simp [P, scaled, word, x, mul_assoc],
                hperm _ _ List.perm_middle]
              simp
            | succ n ihn =>
              intro B B'
              rw [show P (List.replicate (n + 2) (Sum.inr i)) =
                ((X : k⟦X⟧) • h i) * P (List.replicate (n + 1) (Sum.inr i)) from rfl, hδmul,
                mul_add, add_mul, map_add, hδH, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, hψ]
              have e1 : P B * ((X : k⟦X⟧) • y r * P (List.replicate (n + 1) (Sum.inr i))) * P B' =
                  P (B ++ Sum.inl r :: (List.replicate (n + 1) (Sum.inr i) ++ B')) := by
                simp [P, scaled, word, x, mul_assoc]
              have e2 : P B * (((X : k⟦X⟧) • h i) *
                  δ (P (List.replicate (n + 1) (Sum.inr i)))) * P B' =
                  P (B ++ [Sum.inr i]) * δ (P (List.replicate (n + 1) (Sum.inr i))) * P B' := by
                simp [P, scaled, word, x, mul_assoc]
              rw [e1, e2, ihn, hperm _ _ List.perm_middle]
              have hp : (Sum.inl r :: (B ++ [Sum.inr i] ++ List.replicate n (Sum.inr i) ++ B')).Perm
                  (Sum.inl r :: (B ++ List.replicate (n + 1) (Sum.inr i) ++ B')) := by
                simp [List.replicate_succ]
              rw [hperm _ _ hp, List.append_assoc B]
              push_cast
              ring
          have t1' := t1 p [] (M.map Sum.inr ++ T)
          rw [show P ([] : List (R ⊕ I)) = 1 from rfl, one_mul, hPapp, ← mul_assoc,
            List.nil_append, ← List.append_assoc] at t1'
          rw [t2, t3, add_zero, add_zero, hA₀, t1', mul_eq_zero] at hzero
          exact hzero.resolve_left
            (neg_ne_zero.2 (mul_ne_zero (Nat.cast_ne_zero.2 p.succ_ne_zero) hi))

end Export.DrinfeldLattice

end
