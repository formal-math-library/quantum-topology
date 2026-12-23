import Canon.Bridge.Proofs.CraneYetter.Moves.Exchange
import Canon.Bridge.Proofs.CraneYetter.Moves.Local

/-!
# The local factors of the elementary moves

For the positions `0, 2, 4`, for `0, 2, 4, 5` and for `0, 2, 3, 4, 5` the local factors of the two
sides of an elementary move agree up to the power of the dimension counting the interior vertices
and edges, by the identities of three simplices with three, two with four and one with five.

## Main results

* `CraneYetter.Bridge.localSum_three_three`, `CraneYetter.Bridge.localSum_two_four`,
  `CraneYetter.Bridge.localSum_one_five`.
-/

open CategoryTheory MonoidalCategory Canon Canon.StateSum Module

namespace CraneYetter.Bridge

universe w v u t i

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFiniteSemisimpleSpherical k C] {ι : Type i}
  {J : ι → C}

/-- The factor of a simplex, with its faces listed by their vertices. -/
theorem term_eq_of_const {M : ℕ} {V : Type t} (pos : Bool) (E : FrameFamily k J M)
    (f : (Fin 3 → V) → ι) (j : (Fin 4 → V) → Fin M) (s : Fin 5 → V) :
    term pos (fun _ => E) f j s = (bif pos then posTerm else negTerm) (fun _ => E)
      (f ![s 0, s 1, s 2]) (f ![s 0, s 1, s 3]) (f ![s 0, s 1, s 4]) (f ![s 0, s 2, s 3])
      (f ![s 0, s 2, s 4]) (f ![s 0, s 3, s 4]) (f ![s 1, s 2, s 3]) (f ![s 1, s 2, s 4])
      (f ![s 1, s 3, s 4]) (f ![s 2, s 3, s 4])
      ![j ![s 1, s 2, s 3, s 4], j ![s 0, s 2, s 3, s 4], j ![s 0, s 1, s 3, s 4],
        j ![s 0, s 1, s 2, s 4], j ![s 0, s 1, s 2, s 3]] := by
  have h : ∀ l : Fin 5, s ∘ l.succAbove =
      ![s (l.succAbove 0), s (l.succAbove 1), s (l.succAbove 2), s (l.succAbove 3)] := fun l => by
    funext a; fin_cases a <;> rfl
  simp only [term, h]
  refine congrArg _ (funext fun l => ?_)
  fin_cases l <;> rfl

/-- A sum over the values at listed arguments. -/
theorem sumOn_image_fin {α β A : Type*} [DecidableEq α] [Fintype β] [AddCommMonoid A] {n : ℕ}
    {e : Fin n → α} {T : Finset α} (he : Function.Injective e) (hT : T = Finset.univ.image e)
    {F : (α → β) → A} {B : (Fin n → β) → A} {g : α → β}
    (h : ∀ x, (∀ a ∉ T, x a = g a) → F x = B (x ∘ e)) :
    sumOn T F g = ∑ x, B x := by
  subst hT
  let ε : Fin n ≃ (Finset.univ.image e : Finset α) :=
    Equiv.ofBijective (fun i => ⟨e i, Finset.mem_image_of_mem e (Finset.mem_univ i)⟩)
      ⟨fun i l h => he (congrArg Subtype.val h), fun a => by
        obtain ⟨i, -, hi⟩ := Finset.mem_image.1 a.2
        exact ⟨i, Subtype.ext hi⟩⟩
  refine Fintype.sum_equiv (Equiv.arrowCongr ε.symm (Equiv.refl β)) _ _ fun x => ?_
  rw [h _ fun a ha => by simp only [Function.updateFinset, ha, dif_neg, not_false_iff]]
  exact congrArg B (funext fun i => by simp [Function.updateFinset, ε, Equiv.arrowCongr]; rfl)

/-- A nested sum over ten labels and ten indices, as a sum over two tuples. -/
theorem sum_nested_ten {R α β : Type*} [CommSemiring R] [Fintype α] [Fintype β] (d : α → R)
    (N₁ : α → α → α → β → α → α → α → β → β → β → R)
    (N₂ : α → α → α → β → α → α → α → β → β → β → α → α → α → β → β → β → R)
    (T : α → α → α → β → α → α → α → β → β → β → α → α → α → β → β → β → α → β → β → β → R) :
    ∑ a, ∑ b, ∑ c, (d a * d b * d c) * ∑ n, ∑ a', ∑ b', ∑ c', (d a' * d b' * d c') *
        ∑ i₀, ∑ i₂, ∑ i₄, N₁ a b c n a' b' c' i₀ i₂ i₄ *
          ∑ a'', ∑ b'', ∑ c'', (d a'' * d b'' * d c'') * ∑ j₀, ∑ j₂, ∑ j₄,
            N₂ a b c n a' b' c' i₀ i₂ i₄ a'' b'' c'' j₀ j₂ j₄ *
              ∑ z, d z * ∑ p, ∑ q, ∑ r, T a b c n a' b' c' i₀ i₂ i₄ a'' b'' c'' j₀ j₂ j₄ z p q r =
      ∑ x : Fin 10 → α, (∏ i, d (x i)) * ∑ y : Fin 10 → β,
        T (x 0) (x 1) (x 2) (y 0) (x 3) (x 4) (x 5) (y 1) (y 2) (y 3) (x 6) (x 7) (x 8) (y 4)
          (y 5) (y 6) (x 9) (y 7) (y 8) (y 9) *
          N₁ (x 0) (x 1) (x 2) (y 0) (x 3) (x 4) (x 5) (y 1) (y 2) (y 3) *
          N₂ (x 0) (x 1) (x 2) (y 0) (x 3) (x 4) (x 5) (y 1) (y 2) (y 3) (x 6) (x 7) (x 8) (y 4)
            (y 5) (y 6) := by
  calc
    _ = ∑ A : (α × α) × α, (d A.1.1 * d A.1.2 * d A.2) * ∑ n, ∑ B : (α × α) × α,
          (d B.1.1 * d B.1.2 * d B.2) * ∑ I : (β × β) × β,
            N₁ A.1.1 A.1.2 A.2 n B.1.1 B.1.2 B.2 I.1.1 I.1.2 I.2 *
              ∑ C : (α × α) × α, (d C.1.1 * d C.1.2 * d C.2) * ∑ K : (β × β) × β,
                N₂ A.1.1 A.1.2 A.2 n B.1.1 B.1.2 B.2 I.1.1 I.1.2 I.2 C.1.1 C.1.2 C.2
                    K.1.1 K.1.2 K.2 *
                  ∑ z, d z * ∑ Q : (β × β) × β, T A.1.1 A.1.2 A.2 n B.1.1 B.1.2 B.2 I.1.1 I.1.2 I.2
                    C.1.1 C.1.2 C.2 K.1.1 K.1.2 K.2 z Q.1.1 Q.1.2 Q.2 := by
      rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
      refine Finset.sum_congr rfl fun A _ => congrArg _ (Finset.sum_congr rfl fun n _ => ?_)
      rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
      refine Finset.sum_congr rfl fun B _ => congrArg _ ?_
      rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
      refine Finset.sum_congr rfl fun I _ => congrArg _ ?_
      rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
      refine Finset.sum_congr rfl fun C _ => congrArg _ ?_
      rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
      refine Finset.sum_congr rfl fun K _ => congrArg _ ?_
      refine Finset.sum_congr rfl fun z _ => congrArg _ ?_
      rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    _ = _ := by
      simp only [Finset.mul_sum, ← Fintype.sum_prod_type']
      refine Fintype.sum_bijective
        (fun ⟨A, n, B, I, C, K, z, Q⟩ =>
          (![A.1.1, A.1.2, A.2, B.1.1, B.1.2, B.2, C.1.1, C.1.2, C.2, z],
            ![n, I.1.1, I.1.2, I.2, K.1.1, K.1.2, K.2, Q.1.1, Q.1.2, Q.2]))
        (Function.bijective_iff_has_inverse.2 ⟨fun ⟨x, y⟩ =>
          ⟨((x 0, x 1), x 2), y 0, ((x 3, x 4), x 5),
          ((y 1, y 2), y 3), ((x 6, x 7), x 8), ((y 4, y 5), y 6), x 9, ((y 7, y 8), y 9)⟩,
          fun _ => rfl, fun ⟨x, y⟩ => Prod.ext (by funext i; fin_cases i <;> rfl)
            (by funext i; fin_cases i <;> rfl)⟩) _ _ fun _ => ?_
      simp only [Fin.prod_univ_succ, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
        Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val]
      ring!

variable [Fintype ι] in
/-- The local factor as a sum over listed interior faces. -/
theorem localSum_eq_sum {n₃ n₄ : ℕ} {S : Finset (Fin 6)} {σ : Fin 6 → ℤˣ}
    {f : (Fin 3 → Fin 6) → ι} {j : (Fin 4 → Fin 6) → Fin (frameSize k J)}
    {e₃ : Fin n₃ → Fin 3 → Fin 6} {e₄ : Fin n₄ → Fin 4 → Fin 6}
    {B : (Fin n₃ → ι) → (Fin n₄ → Fin (frameSize k J)) → k}
    (he₃ : Function.Injective e₃) (he₄ : Function.Injective e₄)
    (h₃ : localFaces id S 3 = Finset.univ.image e₃) (h₄ : localFaces id S 4 = Finset.univ.image e₄)
    (h : ∀ f', (∀ q, q ∉ Finset.univ.image e₃ → f' q = f q) →
      ∀ j', (∀ q, q ∉ Finset.univ.image e₄ → j' q = j q) →
      (∏ b ∈ Sᶜ, term (decide (σ b = 1)) (fun _ => canonicalFrames k J) f' j' (id ∘ b.succAbove)) =
        B (f' ∘ e₃) (j' ∘ e₄)) :
    localSum k J id S σ f j = ∑ x, (∏ i, qdim k (J (x i))) * ∑ y, B x y := by
  refine sumOn_image_fin he₃ h₃ fun f' hf => congr_arg₂ (· * ·) ?_ ?_
  · rw [h₃, Finset.prod_image fun a _ b _ e => he₃ e]
    rfl
  · exact sumOn_image_fin he₄ h₄ fun j' hj => h f' (h₃ ▸ hf) j' (h₄ ▸ hj)

variable [Fintype ι] [DecidableEq ι] (hJ : IsCompleteSimpleFamily k J)
  (f : (Fin 3 → Fin 6) → ι) (j : (Fin 4 → Fin 6) → Fin (frameSize k J))

include hJ

/-- The local factor of the exchange of three simplices with three. -/
theorem localSum_three_three :
    localSum k J id {0, 2, 4} (fun i => (-1) ^ ((i : ℕ) + 1)) f j =
      localSum k J id ({0, 2, 4} : Finset (Fin 6))ᶜ (fun i => (-1) ^ (i : ℕ)) f j := by
  have a3 : localFaces (id : Fin 6 → Fin 6) {0, 2, 4} 3 = {![0, 2, 4]} := by decide +kernel
  have a4 : localFaces (id : Fin 6 → Fin 6) {0, 2, 4} 4 =
      {![0, 2, 3, 4], ![0, 2, 4, 5], ![0, 1, 2, 4]} := by decide +kernel
  have b3 : localFaces (id : Fin 6 → Fin 6) ({0, 2, 4} : Finset (Fin 6))ᶜ 3 = {![1, 3, 5]} := by
    decide +kernel
  have b4 : localFaces (id : Fin 6 → Fin 6) ({0, 2, 4} : Finset (Fin 6))ᶜ 4 =
      {![1, 3, 4, 5], ![0, 1, 3, 5], ![1, 2, 3, 5]} := by decide +kernel
  have c : ({0, 2, 4} : Finset (Fin 6))ᶜ = {1, 3, 5} := by decide
  simp only [localSum, a3, a4, b3, b4, compl_compl]
  simp (disch := decide) only [c, sumOn_singleton, sumOn_insert, Finset.prod_insert,
    Finset.prod_singleton]
  simp only [Function.id_comp,
    show (1 : Fin 6).succAbove = ![0, 2, 3, 4, 5] by decide,
    show (3 : Fin 6).succAbove = ![0, 1, 2, 4, 5] by decide,
    show (5 : Fin 6).succAbove = ![0, 1, 2, 3, 4] by decide,
    show (0 : Fin 6).succAbove = ![1, 2, 3, 4, 5] by decide,
    show (2 : Fin 6).succAbove = ![0, 1, 3, 4, 5] by decide,
    show (4 : Fin 6).succAbove = ![0, 1, 2, 3, 5] by decide]
  simp +decide [term_eq_of_const, posTerm]
  let E := canonicalFrames k J
  let u (p : Fin 4 → Fin 6) : UpHom J f p := vecOf (fun _ => E) f j p
  let d (p : Fin 4 → Fin 6) : DownHom J f p := dualOf (fun _ => E) f j p
  have h := sum_three_three (k := k) (u ![0, 1, 2, 3]) (u ![0, 1, 3, 4]) (u ![0, 1, 4, 5])
    (u ![1, 2, 3, 4]) (u ![1, 2, 4, 5]) (u ![2, 3, 4, 5]) (d ![0, 1, 2, 5]) (d ![0, 2, 3, 5])
    (d ![0, 3, 4, 5]) hJ
    (fun x => E (f ![0, 3, 4]) (f ![0, 2, 3]) (f ![2, 3, 4]) x)
    (fun x => E (f ![0, 4, 5]) x (f ![2, 4, 5]) (f ![0, 2, 5]))
    (fun x => E x (f ![0, 1, 2]) (f ![1, 2, 4]) (f ![0, 1, 4]))
    (fun y => E (f ![1, 4, 5]) (f ![1, 3, 4]) (f ![3, 4, 5]) y)
    (fun y => E (f ![0, 3, 5]) (f ![0, 1, 3]) y (f ![0, 1, 5]))
    (fun y => E y (f ![1, 2, 3]) (f ![2, 3, 5]) (f ![1, 2, 5]))
  simpa [u, d, E, vecOf, dualOf, mul_assoc] using h

omit [DecidableEq ι] hJ in
/-- The local factor of two simplices. -/
theorem localSum_two :
    localSum k J id ({0, 2, 4, 5} : Finset (Fin 6)) (fun i => (-1) ^ ((i : ℕ) + 1)) f j =
      ∑ x : Fin 0 → ι, (∏ i, qdim k (J (x i))) * ∑ y : Fin 1 → Fin (frameSize k J),
        let E : Fin 5 → FrameFamily k J (frameSize k J) := fun _ => canonicalFrames k J
        posTerm E (f ![0, 2, 3]) (f ![0, 2, 4]) (f ![0, 2, 5]) (f ![0, 3, 4]) (f ![0, 3, 5])
        (f ![0, 4, 5]) (f ![2, 3, 4]) (f ![2, 3, 5]) (f ![2, 4, 5]) (f ![3, 4, 5])
        ![j ![2, 3, 4, 5], j ![0, 3, 4, 5], y 0, j ![0, 2, 3, 5], j ![0, 2, 3, 4]] *
        posTerm E (f ![0, 1, 2]) (f ![0, 1, 4]) (f ![0, 1, 5]) (f ![0, 2, 4]) (f ![0, 2, 5])
        (f ![0, 4, 5]) (f ![1, 2, 4]) (f ![1, 2, 5]) (f ![1, 4, 5]) (f ![2, 4, 5])
        ![j ![1, 2, 4, 5], y 0, j ![0, 1, 4, 5], j ![0, 1, 2, 5], j ![0, 1, 2, 4]] := by
  refine localSum_eq_sum (e₃ := ![])
    (e₄ := ![![0, 2, 4, 5]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    fun f' hf j' hj => ?_
  rw [show ({0, 2, 4, 5} : Finset (Fin 6))ᶜ = {1, 3} by decide]
  simp (disch := decide) only [Finset.prod_insert, Finset.prod_singleton, Function.id_comp,
    show decide ((-1 : ℤˣ) ^ ((((1 : Fin 6) : ℕ)) + 1) = 1) = true by decide,
    show (1 : Fin 6).succAbove = ![0, 2, 3, 4, 5] by decide,
    show decide ((-1 : ℤˣ) ^ ((((3 : Fin 6) : ℕ)) + 1) = 1) = true by decide,
    show (3 : Fin 6).succAbove = ![0, 1, 2, 4, 5] by decide]
  simp only [term_eq_of_const, cond_true, Matrix.cons_val]
  simp only [hf ![0, 1, 2] (by decide),
    hf ![0, 1, 4] (by decide),
    hf ![0, 1, 5] (by decide),
    hf ![0, 2, 3] (by decide),
    hf ![0, 2, 4] (by decide),
    hf ![0, 2, 5] (by decide),
    hf ![0, 3, 4] (by decide),
    hf ![0, 3, 5] (by decide),
    hf ![0, 4, 5] (by decide),
    hf ![1, 2, 4] (by decide),
    hf ![1, 2, 5] (by decide),
    hf ![1, 4, 5] (by decide),
    hf ![2, 3, 4] (by decide),
    hf ![2, 3, 5] (by decide),
    hf ![2, 4, 5] (by decide),
    hf ![3, 4, 5] (by decide),
    hj ![0, 1, 2, 4] (by decide),
    hj ![0, 1, 2, 5] (by decide),
    hj ![0, 1, 4, 5] (by decide),
    hj ![0, 2, 3, 4] (by decide),
    hj ![0, 2, 3, 5] (by decide),
    hj ![0, 3, 4, 5] (by decide),
    hj ![1, 2, 4, 5] (by decide),
    hj ![2, 3, 4, 5] (by decide),
    Function.comp_apply, Matrix.cons_val]

omit [DecidableEq ι] hJ in
/-- The local factor of four simplices. -/
theorem localSum_four :
    localSum k J id ({1, 3} : Finset (Fin 6)) (fun i => (-1) ^ (i : ℕ)) f j =
      ∑ x : Fin 4 → ι, (∏ i, qdim k (J (x i))) * ∑ y : Fin 6 → Fin (frameSize k J),
        let E : Fin 5 → FrameFamily k J (frameSize k J) := fun _ => canonicalFrames k J
        posTerm E (x 1) (f ![1, 2, 4]) (f ![1, 2, 5]) (x 0) (x 3)
        (f ![1, 4, 5]) (f ![2, 3, 4]) (f ![2, 3, 5]) (f ![2, 4, 5]) (f ![3, 4, 5])
        ![j ![2, 3, 4, 5], y 3, j ![1, 2, 4, 5], y 5, y 0] *
        posTerm E (x 2) (f ![0, 1, 4]) (f ![0, 1, 5]) (f ![0, 3, 4]) (f ![0, 3, 5])
        (f ![0, 4, 5]) (x 0) (x 3) (f ![1, 4, 5]) (f ![3, 4, 5])
        ![y 3, j ![0, 3, 4, 5], j ![0, 1, 4, 5], y 4, y 1] *
        posTerm E (f ![0, 1, 2]) (x 2) (f ![0, 1, 5]) (f ![0, 2, 3]) (f ![0, 2, 5])
        (f ![0, 3, 5]) (x 1) (f ![1, 2, 5]) (x 3) (f ![2, 3, 5])
        ![y 5, j ![0, 2, 3, 5], y 4, j ![0, 1, 2, 5], y 2] *
        negTerm E (f ![0, 1, 2]) (x 2) (f ![0, 1, 4]) (f ![0, 2, 3]) (f ![0, 2, 4])
        (f ![0, 3, 4]) (x 1) (f ![1, 2, 4]) (x 0) (f ![2, 3, 4])
        ![y 0, j ![0, 2, 3, 4], y 1, j ![0, 1, 2, 4], y 2] := by
  refine localSum_eq_sum (e₃ := ![![1, 3, 4], ![1, 2, 3], ![0, 1, 3], ![1, 3, 5]])
    (e₄ := ![![1, 2, 3, 4], ![0, 1, 3, 4], ![0, 1, 2, 3], ![1, 3, 4, 5], ![0, 1, 3, 5],
      ![1, 2, 3, 5]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    fun f' hf j' hj => ?_
  rw [show ({1, 3} : Finset (Fin 6))ᶜ = {0, 2, 4, 5} by decide]
  simp (disch := decide) only [Finset.prod_insert, Finset.prod_singleton, Function.id_comp,
    show decide ((-1 : ℤˣ) ^ ((((0 : Fin 6) : ℕ))) = 1) = true by decide,
    show (0 : Fin 6).succAbove = ![1, 2, 3, 4, 5] by decide,
    show decide ((-1 : ℤˣ) ^ ((((2 : Fin 6) : ℕ))) = 1) = true by decide,
    show (2 : Fin 6).succAbove = ![0, 1, 3, 4, 5] by decide,
    show decide ((-1 : ℤˣ) ^ ((((4 : Fin 6) : ℕ))) = 1) = true by decide,
    show (4 : Fin 6).succAbove = ![0, 1, 2, 3, 5] by decide,
    show decide ((-1 : ℤˣ) ^ ((((5 : Fin 6) : ℕ))) = 1) = false by decide,
    show (5 : Fin 6).succAbove = ![0, 1, 2, 3, 4] by decide]
  simp only [term_eq_of_const, cond_true, cond_false, Matrix.cons_val]
  simp only [hf ![0, 1, 2] (by decide),
    hf ![0, 1, 4] (by decide),
    hf ![0, 1, 5] (by decide),
    hf ![0, 2, 3] (by decide),
    hf ![0, 2, 4] (by decide),
    hf ![0, 2, 5] (by decide),
    hf ![0, 3, 4] (by decide),
    hf ![0, 3, 5] (by decide),
    hf ![0, 4, 5] (by decide),
    hf ![1, 2, 4] (by decide),
    hf ![1, 2, 5] (by decide),
    hf ![1, 4, 5] (by decide),
    hf ![2, 3, 4] (by decide),
    hf ![2, 3, 5] (by decide),
    hf ![2, 4, 5] (by decide),
    hf ![3, 4, 5] (by decide),
    hj ![0, 1, 2, 4] (by decide),
    hj ![0, 1, 2, 5] (by decide),
    hj ![0, 1, 4, 5] (by decide),
    hj ![0, 2, 3, 4] (by decide),
    hj ![0, 2, 3, 5] (by decide),
    hj ![0, 3, 4, 5] (by decide),
    hj ![1, 2, 4, 5] (by decide),
    hj ![2, 3, 4, 5] (by decide),
    Function.comp_apply, Matrix.cons_val, mul_assoc]

omit [DecidableEq ι] hJ in
/-- The local factor of one simplex. -/
theorem localSum_one :
    localSum k J id ({0, 2, 3, 4, 5} : Finset (Fin 6)) (fun i => (-1) ^ ((i : ℕ) + 1)) f j =
      ∑ x : Fin 0 → ι, (∏ i, qdim k (J (x i))) * ∑ _y : Fin 0 → Fin (frameSize k J),
        let E : Fin 5 → FrameFamily k J (frameSize k J) := fun _ => canonicalFrames k J
        posTerm E (f ![0, 2, 3]) (f ![0, 2, 4]) (f ![0, 2, 5]) (f ![0, 3, 4]) (f ![0, 3, 5])
        (f ![0, 4, 5]) (f ![2, 3, 4]) (f ![2, 3, 5]) (f ![2, 4, 5]) (f ![3, 4, 5])
        ![j ![2, 3, 4, 5], j ![0, 3, 4, 5], j ![0, 2, 4, 5], j ![0, 2, 3, 5], j ![0, 2, 3, 4]] := by
  refine localSum_eq_sum (e₃ := ![])
    (e₄ := ![])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    fun f' hf j' hj => ?_
  rw [show ({0, 2, 3, 4, 5} : Finset (Fin 6))ᶜ = {1} by decide]
  simp only [Finset.prod_singleton, Function.id_comp,
    show decide ((-1 : ℤˣ) ^ ((((1 : Fin 6) : ℕ)) + 1) = 1) = true by decide,
    show (1 : Fin 6).succAbove = ![0, 2, 3, 4, 5] by decide]
  simp only [term_eq_of_const, cond_true, Matrix.cons_val]
  simp only [hf ![0, 2, 3] (by decide),
    hf ![0, 2, 4] (by decide),
    hf ![0, 2, 5] (by decide),
    hf ![0, 3, 4] (by decide),
    hf ![0, 3, 5] (by decide),
    hf ![0, 4, 5] (by decide),
    hf ![2, 3, 4] (by decide),
    hf ![2, 3, 5] (by decide),
    hf ![2, 4, 5] (by decide),
    hf ![3, 4, 5] (by decide),
    hj ![0, 2, 3, 4] (by decide),
    hj ![0, 2, 3, 5] (by decide),
    hj ![0, 2, 4, 5] (by decide),
    hj ![0, 3, 4, 5] (by decide),
    hj ![2, 3, 4, 5] (by decide)]

omit [DecidableEq ι] hJ in
/-- The local factor of five simplices. -/
theorem localSum_five :
    localSum k J id ({1} : Finset (Fin 6)) (fun i => (-1) ^ (i : ℕ)) f j =
      ∑ x : Fin 10 → ι, (∏ i, qdim k (J (x i))) * ∑ y : Fin 10 → Fin (frameSize k J),
        let E : Fin 5 → FrameFamily k J (frameSize k J) := fun _ => canonicalFrames k J
        posTerm E (x 7) (x 4) (x 1) (x 6) (x 9)
        (x 3) (f ![2, 3, 4]) (f ![2, 3, 5]) (f ![2, 4, 5]) (f ![3, 4, 5])
        ![j ![2, 3, 4, 5], y 7, y 1, y 9, y 4] *
        posTerm E (x 8) (x 5) (x 2) (f ![0, 3, 4]) (f ![0, 3, 5])
        (f ![0, 4, 5]) (x 6) (x 9) (x 3) (f ![3, 4, 5])
        ![y 7, j ![0, 3, 4, 5], y 2, y 8, y 5] *
        negTerm E (x 0) (x 5) (x 2) (f ![0, 2, 4]) (f ![0, 2, 5])
        (f ![0, 4, 5]) (x 4) (x 1) (x 3) (f ![2, 4, 5])
        ![y 1, j ![0, 2, 4, 5], y 2, y 0, y 3] *
        posTerm E (x 0) (x 8) (x 2) (f ![0, 2, 3]) (f ![0, 2, 5])
        (f ![0, 3, 5]) (x 7) (x 1) (x 9) (f ![2, 3, 5])
        ![y 9, j ![0, 2, 3, 5], y 8, y 0, y 6] *
        negTerm E (x 0) (x 8) (x 5) (f ![0, 2, 3]) (f ![0, 2, 4])
        (f ![0, 3, 4]) (x 7) (x 4) (x 6) (f ![2, 3, 4])
        ![y 4, j ![0, 2, 3, 4], y 5, y 3, y 6] := by
  refine localSum_eq_sum (e₃ := ![![0, 1, 2], ![1, 2, 5], ![0, 1, 5], ![1, 4, 5], ![1, 2, 4],
    ![0, 1, 4], ![1, 3, 4], ![1, 2, 3], ![0, 1, 3], ![1, 3, 5]])
    (e₄ := ![![0, 1, 2, 5], ![1, 2, 4, 5], ![0, 1, 4, 5], ![0, 1, 2, 4], ![1, 2, 3, 4],
      ![0, 1, 3, 4], ![0, 1, 2, 3], ![1, 3, 4, 5], ![0, 1, 3, 5], ![1, 2, 3, 5]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    fun f' hf j' hj => ?_
  rw [show ({1} : Finset (Fin 6))ᶜ = {0, 2, 3, 4, 5} by decide]
  simp (disch := decide) only [Finset.prod_insert, Finset.prod_singleton, Function.id_comp,
    show decide ((-1 : ℤˣ) ^ ((((0 : Fin 6) : ℕ))) = 1) = true by decide,
    show (0 : Fin 6).succAbove = ![1, 2, 3, 4, 5] by decide,
    show decide ((-1 : ℤˣ) ^ ((((2 : Fin 6) : ℕ))) = 1) = true by decide,
    show (2 : Fin 6).succAbove = ![0, 1, 3, 4, 5] by decide,
    show decide ((-1 : ℤˣ) ^ ((((3 : Fin 6) : ℕ))) = 1) = false by decide,
    show (3 : Fin 6).succAbove = ![0, 1, 2, 4, 5] by decide,
    show decide ((-1 : ℤˣ) ^ ((((4 : Fin 6) : ℕ))) = 1) = true by decide,
    show (4 : Fin 6).succAbove = ![0, 1, 2, 3, 5] by decide,
    show decide ((-1 : ℤˣ) ^ ((((5 : Fin 6) : ℕ))) = 1) = false by decide,
    show (5 : Fin 6).succAbove = ![0, 1, 2, 3, 4] by decide]
  simp only [term_eq_of_const, cond_true, cond_false, Matrix.cons_val]
  simp only [hf ![0, 2, 3] (by decide),
    hf ![0, 2, 4] (by decide),
    hf ![0, 2, 5] (by decide),
    hf ![0, 3, 4] (by decide),
    hf ![0, 3, 5] (by decide),
    hf ![0, 4, 5] (by decide),
    hf ![2, 3, 4] (by decide),
    hf ![2, 3, 5] (by decide),
    hf ![2, 4, 5] (by decide),
    hf ![3, 4, 5] (by decide),
    hj ![0, 2, 3, 4] (by decide),
    hj ![0, 2, 3, 5] (by decide),
    hj ![0, 2, 4, 5] (by decide),
    hj ![0, 3, 4, 5] (by decide),
    hj ![2, 3, 4, 5] (by decide),
    Function.comp_apply, Matrix.cons_val, mul_assoc]

/-- The local factor of the exchange of two simplices with four. -/
theorem localSum_two_four :
    familyDimension k J *
        localSum k J id {0, 2, 4, 5} (fun i => (-1) ^ ((i : ℕ) + 1)) f j =
      localSum k J id {1, 3} (fun i => (-1) ^ (i : ℕ)) f j := by
  let E := canonicalFrames k J
  have h := sum_two_four (k := k) hJ
    (fun a013 a123 => E (f ![0, 2, 3]) (f ![0, 1, 2]) a123 a013)
    (fun a013 a134 => E (f ![0, 3, 4]) a013 a134 (f ![0, 1, 4]))
    (fun a134 a123 => E a134 a123 (f ![2, 3, 4]) (f ![1, 2, 4]))
    (fun a134 y => E (f ![1, 4, 5]) a134 (f ![3, 4, 5]) y)
    (fun a013 y => E (f ![0, 3, 5]) a013 y (f ![0, 1, 5]))
    (fun a123 y => E y a123 (f ![2, 3, 5]) (f ![1, 2, 5]))
    (E (f ![0, 4, 5]) (f ![0, 2, 4]) (f ![2, 4, 5]) (f ![0, 2, 5]))
    ((E (f ![0, 3, 4]) (f ![0, 2, 3]) (f ![2, 3, 4])
      (f ![0, 2, 4])).vec (j ![0, 2, 3, 4])) ((E (f ![0, 2, 4]) (f ![0, 1, 2]) (f ![1, 2, 4])
      (f ![0, 1, 4])).vec (j ![0, 1, 2, 4])) ((E (f ![0, 4, 5]) (f ![0, 1, 4]) (f ![1, 4, 5])
      (f ![0, 1, 5])).vec (j ![0, 1, 4, 5])) ((E (f ![1, 4, 5]) (f ![1, 2, 4]) (f ![2, 4, 5])
      (f ![1, 2, 5])).vec (j ![1, 2, 4, 5])) ((E (f ![2, 4, 5]) (f ![2, 3, 4]) (f ![3, 4, 5])
      (f ![2, 3, 5])).vec (j ![2, 3, 4, 5]))
    ((E (f ![0, 2, 5]) (f ![0, 1, 2]) (f ![1, 2, 5])
      (f ![0, 1, 5])).dual (j ![0, 1, 2, 5])) ((E (f ![0, 3, 5]) (f ![0, 2, 3]) (f ![2, 3, 5])
      (f ![0, 2, 5])).dual (j ![0, 2, 3, 5])) ((E (f ![0, 4, 5]) (f ![0, 3, 4]) (f ![3, 4, 5])
      (f ![0, 3, 5])).dual (j ![0, 3, 4, 5]))
  rw [localSum_two, localSum_four]
  simp only [Fintype.sum_unique, Finset.univ_eq_empty, Finset.prod_empty, one_mul, posTerm,
    negTerm, Matrix.cons_val]
  refine Eq.trans (congrArg _ ?_) (h.trans ?_)
  · exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin (frameSize k J))) _ _ fun _ => rfl
  simp only [Finset.mul_sum]
  simp only [← Fintype.sum_prod_type']
  refine Fintype.sum_bijective (fun ⟨a, b, c, i₀, i₂, i₄, z, p, q, r⟩ =>
      (![a, b, c, z], ![i₀, i₂, i₄, p, q, r]))
    (Function.bijective_iff_has_inverse.2 ⟨fun ⟨x, y⟩ =>
      ⟨x 0, x 1, x 2, y 0, y 1, y 2, x 3, y 3, y 4, y 5⟩,
      fun _ => rfl, fun ⟨x, y⟩ => Prod.ext (by funext i; fin_cases i <;> rfl)
        (by funext i; fin_cases i <;> rfl)⟩) _ _ fun _ => ?_
  simp only [Fin.prod_univ_four, Matrix.cons_val, E]
  ring

/-- The local factor of the exchange of one simplex with five. -/
theorem localSum_one_five :
    familyDimension k J ^ 4 *
        localSum k J id {0, 2, 3, 4, 5} (fun i => (-1) ^ ((i : ℕ) + 1)) f j =
      localSum k J id {1} (fun i => (-1) ^ (i : ℕ)) f j := by
  let E := canonicalFrames k J
  have h := sum_one_five (k := k) (z := f ![0, 2, 5]) hJ
    (fun a012 a124 a014 => E (f ![0, 2, 4]) a012 a124 a014)
    (fun a014 a145 a015 => E (f ![0, 4, 5]) a014 a145 a015)
    (fun a145 a124 a125 => E a145 a124 (f ![2, 4, 5]) a125)
    (fun a012 a125 a015 => E (f ![0, 2, 5]) a012 a125 a015)
    (fun a012 a013 a123 => E (f ![0, 2, 3]) a012 a123 a013)
    (fun a014 a013 a134 => E (f ![0, 3, 4]) a013 a134 a014)
    (fun a124 a134 a123 => E a134 a123 (f ![2, 3, 4]) a124)
    (fun a145 a134 y => E a145 a134 (f ![3, 4, 5]) y)
    (fun a015 a013 y => E (f ![0, 3, 5]) a013 y a015)
    (fun a125 a123 y => E y a123 (f ![2, 3, 5]) a125)
    ((E (f ![0, 3, 4]) (f ![0, 2, 3]) (f ![2, 3, 4])
      (f ![0, 2, 4])).vec (j ![0, 2, 3, 4])) ((E (f ![0, 4, 5]) (f ![0, 2, 4]) (f ![2, 4, 5])
      (f ![0, 2, 5])).vec (j ![0, 2, 4, 5])) ((E (f ![2, 4, 5]) (f ![2, 3, 4]) (f ![3, 4, 5])
      (f ![2, 3, 5])).vec (j ![2, 3, 4, 5])) ((E (f ![0, 3, 5]) (f ![0, 2, 3]) (f ![2, 3, 5])
      (f ![0, 2, 5])).dual (j ![0, 2, 3, 5])) ((E (f ![0, 4, 5]) (f ![0, 3, 4]) (f ![3, 4, 5])
      (f ![0, 3, 5])).dual (j ![0, 3, 4, 5]))
  rw [localSum_one, localSum_five]
  simp only [Fintype.sum_unique, Finset.univ_eq_empty, Finset.prod_empty, one_mul, posTerm,
    negTerm, Matrix.cons_val]
  refine Eq.trans (congrArg _ rfl) (h.trans ?_)
  refine (sum_nested_ten _ _ _ _).trans ?_
  refine Finset.sum_congr rfl fun x _ => congrArg _ (Finset.sum_congr rfl fun y _ => ?_)
  ring

end CraneYetter.Bridge
