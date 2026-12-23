import Canon.Lemmas.CraneYetter.Proofs.Relative.RelSum
import Canon.Bridge.Proofs.CraneYetter.Moves.Independence

/-!
# Another frame of one tetrahedron

In another frame of one of its tetrahedra the factor of a 4-simplex is a combination of its factors
for the indices of that tetrahedron. For one part of the boundary of the 5-simplex the product of
the factors changes in this way when the tetrahedron is on the boundary of the part; when it is
inside, the sum over its index does not change.

## Main definitions

* `CraneYetter.Bridge.frameCoeff`: the coefficients of the change of frame.

## Main results

* `CraneYetter.Bridge.term_update`: one simplex.
* `CraneYetter.Bridge.prod_term_update_of_mem`: a tetrahedron on the boundary.
* `CraneYetter.Bridge.sum_prod_term_update_of_mem`: a tetrahedron inside.
-/

open CategoryTheory MonoidalCategory Canon Canon.StateSum Module

namespace CraneYetter.Bridge

universe w v u t i

section Sums

variable {α β ι κ R : Type*} [DecidableEq α] [DecidableEq β] [Fintype ι] [Fintype κ]
  [CommSemiring R]

/-- A sum over the index at an argument outside the set of summation comes out of the sum. -/
theorem sumStates_sum_update {d : ι → R} {S : Finset α} {T : Finset β} {q : β} (hq : q ∉ T)
    (c : κ → R) (t : (α → ι) → (β → κ) → R) (f : α → ι) (j : β → κ) :
    sumStates d S T (fun f j => ∑ m, c m * t f (Function.update j q m)) f j =
      ∑ m, c m * sumStates d S T t f (Function.update j q m) := by
  have h : ∀ (x : T → κ) m, Function.update (Function.updateFinset j T x) q m =
      Function.updateFinset (Function.update j q m) T x := fun x m => by
    funext b
    rcases eq_or_ne b q with rfl | hb
    · simp [Function.updateFinset, hq]
    · simp [Function.updateFinset, hb]
  simp only [sumStates, sumOn, h, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Sums

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFiniteSemisimpleSpherical k C] {ι : Type i}
  {J : ι → C} {M : ℕ} {V : Type t}

/-- The coefficients of the vectors of one frame of a tetrahedron in another one, or of the dual
vectors. -/
noncomputable def frameCoeff (up : Bool) (e e' : FrameFamily k J M) (f : (Fin 3 → V) → ι)
    (q : Fin 4 → V) (n m : Fin M) : k :=
  bif up then traceScalar k _ ((e (f ![q 0, q 2, q 3]) (f ![q 0, q 1, q 2]) (f ![q 1, q 2, q 3])
    (f ![q 0, q 1, q 3])).vec n ≫ (e' _ _ _ _).dual m)
  else traceScalar k _ ((e' (f ![q 0, q 2, q 3]) (f ![q 0, q 1, q 2]) (f ![q 1, q 2, q 3])
    (f ![q 0, q 1, q 3])).vec m ≫ (e _ _ _ _).dual n)

variable [DecidableEq (Fin 4 → V)] {s : Fin 5 → V} (hs : Function.Injective s)
  (E : (Fin 4 → V) → FrameFamily k J M) (f : (Fin 3 → V) → ι) (j : (Fin 4 → V) → Fin M)

include hs in
/-- A simplex in another frame of one of its tetrahedra. -/
theorem term_update (pos : Bool) (l : Fin 5) (e : FrameFamily k J M) :
    term pos (Function.update E (s ∘ l.succAbove) e) f j s =
      ∑ m, frameCoeff (decide (pos = true ↔ Even (l : ℕ))) e (E (s ∘ l.succAbove)) f
        (s ∘ l.succAbove) (j (s ∘ l.succAbove)) m *
          term pos E f (Function.update j (s ∘ l.succAbove) m) s := by
  have hne : ∀ l', l' ≠ l → s ∘ l'.succAbove ≠ s ∘ l.succAbove := fun l' h h' =>
    h (Fin.succAbove_left_injective (hs.comp_left h'))
  by_cases h : pos = true ↔ Even (l : ℕ)
  · obtain ⟨L, hL⟩ := exists_term_eq_vec E f j s pos l h
    rw [hL _ _ fun l' h' => by simp [Function.update_of_ne (hne l' h')]]
    simp only [decide_eq_true h]
    rw [Finset.sum_congr rfl fun m _ => congrArg _ (hL E (Function.update j (s ∘ l.succAbove) m)
      fun l' h' => by simp [Function.update_of_ne (hne l' h')])]
    simp only [vecOf, Function.update_self]
    conv_lhs => rw [← (E (s ∘ l.succAbove) _ _ _ _).expand ((e _ _ _ _).vec _)]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
    rfl
  · obtain ⟨L, hL⟩ := exists_term_eq_dual E f j s pos l h
    rw [hL _ _ fun l' h' => by simp [Function.update_of_ne (hne l' h')]]
    simp only [decide_eq_false h]
    rw [Finset.sum_congr rfl fun m _ => congrArg _ (hL E (Function.update j (s ∘ l.succAbove) m)
      fun l' h' => by simp [Function.update_of_ne (hne l' h')])]
    simp only [dualOf, Function.update_self]
    conv_lhs => rw [← (E (s ∘ l.succAbove) _ _ _ _).expand_dual ((e _ _ _ _).dual _)]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
    rfl

section Side

variable {E' : (Fin 4 → Fin 6) → FrameFamily k J M} {g : (Fin 3 → Fin 6) → ι}
  {h : (Fin 4 → Fin 6) → Fin M} {A : Finset (Fin 6)} (pos : Fin 6 → Bool) {b : Fin 6} {l : Fin 5}

/-- A tetrahedron of the boundary of the 5-simplex lies in two simplices. -/
theorem eq_or_eq_of_comp_succAbove_eq {b' : Fin 6} {l' : Fin 5}
    (h : b'.succAbove ∘ l'.succAbove = b.succAbove ∘ l.succAbove) :
    b' = b ∨ b' = b.succAbove l := by
  have key : ∀ (b : Fin 6) (l : Fin 5) (b' : Fin 6), (∀ i, b.succAbove (l.succAbove i) ≠ b') →
      b' = b ∨ b' = b.succAbove l := by decide
  exact key b l b' fun i hi => Fin.succAbove_ne b' _ ((congrFun h i).trans hi)

/-- A tetrahedron of the boundary of the 5-simplex as a face of its two simplices. -/
theorem comp_succAbove_predAbove :
    (b.succAbove l).succAbove ∘ (l.predAbove b).succAbove = b.succAbove ∘ l.succAbove :=
  funext fun m => Fin.succAbove_succAbove_succAbove_predAbove b l m

/-- A simplex that does not contain a tetrahedron does not see its frame and index. -/
theorem term_update_of_ne {pos : Bool} {b' : Fin 6} (h₁ : b' ≠ b) (h₂ : b' ≠ b.succAbove l)
    (e : FrameFamily k J M) (m : Fin M) :
    term pos (Function.update E' (b.succAbove ∘ l.succAbove) e) g
        (Function.update h (b.succAbove ∘ l.succAbove) m) b'.succAbove =
      term pos E' g h b'.succAbove := by
  refine term_congr (fun _ _ => rfl) fun l' => ?_
  have hne : b'.succAbove ∘ l'.succAbove ≠ b.succAbove ∘ l.succAbove := fun h =>
    (eq_or_eq_of_comp_succAbove_eq h).elim h₁ h₂
  simp [Function.update_of_ne hne]

/-- The product over simplices that do not contain a tetrahedron does not see its frame and
index. -/
theorem prod_term_update_of_notMem (h₁ : b ∉ A) (h₂ : b.succAbove l ∉ A)
    (e : FrameFamily k J M) (m : Fin M) :
    ∏ b' ∈ A, term (pos b') (Function.update E' (b.succAbove ∘ l.succAbove) e) g
        (Function.update h (b.succAbove ∘ l.succAbove) m) b'.succAbove =
      ∏ b' ∈ A, term (pos b') E' g h b'.succAbove :=
  Finset.prod_congr rfl fun _ hb' =>
    term_update_of_ne (ne_of_mem_of_not_mem hb' h₁) (ne_of_mem_of_not_mem hb' h₂) e m

/-- The product of the factors of a side in another frame of an outer tetrahedron. -/
theorem prod_term_update_of_mem (h₁ : b ∈ A) (h₂ : b.succAbove l ∉ A) (e : FrameFamily k J M) :
    ∏ b' ∈ A, term (pos b') (Function.update E' (b.succAbove ∘ l.succAbove) e) g h b'.succAbove =
      ∑ m, frameCoeff (decide (pos b = true ↔ Even (l : ℕ))) e (E' (b.succAbove ∘ l.succAbove)) g
        (b.succAbove ∘ l.succAbove) (h (b.succAbove ∘ l.succAbove)) m *
          ∏ b' ∈ A, term (pos b') E' g (Function.update h (b.succAbove ∘ l.succAbove) m)
            b'.succAbove := by
  rw [← Finset.mul_prod_erase _ _ h₁, term_update (Fin.succAbove_right_injective (p := b)),
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.mul_prod_erase _ _ h₁, mul_assoc]
  refine congrArg _ (congrArg _ (Finset.prod_congr rfl fun b' hb' => ?_))
  obtain ⟨hb₁, hb₂⟩ := Finset.mem_erase.1 hb'
  have hi : b' ≠ b.succAbove l := ne_of_mem_of_not_mem hb₂ h₂
  have h₃ := term_update_of_ne (pos := pos b') (E' := E') (g := g) (h := h) hb₁ hi e
    (h (b.succAbove ∘ l.succAbove))
  have h₄ := term_update_of_ne (pos := pos b') (E' := E') (g := g) (h := h) hb₁ hi
    (E' (b.succAbove ∘ l.succAbove)) m
  rw [Function.update_eq_self] at h₃ h₄
  exact h₃.trans h₄.symm

/-- The sum over the index of a tetrahedron with two opposite simplices does not depend on its
frame. -/
theorem sum_prod_term_update_of_opposite {q : Fin 4 → Fin 6} {b₁ b₂ : Fin 6} {l₁ l₂ : Fin 5}
    (h₁ : b₁ ∈ A) (h₂ : b₂ ∈ A) (hne : b₁ ≠ b₂) (hq₁ : b₁.succAbove ∘ l₁.succAbove = q)
    (hq₂ : b₂.succAbove ∘ l₂.succAbove = q) (hup : pos b₁ = true ↔ Even (l₁ : ℕ))
    (hdown : ¬(pos b₂ = true ↔ Even (l₂ : ℕ)))
    (hA : ∀ b ∈ A, b ≠ b₁ → b ≠ b₂ → ∀ l : Fin 5, b.succAbove ∘ l.succAbove ≠ q)
    (e : FrameFamily k J M) :
    ∑ m, ∏ b ∈ A, term (pos b) (Function.update E' q e) g (Function.update h q m) b.succAbove =
      ∑ m, ∏ b ∈ A, term (pos b) E' g (Function.update h q m) b.succAbove := by
  obtain ⟨L₁, hL₁⟩ := exists_term_eq_vec E' g h b₁.succAbove (pos b₁) l₁ hup
  obtain ⟨L₂, hL₂⟩ := exists_term_eq_dual E' g h b₂.succAbove (pos b₂) l₂ hdown
  have hl : ∀ {b : Fin 6} {l l' : Fin 5}, b.succAbove ∘ l.succAbove = q → l' ≠ l →
      b.succAbove ∘ l'.succAbove ≠ q := fun h hl h' => hl (Fin.succAbove_left_injective
    (Fin.succAbove_right_injective.comp_left (h'.trans h.symm)))
  have hfac : ∀ e' m, ∏ b ∈ A, term (pos b) (Function.update E' q e') g (Function.update h q m)
        b.succAbove =
      L₁ (vecOf (Function.update E' q e') g (Function.update h q m)
        (b₁.succAbove ∘ l₁.succAbove)) *
        (L₂ (dualOf (Function.update E' q e') g (Function.update h q m)
          (b₂.succAbove ∘ l₂.succAbove)) *
          ∏ b ∈ (A.erase b₁).erase b₂, term (pos b) E' g h b.succAbove) := by
    intro e' m
    rw [← Finset.mul_prod_erase _ _ h₁,
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hne.symm, h₂⟩)]
    refine congrArg₂ _ (hL₁ _ _ fun l' h' => ?_) (congrArg₂ _ (hL₂ _ _ fun l' h' => ?_)
      (Finset.prod_congr rfl fun b hb => term_congr (fun _ _ => rfl) fun l' => ?_))
    · simp [Function.update_of_ne (hl hq₁ h')]
    · simp [Function.update_of_ne (hl hq₂ h')]
    · simp only [Finset.mem_erase] at hb
      simp [Function.update_of_ne (hA b hb.2.2 hb.2.1 hb.1 l')]
  conv_rhs => rw [← Function.update_eq_self q E']
  simp only [hfac, ← mul_assoc, ← Finset.sum_mul]
  congr 1
  suffices key : ∀ p p', p = q → p' = q → ∀ (A : UpHom J g p →ₗ[k] k) (B : DownHom J g p' →ₗ[k] k),
      ∀ e₁ e₂ : FrameFamily k J M,
        ∑ m, A (vecOf (Function.update E' q e₁) g (Function.update h q m) p) *
            B (dualOf (Function.update E' q e₁) g (Function.update h q m) p') =
          ∑ m, A (vecOf (Function.update E' q e₂) g (Function.update h q m) p) *
            B (dualOf (Function.update E' q e₂) g (Function.update h q m) p') from
    key _ _ hq₁ hq₂ L₁ L₂ e (E' q)
  rintro p p' rfl rfl A B e₁ e₂
  simp only [vecOf, dualOf, Function.update_self]
  exact (e₁ _ _ _ _).contract_eq (e₂ _ _ _ _) ((LinearMap.mul k k).compl₁₂ A B)

/-- The sum over the index of an inner tetrahedron of a side does not depend on its frame. -/
theorem sum_prod_term_update_of_mem (h₁ : b ∈ A) (h₂ : b.succAbove l ∈ A)
    (hopp : (pos b = true ↔ Even (l : ℕ)) ↔
      ¬(pos (b.succAbove l) = true ↔ Even (l.predAbove b : ℕ)))
    (e : FrameFamily k J M) :
    ∑ m, ∏ b' ∈ A, term (pos b') (Function.update E' (b.succAbove ∘ l.succAbove) e) g
        (Function.update h (b.succAbove ∘ l.succAbove) m) b'.succAbove =
      ∑ m, ∏ b' ∈ A, term (pos b') E' g (Function.update h (b.succAbove ∘ l.succAbove) m)
        b'.succAbove := by
  have hA : ∀ b' ∈ A, b' ≠ b → b' ≠ b.succAbove l → ∀ l' : Fin 5,
      b'.succAbove ∘ l'.succAbove ≠ b.succAbove ∘ l.succAbove := fun b' _ hb hi l' h =>
    (eq_or_eq_of_comp_succAbove_eq h).elim hb hi
  by_cases hup : pos b = true ↔ Even (l : ℕ)
  · exact sum_prod_term_update_of_opposite pos h₁ h₂ (Fin.succAbove_ne b l).symm rfl
      comp_succAbove_predAbove hup (hopp.1 hup) hA e
  · exact sum_prod_term_update_of_opposite pos h₂ h₁ (Fin.succAbove_ne b l)
      comp_succAbove_predAbove rfl (not_not.1 (mt hopp.2 hup)) hup
      (fun b' hb' hi hb => hA b' hb' hb hi) e

end Side

end CraneYetter.Bridge
