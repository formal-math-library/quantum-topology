import Canon.Bridge.Proofs.CraneYetter.Moves.Swap

/-!
# The factor of a simplex after two neighbouring vertices have changed places

The factor of a 4-simplex of the Crane–Yetter sum does not change when two neighbouring vertices
change places, its orientation is reversed, the labels of the triangles through both vertices are
dualised and the frames of the tetrahedra through both are turned.

## Main definitions

* `CraneYetter.Bridge.swapLabels`, `CraneYetter.Bridge.swapIndices`: the state after the exchange.

## Main results

* `CraneYetter.Bridge.term_swap`: the factor.
-/

open CategoryTheory MonoidalCategory Canon Canon.StateSum Canon.TraceDualPair Module

namespace CraneYetter.Bridge

universe w v u t i

variable {ι : Type i} {M : ℕ} {V : Type t} [DecidableEq V]

/-- The labels of the triangles after `x` and `y` have changed places. -/
def swapLabels (dual : ι → ι) (x y : V) (f : (Fin 3 → V) → ι) (q : Fin 3 → V) : ι :=
  if (∃ a, q a = x) ∧ ∃ b, q b = y then dual (f q) else f (Equiv.swap x y ∘ q)

/-- The indices of the tetrahedra after `x` and `y` have changed places. -/
def swapIndices (x y : V) (j : (Fin 4 → V) → Fin M) (q : Fin 4 → V) : Fin M :=
  if (∃ a, q a = x) ∧ ∃ b, q b = y then j q else j (Equiv.swap x y ∘ q)

section Faces

variable {s : Fin 5 → V} (hs : Function.Injective s)

include hs

omit [DecidableEq V] in
/-- A vertex of a face of a simplex, by its position. -/
theorem exists_comp_eq_iff {m : ℕ} (u : Fin m → Fin 5) (a : Fin 5) :
    (∃ i, (s ∘ u) i = s a) ↔ ∃ i, u i = a := by
  simp [hs.eq_iff]

/-- Exchanged vertices of a simplex have exchanged positions. -/
theorem swap_comp_comp {m : ℕ} (u : Fin m → Fin 5) (a b : Fin 5) :
    Equiv.swap (s a) (s b) ∘ s ∘ u = s ∘ Equiv.swap a b ∘ u :=
  funext fun i => (hs.map_swap a b (u i)).symm

/-- The labels of the triangles of a simplex after the exchange. -/
theorem swapLabels_comp (dual : ι → ι) (f : (Fin 3 → V) → ι) (a b p q r : Fin 5) :
    swapLabels dual (s a) (s b) f ![s p, s q, s r] =
      if (p = a ∨ q = a ∨ r = a) ∧ (p = b ∨ q = b ∨ r = b) then dual (f ![s p, s q, s r])
      else f ![s (Equiv.swap a b p), s (Equiv.swap a b q), s (Equiv.swap a b r)] := by
  have h := exists_comp_eq_iff hs ![p, q, r]
  have h' := swap_comp_comp hs ![p, q, r] a b
  rw [comp_vec₃] at h'
  simp only [← comp_vec₃] at h' ⊢
  unfold swapLabels
  simp only [h, Fin.exists_fin_succ, h']
  simp [comp_vec₃]

/-- The indices of the tetrahedra of a simplex after the exchange. -/
theorem swapIndices_comp (j : (Fin 4 → V) → Fin M) (c : Fin 4) (l : Fin 5) :
    swapIndices (s c.castSucc) (s c.succ) j (s ∘ l.succAbove) =
      j (s ∘ (Equiv.swap c.castSucc c.succ l).succAbove) := by
  have h := exists_comp_eq_iff hs l.succAbove
  unfold swapIndices
  simp only [h, swap_comp_comp hs]
  have key : ∀ (c : Fin 4) (l : Fin 5),
      ((∃ i, l.succAbove i = c.castSucc) ∧ ∃ i, l.succAbove i = c.succ) →
        Equiv.swap c.castSucc c.succ l = l := by decide
  have key' : ∀ (c : Fin 4) (l : Fin 5),
      ¬((∃ i, l.succAbove i = c.castSucc) ∧ ∃ i, l.succAbove i = c.succ) →
        ∀ i, Equiv.swap c.castSucc c.succ (l.succAbove i) =
          (Equiv.swap c.castSucc c.succ l).succAbove i := by decide
  split_ifs with hc
  · rw [key c l hc]
  · exact congrArg (fun u => j (s ∘ u)) (funext (key' c l hc))

end Faces

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFiniteSemisimpleSpherical k C]
  {J : ι → C} {dual : ι → ι} (D : ∀ a, TraceDualPair (J (dual a)) (J a))
  {s : Fin 5 → V} (hs : Function.Injective s) (E : (Fin 4 → V) → FrameFamily k J M)

include hs

/-- The frames of the tetrahedra of a simplex after the exchange. -/
theorem swapFrames_comp (c : Fin 4) (l : Fin 5) :
    swapFrames D (s c.castSucc) (s c.succ) E (s ∘ l.succAbove) =
      if l.succAbove 0 = c.castSucc ∧ l.succAbove 1 = c.succ then turn01 D (E (s ∘ l.succAbove))
      else if l.succAbove 1 = c.castSucc ∧ l.succAbove 2 = c.succ then
        turn12 D (E (s ∘ l.succAbove))
      else if l.succAbove 2 = c.castSucc ∧ l.succAbove 3 = c.succ then
        turn23 D (E (s ∘ l.succAbove))
      else E (s ∘ (Equiv.swap c.castSucc c.succ l).succAbove) := by
  unfold swapFrames
  rw [swap_comp_comp hs]
  simp only [Function.comp_apply, hs.eq_iff]
  have key : ∀ (c : Fin 4) (l : Fin 5), ¬(l.succAbove 0 = c.castSucc ∧ l.succAbove 1 = c.succ) →
      ¬(l.succAbove 1 = c.castSucc ∧ l.succAbove 2 = c.succ) →
      ¬(l.succAbove 2 = c.castSucc ∧ l.succAbove 3 = c.succ) →
        ∀ i, Equiv.swap c.castSucc c.succ (l.succAbove i) =
          (Equiv.swap c.castSucc c.succ l).succAbove i := by decide
  split_ifs with h₁ h₂ h₃
  · rfl
  · rfl
  · rfl
  · exact congrArg (fun u => E (s ∘ u)) (funext (key c l h₁ h₂ h₃))

/-- **The factor of a simplex after two neighbouring vertices have changed places.** -/
theorem term_swap (f : (Fin 3 → V) → ι) (j : (Fin 4 → V) → Fin M) (c : Fin 4) (pos : Bool) :
    term (!pos) E (swapLabels dual (s c.castSucc) (s c.succ) f)
        (swapIndices (s c.castSucc) (s c.succ) j) s =
      term pos (swapFrames D (s c.castSucc) (s c.succ) E) f j s := by
  simp only [term, swapLabels_comp hs, swapIndices_comp hs, swapFrames_comp D hs]
  fin_cases c <;> cases pos <;> simp +decide [posTerm, negTerm]
  · exact fifteenJPos_swap01 _ _ _ _ _ (D _) (D _) (D _)
  · exact fifteenJNeg_swap01 _ _ _ _ _ (D _) (D _) (D _)
  · exact fifteenJPos_swap12 _ _ _ _ _ (D _) (D _) (D _)
  · exact fifteenJNeg_swap12 _ _ _ _ _ (D _) (D _) (D _)
  · exact fifteenJPos_swap23 _ _ _ _ _ (D _) (D _) (D _)
  · exact fifteenJNeg_swap23 _ _ _ _ _ (D _) (D _) (D _)
  · exact fifteenJPos_swap34 _ _ _ _ _ (D _) (D _) (D _)
  · exact fifteenJNeg_swap34 _ _ _ _ _ (D _) (D _) (D _)

end CraneYetter.Bridge
