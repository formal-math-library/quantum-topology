import Canon.Lemmas.ComplementaryLemmas.Cobar.Degree

/-!
# Cochains on words with values in the algebra

A function `f` on words in a dg algebra `A` gives the cochain `(a₁, …, aₚ; b) ↦ f (a₁, …, aₚ) b`.
The differential of such a cochain is again of this form.
-/

universe u v

open DerivedGeometry DerivedGeometry.Twist

namespace ComplementaryLemmas.Cobar

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k}

theorem extend_add (f g : List A.carrier → A.carrier) :
    extend (f + g) = fun l x => extend f l x + extend g l x :=
  funext₂ fun _ _ => add_mul _ _ _

theorem extend_zero : extend (0 : List A.carrier → A.carrier) = 0 :=
  funext₂ fun _ _ => zero_mul _

theorem extend_smul (c : k) (f : List A.carrier → A.carrier) :
    extend (c • f) = fun l (x : (DGModule.self A).carrier) =>
      c • (show (DGModule.self A).carrier from extend f l x) :=
  funext₂ fun l (b : A.carrier) => by
    change c • f l * b = algebraMap k A.carrier c * (f l * b)
    rw [smul_mul_assoc, Algebra.smul_def]

theorem d_one : A.d (1 : A.carrier) = 0 := by
  simpa using A.d_mul (1 : A.carrier) (SetLike.one_mem_graded A.deg)

theorem mergeLetter_extend (f : List A.carrier → A.carrier) (a : A.carrier) (l : List A.carrier)
    (b : A.carrier) :
    mergeLetter (extend f) a l b = mergeLetter (extend f) a l (1 : A.carrier) * b := by
  cases l with
  | nil =>
    change f [] * (a * b) = f [] * (a * 1) * b
    rw [mul_one, mul_assoc]
  | cons c l =>
    change f (a * c :: l) * b = f (a * c :: l) * 1 * b
    rw [mul_one]

theorem barD_extend (f : List A.carrier → A.carrier) (l : List A.carrier) (b : A.carrier) :
    barD (extend f) l b = barD (extend f) l (1 : A.carrier) * b +
      f (l.map fun a => -twist A a) * A.d b := by
  induction l generalizing f with
  | nil =>
    change f [] * A.d b = f [] * A.d 1 * b + f [] * A.d b
    rw [d_one, mul_zero, zero_mul, zero_add]
  | cons a l ih =>
    have h := ih fun l' => f (-twist A a :: l')
    change f (A.d a :: l) * b + mergeLetter (extend f) (twist A a) l b +
      barD (extend fun l' => f (-twist A a :: l')) l b = (f (A.d a :: l) * 1 +
        mergeLetter (extend f) (twist A a) l (1 : A.carrier) +
          barD (extend fun l' => f (-twist A a :: l')) l (1 : A.carrier)) * b + _
    rw [h, mergeLetter_extend, mul_one, add_mul, add_mul, add_assoc, add_assoc, add_assoc]
    rfl

theorem letter_add {f : List A.carrier → A.carrier} {n : ℤ}
    (hf : extend f ∈ cochains (DGModule.self A) (DGModule.self A) n) (l : List A.carrier)
    (a b : A.carrier) (l' : List A.carrier) :
    f (l ++ (a + b) :: l') = f (l ++ a :: l') + f (l ++ b :: l') := by
  have h := hf.1.letter_add l a b l' (1 : A.carrier)
  change f _ * 1 = f _ * 1 + f _ * 1 at h
  rwa [mul_one, mul_one, mul_one] at h

theorem map_neg_twist {f : List A.carrier → A.carrier} {n : ℤ}
    (hf : extend f ∈ cochains (DGModule.self A) (DGModule.self A) n) {l : List A.carrier}
    {e : List ℤ} (h : List.Forall₂ (fun a i => a ∈ A.deg i) l e) (l₀ : List A.carrier) :
    f (l₀ ++ l.map fun a => -twist A a) =
      ((e.sum + l.length).negOnePow : ℤ) • f (l₀ ++ l) := by
  have hz : ∀ (l₀ : List A.carrier) (z : ℤ) (a : A.carrier) (l : List A.carrier),
      f (l₀ ++ z • a :: l) = z • f (l₀ ++ a :: l) := fun l₀ z a l =>
    map_zsmul (AddMonoidHom.mk' (fun a => f (l₀ ++ a :: l)) fun a b => letter_add hf l₀ a b l) z a
  induction h generalizing l₀ with
  | nil => simp
  | @cons a i l e ha h ih =>
    have h1 : -twist A a = ((i + 1).negOnePow : ℤ) • a := by
      rw [twist_apply ha, Int.negOnePow_succ, Units.val_neg, neg_smul]
    have h2 := ih (l₀ ++ [((i + 1).negOnePow : ℤ) • a])
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h2
    rw [List.map_cons, h1, h2, hz, smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
    congr 3
    simp only [List.sum_cons, List.length_cons]
    push_cast
    ring

theorem twist_value {f : List A.carrier → A.carrier} {n : ℤ}
    (hf : extend f ∈ cochains (DGModule.self A) (DGModule.self A) n) (l : List A.carrier) :
    twist A (f l) = (n.negOnePow : ℤ) • f (l.map fun a => -twist A a) := by
  have key : ∀ (l₂ l₁ : List A.carrier) (e : List ℤ),
      List.Forall₂ (fun a i => a ∈ A.deg i) l₁ e →
      twist A (f (l₁ ++ l₂)) = (n.negOnePow : ℤ) • f ((l₁ ++ l₂).map fun a => -twist A a) := by
    intro l₂
    induction l₂ with
    | nil =>
      intro l₁ e h
      have h1 := hf.2 h (SetLike.one_mem_graded A.deg)
      have h2 := map_neg_twist hf h []
      change f l₁ * 1 ∈ A.deg _ at h1
      rw [mul_one] at h1
      simp only [List.nil_append] at h2
      rw [List.append_nil, twist_apply h1, h2, smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
      refine congrArg (fun s : ℤˣ => (s : ℤ) • f l₁) ((Int.negOnePow_eq_iff _ _).2 ?_)
      exact ⟨-n, by ring⟩
    | cons a l₂ ih =>
      intro l₁ e h
      induction a using DirectSum.Decomposition.inductionOn A.deg with
      | zero =>
        have h0 : ∀ l l' : List A.carrier, f (l ++ 0 :: l') = 0 := fun l l' => by
          simpa using letter_add hf l 0 0 l'
        simp [h0]
      | add x y hx hy =>
        have h1 := letter_add hf (l₁.map fun a => -twist A a) (-twist A x) (-twist A y)
          (l₂.map fun a => -twist A a)
        simp only [List.map_append, List.map_cons] at hx hy ⊢
        rw [letter_add hf, map_add, hx, hy, map_add, neg_add, h1, smul_add]
      | @homogeneous i a =>
        have h1 := ih (l₁ ++ [a.1]) (e ++ [i]) (List.rel_append h (.cons a.2 .nil))
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using h1
  exact key l [] [] .nil

theorem cobarD_extend {f : List A.carrier → A.carrier} {n : ℤ}
    (hf : extend f ∈ cochains (DGModule.self A) (DGModule.self A) n) :
    extend (fun l => cobarD (N := DGModule.self A) n (extend f) l (1 : A.carrier)) =
      cobarD (N := DGModule.self A) n (extend f) := by
  funext l
  refine funext fun b : A.carrier => ?_
  have h1 : A.d (f l * b) = A.d (f l * 1) * b +
      (n.negOnePow : ℤ) • (f (l.map fun a => -twist A a) * A.d b) := by
    rw [Twist.d_mul, mul_one, twist_value hf, smul_mul_assoc]
  cases l with
  | nil =>
    change ((n.negOnePow : ℤ) • A.d (f [] * 1) + 0 - barD (extend f) [] (1 : A.carrier)) * b =
      (n.negOnePow : ℤ) • A.d (f [] * b) + 0 - barD (extend f) [] b
    rw [barD_extend f [] b, h1, smul_add, negOnePow_smul_self, sub_mul, add_mul, zero_mul,
      smul_mul_assoc]
    abel
  | cons a l =>
    change ((n.negOnePow : ℤ) • A.d (f (a :: l) * 1) + twistPow A (n + 1) a * (f l * 1) -
        barD (extend f) (a :: l) (1 : A.carrier)) * b =
      (n.negOnePow : ℤ) • A.d (f (a :: l) * b) + twistPow A (n + 1) a * (f l * b) -
        barD (extend f) (a :: l) b
    rw [barD_extend f (a :: l) b, h1, smul_add, negOnePow_smul_self, sub_mul, add_mul,
      smul_mul_assoc, mul_one (f l), mul_assoc]
    abel

theorem composite_extend (n : ℤ) (f g : List A.carrier → A.carrier) (l : List A.carrier)
    (b : A.carrier) : composite (N := DGModule.self A) n (extend f) (extend g) l b =
      composite (N := DGModule.self A) n (extend f) (extend g) l (1 : A.carrier) * b := by
  induction l generalizing f with
  | nil =>
    change f [] * (g [] * b) = f [] * (g [] * 1) * b
    rw [mul_one, mul_assoc]
  | cons a l ih =>
    have h := ih fun l' => f (shiftSign A n a :: l')
    change f [] * (g (a :: l) * b) + composite (N := DGModule.self A) n
      (extend fun l' => f (shiftSign A n a :: l')) (extend g) l b = (f [] * (g (a :: l) * 1) +
        composite (N := DGModule.self A) n (extend fun l' => f (shiftSign A n a :: l')) (extend g) l
          (1 : A.carrier)) * b
    rw [h, add_mul, mul_one, mul_assoc]

end ComplementaryLemmas.Cobar
