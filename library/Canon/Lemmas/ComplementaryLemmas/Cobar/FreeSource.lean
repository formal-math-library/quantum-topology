import Canon.Lemmas.ComplementaryLemmas.Cobar.Hochschild

/-!
# Cochains from the dg algebra itself

The cobar complex of the dg modules `A` and `N` over `A` has the cohomology of `N`: a cochain
without boundary that vanishes at the empty word and the point `1` is itself a boundary.

## Main results

* `ComplementaryLemmas.Cobar.exists_cobarD_eq`: the contraction.
-/

universe u v

open DerivedGeometry DerivedGeometry.Twist

namespace ComplementaryLemmas.Cobar

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k} {V : Type*} [AddCommGroup V]

/-- The sign `-(-1) ^ e` on the elements of degree `e`. -/
noncomputable def shift (A : DGAlgCat.{u} k) (a : A.carrier) : A.carrier :=
  -twist A a

theorem shift_shift (a : A.carrier) : shift A (shift A a) = a := by
  simp only [shift, map_neg, twist_twist, neg_neg]

theorem shift_mem {i : ℤ} {a : A.carrier} (ha : a ∈ A.deg i) : shift A a ∈ A.deg i :=
  neg_mem (twist_mem ha)

theorem map_shift_shift (l : List A.carrier) : (l.map (shift A)).map (shift A) = l := by
  rw [List.map_map]
  exact (List.map_congr_left fun a _ => shift_shift a).trans (List.map_id l)

theorem d_shift (a : A.carrier) : A.d (shift A a) = -shift A (A.d a) := by
  rw [shift, map_neg, d_twist, shift, neg_neg]

theorem twist_shift (a : A.carrier) : twist A (shift A a) = -a := by
  rw [shift, map_neg, twist_twist]

theorem shift_twist_mul (a b : A.carrier) : shift A (twist A a * b) = a * shift A b := by
  rw [shift, twist_mul, twist_twist, shift, mul_neg]

/-- Negative signs on all letters and on the point change the sign of the bar differential. -/
theorem barD_map_shift {f : List A.carrier → A.carrier → V} (hp : ∀ l b, f l (-b) = -f l b)
    (hh : ∀ l a l' b, f (l ++ -a :: l') b = -f (l ++ a :: l') b) (l : List A.carrier)
    (b : A.carrier) :
    barD (M := DGModule.self A) (fun l (b : A.carrier) => f (l.map (shift A)) (shift A b)) l b =
      -barD (M := DGModule.self A) f (l.map (shift A)) (shift A b) := by
  induction l generalizing f with
  | nil =>
    change f [] (shift A (A.d b)) = -f [] (A.d (shift A b))
    rw [d_shift, hp, neg_neg]
  | cons a l ih =>
    have h1 := ih (f := fun l => f (a :: l)) (fun l => hp _) fun l => hh (a :: l)
    have h2 : mergeLetter (M := DGModule.self A)
        (fun l (b : A.carrier) => f (l.map (shift A)) (shift A b)) (twist A a) l b =
          -mergeLetter (M := DGModule.self A) f (-a) (l.map (shift A)) (shift A b) := by
      cases l with
      | nil =>
        change f [] (shift A (twist A a * b)) = -f [] (-a * shift A b)
        rw [shift_twist_mul, neg_mul, hp, neg_neg]
      | cons c l =>
        change f (shift A (twist A a * c) :: l.map (shift A)) (shift A b) =
          -f (-a * shift A c :: l.map (shift A)) (shift A b)
        have h := hh [] (a * shift A c) (l.map (shift A)) (shift A b)
        rw [List.nil_append, List.nil_append] at h
        rw [shift_twist_mul, neg_mul, h, neg_neg]
    have h3 := hh [] (shift A (A.d a)) (l.map (shift A)) (shift A b)
    rw [List.nil_append, List.nil_append] at h3
    change f (shift A (A.d a) :: l.map (shift A)) (shift A b) + mergeLetter (M := DGModule.self A)
        (fun l (b : A.carrier) => f (l.map (shift A)) (shift A b)) (twist A a) l b +
      barD (M := DGModule.self A)
        (fun l' (b : A.carrier) => f (shift A (shift A a) :: l'.map (shift A)) (shift A b)) l b =
      -(f (A.d (shift A a) :: l.map (shift A)) (shift A b) +
        mergeLetter (M := DGModule.self A) f (twist A (shift A a)) (l.map (shift A)) (shift A b) +
        barD (M := DGModule.self A) (fun l' => f (-twist A (shift A a) :: l')) (l.map (shift A))
          (shift A b))
    rw [shift_shift, h1, h2, d_shift, h3, twist_shift, neg_neg]
    abel

/-- The bar differential at a word with the point `1`, where the last letter counts as the point. -/
theorem barD_concat {f : List A.carrier → A.carrier → V} (h0 : ∀ l, f l 0 = 0)
    (l : List A.carrier) (b : A.carrier) :
    barD (M := DGModule.self A) f (l ++ [b]) (1 : A.carrier) =
      barD (M := DGModule.self A) (fun l (b : A.carrier) => f (l ++ [b]) 1) l b +
        f (l.map (shift A)) (twist A b) := by
  induction l generalizing f with
  | nil =>
    change f [A.d b] 1 + f [] (twist A b * 1) + f [-twist A b] (A.d 1) =
      f [A.d b] 1 + f [] (twist A b)
    rw [mul_one, d_one, h0, add_zero]
  | cons a l ih =>
    have h1 := ih (f := fun l => f (-twist A a :: l)) fun l => h0 _
    have h2 : mergeLetter (M := DGModule.self A) f (twist A a) (l ++ [b]) (1 : A.carrier) =
        mergeLetter (M := DGModule.self A) (fun l (b : A.carrier) => f (l ++ [b]) 1)
          (twist A a) l b := by
      cases l <;> rfl
    change f (A.d a :: (l ++ [b])) 1 +
        mergeLetter (M := DGModule.self A) f (twist A a) (l ++ [b]) (1 : A.carrier) +
      barD (M := DGModule.self A) (fun l' => f (-twist A a :: l')) (l ++ [b]) (1 : A.carrier) =
      f (A.d a :: (l ++ [b])) 1 + mergeLetter (M := DGModule.self A)
          (fun l (b : A.carrier) => f (l ++ [b]) 1) (twist A a) l b +
        barD (M := DGModule.self A)
          (fun l' (b : A.carrier) => f (-twist A a :: (l' ++ [b])) 1) l b +
        f (-twist A a :: l.map (shift A)) (twist A b)
    rw [h1, h2, ← add_assoc]

theorem shift_add_smul (c : k) (a b : A.carrier) :
    shift A (c • a + b) = c • shift A a + shift A b := by
  rw [shift, map_add, twist_smul, neg_add, ← smul_neg]
  rfl

/-- The contraction of a cochain of degree `n`. -/
theorem contraction_mem {N : DGModule A} {n : ℤ} {f : List A.carrier → A.carrier → N.carrier}
    (hf : f ∈ cochains (DGModule.self A) N n) :
    (fun l (b : A.carrier) => f (l.map (shift A) ++ [shift A b]) 1) ∈
      cochains (DGModule.self A) N (n - 1) := by
  refine ⟨⟨fun l c a b l' x => ?_, fun l c (x : A.carrier) (y : A.carrier) => ?_⟩,
    fun l e h m x hx => ?_⟩
  · have h := hf.1.letter (l.map (shift A)) c (shift A a) (shift A b)
      (l'.map (shift A) ++ [shift A x]) (1 : A.carrier)
    simpa only [List.map_append, List.map_cons, shift_add_smul, List.append_assoc,
      List.cons_append] using h
  · have h := hf.1.letter (l.map (shift A)) c (shift A x) (shift A y) [] (1 : A.carrier)
    rw [← shift_add_smul] at h
    refine Eq.trans ?_ h
    change f (l.map (shift A) ++ [shift A (algebraMap k A.carrier c * x + y)]) 1 = _
    rw [Algebra.smul_def]
  · have h1 : List.Forall₂ (fun a i => a ∈ A.deg i) (l.map (shift A) ++ [shift A x])
        (e ++ [m]) := by
      refine List.rel_append ?_ (.cons (shift_mem hx) .nil)
      induction h with
      | nil => exact .nil
      | cons ha _ ih => exact .cons (shift_mem ha) ih
    refine HasTotalDegree.mem_of_eq (hf.2 h1 (SetLike.one_mem_graded A.deg)) ?_
    simp only [List.sum_append, List.sum_cons, List.sum_nil, List.length_append, List.length_map,
      List.length_cons, List.length_nil]
    push_cast
    ring

/-- A cochain from `A` to `N` without boundary is itself a boundary if it vanishes at the empty word
and the point `1`. -/
theorem exists_cobarD_eq {N : DGModule A} {n : ℤ} {f : List A.carrier → A.carrier → N.carrier}
    (hf : f ∈ cochains (DGModule.self A) N n) (h1 : f [] 1 = 0)
    (hd : ∀ l (b : A.carrier), cobarD (M := DGModule.self A) n f l b = 0) :
    ∃ g ∈ cochains (DGModule.self A) N (n - 1),
      ∀ l (b : A.carrier), cobarD (M := DGModule.self A) (n - 1) g l b = f l b := by
  refine ⟨_, contraction_mem hf, fun l b => ?_⟩
  have h0 : ∀ l, f l 0 = 0 := hf.1.point_zero
  have hp : ∀ l b, f l (-b) = -f l b := fun l b =>
    map_neg (AddMonoidHom.mk' (f l) (hf.1.point_add l)) b
  have hh : ∀ l a l' b, f (l ++ -a :: l') b = -f (l ++ a :: l') b := fun l a l' b =>
    map_neg (AddMonoidHom.mk' (fun a => f (l ++ a :: l') b) fun a c =>
      hf.1.letter_add l a c l' b) a
  have e1 := barD_map_shift (f := fun l b => f (l ++ [b]) 1) (fun l b => by
    simpa using hh l b [] 1) (fun l a l' b => by simpa using hh l a (l' ++ [b]) 1) l b
  have e2 := barD_concat h0 (l.map (shift A)) (shift A b)
  have e3 := hd (l.map (shift A) ++ [shift A b]) 1
  have e4 : leftAction (M := DGModule.self A) (n - 1)
      (fun l (b : A.carrier) => f (l.map (shift A) ++ [shift A b]) 1) l b =
        -leftAction (M := DGModule.self A) n f (l.map (shift A) ++ [shift A b])
          (1 : A.carrier) := by
    cases l with
    | nil =>
      change 0 = -(twistPow A (n + 1) (shift A b) • f [] 1)
      rw [h1, smul_zero, neg_zero]
    | cons a l =>
      change twistPow A (n - 1 + 1) a • f (l.map (shift A) ++ [shift A b]) 1 =
        -(twistPow A (n + 1) (shift A a) • f (l.map (shift A) ++ [shift A b]) 1)
      have h : twistPow A (n + 1) (shift A a) = -twistPow A n a := by
        rw [shift, map_neg, twistPow_succ_twist]
      rw [h, neg_smul, neg_neg, sub_add_cancel]
  have e5 : ((n - 1).negOnePow : ℤ) = -(n.negOnePow : ℤ) := by
    rw [Int.negOnePow_sub, Int.negOnePow_one, mul_neg, mul_one, Units.val_neg]
  rw [map_shift_shift, twist_shift, hp] at e2
  change (n.negOnePow : ℤ) • N.d (f _ 1) + leftAction (M := DGModule.self A) n f _ (1 : A.carrier) -
    barD (M := DGModule.self A) f _ (1 : A.carrier) = 0 at e3
  change ((n - 1).negOnePow : ℤ) • N.d (f _ 1) + leftAction (M := DGModule.self A) (n - 1) _ l b -
    barD (M := DGModule.self A) _ l b = f l b
  rw [e2] at e3
  rw [e1, e4, e5, neg_smul]
  rw [← sub_eq_zero, ← neg_eq_zero, ← e3]
  abel

end ComplementaryLemmas.Cobar
