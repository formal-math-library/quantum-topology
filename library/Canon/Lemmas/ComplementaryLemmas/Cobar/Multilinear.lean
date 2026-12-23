import Canon.AlgebraicTopology.TQFT.OpenClosed.CobarCochains

/-!
# Multilinear functions on words

The operations on cochains are additive in the cochain, and they take cochains that are linear in
each letter and in the point to such cochains.
-/

universe u v

open DerivedGeometry DerivedGeometry.Twist

namespace ComplementaryLemmas.Cobar

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k} {L M N P : DGModule A}
  {V W : Type*} [AddCommGroup V] [AddCommGroup W]

section Equations

omit [AddCommGroup V] in
theorem mergeLetter_nil (f : List A.carrier → M.carrier → V) (a : A.carrier) (x : M.carrier) :
    mergeLetter f a [] x = f [] (a • x) :=
  rfl

omit [AddCommGroup V] in
theorem mergeLetter_cons (f : List A.carrier → M.carrier → V) (a b : A.carrier)
    (l : List A.carrier) (x : M.carrier) : mergeLetter f a (b :: l) x = f (a * b :: l) x :=
  rfl

theorem barD_nil (f : List A.carrier → M.carrier → V) (x : M.carrier) :
    barD f [] x = f [] (M.d x) :=
  rfl

theorem barD_cons (f : List A.carrier → M.carrier → V) (a : A.carrier) (l : List A.carrier)
    (x : M.carrier) : barD f (a :: l) x = f (A.d a :: l) x + mergeLetter f (twist A a) l x +
      barD (fun l' => f (-twist A a :: l')) l x :=
  rfl

end Equations

section Additive

theorem mergeLetter_add (f g : List A.carrier → M.carrier → V) (a : A.carrier)
    (l : List A.carrier) (x : M.carrier) :
    mergeLetter (fun l x => f l x + g l x) a l x = mergeLetter f a l x + mergeLetter g a l x := by
  cases l <;> rfl

theorem mergeLetter_map (φ : V →+ W) (f : List A.carrier → M.carrier → V) (a : A.carrier)
    (l : List A.carrier) (x : M.carrier) :
    mergeLetter (fun l x => φ (f l x)) a l x = φ (mergeLetter f a l x) := by
  cases l <;> rfl

theorem barD_add (f g : List A.carrier → M.carrier → V) (l : List A.carrier) (x : M.carrier) :
    barD (fun l x => f l x + g l x) l x = barD f l x + barD g l x := by
  induction l generalizing f g with
  | nil => rfl
  | cons a l ih =>
    simp only [barD, mergeLetter_add, ih]
    abel

theorem barD_map (φ : V →+ W) (f : List A.carrier → M.carrier → V) (l : List A.carrier)
    (x : M.carrier) : barD (fun l x => φ (f l x)) l x = φ (barD f l x) := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih => simp only [barD, mergeLetter_map, ih, map_add]

theorem barD_sub (f g : List A.carrier → M.carrier → V) (l : List A.carrier) (x : M.carrier) :
    barD (fun l x => f l x - g l x) l x = barD f l x - barD g l x := by
  have h := barD_map (-AddMonoidHom.id V) g l x
  simp only [AddMonoidHom.neg_apply, AddMonoidHom.id_apply] at h
  simp only [sub_eq_add_neg]
  rw [barD_add, h]

theorem composite_add_left (n : ℤ) (g g' : List A.carrier → N.carrier → V)
    (f : List A.carrier → M.carrier → N.carrier) (l : List A.carrier) (x : M.carrier) :
    composite n (fun l y => g l y + g' l y) f l x =
      composite n g f l x + composite n g' f l x := by
  induction l generalizing g g' with
  | nil => rfl
  | cons a l ih =>
    simp only [composite, ih]
    abel

theorem composite_map (n : ℤ) (φ : V →+ W) (g : List A.carrier → N.carrier → V)
    (f : List A.carrier → M.carrier → N.carrier) (l : List A.carrier) (x : M.carrier) :
    composite n (fun l y => φ (g l y)) f l x = φ (composite n g f l x) := by
  induction l generalizing g with
  | nil => rfl
  | cons a l ih => simp only [composite, ih, map_add]

end Additive

theorem twist_smul (c : k) (a : A.carrier) : twist A (c • a) = c • twist A a := by
  induction a using DirectSum.Decomposition.inductionOn A.deg with
  | zero => simp
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  | @homogeneous n a =>
    rw [twist_apply a.2, twist_apply (Submodule.smul_mem _ c a.2), smul_comm]

theorem twistPow_smul (m : ℤ) (c : k) (a : A.carrier) :
    twistPow A m (c • a) = c • twistPow A m a := by
  unfold twistPow
  split_ifs
  · rfl
  · exact twist_smul c a

theorem shiftSign_smul (n : ℤ) (c : k) (a : A.carrier) :
    shiftSign A n (c • a) = c • shiftSign A n a := by
  simp only [shiftSign, AddMonoidHom.smul_apply, twistPow_smul]
  rw [smul_comm]

theorem twist_twist (a : A.carrier) : twist A (twist A a) = a := by
  rw [twist_eq_twistPow, twist_eq_twistPow, twistPow_twistPow]
  simp [twistPow]

theorem d_algebraMap (c : k) : A.d (algebraMap k A.carrier c) = 0 := by
  have h := A.d_mul (1 : A.carrier) (SetLike.one_mem_graded A.deg)
  have h1 : A.d 1 = 0 := by simpa using h
  rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]

theorem d_ground_smul (M : DGModule A) (c : k) (x : M.carrier) : M.d (c • x) = c • M.d x := by
  have h := M.d_smul_twist (algebraMap k A.carrier c) x
  have h2 : twist A (algebraMap k A.carrier c) = algebraMap k A.carrier c := by
    rw [Algebra.algebraMap_eq_smul_one, twist_smul,
      twist_apply (SetLike.one_mem_graded A.deg)]
    simp
  rw [d_algebraMap, zero_smul, zero_add, h2] at h
  exact h

namespace IsMultilinear

variable [Module k V] {f g : List A.carrier → M.carrier → V}

theorem letter_add (hf : IsMultilinear f) (l : List A.carrier) (a b : A.carrier)
    (l' : List A.carrier) (x : M.carrier) :
    f (l ++ (a + b) :: l') x = f (l ++ a :: l') x + f (l ++ b :: l') x := by
  simpa using hf.letter l 1 a b l' x

theorem head (hf : IsMultilinear f) (c : k) (a b : A.carrier) (l : List A.carrier)
    (x : M.carrier) : f ((c • a + b) :: l) x = c • f (a :: l) x + f (b :: l) x :=
  hf.letter [] c a b l x

theorem cons (hf : IsMultilinear f) (a : A.carrier) : IsMultilinear fun l => f (a :: l) :=
  ⟨fun l => hf.letter (a :: l), fun l => hf.point (a :: l)⟩

theorem head_add (hf : IsMultilinear f) (a b : A.carrier) (l : List A.carrier) (x : M.carrier) :
    f ((a + b) :: l) x = f (a :: l) x + f (b :: l) x := by
  simpa using hf.head 1 a b l x

theorem head_zero (hf : IsMultilinear f) (l : List A.carrier) (x : M.carrier) :
    f (0 :: l) x = 0 := by
  simpa using hf.head_add 0 0 l x

theorem head_neg (hf : IsMultilinear f) (a : A.carrier) (l : List A.carrier) (x : M.carrier) :
    f (-a :: l) x = -f (a :: l) x := by
  simpa [hf.head_zero] using hf.head (-1) a 0 l x

theorem point_add (hf : IsMultilinear f) (l : List A.carrier) (x y : M.carrier) :
    f l (x + y) = f l x + f l y := by
  simpa using hf.point l 1 x y

theorem point_zero (hf : IsMultilinear f) (l : List A.carrier) : f l 0 = 0 := by
  simpa using hf.point_add l 0 0

end IsMultilinear

section Closure

variable [Module k V] {f g : List A.carrier → M.carrier → V}

theorem barD_smul (c : k) (f : List A.carrier → M.carrier → V) (l : List A.carrier)
    (x : M.carrier) : barD (fun l x => c • f l x) l x = c • barD f l x :=
  barD_map (DistribSMul.toAddMonoidHom V c) f l x

namespace IsMultilinear

theorem map [Module k W] (hf : IsMultilinear f) (φ : V →+ W)
    (hφ : ∀ (c : k) v, φ (c • v) = c • φ v) : IsMultilinear fun l x => φ (f l x) := by
  refine ⟨fun l c a b l' x => ?_, fun l c x y => ?_⟩ <;> beta_reduce
  · rw [hf.letter, map_add, hφ]
  · rw [hf.point, map_add, hφ]

theorem add (hf : IsMultilinear f) (hg : IsMultilinear g) :
    IsMultilinear fun l x => f l x + g l x := by
  refine ⟨fun l c a b l' x => ?_, fun l c x y => ?_⟩ <;> beta_reduce
  · rw [hf.letter, hg.letter, smul_add]
    abel
  · rw [hf.point, hg.point, smul_add]
    abel

theorem neg (hf : IsMultilinear f) : IsMultilinear fun l x => -f l x :=
  hf.map (-AddMonoidHom.id V) fun _ _ => by simp

theorem sub (hf : IsMultilinear f) (hg : IsMultilinear g) :
    IsMultilinear fun l x => f l x - g l x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem mergeLetter (hf : IsMultilinear f) (a : A.carrier) : IsMultilinear (mergeLetter f a) := by
  refine ⟨fun l c e b l' x => ?_, fun l c x y => ?_⟩
  · cases l with
    | nil => simp only [List.nil_append, mergeLetter_cons, mul_add, mul_smul_comm, hf.head]
    | cons e' l => exact hf.letter (a * e' :: l) c e b l' x
  · cases l with
    | nil => simp only [mergeLetter_nil, smul_add, smul_comm a c, hf.point]
    | cons e l => exact hf.point _ c x y

theorem mergeLetter_letter (hf : IsMultilinear f) (c : k) (a b : A.carrier) (l : List A.carrier)
    (x : M.carrier) : Cobar.mergeLetter f (c • a + b) l x =
      c • Cobar.mergeLetter f a l x + Cobar.mergeLetter f b l x := by
  cases l with
  | nil => simp only [mergeLetter_nil, add_smul, smul_assoc, hf.point]
  | cons e l => simp only [mergeLetter_cons, add_mul, smul_mul_assoc, hf.head]

theorem barD (hf : IsMultilinear f) : IsMultilinear (barD f) := by
  refine ⟨fun l c a b l' x => ?_, fun l c x y => ?_⟩
  · induction l generalizing f with
    | nil =>
      have e : (fun l'' => f (-twist A (c • a + b) :: l'')) =
          fun l'' x => c • f (-twist A a :: l'') x + f (-twist A b :: l'') x := by
        funext l'' x
        rw [map_add, twist_smul, neg_add, ← smul_neg, hf.head]
      rw [List.nil_append, List.nil_append, List.nil_append, barD_cons, barD_cons, barD_cons, e,
        barD_add, barD_smul, map_add, map_smul, hf.head, map_add, twist_smul,
        hf.mergeLetter_letter, smul_add, smul_add]
      abel
    | cons e l ih =>
      have h1 := hf.letter (A.d e :: l) c a b l' x
      have h2 := (hf.mergeLetter (twist A e)).letter l c a b l' x
      simp only [List.cons_append] at h1
      rw [List.cons_append, List.cons_append, List.cons_append, barD_cons, barD_cons, barD_cons,
        ih (hf.cons _), h1, h2, smul_add, smul_add]
      abel
  · induction l generalizing f with
    | nil => simp only [barD_nil, map_add, d_ground_smul, hf.point]
    | cons e l ih =>
      rw [barD_cons, barD_cons, barD_cons, ih (hf.cons _), hf.point, (hf.mergeLetter _).point,
        smul_add, smul_add]
      abel

theorem leftAction {f : List A.carrier → M.carrier → N.carrier} (hf : IsMultilinear f) (n : ℤ) :
    IsMultilinear (leftAction n f) := by
  refine ⟨fun l c a b l' x => ?_, fun l c x y => ?_⟩
  · cases l with
    | nil => simp only [List.nil_append, Cobar.leftAction, map_add, twistPow_smul, add_smul,
        smul_assoc]
    | cons e l =>
      simp only [List.cons_append, Cobar.leftAction, hf.letter, smul_add]
      rw [smul_comm c]
  · cases l with
    | nil => simp [Cobar.leftAction]
    | cons e l =>
      simp only [Cobar.leftAction, hf.point, smul_add]
      rw [smul_comm c]

theorem cobarD {f : List A.carrier → M.carrier → N.carrier} (hf : IsMultilinear f) (n : ℤ) :
    IsMultilinear (cobarD n f) := by
  have h := hf.map ((n.negOnePow : ℤ) • N.d) fun c x => by
    simp only [AddMonoidHom.smul_apply, d_ground_smul, smul_comm c]
  exact (h.add (hf.leftAction n)).sub hf.barD

theorem composite {g : List A.carrier → N.carrier → V} {f : List A.carrier → M.carrier → N.carrier}
    (hg : IsMultilinear g) (hf : IsMultilinear f) (n : ℤ) : IsMultilinear (composite n g f) := by
  refine ⟨fun l c a b l' x => ?_, fun l c x y => ?_⟩
  · induction l generalizing g with
    | nil =>
      have e : (fun l'' => g (shiftSign A n (c • a + b) :: l'')) =
          fun l'' x => (DistribSMul.toAddMonoidHom V c) (g (shiftSign A n a :: l'') x) +
            g (shiftSign A n b :: l'') x := by
        funext l'' x
        rw [map_add, shiftSign_smul, hg.head]
        rfl
      simp only [List.nil_append, Cobar.composite]
      rw [e, composite_add_left, composite_map, hf.head, hg.point]
      simp only [DistribSMul.toAddMonoidHom_apply, smul_add]
      abel
    | cons e l ih =>
      have h1 := hf.letter (e :: l) c a b l' x
      simp only [List.cons_append] at h1
      simp only [List.cons_append, Cobar.composite]
      rw [ih (hg.cons _), h1, hg.point, smul_add]
      abel
  · induction l generalizing g with
    | nil => simp only [Cobar.composite, hf.point, hg.point]
    | cons e l ih =>
      simp only [Cobar.composite]
      rw [ih (hg.cons _), hf.point, hg.point, smul_add]
      abel

end IsMultilinear

end Closure


end ComplementaryLemmas.Cobar
