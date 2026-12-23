import Canon.Lemmas.ComplementaryLemmas.Cobar.Differential

/-!
# The composition of cochains

The differential is a derivation of the composition, with the sign of the first cochain, and the
composition is associative.
-/

universe u v

open DerivedGeometry DerivedGeometry.Twist

namespace ComplementaryLemmas.Cobar

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k} {L M N P : DGModule A}
  {V W : Type*} [AddCommGroup V] [AddCommGroup W]

section Composition

theorem composite_nil (n : ℤ) (g : List A.carrier → N.carrier → V)
    (f : List A.carrier → M.carrier → N.carrier) (x : M.carrier) :
    composite n g f [] x = g [] (f [] x) :=
  rfl

theorem composite_cons (n : ℤ) (g : List A.carrier → N.carrier → V)
    (f : List A.carrier → M.carrier → N.carrier) (a : A.carrier) (l : List A.carrier)
    (x : M.carrier) : composite n g f (a :: l) x = g [] (f (a :: l) x) +
      composite n (fun l' => g (shiftSign A n a :: l')) f l x :=
  rfl

theorem shiftSign_apply (n : ℤ) (a : A.carrier) :
    shiftSign A n a = (n.negOnePow : ℤ) • twistPow A n a :=
  rfl

theorem shiftSign_mul (n : ℤ) (a b : A.carrier) :
    shiftSign A n (a * b) = twistPow A n a * shiftSign A n b := by
  rw [shiftSign_apply, shiftSign_apply, twistPow_mul, mul_smul_comm]

theorem shiftSign_shiftSign (m n : ℤ) (a : A.carrier) :
    shiftSign A m (shiftSign A n a) = shiftSign A (n + m) a := by
  simp only [shiftSign_apply, map_zsmul, twistPow_twistPow, smul_smul, ← Units.val_mul,
    ← Int.negOnePow_add, add_comm m n]

theorem neg_twist_shiftSign (n : ℤ) (a : A.carrier) :
    -twist A (shiftSign A n a) = shiftSign A (n + 1) a := by
  rw [shiftSign_apply, shiftSign_apply, map_zsmul, twist_eq_twistPow, twistPow_twistPow,
    add_comm 1, Int.negOnePow_succ, Units.val_neg, neg_smul]

theorem shiftSign_neg_twist (n : ℤ) (a : A.carrier) :
    shiftSign A n (-twist A a) = shiftSign A (n + 1) a := by
  rw [shiftSign_apply, shiftSign_apply, map_neg, twist_eq_twistPow, twistPow_twistPow,
    Int.negOnePow_succ, Units.val_neg, neg_smul, smul_neg]

theorem d_shiftSign (n : ℤ) (a : A.carrier) : A.d (shiftSign A n a) = twistPow A n (A.d a) := by
  rw [shiftSign_apply, map_zsmul, d_twistPow, negOnePow_smul_self]

theorem twist_shiftSign (n : ℤ) (a : A.carrier) :
    twist A (shiftSign A n a) = (n.negOnePow : ℤ) • twistPow A (n + 1) a := by
  rw [shiftSign_apply, map_zsmul, twist_eq_twistPow, twistPow_twistPow, add_comm 1]

theorem mergeLetter_composite (n : ℤ) (g : List A.carrier → N.carrier → V)
    (f : List A.carrier → M.carrier → N.carrier) (a : A.carrier) (l : List A.carrier)
    (x : M.carrier) : mergeLetter (composite n g f) a l x = g [] (mergeLetter f a l x) +
      composite n (mergeLetter g (twistPow A n a)) f l x - g [] (twistPow A n a • f l x) := by
  cases l with
  | nil =>
    rw [mergeLetter_nil, mergeLetter_nil, composite_nil, composite_nil, mergeLetter_nil,
      add_sub_cancel_right]
  | cons b l =>
    rw [mergeLetter_cons, mergeLetter_cons, composite_cons, composite_cons, shiftSign_mul,
      mergeLetter_nil]
    change _ = _ +
      (_ + composite n (fun l' => g (twistPow A n a * shiftSign A n b :: l')) f l x) - _
    abel

variable [Module k V]

theorem IsMultilinear.point_zsmul {g : List A.carrier → N.carrier → V} (hg : IsMultilinear g)
    (l : List A.carrier) (z : ℤ) (y : N.carrier) : g l (z • y) = z • g l y :=
  map_zsmul (AddMonoidHom.mk' (g l) (hg.point_add l)) z y

theorem IsMultilinear.point_sub {g : List A.carrier → N.carrier → V} (hg : IsMultilinear g)
    (l : List A.carrier) (y y' : N.carrier) : g l (y - y') = g l y - g l y' :=
  map_sub (AddMonoidHom.mk' (g l) (hg.point_add l)) y y'

theorem IsMultilinear.head_zsmul {g : List A.carrier → N.carrier → V} (hg : IsMultilinear g)
    (z : ℤ) (a : A.carrier) (l : List A.carrier) (y : N.carrier) :
    g (z • a :: l) y = z • g (a :: l) y :=
  map_zsmul (AddMonoidHom.mk' (fun a => g (a :: l) y) fun a b => hg.head_add a b l y) z a

theorem IsMultilinear.mergeLetter_zsmul {g : List A.carrier → N.carrier → V} (hg : IsMultilinear g)
    (z : ℤ) (a : A.carrier) (l : List A.carrier) (y : N.carrier) :
    Cobar.mergeLetter g (z • a) l y = z • Cobar.mergeLetter g a l y :=
  map_zsmul (AddMonoidHom.mk' (fun a => Cobar.mergeLetter g a l y)
    fun a b => mergeLetter_add_letter hg a b l y) z a

omit [Module k V] in
theorem composite_zsmul (n z : ℤ) (g : List A.carrier → N.carrier → V)
    (f : List A.carrier → M.carrier → N.carrier) (l : List A.carrier) (x : M.carrier) :
    composite n (fun l y => z • g l y) f l x = z • composite n g f l x :=
  composite_map n (z • AddMonoidHom.id V) g f l x

theorem composite_add_right
    {g : List A.carrier → N.carrier → V} (hg : IsMultilinear g) (n : ℤ)
    (f f' : List A.carrier → L.carrier → N.carrier) (l : List A.carrier) (x : L.carrier) :
    composite n g (fun l x => f l x + f' l x) l x = composite n g f l x + composite n g f' l x := by
  induction l generalizing g with
  | nil => exact hg.point_add [] _ _
  | cons a l ih =>
    rw [composite_cons, composite_cons, composite_cons, hg.point_add, ih (hg.cons _)]
    abel

theorem composite_smul_right
    {g : List A.carrier → N.carrier → V} (hg : IsMultilinear g) (n : ℤ) (c : k)
    (f : List A.carrier → L.carrier → N.carrier) (l : List A.carrier) (x : L.carrier) :
    composite n g (fun l x => c • f l x) l x = c • composite n g f l x := by
  have hc : ∀ {g : List A.carrier → N.carrier → V}, IsMultilinear g → ∀ l y,
      g l (c • y) = c • g l y := fun hg l y => by simpa [hg.point_zero] using hg.point l c y 0
  induction l generalizing g with
  | nil => exact hc hg _ _
  | cons a l ih => rw [composite_cons, composite_cons, hc hg, ih (hg.cons _), smul_add]

theorem barD_composite {g : List A.carrier → N.carrier → V}
    (hg : IsMultilinear g) (n : ℤ) (f : List A.carrier → M.carrier → N.carrier)
    (l : List A.carrier) (x : M.carrier) : barD (composite n g f) l x =
      (n.negOnePow : ℤ) • composite n (barD g) f l x - composite (n + 1) g (cobarD n f) l x := by
  induction l generalizing g with
  | nil =>
    simp only [barD_nil, composite_nil, cobarD, leftAction, add_zero, hg.point_sub, hg.point_zsmul]
    abel
  | cons a l ih =>
    have e1 : (fun l' => composite n g f (-twist A a :: l')) = fun l' x =>
        AddMonoidHom.mk' (g []) (hg.point_add []) (f (-twist A a :: l') x) +
          composite n (fun l'' => g (shiftSign A (n + 1) a :: l'')) f l' x := by
      funext l' x
      rw [composite_cons, shiftSign_neg_twist]
      rfl
    have e2 : (fun l' => barD g (shiftSign A n a :: l')) = fun l' y =>
        (n.negOnePow : ℤ) • g (shiftSign A n (A.d a) :: l') y +
          (n.negOnePow : ℤ) • mergeLetter g (twistPow A (n + 1) a) l' y +
            barD (fun l'' => g (shiftSign A (n + 1) a :: l'')) l' y := by
      funext l' y
      rw [barD_cons, neg_twist_shiftSign, twist_shiftSign, d_shiftSign, hg.mergeLetter_zsmul,
        shiftSign_apply n (A.d a), hg.head_zsmul, negOnePow_smul_self]
    have e3 : twistPow A n (twist A a) = twistPow A (n + 1) a := by
      rw [twist_eq_twistPow, twistPow_twistPow]
    rw [barD_cons, composite_cons, mergeLetter_composite, e3, e1, barD_add, barD_map,
      ih (hg.cons _), composite_cons, e2, composite_add_left, composite_add_left, composite_zsmul,
      composite_zsmul, composite_cons, barD_nil]
    simp only [AddMonoidHom.mk'_apply, cobarD, leftAction, hg.point_sub, hg.point_add,
      hg.point_zsmul, smul_add, negOnePow_smul_self, barD_cons]
    abel

theorem cobarD_composite {g : List A.carrier → N.carrier → P.carrier}
    (hg : IsMultilinear g) (m n : ℤ) (f : List A.carrier → M.carrier → N.carrier)
    (l : List A.carrier) (x : M.carrier) : cobarD (n + m) (composite n g f) l x =
      (n.negOnePow : ℤ) • composite n (cobarD m g) f l x +
        composite (n + 1) g (cobarD n f) l x := by
  have hs : ((n + m).negOnePow : ℤ) = (n.negOnePow : ℤ) * (m.negOnePow : ℤ) := by
    rw [Int.negOnePow_add, Units.val_mul]
  have h1 : composite n (leftAction m g) f l x =
      (n.negOnePow : ℤ) • leftAction (n + m) (composite n g f) l x := by
    cases l with
    | nil => exact (smul_zero _).symm
    | cons a l =>
      have h := composite_map n (DistribSMul.toAddMonoidHom P.carrier
        (twistPow A (m + 1) (shiftSign A n a))) g f l x
      simp only [DistribSMul.toAddMonoidHom_apply] at h
      refine (zero_add _).trans (h.trans ?_)
      rw [shiftSign_apply, map_zsmul, twistPow_twistPow, smul_assoc, add_right_comm, add_comm m]
      rfl
  have h2 : composite n (cobarD m g) f l x = (m.negOnePow : ℤ) • P.d (composite n g f l x) +
      composite n (leftAction m g) f l x - composite n (barD g) f l x := by
    have h := composite_map n ((m.negOnePow : ℤ) • P.d) g f l x
    have h' := composite_map n (-AddMonoidHom.id P.carrier) (barD g) f l x
    simp only [AddMonoidHom.smul_apply, AddMonoidHom.neg_apply, AddMonoidHom.id_apply] at h h'
    unfold cobarD
    simp only [sub_eq_add_neg]
    rw [composite_add_left, composite_add_left, h, h']
  rw [cobarD, barD_composite hg, h2, h1, hs, mul_smul]
  simp only [smul_add, smul_sub, negOnePow_smul_self]
  abel

theorem composite_assoc {h : List A.carrier → N.carrier → V} (hh : IsMultilinear h) (m n : ℤ)
    (g : List A.carrier → M.carrier → N.carrier) (f : List A.carrier → L.carrier → M.carrier)
    (l : List A.carrier) (x : L.carrier) :
    composite n (composite m h g) f l x = composite (n + m) h (composite n g f) l x := by
  induction l generalizing h g with
  | nil => rfl
  | cons a l ih =>
    have e : (fun l' => composite m h g (shiftSign A n a :: l')) = fun l' x =>
        h [] (g (shiftSign A n a :: l') x) +
          composite m (fun l' => h (shiftSign A (n + m) a :: l')) g l' x := by
      funext l' x
      rw [composite_cons, shiftSign_shiftSign]
    have e2 := composite_map n (AddMonoidHom.mk' (h []) (hh.point_add []))
      (fun l' => g (shiftSign A n a :: l')) f l x
    simp only [AddMonoidHom.mk'_apply] at e2
    rw [composite_cons, e, composite_add_left, e2, ih (hh.cons _), composite_nil, composite_cons,
      composite_cons, hh.point_add, add_assoc]

end Composition

end ComplementaryLemmas.Cobar
