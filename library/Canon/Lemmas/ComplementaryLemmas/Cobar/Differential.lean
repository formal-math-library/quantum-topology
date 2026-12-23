import Canon.Lemmas.ComplementaryLemmas.Cobar.Multilinear

/-!
# The differential of cochains has square zero
-/

universe u v

open DerivedGeometry DerivedGeometry.Twist

namespace ComplementaryLemmas.Cobar

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k} {L M N P : DGModule A}
  {V W : Type*} [AddCommGroup V] [AddCommGroup W]

section Square

variable [Module k V] {f : List A.carrier → M.carrier → V}

theorem mergeLetter_add_letter (hf : IsMultilinear f) (a b : A.carrier) (l : List A.carrier)
    (x : M.carrier) : mergeLetter f (a + b) l x = mergeLetter f a l x + mergeLetter f b l x := by
  cases l with
  | nil => simp only [mergeLetter, add_smul, hf.point_add]
  | cons e l => simp only [mergeLetter, add_mul, hf.head_add]

theorem mergeLetter_neg (hf : IsMultilinear f) (a : A.carrier) (l : List A.carrier)
    (x : M.carrier) : mergeLetter f (-a) l x = -mergeLetter f a l x := by
  have h0 : mergeLetter f 0 l x = 0 := by
    simpa using mergeLetter_add_letter hf 0 0 l x
  have h := mergeLetter_add_letter hf a (-a) l x
  rw [add_neg_cancel, h0] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

/-- The differential of the bar construction is a derivation for the action on words. -/
theorem mergeLetter_barD (hf : IsMultilinear f) (a : A.carrier) (l : List A.carrier)
    (x : M.carrier) : mergeLetter (barD f) a l x =
      mergeLetter f (A.d a) l x + barD (mergeLetter f (twist A a)) l x := by
  cases l with
  | nil =>
    simp only [mergeLetter_nil, barD_nil, M.d_smul_twist, hf.point_add]
  | cons b l =>
    have e1 : mergeLetter f (twist A (a * b)) l x =
        mergeLetter (mergeLetter f (twist A a)) (twist A b) l x := by
      cases l <;> simp only [mergeLetter_nil, mergeLetter_cons, twist_mul, mul_smul, mul_assoc]
    have e2 : (fun l' => f (-twist A (a * b) :: l')) =
        fun l' => mergeLetter f (twist A a) (-twist A b :: l') := by
      funext l' x
      simp only [mergeLetter_cons, twist_mul, mul_neg]
    rw [mergeLetter_cons, mergeLetter_cons, barD_cons, barD_cons, e1, e2, Twist.d_mul,
      hf.head_add, mergeLetter_cons]
    abel

theorem barD_barD (hf : IsMultilinear f) (l : List A.carrier) (x : M.carrier) :
    barD (barD f) l x = 0 := by
  induction l generalizing f with
  | nil =>
    simp only [barD_nil, M.d_d]
    exact hf.point_zero []
  | cons a l ih =>
    have e1 : (fun l' => barD f (-twist A a :: l')) = fun l' x =>
        f (twist A (A.d a) :: l') x - mergeLetter f a l' x + barD (fun l' => f (a :: l')) l' x := by
      funext l' x
      rw [barD_cons]
      simp only [map_neg, twist_twist, neg_neg, d_twist]
      rw [mergeLetter_neg hf]
      abel
    have e2 : (fun l' => f (-twist A (A.d a) :: l')) =
        fun l' x => (-AddMonoidHom.id V) (f (twist A (A.d a) :: l') x) := by
      funext l' x
      exact hf.head_neg _ _ _
    have e3 : mergeLetter f (A.d (twist A a)) l x = -mergeLetter f (twist A (A.d a)) l x := by
      rw [d_twist, mergeLetter_neg hf]
    rw [barD_cons, mergeLetter_barD hf, e1, barD_add, barD_sub, ih (hf.cons a), barD_cons, A.d_d,
      hf.head_zero, e2, barD_map, e3, twist_twist]
    simp only [AddMonoidHom.neg_apply, AddMonoidHom.id_apply]
    abel

end Square

section Differential

variable {f : List A.carrier → M.carrier → N.carrier}

theorem negOnePow_smul_self {B : Type*} [AddCommGroup B] (n : ℤ) (b : B) :
    (n.negOnePow : ℤ) • (n.negOnePow : ℤ) • b = b := by
  rw [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]

theorem mergeLetter_leftAction (n : ℤ) (f : List A.carrier → M.carrier → N.carrier)
    (a : A.carrier) (l : List A.carrier) (x : M.carrier) :
    mergeLetter (leftAction n f) a l x = twistPow A (n + 1) a • leftAction n f l x := by
  cases l with
  | nil => exact (smul_zero _).symm
  | cons b l => exact (congrArg (· • f l x) (twistPow_mul (n + 1) a b)).trans (mul_smul _ _ _)

theorem twistPow_succ_succ (n : ℤ) (a : A.carrier) :
    twistPow A (n + 1 + 1) a = twistPow A n a := by
  simp only [twistPow, Int.even_add_one, not_not]

theorem twistPow_succ_twist (n : ℤ) (a : A.carrier) :
    twistPow A (n + 1) (twist A a) = twistPow A n a := by
  rw [twist_eq_twistPow, twistPow_twistPow, twistPow_succ_succ]

theorem leftAction_add (n : ℤ) (f g : List A.carrier → M.carrier → N.carrier)
    (l : List A.carrier) (x : M.carrier) :
    leftAction n (fun l x => f l x + g l x) l x = leftAction n f l x + leftAction n g l x := by
  cases l with
  | nil => exact (add_zero _).symm
  | cons a l => exact smul_add _ _ _

theorem leftAction_smul (n : ℤ) (c : k) (f : List A.carrier → M.carrier → N.carrier)
    (l : List A.carrier) (x : M.carrier) :
    leftAction n (fun l x => c • f l x) l x = c • leftAction n f l x := by
  cases l with
  | nil => exact (smul_zero _).symm
  | cons a l => exact smul_comm _ _ _

theorem cobarD_add (n : ℤ) (f g : List A.carrier → M.carrier → N.carrier)
    (l : List A.carrier) (x : M.carrier) :
    cobarD n (fun l x => f l x + g l x) l x = cobarD n f l x + cobarD n g l x := by
  simp only [cobarD, barD_add, leftAction_add, map_add, smul_add]
  abel

theorem cobarD_smul (n : ℤ) (c : k) (f : List A.carrier → M.carrier → N.carrier)
    (l : List A.carrier) (x : M.carrier) :
    cobarD n (fun l x => c • f l x) l x = c • cobarD n f l x := by
  simp only [cobarD, barD_smul, leftAction_smul, d_ground_smul, smul_add, smul_sub]
  rw [smul_comm c]

theorem cobarD_cobarD (hf : IsMultilinear f) (n : ℤ) (l : List A.carrier) (x : M.carrier) :
    cobarD (n + 1) (cobarD n f) l x = 0 := by
  have hs : ((n + 1).negOnePow : ℤ) = -(n.negOnePow : ℤ) := by
    rw [Int.negOnePow_succ, Units.val_neg]
  have hb : barD (cobarD n f) l x =
      (n.negOnePow : ℤ) • N.d (barD f l x) + barD (leftAction n f) l x := by
    have h1 := barD_map ((n.negOnePow : ℤ) • N.d) f l x
    simp only [AddMonoidHom.smul_apply] at h1
    unfold cobarD
    rw [barD_sub, barD_add, h1, barD_barD hf, sub_zero]
  cases l with
  | nil =>
    rw [cobarD, hb, hs]
    simp [cobarD, leftAction, barD_nil, N.d_d]
  | cons a l =>
    have hl : barD (leftAction n f) (a :: l) x = twistPow A (n + 1) (A.d a) • f l x +
        twistPow A n a • leftAction n f l x - twistPow A n a • barD f l x := by
      have h := barD_map (DistribSMul.toAddMonoidHom N.carrier (twistPow A (n + 1) (-twist A a)))
        f l x
      simp only [DistribSMul.toAddMonoidHom_apply] at h
      rw [barD_cons, mergeLetter_leftAction, twistPow_succ_twist]
      refine (congrArg₂ (· + ·) rfl h).trans ?_
      rw [map_neg, twistPow_succ_twist, neg_smul, ← sub_eq_add_neg]
      rfl
    have hd : N.d (leftAction n f (a :: l) x) =
        -((n.negOnePow : ℤ) • twistPow A (n + 1) (A.d a) • f l x) +
          twistPow A n a • N.d (f l x) := by
      refine (N.d_smul_twist _ _).trans ?_
      rw [d_twistPow, hs, smul_assoc, neg_smul, twist_eq_twistPow, twistPow_twistPow, add_comm 1,
        twistPow_succ_succ]
    have hL : leftAction (n + 1) (cobarD n f) (a :: l) x =
        twistPow A n a • cobarD n f l x :=
      congrArg (· • cobarD n f l x) (twistPow_succ_succ n a)
    rw [cobarD, hb, hL, hl, hs, cobarD, map_sub, map_add, hd, map_zsmul, N.d_d, cobarD]
    simp only [smul_add, smul_sub, neg_smul, smul_neg, smul_zero, negOnePow_smul_self, neg_neg,
      smul_comm (twistPow A n a) (_ : ℤ)]
    abel

end Differential


end ComplementaryLemmas.Cobar
