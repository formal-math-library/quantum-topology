import Canon.Lemmas.Coxeter.Deligne.RootSign

/-!
# The weak order and the lifts of the elements of a Coxeter group

* `CoxeterMatrix.IsPrefix`: `v` is a prefix of `w`, the left weak order.
* `CoxeterMatrix.exists_braid_prefix`: two left descents give a prefix in the dihedral subgroup.
* `CoxeterMatrix.liftElement`: the value of a family satisfying the braid relations on a reduced
  word, with `CoxeterMatrix.liftElement_mul`: it does not depend on the word (Matsumoto).
* `CoxeterMatrix.exists_meet`: meets exist in the weak order of a finite Coxeter group.
* `CoxeterMatrix.length_inv_mul_longest`: every element is a prefix of the longest one.
-/

namespace CoxeterMatrix

variable {B : Type*} (M : CoxeterMatrix B)

/-- The element `v` is a prefix of `w` when the lengths of `v` and `v⁻¹ w` add up. -/
def IsPrefix (v w : M.Group) : Prop :=
  M.toCoxeterSystem.length v + M.toCoxeterSystem.length (v⁻¹ * w) = M.toCoxeterSystem.length w

/-- The identity is a prefix of every element. -/
theorem isPrefix_one (w : M.Group) : M.IsPrefix 1 w := by simp [IsPrefix]

/-- Every element is a prefix of itself. -/
theorem isPrefix_refl (w : M.Group) : M.IsPrefix w w := by simp [IsPrefix]

/-- Being a prefix is transitive. -/
theorem IsPrefix.trans {u v w : M.Group} (h : M.IsPrefix u v) (h' : M.IsPrefix v w) :
    M.IsPrefix u w := by
  unfold IsPrefix at *
  have h1 : M.toCoxeterSystem.length (u⁻¹ * w) ≤
      M.toCoxeterSystem.length (u⁻¹ * v) + M.toCoxeterSystem.length (v⁻¹ * w) := by
    simpa [mul_assoc] using M.toCoxeterSystem.length_mul_le (u⁻¹ * v) (v⁻¹ * w)
  have h2 : M.toCoxeterSystem.length w ≤
      M.toCoxeterSystem.length u + M.toCoxeterSystem.length (u⁻¹ * w) := by
    simpa using M.toCoxeterSystem.length_mul_le u (u⁻¹ * w)
  omega

/-- A prefix of the whole length is the element itself. -/
theorem IsPrefix.eq_of_length_le {v w : M.Group} (h : M.IsPrefix v w)
    (hle : M.toCoxeterSystem.length w ≤ M.toCoxeterSystem.length v) : v = w := by
  unfold IsPrefix at h
  exact inv_mul_eq_one.1 (M.toCoxeterSystem.length_eq_zero_iff.1 (by omega))

/-- The prefix of an additive product. -/
theorem isPrefix_mul {v r : M.Group}
    (h : M.toCoxeterSystem.length (v * r) =
      M.toCoxeterSystem.length v + M.toCoxeterSystem.length r) :
    M.IsPrefix v (v * r) := by
  simp [IsPrefix, h]

/-- A simple reflection is a prefix exactly when it is a left descent. -/
theorem isPrefix_simple_iff (s : B) (w : M.Group) :
    M.IsPrefix (M.simple s) w ↔ M.toCoxeterSystem.IsLeftDescent w s := by
  rw [M.toCoxeterSystem.isLeftDescent_iff, IsPrefix, ← M.toCoxeterSystem_simple,
    M.toCoxeterSystem.inv_simple, M.toCoxeterSystem.length_simple, add_comm]

/-- A left descent can be cancelled on both sides of a prefix. -/
theorem isPrefix_simple_mul_iff {s : B} {v w : M.Group}
    (hv : M.toCoxeterSystem.IsLeftDescent v s) (hw : M.toCoxeterSystem.IsLeftDescent w s) :
    M.IsPrefix (M.simple s * v) (M.simple s * w) ↔ M.IsPrefix v w := by
  rw [M.toCoxeterSystem.isLeftDescent_iff] at hv hw
  rw [M.toCoxeterSystem_simple] at hv hw
  have hinv : (M.simple s * v)⁻¹ * (M.simple s * w) = v⁻¹ * w := by group
  simp only [IsPrefix, hinv]
  omega

/-- A left descent of a prefix is a left descent of the element. -/
theorem IsPrefix.isLeftDescent {s : B} {v w : M.Group} (h : M.IsPrefix v w)
    (hv : M.toCoxeterSystem.IsLeftDescent v s) : M.toCoxeterSystem.IsLeftDescent w s :=
  (M.isPrefix_simple_iff s w).1 (((M.isPrefix_simple_iff s v).2 hv).trans M h)

/-- Two distinct left descents of `w` give the prefix which is the alternating word of length
`M s t`, and this word is reduced. -/
theorem exists_braid_prefix [Fintype B] [DecidableEq B] {w : M.Group} {s t : B} (hst : s ≠ t)
    (hs : M.toCoxeterSystem.IsLeftDescent w s) (ht : M.toCoxeterSystem.IsLeftDescent w t) :
    M s t ≠ 0 ∧ M.toCoxeterSystem.length (M.toCoxeterSystem.wordProd (altWord s t (M s t))) =
        M s t ∧
      M.IsPrefix (M.toCoxeterSystem.wordProd (altWord s t (M s t))) w := by
  set cs := M.toCoxeterSystem with hcs
  have hl := cs.isLeftDescent_iff.1 hs
  obtain ⟨k, w', hwk, hlen, ht', hs'⟩ := M.exists_altWord_prefix (cs.simple s * w) t s
    (cs.isLeftDescent_iff_not_isLeftDescent_mul.1 hs)
  have hw : w = cs.wordProd (altWord s t (k + 1)) * w' := by
    rw [altWord, CoxeterSystem.wordProd_cons, mul_assoc, ← hwk,
      cs.simple_mul_simple_cancel_left]
  have hkm : M s t ≠ 0 ∧ M s t ≤ k + 1 := by
    by_contra hc
    have hk : M t s = 0 ∨ k + 1 < M t s := by
      rw [M.symmetric t s]
      omega
    obtain ⟨x, y, hx, hy, hroot⟩ := M.exists_root_altWord t s hst.symm (k + 1) hk
    have hnn : 0 ≤ M.root w t := by
      rw [hw, M.root_mul, hroot, map_add, map_smul, map_smul]
      exact add_nonneg (smul_nonneg hx (M.root_nonneg w' t ht'))
        (smul_nonneg hy (M.root_nonneg w' s hs'))
    exact M.root_ne_zero w t (le_antisymm (M.root_nonpos w t ht) hnn)
  obtain ⟨p, q, hpq⟩ := exists_altWord_add s t (M s t) (k + 1 - M s t)
  rw [Nat.add_sub_cancel' hkm.2] at hpq
  rw [hpq, CoxeterSystem.wordProd_append, mul_assoc] at hw
  set u := cs.wordProd (altWord s t (M s t))
  have h1 : cs.length u ≤ M s t := (cs.length_wordProd_le _).trans_eq (length_altWord _ _ _)
  have h2 : cs.length (u⁻¹ * w) ≤ (k + 1 - M s t) + cs.length w' := by
    rw [hw, inv_mul_cancel_left]
    exact (cs.length_mul_le _ _).trans
      (by gcongr; exact (cs.length_wordProd_le _).trans_eq (length_altWord _ _ _))
  have h3 : cs.length w ≤ cs.length u + cs.length (u⁻¹ * w) := by
    simpa using cs.length_mul_le u (u⁻¹ * w)
  have h4 : cs.length (cs.simple s * w) = k + cs.length w' := hlen
  exact ⟨hkm.1, by omega, show cs.length u + cs.length (u⁻¹ * w) = cs.length w by omega⟩

section Lift

variable {G : Type*} [Monoid G] (f : B → G)

open Classical in
/-- The product of the values of `f` along a chosen reduced word of `w`. -/
noncomputable def liftElement (w : M.Group) : G :=
  if hw : w = 1 then 1 else
    f (M.toCoxeterSystem.exists_leftDescent_of_ne_one hw).choose *
      liftElement (M.toCoxeterSystem.simple
        (M.toCoxeterSystem.exists_leftDescent_of_ne_one hw).choose * w)
termination_by M.toCoxeterSystem.length w
decreasing_by exact (M.toCoxeterSystem.exists_leftDescent_of_ne_one hw).choose_spec

/-- The lift of the identity. -/
theorem liftElement_one : M.liftElement f 1 = 1 := by rw [liftElement]; simp

variable [Fintype B] [DecidableEq B] {f} (hf : M.BraidRelationsHold f)
include hf

/-- The lift may start with any left descent. -/
theorem liftElement_of_isLeftDescent {w : M.Group} {s : B}
    (hs : M.toCoxeterSystem.IsLeftDescent w s) :
    M.liftElement f w = f s * M.liftElement f (M.simple s * w) := by
  induction hn : M.toCoxeterSystem.length w using Nat.strong_induction_on generalizing w s with
  | _ n ih =>
    have hw : w ≠ 1 := by rintro rfl; exact M.toCoxeterSystem.not_isLeftDescent_one s hs
    obtain ⟨t, ht, hlift⟩ : ∃ t, M.toCoxeterSystem.IsLeftDescent w t ∧
        M.liftElement f w = f t * M.liftElement f (M.simple t * w) := by
      refine ⟨(M.toCoxeterSystem.exists_leftDescent_of_ne_one hw).choose,
        (M.toCoxeterSystem.exists_leftDescent_of_ne_one hw).choose_spec, ?_⟩
      conv_lhs => rw [liftElement, dif_neg hw]
      rw [M.toCoxeterSystem_simple]
    by_cases hst : s = t
    · subst hst; exact hlift
    have hword : ∀ (ω : List B) (r : M.Group),
        M.toCoxeterSystem.length (M.toCoxeterSystem.wordProd ω * r) =
          ω.length + M.toCoxeterSystem.length r →
        M.toCoxeterSystem.length (M.toCoxeterSystem.wordProd ω * r) < n →
        M.liftElement f (M.toCoxeterSystem.wordProd ω * r) =
          (ω.map f).prod * M.liftElement f r := by
      intro ω
      induction ω with
      | nil => simp
      | cons a ω ihω =>
        intro r h hlt
        rw [CoxeterSystem.wordProd_cons, mul_assoc, List.length_cons] at h
        rw [CoxeterSystem.wordProd_cons, mul_assoc] at hlt ⊢
        generalize hx : M.toCoxeterSystem.wordProd ω * r = x at h hlt ⊢
        have h1 : M.toCoxeterSystem.length x ≤ ω.length + M.toCoxeterSystem.length r :=
          hx ▸ (M.toCoxeterSystem.length_mul_le _ _).trans
            (by gcongr; exact M.toCoxeterSystem.length_wordProd_le _)
        have h2 := M.toCoxeterSystem.length_simple_mul x a
        have hd : M.toCoxeterSystem.IsLeftDescent (M.toCoxeterSystem.simple a * x) a := by
          rw [M.toCoxeterSystem.isLeftDescent_iff, M.toCoxeterSystem.simple_mul_simple_cancel_left]
          omega
        rw [ih _ hlt hd rfl, ← M.toCoxeterSystem_simple,
          M.toCoxeterSystem.simple_mul_simple_cancel_left, ← hx,
          ihω r (by rw [hx]; omega) (by rw [hx]; omega),
          List.map_cons, List.prod_cons, mul_assoc]
    obtain ⟨h0, hlen, hpre⟩ := M.exists_braid_prefix hst hs ht
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have hkey : ∀ a b : B, M.toCoxeterSystem.wordProd (altWord a b (m + 1)) =
          M.toCoxeterSystem.wordProd (altWord s t (M s t)) →
        f a * M.liftElement f (M.simple a * w) = ((altWord a b (m + 1)).map f).prod *
          M.liftElement f ((M.toCoxeterSystem.wordProd (altWord s t (M s t)))⁻¹ * w) := by
      intro a b hab
      set r := (M.toCoxeterSystem.wordProd (altWord s t (M s t)))⁻¹ * w
      have hw' : M.simple a * w = M.toCoxeterSystem.wordProd (altWord b a m) * r := by
        rw [← M.toCoxeterSystem.simple_mul_simple_cancel_left (w :=
            M.toCoxeterSystem.wordProd (altWord b a m) * r) a, ← mul_assoc (M.toCoxeterSystem.simple a)
            (M.toCoxeterSystem.wordProd _), ← CoxeterSystem.wordProd_cons, ← altWord, hab,
          mul_inv_cancel_left, M.toCoxeterSystem_simple]
      have h3 : M.toCoxeterSystem.length w = m + 1 + M.toCoxeterSystem.length r := by
        rw [← Nat.succ_eq_add_one, ← hm, ← hlen]
        exact hpre.symm
      have hle1 : M.toCoxeterSystem.length (M.simple a * w) ≤ m + M.toCoxeterSystem.length r := by
        rw [hw']
        exact (M.toCoxeterSystem.length_mul_le _ _).trans
          (by gcongr; exact (M.toCoxeterSystem.length_wordProd_le _).trans_eq (length_altWord _ _ _))
      have h2 := M.toCoxeterSystem.length_simple_mul w a
      rw [M.toCoxeterSystem_simple] at h2
      rw [hw'] at hle1 h2 ⊢
      rw [hword _ _ (by rw [length_altWord]; omega) (by omega), altWord, List.map_cons,
        List.prod_cons, mul_assoc]
    rw [hlift, hkey s t (by rw [hm]), hkey t s ?_]
    · rw [← Nat.succ_eq_add_one, ← hm, M.prod_map_altWord_comm hf s t]
    · rw [← Nat.succ_eq_add_one, ← hm]
      simp only [CoxeterSystem.wordProd, toCoxeterSystem_simple]
      exact (M.prod_map_altWord_comm M.simple_braidRelationsHold s t).symm

/-- The lift of a simple reflection. -/
theorem liftElement_simple (s : B) : M.liftElement f (M.simple s) = f s := by
  have hd : M.toCoxeterSystem.IsLeftDescent (M.simple s) s :=
    (M.isPrefix_simple_iff s _).1 (M.isPrefix_refl _)
  rw [M.liftElement_of_isLeftDescent hf hd, ← M.toCoxeterSystem_simple,
    M.toCoxeterSystem.simple_mul_simple_self, M.liftElement_one, mul_one]

/-- **Matsumoto's theorem**: the lift is multiplicative on length-additive products. -/
theorem liftElement_mul {u v : M.Group}
    (h : M.toCoxeterSystem.length (u * v) =
      M.toCoxeterSystem.length u + M.toCoxeterSystem.length v) :
    M.liftElement f (u * v) = M.liftElement f u * M.liftElement f v := by
  induction hn : M.toCoxeterSystem.length u using Nat.strong_induction_on generalizing u with
  | _ n ih =>
    by_cases hu : u = 1
    · subst hu; simp [M.liftElement_one]
    obtain ⟨s, hs⟩ := M.toCoxeterSystem.exists_leftDescent_of_ne_one hu
    have hs' : M.toCoxeterSystem.IsLeftDescent (u * v) s :=
      IsPrefix.isLeftDescent M (M.isPrefix_mul h) hs
    have h1 := M.toCoxeterSystem.isLeftDescent_iff.1 hs
    have h2 := M.toCoxeterSystem.isLeftDescent_iff.1 hs'
    rw [M.toCoxeterSystem_simple] at h1 h2
    rw [← mul_assoc] at h2
    rw [M.liftElement_of_isLeftDescent hf hs, M.liftElement_of_isLeftDescent hf hs', ← mul_assoc,
      ih _ (by omega) (by omega) rfl, mul_assoc]

end Lift

variable [Finite M.Group]

/-- **Meets exist** in the weak order of a finite Coxeter group. -/
theorem exists_meet [Fintype B] [DecidableEq B] (y z : M.Group) :
    ∃ c, M.IsPrefix c y ∧ M.IsPrefix c z ∧
      ∀ v, M.IsPrefix v y → M.IsPrefix v z → M.IsPrefix v c := by
  obtain ⟨c, ⟨hcy, hcz⟩, hmax⟩ := Set.exists_max_image {v | M.IsPrefix v y ∧ M.IsPrefix v z}
    M.toCoxeterSystem.length (Set.toFinite _) ⟨1, M.isPrefix_one y, M.isPrefix_one z⟩
  refine ⟨c, hcy, hcz, fun v hvy hvz => ?_⟩
  suffices H : ∀ (n : ℕ) (y z a b : M.Group), M.toCoxeterSystem.length y ≤ n →
      M.IsPrefix a y → M.IsPrefix a z → M.IsPrefix b y → M.IsPrefix b z →
      ∃ d, M.IsPrefix d y ∧ M.IsPrefix d z ∧ M.IsPrefix a d ∧ M.IsPrefix b d by
    obtain ⟨d, hdy, hdz, hvd, hcd⟩ := H _ y z v c le_rfl hvy hvz hcy hcz
    rwa [IsPrefix.eq_of_length_le M hcd (hmax d ⟨hdy, hdz⟩)]
  intro n
  induction n with
  | zero =>
    intro y z a b hy ha haz hb hbz
    unfold IsPrefix at ha hb
    obtain rfl : a = 1 := M.toCoxeterSystem.length_eq_zero_iff.1 (by omega)
    exact ⟨b, hb, hbz, M.isPrefix_one b, M.isPrefix_refl b⟩
  | succ n ih =>
    intro y z a b hy ha haz hb hbz
    have hstep : ∀ (s : B) (a' b' : M.Group), M.toCoxeterSystem.IsLeftDescent a' s →
        M.toCoxeterSystem.IsLeftDescent b' s → M.IsPrefix a' y → M.IsPrefix a' z →
        M.IsPrefix b' y → M.IsPrefix b' z →
        ∃ d, M.IsPrefix d y ∧ M.IsPrefix d z ∧ M.IsPrefix a' d ∧ M.IsPrefix b' d := by
      intro s a' b' hsa hsb h1 h2 h3 h4
      have hsy := IsPrefix.isLeftDescent M h1 hsa
      have hsz := IsPrefix.isLeftDescent M h2 hsa
      have hly := M.toCoxeterSystem.isLeftDescent_iff.1 hsy
      rw [M.toCoxeterSystem_simple] at hly
      obtain ⟨d, hdy, hdz, had, hbd⟩ := ih (M.simple s * y) (M.simple s * z) (M.simple s * a')
        (M.simple s * b') (by omega) ((M.isPrefix_simple_mul_iff hsa hsy).2 h1)
        ((M.isPrefix_simple_mul_iff hsa hsz).2 h2) ((M.isPrefix_simple_mul_iff hsb hsy).2 h3)
        ((M.isPrefix_simple_mul_iff hsb hsz).2 h4)
      have hd : ¬M.toCoxeterSystem.IsLeftDescent d s := fun h => by
        have := IsPrefix.isLeftDescent M hdy h
        exact (M.toCoxeterSystem.isLeftDescent_iff_not_isLeftDescent_mul.1 hsy)
          (by rwa [M.toCoxeterSystem_simple])
      have hd' : M.toCoxeterSystem.IsLeftDescent (M.simple s * d) s := by
        rw [M.toCoxeterSystem.isLeftDescent_iff, ← M.toCoxeterSystem_simple,
          M.toCoxeterSystem.simple_mul_simple_cancel_left]
        exact (M.toCoxeterSystem.not_isLeftDescent_iff.1 hd).symm
      have hcancel : M.simple s * (M.simple s * d) = d := by
        rw [← M.toCoxeterSystem_simple, M.toCoxeterSystem.simple_mul_simple_cancel_left]
      refine ⟨M.simple s * d, ?_, ?_, ?_, ?_⟩
      · exact (M.isPrefix_simple_mul_iff hd' hsy).1 (by rwa [hcancel])
      · exact (M.isPrefix_simple_mul_iff hd' hsz).1 (by rwa [hcancel])
      · exact (M.isPrefix_simple_mul_iff hsa hd').1 (by rwa [hcancel])
      · exact (M.isPrefix_simple_mul_iff hsb hd').1 (by rwa [hcancel])
    by_cases ha1 : a = 1
    · subst ha1; exact ⟨b, hb, hbz, M.isPrefix_one b, M.isPrefix_refl b⟩
    by_cases hb1 : b = 1
    · subst hb1; exact ⟨a, ha, haz, M.isPrefix_refl a, M.isPrefix_one a⟩
    obtain ⟨s, hs⟩ := M.toCoxeterSystem.exists_leftDescent_of_ne_one ha1
    obtain ⟨t, ht⟩ := M.toCoxeterSystem.exists_leftDescent_of_ne_one hb1
    by_cases hst : s = t
    · subst hst; exact hstep s a b hs ht ha haz hb hbz
    have hpy := M.exists_braid_prefix hst (IsPrefix.isLeftDescent M ha hs)
      (IsPrefix.isLeftDescent M hb ht)
    have hpz := M.exists_braid_prefix hst (IsPrefix.isLeftDescent M haz hs)
      (IsPrefix.isLeftDescent M hbz ht)
    set u := M.toCoxeterSystem.wordProd (altWord s t (M s t)) with hu
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpy.1
    have hdesc : ∀ a' b' : B, u = M.toCoxeterSystem.wordProd (altWord a' b' (m + 1)) →
        M.toCoxeterSystem.IsLeftDescent u a' := by
      intro a' b' h
      have hlu := hpy.2.1
      change M.toCoxeterSystem.length _ < M.toCoxeterSystem.length u
      rw [hlu, h, altWord, CoxeterSystem.wordProd_cons,
        M.toCoxeterSystem.simple_mul_simple_cancel_left, hm]
      exact Nat.lt_succ_of_le ((M.toCoxeterSystem.length_wordProd_le _).trans_eq
        (length_altWord _ _ _))
    have hus : M.toCoxeterSystem.IsLeftDescent u s := hdesc s t (by rw [hu, hm])
    have hut : M.toCoxeterSystem.IsLeftDescent u t := hdesc t s (by
      rw [hu, ← Nat.succ_eq_add_one, ← hm]
      simp only [CoxeterSystem.wordProd, toCoxeterSystem_simple]
      exact M.prod_map_altWord_comm M.simple_braidRelationsHold s t)
    obtain ⟨c, hcy, hcz, hac, huc⟩ := hstep s a u hs hus ha haz hpy.2.2 hpz.2.2
    have hct : M.toCoxeterSystem.IsLeftDescent c t := IsPrefix.isLeftDescent M huc hut
    obtain ⟨d, hdy, hdz, hcd, hbd⟩ := hstep t c b hct ht hcy hcz hb hbz
    exact ⟨d, hdy, hdz, hac.trans M hcd, hbd⟩

/-- The longest element of a finite Coxeter group. -/
noncomputable def longest : M.Group :=
  (Finite.exists_max M.toCoxeterSystem.length).choose

/-- The longest element has the greatest length. -/
theorem length_le_longest (w : M.Group) :
    M.toCoxeterSystem.length w ≤ M.toCoxeterSystem.length M.longest :=
  (Finite.exists_max M.toCoxeterSystem.length).choose_spec w

/-- Every simple reflection is a left descent of the longest element. -/
theorem isLeftDescent_longest (s : B) : M.toCoxeterSystem.IsLeftDescent M.longest s :=
  lt_of_le_of_ne (M.length_le_longest _) (M.toCoxeterSystem.length_simple_mul_ne _ _)

/-- Every element is a prefix of the longest element. -/
theorem isPrefix_longest [Fintype B] [DecidableEq B] (u : M.Group) : M.IsPrefix u M.longest := by
  induction hn : M.toCoxeterSystem.length u using Nat.strong_induction_on generalizing u with
  | _ n ih =>
    by_cases hu : u = 1
    · subst hu; exact M.isPrefix_one _
    obtain ⟨s, hs⟩ := M.toCoxeterSystem.exists_rightDescent_of_ne_one hu
    set v := u * M.simple s with hv
    have hvl : M.toCoxeterSystem.length v + 1 = M.toCoxeterSystem.length u := by
      simpa [hv] using M.toCoxeterSystem.isRightDescent_iff.1 hs
    have huv : u = v * M.simple s := by
      rw [hv, ← M.toCoxeterSystem_simple, M.toCoxeterSystem.simple_mul_simple_cancel_right]
    have hpre := ih _ (by omega) v rfl
    have hroot : M.root v⁻¹ s ≥ 0 := M.root_nonneg _ _ fun h => by
      have h' := M.toCoxeterSystem.isLeftDescent_inv_iff.1 h
      have := M.toCoxeterSystem.isRightDescent_iff.1 h'
      rw [M.toCoxeterSystem_simple, ← huv] at this
      omega
    have hneg : M.root (v⁻¹ * M.longest) s ≤ 0 := by
      rw [M.root_mul, ← (Finset.univ_sum_single (M.root v⁻¹ s)), map_sum]
      refine Finset.sum_nonpos fun r _ => ?_
      rw [show (Pi.single r (M.root v⁻¹ s r) : B → ℝ) = M.root v⁻¹ s r • Pi.single r 1 by
        rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul]
      exact smul_nonpos_of_nonneg_of_nonpos (hroot r)
        (M.root_nonpos _ _ (M.isLeftDescent_longest r))
    have hdesc : M.toCoxeterSystem.IsLeftDescent (v⁻¹ * M.longest) s := by
      by_contra hc
      exact M.root_ne_zero _ _ (le_antisymm hneg (M.root_nonneg _ _ hc))
    have h1 := M.toCoxeterSystem.isLeftDescent_iff.1 hdesc
    have hinv : u⁻¹ * M.longest = M.simple s * (v⁻¹ * M.longest) := by
      rw [huv, mul_inv_rev, ← M.toCoxeterSystem_simple, M.toCoxeterSystem.inv_simple, mul_assoc]
    unfold IsPrefix at hpre ⊢
    rw [hinv, ← M.toCoxeterSystem_simple]
    omega

/-- The length of `u⁻¹ w₀` is the length of `w₀` less that of `u`. -/
theorem length_inv_mul_longest [Fintype B] [DecidableEq B] (u : M.Group) :
    M.toCoxeterSystem.length (u⁻¹ * M.longest) + M.toCoxeterSystem.length u =
      M.toCoxeterSystem.length M.longest := by
  rw [add_comm]; exact M.isPrefix_longest u

/-- The longest element is an involution. -/
theorem longest_inv [Fintype B] [DecidableEq B] : M.longest⁻¹ = M.longest :=
  IsPrefix.eq_of_length_le M (M.isPrefix_longest _) (M.toCoxeterSystem.length_inv _).ge

/-- The lengths of `u` and `v` add in `u v` exactly when `v` is a prefix of `u⁻¹ w₀`. -/
theorem isPrefix_inv_mul_longest_iff [Fintype B] [DecidableEq B] (u v : M.Group) :
    M.IsPrefix v (u⁻¹ * M.longest) ↔ M.toCoxeterSystem.length (u * v) =
      M.toCoxeterSystem.length u + M.toCoxeterSystem.length v := by
  have h1 := M.length_inv_mul_longest u
  have h2 := M.length_inv_mul_longest (u * v)
  rw [mul_inv_rev, mul_assoc] at h2
  unfold IsPrefix
  omega

end CoxeterMatrix
