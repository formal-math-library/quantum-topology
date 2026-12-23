/-
Where two is invertible, dotted cobordisms are the cobordisms of the restricted category.
-/
import Canon.BarNatan.DottedShifted
import Canon.BarNatan.RestrictedCob3
import Canon.Lemmas.BarNatan.DottedHandle
import Canon.Lemmas.BarNatan.DottedQuotient
import Canon.Lemmas.BarNatan.MarkedComponent.Join

/-!
# The restricted category of cobordisms and dotted cobordisms

Bar-Natan restricts the category of cobordisms: the coefficients are taken in `ℤ[1/2]`, cobordisms
with a component of genus greater than one are zero, and only morphisms of degree zero between
smoothings with degree shifts are kept.  In the category of dotted cobordisms a handle is twice a
dot.  So a dot is half a handle over `ℤ[1/2]`, and the two categories are equivalent.

## Main results

* `BarNatan.ShiftedDotted.exists_isEquivalence_restricted`: the equivalence.
-/

open CategoryTheory Finset

noncomputable section

namespace BarNatan

variable {k : ℕ} {O O' O'' : Smoothing k}

/-! ### The relations of the restricted category -/

namespace Cob3Half

/-- The functor that takes a formal combination of cobordisms to its class. -/
def quotient (k : ℕ) : Free ZInvTwo (Cob3 k) ⥤ Cob3Half k :=
  CategoryTheory.Quotient.functor (restrictedRel k)

instance quotient_additive (k : ℕ) : (quotient k).Additive := restrictedRel.functor_additive

instance quotient_linear (k : ℕ) : (quotient k).Linear ZInvTwo :=
  CategoryTheory.Quotient.linear_functor ZInvTwo (restrictedRel k) restrictedRel_smul

/-- The relations of the restricted category hold. -/
theorem map_eq_zero {x : Cob3.halfOf O ⟶ Cob3.halfOf O'} (hx : x ∈ restrictedGen O O') :
    (quotient k).map x = 0 := by
  have h : restrictedRel k x 0 := by
    refine AddSubgroup.subset_closure ⟨O, O', 𝟙 _, x, 𝟙 _, hx, ?_⟩
    rw [sub_zero, Category.comp_id, Category.id_comp]
  exact (CategoryTheory.Quotient.sound (restrictedRel k) h).trans ((quotient k).map_zero _ _)

/-- The functor that takes an integral combination of cobordisms to its class. -/
def ofInt (k : ℕ) : Free ℤ (Cob3 k) ⥤ Cob3Half k := Cob3.changeCoeff ZInvTwo k ⋙ quotient k

instance ofInt_additive (k : ℕ) : (ofInt k).Additive :=
  inferInstanceAs (Cob3.changeCoeff ZInvTwo k ⋙ quotient k).Additive

theorem ofInt_freeMk (C : Cobordism O O') : (ofInt k).map (Cob3.freeMk C) = homMk C :=
  congrArg (quotient k).map (Cob3.changeCoeff_map_freeMk C)

theorem ofInt_eq_zero {x : Cob3.freeOf O ⟶ Cob3.freeOf O'} (hx : x ∈ localGen O O') :
    (ofInt k).map x = 0 :=
  map_eq_zero (Or.inl ⟨x, hx, rfl⟩)

/-- A cobordism with a component of genus greater than one is zero. -/
theorem homMk_eq_zero (C : Cobordism O O') (hC : C.HasHighGenus) : homMk C = 0 :=
  map_eq_zero (Or.inr ⟨C, hC, rfl⟩)

/-- The relation `S`: a cobordism with a closed sphere is zero. -/
theorem homMk_eq_zero_of_sphere (C : Cobordism O O') (hC : 0 ∈ C.closed) : homMk C = 0 :=
  (ofInt_freeMk C).symm.trans (ofInt_eq_zero (Or.inl ⟨C, hC, rfl⟩))

/-- The relation `T`: a closed torus is a factor of two. -/
theorem homMk_addClosed_one (C : Cobordism O O') : homMk (C.addClosed 1) = homMk C + homMk C := by
  have h := ofInt_eq_zero (Or.inr (Or.inl ⟨C, rfl⟩))
  rw [Functor.map_sub, Functor.map_add, sub_eq_zero] at h
  exact ((ofInt_freeMk _).symm.trans h).trans (congrArg₂ (· + ·) (ofInt_freeMk C) (ofInt_freeMk C))

/-- The relation `4Tu`. -/
theorem homMk_fourTu (D : Cobordism (O.addLoops 4) O') :
    homMk ((Cobordism.tube O 0 1).comp D) + homMk ((Cobordism.tube O 2 3).comp D) =
      homMk ((Cobordism.tube O 0 2).comp D) + homMk ((Cobordism.tube O 1 3).comp D) := by
  have h := ofInt_eq_zero (Or.inr (Or.inr ⟨D, rfl⟩))
  simp only [fourTuTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    one_smul, neg_smul, Functor.map_add, Functor.map_neg] at h
  simp only [← ofInt_freeMk]
  refine sub_eq_zero.1 (Eq.trans ?_ h)
  abel

/-- **Neck cutting**: twice an annulus is two disks with a handle on one of them. -/
theorem homMk_neckOn (O : Smoothing k) :
    homMk (Cobordism.neckOn O) + homMk (Cobordism.neckOn O) =
      homMk (Cobordism.disksOn O ![1, 0]) + homMk (Cobordism.disksOn O ![0, 1]) := by
  let C : Cobordism O (O.addLoops 2) := Cobordism.disksOn O fun _ => 0
  let n (j : Fin 2) : Port O (O.addLoops 2) := Sum.inr (Sum.inr (O.newLoop j))
  have hn (j : Fin 2) (x) : C.rel.r (n j) x ↔ Cobordism.capLabel O id x = Sum.inr (Sum.inr j) :=
    eq_comm
  have h0 (x) : C.genus x = 0 := by
    rcases Cobordism.capPort_cases x with ⟨i, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨j, rfl⟩ <;> rfl
  have h01 : ¬ C.rel.r (n 0) (n 1) := fun h => by simpa [n] using (hn 0 (n 1)).1 h
  have h1 : C.join (n 0) (n 1) = Cobordism.neckOn O := by
    refine Cobordism.ext' (fun x y => ?_) (fun x => ?_) (C.join_closed _ _)
    · rw [Cobordism.join_rel]
      simp only [hn]
      change Cobordism.capLabel O id x = Cobordism.capLabel O id y ∨ _ ↔
        Cobordism.capLabel O (fun _ => 0) x = Cobordism.capLabel O (fun _ => 0) y
      rcases Cobordism.capPort_cases x with ⟨i, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨j, rfl⟩ <;>
        rcases Cobordism.capPort_cases y with ⟨i', rfl⟩ | ⟨l', rfl⟩ | ⟨l', rfl⟩ | ⟨j', rfl⟩ <;>
        simp
      omega
    · rw [Cobordism.join_genus, if_neg h01, h0, h0, h0, ite_self]
      rcases Cobordism.capPort_cases x with ⟨i, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨j, rfl⟩ <;> rfl
  have h2 (j : Fin 2) : C.join (n j) (n j) = Cobordism.disksOn O (Pi.single j 1) := by
    refine Cobordism.ext' (fun x y => ?_) (fun x => ?_) (C.join_closed _ _)
    · rw [Cobordism.join_rel, or_self, or_self]
      exact or_iff_left_of_imp fun h => C.rel.trans (C.rel.symm h.1) h.2
    · rw [Cobordism.join_genus, if_pos (C.rel.refl (n j)), h0, h0]
      simp only [or_self, hn]
      rcases Cobordism.capPort_cases x with ⟨i, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨j', rfl⟩
      · rfl
      · rfl
      · exact if_neg (by simp)
      · change _ = (Pi.single j 1 : Fin 2 → ℕ) j'
        simp [Pi.single_apply]
  have h := homMk_fourTu (C.perforated ![n 0, n 0, n 1, n 1])
  rw [C.tube_comp_perforated _ (by decide), C.tube_comp_perforated _ (by decide),
    C.tube_comp_perforated _ (by decide), C.tube_comp_perforated _ (by decide)] at h
  change homMk (C.join (n 0) (n 0)) + homMk (C.join (n 1) (n 1)) =
    homMk (C.join (n 0) (n 1)) + homMk (C.join (n 0) (n 1)) at h
  rw [h1, h2, h2] at h
  convert h.symm using 4 <;> ext j <;> fin_cases j <;> rfl

end Cob3Half

/-! ### Dots as halves of handles -/

namespace DottedCobordism

/-- A handle in place of each dot lowers the degree by twice the number of dots. -/
theorem degree_weigh_one (C : DottedCobordism O O') :
    (C.weigh 1).degree = C.toCobordism.degree - 2 * (C.totalDots : ℤ) := by
  rw [degree_weigh, Nat.cast_one, mul_one]
  rfl

/-- The numbers of dots of two cobordisms placed atop each other add up. -/
theorem totalDots_comp (C : DottedCobordism O O') (C' : DottedCobordism O' O'') :
    (C.comp C').totalDots = C.totalDots + C'.totalDots := by
  have h := degree_weigh_one (C.comp C')
  rw [weigh_comp, Cobordism.degree_comp, toCobordism_comp, Cobordism.degree_comp,
    degree_weigh_one, degree_weigh_one] at h
  omega

theorem totalDots_ofCobordism (C : Cobordism O O') : (ofCobordism C).totalDots = 0 := by
  have h := degree_weigh_one (ofCobordism C)
  rw [← weigh_zero, weigh_ofCobordism, weigh_ofCobordism] at h
  omega

theorem totalDots_addClosed (C : DottedCobordism O O') (g d : ℕ) :
    (C.addClosed g d).totalDots = C.totalDots + d := by
  change _ + (((g, d) ::ₘ C.closed).map Prod.snd).sum = _ + (C.closed.map Prod.snd).sum + d
  rw [Multiset.map_cons, Multiset.sum_cons, add_comm d, add_assoc]
  rfl

theorem totalDots_caps (O : Smoothing k) {n : ℕ} (d : Fin n → ℕ) :
    (caps O d).totalDots = ∑ j, d j := by
  have h := degree_weigh_one (caps O d)
  have h' : (caps O d).toCobordism = (caps O fun _ : Fin n => 0).weigh 1 := by
    rw [← weigh_zero, weigh_caps, weigh_caps]
    simp
  rw [h'] at h
  change (caps O d).degree = (caps O fun _ => 0).degree - _ at h
  rw [degree_caps, degree_caps] at h
  simp only [sum_sub_distrib, ← mul_sum, Nat.cast_zero, sum_const_zero] at h
  have : (((caps O d).totalDots : ℕ) : ℤ) = ((∑ j, d j : ℕ) : ℤ) := by
    push_cast
    linarith
  exact_mod_cast this

end DottedCobordism

namespace Cob3Half

/-- The class of a dotted cobordism in which each dot is replaced by a handle and a factor `h`. -/
def dotted (h : ZInvTwo) (C : DottedCobordism O O') : of O ⟶ of O' :=
  h ^ C.totalDots • homMk (C.weigh 1)

theorem dotted_ofCobordism (h : ZInvTwo) (C : Cobordism O O') :
    dotted h (DottedCobordism.ofCobordism C) = homMk C := by
  rw [dotted, DottedCobordism.totalDots_ofCobordism, DottedCobordism.weigh_ofCobordism, pow_zero,
    one_smul]

theorem dotted_comp (h : ZInvTwo) (C : DottedCobordism O O') (C' : DottedCobordism O' O'') :
    dotted h (C.comp C') = dotted h C ≫ dotted h C' := by
  rw [dotted, dotted, dotted, Linear.smul_comp, Linear.comp_smul, smul_smul, ← pow_add,
    homMk_comp, DottedCobordism.totalDots_comp, DottedCobordism.weigh_comp]

/-- The functor that replaces each dot by a handle and a factor `h`. -/
def ofDot (h : ZInvTwo) (k : ℕ) : Cob3Dot k ⥤ Cob3Half k where
  obj X := of (Cob3Dot.smoothing X)
  map {X Y} C := dotted (O := Cob3Dot.smoothing X) (O' := Cob3Dot.smoothing Y) h C
  map_id X := (dotted_ofCobordism h (Cobordism.id (Cob3Dot.smoothing X))).trans (homMk_id _)
  map_comp C C' := dotted_comp h C C'

/-- The linear functor that replaces each dot by a handle and a factor `h`. -/
def ofFreeDot (h : ZInvTwo) (k : ℕ) : Free ZInvTwo (Cob3Dot k) ⥤ Cob3Half k :=
  Free.lift ZInvTwo (ofDot h k)

instance ofFreeDot_additive (h : ZInvTwo) (k : ℕ) : (ofFreeDot h k).Additive :=
  Free.lift_additive ZInvTwo (ofDot h k)

theorem ofFreeDot_freeMk (h : ZInvTwo) (C : DottedCobordism O O') :
    (ofFreeDot h k).map (Cob3Dot.freeMk ZInvTwo C) = dotted h C :=
  (Free.lift_map_single ZInvTwo (ofDot h k) (Cob3Dot.homMk C) 1).trans (one_smul _ _)

/-- The relations of dotted cobordisms hold when each dot is half a handle. -/
theorem ofFreeDot_eq_zero {h : ZInvTwo} (hh : 2 * h = 1)
    {x : Cob3Dot.freeOf ZInvTwo O ⟶ Cob3Dot.freeOf ZInvTwo O'} (hx : x ∈ dottedGen ZInvTwo O O') :
    (ofFreeDot h k).map x = 0 := by
  have hn : dotted h (DottedCobordism.neck O) =
      dotted h (DottedCobordism.caps O ![1, 0]) + dotted h (DottedCobordism.caps O ![0, 1]) := by
    rw [DottedCobordism.neck, dotted_ofCobordism, dotted, dotted, DottedCobordism.totalDots_caps,
      DottedCobordism.totalDots_caps, DottedCobordism.weigh_caps, DottedCobordism.weigh_caps]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero, zero_add,
      pow_one, one_mul]
    change _ = h • homMk (Cobordism.disksOn O ![1, 0]) + h • homMk (Cobordism.disksOn O ![0, 1])
    rw [← smul_add, ← homMk_neckOn, ← two_smul ZInvTwo, smul_smul, mul_comm h, hh, one_smul]
  rcases hx with ⟨C, hC, rfl⟩ | ⟨C, rfl⟩ | ⟨C, hC, rfl⟩ | ⟨D, rfl⟩
  · have h0 : 0 ∈ (C.weigh 1).closed :=
      Multiset.mem_map_of_mem (fun c : ℕ × ℕ => c.1 + 1 * c.2) hC
    have h1 : dotted h C = 0 := by rw [dotted, homMk_eq_zero_of_sphere _ h0, smul_zero]
    exact (ofFreeDot_freeMk h C).trans h1
  · have h1 : (C.addClosed 0 1).weigh 1 = (C.weigh 1).addClosed 1 :=
      Cobordism.ext' (fun _ _ => Iff.rfl) (fun _ => rfl) (Multiset.map_cons _ _ _)
    refine (Functor.map_sub _).trans (sub_eq_zero.2 ?_)
    rw [ofFreeDot_freeMk, ofFreeDot_freeMk, dotted, dotted, h1, homMk_addClosed_one,
      DottedCobordism.totalDots_addClosed, ← two_smul ZInvTwo, smul_smul, pow_succ, mul_assoc,
      mul_comm h, hh, mul_one]
  · have h2 : (C.weigh 1).HasHighGenus := by
      rcases hC with ⟨p, hp⟩ | ⟨c, hc, hc'⟩
      · exact Or.inl ⟨p, show 1 < C.genus p + 1 * C.dots p by omega⟩
      · exact Or.inr ⟨_, Multiset.mem_map_of_mem (fun c : ℕ × ℕ => c.1 + 1 * c.2) hc,
          show 1 < c.1 + 1 * c.2 by omega⟩
    have h3 : dotted h C = 0 := by rw [dotted, homMk_eq_zero _ h2, smul_zero]
    exact (ofFreeDot_freeMk h C).trans h3
  · refine (Functor.map_sub _).trans ((congrArg (· - _) (Functor.map_sub _)).trans ?_)
    rw [ofFreeDot_freeMk, ofFreeDot_freeMk, ofFreeDot_freeMk]
    have h4 : dotted h ((DottedCobordism.neck O).comp D) -
        dotted h ((DottedCobordism.caps O ![1, 0]).comp D) -
          dotted h ((DottedCobordism.caps O ![0, 1]).comp D) = 0 := by
      rw [dotted_comp, dotted_comp, dotted_comp, hn, Preadditive.add_comp, add_sub_cancel_left,
        sub_self]
    exact h4

end Cob3Half

/-! ### Handles as multiples of dots -/

/-- Over any ring, the cobordism in which each dot is replaced by a handle is a multiple of the
dotted cobordism by a power of two; `n` bounds the number of dots. -/
theorem Cob3Dotl.exists_homMk_weigh (R : Type) [CommRing R] (n : ℕ) : ∀ C : DottedCobordism O O',
    ∑ x, C.dots x + (C.closed.map Prod.snd).sum ≤ n →
      ∃ m : ℕ, homMk R (DottedCobordism.ofCobordism (C.weigh 1)) = (2 : R) ^ m • homMk R C := by
  induction n with
  | zero =>
    intro C hC
    have hd (x) : C.dots x = 0 := sum_eq_zero_iff.1 (by omega) x (mem_univ x)
    have hc : ∀ c ∈ C.closed, c.2 = 0 := fun c hc => by
      have := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem Prod.snd hc)
      omega
    refine ⟨0, ?_⟩
    rw [pow_zero, one_smul]
    congr 1
    refine DottedCobordism.ext' (fun _ _ => Iff.rfl) (fun x => ?_) (fun x => (hd x).symm) ?_
    · change C.genus x + 1 * C.dots x = C.genus x
      rw [hd, mul_zero, add_zero]
    · change (C.closed.map fun c => c.1 + 1 * c.2).map (fun g => (g, 0)) = C.closed
      rw [Multiset.map_map]
      refine (Multiset.map_congr rfl fun c h => ?_).trans (Multiset.map_id _)
      exact Prod.ext (by simp [hc c h]) (hc c h).symm
  | succ n ih =>
    intro C hC
    by_cases hp : ∃ p, C.dots p ≠ 0
    · obtain ⟨p, hp⟩ := hp
      let E : DottedCobordism O O' :=
        { C with
          dots := fun y => C.dots y - if C.rel.r p y then 1 else 0
          dots_congr := fun x y h => by
            rw [C.dots_congr x y h, if_congr ⟨fun h' => C.rel.trans h' h,
              fun h' => C.rel.trans h' (C.rel.symm h)⟩ rfl rfl] }
      have h1 : E.addDots p 1 = C := by
        refine DottedCobordism.ext' (fun _ _ => Iff.rfl) (fun _ => rfl) (fun x => ?_) rfl
        change C.dots x - (if C.rel.r p x then 1 else 0) + (if C.rel.r p x then 1 else 0) = C.dots x
        split_ifs with h
        · rw [← C.dots_congr p x h]
          omega
        · rfl
      have h2 : (E.addHandle p).weigh 1 = (E.addDots p 1).weigh 1 := by
        refine Cobordism.ext' (fun _ _ => Iff.rfl) (fun x => ?_) rfl
        change C.genus x + (if C.rel.r p x then 1 else 0) + 1 * E.dots x =
          C.genus x + 1 * (E.dots x + if C.rel.r p x then 1 else 0)
        ring
      have h3 : ∑ x, E.dots x < ∑ x, C.dots x := by
        refine sum_lt_sum (fun x _ => Nat.sub_le _ _) ⟨p, mem_univ p, ?_⟩
        change C.dots p - (if C.rel.r p p then 1 else 0) < C.dots p
        rw [if_pos (C.rel.refl p)]
        omega
      obtain ⟨m, hm⟩ := ih (E.addHandle p) (by
        change ∑ x, E.dots x + (C.closed.map Prod.snd).sum ≤ n
        omega)
      refine ⟨m + 1, ?_⟩
      rw [← h1, ← h2, hm, homMk_addHandle, smul_smul, pow_succ]
    · by_cases hc : ∃ c ∈ C.closed, c.2 ≠ 0
      · obtain ⟨⟨g, d⟩, hc, hd⟩ := hc
        obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
        obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hc
        let E : DottedCobordism O O' := { C with closed := s }
        have h1 : E.addClosed g (d + 1) = C :=
          DottedCobordism.ext' (fun _ _ => Iff.rfl) (fun _ => rfl) (fun _ => rfl) hs.symm
        have h2 : (E.addClosed (g + 1) d).weigh 1 = (E.addClosed g (d + 1)).weigh 1 := by
          refine Cobordism.ext' (fun _ _ => Iff.rfl) (fun _ => rfl) ?_
          change Multiset.map _ (_ ::ₘ s) = Multiset.map _ (_ ::ₘ s)
          rw [Multiset.map_cons, Multiset.map_cons]
          congr 1
          ring
        rw [hs, Multiset.map_cons, Multiset.sum_cons] at hC
        obtain ⟨m, hm⟩ := ih (E.addClosed (g + 1) d) (by
          change ∑ x, C.dots x + (((g + 1, d) ::ₘ s).map Prod.snd).sum ≤ n
          rw [Multiset.map_cons, Multiset.sum_cons]
          omega)
        refine ⟨m + 1, ?_⟩
        rw [← h1, ← h2, hm, homMk_addClosed_succ, smul_smul, pow_succ]
      · push Not at hp hc
        refine ih C (le_of_eq_of_le ?_ n.zero_le)
        rw [sum_eq_zero fun x _ => hp x, zero_add, Multiset.sum_eq_zero]
        simpa using fun d g h => hc (g, d) h

/-- Over any ring, a cobordism with a component of genus greater than one is zero among dotted
cobordisms. -/
theorem Cob3Dotl.homMk_ofCobordism_eq_zero (R : Type) [CommRing R] (C : Cobordism O O')
    (hC : C.HasHighGenus) : homMk R (DottedCobordism.ofCobordism C) = 0 := by
  let D : DottedCobordism O O' :=
    { C with
      genus := fun _ => 0
      genus_congr := fun _ _ _ => rfl
      dots := C.genus
      dots_congr := C.genus_congr
      closed := C.closed.map fun g => (0, g) }
  have h : D.weigh 1 = C := by
    refine Cobordism.ext' (fun _ _ => Iff.rfl) (fun x => ?_) ?_
    · change 0 + 1 * C.genus x = C.genus x
      ring
    · change (C.closed.map fun g => (0, g)).map (fun c : ℕ × ℕ => c.1 + 1 * c.2) = C.closed
      rw [Multiset.map_map]
      simp
  obtain ⟨m, hm⟩ := exists_homMk_weigh R _ D le_rfl
  rw [← h, hm]
  rcases hC with ⟨p, hp⟩ | ⟨g, hg, hg'⟩
  · rw [homMk_eq_zero_of_two_le_dots R D p hp, smul_zero]
  · rw [homMk_eq_zero_of_two_le_closed R D (0, g) (Multiset.mem_map_of_mem _ hg) hg', smul_zero]

namespace Cob3Half

/-- The linear functor from combinations of cobordisms to dotted cobordisms. -/
def freeToDotl (k : ℕ) : Free ZInvTwo (Cob3 k) ⥤ Cob3Dotl ZInvTwo k :=
  Free.lift ZInvTwo (Cob3.toDotl ZInvTwo k)

instance freeToDotl_additive (k : ℕ) : (freeToDotl k).Additive :=
  Free.lift_additive ZInvTwo (Cob3.toDotl ZInvTwo k)

theorem freeToDotl_halfMk (C : Cobordism O O') :
    (freeToDotl k).map (Cob3.halfMk C) =
      Cob3Dotl.homMk ZInvTwo (DottedCobordism.ofCobordism C) :=
  (Free.lift_map_single ZInvTwo (Cob3.toDotl ZInvTwo k) (Cob3.homMk C) 1).trans (one_smul _ _)

/-- The relations of the restricted category hold among dotted cobordisms. -/
theorem freeToDotl_eq_zero {x : Cob3.halfOf O ⟶ Cob3.halfOf O'} (hx : x ∈ restrictedGen O O') :
    (freeToDotl k).map x = 0 := by
  rcases hx with ⟨y, hy, rfl⟩ | ⟨C, hC, rfl⟩
  · let F : Free ℤ (Cob3 k) ⥤ Cob3Dotl ZInvTwo k := Cob3.changeCoeff ZInvTwo k ⋙ freeToDotl k
    have hF (C : Cobordism O O') : F.map (Cob3.freeMk C) =
        Cob3Dotl.homMk ZInvTwo (DottedCobordism.ofCobordism C) :=
      (congrArg (freeToDotl k).map (Cob3.changeCoeff_map_freeMk C)).trans (freeToDotl_halfMk C)
    change F.map y = 0
    rcases hy with ⟨C, hC, rfl⟩ | ⟨C, rfl⟩ | ⟨E, rfl⟩
    · exact (hF C).trans (Cob3Dotl.homMk_ofCobordism_eq_zero_of_sphere _ C hC)
    · rw [Functor.map_sub, Functor.map_add, sub_eq_zero, hF, hF]
      exact Cob3Dotl.homMk_ofCobordism_addClosed_one _ C
    · have h := Cob3Dotl.homMk_ofCobordism_fourTu ZInvTwo E
      simp only [fourTuTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        one_smul, neg_smul, Functor.map_add, Functor.map_neg] at h ⊢
      rw [hF, hF, hF, hF]
      exact h
  · exact (freeToDotl_halfMk C).trans (Cob3Dotl.homMk_ofCobordism_eq_zero _ C hC)

/-- The functor to dotted cobordisms that puts no dot on a cobordism. -/
def toDotl (k : ℕ) : Cob3Half k ⥤ Cob3Dotl ZInvTwo k :=
  CategoryTheory.Quotient.lift (restrictedRel k) (freeToDotl k) fun X Y f g h => by
    rw [← sub_eq_zero, ← Functor.map_sub]
    refine AddSubgroup.closure_induction (p := fun y _ => (freeToDotl k).map y = 0) ?_ ?_ ?_ ?_ h
    · rintro y ⟨P, P', a, x, b, hx, rfl⟩
      rw [Functor.map_comp, Functor.map_comp, freeToDotl_eq_zero hx, Limits.zero_comp,
        Limits.comp_zero]
    · exact Functor.map_zero _ _ _
    · intro y z _ _ hy hz
      rw [Functor.map_add, hy, hz, add_zero]
    · intro y _ hy
      rw [Functor.map_neg, hy, neg_zero]

theorem toDotl_homMk (C : Cobordism O O') : (toDotl k).map (homMk C) =
    Cob3Dotl.homMk ZInvTwo (DottedCobordism.ofCobordism C) :=
  freeToDotl_halfMk C

/-- The functor from dotted cobordisms that replaces each dot by half a handle. -/
def ofDotl {h : ZInvTwo} (hh : 2 * h = 1) (k : ℕ) : Cob3Dotl ZInvTwo k ⥤ Cob3Half k :=
  CategoryTheory.Quotient.lift (dottedRel ZInvTwo k) (ofFreeDot h k) fun X Y f g hfg => by
    rw [← sub_eq_zero, ← Functor.map_sub]
    refine AddSubgroup.closure_induction (p := fun y _ => (ofFreeDot h k).map y = 0) ?_ ?_ ?_ ?_ hfg
    · rintro y ⟨P, P', a, x, b, hx, rfl⟩
      rw [Functor.map_comp, Functor.map_comp, ofFreeDot_eq_zero hh hx, Limits.zero_comp,
        Limits.comp_zero]
    · exact Functor.map_zero _ _ _
    · intro y z _ _ hy hz
      rw [Functor.map_add, hy, hz, add_zero]
    · intro y _ hy
      rw [Functor.map_neg, hy, neg_zero]

instance toDotl_additive (k : ℕ) : (toDotl k).Additive := by
  have : (quotient k ⋙ toDotl k).Additive := freeToDotl_additive k
  have : (quotient k).Full := inferInstanceAs (CategoryTheory.Quotient.functor _).Full
  have : (quotient k).EssSurj := inferInstanceAs (CategoryTheory.Quotient.functor _).EssSurj
  exact Functor.additive_of_full_essSurj_comp (quotient k) (toDotl k)

instance toDotl_linear (k : ℕ) : (toDotl k).Linear ZInvTwo where
  map_smul f r := by
    obtain ⟨x, rfl⟩ := (CategoryTheory.Quotient.functor (restrictedRel k)).map_surjective f
    exact Functor.map_smul (Free.lift ZInvTwo (Cob3.toDotl ZInvTwo k)) r x

instance ofDotl_additive {h : ZInvTwo} (hh : 2 * h = 1) (k : ℕ) : (ofDotl hh k).Additive := by
  have : (Cob3Dotl.quotient ZInvTwo k ⋙ ofDotl hh k).Additive := ofFreeDot_additive h k
  have : (Cob3Dotl.quotient ZInvTwo k).Full :=
    inferInstanceAs (CategoryTheory.Quotient.functor _).Full
  have : (Cob3Dotl.quotient ZInvTwo k).EssSurj :=
    inferInstanceAs (CategoryTheory.Quotient.functor _).EssSurj
  exact Functor.additive_of_full_essSurj_comp (Cob3Dotl.quotient ZInvTwo k) (ofDotl hh k)

instance ofDotl_linear {h : ZInvTwo} (hh : 2 * h = 1) (k : ℕ) :
    (ofDotl hh k).Linear ZInvTwo where
  map_smul f r := by
    obtain ⟨x, rfl⟩ := (CategoryTheory.Quotient.functor (dottedRel ZInvTwo k)).map_surjective f
    exact Functor.map_smul (Free.lift ZInvTwo (ofDot h k)) r x

/-- To prove a property of all morphisms it suffices to prove it for zero, for the cobordisms, for
sums and for multiples. -/
theorem hom_induction {P : (of O ⟶ of O') → Prop} (zero : P 0)
    (homMk : ∀ C : Cobordism O O', P (homMk C)) (add : ∀ f g, P f → P g → P (f + g))
    (smul : ∀ (r : ZInvTwo) f, P f → P (r • f)) (f : of O ⟶ of O') : P f := by
  have key : ∀ c : Cobordism O O' →₀ ZInvTwo,
      P ((quotient k).map (X := Cob3.halfOf O) (Y := Cob3.halfOf O') c) := by
    intro c
    induction c using Finsupp.induction_linear with
    | zero => exact ((quotient k).map_zero _ _).symm ▸ zero
    | add f g hf hg =>
      have h := (quotient k).map_add (X := Cob3.halfOf O) (Y := Cob3.halfOf O') (f := f) (g := g)
      exact h.symm ▸ add _ _ hf hg
    | single C r =>
      rw [← Finsupp.smul_single_one C r]
      have h := (quotient k).map_smul (X := Cob3.halfOf O) (Y := Cob3.halfOf O') r
        (Finsupp.single C 1)
      exact h.symm ▸ smul r _ (homMk C)
  obtain ⟨c, rfl⟩ := (CategoryTheory.Quotient.functor (restrictedRel k)).map_surjective
    (X := Cob3.halfOf O) (Y := Cob3.halfOf O') f
  exact key c

/-- Halves of handles in place of dots give the cobordism back. -/
theorem ofDotl_toDotl {h : ZInvTwo} (hh : 2 * h = 1) (f : of O ⟶ of O') :
    (ofDotl hh k).map ((toDotl k).map f) = f := by
  induction f using hom_induction with
  | zero => rw [Functor.map_zero, Functor.map_zero]; rfl
  | homMk C =>
    rw [toDotl_homMk]
    exact (ofFreeDot_freeMk h _).trans (dotted_ofCobordism h C)
  | add f g hf hg =>
    rw [Functor.map_add, Functor.map_add]
    exact congrArg₂ (· + ·) hf hg
  | smul r f hf =>
    rw [Functor.map_smul, Functor.map_smul]
    exact congrArg (r • ·) hf

/-- Up to a power of two, a dotted cobordism is a cobordism of the same degree. -/
theorem exists_toDotl_eq_homMk {h : ZInvTwo} (hh : 2 * h = 1) (D : DottedCobordism O O') :
    ∃ f ∈ homogeneous O O' D.deg, (toDotl k).map f = Cob3Dotl.homMk ZInvTwo D := by
  obtain ⟨m, hm⟩ := Cob3Dotl.exists_homMk_weigh ZInvTwo _ D le_rfl
  have e : h ^ m • Cob3Dotl.homMk ZInvTwo (DottedCobordism.ofCobordism (D.weigh 1)) =
      Cob3Dotl.homMk ZInvTwo D := by
    rw [hm, smul_smul, ← mul_pow, mul_comm h, hh, one_pow, one_smul]
  refine ⟨h ^ m • homMk (D.weigh 1),
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ?_, rfl⟩),
    ((toDotl k).map_smul (h ^ m) _).trans ((congrArg (h ^ m • ·) (toDotl_homMk (D.weigh 1))).trans
      e)⟩
  rw [D.deg_eq_degree]
  exact (D.weigh 1).degree_eq_sub.symm

/-- A morphism of one degree between dotted cobordisms comes from one of this degree. -/
theorem exists_toDotl_eq {h : ZInvTwo} (hh : 2 * h = 1) {d : ℤ}
    {g : Cob3Dotl.of ZInvTwo O ⟶ Cob3Dotl.of ZInvTwo O'}
    (hg : g ∈ Cob3Dotl.homogeneous ZInvTwo O O' d) :
    ∃ f ∈ homogeneous O O' d, (toDotl k).map f = g := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨D, rfl, rfl⟩ := hg
    exact exists_toDotl_eq_homMk hh D
  | zero => exact ⟨0, zero_mem _, (toDotl k).map_zero _ _⟩
  | add g g' _ _ hg hg' =>
    obtain ⟨f, hf, rfl⟩ := hg
    obtain ⟨f', hf', rfl⟩ := hg'
    exact ⟨f + f', add_mem hf hf', (toDotl k).map_add⟩
  | smul r g _ hg =>
    obtain ⟨f, hf, rfl⟩ := hg
    exact ⟨r • f, Submodule.smul_mem _ r hf, (toDotl k).map_smul r f⟩

/-- The functor keeps the degree. -/
theorem toDotl_mem {d : ℤ} {f : of O ⟶ of O'} (hf : f ∈ homogeneous O O' d) :
    (toDotl k).map f ∈ Cob3Dotl.homogeneous ZInvTwo O O' d := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨C, hC, rfl⟩ := hf
    rw [toDotl_homMk]
    exact Submodule.subset_span ⟨_, (DottedCobordism.deg_ofCobordism C).trans hC, rfl⟩
  | zero => exact ((toDotl k).map_zero _ _).symm ▸ zero_mem _
  | add f g _ _ hf hg => exact (toDotl k).map_add.symm ▸ add_mem hf hg
  | smul r f _ hf => exact ((toDotl k).map_smul r f).symm ▸ Submodule.smul_mem _ r hf

end Cob3Half

/-- The functor from the restricted category to dotted cobordisms of degree zero. -/
def Cob3Zero.toShiftedDotted (k : ℕ) : Cob3Zero k ⥤ ShiftedDotted ZInvTwo k where
  obj X := ShiftedDotted.of ZInvTwo X.smoothing X.shift
  map f := ⟨(Cob3Half.toDotl k).map f.1, Cob3Half.toDotl_mem f.2⟩
  map_id _ := WideSubcategory.hom_ext _ ((Cob3Half.toDotl k).map_id _)
  map_comp f g := WideSubcategory.hom_ext _ ((Cob3Half.toDotl k).map_comp f.1 g.1)

/-- **Where `2` is invertible, the dotted cobordisms of degree zero are the cobordisms of
Bar-Natan's restricted category.**  An equivalence from `Cob³₀/l` to `ShiftedDotted` over `ℤ[1/2]`
keeps the smoothings, their degree shifts and the cobordisms.  It covers an equivalence of the
categories without degree shifts, which takes a cobordism to itself, without dots. -/
theorem ShiftedDotted.exists_isEquivalence_restricted (k : ℕ) :
    ∃ (G : Cob3Half k ⥤ Cob3Dotl ZInvTwo k) (F : Cob3Zero k ⥤ ShiftedDotted ZInvTwo k),
      Free.embedding ZInvTwo (Cob3 k) ⋙ CategoryTheory.Quotient.functor (restrictedRel k) ⋙ G =
          Cob3.toDotl ZInvTwo k ∧
        F ⋙ ShiftedDotted.forget ZInvTwo k = Cob3Zero.forget k ⋙ G ∧
        (∀ X, (F.obj X).obj.shift = X.shift) ∧ G.Additive ∧ G.IsEquivalence ∧ F.Additive ∧
        F.IsEquivalence := by
  obtain ⟨h, hh⟩ : ∃ h : ZInvTwo, 2 * h = 1 :=
    ⟨IsLocalization.Away.invSelf (2 : ℤ), by
      simpa using IsLocalization.Away.mul_invSelf (S := ZInvTwo) (2 : ℤ)⟩
  have hinj (O O' : Smoothing k) : Function.Injective
      fun f : Cob3Half.of O ⟶ Cob3Half.of O' => (Cob3Half.toDotl k).map f :=
    Function.LeftInverse.injective (Cob3Half.ofDotl_toDotl hh)
  refine ⟨Cob3Half.toDotl k, Cob3Zero.toShiftedDotted k, ?_, rfl, fun _ => rfl, inferInstance, ?_,
    ?_, ?_⟩
  · exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ f =>
      heq_of_eq (Cob3Half.toDotl_homMk (Cob3.cob f))
  · have : (Cob3Half.toDotl k).Faithful := ⟨fun {X Y} => hinj X.as Y.as⟩
    have : (Cob3Half.toDotl k).Full := ⟨fun {X Y} g => by
      refine Cob3Dotl.hom_induction ZInvTwo (O := X.as) (O' := Y.as)
        (P := fun g => ∃ f : Cob3Half.of X.as ⟶ Cob3Half.of Y.as, (Cob3Half.toDotl k).map f = g)
        ⟨0, (Cob3Half.toDotl k).map_zero _ _⟩ (fun D => ?_) ?_ ?_ g
      · obtain ⟨f, -, hf⟩ := Cob3Half.exists_toDotl_eq_homMk hh D
        exact ⟨f, hf⟩
      · rintro _ _ ⟨f, rfl⟩ ⟨f', rfl⟩
        exact ⟨f + f', (Cob3Half.toDotl k).map_add⟩
      · rintro r _ ⟨f, rfl⟩
        exact ⟨r • f, (Cob3Half.toDotl k).map_smul r f⟩⟩
    have : (Cob3Half.toDotl k).EssSurj :=
      ⟨fun Y => ⟨Cob3Half.of (Cob3Dotl.smoothing ZInvTwo Y), ⟨Iso.refl _⟩⟩⟩
    exact { }
  · exact ⟨fun {X Y f g} => WideSubcategory.hom_ext _ (Cob3Half.toDotl k).map_add⟩
  · have : (Cob3Zero.toShiftedDotted k).Faithful :=
      ⟨fun {X Y} f g e => Subtype.ext (hinj _ _ (congrArg (fun f => f.hom) e))⟩
    have : (Cob3Zero.toShiftedDotted k).Full := ⟨fun {X Y} g => by
      obtain ⟨f, hf, e⟩ := Cob3Half.exists_toDotl_eq hh g.property
      exact ⟨⟨f, hf⟩, WideSubcategory.hom_ext _ e⟩⟩
    have : (Cob3Zero.toShiftedDotted k).EssSurj :=
      ⟨fun Y => ⟨RestrictedSmoothing.mk (Cob3Dotl.smoothing ZInvTwo Y.obj.obj) Y.obj.shift,
        ⟨Iso.refl _⟩⟩⟩
    exact { }

end BarNatan
