/-
The associated graded pieces modulo variables of a free complex over a polynomial ring.
-/
import Canon.HeegaardFloer.Holomorphic.LinkComplex
import Canon.Lemmas.FloerAnalysis.LINK.RoofPieces
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Floor

/-!
# Graded pieces of free complexes

On the free module over `F₂[U_1, …, U_n]` on bigraded generators the operators of distinct chosen
variables and the inclusions of lower levels are regular in any order, being monomial.  Modulo all
of them the level `s` in degree `e` is spanned by the monomials of bidegree exactly `(e, s)` with
no chosen variable, provided the steps of the inclusions are small.

## Main results

* `FloerAnalysis.Link.isRegularList_monomialOp`: regularity.
* `FloerAnalysis.Link.nonempty_quotientHomology_addEquiv_of_monomial`: the quotient complex.
* `FloerAnalysis.Link.exists_levelStep`: small steps exist.
-/

noncomputable section

namespace FloerAnalysis.Link

open MvPolynomial

variable {G : Type*} {n : ℕ}

/-- The chains all whose monomials satisfy `P`. -/
def monomialSpan (P : G → (Fin n →₀ ℕ) → Prop) :
    AddSubgroup (G →₀ MvPolynomial (Fin n) (ZMod 2)) where
  carrier := {c | ∀ x m, coeff m (c x) ≠ 0 → P x m}
  zero_mem' := by simp
  add_mem' {a b} ha hb x m h := by
    by_contra hP
    refine h ?_
    rw [Finsupp.add_apply, coeff_add, not_not.1 fun h1 => hP (ha x m h1),
      not_not.1 fun h1 => hP (hb x m h1), add_zero]
  neg_mem' {a} ha x m h := ha x m (by simpa using h)

open Classical in
/-- The monomials of a polynomial that satisfy `P`. -/
def polyFilter (P : (Fin n →₀ ℕ) → Prop) :
    MvPolynomial (Fin n) (ZMod 2) →+ MvPolynomial (Fin n) (ZMod 2) :=
  AddMonoidHom.mk' (fun p => ∑ m ∈ p.support.filter P, monomial m (coeff m p)) fun p q => by
    ext m
    simp only [coeff_add, coeff_sum, coeff_monomial, Finset.sum_ite_eq', Finset.mem_filter,
      mem_support_iff]
    by_cases hP : P m
    · by_cases hp : coeff m p = 0 <;> by_cases hq : coeff m q = 0 <;>
        by_cases hs : coeff m p + coeff m q = 0 <;> simp_all
    · simp [hP]

open Classical in
/-- The coefficients of the selected monomials. -/
theorem coeff_polyFilter (P : (Fin n →₀ ℕ) → Prop) (p : MvPolynomial (Fin n) (ZMod 2))
    (m : Fin n →₀ ℕ) : coeff m (polyFilter P p) = if P m then coeff m p else 0 := by
  simp only [polyFilter, AddMonoidHom.mk'_apply, coeff_sum, coeff_monomial, Finset.sum_ite_eq',
    Finset.mem_filter, mem_support_iff]
  by_cases hP : P m <;> by_cases hp : coeff m p = 0 <;> simp [hP, hp]

/-- The monomials of a chain that satisfy `P`. -/
def monomialFilter (P : G → (Fin n →₀ ℕ) → Prop) :
    (G →₀ MvPolynomial (Fin n) (ZMod 2)) →+ (G →₀ MvPolynomial (Fin n) (ZMod 2)) :=
  AddMonoidHom.mk' (fun c => Finsupp.onFinset c.support (fun x => polyFilter (P x) (c x))
      fun x hx => Finsupp.mem_support_iff.2 fun h => hx (by rw [h, map_zero]))
    fun a b => Finsupp.ext fun x => by simp [Finsupp.onFinset_apply]

open Classical in
/-- The coefficients of the selected part of a chain. -/
theorem coeff_monomialFilter (P : G → (Fin n →₀ ℕ) → Prop)
    (c : G →₀ MvPolynomial (Fin n) (ZMod 2)) (x : G) (m : Fin n →₀ ℕ) :
    coeff m (monomialFilter P c x) = if P x m then coeff m (c x) else 0 := by
  simp [monomialFilter, coeff_polyFilter]

variable {ι : Type} (M : G → ℤ) (comp : Fin n → ι) (A : G → ι → ℚ) {σ : Type} (u : σ → Fin n)
  (ε : ι → ℚ) [DecidableEq ι]

/-- The level of the monomial `U^m x` at the direction `j`. -/
def monomialLevel (x : G) (m : Fin n →₀ ℕ) (j : ι) : ℚ :=
  A x j - ∑ i ∈ Finset.univ.filter (fun i => comp i = j), (m i : ℚ)

/-- The monomial `U^m x` has degree `e` and level at most `s`. -/
def InPiece (i : ℤ × (ι → ℚ)) (x : G) (m : Fin n →₀ ℕ) : Prop :=
  M x - 2 * ∑ k, (m k : ℤ) = i.1 ∧ ∀ j, monomialLevel comp A x m j ≤ i.2 j

/-- The operator `ω` reaches the monomial `U^m x`. -/
def IsReached (i : ℤ × (ι → ℚ)) (x : G) (m : Fin n →₀ ℕ) : σ ⊕ ι → Prop
  | .inl k => 1 ≤ m (u k)
  | .inr j => monomialLevel comp A x m j ≤ i.2 j - ε j

/-- A monomial of the piece that no operator of the list reaches. -/
def IsLeft (l : List (σ ⊕ ι)) (i : ℤ × (ι → ℚ)) (x : G) (m : Fin n →₀ ℕ) : Prop :=
  InPiece M comp A i x m ∧ ∀ ω ∈ l, ¬ IsReached comp A u ε i x m ω

/-- The operators on a free module: the chosen variables and the inclusions. -/
def monomialOp : σ ⊕ ι → (G →₀ MvPolynomial (Fin n) (ZMod 2)) →+
    (G →₀ MvPolynomial (Fin n) (ZMod 2))
  | .inl k => DistribSMul.toAddMonoidHom _ (X (u k) : MvPolynomial (Fin n) (ZMod 2))
  | .inr _ => AddMonoidHom.id _

/-- The level of a monomial times a variable. -/
theorem monomialLevel_single_add (x : G) (m : Fin n →₀ ℕ) (k : Fin n) (j : ι) :
    monomialLevel comp A x (Finsupp.single k 1 + m) j =
      monomialLevel comp A x m j - if comp k = j then 1 else 0 := by
  have h : ∑ i ∈ Finset.univ.filter (fun i => comp i = j),
      (((Finsupp.single k 1 + m : Fin n →₀ ℕ) i : ℕ) : ℚ) =
      (∑ i ∈ Finset.univ.filter (fun i => comp i = j), (m i : ℚ)) +
        if comp k = j then 1 else 0 := by
    simp only [Finsupp.add_apply, Nat.cast_add, Finset.sum_add_distrib, Finsupp.single_apply,
      Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_ite_eq, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact add_comm _ _
  rw [monomialLevel, monomialLevel, h]
  ring

/-- A monomial times a variable is in a piece exactly when it is in the shifted piece. -/
theorem inPiece_single_add_iff {g : σ → ι → ℚ} (hg : ∀ k, g k = Pi.single (comp (u k)) 1)
    (i : ℤ × (ι → ℚ)) (x : G) (m : Fin n →₀ ℕ) (k : σ) :
    InPiece M comp A i x (Finsupp.single (u k) 1 + m) ↔
      InPiece M comp A (i + levelShift g ε (.inl k)) x m := by
  have hs : ∑ t, (((Finsupp.single (u k) 1 + m : Fin n →₀ ℕ) t : ℕ) : ℤ) =
      1 + ∑ t, (m t : ℤ) := by
    simp [Finsupp.single_apply, Finset.sum_add_distrib]
  refine and_congr ?_ (forall_congr' fun j => ?_)
  · rw [hs]
    simp only [levelShift, Prod.fst_add]
    omega
  · rw [monomialLevel_single_add]
    simp only [levelShift, hg, Prod.snd_add, Pi.add_apply, Pi.single_apply, eq_comm (a := j)]
    exact sub_le_iff_le_add

/-- The piece spanned by its monomials. -/
abbrev monomialPiece (i : ℤ × (ι → ℚ)) : AddSubgroup (G →₀ MvPolynomial (Fin n) (ZMod 2)) :=
  monomialSpan (InPiece M comp A i)

variable {M comp A u ε} {g : σ → ι → ℚ}

/-- The images of the operators are spanned by the monomials that they reach. -/
theorem modPart_monomialOp (hg : ∀ k, g k = Pi.single (comp (u k)) 1) (hε : ∀ j, 0 ≤ ε j) :
    ∀ (l : List (σ ⊕ ι)) (i : ℤ × (ι → ℚ)),
      modPart (levelShift g ε) (monomialPiece M comp A) (monomialOp (G := G) u) l i =
        monomialSpan fun x m =>
          InPiece M comp A i x m ∧ ∃ ω ∈ l, IsReached comp A u ε i x m ω
  | [], i => by
    refine (AddSubgroup.eq_bot_iff_forall _).2 (fun c hc => ?_) |>.symm
    ext x m
    by_contra hne
    simpa using (hc x m (by simpa using hne)).2
  | ω :: l, i => by
    classical
    rw [modPart, modPart_monomialOp hg hε l i]
    refine le_antisymm (sup_le (fun c hc x m hm => ?_) ?_) fun c hc => ?_
    · obtain ⟨h1, ω', hω', h2⟩ := hc x m hm
      exact ⟨h1, ω', List.mem_cons_of_mem _ hω', h2⟩
    · rintro _ ⟨b, hb, rfl⟩ x m hm
      rcases ω with k | j
      · change coeff m ((X (u k) : MvPolynomial (Fin n) (ZMod 2)) * b x) ≠ 0 at hm
        rw [coeff_X_mul'] at hm
        split_ifs at hm with hk
        swap
        · exact absurd rfl hm
        obtain ⟨m', rfl⟩ : ∃ m', m = Finsupp.single (u k) 1 + m' :=
          ⟨m - Finsupp.single (u k) 1, (add_tsub_cancel_of_le
            (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2
              (Finsupp.mem_support_iff.1 hk)))).symm⟩
        rw [add_tsub_cancel_left] at hm
        exact ⟨(inPiece_single_add_iff M comp A u ε hg i x m' k).2 (hb x m' hm), .inl k,
          List.mem_cons_self, by simp [IsReached]⟩
      · have h1 := hb x m hm
        have hle : ∀ j', (i + levelShift g ε (.inr j : σ ⊕ ι)).2 j' ≤ i.2 j' := fun j' => by
          by_cases hj : j' = j
          · subst hj
            simp [levelShift, hε]
          · simp [levelShift, hj]
        refine ⟨⟨by simpa [levelShift] using h1.1, fun j' => (h1.2 j').trans (hle j')⟩, .inr j,
          List.mem_cons_self, ?_⟩
        simpa [IsReached, levelShift, sub_eq_add_neg] using h1.2 j
    · -- split off the monomials that the first operator reaches
      set R := monomialFilter (fun x m => IsReached comp A u ε i x m ω) c
      refine AddSubgroup.mem_sup.2 ⟨c - R, fun x m hm => ?_, R, ?_, sub_add_cancel c R⟩
      · rw [Finsupp.sub_apply, coeff_sub, coeff_monomialFilter] at hm
        split_ifs at hm with hr
        · simp at hm
        · obtain ⟨h1, ω', hω', h2⟩ := hc x m (by simpa using hm)
          rcases List.mem_cons.1 hω' with rfl | hω''
          · exact absurd h2 hr
          · exact ⟨h1, ω', hω'', h2⟩
      · rcases ω with k | j
        · refine ⟨R.mapRange (fun p => p.divMonomial (Finsupp.single (u k) 1))
            (zero_divMonomial _), fun x m hm => ?_, ?_⟩
          · rw [Finsupp.mapRange_apply, coeff_divMonomial, coeff_monomialFilter] at hm
            split_ifs at hm with hr
            · exact (inPiece_single_add_iff M comp A u ε hg i x m k).1 (hc x _ hm).1
            · exact absurd rfl hm
          · refine Finsupp.ext fun x => MvPolynomial.ext _ _ fun m => ?_
            change coeff m ((X (u k) : MvPolynomial (Fin n) (ZMod 2)) * _) = _
            rw [Finsupp.mapRange_apply, coeff_X_mul', coeff_monomialFilter]
            by_cases hk : u k ∈ m.support
            · rw [if_pos hk, coeff_divMonomial, add_tsub_cancel_of_le
                (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2
                  (Finsupp.mem_support_iff.1 hk))), coeff_monomialFilter]
            · rw [if_neg hk, if_neg]
              simpa [IsReached, Nat.one_le_iff_ne_zero] using hk
        · refine ⟨R, fun x m hm => ?_, rfl⟩
          rw [coeff_monomialFilter] at hm
          split_ifs at hm with hr
          swap
          · exact absurd rfl hm
          obtain ⟨h1, -⟩ := hc x m hm
          refine ⟨by simpa [levelShift] using h1.1, fun j' => ?_⟩
          by_cases hj : j' = j
          · subst hj
            simpa [IsReached, levelShift, sub_eq_add_neg] using hr
          · simpa [levelShift, hj] using h1.2 j'

/-- **The operators are regular** in any order without repetition. -/
theorem isRegularList_monomialOp (hg : ∀ k, g k = Pi.single (comp (u k)) 1)
    (hε : ∀ j, 0 ≤ ε j) (hu : Function.Injective u) :
    ∀ l : List (σ ⊕ ι), l.Nodup →
      IsRegularList (levelShift g ε) (monomialPiece M comp A) (monomialOp (G := G) u) l
  | [], _ => trivial
  | ω :: l, hl => by
    rw [List.nodup_cons] at hl
    refine ⟨isRegularList_monomialOp hg hε hu l hl.2, fun i c hc hop => ?_⟩
    rw [modPart_monomialOp hg hε] at hop ⊢
    intro x m hm
    refine ⟨hc x m hm, ?_⟩
    rcases ω with k | j
    · obtain ⟨-, ω', hω', h⟩ := hop x (Finsupp.single (u k) 1 + m) (by
        change coeff _ ((X (u k) : MvPolynomial (Fin n) (ZMod 2)) * c x) ≠ 0
        rwa [coeff_X_mul])
      refine ⟨ω', hω', ?_⟩
      rcases ω' with k' | j'
      · have hne : u k ≠ u k' := fun e => hl.1 (hu e ▸ hω')
        simpa [IsReached, Finsupp.single_apply, hne] using h
      · simp only [IsReached, monomialLevel_single_add] at h ⊢
        simp only [levelShift, hg, Prod.snd_add, Pi.add_apply, Pi.single_apply,
          eq_comm (a := j')]
        linarith
    · obtain ⟨-, ω', hω', h⟩ := hop x m hm
      refine ⟨ω', hω', ?_⟩
      rcases ω' with k' | j'
      · exact h
      · have hne : j' ≠ j := fun e => hl.1 (e ▸ hω')
        simpa [IsReached, levelShift, hne] using h

/-- **The quotient complex.**  If, at the level `s`, `ρ` carries the monomials left by the
operators isomorphically onto the subgroups `T` and the left part of the differential onto `dW`,
then the homology modulo the operators is that of `dW` on the `T`. -/
theorem nonempty_quotientHomology_addEquiv_of_monomial {W : Type*} [AddCommGroup W]
    {d : (G →₀ MvPolynomial (Fin n) (ZMod 2)) →+ (G →₀ MvPolynomial (Fin n) (ZMod 2))}
    {dW : W →+ W} (hg : ∀ k, g k = Pi.single (comp (u k)) 1) (hε : ∀ j, 0 ≤ ε j)
    (hX : IsOperatorComplex (degreeShift ι) (levelShift g ε) (monomialPiece M comp A) d
      (monomialOp u)) (l : List (σ ⊕ ι))
    (ρ : (G →₀ MvPolynomial (Fin n) (ZMod 2)) →+ W) (T : ℤ × (ι → ℚ) → AddSubgroup W)
    (s : ι → ℚ)
    (hT : ∀ i : ℤ × (ι → ℚ), i.2 = s → (monomialSpan (IsLeft M comp A u ε l i)).map ρ = T i)
    (hρ : ∀ i : ℤ × (ι → ℚ), i.2 = s →
      ∀ c ∈ monomialSpan (IsLeft M comp A u ε l i), ρ c = 0 → c = 0)
    (hsingle : ∀ i x m, i.2 = s → IsLeft M comp A u ε l (i + degreeShift ι) x m →
      ρ (monomialFilter (IsLeft M comp A u ε l i) (d (Finsupp.single x (monomial m 1)))) =
        dW (ρ (Finsupp.single x (monomial m 1)))) (e : ℤ) :
    Nonempty (quotientHomology (degreeShift ι) (monomialPiece M comp A)
        (modPart (levelShift g ε) (monomialPiece M comp A) (monomialOp (G := G) u) l) d (e, s) ≃+
      (↥(T (e, s) ⊓ dW.ker) ⧸
        ((T ((e, s) + degreeShift ι)).map dW).addSubgroupOf (T (e, s) ⊓ dW.ker))) := by
  classical
  have hkeep : ∀ i c, monomialFilter (IsLeft M comp A u ε l i) c ∈
      monomialSpan (IsLeft M comp A u ε l i) := fun i c x m hm => by
    rw [coeff_monomialFilter] at hm
    by_contra h
    exact hm (if_neg h)
  have hzero : ∀ i c, c ∈ monomialPiece M comp A i →
      (monomialFilter (IsLeft M comp A u ε l i) c = 0 ↔
        c ∈ modPart (levelShift g ε) (monomialPiece M comp A) (monomialOp (G := G) u) l i) :=
      fun i c hc => by
    rw [modPart_monomialOp hg hε]
    constructor
    · intro h x m hm
      refine ⟨hc x m hm, ?_⟩
      by_contra hne
      have := congrArg (fun c => coeff m (c x)) h
      simp only [coeff_monomialFilter, Finsupp.coe_zero, Pi.zero_apply, coeff_zero] at this
      rw [if_pos ⟨hc x m hm, fun ω hω hr => hne ⟨ω, hω, hr⟩⟩] at this
      exact hm this
    · intro h
      ext x m
      rw [coeff_monomialFilter, Finsupp.coe_zero, Pi.zero_apply, coeff_zero]
      split_ifs with hl
      · by_contra hne
        obtain ⟨-, ω, hω, hr⟩ := h x m hne
        exact hl.2 ω hω hr
      · rfl
  refine nonempty_quotientHomology_addEquiv_of_projection
    (fun i => ρ.comp (monomialFilter (IsLeft M comp A u ε l i))) T (fun i => i.2 = s)
    (fun i => by simp) (fun i hi => ?_)
    (fun i c hi hc => ⟨fun h => (hzero i c hc).1 (hρ i hi _ (hkeep i c) h), fun h => ?_⟩)
    (fun i => ?_) (fun i c hc => hX.d_mem i c hc) (fun i c hi hc => ?_) rfl
  · rw [← AddSubgroup.map_map, ← hT i hi]
    congr 1
    refine le_antisymm (AddSubgroup.map_le_iff_le_comap.2 fun c _ => hkeep i c) fun c hc => ?_
    refine ⟨c, fun x m hm => (hc x m hm).1, ?_⟩
    ext x m
    rw [coeff_monomialFilter]
    split_ifs with h
    · rfl
    · by_contra hne
      exact h (hc x m (Ne.symm hne))
  · change ρ (monomialFilter _ c) = 0
    rw [(hzero i c hc).2 h, map_zero]
  · rw [modPart_monomialOp hg hε]
    exact fun c hc x m hm => (hc x m hm).1
  · set F := monomialFilter (IsLeft M comp A u ε l (i + degreeShift ι)) with hF
    change ρ (monomialFilter (IsLeft M comp A u ε l i) (d c)) = dW (ρ (F c))
    have hFc : F c ∈ monomialPiece M comp A (i + degreeShift ι) := fun x m hm =>
      (hkeep _ c x m hm).1
    have hrest : monomialFilter (IsLeft M comp A u ε l i) (d (c - F c)) = 0 := by
      refine (hzero i _ (hX.d_mem i _ (sub_mem hc hFc))).2 (hX.d_mem_modPart l i _ ?_)
      refine (hzero _ _ (sub_mem hc hFc)).1 ?_
      ext x m
      rw [coeff_monomialFilter, Finsupp.sub_apply, coeff_sub, hF, coeff_monomialFilter]
      split_ifs <;> simp
    rw [map_sub, map_sub, sub_eq_zero] at hrest
    rw [hrest]
    have hkey : ∀ b ∈ monomialSpan (IsLeft M comp A u ε l (i + degreeShift ι)),
        ρ (monomialFilter (IsLeft M comp A u ε l i) (d b)) = dW (ρ b) := by
      intro b hb
      have hsum : b = ∑ x ∈ b.support, ∑ m ∈ (b x).support,
          Finsupp.single x (monomial m (1 : ZMod 2)) := by
        conv_lhs => rw [← Finsupp.sum_single b]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finsupp.singleAddHom_apply]
        conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff (b x), map_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        have : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
        rw [this _ (mem_support_iff.1 hm)]
        rfl
      rw [hsum]
      simp only [map_sum]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun m hm =>
        hsingle i x m hi (hb x m (mem_support_iff.1 hm))
    exact hkey _ (hkeep _ c)

/-- With small steps the monomials left by all operators are those of the exact bidegree without
chosen variables. -/
theorem isLeft_iff {l : List (σ ⊕ ι)} (hl : ∀ ω, ω ∈ l) (hε : ∀ j, 0 < ε j) {i : ℤ × (ι → ℚ)}
    (hwin : ∀ (x : G) j (z : ℤ), A x j + z ≤ i.2 j → i.2 j - ε j < A x j + z →
      A x j + z = i.2 j) (x : G) (m : Fin n →₀ ℕ) :
    IsLeft M comp A u ε l i x m ↔
      (∀ k, m (u k) = 0) ∧ M x - 2 * ∑ t, (m t : ℤ) = i.1 ∧
        monomialLevel comp A x m = i.2 := by
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun k => ?_, h1, funext fun j => ?_⟩
    · simpa [IsReached] using h3 (.inl k) (hl _)
    · have h4 : ¬ monomialLevel comp A x m j ≤ i.2 j - ε j := h3 (.inr j) (hl _)
      have h5 : monomialLevel comp A x m j =
          A x j + ((-∑ t ∈ Finset.univ.filter (fun t => comp t = j), (m t : ℤ) : ℤ) : ℚ) := by
        simp [monomialLevel, sub_eq_add_neg]
      rw [h5] at h4 ⊢
      exact hwin x j _ (h5 ▸ h2 j) (not_le.1 h4)
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h2, fun j => (congrFun h3 j).le⟩, fun ω _ => ?_⟩
    rcases ω with k | j
    · simp [IsReached, h1]
    · simp only [IsReached, congrFun h3 j, not_le]
      exact sub_lt_self _ (hε j)

omit [DecidableEq ι] in
/-- Steps smaller than all positive distances from `s` to the translates by integers of finitely
many levels. -/
theorem exists_levelStep {G : Type*} [Finite G] (A : G → ι → ℚ) (s : ι → ℚ) :
    ∃ ε : ι → ℚ, (∀ j, 0 < ε j) ∧
      ∀ (x : G) j (z : ℤ), A x j + z ≤ s j → s j - ε j < A x j + z → A x j + z = s j := by
  classical
  have := Fintype.ofFinite G
  let S : ι → Finset ℚ := fun j =>
    insert 1 ((Finset.univ.image fun x => Int.fract (s j - A x j)).filter fun r => 0 < r)
  refine ⟨fun j => (S j).min' ⟨1, Finset.mem_insert_self _ _⟩, fun j => ?_,
    fun x j z h1 h2 => ?_⟩
  · refine (Finset.lt_min'_iff _ _).2 fun r hr => ?_
    rcases Finset.mem_insert.1 hr with rfl | h
    exacts [one_pos, (Finset.mem_filter.1 h).2]
  · by_contra hne
    have hr : 0 < s j - A x j - z := by
      rcases h1.lt_or_eq with h | h
      exacts [by linarith, absurd h hne]
    have hle := Finset.min'_le (S j) 1 (Finset.mem_insert_self _ _)
    have hfr : Int.fract (s j - A x j) = s j - A x j - z :=
      Int.fract_eq_iff.2 ⟨hr.le, by linarith, z, by ring⟩
    have hmem : s j - A x j - z ∈ S j := Finset.mem_insert_of_mem <| Finset.mem_filter.2
      ⟨Finset.mem_image.2 ⟨x, Finset.mem_univ _, hfr⟩, hr⟩
    have := Finset.min'_le (S j) _ hmem
    linarith

end FloerAnalysis.Link
