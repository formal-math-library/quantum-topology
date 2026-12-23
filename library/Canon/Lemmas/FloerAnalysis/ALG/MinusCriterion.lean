/-
A chain map over `F₂[U]` that is a graded isomorphism at `U = 0` is a filtered equivalence.
-/
import Canon.Lemmas.FloerAnalysis.ALG.MinusEquivalence
import Canon.Lemmas.FloerAnalysis.HS.GradedCone
import Canon.Lemmas.FloerAnalysis.MINUS.FilteredLaws

/-!
# Graded isomorphism at zero variables gives filtered equivalence

Let `f` be a chain map between complexes of free modules on finitely many generators over
`F₂[U_1, …, U_l]` that keeps degrees and levels.  Setting the variables to zero and keeping the
entries between generators of one level gives a map over `F₂`.  If that map is bijective on
homology, then `f` is a filtered chain homotopy equivalence: its cone has a contraction over the
associated graded, whose extension is corrected by a geometric series.  The series is finite,
since every step raises the exponent or lowers the level, and the degree bounds the exponent.

## Main results

* `FloerAnalysis.MinusCriterion.exists_contraction`: the contraction of a complex whose
  associated graded at zero variables is exact.
* `FloerAnalysis.FilteredHomotopyEquivalent.of_sameLevel_bijective`: the criterion.
-/

noncomputable section

open HeegaardFloer

namespace FloerAnalysis.MinusCriterion

variable {l : ℕ} {ι : Type*} [DecidableEq ι] {comp : Fin l → ι} {G : Type*} {M : G → ℤ}
  {A : G → ι → ℚ}

/-- The extension to the free module over the polynomial ring of a map over the constants. -/
def extend (k : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)) :
    (G →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
      (G →₀ MvPolynomial (Fin l) (ZMod 2)) :=
  Finsupp.linearCombination _ fun x =>
    Finsupp.mapRange MvPolynomial.C (map_zero _) (k (Finsupp.single x 1))

/-- The entries of the extension are constants. -/
theorem extend_single_apply (k : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)) (x y : G) :
    extend (l := l) k (Finsupp.single x 1) y = MvPolynomial.C (k (Finsupp.single x 1) y) := by
  simp [extend]

/-- A monomial in an entry of the extension has exponent zero and comes from an entry that is not
zero. -/
theorem of_mem_support_extend {k : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)} {x y : G}
    {m : Fin l →₀ ℕ} (hm : m ∈ (extend k (Finsupp.single x 1) y).support) :
    m = 0 ∧ k (Finsupp.single x 1) y ≠ 0 := by
  classical
  rw [MvPolynomial.mem_support_iff, extend_single_apply, MvPolynomial.coeff_C] at hm
  split_ifs at hm with h0
  · exact ⟨h0.symm, hm⟩
  · exact absurd rfl hm

/-- The constant part of the extension is the map. -/
theorem constantPart_extend (k : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)) :
    constantPart (extend (l := l) k) = k := by
  refine Counts.ext_entries fun x y => ?_
  rw [constantPart_single, constantTerms, Finsupp.mapRange.addMonoidHom_apply,
    Finsupp.mapRange_apply, extend_single_apply]
  exact MvPolynomial.constantCoeff_C _ _

variable [Fintype G]
  {F : (G →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
    (G →₀ MvPolynomial (Fin l) (ZMod 2))}

/-- A map moves every Maslov piece by `a` when its monomials at the generators do. -/
theorem map_mem_maslovPiece {a : ℤ}
    (h : ∀ x y, ∀ m ∈ (F (Finsupp.single x 1) y).support,
      M y - 2 * ∑ i, (m i : ℤ) = M x + a)
    {e : ℤ} {c : G →₀ MvPolynomial (Fin l) (ZMod 2)} (hc : c ∈ maslovPiece M e) :
    F c ∈ maslovPiece M (e + a) := by
  rw [MinusLaws.mem_maslovPiece_iff] at hc ⊢
  intro y m hm
  obtain ⟨x, m₁, h₁, m₂, h₂, rfl⟩ := MinusLaws.exists_of_mem_support_map F hm
  simp only [Finsupp.add_apply, Nat.cast_add, Finset.sum_add_distrib]
  linarith [h x y m₂ h₂, hc x m₁ h₁]

/-- A map keeps every Alexander level when its monomials at the generators do. -/
theorem map_mem_alexanderLevel
    (h : ∀ x y, ∀ m ∈ (F (Finsupp.single x 1) y).support, ∀ j,
      A y j - ∑ i ∈ Finset.univ.filter (fun i => comp i = j), (m i : ℚ) ≤ A x j)
    {s : ι → ℚ} {c : G →₀ MvPolynomial (Fin l) (ZMod 2)} (hc : c ∈ alexanderLevel comp A s) :
    F c ∈ alexanderLevel comp A s := by
  rw [MinusLaws.mem_alexanderLevel_iff] at hc ⊢
  intro y m hm j
  obtain ⟨x, m₁, h₁, m₂, h₂, rfl⟩ := MinusLaws.exists_of_mem_support_map F hm
  simp only [Finsupp.add_apply, Nat.cast_add, Finset.sum_add_distrib]
  linarith [h x y m₂ h₂ j, hc x m₁ h₁ j]

/-- The position of the monomial `U^m y`: its exponent first, then the generators above `y`. -/
def rank (A : G → ι → ℚ) (y : G) (m : Fin l →₀ ℕ) : ℕ :=
  (∑ i, m i) * (Fintype.card G + 1) + Set.ncard {z | A y < A z}

omit [DecidableEq ι] in
/-- Powers of a map whose steps raise the exponent or lower the level raise the position. -/
theorem le_rank_of_mem_support_pow
    {N : Module.End (MvPolynomial (Fin l) (ZMod 2)) (G →₀ MvPolynomial (Fin l) (ZMod 2))}
    (h : ∀ x y, ∀ m ∈ (N (Finsupp.single x 1) y).support, m ≠ 0 ∨ A y < A x) :
    ∀ (n : ℕ) (x y : G), ∀ m ∈ ((N ^ n) (Finsupp.single x 1) y).support, n ≤ rank A y m := by
  classical
  intro n
  induction n with
  | zero => exact fun x y m _ => Nat.zero_le _
  | succ n ih =>
    intro x y m hm
    rw [pow_succ', Module.End.mul_apply] at hm
    obtain ⟨y₀, m₁, h₁, m₂, h₂, rfl⟩ := MinusLaws.exists_of_mem_support_map N hm
    have h0 := ih x y₀ m₁ h₁
    simp only [rank] at h0 ⊢
    have hsum : ∑ i, (m₁ + m₂) i = ∑ i, m₁ i + ∑ i, m₂ i := by
      simp [Finset.sum_add_distrib]
    rw [hsum, add_mul]
    by_cases hm₂ : m₂ = 0
    · subst hm₂
      have hlt : A y < A y₀ := (h y₀ y 0 h₂).resolve_left (by simp)
      have hss : {z | A y₀ < A z} ⊂ {z | A y < A z} :=
        ⟨fun z hz => hlt.trans hz, fun hsub => lt_irrefl (A y₀) (hsub hlt)⟩
      have := Set.ncard_lt_ncard hss
      simp only [Finsupp.coe_zero, Pi.zero_apply, Finset.sum_const_zero, zero_mul, add_zero]
      omega
    · have hpos : 1 ≤ ∑ i, m₂ i := by
        obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hm₂
        have := Finset.single_le_sum (f := fun i => m₂ i) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
        simp only [Finsupp.coe_zero, Pi.zero_apply] at hi
        omega
      have hle := Nat.mul_le_mul_right (Fintype.card G + 1) hpos
      have hcard : Set.ncard {z | A y₀ < A z} ≤ Fintype.card G := by
        rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ]
        exact Set.ncard_le_ncard (Set.subset_univ _)
      omega

/-- **Contraction.**  A complex of free modules over the polynomial ring whose associated graded
at zero variables is exact has a linear contraction that raises the degree by one and keeps every
level. -/
theorem exists_contraction
    (D : (G →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
      (G →₀ MvPolynomial (Fin l) (ZMod 2)))
    (hdeg : ∀ e, ∀ c ∈ maslovPiece M e, D c ∈ maslovPiece M (e - 1))
    (hlev : ∀ s, ∀ c ∈ alexanderLevel comp A s, D c ∈ alexanderLevel comp A s)
    (hsq : D ∘ₗ D = 0)
    (hex : LinearMap.ker (HS.sameLevel A A (constantPart D)) ≤
      LinearMap.range (HS.sameLevel A A (constantPart D))) :
    ∃ K : (G →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
        (G →₀ MvPolynomial (Fin l) (ZMod 2)),
      D ∘ₗ K + K ∘ₗ D = LinearMap.id ∧
      (∀ e, ∀ c ∈ maslovPiece M e, K c ∈ maslovPiece M (e + 1)) ∧
      ∀ s, ∀ c ∈ alexanderLevel comp A s, K c ∈ alexanderLevel comp A s := by
  classical
  set d := constantPart D
  have hdlev : ∀ x, ∀ y ∈ (d (Finsupp.single x 1)).support, A y ≤ A x := fun x y hy =>
    level_le_of_mem_support_constantPart hlev hy
  have hddeg : ∀ x, ∀ y ∈ (d (Finsupp.single x 1)).support, M y = M x + -1 := fun x y hy =>
    maslov_eq_of_mem_support_constantPart
      (fun e c hc => by simpa [sub_eq_add_neg] using hdeg e c hc) hy
  have hd0 : d ∘ₗ d = 0 := by
    rw [← constantPart_comp, hsq]
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    simp [constantPart_single]
  set S := HS.sameLevel A A d with hS
  have hSsq : S ∘ₗ S = 0 := by
    rw [hS, ← HS.sameLevel_comp hdlev hdlev, hd0]
    exact HS.projEntries_eq_self fun x y h => absurd rfl h
  obtain ⟨k, hk⟩ := HS.exists_contraction S hSsq hex
  set P := HS.projEntries (fun x y => M y = M x + 1 ∧ A y = A x) k with hP
  have hSentry : ∀ x y, S (Finsupp.single x 1) y ≠ 0 → M y = M x + -1 ∧ A y = A x :=
    fun x y h => by
      obtain ⟨h1, h2⟩ := HS.of_projEntries_ne_zero h
      exact ⟨hddeg x y (Finsupp.mem_support_iff.2 h2), h1⟩
  have hSP : S ∘ₗ P + P ∘ₗ S = LinearMap.id := by
    have h1 : HS.projEntries (fun x z => M z = M x ∧ A z = A x) (S ∘ₗ k) = S ∘ₗ P :=
      HS.projEntries_comp_right (fun y z h x => by
        obtain ⟨e1, e2⟩ := hSentry y z h
        rw [e2]; exact and_congr (by omega) Iff.rfl) k
    have h2 : HS.projEntries (fun x z => M z = M x ∧ A z = A x) (k ∘ₗ S) = P ∘ₗ S :=
      HS.projEntries_comp_left (fun x y h z => by
        obtain ⟨e1, e2⟩ := hSentry x y h
        rw [e2]; exact and_congr (by omega) Iff.rfl) k
    rw [← h1, ← h2, ← HS.projEntries_add, hk]
    refine HS.projEntries_eq_self fun x y h => ?_
    rw [LinearMap.id_apply] at h
    obtain rfl : y = x := by_contra fun hne => h (Finsupp.single_eq_of_ne hne)
    exact ⟨rfl, rfl⟩
  have hPentry : ∀ x y, P (Finsupp.single x 1) y ≠ 0 → M y = M x + 1 ∧ A y = A x :=
    fun x y h => (HS.of_projEntries_ne_zero h).1
  have hPlev : ∀ x, ∀ y ∈ (P (Finsupp.single x 1)).support, A y ≤ A x := fun x y hy =>
    (hPentry x y (Finsupp.mem_support_iff.1 hy)).2.le
  set P' := extend (l := l) P
  have hP'deg : ∀ e, ∀ c ∈ maslovPiece M e, P' c ∈ maslovPiece M (e + 1) := fun e c hc =>
    map_mem_maslovPiece (fun x y m hm => by
      obtain ⟨rfl, h⟩ := of_mem_support_extend hm
      simpa using (hPentry x y h).1) hc
  have hP'lev : ∀ s, ∀ c ∈ alexanderLevel comp A s, P' c ∈ alexanderLevel comp A s :=
    fun s c hc => map_mem_alexanderLevel (fun x y m hm j => by
      obtain ⟨rfl, h⟩ := of_mem_support_extend hm
      simp [(hPentry x y h).2]) hc
  set N : Module.End (MvPolynomial (Fin l) (ZMod 2)) (G →₀ MvPolynomial (Fin l) (ZMod 2)) :=
    LinearMap.id - (D ∘ₗ P' + P' ∘ₗ D) with hN
  have hNdeg : ∀ e, ∀ c ∈ maslovPiece M e, N c ∈ maslovPiece M e := fun e c hc => by
    refine sub_mem hc (add_mem ?_ ?_)
    · simpa using hdeg _ _ (hP'deg e c hc)
    · simpa using hP'deg _ _ (hdeg e c hc)
  have hNlev : ∀ s, ∀ c ∈ alexanderLevel comp A s, N c ∈ alexanderLevel comp A s :=
    fun s c hc => sub_mem hc
      (add_mem (hlev _ _ (hP'lev s c hc)) (hP'lev _ _ (hlev s c hc)))
  have hN0 : HS.sameLevel A A (constantPart N) = 0 := by
    rw [hN, constantPart_sub, constantPart_id, constantPart_add, constantPart_comp,
      constantPart_comp, constantPart_extend, HS.sameLevel, HS.projEntries_sub,
      HS.projEntries_add]
    show HS.sameLevel A A LinearMap.id - (HS.sameLevel A A (d ∘ₗ P) + HS.sameLevel A A (P ∘ₗ d))
      = 0
    rw [HS.sameLevel_id, HS.sameLevel_comp hPlev hdlev, HS.sameLevel_comp hdlev hPlev,
      show HS.sameLevel A A P = P from HS.projEntries_eq_self fun x y h => (hPentry x y h).2,
      ← hS, hSP]
    exact sub_self (LinearMap.id : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2))
  have hstep : ∀ x y, ∀ m ∈ (N (Finsupp.single x 1) y).support, m ≠ 0 ∨ A y < A x := by
    intro x y m hm
    by_cases h0 : m = 0
    · subst h0
      refine Or.inr (lt_of_le_of_ne ?_ fun hA => ?_)
      · intro j
        simpa using MinusLaws.mem_alexanderLevel_iff.1
          (hNlev _ _ (single_mem_alexanderLevel (comp := comp) x)) y 0 hm j
      · have h := DFunLike.congr_fun (LinearMap.congr_fun hN0 (Finsupp.single x 1)) y
        rw [HS.projEntries_apply, if_pos hA, constantPart_single] at h
        exact MvPolynomial.mem_support_iff.1 hm h
    · exact Or.inl h0
  have hpow : ∀ n : ℕ, (∀ e, ∀ c ∈ maslovPiece M e, (N ^ n) c ∈ maslovPiece M e) ∧
      ∀ s, ∀ c ∈ alexanderLevel comp A s, (N ^ n) c ∈ alexanderLevel comp A s := by
    intro n
    induction n with
    | zero => exact ⟨fun e c hc => hc, fun s c hc => hc⟩
    | succ n ih =>
      rw [pow_succ']
      exact ⟨fun e c hc => hNdeg e ((N ^ n) c) (ih.1 e c hc),
        fun s c hc => hNlev s ((N ^ n) c) (ih.2 s c hc)⟩
  set B := Finset.univ.sup fun p : G × G => (M p.2 - M p.1).toNat
  obtain ⟨n, hn⟩ : ∃ n, n = B * (Fintype.card G + 1) + Fintype.card G + 1 := ⟨_, rfl⟩
  have hNn : N ^ n = 0 := by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y => ?_)
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply,
      Finsupp.zero_apply]
    by_contra hne
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.2 hne
    have h1 := le_rank_of_mem_support_pow hstep n x y m hm
    have h2 := MinusLaws.mem_maslovPiece_iff.1
      ((hpow n).1 _ _ (single_mem_maslovPiece x)) y m hm
    rw [← Nat.cast_sum] at h2
    have h3 : ∑ i, m i ≤ B := le_trans (by simp only; omega)
      (Finset.le_sup (f := fun p : G × G => (M p.2 - M p.1).toNat) (Finset.mem_univ (x, y)))
    have h4 : Set.ncard {z | A y < A z} ≤ Fintype.card G := by
      rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ]
      exact Set.ncard_le_ncard (Set.subset_univ _)
    have h5 := Nat.mul_le_mul_right (Fintype.card G + 1) h3
    simp only [rank] at h1
    omega
  refine ⟨P' * ∑ i ∈ Finset.range n, N ^ i,
    HS.contraction_mul_geomSum (A := Module.End (MvPolynomial (Fin l) (ZMod 2))
      (G →₀ MvPolynomial (Fin l) (ZMod 2))) D P' hsq n hNn, fun e c hc => ?_, fun s c hc => ?_⟩
  · rw [Module.End.mul_apply, LinearMap.sum_apply]
    exact hP'deg _ _ (sum_mem fun i _ => (hpow i).1 e c hc)
  · rw [Module.End.mul_apply, LinearMap.sum_apply]
    exact hP'lev _ _ (sum_mem fun i _ => (hpow i).2 s c hc)

end FloerAnalysis.MinusCriterion

namespace FloerAnalysis

section

variable {l : ℕ} {ι : Type*} [DecidableEq ι] {comp : Fin l → ι} {G G' : Type*}
  {M : G → ℤ} {A : G → ι → ℚ} {M' : G' → ℤ} {A' : G' → ι → ℚ}

/-- The associated graded at zero variables of a filtered chain map is a chain map. -/
theorem sameLevel_constantPart_comm
    {δ : (G →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
      (G →₀ MvPolynomial (Fin l) (ZMod 2))}
    {δ' : (G' →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
      (G' →₀ MvPolynomial (Fin l) (ZMod 2))}
    {f : (G →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
      (G' →₀ MvPolynomial (Fin l) (ZMod 2))}
    (hd : ∀ s, ∀ c ∈ alexanderLevel comp A s, δ c ∈ alexanderLevel comp A s)
    (hd' : ∀ s, ∀ c ∈ alexanderLevel comp A' s, δ' c ∈ alexanderLevel comp A' s)
    (hA : ∀ s, ∀ c ∈ alexanderLevel comp A s, f c ∈ alexanderLevel comp A' s)
    (hf : f ∘ₗ δ = δ' ∘ₗ f) :
    HS.sameLevel A A' (constantPart f) ∘ₗ HS.sameLevel A A (constantPart δ) =
      HS.sameLevel A' A' (constantPart δ') ∘ₗ HS.sameLevel A A' (constantPart f) := by
  rw [← HS.sameLevel_comp (fun x y hy => level_le_of_mem_support_constantPart hd hy)
      (fun x y hy => level_le_of_mem_support_constantPart hA hy),
    ← HS.sameLevel_comp (fun x y hy => level_le_of_mem_support_constantPart hA hy)
      (fun x y hy => level_le_of_mem_support_constantPart hd' hy),
    ← constantPart_comp, hf, constantPart_comp]

/-- **The criterion.**  A chain map over `F₂[U_1, …, U_l]` between complexes of free modules on
finitely many generators that keeps degrees and levels is a filtered chain homotopy equivalence
as soon as, with the variables set to zero, it is bijective on the homology of the associated
graded complexes. -/
theorem FilteredHomotopyEquivalent.of_sameLevel_bijective [Fintype G] [Fintype G']
    {g : Fin l → ι → ℚ}
    {δ : (G →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
      (G →₀ MvPolynomial (Fin l) (ZMod 2))}
    {δ' : (G' →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
      (G' →₀ MvPolynomial (Fin l) (ZMod 2))}
    (h : Grid.IsFilteredComplex g (maslovPiece M) (alexanderLevel comp A) δ)
    (h' : Grid.IsFilteredComplex g (maslovPiece M') (alexanderLevel comp A') δ')
    (f : (G →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
      (G' →₀ MvPolynomial (Fin l) (ZMod 2)))
    (hM : ∀ e, ∀ c ∈ maslovPiece M e, f c ∈ maslovPiece M' e)
    (hA : ∀ s, ∀ c ∈ alexanderLevel comp A s, f c ∈ alexanderLevel comp A' s)
    (hf : f ∘ₗ δ = δ' ∘ₗ f)
    (hbij : Function.Bijective (homologyMap (HS.sameLevel A A' (FloerAnalysis.constantPart f))
      (sameLevel_constantPart_comm h.d_mem_level h'.d_mem_level hA hf))) :
    FilteredHomotopyEquivalent g (maslovPiece M) (alexanderLevel comp A) δ
      (maslovPiece M') (alexanderLevel comp A') δ' := by
  classical
  let pl : (G ⊕ G' →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
      (G →₀ MvPolynomial (Fin l) (ZMod 2)) :=
    LinearMap.fst _ _ _ ∘ₗ (Finsupp.sumFinsuppLEquivProdFinsupp _).toLinearMap
  let pr : (G ⊕ G' →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
      (G' →₀ MvPolynomial (Fin l) (ZMod 2)) :=
    LinearMap.snd _ _ _ ∘ₗ (Finsupp.sumFinsuppLEquivProdFinsupp _).toLinearMap
  let il : (G →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
      (G ⊕ G' →₀ MvPolynomial (Fin l) (ZMod 2)) := Finsupp.lmapDomain _ _ Sum.inl
  let ir : (G' →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
      (G ⊕ G' →₀ MvPolynomial (Fin l) (ZMod 2)) := Finsupp.lmapDomain _ _ Sum.inr
  have pl_il : ∀ v, pl (il v) = v := fun v =>
    Finsupp.ext fun y => Finsupp.mapDomain_apply Sum.inl_injective v y
  have pr_il : ∀ v, pr (il v) = 0 := fun v =>
    Finsupp.ext fun y => Finsupp.mapDomain_of_notMem_range _ _ (by simp)
  have pl_ir : ∀ v, pl (ir v) = 0 := fun v =>
    Finsupp.ext fun y => Finsupp.mapDomain_of_notMem_range _ _ (by simp)
  have pr_ir : ∀ v, pr (ir v) = v := fun v =>
    Finsupp.ext fun y => Finsupp.mapDomain_apply Sum.inr_injective v y
  have ext2 : ∀ {v w : G ⊕ G' →₀ MvPolynomial (Fin l) (ZMod 2)},
      pl v = pl w → pr v = pr w → v = w := fun h₁ h₂ =>
    (Finsupp.sumFinsuppLEquivProdFinsupp (MvPolynomial (Fin l) (ZMod 2))).injective
      (Prod.ext h₁ h₂)
  let D := il ∘ₗ δ ∘ₗ pl + ir ∘ₗ (f ∘ₗ pl + δ' ∘ₗ pr)
  have pl_D : ∀ v, pl (D v) = δ (pl v) := fun v => by
    simp only [D, LinearMap.add_apply, LinearMap.comp_apply, map_add, pl_il, pl_ir, add_zero]
  have pr_D : ∀ v, pr (D v) = f (pl v) + δ' (pr v) := fun v => by
    simp only [D, LinearMap.add_apply, LinearMap.comp_apply, map_add, pr_il, pr_ir, zero_add]
  let MC : G ⊕ G' → ℤ := Sum.elim (fun x => M x + 1) M'
  let AC : G ⊕ G' → ι → ℚ := Sum.elim A A'
  have memM : ∀ e v, v ∈ maslovPiece (l := l) MC e ↔
      pl v ∈ maslovPiece M (e - 1) ∧ pr v ∈ maslovPiece M' e := fun e v => by
    simp only [MinusLaws.mem_maslovPiece_iff, Sum.forall]
    refine and_congr (forall_congr' fun x => forall₂_congr fun m _ => ?_) Iff.rfl
    simp only [MC, Sum.elim_inl]
    omega
  have memA : ∀ s v, v ∈ alexanderLevel comp AC s ↔
      pl v ∈ alexanderLevel comp A s ∧ pr v ∈ alexanderLevel comp A' s := fun s v => by
    simp only [MinusLaws.mem_alexanderLevel_iff, Sum.forall]
    rfl
  have two : ∀ {a b : G' →₀ MvPolynomial (Fin l) (ZMod 2)}, a + b = 0 ↔ a = b :=
    HS.add_eq_zero_iff_eq_of_two
  have hfd : ∀ v, f (δ v) = δ' (f v) := fun v => LinearMap.congr_fun hf v
  have hsq : D ∘ₗ D = 0 := LinearMap.ext fun v => ext2
    (show pl (D (D v)) = pl 0 by
        rw [pl_D, pl_D, map_zero]
        exact LinearMap.congr_fun h.d_comp_d _)
    (show pr (D (D v)) = pr 0 by
        rw [pr_D, pl_D, pr_D, map_zero, map_add,
          show δ' (δ' (pr v)) = 0 from LinearMap.congr_fun h'.d_comp_d _, add_zero, hfd]
        exact two.2 rfl)
  have hcD : FloerAnalysis.constantPart D = HS.coneMap (FloerAnalysis.constantPart δ)
      (FloerAnalysis.constantPart δ') (FloerAnalysis.constantPart f) := by
    refine Counts.ext_entries fun x y => ?_
    have hcoeff : FloerAnalysis.constantPart D (Finsupp.single x 1) y =
        MvPolynomial.constantCoeff (D (Finsupp.single x 1) y) := by
      rw [constantPart_single]
      rfl
    rw [hcoeff]
    rcases x with x | x
    · have e1 : pl (Finsupp.single (Sum.inl x) 1) = Finsupp.single x 1 := by
        rw [← pl_il (Finsupp.single x 1)]
        exact congrArg pl (Finsupp.mapDomain_single).symm
      have e2 : pr (Finsupp.single (Sum.inl x) 1) = 0 := by
        rw [← pr_il (Finsupp.single x 1)]
        exact congrArg pr (Finsupp.mapDomain_single).symm
      rcases y with y | y
      · rw [HS.coneMap_inl, Finsupp.comapDomain_single]
        show MvPolynomial.constantCoeff (pl (D _) y) = _
        rw [pl_D, e1, constantPart_single]
        rfl
      · rw [HS.coneMap_inr, Finsupp.comapDomain_single,
          show (Finsupp.single (Sum.inl x) (1 : ZMod 2)).comapDomain (Sum.inr : G' → G ⊕ G')
            Sum.inr_injective.injOn = 0 from Finsupp.ext fun _ => Finsupp.single_eq_of_ne (by simp),
          map_zero, Finsupp.zero_apply, add_zero]
        show MvPolynomial.constantCoeff (pr (D _) y) = _
        rw [pr_D, e1, e2, map_zero, add_zero, constantPart_single]
        rfl
    · have e1 : pl (Finsupp.single (Sum.inr x) 1) = 0 := by
        rw [← pl_ir (Finsupp.single x 1)]
        exact congrArg pl (Finsupp.mapDomain_single).symm
      have e2 : pr (Finsupp.single (Sum.inr x) 1) = Finsupp.single x 1 := by
        rw [← pr_ir (Finsupp.single x 1)]
        exact congrArg pr (Finsupp.mapDomain_single).symm
      have hz : (Finsupp.single (Sum.inr x) (1 : ZMod 2)).comapDomain (Sum.inl : G → G ⊕ G')
            Sum.inl_injective.injOn = 0 := Finsupp.ext fun _ => Finsupp.single_eq_of_ne (by simp)
      rcases y with y | y
      · rw [HS.coneMap_inl, hz, map_zero, Finsupp.zero_apply]
        show MvPolynomial.constantCoeff (pl (D _) y) = _
        rw [pl_D, e1, map_zero, Finsupp.zero_apply, map_zero]
      · rw [HS.coneMap_inr, hz, map_zero, Finsupp.zero_apply, zero_add,
          Finsupp.comapDomain_single]
        show MvPolynomial.constantCoeff (pr (D _) y) = _
        rw [pr_D, e1, e2, map_zero, zero_add, constantPart_single]
        rfl
  obtain ⟨K, hK, hKM, hKA⟩ := MinusCriterion.exists_contraction (comp := comp) (M := MC)
    (A := AC) D
    (fun e v hv => by
      rw [memM] at hv ⊢
      rw [pl_D, pr_D]
      exact ⟨h.d_mem_grade _ _ hv.1, add_mem (hM _ _ hv.1) (h'.d_mem_grade _ _ hv.2)⟩)
    (fun s v hv => by
      rw [memA] at hv ⊢
      rw [pl_D, pr_D]
      exact ⟨h.d_mem_level _ _ hv.1, add_mem (hA _ _ hv.1) (h'.d_mem_level _ _ hv.2)⟩)
    hsq (by
      rw [hcD, HS.sameLevel_coneMap]
      exact HS.ker_coneMap_le_range _ hbij)
  have ilM : ∀ e, ∀ a ∈ maslovPiece M e, il a ∈ maslovPiece (l := l) MC (e + 1) := fun e a ha =>
    (memM _ _).2 ⟨by rw [pl_il]; simpa using ha, by rw [pr_il]; exact zero_mem _⟩
  have irM : ∀ e, ∀ b ∈ maslovPiece M' e, ir b ∈ maslovPiece (l := l) MC e := fun e b hb =>
    (memM _ _).2 ⟨by rw [pl_ir]; exact zero_mem _, by rwa [pr_ir]⟩
  have ilA : ∀ s, ∀ a ∈ alexanderLevel comp A s, il a ∈ alexanderLevel comp AC s := fun s a ha =>
    (memA _ _).2 ⟨by rwa [pl_il], by rw [pr_il]; exact zero_mem _⟩
  have irA : ∀ s, ∀ b ∈ alexanderLevel comp A' s, ir b ∈ alexanderLevel comp AC s := fun s b hb =>
    (memA _ _).2 ⟨by rw [pl_ir]; exact zero_mem _, by rwa [pr_ir]⟩
  have D_il : ∀ v, D (il v) = il (δ v) + ir (f v) := fun v => ext2
    (by simp only [map_add, pl_D, pl_il, pl_ir, add_zero])
    (by simp only [map_add, pr_D, pl_il, pr_il, pr_ir, map_zero, zero_add, add_zero])
  have D_ir : ∀ v, D (ir v) = ir (δ' v) := fun v => ext2
    (by simp only [pl_D, pl_ir, map_zero]) (by simp only [pr_D, pl_ir, pr_ir, map_zero, zero_add])
  have hK' : ∀ v, D (K v) + K (D v) = v := fun v => LinearMap.congr_fun hK v
  refine ⟨h, h', f, pl ∘ₗ K ∘ₗ ir, pl ∘ₗ K ∘ₗ il, pr ∘ₗ K ∘ₗ ir, hM,
    fun e b hb => by simpa using ((memM _ _).1 (hKM _ _ (irM e b hb))).1,
    fun e a ha => by simpa using ((memM _ _).1 (hKM _ _ (ilM e a ha))).1,
    fun e b hb => ((memM _ _).1 (hKM _ _ (irM e b hb))).2, hA,
    fun s b hb => ((memA _ _).1 (hKA _ _ (irA s b hb))).1,
    fun s a ha => ((memA _ _).1 (hKA _ _ (ilA s a ha))).1,
    fun s b hb => ((memA _ _).1 (hKA _ _ (irA s b hb))).2, hf, ?_, ?_, ?_⟩
  · refine LinearMap.ext fun v => ?_
    have e := congrArg pl (hK' (ir v))
    rw [map_add, pl_D, D_ir, pl_ir, HS.add_eq_zero_iff_eq_of_two] at e
    exact e.symm
  · refine LinearMap.ext fun v => ?_
    have e := congrArg pl (hK' (il v))
    simp only [map_add, pl_D, D_il, pl_il] at e
    show δ (pl (K (il v))) + pl (K (il (δ v))) = pl (K (ir (f v))) - v
    rw [ZModModule.sub_eq_add, ← HS.add_eq_zero_iff_eq_of_two,
      show ∀ p q r : G →₀ MvPolynomial (Fin l) (ZMod 2),
        p + q + (r + v) = p + (q + r) + v from fun p q r => by abel, e]
    exact ZModModule.add_self v
  · refine LinearMap.ext fun v => ?_
    have e := congrArg pr (hK' (ir v))
    simp only [map_add, pr_D, D_ir, pr_ir] at e
    show δ' (pr (K (ir v))) + pr (K (ir (δ' v))) = f (pl (K (ir v))) - v
    rw [ZModModule.sub_eq_add, ← two,
      show ∀ p q r : G' →₀ MvPolynomial (Fin l) (ZMod 2),
        p + q + (r + v) = r + p + q + v from fun p q r => by abel, e]
    exact ZModModule.add_self v

end

end FloerAnalysis
