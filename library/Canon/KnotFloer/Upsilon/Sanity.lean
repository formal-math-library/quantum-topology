/-
Tests for the invariant Υ.
-/
import Canon.KnotFloer.Upsilon
import Canon.KnotFloer.Tau.Sanity
import Canon.Lemmas.KnotFloer.Upsilon.Function

/-!
# Tests for the invariant Υ

Values on the complexes of the unknot, the two trefoils and `T(3, 4)` and on the diagram of genus
one of the unknot; the form with the grading `M - t A` of the modified complex; the exchange of
the filtrations; existence, uniqueness, piecewise linearity, integrality and the value at `t = 0`
for complexes with finitely many generators.
-/

namespace KnotFloer.UpsilonSanity

open HeegaardFloer

open scoped Manifold ContDiff

noncomputable section

abbrev Poly := MvPolynomial (Fin 1) (ZMod 2)

variable {G : Type*}

/-- The terms of a chain of the minus complex as basis elements of `CFK^∞` over `U^{-i}`. -/
def terms (i : ℤ) (c : G →₀ Poly) : G × ℤ →₀ ZMod 2 :=
  c.sum fun y p => ∑ k ∈ p.support, Finsupp.single (y, i - (k 0 : ℤ)) (p.coeff k)

theorem infDifferential_single (δ : (G →₀ Poly) →ₗ[Poly] (G →₀ Poly)) (x : G) (i : ℤ) :
    IsUpsilon.infDifferential δ (Finsupp.single (x, i) 1) = terms i (δ (Finsupp.single x 1)) := by
  rw [IsUpsilon.infDifferential, Finsupp.linearCombination_single, one_smul]
  rfl

theorem sum_support_add (y : G) (i : ℤ) (p q : Poly) :
    ∑ k ∈ (p + q).support, Finsupp.single (y, i - (k 0 : ℤ)) ((p + q).coeff k) =
      ∑ k ∈ p.support, Finsupp.single (y, i - (k 0 : ℤ)) (p.coeff k) +
        ∑ k ∈ q.support, Finsupp.single (y, i - (k 0 : ℤ)) (q.coeff k) := by
  classical
  have h : ∀ r : Poly, ∀ s, r.support ⊆ s →
      ∑ k ∈ r.support, Finsupp.single (y, i - (k 0 : ℤ)) (r.coeff k) =
        ∑ k ∈ s, Finsupp.single (y, i - (k 0 : ℤ)) (r.coeff k) := fun r s hs =>
    Finset.sum_subset hs fun k _ hk => by
      rw [MvPolynomial.notMem_support_iff.1 hk, Finsupp.single_zero]
  rw [h _ (p.support ∪ q.support) MvPolynomial.support_add,
    h p (p.support ∪ q.support) Finset.subset_union_left,
    h q (p.support ∪ q.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
  simp [MvPolynomial.coeff_add, Finsupp.single_add]

theorem terms_add (i : ℤ) (c c' : G →₀ Poly) : terms i (c + c') = terms i c + terms i c' :=
  Finsupp.sum_add_index' (fun y => by simp) fun y p q => sum_support_add y i p q

theorem terms_zero (i : ℤ) : terms (G := G) i 0 = 0 :=
  Finsupp.sum_zero_index (h := fun (y : G) (p : Poly) => ∑ k ∈ p.support, Finsupp.single (y, i - (k 0 : ℤ)) (p.coeff k))

theorem terms_single_one (i : ℤ) (y : G) :
    terms i (Finsupp.single y (1 : Poly)) = Finsupp.single (y, i) 1 := by
  rw [terms, Finsupp.sum_single_index (by simp), MvPolynomial.support_one, Finset.sum_singleton]
  simp

theorem terms_single_X (i : ℤ) (y : G) :
    terms i (Finsupp.single y (MvPolynomial.X 0 : Poly)) = Finsupp.single (y, i - 1) 1 := by
  rw [terms, Finsupp.sum_single_index (by simp), MvPolynomial.support_X, Finset.sum_singleton]
  simp

/-- The function is determined by the complex. -/
theorem isFunctionOfComplex_iff {δ : (G →₀ Poly) →ₗ[Poly] (G →₀ Poly)} {M : G → ℤ}
    {A : G → Fin 1 → ℚ} {ν : ℝ → ℝ}
    (h : ∀ t : Set.Icc (0 : ℝ) 2, ∀ s, IsUpsilon.HasClassBelow δ M A t s ↔ ν t ≤ s)
    (f : Set.Icc (0 : ℝ) 2 → ℝ) :
    IsUpsilon.IsFunctionOfComplex δ M A f ↔ f = fun t : Set.Icc (0 : ℝ) 2 => -2 * ν t := by
  have hset : ∀ t : Set.Icc (0 : ℝ) 2,
      {s | IsUpsilon.HasClassBelow δ M A t s} = Set.Ici (ν t) := fun t => Set.ext (h t)
  constructor
  · intro hf
    funext t
    have := (hf t).unique (by rw [hset t]; exact isLeast_Ici)
    linarith
  · rintro rfl t
    show IsLeast _ (-(-2 * ν t) / 2)
    rw [hset t, show -(-2 * ν t) / 2 = ν t by ring]
    exact isLeast_Ici

/-- The function of a complex is unique. -/
theorem IsFunctionOfComplex.unique {δ : (G →₀ Poly) →ₗ[Poly] (G →₀ Poly)} {M : G → ℤ}
    {A : G → Fin 1 → ℚ} {f g : Set.Icc (0 : ℝ) 2 → ℝ}
    (hf : IsUpsilon.IsFunctionOfComplex δ M A f) (hg : IsUpsilon.IsFunctionOfComplex δ M A g) :
    f = g := by
  funext t
  have := (hf t).unique (hg t)
  linarith

/-- One generator in grading `0` and Alexander grading `0`: the complex of the unknot. -/
theorem hasClassBelow_point {δ : (G →₀ Poly) →ₗ[Poly] (G →₀ Poly)} [Unique G]
    (hδ : δ = 0) (t s : ℝ) :
    IsUpsilon.HasClassBelow δ (0 : G → ℤ) 0 t s ↔ (0 : ℝ) ≤ s := by
  subst hδ
  have hd : IsUpsilon.infDifferential (0 : (G →₀ Poly) →ₗ[Poly] (G →₀ Poly)) = 0 := by
    refine Finsupp.lhom_ext' fun e => LinearMap.ext_ring ?_
    obtain ⟨x, i⟩ := e
    simpa using infDifferential_single (0 : (G →₀ Poly) →ₗ[Poly] (G →₀ Poly)) x i |>.trans
      (terms_zero i)
  constructor
  · rintro ⟨c, hc, -, hne⟩
    by_contra hs
    refine hne ?_
    have : c = 0 := Finsupp.ext fun e => (Finsupp.mem_supported' _ _).1 hc e fun he => ?_
    · rw [this]; exact Submodule.zero_mem _
    · obtain ⟨h1, h2⟩ := he
      have hi : e.2 = 0 := by simp [IsUpsilon.degree] at h1; omega
      simp [IsUpsilon.level, hi] at h2
      linarith
  · intro hs
    refine ⟨Finsupp.single (default, 0) 1, (Finsupp.mem_supported' _ _).2 fun e he => ?_, ?_, ?_⟩
    · refine Finsupp.single_eq_of_ne fun h => he ?_
      subst h
      simp [IsUpsilon.degree, IsUpsilon.level, hs]
    · rw [hd]; rfl
    · rw [hd, LinearMap.range_zero, Submodule.mem_bot, Finsupp.single_eq_zero]
      exact one_ne_zero

/-- Value. The unknot has `Υ = 0`. -/
theorem isFunctionOfComplex_point_iff [Unique G] (f : Set.Icc (0 : ℝ) 2 → ℝ) :
    IsUpsilon.IsFunctionOfComplex (0 : (G →₀ Poly) →ₗ[Poly] (G →₀ Poly)) (0 : G → ℤ) 0 f ↔
      f = 0 := by
  rw [isFunctionOfComplex_iff (ν := fun _ => 0) fun t s => hasClassBelow_point rfl (t : ℝ) s]
  simp [funext_iff]

/-- Non-example. An acyclic complex has no function. -/
theorem not_isFunctionOfComplex_of_acyclic {δ : (G →₀ Poly) →ₗ[Poly] (G →₀ Poly)} {M : G → ℤ}
    {A : G → Fin 1 → ℚ}
    (h : ∀ c, IsUpsilon.infDifferential δ c = 0 →
      c ∈ LinearMap.range (IsUpsilon.infDifferential δ))
    (f : Set.Icc (0 : ℝ) 2 → ℝ) : ¬ IsUpsilon.IsFunctionOfComplex δ M A f := fun hf => by
  obtain ⟨c, -, hc, hne⟩ := (hf ⟨0, by simp⟩).1
  exact hne (h c hc)

/-- Value. One generator of Maslov grading `-2` and Alexander grading `0`: the class of grading
zero is `U^{-1} x`, of level `1`, so the function is `-2`. -/
theorem isFunctionOfComplex_shifted :
    IsUpsilon.IsFunctionOfComplex (0 : (Unit →₀ Poly) →ₗ[Poly] (Unit →₀ Poly)) (fun _ => -2) 0
      (fun _ => -2) := by
  have hd : IsUpsilon.infDifferential (0 : (Unit →₀ Poly) →ₗ[Poly] (Unit →₀ Poly)) = 0 :=
    Finsupp.lhom_ext' fun e => LinearMap.ext_ring (by
      obtain ⟨x, i⟩ := e
      simpa using (infDifferential_single _ x i).trans (terms_zero i))
  refine (isFunctionOfComplex_iff (ν := fun _ => 1) (fun t s => ?_) _).2 (by norm_num)
  constructor
  · rintro ⟨c, hc, -, hne⟩
    by_contra hs
    refine hne ?_
    suffices c = 0 by rw [this]; exact Submodule.zero_mem _
    refine Finsupp.ext fun e => (Finsupp.mem_supported' _ _).1 hc e fun ⟨h1, h2⟩ => hs ?_
    have hi : e.2 = 1 := by simp [IsUpsilon.degree] at h1; omega
    simpa [IsUpsilon.level, hi] using h2
  · intro hs
    refine ⟨Finsupp.single ((), 1) 1, Finsupp.single_mem_supported _ _ ?_, ?_, ?_⟩
    · exact ⟨by simp [IsUpsilon.degree], by simp [IsUpsilon.level, hs]⟩
    · rw [hd]; rfl
    · rw [hd, LinearMap.range_zero, Submodule.mem_bot, Finsupp.single_eq_zero]
      exact one_ne_zero

/-! ### The gradings and levels of `U^{-i} · x = [x, i, i + A(x)]` -/

/-- Value. `U` has Maslov grading `-2`. -/
theorem degree_value :
    IsUpsilon.degree (fun _ : Unit => (-2 : ℤ)) ((), 1) = 0 := by
  simp [IsUpsilon.degree]

/-- Value. At `t = 1` the level of `[x, i, j]` is the mean of `i` and `j`. -/
theorem level_value :
    IsUpsilon.level (fun (_ : Unit) (_ : Fin 1) => (1 : ℚ)) 1 ((), 0) = 1 / 2 := by
  norm_num [IsUpsilon.level]

/-- Value. At `t = 0` only the algebraic filtration enters, and at `t = 2` only the Alexander
one. -/
theorem level_ends :
    IsUpsilon.level (fun (_ : Unit) (_ : Fin 1) => (5 : ℚ)) 0 ((), 3) = 3 ∧
      IsUpsilon.level (fun (_ : Unit) (_ : Fin 1) => (5 : ℚ)) 2 ((), 3) = 8 := by
  norm_num [IsUpsilon.level]

/-- Value. A term `U` of the differential lowers `i` by one. -/
theorem infDifferential_value :
    IsUpsilon.infDifferential
        ((MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) •
          (LinearMap.id : (Unit →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
            (Unit →₀ MvPolynomial (Fin 1) (ZMod 2))))
        (Finsupp.single ((), (0 : ℤ)) 1) = Finsupp.single ((), (-1 : ℤ)) 1 := by
  rw [infDifferential_single]
  simp [terms_single_X]

/-! ### The trefoils -/

/-- The complex of the right-handed trefoil: `∂b = U a + c`. -/
def right : (Fin 3 →₀ Poly) →ₗ[Poly] (Fin 3 →₀ Poly) :=
  Finsupp.linearCombination Poly
    (![0, Finsupp.single 0 (MvPolynomial.X 0) + Finsupp.single 2 1, 0] :
      Fin 3 → (Fin 3 →₀ Poly))

theorem infDifferential_right (x : Fin 3) (i : ℤ) :
    IsUpsilon.infDifferential right (Finsupp.single (x, i) 1) =
      if x = 1 then Finsupp.single (0, i - 1) 1 + Finsupp.single (2, i) 1 else 0 := by
  rw [infDifferential_single, right, Finsupp.linearCombination_single, one_smul]
  fin_cases x <;> simp [terms_zero, terms_add, terms_single_one, terms_single_X]

theorem hasClassBelow_right (t s : ℝ) :
    IsUpsilon.HasClassBelow right ![0, -1, -2] (fun x _ => ![1, 0, -1] x) t s ↔
      min (t / 2) (1 - t / 2) ≤ s := by
  constructor
  · rintro ⟨c, hc, -, hne⟩
    by_contra hs
    rw [not_le, lt_min_iff] at hs
    refine hne ?_
    have : c = 0 := Finsupp.ext fun e => (Finsupp.mem_supported' _ _).1 hc e fun he => ?_
    · rw [this]; exact Submodule.zero_mem _
    · obtain ⟨h1, h2⟩ := he
      obtain ⟨x, i⟩ := e
      fin_cases x <;> simp [IsUpsilon.degree] at h1
      · obtain rfl : i = 0 := by omega
        simp [IsUpsilon.level] at h2
        linarith [hs.1]
      · omega
      · obtain rfl : i = 1 := by omega
        simp [IsUpsilon.level] at h2
        linarith [hs.2]
  · intro hs
    -- the functional that is one on `a` and `c` in degree zero kills all boundaries
    let φ : (Fin 3 × ℤ →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      Finsupp.lapply (0, 0) + Finsupp.lapply (2, 1)
    have hφ : ∀ e, φ (IsUpsilon.infDifferential right e) = 0 := by
      intro e
      suffices φ ∘ₗ IsUpsilon.infDifferential right = 0 from LinearMap.congr_fun this e
      refine Finsupp.lhom_ext' fun e => LinearMap.ext_ring ?_
      obtain ⟨x, i⟩ := e
      show φ (IsUpsilon.infDifferential right (Finsupp.single (x, i) 1)) = 0
      rw [infDifferential_right]
      by_cases hx : x = 1
      · rw [if_pos hx]
        simp only [φ, LinearMap.add_apply, Finsupp.lapply_apply, Finsupp.add_apply,
          Finsupp.single_apply, Prod.mk.injEq]
        by_cases hi : i = 1
        · subst hi; simp; decide
        · have : i - 1 ≠ 0 := by omega
          simp [hi, this]
      · simp [hx]
    rcases le_or_gt (t / 2) (1 - t / 2) with h | h
    · rw [min_eq_left h] at hs
      refine ⟨Finsupp.single (0, 0) 1, (Finsupp.mem_supported' _ _).2 fun e he => ?_, ?_, ?_⟩
      · refine Finsupp.single_eq_of_ne fun h' => he ?_
        subst h'
        simp [IsUpsilon.degree, IsUpsilon.level, hs]
      · rw [infDifferential_right]; rfl
      · rintro ⟨e, he⟩
        simpa [φ, Finsupp.single_apply, he] using hφ e
    · rw [min_eq_right h.le] at hs
      refine ⟨Finsupp.single (2, 1) 1, (Finsupp.mem_supported' _ _).2 fun e he => ?_, ?_, ?_⟩
      · refine Finsupp.single_eq_of_ne fun h' => he ?_
        subst h'
        simp [IsUpsilon.degree, IsUpsilon.level]
        linarith
      · rw [infDifferential_right]; rfl
      · rintro ⟨e, he⟩
        simpa [φ, Finsupp.single_apply, he] using hφ e

/-- Value. The right-handed trefoil has `Υ(t) = -min(t, 2 - t)`. -/
theorem isFunctionOfComplex_right_iff (f : Set.Icc (0 : ℝ) 2 → ℝ) :
    IsUpsilon.IsFunctionOfComplex right ![0, -1, -2] (fun x _ => ![1, 0, -1] x) f ↔
      f = fun t : Set.Icc (0 : ℝ) 2 => -min (t : ℝ) (2 - t) := by
  rw [isFunctionOfComplex_iff (ν := fun t => min (t / 2) (1 - t / 2))
    fun t s => hasClassBelow_right t s]
  have : ∀ t : Set.Icc (0 : ℝ) 2,
      -2 * min ((t : ℝ) / 2) (1 - t / 2) = -min (t : ℝ) (2 - t) := fun t => by
    rw [neg_mul, mul_min_of_nonneg _ _ zero_le_two]
    ring_nf
  simp [this]

/-- The complex of the left-handed trefoil: `∂a = U b`, `∂c = b`. -/
def left : (Fin 3 →₀ Poly) →ₗ[Poly] (Fin 3 →₀ Poly) :=
  Finsupp.linearCombination Poly
    (![Finsupp.single 1 (MvPolynomial.X 0), 0, Finsupp.single 1 1] : Fin 3 → (Fin 3 →₀ Poly))

theorem infDifferential_left (x : Fin 3) (i : ℤ) :
    IsUpsilon.infDifferential left (Finsupp.single (x, i) 1) =
      if x = 0 then Finsupp.single (1, i - 1) 1 else if x = 2 then Finsupp.single (1, i) 1
        else 0 := by
  rw [infDifferential_single, left, Finsupp.linearCombination_single, one_smul]
  fin_cases x <;> simp [terms_zero, terms_single_one, terms_single_X]

theorem hasClassBelow_left (t s : ℝ) :
    IsUpsilon.HasClassBelow left ![0, 1, 2] (fun x _ => ![-1, 0, 1] x) t s ↔
      max (-(t / 2)) (t / 2 - 1) ≤ s := by
  constructor
  · rintro ⟨c, hc, hdc, hne⟩
    by_contra hs
    refine hne ?_
    suffices c = 0 by rw [this]; exact Submodule.zero_mem _
    have hz : ∀ e, ¬(IsUpsilon.degree ![0, 1, 2] e = 0 ∧
        IsUpsilon.level (fun x _ => ![-1, 0, 1] x) t e ≤ s) → c e = 0 :=
      fun e he => (Finsupp.mem_supported' _ _).1 hc e he
    have hsum : c = Finsupp.single (0, 0) (c (0, 0)) + Finsupp.single (2, -1) (c (2, -1)) := by
      ext e
      obtain ⟨x, i⟩ := e
      fin_cases x
      · by_cases hi : i = 0
        · subst hi; simp
        · simp [Ne.symm hi, hz (0, i) (fun h => by simp [IsUpsilon.degree] at h; omega)]
      · simp [hz (1, i) (fun h => by simp [IsUpsilon.degree] at h; omega)]
      · by_cases hi : i = -1
        · subst hi; simp
        · simp [Ne.symm hi, hz (2, i) (fun h => by simp [IsUpsilon.degree] at h; omega)]
    have hd := DFunLike.congr_fun hdc ((1 : Fin 3), (-1 : ℤ))
    rw [hsum, ← Finsupp.smul_single_one (0, 0), ← Finsupp.smul_single_one (2, -1), map_add,
      map_smul, map_smul, infDifferential_left, infDifferential_left] at hd
    simp at hd
    have h0 : c (0, 0) = 0 ∨ c (2, -1) = 0 := by
      rw [not_le, lt_max_iff] at hs
      rcases hs with hs | hs
      · refine Or.inl (hz _ fun h => ?_)
        simp [IsUpsilon.level] at h
        linarith [h.2]
      · refine Or.inr (hz _ fun h => ?_)
        simp [IsUpsilon.level] at h
        linarith [h.2]
    rw [hsum]
    rcases h0 with h0 | h0 <;> simp [h0] at hd ⊢ <;> exact hd
  · intro hs
    rw [max_le_iff] at hs
    refine ⟨Finsupp.single (0, 0) 1 + Finsupp.single (2, -1) 1, ?_, ?_, ?_⟩
    · refine Submodule.add_mem _ (Finsupp.single_mem_supported _ _ ?_)
        (Finsupp.single_mem_supported _ _ ?_) <;>
        simp [IsUpsilon.degree, IsUpsilon.level] <;> linarith [hs.1, hs.2]
    · rw [map_add, infDifferential_left, infDifferential_left]
      simp [← Finsupp.single_add, CharTwo.add_self_eq_zero]
    · rintro ⟨e, he⟩
      let φ : (Fin 3 × ℤ →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2 := Finsupp.lapply (0, 0)
      have hφ : φ ∘ₗ IsUpsilon.infDifferential left = 0 := by
        refine Finsupp.lhom_ext' fun e => LinearMap.ext_ring ?_
        obtain ⟨x, i⟩ := e
        show φ (IsUpsilon.infDifferential left (Finsupp.single (x, i) 1)) = 0
        rw [infDifferential_left]
        fin_cases x <;> simp [φ]
      simpa [φ, he] using LinearMap.congr_fun hφ e

/-- Value. The left-handed trefoil has `Υ(t) = min(t, 2 - t)`. -/
theorem isFunctionOfComplex_left_iff (f : Set.Icc (0 : ℝ) 2 → ℝ) :
    IsUpsilon.IsFunctionOfComplex left ![0, 1, 2] (fun x _ => ![-1, 0, 1] x) f ↔
      f = fun t : Set.Icc (0 : ℝ) 2 => min (t : ℝ) (2 - t) := by
  rw [isFunctionOfComplex_iff (ν := fun t => max (-(t / 2)) (t / 2 - 1))
    fun t s => hasClassBelow_left t s]
  have : ∀ t : Set.Icc (0 : ℝ) 2,
      -2 * max (-((t : ℝ) / 2)) (t / 2 - 1) = min (t : ℝ) (2 - t) := fun t => by
    rcases le_total ((t : ℝ)) 1 with h | h
    · rw [max_eq_left (by linarith), min_eq_left (by linarith)]; ring
    · rw [max_eq_right (by linarith), min_eq_right (by linarith)]; ring
  simp [this]

/-! ### The modified grading `M - t A` -/

/-- In degree zero the level is minus half the grading `M - t A` of the modified complex. -/
theorem modifiedGrading_eq (M : G → ℤ) (A : G → Fin 1 → ℚ) (t : ℝ) {e : G × ℤ}
    (he : IsUpsilon.degree M e = 0) :
    (M e.1 : ℝ) - t * (A e.1 0 : ℝ) = -2 * IsUpsilon.level A t e := by
  have h : (M e.1 : ℝ) + 2 * (e.2 : ℝ) = 0 := by exact_mod_cast he
  simp only [IsUpsilon.level]
  linarith

/-- Property. `f t` is the greatest `g` such that a class is carried by generators with
`M - t A ≥ g`: the largest degree of a non-torsion class of the `t`-modified complex. -/
theorem isFunctionOfComplex_iff_isGreatest {δ : (G →₀ Poly) →ₗ[Poly] (G →₀ Poly)} {M : G → ℤ}
    {A : G → Fin 1 → ℚ} (f : Set.Icc (0 : ℝ) 2 → ℝ) :
    IsUpsilon.IsFunctionOfComplex δ M A f ↔ ∀ t : Set.Icc (0 : ℝ) 2,
      IsGreatest {g : ℝ | ∃ c ∈ Finsupp.supported (ZMod 2) (ZMod 2)
          {e : G × ℤ | IsUpsilon.degree M e = 0 ∧ g ≤ (M e.1 : ℝ) - t * (A e.1 0 : ℝ)},
        IsUpsilon.infDifferential δ c = 0 ∧ c ∉ LinearMap.range (IsUpsilon.infDifferential δ)}
        (f t) := by
  refine forall_congr' fun t => ?_
  have hset : ∀ g : ℝ,
      {e : G × ℤ | IsUpsilon.degree M e = 0 ∧ g ≤ (M e.1 : ℝ) - t * (A e.1 0 : ℝ)} =
        {e : G × ℤ | IsUpsilon.degree M e = 0 ∧ IsUpsilon.level A t e ≤ -g / 2} := by
    intro g
    ext e
    constructor <;> rintro ⟨he, h⟩ <;> refine ⟨he, ?_⟩ <;>
      linarith [modifiedGrading_eq M A (t : ℝ) he]
  have hs : ∀ s : ℝ, -(-2 * s) / 2 = s := fun s => by ring
  simp only [hset]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun g hg => ?_⟩
    linarith [h2 hg]
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun s hm => ?_⟩
    have := h2 (show -2 * s ∈ _ from (by
      show ∃ c ∈ _, _
      rw [hs]
      exact hm))
    linarith

/-- Property. Exchanging the two filtrations, `[x, i, j] ↦ [x, j, i]`, turns `t` into `2 - t`, as
in the symmetry of `Υ`; for integral `A` the grading `M` becomes `M - 2 A`. -/
theorem level_degree_symm (M : G → ℤ) (a : G → ℤ) (t : ℝ) (x : G) (i : ℤ) :
    IsUpsilon.level (fun y _ => -(a y : ℚ)) t (x, i + a x) =
        IsUpsilon.level (fun y _ => (a y : ℚ)) (2 - t) (x, i) ∧
      IsUpsilon.degree (fun y => M y - 2 * a y) (x, i + a x) = IsUpsilon.degree M (x, i) := by
  constructor
  · simp only [IsUpsilon.level]; push_cast; ring
  · simp only [IsUpsilon.degree]; ring

/-- Property. With finitely many generators the function is continuous and piecewise linear with
finitely many pieces. -/
theorem isFunctionOfComplex_piecewiseLinear [Finite G] {δ : (G →₀ Poly) →ₗ[Poly] (G →₀ Poly)}
    {M : G → ℤ} {A : G → Fin 1 → ℚ} {f : Set.Icc (0 : ℝ) 2 → ℝ}
    (hf : IsUpsilon.IsFunctionOfComplex δ M A f) : f ∈ piecewiseLinearFunctions 0 2 :=
  KnotFloer.IsUpsilon.IsFunctionOfComplex.mem_piecewiseLinearFunctions hf

/-- Property. For an integral Alexander grading every value lies on a line with integral slope
and even integral offset: the value is carried by one generator. -/
theorem isFunctionOfComplex_exists_line {δ : (G →₀ Poly) →ₗ[Poly] (G →₀ Poly)} {M : G → ℤ}
    (a : G → ℤ) {f : Set.Icc (0 : ℝ) 2 → ℝ}
    (hf : IsUpsilon.IsFunctionOfComplex δ M (fun x _ => (a x : ℚ)) f) (t : Set.Icc (0 : ℝ) 2) :
    ∃ i : ℤ, ∃ x : G, f t = -2 * (i : ℝ) - t * (a x : ℝ) := by
  obtain ⟨⟨c, hc, hd, hn⟩, hlow⟩ := hf t
  have hne : c.support.Nonempty := Finsupp.support_nonempty_iff.2 fun h => hn (h ▸ zero_mem _)
  obtain ⟨e, he, hmax⟩ :=
    c.support.exists_max_image (IsUpsilon.level (fun x _ => (a x : ℚ)) (t : ℝ)) hne
  have hle := ((Finsupp.mem_supported _ _).1 hc he).2
  have hge := hlow ⟨c, (Finsupp.mem_supported _ _).2 fun y hy =>
    ⟨((Finsupp.mem_supported _ _).1 hc hy).1, hmax y hy⟩, hd, hn⟩
  refine ⟨e.2, e.1, ?_⟩
  have h := le_antisymm hle hge
  simp only [IsUpsilon.level, Rat.cast_intCast] at h
  linarith

/-- Property. For an integral Alexander grading the value at `m / n` lies in `(1 / n) ℤ`. -/
theorem isFunctionOfComplex_apply_div {δ : (G →₀ Poly) →ₗ[Poly] (G →₀ Poly)} {M : G → ℤ}
    (a : G → ℤ) {f : Set.Icc (0 : ℝ) 2 → ℝ}
    (hf : IsUpsilon.IsFunctionOfComplex δ M (fun x _ => (a x : ℚ)) f) {m n : ℤ} (hn : n ≠ 0)
    (h : (m : ℝ) / n ∈ Set.Icc (0 : ℝ) 2) :
    ∃ k : ℤ, f ⟨(m : ℝ) / n, h⟩ = k / n := by
  obtain ⟨i, x, hx⟩ := isFunctionOfComplex_exists_line a hf ⟨(m : ℝ) / n, h⟩
  refine ⟨-2 * i * n - m * a x, ?_⟩
  have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.2 hn
  rw [hx]
  push_cast
  field_simp

/-- Property. A complex with finitely many generators and a class in grading zero has exactly one
function. -/
theorem existsUnique_function [Finite G] {δ : (G →₀ Poly) →ₗ[Poly] (G →₀ Poly)} {M : G → ℤ}
    (A : G → Fin 1 → ℚ)
    (h : ∃ c ∈ Finsupp.supported (ZMod 2) (ZMod 2) {e : G × ℤ | IsUpsilon.degree M e = 0},
      IsUpsilon.infDifferential δ c = 0 ∧ c ∉ LinearMap.range (IsUpsilon.infDifferential δ)) :
    ∃! f, IsUpsilon.IsFunctionOfComplex δ M A f :=
  KnotFloer.IsUpsilon.existsUnique_isFunctionOfComplex A h

/-- Property. `Υ(0) = 0`: the top class of `CF⁻` in grading zero, which no power of `U` kills,
gives the value zero at `t = 0`, whatever the Alexander grading. -/
theorem isFunctionOfComplex_apply_zero {δ : (G →₀ Poly) →ₗ[Poly] (G →₀ Poly)} {M : G → ℤ}
    {A : G → Fin 1 → ℚ} {f : Set.Icc (0 : ℝ) 2 → ℝ}
    (hf : IsUpsilon.IsFunctionOfComplex δ M A f)
    (htop : ∀ e : ℤ, 0 < e → ∀ c ∈ maslovPiece M e, δ c = 0 → c ∈ LinearMap.range δ)
    {c : G →₀ Poly} (hc : c ∈ maslovPiece M 0) (hd : δ c = 0)
    (hU : ∀ k : Fin 1 →₀ ℕ, MvPolynomial.monomial k (1 : ZMod 2) • c ∉ LinearMap.range δ) :
    f ⟨0, Set.left_mem_Icc.2 zero_le_two⟩ = 0 :=
  KnotFloer.IsUpsilon.IsFunctionOfComplex.apply_zero_of_minus hf htop hc hd hU

/-! ### The staircase of the torus knot `T(3, 4)` -/

/-- The staircase complex of `T(3, 4)`: `∂b = U a + c` at the two odd steps, with steps
`1, 2, 2, 1`. -/
def staircase : (Fin 5 →₀ Poly) →ₗ[Poly] (Fin 5 →₀ Poly) :=
  Finsupp.linearCombination Poly
    (![0, Finsupp.single 0 (MvPolynomial.X 0) + Finsupp.single 2 1, 0,
      Finsupp.single 2 (MvPolynomial.X 0 ^ 2) + Finsupp.single 4 1, 0] : Fin 5 → (Fin 5 →₀ Poly))

theorem terms_single_X_sq (i : ℤ) (y : G) :
    terms i (Finsupp.single y (MvPolynomial.X 0 ^ 2 : Poly)) = Finsupp.single (y, i - 2) 1 := by
  rw [terms, Finsupp.sum_single_index (by simp), MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.support_monomial, if_neg one_ne_zero, Finset.sum_singleton]
  simp

theorem infDifferential_staircase (x : Fin 5) (i : ℤ) :
    IsUpsilon.infDifferential staircase (Finsupp.single (x, i) 1) =
      if x = 1 then Finsupp.single (0, i - 1) 1 + Finsupp.single (2, i) 1
      else if x = 3 then Finsupp.single (2, i - 2) 1 + Finsupp.single (4, i) 1 else 0 := by
  rw [infDifferential_single, staircase, Finsupp.linearCombination_single, one_smul]
  fin_cases x <;> simp [terms_zero, terms_add, terms_single_one, terms_single_X, terms_single_X_sq]

theorem hasClassBelow_staircase (t s : ℝ) :
    IsUpsilon.HasClassBelow staircase ![0, -1, -2, -5, -6]
        (fun x _ => ![3, 2, 0, -2, -3] x) t s ↔
      min (3 * t / 2) (min 1 (3 - 3 * t / 2)) ≤ s := by
  constructor
  · rintro ⟨c, hc, -, hne⟩
    by_contra hs
    rw [not_le, lt_min_iff, lt_min_iff] at hs
    refine hne ?_
    suffices c = 0 by rw [this]; exact Submodule.zero_mem _
    refine Finsupp.ext fun e => (Finsupp.mem_supported' _ _).1 hc e fun he => ?_
    obtain ⟨h1, h2⟩ := he
    obtain ⟨x, i⟩ := e
    fin_cases x <;> simp [IsUpsilon.degree] at h1
    · obtain rfl : i = 0 := by omega
      simp [IsUpsilon.level] at h2
      linarith [hs.1]
    · omega
    · obtain rfl : i = 1 := by omega
      simp [IsUpsilon.level] at h2
      linarith [hs.2.1]
    · omega
    · obtain rfl : i = 3 := by omega
      simp [IsUpsilon.level] at h2
      linarith [hs.2.2]
  · intro hs
    -- the functional that is one on the three generators of degree zero kills all boundaries
    let φ : (Fin 5 × ℤ →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      Finsupp.lapply (0, 0) + Finsupp.lapply (2, 1) + Finsupp.lapply (4, 3)
    have hφ : ∀ e, φ (IsUpsilon.infDifferential staircase e) = 0 := by
      intro e
      suffices φ ∘ₗ IsUpsilon.infDifferential staircase = 0 from LinearMap.congr_fun this e
      refine Finsupp.lhom_ext' fun e => LinearMap.ext_ring ?_
      obtain ⟨x, i⟩ := e
      show φ (IsUpsilon.infDifferential staircase (Finsupp.single (x, i) 1)) = 0
      rw [infDifferential_staircase]
      by_cases hx : x = 1
      · rw [if_pos hx]
        simp only [φ, LinearMap.add_apply, Finsupp.lapply_apply, Finsupp.add_apply,
          Finsupp.single_apply, Prod.mk.injEq]
        by_cases hi : i = 1
        · subst hi; simp; decide
        · have : i - 1 ≠ 0 := by omega
          simp [hi, this]
      · by_cases hy : x = 3
        · rw [if_neg hx, if_pos hy]
          simp only [φ, LinearMap.add_apply, Finsupp.lapply_apply, Finsupp.add_apply,
            Finsupp.single_apply, Prod.mk.injEq]
          by_cases hi : i = 3
          · subst hi; simp; decide
          · have : i - 2 ≠ 1 := by omega
            simp [hi, this]
        · simp [hx, hy]
    have key : ∀ (x : Fin 5) (i : ℤ), x ≠ 1 → x ≠ 3 → φ (Finsupp.single (x, i) 1) = 1 →
        IsUpsilon.degree ![0, -1, -2, -5, -6] (x, i) = 0 →
        IsUpsilon.level (fun x _ => ![3, 2, 0, -2, -3] x) t (x, i) ≤ s →
        IsUpsilon.HasClassBelow staircase ![0, -1, -2, -5, -6]
          (fun x _ => ![3, 2, 0, -2, -3] x) t s := by
      intro x i h1 h3 hx hd hl
      refine ⟨Finsupp.single (x, i) 1, Finsupp.single_mem_supported _ _ ⟨hd, hl⟩, ?_, ?_⟩
      · rw [infDifferential_staircase, if_neg h1, if_neg h3]
      · rintro ⟨e, he⟩
        rw [← he, hφ] at hx
        exact zero_ne_one hx
    rcases min_le_iff.1 hs with h | h
    · exact key 0 0 (by decide) (by decide) (by simp [φ])
        (by simp [IsUpsilon.degree]) (by simp [IsUpsilon.level]; linarith)
    rcases min_le_iff.1 h with h | h
    · exact key 2 1 (by decide) (by decide) (by simp [φ])
        (by simp [IsUpsilon.degree]) (by simp [IsUpsilon.level]; linarith)
    · exact key 4 3 (by decide) (by decide) (by simp [φ])
        (by simp [IsUpsilon.degree]) (by simp [IsUpsilon.level]; linarith)

/-- Value. For `T(3, 4)` the function is the greatest of `-3 t`, `-2` and `3 t - 6`: the bends
are at `t = 2/3` and `t = 4/3`. -/
theorem isFunctionOfComplex_staircase_iff (f : Set.Icc (0 : ℝ) 2 → ℝ) :
    IsUpsilon.IsFunctionOfComplex staircase ![0, -1, -2, -5, -6]
        (fun x _ => ![3, 2, 0, -2, -3] x) f ↔
      f = fun t : Set.Icc (0 : ℝ) 2 => max (-3 * (t : ℝ)) (max (-2) (3 * t - 6)) := by
  rw [isFunctionOfComplex_iff (ν := fun t => min (3 * t / 2) (min 1 (3 - 3 * t / 2)))
    fun t s => hasClassBelow_staircase t s]
  have : ∀ t : Set.Icc (0 : ℝ) 2,
      -2 * min (3 * (t : ℝ) / 2) (min 1 (3 - 3 * t / 2)) =
        max (-3 * (t : ℝ)) (max (-2) (3 * t - 6)) := fun t => by
    rw [neg_mul, mul_min_of_nonneg _ _ zero_le_two, mul_min_of_nonneg _ _ zero_le_two,
      ← max_neg_neg, ← max_neg_neg]
    ring_nf
  simp [this]

/-! ### The unknot on its diagram of genus one -/

open HeegaardFloer.TorusModel Real

/-- On the diagram of genus one with one crossing the function is `0`. -/
theorem ofPath_angleTorus_iff {x₀ y₀ : ℝ} {w z : AngleTorus}
    (hw : LinkComplexSanity.OffAxes x₀ y₀ w) (hz : LinkComplexSanity.OffAxes x₀ y₀ z)
    (J : ℝ → ∀ x : SymmetricProductSpace AngleTorus 1,
      TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x)
    (f : Set.Icc (0 : ℝ) 2 → ℝ) :
    IsUpsilon.OfPath (meridian (Circle.exp y₀)) (longitude (Circle.exp x₀)) w z J f ↔ f = 0 := by
  obtain ⟨hU⟩ := LinkComplexSanity.generators_angleTorus_unique (x₀ := x₀) (y₀ := y₀)
  constructor
  · rintro ⟨M, A, hMA, hf⟩
    obtain ⟨rfl, rfl⟩ := (LinkComplexSanity.isGrading_angleTorus_iff _ _ J hw hz M A).1 hMA
    rw [LinkComplexSanity.minusDifferential_angleTorus] at hf
    exact (@isFunctionOfComplex_point_iff _ hU f).1 hf
  · rintro rfl
    refine ⟨0, 0, (LinkComplexSanity.isGrading_angleTorus_iff _ _ J hw hz 0 0).2 ⟨rfl, rfl⟩, ?_⟩
    rw [LinkComplexSanity.minusDifferential_angleTorus]
    exact (@isFunctionOfComplex_point_iff _ hU 0).2 rfl

/-- The Clifford unknot has data for `Υ`, and these give only the function `0`. -/
theorem exists_isData_cliffordUnknot :
    ∃ (w z : AngleTorus) (h : IsUpsilon.IsData (meridian (Circle.exp π)) (longitude (Circle.exp π))
      w z CliffordTriple.markedPoint CliffordTriple.nearSet AngleTorus.flatMetric
      Knot.cliffordUnknot),
      ∀ f, HoldsForGenericPath h.2.2.2
        (fun J => IsUpsilon.OfPath (meridian (Circle.exp π)) (longitude (Circle.exp π)) w z J f) ↔
        f = 0 := by
  obtain ⟨ι, -, α, β, hι, -, hα, hβ⟩ := HeegaardFloer.exists_clifford_data
  set w' : AngleTorus := AngleTorus.mk 1 (Circle.exp (-(π / 2))) with hw'
  set z' : AngleTorus := AngleTorus.mk (Circle.exp (π / 2)) 1 with hz'
  have hw : (ι w' : EuclideanSpace ℝ (Fin 4)) = !₂[1 / √2, 0, 0, -1 / √2] := by
    rw [hw', hι, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hz : (ι z' : EuclideanSpace ℝ (Fin 4)) = !₂[0, 1 / √2, 1 / √2, 0] := by
    rw [hz', hι, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hcd := HeegaardFloer.isComplexHeegaardDiagram_clifford hι hα hβ hw
  have hinj : Function.Injective ι := hcd.complexStructure.isEmbedding.injective
  refine ⟨w', z', ⟨⟨_, _, α, β, ι, Manifold3.isKnotDiagram_cliffordUnknot hα hβ hw hz, hcd,
    fun k => ?_, fun k => ?_⟩, CliffordTriple.meetsEveryRegion,
    CliffordTriple.disjoint_closure, ⟨_, CliffordTriple.isNearlySymmetric⟩⟩, fun f => ?_⟩
  · ext q
    refine ⟨fun hq => ⟨q.1, ?_⟩, fun ⟨u, hu⟩ => ?_⟩
    · rw [← (HeegaardFloer.clifford_curves hι hα hβ k q.1).1]
      exact congrArg ι (Prod.ext rfl (show q.2 = _ from hq).symm)
    · rw [← (HeegaardFloer.clifford_curves hι hα hβ k u).1] at hu
      exact (congrArg Prod.snd (hinj hu)).symm
  · ext q
    refine ⟨fun hq => ⟨q.2, ?_⟩, fun ⟨u, hu⟩ => ?_⟩
    · rw [← (HeegaardFloer.clifford_curves hι hα hβ k q.2).2]
      exact congrArg ι (Prod.ext (show q.1 = _ from hq).symm rfl)
    · rw [← (HeegaardFloer.clifford_curves hι hα hβ k u).2] at hu
      exact (congrArg Prod.fst (hinj hu)).symm
  · have h := fun J g => ofPath_angleTorus_iff offAxes_cliffordBasepoints.1
      offAxes_cliffordBasepoints.2 J g
    constructor
    · intro hP
      obtain ⟨J, -, -, hJ⟩ := GenericPathSanity.exists_of_holdsForGenericPath_mk (U := ⊤) hP
      exact (h J f).1 hJ
    · rintro rfl
      exact GenericPathSanity.holdsForGenericPath_of_forall fun J _ => (h J 0).2 rfl

/-- Value. `Υ` of the Clifford unknot can only be `0`. -/
theorem eq_zero_of_isUpsilon_cliffordUnknot {f : Set.Icc (0 : ℝ) 2 → ℝ}
    (hf : IsUpsilon Knot.cliffordUnknot f) : f = 0 := by
  obtain ⟨w, z, h, hiff⟩ := exists_isData_cliffordUnknot
  exact (hiff f).1 (hf.2 _ inferInstance inferInstance inferInstance inferInstance _ _ _ _ _ _ _ _ h)

/-- Non-example. The identity function is not `Υ` of the Clifford unknot. -/
theorem not_isUpsilon_cliffordUnknot_id :
    ¬ IsUpsilon Knot.cliffordUnknot (fun t => (t : ℝ)) := fun h => by
  simpa using congrFun (eq_zero_of_isUpsilon_cliffordUnknot h) ⟨1, by norm_num⟩

end

end KnotFloer.UpsilonSanity
