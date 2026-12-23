/-
The algebra of a free stabilisation of the minus complex.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.FilteredLaws
import Canon.Lemmas.Grid.FilteredRoof
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.MvPolynomial.Division

/-!
# The algebra of a free stabilisation

Let `δ` act on the free module over `F₂[U_1, …, U_l]` on a finite set `G` and `δ'` on the one over
`F₂[U_1, …, U_{l+1}]` on `G × {θ, θ'}`, here `e (x, true)` and `e (x, false)`.  Suppose that
`δ' (x θ) = (δ x) θ`, that `δ' (x θ')` has the constant part `(δ̂ x) θ'` and that its coefficient
at `y θ` has no constant term and `U_{l+1}` with coefficient one exactly for `y = x`.  These are
asked only where a function `r` on `G` takes one value, `r` plus the exponents of the old variables
not decreasing along `δ'`.  Then `x ↦ x θ` is a quasi-isomorphism on every level of the Alexander
filtration.

The proof is a perturbation.  On the monomials outside the image the map `h` which divides
`U^m y θ` by `U_{l+1}` and moves it to `θ'` has `δ' h + h δ' = 1` up to terms of higher weight,
the weight being twice `r`, four times the exponents of the old variables and that of the new
one, plus one on `θ'`.  In degrees bounded below the weight is bounded, so finitely many corrections bring a chain
with image in the image into the image.

## Main results

* `FloerAnalysis.Link.freeInclusion`: the map `x ↦ x θ`.
* `FloerAnalysis.Link.isFilteredComplex_of_freeStabilised`: the smaller complex is filtered.
* `FloerAnalysis.Link.exists_correction`: chains are moved into the image within their level.
* `FloerAnalysis.Link.filteredQuasiIsomorphicAlong_freeStabilised`: the quasi-isomorphism.
-/

noncomputable section

namespace FloerAnalysis.Link

open HeegaardFloer MvPolynomial
open FloerAnalysis.MinusLaws (mem_maslovPiece_iff mem_alexanderLevel_iff)

variable {G G' : Type} [Fintype G] [Fintype G'] {l : ℕ} {ι : Type*} [DecidableEq ι]

/-- The weight of an exponent: four times the old variables plus the new one. -/
def exponentWeight (m : Fin (l + 1) →₀ ℕ) : ℕ :=
  4 * (∑ i : Fin l, m i.castSucc) + m (Fin.last l)

/-- The weight is additive. -/
theorem exponentWeight_add (m m' : Fin (l + 1) →₀ ℕ) :
    exponentWeight (m + m') = exponentWeight m + exponentWeight m' := by
  simp only [exponentWeight, Finsupp.add_apply, Finset.sum_add_distrib]
  ring

/-- The weight of the new variable is one. -/
theorem exponentWeight_single_last : exponentWeight (Finsupp.single (Fin.last l) 1) = 1 := by
  simp [exponentWeight, Fin.castSucc_ne_last]

/-- Only the zero exponent has weight zero. -/
theorem eq_zero_of_exponentWeight_eq_zero {m : Fin (l + 1) →₀ ℕ} (h : exponentWeight m = 0) :
    m = 0 := by
  simp only [exponentWeight, Nat.add_eq_zero_iff, Nat.mul_eq_zero, Finset.sum_eq_zero_iff,
    Finset.mem_univ, forall_true_left, OfNat.ofNat_ne_zero, false_or] at h
  ext i
  exact Fin.lastCases h.2 h.1 i

/-- Only the new variable has weight one. -/
theorem eq_single_of_exponentWeight_eq_one {m : Fin (l + 1) →₀ ℕ} (h : exponentWeight m = 1) :
    m = Finsupp.single (Fin.last l) 1 := by
  simp only [exponentWeight] at h
  have h0 : ∑ i : Fin l, m i.castSucc = 0 := by omega
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Finsupp.single_eq_same]
    omega
  · rw [Finsupp.single_eq_of_ne (Fin.castSucc_ne_last j)]
    exact (Finset.sum_eq_zero_iff.1 h0) j (Finset.mem_univ j)

/-- The exponents of the image of the renaming have no new variable. -/
theorem apply_last_eq_zero_of_rename {p : MvPolynomial (Fin l) (ZMod 2)}
    {m : Fin (l + 1) →₀ ℕ} (h : coeff m (rename Fin.castSucc p) ≠ 0) : m (Fin.last l) = 0 := by
  obtain ⟨m₀, rfl, -⟩ := coeff_rename_ne_zero _ _ _ h
  exact Finsupp.mapDomain_of_notMem_range m₀ _ (fun ⟨i, hi⟩ => Fin.castSucc_ne_last i hi)

/-- A polynomial without the new variable comes from the old ring. -/
theorem exists_rename_eq {p : MvPolynomial (Fin (l + 1)) (ZMod 2)}
    (h : ∀ m, coeff m p ≠ 0 → m (Fin.last l) = 0) :
    ∃ q : MvPolynomial (Fin l) (ZMod 2), rename Fin.castSucc q = p := by
  refine (AlgHom.mem_range (rename Fin.castSucc)).1 ?_
  rw [← support_sum_monomial_coeff p]
  refine Subalgebra.sum_mem _ fun m hm => (AlgHom.mem_range _).2
    ⟨monomial (m.comapDomain Fin.castSucc (Fin.castSucc_injective l).injOn) (coeff m p), ?_⟩
  rw [rename_monomial, Finsupp.mapDomain_comapDomain _ (Fin.castSucc_injective l) _ ?_]
  intro i hi
  obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 (show i ≠ Fin.last l by
    rintro rfl
    exact Finsupp.mem_support_iff.1 hi (h m (mem_support_iff.1 hm)))
  exact ⟨j, rfl⟩

/-- The exponents on a component, read over all variables. -/
theorem sum_component (comp' : Fin (l + 1) → ι) (m : Fin (l + 1) →₀ ℕ) (j : ι) :
    ∑ i ∈ Finset.univ.filter (fun i => comp' i = j), (m i : ℚ) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin l => comp' i.castSucc = j), (m i.castSucc : ℚ) +
        if comp' (Fin.last l) = j then (m (Fin.last l) : ℚ) else 0 := by
  simp only [Finset.sum_filter, Fin.sum_univ_castSucc]

/-- The sum over the generators of the stabilised diagram, split by the new point. -/
theorem sum_generators {N : Type*} [AddCommMonoid N] (e : G × Bool ≃ G') (f : G' → N) :
    ∑ g, f g = ∑ x, (f (e (x, true)) + f (e (x, false))) := by
  rw [← e.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]

/-- A linear map of free modules, entry by entry. -/
theorem map_apply_eq_sum {σ : Type*} {F F' : Type} [Fintype F]
    (f : (F →₀ MvPolynomial σ (ZMod 2)) →ₗ[MvPolynomial σ (ZMod 2)]
      (F' →₀ MvPolynomial σ (ZMod 2))) (c : F →₀ MvPolynomial σ (ZMod 2)) (y : F') :
    f c y = ∑ x, c x * f (Finsupp.single x 1) y := by
  conv_lhs => rw [← Finsupp.univ_sum_single c]
  rw [map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul]

/-- The map `x ↦ x θ`, additive and semilinear along the renaming of the variables. -/
def freeInclusion (e : G × Bool ≃ G') :
    (G →₀ MvPolynomial (Fin l) (ZMod 2)) →+ (G' →₀ MvPolynomial (Fin (l + 1)) (ZMod 2)) :=
  (Finsupp.mapDomain.addMonoidHom fun x => e (x, true)).comp
    (Finsupp.mapRange.addMonoidHom
      (rename Fin.castSucc : MvPolynomial (Fin l) (ZMod 2) →ₐ[ZMod 2]
        MvPolynomial (Fin (l + 1)) (ZMod 2)).toAddMonoidHom)

/-- The map `h`: divide by the new variable and move from `θ` to `θ'`. -/
def freeHomotopy (e : G × Bool ≃ G') (c : G' →₀ MvPolynomial (Fin (l + 1)) (ZMod 2)) :
    G' →₀ MvPolynomial (Fin (l + 1)) (ZMod 2) :=
  ∑ x : G, Finsupp.single (e (x, false))
    ((c (e (x, true))).divMonomial (Finsupp.single (Fin.last l) 1))

omit [Fintype G] [Fintype G'] in
/-- The inclusion at `x θ`. -/
theorem freeInclusion_apply_true (e : G × Bool ≃ G') (a : G →₀ MvPolynomial (Fin l) (ZMod 2))
    (x : G) : freeInclusion e a (e (x, true)) = rename Fin.castSucc (a x) := by
  refine (Finsupp.mapDomain_apply ?_ _ x).trans (by simp)
  exact fun a b h => (Prod.ext_iff.1 (e.injective h)).1

omit [Fintype G] [Fintype G'] in
/-- The inclusion at `x θ'`. -/
theorem freeInclusion_apply_false (e : G × Bool ≃ G') (a : G →₀ MvPolynomial (Fin l) (ZMod 2))
    (x : G) : freeInclusion e a (e (x, false)) = 0 := by
  refine Finsupp.mapDomain_of_notMem_range _ _ ?_
  rintro ⟨y, hy⟩
  simpa using e.injective hy

omit [Fintype G] [Fintype G'] in
/-- The inclusion is semilinear. -/
theorem freeInclusion_smul (e : G × Bool ≃ G') (p : MvPolynomial (Fin l) (ZMod 2))
    (a : G →₀ MvPolynomial (Fin l) (ZMod 2)) :
    freeInclusion e (p • a) = rename Fin.castSucc p • freeInclusion e a := by
  ext g : 1
  obtain ⟨⟨x, b⟩, rfl⟩ := e.surjective g
  cases b <;> simp [freeInclusion_apply_true, freeInclusion_apply_false]

omit [Fintype G] [Fintype G'] in
/-- The inclusion is injective. -/
theorem freeInclusion_injective (e : G × Bool ≃ G') :
    Function.Injective (freeInclusion (l := l) e) := fun a b h => by
  ext x : 1
  refine rename_injective _ (Fin.castSucc_injective l) ?_
  rw [← freeInclusion_apply_true e, h, freeInclusion_apply_true]

omit [Fintype G'] in
/-- The map `h` at `x θ`. -/
theorem freeHomotopy_apply_true (e : G × Bool ≃ G')
    (c : G' →₀ MvPolynomial (Fin (l + 1)) (ZMod 2)) (x : G) :
    freeHomotopy e c (e (x, true)) = 0 := by
  simp only [freeHomotopy, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun y _ => Finsupp.single_eq_of_ne (e.injective.ne (by simp))

omit [Fintype G'] in
/-- The map `h` at `x θ'`. -/
theorem freeHomotopy_apply_false (e : G × Bool ≃ G')
    (c : G' →₀ MvPolynomial (Fin (l + 1)) (ZMod 2)) (x : G) :
    freeHomotopy e c (e (x, false)) =
      (c (e (x, true))).divMonomial (Finsupp.single (Fin.last l) 1) := by
  simp only [freeHomotopy, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single x (fun y _ hy => Finsupp.single_eq_of_ne (e.injective.ne (by
    simp [Ne.symm hy]))) (by simp), Finsupp.single_eq_same]

omit [Fintype G'] in
/-- The map `h` kills the image of the inclusion. -/
theorem freeHomotopy_freeInclusion (e : G × Bool ≃ G')
    (a : G →₀ MvPolynomial (Fin l) (ZMod 2)) : freeHomotopy e (freeInclusion e a) = 0 := by
  ext g m
  obtain ⟨⟨x, b⟩, rfl⟩ := e.surjective g
  cases b
  · rw [freeHomotopy_apply_false, coeff_divMonomial, freeInclusion_apply_true]
    simp only [Finsupp.coe_zero, Pi.zero_apply, coeff_zero]
    by_contra h
    simpa using apply_last_eq_zero_of_rename h
  · simp [freeHomotopy_apply_true]

omit [Fintype G] [Fintype G'] in
/-- A monomial of the image of the inclusion. -/
theorem exists_of_coeff_freeInclusion {e : G × Bool ≃ G'}
    {a : G →₀ MvPolynomial (Fin l) (ZMod 2)} {g : G'} {m : Fin (l + 1) →₀ ℕ}
    (h : coeff m (freeInclusion e a g) ≠ 0) :
    ∃ x m₀, g = e (x, true) ∧ m = Finsupp.mapDomain Fin.castSucc m₀ ∧ coeff m₀ (a x) ≠ 0 := by
  obtain ⟨⟨x, b⟩, rfl⟩ := e.surjective g
  cases b
  · simp [freeInclusion_apply_false] at h
  · rw [freeInclusion_apply_true] at h
    obtain ⟨m₀, rfl, h₀⟩ := coeff_rename_ne_zero _ _ _ h
    exact ⟨x, m₀, rfl, rfl, h₀⟩

/-- The hypotheses on the differential of a free stabilisation: `θ` gives a subcomplex, the
function `r` plus the exponents of the old variables does not decrease and, where `r` is kept, the
constant part on `θ'` is that of the smaller complex and the coefficient from `θ'` to `θ` is the
new variable up to higher weight. -/
structure IsFreeStabilised (e : G × Bool ≃ G') (r : G → ℕ)
    (δ : (G →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
      (G →₀ MvPolynomial (Fin l) (ZMod 2)))
    (δ' : (G' →₀ MvPolynomial (Fin (l + 1)) (ZMod 2)) →ₗ[MvPolynomial (Fin (l + 1)) (ZMod 2)]
      (G' →₀ MvPolynomial (Fin (l + 1)) (ZMod 2))) : Prop where
  /-- The generators at `θ` span a copy of the smaller complex. -/
  map_true : ∀ x, δ' (Finsupp.single (e (x, true)) 1) = freeInclusion e (δ (Finsupp.single x 1))
  /-- The function `r` plus the exponents of the old variables does not decrease. -/
  weight_le : ∀ x y b b' m, coeff m (δ' (Finsupp.single (e (x, b)) 1) (e (y, b'))) ≠ 0 →
    r x ≤ r y + ∑ i : Fin l, m i.castSucc
  /-- The constant part from `θ'` to `θ'`. -/
  constant_false : ∀ x y, r x = r y →
    coeff 0 (δ' (Finsupp.single (e (x, false)) 1) (e (y, false))) =
      coeff 0 (δ (Finsupp.single x 1) y)
  /-- No constant part from `θ'` to `θ`. -/
  constant_true : ∀ x y, r x = r y →
    coeff 0 (δ' (Finsupp.single (e (x, false)) 1) (e (y, true))) = 0
  /-- The new variable from `x θ'` to `x θ`. -/
  linear_self : ∀ x, coeff (Finsupp.single (Fin.last l) 1)
    (δ' (Finsupp.single (e (x, false)) 1) (e (x, true))) = 1
  /-- Only there. -/
  linear_ne : ∀ x y, x ≠ y → r x = r y → coeff (Finsupp.single (Fin.last l) 1)
    (δ' (Finsupp.single (e (x, false)) 1) (e (y, true))) = 0

variable {e : G × Bool ≃ G'} {r : G → ℕ}
  {δ : (G →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
    (G →₀ MvPolynomial (Fin l) (ZMod 2))}
  {δ' : (G' →₀ MvPolynomial (Fin (l + 1)) (ZMod 2)) →ₗ[MvPolynomial (Fin (l + 1)) (ZMod 2)]
    (G' →₀ MvPolynomial (Fin (l + 1)) (ZMod 2))}

omit [Fintype G'] in
/-- The inclusion is a chain map. -/
theorem IsFreeStabilised.map_freeInclusion (h : IsFreeStabilised e r δ δ')
    (a : G →₀ MvPolynomial (Fin l) (ZMod 2)) :
    δ' (freeInclusion e a) = freeInclusion e (δ a) := by
  have hsingle : ∀ x, freeInclusion e (Finsupp.single x (1 : MvPolynomial (Fin l) (ZMod 2))) =
      Finsupp.single (e (x, true)) 1 := fun x => by simp [freeInclusion]
  conv_lhs => rw [← Finsupp.univ_sum_single a]
  conv_rhs => rw [← Finsupp.univ_sum_single a]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finsupp.smul_single_one, freeInclusion_smul, hsingle, map_smul, h.map_true, map_smul δ,
    freeInclusion_smul]

/-- A chain is clean below `p`: its monomials outside the image have weight at least `p`. -/
def IsCleanBelow (e : G × Bool ≃ G') (r : G → ℕ) (p : ℕ)
    (c : G' →₀ MvPolynomial (Fin (l + 1)) (ZMod 2)) : Prop :=
  (∀ x m, exponentWeight m + 2 * r x + 1 < p → coeff m (c (e (x, false))) = 0) ∧
    ∀ x m, m (Fin.last l) ≠ 0 → exponentWeight m + 2 * r x < p → coeff m (c (e (x, true))) = 0

omit [Fintype G] [Fintype G'] in
/-- The coefficient from `θ'` to `θ` gains weight outside the new variable where `r` is kept. -/
theorem IsFreeStabilised.weight_lt (h : IsFreeStabilised e r δ δ') {x y : G}
    {m : Fin (l + 1) →₀ ℕ}
    (hm : coeff m (δ' (Finsupp.single (e (x, false)) 1) (e (y, true))) ≠ 0)
    (hne : ¬ (m = Finsupp.single (Fin.last l) 1 ∧ x = y)) :
    2 * r x + 2 ≤ 2 * r y + exponentWeight m := by
  have h1 := h.weight_le x y false true m hm
  rcases Nat.lt_or_ge (exponentWeight m) 2 with h2 | h2
  · by_cases hr : r x = r y
    · rcases Nat.lt_or_ge (exponentWeight m) 1 with h3 | h3
      · exact absurd (eq_zero_of_exponentWeight_eq_zero (by omega : exponentWeight m = 0) ▸
          h.constant_true x y hr) hm
      · obtain rfl := eq_single_of_exponentWeight_eq_one (by omega : exponentWeight m = 1)
        exact absurd (h.linear_ne x y (fun hxy => hne ⟨rfl, hxy⟩) hr) hm
    · simp only [exponentWeight] at h2 ⊢
      omega
  · simp only [exponentWeight] at h2 ⊢
    omega

/-- **One correction.**  A chain whose image is killed by `h` gains one step of weight. -/
theorem IsFreeStabilised.isCleanBelow_succ (h : IsFreeStabilised e r δ δ') {p : ℕ}
    {c : G' →₀ MvPolynomial (Fin (l + 1)) (ZMod 2)} (hc : IsCleanBelow e r p c)
    (hdc : freeHomotopy e (δ' c) = 0) :
    IsCleanBelow e r (p + 1) (c + δ' (freeHomotopy e c)) := by
  classical
  set L := Finsupp.single (Fin.last l) 1 with hL
  have hLw : exponentWeight L = 1 := exponentWeight_single_last
  have hdh : ∀ g, δ' (freeHomotopy e c) g =
      ∑ x, (c (e (x, true))).divMonomial L * δ' (Finsupp.single (e (x, false)) 1) g := by
    intro g
    rw [map_apply_eq_sum, sum_generators e]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [freeHomotopy_apply_true, freeHomotopy_apply_false, zero_mul, zero_add]
  have hlast : ∀ (x : G) (m₁ : Fin (l + 1) →₀ ℕ), exponentWeight m₁ + 2 * r x + 1 < p →
      coeff (L + m₁) (c (e (x, true))) = 0 := fun x m₁ hm => hc.2 x _ (by simp [hL])
        (by rw [exponentWeight_add, hLw]; omega)
  constructor
  · intro y m hm
    -- the image of `c` at `y θ`, at `L + m`
    have h0 : coeff (L + m) (δ' c (e (y, true))) = 0 := by
      have h1 := congrArg (fun v : G' →₀ MvPolynomial (Fin (l + 1)) (ZMod 2) =>
        coeff m (v (e (y, false)))) hdc
      simpa [freeHomotopy_apply_false, coeff_divMonomial] using h1
    rw [map_apply_eq_sum, sum_generators e, coeff_sum] at h0
    have hA : ∀ x, coeff (L + m) (c (e (x, true)) * δ' (Finsupp.single (e (x, true)) 1)
          (e (y, true))) =
        coeff (L + m) (c (e (x, true))) *
          if r x = r y then coeff 0 (δ (Finsupp.single x 1) y) else 0 := by
      intro x
      rw [coeff_mul, Finset.sum_eq_single (L + m, 0)]
      · have hδ : coeff 0 (δ' (Finsupp.single (e (x, true)) 1) (e (y, true))) =
            coeff 0 (δ (Finsupp.single x 1) y) := by
          rw [h.map_true, freeInclusion_apply_true,
            coeff_rename_mapDomain (f := Fin.castSucc) (Fin.castSucc_injective l) _ 0 |>.symm,
            Finsupp.mapDomain_zero]
        rw [hδ]
        split_ifs with hr
        · rfl
        · by_cases h2 : coeff 0 (δ (Finsupp.single x 1) y) = 0
          · rw [h2]
          · have h3 := h.weight_le x y true true 0 (by rw [hδ]; exact h2)
            simp only [Finsupp.coe_zero, Pi.zero_apply, Finset.sum_const_zero, add_zero] at h3
            rw [hc.2 x (L + m) (by simp [hL]) (by rw [exponentWeight_add, hLw]; omega),
              zero_mul, mul_zero]
      · rintro ⟨m₁, m₂⟩ hmem hne
        rw [Finset.mem_antidiagonal] at hmem
        dsimp only at hmem ⊢
        by_cases h2 : coeff m₂ (δ' (Finsupp.single (e (x, true)) 1) (e (y, true))) = 0
        · rw [h2, mul_zero]
        have hr := h.weight_le x y true true m₂ h2
        rw [h.map_true, freeInclusion_apply_true] at h2
        have hl2 := apply_last_eq_zero_of_rename h2
        have hm2 : m₂ ≠ 0 := fun h' => hne (Prod.ext (by simpa [h'] using hmem) h')
        have hl1 : m₁ (Fin.last l) ≠ 0 := by
          have := DFunLike.congr_fun hmem (Fin.last l)
          simp [hL, hl2] at this
          omega
        have hw := congrArg exponentWeight hmem
        rw [exponentWeight_add, exponentWeight_add, hLw] at hw
        have hpos : exponentWeight m₂ ≠ 0 := fun h' =>
          hm2 (eq_zero_of_exponentWeight_eq_zero h')
        rw [hc.2 x m₁ hl1 (by simp only [exponentWeight] at hw hpos hm ⊢; omega), zero_mul]
      · simp [Finset.mem_antidiagonal]
    have hB : ∀ x, coeff (L + m) (c (e (x, false)) * δ' (Finsupp.single (e (x, false)) 1)
          (e (y, true))) = if x = y then coeff m (c (e (x, false))) else 0 := by
      intro x
      rw [coeff_mul, Finset.sum_eq_single (m, L)]
      · split_ifs with hxy
        · rw [hxy, hL, h.linear_self, mul_one]
        · by_cases h2 : coeff L (δ' (Finsupp.single (e (x, false)) 1) (e (y, true))) = 0
          · rw [h2, mul_zero]
          · have h3 := h.weight_lt h2 fun h' => hxy h'.2
            rw [hLw] at h3
            rw [hc.1 x m (by omega), zero_mul]
      · rintro ⟨m₁, m₂⟩ hmem hne
        rw [Finset.mem_antidiagonal] at hmem
        dsimp only at hmem ⊢
        by_cases h2 : coeff m₂ (δ' (Finsupp.single (e (x, false)) 1) (e (y, true))) = 0
        · rw [h2, mul_zero]
        have h3 := h.weight_lt h2 fun h' => hne (Prod.ext
          (add_right_cancel ((h'.1 ▸ hmem).trans (add_comm _ _))) h'.1)
        have hw := congrArg exponentWeight hmem
        rw [exponentWeight_add, exponentWeight_add, hLw] at hw
        rw [hc.1 x m₁ (by omega), zero_mul]
      · simp [Finset.mem_antidiagonal, add_comm]
    have hC : ∀ x, coeff m ((c (e (x, true))).divMonomial L *
          δ' (Finsupp.single (e (x, false)) 1) (e (y, false))) =
        coeff (L + m) (c (e (x, true))) *
          if r x = r y then coeff 0 (δ (Finsupp.single x 1) y) else 0 := by
      intro x
      rw [coeff_mul, Finset.sum_eq_single (m, 0)]
      · rw [coeff_divMonomial]
        split_ifs with hr
        · rw [h.constant_false x y hr]
        · by_cases h2 : coeff 0 (δ' (Finsupp.single (e (x, false)) 1) (e (y, false))) = 0
          · rw [h2]
          · have h3 := h.weight_le x y false false 0 h2
            simp only [Finsupp.coe_zero, Pi.zero_apply, Finset.sum_const_zero, add_zero] at h3
            rw [hlast x m (by omega), zero_mul, mul_zero]
      · rintro ⟨m₁, m₂⟩ hmem hne
        rw [Finset.mem_antidiagonal] at hmem
        dsimp only at hmem ⊢
        by_cases h2 : coeff m₂ (δ' (Finsupp.single (e (x, false)) 1) (e (y, false))) = 0
        · rw [h2, mul_zero]
        have h3 := h.weight_le x y false false m₂ h2
        have hm2 : m₂ ≠ 0 := fun h' => hne (Prod.ext (by simpa [h'] using hmem) h')
        have hw := congrArg exponentWeight hmem
        rw [exponentWeight_add] at hw
        have hpos : exponentWeight m₂ ≠ 0 := fun h' =>
          hm2 (eq_zero_of_exponentWeight_eq_zero h')
        rw [coeff_divMonomial, hlast x m₁ (by simp only [exponentWeight] at hw hpos hm ⊢; omega),
          zero_mul]
      · simp [Finset.mem_antidiagonal]
    simp only [coeff_add, hA, hB, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      if_true] at h0
    rw [Finsupp.add_apply, coeff_add, hdh, coeff_sum]
    simp only [hC]
    rw [add_comm]
    exact h0
  · intro y m hl hm
    have hLm : L ≤ m := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hl)
    have hC : ∀ x, coeff m ((c (e (x, true))).divMonomial L *
          δ' (Finsupp.single (e (x, false)) 1) (e (y, true))) =
        if x = y then coeff m (c (e (x, true))) else 0 := by
      intro x
      rw [coeff_mul, Finset.sum_eq_single (m - L, L)]
      · rw [coeff_divMonomial, add_tsub_cancel_of_le hLm]
        split_ifs with hxy
        · rw [hxy, hL, h.linear_self, mul_one]
        · by_cases h2 : coeff L (δ' (Finsupp.single (e (x, false)) 1) (e (y, true))) = 0
          · rw [h2, mul_zero]
          · have h3 := h.weight_lt h2 fun h' => hxy h'.2
            rw [hLw] at h3
            rw [hc.2 x m hl (by omega), zero_mul]
      · rintro ⟨m₁, m₂⟩ hmem hne
        rw [Finset.mem_antidiagonal] at hmem
        dsimp only at hmem ⊢
        by_cases h2 : coeff m₂ (δ' (Finsupp.single (e (x, false)) 1) (e (y, true))) = 0
        · rw [h2, mul_zero]
        have h3 := h.weight_lt h2 fun h' => hne (Prod.ext
          (eq_tsub_of_add_eq (h'.1 ▸ hmem)) h'.1)
        have hw := congrArg exponentWeight hmem
        rw [exponentWeight_add] at hw
        rw [coeff_divMonomial, hlast x m₁ (by omega), zero_mul]
      · simp [Finset.mem_antidiagonal, tsub_add_cancel_of_le hLm]
    rw [Finsupp.add_apply, coeff_add, hdh, coeff_sum]
    simp only [hC, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact CharTwo.add_self_eq_zero _

variable {M : G → ℤ} {A : G → ι → ℚ} {M' : G' → ℤ} {A' : G' → ι → ℚ}
  {comp' : Fin (l + 1) → ι}

omit [Fintype G] [Fintype G'] in
/-- The inclusion of a monomial keeps the degree and the level. -/
theorem degree_mapDomain (comp' : Fin (l + 1) → ι) (m₀ : Fin l →₀ ℕ) :
    (∑ i, ((Finsupp.mapDomain Fin.castSucc m₀ : Fin (l + 1) →₀ ℕ) i : ℤ) = ∑ i, (m₀ i : ℤ)) ∧
      ∀ j, ∑ i ∈ Finset.univ.filter (fun i => comp' i = j),
          ((Finsupp.mapDomain Fin.castSucc m₀ : Fin (l + 1) →₀ ℕ) i : ℚ) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin l => comp' i.castSucc = j), (m₀ i : ℚ) := by
  have hl : (Finsupp.mapDomain Fin.castSucc m₀ : Fin (l + 1) →₀ ℕ) (Fin.last l) = 0 :=
    Finsupp.mapDomain_of_notMem_range m₀ _ (fun ⟨i, hi⟩ => Fin.castSucc_ne_last i hi)
  refine ⟨?_, fun j => ?_⟩
  · simp [Fin.sum_univ_castSucc, hl, Finsupp.mapDomain_apply (Fin.castSucc_injective l)]
  · simp [sum_component, hl, Finsupp.mapDomain_apply (Fin.castSucc_injective l)]

omit [Fintype G] [Fintype G'] in
/-- The inclusion keeps the Maslov pieces. -/
theorem freeInclusion_mem_maslovPiece (hM : ∀ x, M' (e (x, true)) = M x) {d : ℤ}
    {a : G →₀ MvPolynomial (Fin l) (ZMod 2)} (ha : a ∈ maslovPiece M d) :
    freeInclusion e a ∈ maslovPiece M' d := by
  rw [mem_maslovPiece_iff] at ha ⊢
  intro g m hm
  obtain ⟨x, m₀, rfl, rfl, h₀⟩ := exists_of_coeff_freeInclusion (mem_support_iff.1 hm)
  rw [hM, (degree_mapDomain (fun _ => ()) m₀).1]
  exact ha x m₀ (mem_support_iff.2 h₀)

omit [Fintype G] [Fintype G'] in
/-- The inclusion keeps and reflects the Alexander levels. -/
theorem freeInclusion_mem_alexanderLevel_iff (hA : ∀ x, A' (e (x, true)) = A x) {s : ι → ℚ}
    {a : G →₀ MvPolynomial (Fin l) (ZMod 2)} :
    freeInclusion e a ∈ alexanderLevel comp' A' s ↔
      a ∈ alexanderLevel (fun i => comp' i.castSucc) A s := by
  rw [mem_alexanderLevel_iff, mem_alexanderLevel_iff]
  refine ⟨fun h x m₀ hm j => ?_, fun h g m hm j => ?_⟩
  · have h1 := h (e (x, true)) (Finsupp.mapDomain Fin.castSucc m₀) (mem_support_iff.2 (by
      rw [freeInclusion_apply_true, coeff_rename_mapDomain _ (Fin.castSucc_injective l)]
      exact mem_support_iff.1 hm)) j
    rwa [hA, (degree_mapDomain comp' m₀).2] at h1
  · obtain ⟨x, m₀, rfl, rfl, h₀⟩ := exists_of_coeff_freeInclusion (mem_support_iff.1 hm)
    rw [hA, (degree_mapDomain comp' m₀).2]
    exact h x m₀ (mem_support_iff.2 h₀) j

omit [Fintype G'] in
/-- The smaller complex of a free stabilisation is a filtered complex. -/
theorem isFilteredComplex_of_freeStabilised (h : IsFreeStabilised e r δ δ')
    (hM : ∀ x, M' (e (x, true)) = M x) (hA : ∀ x, A' (e (x, true)) = A x)
    (hC : Grid.IsFilteredComplex (fun i => Pi.single (comp' i) (1 : ℚ)) (maslovPiece M')
      (alexanderLevel comp' A') δ') :
    Grid.IsFilteredComplex (fun i : Fin l => Pi.single (comp' i.castSucc) (1 : ℚ)) (maslovPiece M)
      (alexanderLevel (fun i => comp' i.castSucc) A) δ := by
  classical
  have hsingle : ∀ x, freeInclusion e (Finsupp.single x (1 : MvPolynomial (Fin l) (ZMod 2))) =
      Finsupp.single (e (x, true)) 1 := fun x => by simp [freeInclusion]
  refine MinusLaws.isFilteredComplex M _ A δ (fun x y m hm => ?_) (fun x y m hm j => ?_) ?_
  · have h1 : (Finsupp.single (e (x, true)) 1 : G' →₀ MvPolynomial (Fin (l + 1)) (ZMod 2)) ∈
        maslovPiece M' (M x) := by
      rw [← hsingle]
      refine freeInclusion_mem_maslovPiece hM (AddSubgroup.subset_closure ⟨x, 0, by simp, ?_⟩)
      simp
    have h2 := mem_maslovPiece_iff.1 (hC.d_mem_grade _ _ h1) (e (y, true))
      (Finsupp.mapDomain Fin.castSucc m) (mem_support_iff.2 (by
        rw [h.map_true, freeInclusion_apply_true,
          coeff_rename_mapDomain _ (Fin.castSucc_injective l)]
        exact mem_support_iff.1 hm))
    rwa [hM, (degree_mapDomain comp' m).1] at h2
  · have h1 : (Finsupp.single (e (x, true)) 1 : G' →₀ MvPolynomial (Fin (l + 1)) (ZMod 2)) ∈
        alexanderLevel comp' A' (A x) := by
      rw [← hsingle, freeInclusion_mem_alexanderLevel_iff hA]
      refine Submodule.subset_span ⟨x, 0, fun j => by simp, ?_⟩
      simp
    have h2 := mem_alexanderLevel_iff.1 (hC.d_mem_level _ _ h1) (e (y, true))
      (Finsupp.mapDomain Fin.castSucc m) (mem_support_iff.2 (by
        rw [h.map_true, freeInclusion_apply_true,
          coeff_rename_mapDomain _ (Fin.castSucc_injective l)]
        exact mem_support_iff.1 hm)) j
    rwa [hA, (degree_mapDomain comp' m).2] at h2
  · refine LinearMap.ext fun a => freeInclusion_injective e ?_
    rw [LinearMap.comp_apply, ← h.map_freeInclusion, ← h.map_freeInclusion, LinearMap.zero_apply,
      map_zero]
    exact LinearMap.congr_fun hC.d_comp_d _

/-- **Chains are moved into the image.**  A chain of a level whose image is killed by `h` differs
from an included chain of that level by a boundary within it. -/
theorem exists_correction (h : IsFreeStabilised e r δ δ')
    (hM' : ∀ x, M' (e (x, false)) = M' (e (x, true)) - 1)
    (hA : ∀ x, A' (e (x, true)) = A x)
    (hA' : ∀ x j, A' (e (x, false)) j ≤
      A' (e (x, true)) j - if comp' (Fin.last l) = j then 1 else 0)
    (hC : Grid.IsFilteredComplex (fun i => Pi.single (comp' i) (1 : ℚ)) (maslovPiece M')
      (alexanderLevel comp' A') δ')
    {s : ι → ℚ} {b : G' →₀ MvPolynomial (Fin (l + 1)) (ZMod 2)}
    (hb : b ∈ alexanderLevel comp' A' s) (hdb : freeHomotopy e (δ' b) = 0) :
    ∃ b' ∈ alexanderLevel comp' A' s, ∃ a ∈ alexanderLevel (fun i => comp' i.castSucc) A s,
      freeInclusion e a = b + δ' b' := by
  classical
  let Q : ℤ → (G' →₀ MvPolynomial (Fin (l + 1)) (ZMod 2)) → Prop := fun d c =>
    ∀ g m, coeff m (c g) ≠ 0 → d ≤ M' g - 2 * ∑ i, (m i : ℤ)
  have hQd : ∀ d c, Q d c → Q (d - 1) (δ' c) := by
    intro d c hc g m hm
    obtain ⟨x, m₁, h₁, m₂, h₂, rfl⟩ :=
      MinusLaws.exists_of_mem_support_map δ' (mem_support_iff.2 hm)
    have hx : (Finsupp.single x 1 : G' →₀ MvPolynomial (Fin (l + 1)) (ZMod 2)) ∈
        maslovPiece M' (M' x) :=
      AddSubgroup.subset_closure ⟨x, 0, by simp, by simp⟩
    have h3 := mem_maslovPiece_iff.1 (hC.d_mem_grade _ _ hx) g m₂ h₂
    have h4 := hc x m₁ (mem_support_iff.1 h₁)
    simp only [Finsupp.add_apply, Nat.cast_add, Finset.sum_add_distrib]
    omega
  have hQh : ∀ d c, Q d c → Q (d + 1) (freeHomotopy e c) := by
    intro d c hc g m hm
    obtain ⟨⟨x, _ | _⟩, rfl⟩ := e.surjective g
    · rw [freeHomotopy_apply_false, coeff_divMonomial] at hm
      have h1 := hc _ _ hm
      simp only [Finsupp.add_apply, Nat.cast_add, Finset.sum_add_distrib] at h1
      have h2 : ∑ i, ((Finsupp.single (Fin.last l) 1 : Fin (l + 1) →₀ ℕ) i : ℤ) = 1 := by
        simp [Fin.sum_univ_castSucc, Fin.castSucc_ne_last]
      rw [hM']
      omega
    · simp [freeHomotopy_apply_true] at hm
  have hLh : ∀ c ∈ alexanderLevel comp' A' s, freeHomotopy e c ∈ alexanderLevel comp' A' s := by
    intro c hc
    rw [mem_alexanderLevel_iff] at hc ⊢
    intro g m hm j
    obtain ⟨⟨x, _ | _⟩, rfl⟩ := e.surjective g
    · rw [mem_support_iff, freeHomotopy_apply_false, coeff_divMonomial] at hm
      have h1 := hc _ _ (mem_support_iff.2 hm) j
      rw [sum_component] at h1 ⊢
      simp only [Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (Fin.castSucc_ne_last _), zero_add, Nat.cast_add,
        Nat.cast_one] at h1
      have h2 := hA' x j
      split_ifs at h1 h2 ⊢ <;> linarith
    · simp [freeHomotopy_apply_true] at hm
  obtain ⟨d, hd⟩ : ∃ d, Q d b := by
    refine ⟨-∑ g, ∑ m ∈ (b g).support, |M' g - 2 * ∑ i, (m i : ℤ)|, fun g m hm => ?_⟩
    have h1 := Finset.single_le_sum (f := fun g => ∑ m ∈ (b g).support,
      |M' g - 2 * ∑ i, (m i : ℤ)|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_univ g)
    have h2 := Finset.single_le_sum (f := fun m : Fin (l + 1) →₀ ℕ =>
      |M' g - 2 * ∑ i, (m i : ℤ)|) (fun _ _ => abs_nonneg _) (mem_support_iff.2 hm)
    have h3 := neg_abs_le (M' g - 2 * ∑ i, (m i : ℤ))
    linarith
  have step : ∀ p : ℕ, ∃ b' ∈ alexanderLevel comp' A' s,
      IsCleanBelow e r p (b + δ' b') ∧ Q d (b + δ' b') := by
    intro p
    induction p with
    | zero => exact ⟨0, zero_mem _, ⟨fun _ _ h => absurd h (Nat.not_lt_zero _),
        fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩, by simpa using hd⟩
    | succ p ih =>
      obtain ⟨b', hb', hp, hq⟩ := ih
      set c := b + δ' b' with hc
      have hcl : c ∈ alexanderLevel comp' A' s := add_mem hb (hC.d_mem_level _ _ hb')
      have hdc : freeHomotopy e (δ' c) = 0 := by
        rw [hc, map_add, show δ' (δ' b') = 0 from LinearMap.congr_fun hC.d_comp_d b', add_zero,
          hdb]
      refine ⟨b' + freeHomotopy e c, add_mem hb' (hLh c hcl), ?_, ?_⟩
      · rw [map_add, ← add_assoc]
        exact h.isCleanBelow_succ hp hdc
      · rw [map_add, ← add_assoc]
        intro g m hm
        rw [Finsupp.add_apply, coeff_add] at hm
        by_cases h1 : coeff m (c g) = 0
        · rw [h1, zero_add] at hm
          simpa using hQd _ _ (hQh _ _ hq) g m hm
        · exact hq g m h1
  set N := 2 * ∑ g, |M' g| + 2 * |d| + 2 * ∑ x, (r x : ℤ) + 2 with hN
  obtain ⟨b', hb', hp, hq⟩ := step N.toNat
  have hbound : ∀ g m (x : G), coeff m ((b + δ' b') g) ≠ 0 →
      exponentWeight m + 2 * r x + 1 < N.toNat := by
    intro g m x hm
    have h1 := hq g m hm
    have h2 := Finset.single_le_sum (f := fun g => |M' g|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ g)
    have h3 := le_abs_self (M' g)
    have h4 := neg_abs_le d
    have h6 := Finset.single_le_sum (f := fun x => (r x : ℤ)) (fun _ _ => Int.natCast_nonneg _)
      (Finset.mem_univ x)
    have h5 : (exponentWeight m : ℤ) + 2 * (r x : ℤ) + 1 < N := by
      simp only [exponentWeight, Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat]
      rw [Fin.sum_univ_castSucc] at h1
      omega
    omega
  have hfalse : ∀ x, (b + δ' b') (e (x, false)) = 0 := fun x => by
    ext m
    by_contra hne
    exact hne (hp.1 x m (hbound _ m x hne))
  choose a ha using fun x => exists_rename_eq (p := (b + δ' b') (e (x, true))) fun m hm => by
    by_contra hne
    exact hm (hp.2 x m hne ((Nat.lt_succ_self _).trans (hbound _ m x hm)))
  have heq : freeInclusion e (Finsupp.equivFunOnFinite.symm a) = b + δ' b' := by
    ext g : 1
    obtain ⟨⟨x, _ | _⟩, rfl⟩ := e.surjective g
    · rw [freeInclusion_apply_false, hfalse]
    · rw [freeInclusion_apply_true]
      exact ha x
  refine ⟨b', hb', _, ?_, heq⟩
  rw [← freeInclusion_mem_alexanderLevel_iff (e := e) hA, heq]
  exact add_mem hb (hC.d_mem_level _ _ hb')

/-- **Free stabilisation.**  The smaller complex is quasi-isomorphic to the stabilised one,
filtered by the levels, the old variables acting as themselves. -/
theorem filteredQuasiIsomorphicAlong_freeStabilised (h : IsFreeStabilised e r δ δ')
    (hM : ∀ x, M' (e (x, true)) = M x) (hM' : ∀ x, M' (e (x, false)) = M' (e (x, true)) - 1)
    (hA : ∀ x, A' (e (x, true)) = A x)
    (hA' : ∀ x j, A' (e (x, false)) j ≤
      A' (e (x, true)) j - if comp' (Fin.last l) = j then 1 else 0)
    (hC : Grid.IsFilteredComplex (fun i => Pi.single (comp' i) (1 : ℚ)) (maslovPiece M')
      (alexanderLevel comp' A') δ') :
    Grid.FilteredQuasiIsomorphicAlong (fun i : Fin l => Pi.single (comp' i.castSucc) (1 : ℚ))
      id Fin.castSucc (maslovPiece M) (alexanderLevel (fun i => comp' i.castSucc) A) δ
      (maslovPiece M') (alexanderLevel comp' A') δ' := by
  refine Grid.FilteredQuasiIsomorphicAlong.of_map (isFilteredComplex_of_freeStabilised h hM hA hC)
    (fun _ => rfl) (freeInclusion e) (fun p a => ?_)
    (fun d a ha => freeInclusion_mem_maslovPiece hM ha)
    (fun s a ha => (freeInclusion_mem_alexanderLevel_iff hA).2 ha)
    (fun a => (h.map_freeInclusion a).symm) (fun s a ha hda hex => ?_) fun s b hb hdb => ?_
  · simp [freeInclusion_smul]
  · obtain ⟨b, hb, hdb⟩ := hex
    obtain ⟨b', hb', a', ha', heq⟩ := exists_correction h hM' hA hA' hC hb
      (by rw [hdb, freeHomotopy_freeInclusion])
    refine ⟨a', ha', freeInclusion_injective e ?_⟩
    rw [← h.map_freeInclusion, heq, map_add,
      show δ' (δ' b') = 0 from LinearMap.congr_fun hC.d_comp_d b', add_zero, hdb]
  · obtain ⟨b', hb', a, ha, heq⟩ := exists_correction h hM' hA hA' hC hb
      (by rw [hdb]; ext g m; simp [freeHomotopy])
    refine ⟨a, ha, freeInclusion_injective e ?_, b', hb', by rw [heq]; abel⟩
    rw [← h.map_freeInclusion, heq, map_add, hdb,
      show δ' (δ' b') = 0 from LinearMap.congr_fun hC.d_comp_d b', add_zero, map_zero]

end FloerAnalysis.Link
