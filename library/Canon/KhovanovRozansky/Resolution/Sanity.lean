import Canon.KhovanovRozansky.Resolution
import Canon.MatrixFactorization.Cohomology
import Canon.MatrixFactorization.Tensor
import Canon.MatrixFactorization.Koszul.Sanity
import Canon.MatrixFactorization.Tensor.Sanity
import Canon.MatrixFactorization.Cohomology.Sanity
import Canon.MatrixFactorization.Functors
import Canon.MatrixFactorization.Restrict
import Canon.Topology.Knot.KhovanovRozansky.Basic
import Canon.Lemmas.MatrixFactorization.Computations
import Canon.Lemmas.MatrixFactorization.BaseChangeIso
import Canon.Lemmas.MatrixFactorization.Rename
import Canon.Lemmas.KhovanovRozansky.TruncatedPolynomialGrading
import Canon.Lemmas.KhovanovRozansky.TwoValues
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.Algebra.DualNumber

/-!
# Tests for the factorizations of an arc, of a circle and of the resolutions of a crossing

The factorization of an arc from `j` to `i` has the form `R → R{1 - n} → R` with the maps `π_{ij}`
and `xᵢ - xⱼ`; its cohomology is of dimension one in each parity, and the multiplications by `xᵢ`
and by `xⱼ` are homotopic on it. Reversing the arc changes the sign of the second map, and an arc
closed up at one mark has the maps `(n + 1) xᵢⁿ` and `0`. The factorization of a circle has `n`
odd basis elements, of the degrees `1 - n, 3 - n, …, n - 1`, and zero differential; its space is
the algebra `ℚ[X]/(Xⁿ)`, with `1` in degree `1 - n` and each power of `X` two degrees above the
previous one; it has the cohomology of the arc closed up at one mark, it agrees with the other copy of the circle's
complex in the library, and for `n ≥ 1` it is not isomorphic in the homotopy category to its shift.
The factor of a loop next to other marks is this complex with the scalars extended. The factorization of the oriented resolution has the matrices and degrees
of the source, the variables at the two ends of each of its arcs act on it by homotopic maps, and
it is isomorphic to the tensor product of the factorizations of its two arcs. The factorization of
the wide edge has the matrices and degrees of the source; the multiplications by `x₁ + x₂` and by
`x₃ + x₄`, and those by `x₁ x₂` and by `x₃ x₄`, are homotopic on it, and it does not distinguish
its two outgoing marks nor its two incoming ones, where the oriented resolution does. For `n ≥ 2`
the factorizations of the two resolutions are not isomorphic in the homotopy category. For
`n = 2` and `n = 3` the coefficients `u₁`, `u₂` are computed, and there are maps `χ₀`, `χ₁` of
degree `1` between the two resolutions with both composites homotopic to the multiplication by
`x₁ - x₃`, which is not nullhomotopic for `n = 2`.
-/

namespace KhovanovRozansky

section

open CategoryTheory MatrixFactorization

variable {ι : Type}

/-- Value. The factorization of an arc from `j` to `i` has the form `R → R{1 - n} → R`: an even
basis element `g₀` of degree `0` and an odd one `g₁` of degree `1 - n`, and no others; the
differential takes `g₀` to `π_{ij} g₁`, where `π_{ij} = ∑ₖ xᵢᵏ xⱼⁿ⁻ᵏ`, and `g₁` to
`(xᵢ - xⱼ) g₀`. -/
theorem arcFactorization_form (n : ℕ) (i j : ι) :
    let K := arcFactorizationB n i j
    let x : MvPolynomial ι ℚ := MvPolynomial.X i
    let y : MvPolynomial ι ℚ := MvPolynomial.X j
    ∃ g₀ g₁ : K.Gen,
      (∀ g, g = g₀ ∨ g = g₁) ∧ K.parity g₀ = 0 ∧ K.parity g₁ = 1 ∧
      K.deg g₀ = 0 ∧ K.deg g₁ = 1 - n ∧
      K.d (K.basis g₀) = (∑ k ∈ Finset.range (n + 1), x ^ k * y ^ (n - k)) • K.basis g₁ ∧
      K.d (K.basis g₁) = (x - y) • K.basis g₀ := by
  intro _ _ _
  show ∃ g₀ g₁ : (arcFactorizationB n i j).Gen,
      (∀ g, g = g₀ ∨ g = g₁) ∧
      (arcFactorizationB n i j).parity g₀ = 0 ∧ (arcFactorizationB n i j).parity g₁ = 1 ∧
      (arcFactorizationB n i j).deg g₀ = 0 ∧ (arcFactorizationB n i j).deg g₁ = 1 - n ∧
      (arcFactorizationB n i j).d ((arcFactorizationB n i j).basis g₀)
        = (∑ k ∈ Finset.range (n + 1),
            (MvPolynomial.X i : MvPolynomial ι ℚ) ^ k * MvPolynomial.X j ^ (n - k))
          • (arcFactorizationB n i j).basis g₁ ∧
      (arcFactorizationB n i j).d ((arcFactorizationB n i j).basis g₁)
        = (MvPolynomial.X i - MvPolynomial.X j : MvPolynomial ι ℚ)
          • (arcFactorizationB n i j).basis g₀
  obtain ⟨g₀, g₁, hall, hp0, hp1, hd0, hd1, h0, h1⟩ :=
    koszul_form n (arcPoly n (MvPolynomial.X i) (MvPolynomial.X j))
      (MvPolynomial.X i - MvPolynomial.X j : MvPolynomial ι ℚ) (2 * n)
      (hasDegree_arcPoly n (HasDegree.X i) (HasDegree.X j))
      (((HasDegree.X i).sub (HasDegree.X j)).congr (by ring))
  exact ⟨g₀, g₁, hall, hp0, hp1, hd0, hd1.trans (by ring), h0, h1⟩

/-- The polynomial `π_{ij}` has no constant term when `n ≥ 1`. -/
theorem constantCoeff_arcPoly (n : ℕ) (hn : 1 ≤ n) (i j : ι) :
    MvPolynomial.constantCoeff (∑ k ∈ Finset.range (n + 1),
      (MvPolynomial.X i : MvPolynomial ι ℚ) ^ k * MvPolynomial.X j ^ (n - k)) = 0 := by
  rw [map_sum]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [map_mul, map_pow, map_pow, MvPolynomial.constantCoeff_X, MvPolynomial.constantCoeff_X]
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h
    rw [Nat.sub_zero, pow_zero, one_mul, zero_pow (by omega)]
  · rw [zero_pow (by omega), zero_mul]

/-- Value. For `n ≥ 1` the cohomology of the factorization of an arc is of dimension one in even
parity and degree `0`, of dimension one in odd parity and degree `1 - n`, and zero elsewhere. -/
theorem finrank_cohomology_arcFactorization (n : ℕ) (hn : 1 ≤ n) (i j : ι) (ε : ZMod 2) (k : ℤ) :
    Module.finrank ℚ ((arcFactorizationB n i j).cohomology ε k)
      = if (ε = 0 ∧ k = 0) ∨ (ε = 1 ∧ k = 1 - n) then 1 else 0 := by
  obtain ⟨g₀, g₁, hall, hp0, hp1, hd0, hd1, h0, h1⟩ := arcFactorization_form n i j
  have hne : g₀ ≠ g₁ := fun h => absurd (hp0.symm.trans (h ▸ hp1)) (by decide)
  rw [GradedFactorization.finrank_cohomology_of_two _ g₀ g₁ hne hall _ _ h0 h1
    (constantCoeff_arcPoly n hn i j) (by simp), hp0, hp1, hd0, hd1]
  have h01 : ¬ ((0 : ZMod 2) = 1) := by decide
  have h10 : ¬ ((1 : ZMod 2) = 0) := by decide
  rcases (show ε = 0 ∨ ε = 1 by revert ε; decide) with rfl | rfl
  · by_cases hk : k = 0
    · simp [hk, h01]
    · simp [hk, h01, eq_comm]
  · by_cases hk : k = 1 - n
    · simp [hk, h10]
    · simp [hk, h10, eq_comm]

/-- Value. For `n = 0` the map `π_{ij}` is the identity and the factorization of an arc has no
cohomology. -/
theorem subsingleton_cohomology_arcFactorization_zero (i j : ι) (ε : ZMod 2) (k : ℤ) :
    Subsingleton ((arcFactorizationB 0 i j).cohomology ε k) := by
  obtain ⟨g₀, g₁, hall, hp0, hp1, hd0, hd1, h0, h1⟩ := arcFactorization_form 0 i j
  have hne : g₀ ≠ g₁ := fun h => absurd (hp0.symm.trans (h ▸ hp1)) (by decide)
  exact GradedFactorization.subsingleton_cohomology_of_two _ g₀ g₁ hne hall _ h0 (by simp) ε k

/-- In a factorization with two basis elements, an even one `g₀` that the differential takes to
`a` times an odd one `g₁`, itself taken to `c` times `g₀`, multiplication by `c` is `h d + d h`
for the map `h` that takes `g₀` to `g₁` and `g₁` to zero; this map reverses parity and has degree
`-(n + 1)` once the degrees of its source are raised by `m = deg g₁ - deg g₀ + n + 1`. -/
theorem exists_homotopy_smul_of_two {n : ℕ} {w : MvPolynomial ι ℚ} (M : GradedFactorization ι n w)
    (g₀ g₁ : M.Gen) (hall : ∀ g, g = g₀ ∨ g = g₁) (hp0 : M.parity g₀ = 0) (hp1 : M.parity g₁ = 1)
    (a c : MvPolynomial ι ℚ) (h0 : M.d (M.basis g₀) = a • M.basis g₁)
    (h1 : M.d (M.basis g₁) = c • M.basis g₀) (m : ℤ) (hm : M.deg g₁ = M.deg g₀ + m - (n + 1)) :
    ∃ h : M.carrier →ₗ[MvPolynomial ι ℚ] M.carrier,
      IsGradedMap M.basis M.parity (fun g => M.deg g + m) M.basis M.parity M.deg h 1 (-(n + 1)) ∧
      ∀ x, c • x = h (M.d x) + M.d (h x) := by
  classical
  have hne : g₁ ≠ g₀ := fun h => by
    rw [h, hp0] at hp1
    exact absurd hp1 (by decide)
  have hh0 : M.basis.constr (MvPolynomial ι ℚ) (fun g => if g = g₀ then M.basis g₁ else 0)
      (M.basis g₀) = M.basis g₁ := by
    rw [Module.Basis.constr_basis, if_pos rfl]
  have hh1 : M.basis.constr (MvPolynomial ι ℚ) (fun g => if g = g₀ then M.basis g₁ else 0)
      (M.basis g₁) = 0 := by
    rw [Module.Basis.constr_basis, if_neg hne]
  refine ⟨M.basis.constr (MvPolynomial ι ℚ) (fun g => if g = g₀ then M.basis g₁ else 0), ?_, ?_⟩
  · intro g g'
    rcases hall g with hg | hg
    · rw [hg, hh0, Module.Basis.repr_self]
      rcases hall g' with hg' | hg'
      · rw [hg', Finsupp.single_eq_of_ne hne.symm]
        exact ⟨fun _ => rfl, HasDegree.zero _⟩
      · rw [hg', Finsupp.single_eq_same]
        refine ⟨fun h => absurd (by rw [hp0, hp1, zero_add]) h, HasDegree.one.congr ?_⟩
        rw [hm]
        ring
    · rw [hg, hh1, map_zero]
      exact ⟨fun _ => rfl, HasDegree.zero _⟩
  · have key : c • (LinearMap.id : M.carrier →ₗ[MvPolynomial ι ℚ] M.carrier)
        = M.basis.constr (MvPolynomial ι ℚ) (fun g => if g = g₀ then M.basis g₁ else 0) ∘ₗ M.d
          + M.d ∘ₗ M.basis.constr (MvPolynomial ι ℚ)
            (fun g => if g = g₀ then M.basis g₁ else 0) := by
      refine M.basis.ext fun g => ?_
      rw [LinearMap.smul_apply, LinearMap.id_apply, LinearMap.add_apply, LinearMap.comp_apply,
        LinearMap.comp_apply]
      rcases hall g with hg | hg
      · rw [hg, h0, map_smul, hh1, smul_zero, zero_add, hh0, h1]
      · rw [hg, h1, map_smul, hh0, hh1, map_zero, add_zero]
    intro x
    exact LinearMap.congr_fun key x

/-- Property. On the factorization of an arc the multiplications by the variables at its two
ends, homomorphisms from `L{2}` to `L`, are homotopic. -/
theorem homotopic_X_smul_arcFactorization (n : ℕ) (i j : ι)
    (f g : (arcFactorizationB n i j).gradingShift 2 ⟶ arcFactorizationB n i j)
    (hf : ∀ x : (arcFactorizationB n i j).carrier,
      f.1 x = (MvPolynomial.X i : MvPolynomial ι ℚ) • x)
    (hg : ∀ x : (arcFactorizationB n i j).carrier,
      g.1 x = (MvPolynomial.X j : MvPolynomial ι ℚ) • x) :
    GradedFactorization.Homotopic f g := by
  obtain ⟨g₀, g₁, hall, hp0, hp1, hd0, hd1, h0, h1⟩ := arcFactorization_form n i j
  obtain ⟨h, hgr, he⟩ := exists_homotopy_smul_of_two (arcFactorizationB n i j) g₀ g₁ hall hp0 hp1
    _ _ h0 h1 2 (by rw [hd0, hd1]; ring)
  refine ⟨h, hgr, LinearMap.ext fun x => ?_⟩
  have e1 : (f.1 - g.1) x
      = (MvPolynomial.X i - MvPolynomial.X j : MvPolynomial ι ℚ)
        • (x : (arcFactorizationB n i j).carrier) := by
    rw [LinearMap.sub_apply, hf x, hg x]
    exact (sub_smul _ _ _).symm
  exact e1.trans (he x)

/-- Value. The cohomology of the factor of a loop is of dimension one in odd parity and each of
the degrees `1 - n, 3 - n, …, n - 1`, and zero elsewhere, whatever the other variables are. -/
theorem finrank_cohomology_loopFactor (ι : Type) (n : ℕ) (ε : ZMod 2) (j : ℤ) :
    Module.finrank ℚ ((loopFactor ι n).cohomology ε j)
      = if ε = 1 ∧ ∃ i : Fin n, j = 2 * (i : ℤ) + 1 - n then 1 else 0 := by
  classical
  have h := finrank_cohomology_zeroDifferential ι n (Fin n) (fun _ => 1)
    (fun i => 2 * (i : ℤ) + 1 - n) ε j
  refine h.trans ?_
  rw [GradedFactorization.natCard_subtype_eq_ite]
  · refine if_congr ⟨?_, ?_⟩ rfl rfl
    · rintro ⟨i, h1, h2⟩
      exact ⟨h1.symm, i, h2.symm⟩
    · rintro ⟨h1, i, h2⟩
      exact ⟨i, h1.symm, h2.symm⟩
  · rintro a b ⟨-, ha⟩ ⟨-, hb⟩
    refine Fin.ext ?_
    have ha' : 2 * ((a : ℕ) : ℤ) + 1 - n = j := ha
    have hb' : 2 * ((b : ℕ) : ℤ) + 1 - n = j := hb
    omega

/-- Value. The cohomology of the factorization of a circle is of dimension one in odd parity and
each of the degrees `1 - n, 3 - n, …, n - 1`, and zero elsewhere. -/
theorem finrank_cohomology_circleFactorization (n : ℕ) (ε : ZMod 2) (j : ℤ) :
    Module.finrank ℚ ((circleFactorizationB n).cohomology ε j)
      = if ε = 1 ∧ ∃ i : Fin n, j = 2 * (i : ℤ) + 1 - n then 1 else 0 :=
  finrank_cohomology_loopFactor Empty n ε j

/-- Example. For `n = 2` the cohomology of the factorization of a circle is of dimension one in
odd parity and the degrees `-1` and `1`, and vanishes in degree `0`. -/
theorem finrank_cohomology_circleFactorization_two :
    Module.finrank ℚ ((circleFactorizationB 2).cohomology 1 (-1)) = 1
      ∧ Module.finrank ℚ ((circleFactorizationB 2).cohomology 1 1) = 1
      ∧ Module.finrank ℚ ((circleFactorizationB 2).cohomology 1 0) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [finrank_cohomology_circleFactorization, if_pos ⟨rfl, 0, by norm_num⟩]
  · rw [finrank_cohomology_circleFactorization, if_pos ⟨rfl, 1, by norm_num⟩]
  · rw [finrank_cohomology_circleFactorization, if_neg]
    rintro ⟨-, i, hi⟩
    have hi' : (0 : ℤ) = 2 * ((i : ℕ) : ℤ) + 1 - 2 := hi
    omega

/-- Example. An arc closed up into a circle with one mark: the factorization of an arc whose two
ends are one mark, regarded over the rational numbers, has the cohomology of the factorization
of a circle: of dimension one in odd parity and each of the degrees `1 - n, 3 - n, …, n - 1`, and
zero elsewhere. -/
theorem finrank_cohomology_restrict_arcFactorization_self (n : ℕ)
    (h : (MvPolynomial.X () ^ (n + 1) - MvPolynomial.X () ^ (n + 1) : MvPolynomial Unit ℚ)
      = MvPolynomial.rename (Empty.elim : Empty → Unit) 0) (ε : ZMod 2) (j : ℤ) :
    Module.finrank ℚ ((((arcFactorizationB n () ()).ofEq h).restrict Empty.elim
        (fun a => a.elim)).cohomology ε j)
      = Module.finrank ℚ ((circleFactorizationB n).cohomology ε j) := by
  have hsum : arcPoly n (MvPolynomial.X () : MvPolynomial Unit ℚ) (MvPolynomial.X ())
      = MvPolynomial.C ((n : ℚ) + 1) * MvPolynomial.X () ^ n := by
    unfold arcPoly
    rw [Finset.sum_congr rfl (fun k hk => by
      rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp
  have h0 : ((arcFactorizationB n () ()).ofEq h).d
      (((arcFactorizationB n () ()).ofEq h).basis (0 : Fin 2))
      = (MvPolynomial.C ((n : ℚ) + 1) * MvPolynomial.X () ^ n : MvPolynomial Unit ℚ)
        • ((arcFactorizationB n () ()).ofEq h).basis (1 : Fin 2) := by
    rw [← hsum]
    show Matrix.toLin' !![0, (MvPolynomial.X () - MvPolynomial.X () : MvPolynomial Unit ℚ);
        arcPoly n (MvPolynomial.X ()) (MvPolynomial.X ()), 0]
        (Pi.basisFun (MvPolynomial Unit ℚ) (Fin 2) 0)
      = arcPoly n (MvPolynomial.X () : MvPolynomial Unit ℚ) (MvPolynomial.X ())
        • Pi.basisFun (MvPolynomial Unit ℚ) (Fin 2) 1
    funext i
    fin_cases i <;> simp [Matrix.toLin'_apply, Matrix.mulVec]
  have h1 : ((arcFactorizationB n () ()).ofEq h).d
      (((arcFactorizationB n () ()).ofEq h).basis (1 : Fin 2)) = 0 := by
    show Matrix.toLin' !![0, (MvPolynomial.X () - MvPolynomial.X () : MvPolynomial Unit ℚ);
        arcPoly n (MvPolynomial.X ()) (MvPolynomial.X ()), 0]
        (Pi.basisFun (MvPolynomial Unit ℚ) (Fin 2) 1) = 0
    funext i
    fin_cases i <;> simp [Matrix.toLin'_apply, Matrix.mulVec]
  have hne : (0 : Fin 2) ≠ 1 := by decide
  have hall : ∀ g : Fin 2, g = 0 ∨ g = 1 := by decide
  have hc : (n : ℚ) + 1 ≠ 0 := by positivity
  have key := GradedFactorization.finrank_cohomology_restrict_of_two (w := 0)
    ((arcFactorizationB n () ()).ofEq h) (fun a => a.elim) (0 : Fin 2) (1 : Fin 2) hne hall
    ((n : ℚ) + 1) hc n h0 h1 ε j
  rw [key, finrank_cohomology_circleFactorization]
  have hp : ((arcFactorizationB n () ()).ofEq h).parity (1 : Fin 2) = 1 := rfl
  have hd : ((arcFactorizationB n () ()).ofEq h).deg (1 : Fin 2) = n + 1 - 2 * n := rfl
  rw [hp, hd]
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro ⟨h1, i, hi, h2⟩
    exact ⟨h1.symm, ⟨i, hi⟩, by rw [h2]; simp only []; ring⟩
  · rintro ⟨h1, i, h2⟩
    exact ⟨h1.symm, i, i.2, by rw [h2]; ring⟩

/-- Value. The factorization of the oriented resolution of a crossing has two even basis elements,
of degrees `0` and `2 - 2 n`, and two odd ones, both of degree `1 - n`. -/
theorem resolutionZero_parity_deg (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    (resolutionZero n i₁ i₂ i₃ i₄).parity (Sum.inl 0) = 0
      ∧ (resolutionZero n i₁ i₂ i₃ i₄).deg (Sum.inl 0) = 0
      ∧ (resolutionZero n i₁ i₂ i₃ i₄).parity (Sum.inl 1) = 0
      ∧ (resolutionZero n i₁ i₂ i₃ i₄).deg (Sum.inl 1) = 2 - 2 * n
      ∧ (resolutionZero n i₁ i₂ i₃ i₄).parity (Sum.inr 0) = 1
      ∧ (resolutionZero n i₁ i₂ i₃ i₄).deg (Sum.inr 0) = 1 - n
      ∧ (resolutionZero n i₁ i₂ i₃ i₄).parity (Sum.inr 1) = 1
      ∧ (resolutionZero n i₁ i₂ i₃ i₄).deg (Sum.inr 1) = 1 - n :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Value. The differential of the factorization of the oriented resolution on its basis
`1, ab, a, b`: the columns of the matrices `P₀ = (π₁₄, x₂ - x₃; π₂₃, x₄ - x₁)` and
`P₁ = (x₁ - x₄, x₂ - x₃; π₂₃, -π₁₄)`, where `π_{ij} = ∑ₖ xᵢᵏ xⱼⁿ⁻ᵏ`. -/
theorem resolutionZero_d (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    let x₁ : MvPolynomial ι ℚ := MvPolynomial.X i₁
    let x₂ : MvPolynomial ι ℚ := MvPolynomial.X i₂
    let x₃ : MvPolynomial ι ℚ := MvPolynomial.X i₃
    let x₄ : MvPolynomial ι ℚ := MvPolynomial.X i₄
    let π₁₄ := ∑ k ∈ Finset.range (n + 1), x₁ ^ k * x₄ ^ (n - k)
    let π₂₃ := ∑ k ∈ Finset.range (n + 1), x₂ ^ k * x₃ ^ (n - k)
    let C := resolutionZero n i₁ i₂ i₃ i₄
    let B := C.basis
    C.d (B (Sum.inl 0)) = π₁₄ • B (Sum.inr 0) + π₂₃ • B (Sum.inr 1)
      ∧ C.d (B (Sum.inl 1)) = (x₂ - x₃) • B (Sum.inr 0) + (x₄ - x₁) • B (Sum.inr 1)
      ∧ C.d (B (Sum.inr 0)) = (x₁ - x₄) • B (Sum.inl 0) + π₂₃ • B (Sum.inl 1)
      ∧ C.d (B (Sum.inr 1)) = (x₂ - x₃) • B (Sum.inl 0) - π₁₄ • B (Sum.inl 1) := by
  intro _ _ _ _ _ _ _ _
  show (resolutionZero n i₁ i₂ i₃ i₄).d ((resolutionZero n i₁ i₂ i₃ i₄).basis (Sum.inl 0))
        = (∑ k ∈ Finset.range (n + 1),
            (MvPolynomial.X i₁ : MvPolynomial ι ℚ) ^ k * MvPolynomial.X i₄ ^ (n - k))
            • (resolutionZero n i₁ i₂ i₃ i₄).basis (Sum.inr 0)
          + (∑ k ∈ Finset.range (n + 1),
            (MvPolynomial.X i₂ : MvPolynomial ι ℚ) ^ k * MvPolynomial.X i₃ ^ (n - k))
            • (resolutionZero n i₁ i₂ i₃ i₄).basis (Sum.inr 1)
      ∧ (resolutionZero n i₁ i₂ i₃ i₄).d ((resolutionZero n i₁ i₂ i₃ i₄).basis (Sum.inl 1))
        = (MvPolynomial.X i₂ - MvPolynomial.X i₃ : MvPolynomial ι ℚ)
            • (resolutionZero n i₁ i₂ i₃ i₄).basis (Sum.inr 0)
          + (MvPolynomial.X i₄ - MvPolynomial.X i₁ : MvPolynomial ι ℚ)
            • (resolutionZero n i₁ i₂ i₃ i₄).basis (Sum.inr 1)
      ∧ (resolutionZero n i₁ i₂ i₃ i₄).d ((resolutionZero n i₁ i₂ i₃ i₄).basis (Sum.inr 0))
        = (MvPolynomial.X i₁ - MvPolynomial.X i₄ : MvPolynomial ι ℚ)
            • (resolutionZero n i₁ i₂ i₃ i₄).basis (Sum.inl 0)
          + (∑ k ∈ Finset.range (n + 1),
            (MvPolynomial.X i₂ : MvPolynomial ι ℚ) ^ k * MvPolynomial.X i₃ ^ (n - k))
            • (resolutionZero n i₁ i₂ i₃ i₄).basis (Sum.inl 1)
      ∧ (resolutionZero n i₁ i₂ i₃ i₄).d ((resolutionZero n i₁ i₂ i₃ i₄).basis (Sum.inr 1))
        = (MvPolynomial.X i₂ - MvPolynomial.X i₃ : MvPolynomial ι ℚ)
            • (resolutionZero n i₁ i₂ i₃ i₄).basis (Sum.inl 0)
          - (∑ k ∈ Finset.range (n + 1),
            (MvPolynomial.X i₁ : MvPolynomial ι ℚ) ^ k * MvPolynomial.X i₄ ^ (n - k))
            • (resolutionZero n i₁ i₂ i₃ i₄).basis (Sum.inl 1)
  have hM : ∀ (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (MvPolynomial ι ℚ)) (g : Fin 2 ⊕ Fin 2),
      Matrix.toLin' A (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2) g) = fun h => A h g := by
    intro A g
    rw [Matrix.toLin'_apply, Pi.basisFun_apply, Matrix.mulVec_single_one]
    rfl
  obtain ⟨P, hP⟩ : ∃ P : Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ)
      × Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ),
      P = resolutionZeroMatrices n (MvPolynomial.X i₁) (MvPolynomial.X i₂) (MvPolynomial.X i₃)
        (MvPolynomial.X i₄) := ⟨_, rfl⟩
  have h0 : Matrix.toLin' (Matrix.fromBlocks 0 P.2 P.1 0)
      (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2) (Sum.inl 0))
      = arcPoly n (MvPolynomial.X i₁ : MvPolynomial ι ℚ) (MvPolynomial.X i₄)
          • Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2) (Sum.inr 0)
        + arcPoly n (MvPolynomial.X i₂ : MvPolynomial ι ℚ) (MvPolynomial.X i₃)
          • Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2) (Sum.inr 1) := by
    rw [hM, hP]
    funext h
    rcases h with h | h <;> fin_cases h <;> simp [resolutionZeroMatrices, Pi.basisFun_apply]
  have h1 : Matrix.toLin' (Matrix.fromBlocks 0 P.2 P.1 0)
      (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2) (Sum.inl 1))
      = (MvPolynomial.X i₂ - MvPolynomial.X i₃ : MvPolynomial ι ℚ)
          • Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2) (Sum.inr 0)
        + (MvPolynomial.X i₄ - MvPolynomial.X i₁ : MvPolynomial ι ℚ)
          • Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2) (Sum.inr 1) := by
    rw [hM, hP]
    funext h
    rcases h with h | h <;> fin_cases h <;> simp [resolutionZeroMatrices, Pi.basisFun_apply]
  have h2 : Matrix.toLin' (Matrix.fromBlocks 0 P.2 P.1 0)
      (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2) (Sum.inr 0))
      = (MvPolynomial.X i₁ - MvPolynomial.X i₄ : MvPolynomial ι ℚ)
          • Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2) (Sum.inl 0)
        + arcPoly n (MvPolynomial.X i₂ : MvPolynomial ι ℚ) (MvPolynomial.X i₃)
          • Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2) (Sum.inl 1) := by
    rw [hM, hP]
    funext h
    rcases h with h | h <;> fin_cases h <;> simp [resolutionZeroMatrices, Pi.basisFun_apply]
  have h3 : Matrix.toLin' (Matrix.fromBlocks 0 P.2 P.1 0)
      (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2) (Sum.inr 1))
      = (MvPolynomial.X i₂ - MvPolynomial.X i₃ : MvPolynomial ι ℚ)
          • Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2) (Sum.inl 0)
        - arcPoly n (MvPolynomial.X i₁ : MvPolynomial ι ℚ) (MvPolynomial.X i₄)
          • Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2) (Sum.inl 1) := by
    rw [hM, hP]
    funext h
    rcases h with h | h <;> fin_cases h <;> simp [resolutionZeroMatrices, Pi.basisFun_apply]
  subst hP
  exact ⟨h0, h1, h2, h3⟩

/-- For block antidiagonal maps `h` and `d`, the multiplication by `c` is `h d + d h` as soon as
this holds for the blocks. -/
theorem smul_id_eq_toLin'_fromBlocks_homotopy {R : Type} [CommRing R] (c : R)
    (H₀ H₁ D₀ D₁ : Matrix (Fin 2) (Fin 2) R)
    (h₀ : c • (1 : Matrix (Fin 2) (Fin 2) R) = H₁ * D₀ + D₁ * H₀)
    (h₁ : c • (1 : Matrix (Fin 2) (Fin 2) R) = H₀ * D₁ + D₀ * H₁) :
    c • (LinearMap.id : (Fin 2 ⊕ Fin 2 → R) →ₗ[R] (Fin 2 ⊕ Fin 2 → R))
      = Matrix.toLin' (Matrix.fromBlocks 0 H₁ H₀ 0) ∘ₗ Matrix.toLin' (Matrix.fromBlocks 0 D₁ D₀ 0)
        + Matrix.toLin' (Matrix.fromBlocks 0 D₁ D₀ 0)
          ∘ₗ Matrix.toLin' (Matrix.fromBlocks 0 H₁ H₀ 0) := by
  have e : c • (LinearMap.id : (Fin 2 ⊕ Fin 2 → R) →ₗ[R] (Fin 2 ⊕ Fin 2 → R))
      = Matrix.toLin' (Matrix.fromBlocks (H₁ * D₀ + D₁ * H₀) 0 0 (H₀ * D₁ + D₀ * H₁)) := by
    rw [← h₀, ← h₁, ← Matrix.toLin'_one, ← map_smul, ← Matrix.fromBlocks_one,
      Matrix.fromBlocks_smul, smul_zero]
  rw [e, ← Matrix.toLin'_mul, ← Matrix.toLin'_mul, ← map_add, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
  simp

/-- Property. On the factorization of the oriented resolution the multiplications by the
variables at the two ends of the arc from `i₄` to `i₁` are homotopic: the multiplication by
`x₁ - x₄` is `h d + d h` for a map `h` that reverses parity and has degree `1 - n`. -/
theorem resolutionZero_X_sub_X_smul_eq_homotopy_left (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    ∃ h : (resolutionZero n i₁ i₂ i₃ i₄).carrier
        →ₗ[MvPolynomial ι ℚ] (resolutionZero n i₁ i₂ i₃ i₄).carrier,
      IsGradedMap (resolutionZero n i₁ i₂ i₃ i₄).basis (resolutionZero n i₁ i₂ i₃ i₄).parity
          (resolutionZero n i₁ i₂ i₃ i₄).deg (resolutionZero n i₁ i₂ i₃ i₄).basis
          (resolutionZero n i₁ i₂ i₃ i₄).parity (resolutionZero n i₁ i₂ i₃ i₄).deg h 1 (1 - n)
        ∧ (MvPolynomial.X i₁ - MvPolynomial.X i₄ : MvPolynomial ι ℚ) • (LinearMap.id :
              (resolutionZero n i₁ i₂ i₃ i₄).carrier
                →ₗ[MvPolynomial ι ℚ] (resolutionZero n i₁ i₂ i₃ i₄).carrier)
          = h ∘ₗ (resolutionZero n i₁ i₂ i₃ i₄).d + (resolutionZero n i₁ i₂ i₃ i₄).d ∘ₗ h := by
  refine ⟨Matrix.toLin' (Matrix.fromBlocks 0 !![0, 0; 0, -1] !![1, 0; 0, 0] 0), ?_, ?_⟩
  · show IsGradedMap (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2))
      (Sum.elim (fun _ => 0) (fun _ => 1)) (Sum.elim ![0, 2 - 2 * (n : ℤ)] ![1 - (n : ℤ), 1 - n])
      (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2))
      (Sum.elim (fun _ => 0) (fun _ => 1)) (Sum.elim ![0, 2 - 2 * (n : ℤ)] ![1 - (n : ℤ), 1 - n])
      _ 1 (1 - n)
    rw [isGradedMap_matrix_iff]
    rintro (g | g) (h | h) <;> fin_cases g <;> fin_cases h <;>
      first
        | exact ⟨fun _ => rfl, HasDegree.zero _⟩
        | exact ⟨fun hne => absurd (by decide) hne, (HasDegree.one (ι := ι)).congr (by simp)⟩
        | exact ⟨fun hne => absurd (by decide) hne,
            (HasDegree.one (ι := ι)).neg.congr (by simp; ring)⟩
  · exact smul_id_eq_toLin'_fromBlocks_homotopy _ _ _ _ _
      (by
        refine Matrix.ext fun i j => ?_
        fin_cases i <;> fin_cases j <;> simp [resolutionZeroMatrices])
      (by
        refine Matrix.ext fun i j => ?_
        fin_cases i <;> fin_cases j <;> simp [resolutionZeroMatrices])

/-- Property. On the factorization of the oriented resolution the multiplications by the
variables at the two ends of the arc from `i₃` to `i₂` are homotopic: the multiplication by
`x₂ - x₃` is `h d + d h` for a map `h` that reverses parity and has degree `1 - n`. -/
theorem resolutionZero_X_sub_X_smul_eq_homotopy_right (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    ∃ h : (resolutionZero n i₁ i₂ i₃ i₄).carrier
        →ₗ[MvPolynomial ι ℚ] (resolutionZero n i₁ i₂ i₃ i₄).carrier,
      IsGradedMap (resolutionZero n i₁ i₂ i₃ i₄).basis (resolutionZero n i₁ i₂ i₃ i₄).parity
          (resolutionZero n i₁ i₂ i₃ i₄).deg (resolutionZero n i₁ i₂ i₃ i₄).basis
          (resolutionZero n i₁ i₂ i₃ i₄).parity (resolutionZero n i₁ i₂ i₃ i₄).deg h 1 (1 - n)
        ∧ (MvPolynomial.X i₂ - MvPolynomial.X i₃ : MvPolynomial ι ℚ) • (LinearMap.id :
              (resolutionZero n i₁ i₂ i₃ i₄).carrier
                →ₗ[MvPolynomial ι ℚ] (resolutionZero n i₁ i₂ i₃ i₄).carrier)
          = h ∘ₗ (resolutionZero n i₁ i₂ i₃ i₄).d + (resolutionZero n i₁ i₂ i₃ i₄).d ∘ₗ h := by
  refine ⟨Matrix.toLin' (Matrix.fromBlocks 0 !![0, 0; 1, 0] !![0, 0; 1, 0] 0), ?_, ?_⟩
  · show IsGradedMap (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2))
      (Sum.elim (fun _ => 0) (fun _ => 1)) (Sum.elim ![0, 2 - 2 * (n : ℤ)] ![1 - (n : ℤ), 1 - n])
      (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2))
      (Sum.elim (fun _ => 0) (fun _ => 1)) (Sum.elim ![0, 2 - 2 * (n : ℤ)] ![1 - (n : ℤ), 1 - n])
      _ 1 (1 - n)
    rw [isGradedMap_matrix_iff]
    rintro (g | g) (h | h) <;> fin_cases g <;> fin_cases h <;>
      first
        | exact ⟨fun _ => rfl, HasDegree.zero _⟩
        | exact ⟨fun hne => absurd (by decide) hne,
            (HasDegree.one (ι := ι)).congr (by simp <;> ring)⟩
  · exact smul_id_eq_toLin'_fromBlocks_homotopy _ _ _ _ _
      (by
        refine Matrix.ext fun i j => ?_
        fin_cases i <;> fin_cases j <;> simp [resolutionZeroMatrices])
      (by
        refine Matrix.ext fun i j => ?_
        fin_cases i <;> fin_cases j <;> simp [resolutionZeroMatrices])

/-- Property. The factorization of the oriented resolution of a crossing is the tensor product of
the factorizations of its two arcs, the one from `i₄` to `i₁` and the one from `i₃` to `i₂`. -/
theorem nonempty_resolutionZero_iso_tensor (n : ℕ) (i₁ i₂ i₃ i₄ : ι)
    (h : (MvPolynomial.X i₁ ^ (n + 1) - MvPolynomial.X i₄ ^ (n + 1)
      + (MvPolynomial.X i₂ ^ (n + 1) - MvPolynomial.X i₃ ^ (n + 1)) : MvPolynomial ι ℚ)
        = crossingPotential n i₁ i₂ i₃ i₄) :
    Nonempty (resolutionZero n i₁ i₂ i₃ i₄
      ≅ ((arcFactorizationB n i₁ i₄).tensor (arcFactorizationB n i₂ i₃)).ofEq h) := by
  have hw : arcPoly n (MvPolynomial.X i₁ : MvPolynomial ι ℚ) (MvPolynomial.X i₄)
        * (MvPolynomial.X i₁ - MvPolynomial.X i₄)
      + arcPoly n (MvPolynomial.X i₂) (MvPolynomial.X i₃)
        * (MvPolynomial.X i₂ - MvPolynomial.X i₃) = crossingPotential n i₁ i₂ i₃ i₄ := by
    rw [arcPoly_mul_sub, arcPoly_mul_sub]
    exact h
  have hdeg₀ : (![0, 2 - 2 * (n : ℤ)] : Fin 2 → ℤ)
      = ![0, 2 * ((n : ℤ) + 1) - 2 * (n : ℤ) - 2 * (n : ℤ)] := by
    rw [show (2 : ℤ) * ((n : ℤ) + 1) - 2 * (n : ℤ) - 2 * (n : ℤ) = 2 - 2 * n by ring]
  have hdeg₁ : (![1 - (n : ℤ), 1 - n] : Fin 2 → ℤ)
      = ![(n : ℤ) + 1 - 2 * (n : ℤ), (n : ℤ) + 1 - 2 * (n : ℤ)] := by
    rw [show (n : ℤ) + 1 - 2 * n = 1 - n by ring]
  have hD₀ : (resolutionZeroMatrices n (MvPolynomial.X i₁ : MvPolynomial ι ℚ) (MvPolynomial.X i₂)
      (MvPolynomial.X i₃) (MvPolynomial.X i₄)).1
      = !![arcPoly n (MvPolynomial.X i₁) (MvPolynomial.X i₄), MvPolynomial.X i₂ - MvPolynomial.X i₃;
        arcPoly n (MvPolynomial.X i₂) (MvPolynomial.X i₃),
        -(MvPolynomial.X i₁ - MvPolynomial.X i₄)] := by
    rw [neg_sub]
    rfl
  have key := nonempty_ofMatrix_iso_koszul_tensor_koszul_of_eq n
    (arcPoly n (MvPolynomial.X i₁ : MvPolynomial ι ℚ) (MvPolynomial.X i₄))
    (MvPolynomial.X i₁ - MvPolynomial.X i₄) (arcPoly n (MvPolynomial.X i₂) (MvPolynomial.X i₃))
    (MvPolynomial.X i₂ - MvPolynomial.X i₃) (2 * n) (2 * n)
    (hasDegree_arcPoly n (HasDegree.X i₁) (HasDegree.X i₄))
    (((HasDegree.X i₁).sub (HasDegree.X i₄)).congr (by ring))
    (hasDegree_arcPoly n (HasDegree.X i₂) (HasDegree.X i₃))
    (((HasDegree.X i₂).sub (HasDegree.X i₃)).congr (by ring)) hw
    ![0, 2 - 2 * (n : ℤ)] ![1 - (n : ℤ), 1 - n]
    (resolutionZeroMatrices n (MvPolynomial.X i₁) (MvPolynomial.X i₂) (MvPolynomial.X i₃)
      (MvPolynomial.X i₄)).1
    (resolutionZeroMatrices n (MvPolynomial.X i₁) (MvPolynomial.X i₂) (MvPolynomial.X i₃)
      (MvPolynomial.X i₄)).2
    (hasDegree_resolutionZeroMatrices_fst n _ _ _ _)
    (hasDegree_resolutionZeroMatrices_snd n _ _ _ _)
    ((resolutionZeroMatrices_snd_mul_fst n _ _ _ _).trans (by unfold crossingPotential; ring_nf))
    ((resolutionZeroMatrices_fst_mul_snd n _ _ _ _).trans (by unfold crossingPotential; ring_nf))
    hdeg₀ hdeg₁ hD₀ rfl
  exact key

/-- Value. The factorization of the wide edge has two even basis elements, of degrees `-1` and
`3 - 2 n`, and two odd ones, of degrees `-n` and `2 - n`. -/
theorem resolutionOne_parity_deg (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    (resolutionOne n i₁ i₂ i₃ i₄).parity (Sum.inl 0) = 0
      ∧ (resolutionOne n i₁ i₂ i₃ i₄).deg (Sum.inl 0) = -1
      ∧ (resolutionOne n i₁ i₂ i₃ i₄).parity (Sum.inl 1) = 0
      ∧ (resolutionOne n i₁ i₂ i₃ i₄).deg (Sum.inl 1) = 3 - 2 * n
      ∧ (resolutionOne n i₁ i₂ i₃ i₄).parity (Sum.inr 0) = 1
      ∧ (resolutionOne n i₁ i₂ i₃ i₄).deg (Sum.inr 0) = -n
      ∧ (resolutionOne n i₁ i₂ i₃ i₄).parity (Sum.inr 1) = 1
      ∧ (resolutionOne n i₁ i₂ i₃ i₄).deg (Sum.inr 1) = 2 - n := by
  refine ⟨rfl, ?_, rfl, ?_, rfl, ?_, rfl, ?_⟩
  · show (0 : ℤ) + -1 = -1
    norm_num
  · show 4 - 2 * (n : ℤ) + -1 = 3 - 2 * n
    ring
  · show 1 - (n : ℤ) + -1 = -n
    ring
  · show 3 - (n : ℤ) + -1 = 2 - n
    ring

/-- Property. The factorization of the wide edge is the tensor product of the rank one
factorizations `{u₁, x₁ + x₂ - x₃ - x₄}` and `{u₂, x₁ x₂ - x₃ x₄}` with the grading shifted down
by `1`, where `u₁` and `u₂` are the quotients of `g(x₁ + x₂, x₁ x₂) - g(x₃ + x₄, x₁ x₂)` by
`x₁ + x₂ - x₃ - x₄` and of `g(x₃ + x₄, x₁ x₂) - g(x₃ + x₄, x₃ x₄)` by `x₁ x₂ - x₃ x₄`, for the
polynomial `g` in two variables with `g(x + y, x y) = xⁿ⁺¹ + yⁿ⁺¹`. -/
theorem nonempty_resolutionOne_iso_tensor (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    let x₁ : MvPolynomial ι ℚ := MvPolynomial.X i₁
    let x₂ : MvPolynomial ι ℚ := MvPolynomial.X i₂
    let x₃ : MvPolynomial ι ℚ := MvPolynomial.X i₃
    let x₄ : MvPolynomial ι ℚ := MvPolynomial.X i₄
    let s := x₁ + x₂ - x₃ - x₄
    let p := x₁ * x₂ - x₃ * x₄
    ∃ (g : MvPolynomial (Fin 2) ℚ) (u₁ u₂ : MvPolynomial ι ℚ) (h₁ : HasDegree u₁ (2 * n))
      (h₁' : HasDegree s (2 * (n + 1) - 2 * n)) (h₂ : HasDegree u₂ (2 * n - 2))
      (h₂' : HasDegree p (2 * (n + 1) - (2 * n - 2)))
      (hw : u₁ * s + u₂ * p = crossingPotential n i₁ i₂ i₃ i₄),
      (∀ x y : MvPolynomial ι ℚ, MvPolynomial.aeval ![x + y, x * y] g = x ^ (n + 1) + y ^ (n + 1))
      ∧ u₁ * s = MvPolynomial.aeval ![x₁ + x₂, x₁ * x₂] g
          - MvPolynomial.aeval ![x₃ + x₄, x₁ * x₂] g
      ∧ u₂ * p = MvPolynomial.aeval ![x₃ + x₄, x₁ * x₂] g
          - MvPolynomial.aeval ![x₃ + x₄, x₃ * x₄] g
      ∧ Nonempty (resolutionOne n i₁ i₂ i₃ i₄ ≅
          (((koszul n u₁ s (2 * n) h₁ h₁').tensor (koszul n u₂ p (2 * n - 2) h₂ h₂')).ofEq
            hw).gradingShift (-1)) := by
  intro _ _ _ _ _ _
  show ∃ (g : MvPolynomial (Fin 2) ℚ) (u₁ u₂ : MvPolynomial ι ℚ) (h₁ : HasDegree u₁ (2 * n))
      (h₁' : HasDegree (MvPolynomial.X i₁ + MvPolynomial.X i₂ - MvPolynomial.X i₃
        - MvPolynomial.X i₄ : MvPolynomial ι ℚ) (2 * (n + 1) - 2 * n))
      (h₂ : HasDegree u₂ (2 * n - 2))
      (h₂' : HasDegree (MvPolynomial.X i₁ * MvPolynomial.X i₂ - MvPolynomial.X i₃
        * MvPolynomial.X i₄ : MvPolynomial ι ℚ) (2 * (n + 1) - (2 * n - 2)))
      (hw : u₁ * (MvPolynomial.X i₁ + MvPolynomial.X i₂ - MvPolynomial.X i₃ - MvPolynomial.X i₄)
        + u₂ * (MvPolynomial.X i₁ * MvPolynomial.X i₂ - MvPolynomial.X i₃ * MvPolynomial.X i₄)
          = crossingPotential n i₁ i₂ i₃ i₄),
      (∀ x y : MvPolynomial ι ℚ, MvPolynomial.aeval ![x + y, x * y] g = x ^ (n + 1) + y ^ (n + 1))
      ∧ u₁ * (MvPolynomial.X i₁ + MvPolynomial.X i₂ - MvPolynomial.X i₃ - MvPolynomial.X i₄)
        = MvPolynomial.aeval ![(MvPolynomial.X i₁ + MvPolynomial.X i₂ : MvPolynomial ι ℚ),
            MvPolynomial.X i₁ * MvPolynomial.X i₂] g
          - MvPolynomial.aeval ![(MvPolynomial.X i₃ + MvPolynomial.X i₄ : MvPolynomial ι ℚ),
            MvPolynomial.X i₁ * MvPolynomial.X i₂] g
      ∧ u₂ * (MvPolynomial.X i₁ * MvPolynomial.X i₂ - MvPolynomial.X i₃ * MvPolynomial.X i₄)
        = MvPolynomial.aeval ![(MvPolynomial.X i₃ + MvPolynomial.X i₄ : MvPolynomial ι ℚ),
            MvPolynomial.X i₁ * MvPolynomial.X i₂] g
          - MvPolynomial.aeval ![(MvPolynomial.X i₃ + MvPolynomial.X i₄ : MvPolynomial ι ℚ),
            MvPolynomial.X i₃ * MvPolynomial.X i₄] g
      ∧ Nonempty (resolutionOne n i₁ i₂ i₃ i₄
        ≅ (((koszul n u₁ (MvPolynomial.X i₁ + MvPolynomial.X i₂ - MvPolynomial.X i₃
              - MvPolynomial.X i₄) (2 * n) h₁ h₁').tensor
            (koszul n u₂ (MvPolynomial.X i₁ * MvPolynomial.X i₂ - MvPolynomial.X i₃
              * MvPolynomial.X i₄) (2 * n - 2) h₂ h₂')).ofEq hw).gradingShift (-1))
  have hx : ∀ i : ι, HasDegree (MvPolynomial.X i : MvPolynomial ι ℚ) 2 := HasDegree.X
  have hg : ∀ s₁ s₂ : MvPolynomial ι ℚ,
      MvPolynomial.aeval ![s₁, s₂] (powerSumPoly n (MvPolynomial.X 0) (MvPolynomial.X 1)
        : MvPolynomial (Fin 2) ℚ) = powerSumPoly n s₁ s₂ := by
    intro s₁ s₂
    have e := map_powerSumPoly ((MvPolynomial.aeval ![s₁, s₂] :
      MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial ι ℚ) : MvPolynomial (Fin 2) ℚ →+* MvPolynomial ι ℚ)
      n (MvPolynomial.X 0) (MvPolynomial.X 1)
    simpa using e
  have hw : wideEdgeU₁ n (MvPolynomial.X i₁ : MvPolynomial ι ℚ) (MvPolynomial.X i₂)
        (MvPolynomial.X i₃) (MvPolynomial.X i₄)
        * (MvPolynomial.X i₁ + MvPolynomial.X i₂ - MvPolynomial.X i₃ - MvPolynomial.X i₄)
      + wideEdgeU₂ n (MvPolynomial.X i₁) (MvPolynomial.X i₂) (MvPolynomial.X i₃)
        (MvPolynomial.X i₄)
        * (MvPolynomial.X i₁ * MvPolynomial.X i₂ - MvPolynomial.X i₃ * MvPolynomial.X i₄)
      = crossingPotential n i₁ i₂ i₃ i₄ := wideEdge_potential n _ _ _ _
  have h₁' : HasDegree (MvPolynomial.X i₁ + MvPolynomial.X i₂ - MvPolynomial.X i₃
      - MvPolynomial.X i₄ : MvPolynomial ι ℚ) (2 * (n + 1) - 2 * n) :=
    ((((hx i₁).add (hx i₂)).sub (hx i₃)).sub (hx i₄)).congr (by ring)
  have h₂' : HasDegree (MvPolynomial.X i₁ * MvPolynomial.X i₂ - MvPolynomial.X i₃
      * MvPolynomial.X i₄ : MvPolynomial ι ℚ) (2 * (n + 1) - (2 * n - 2)) :=
    (((hx i₁).mul (hx i₂)).sub ((hx i₃).mul (hx i₄))).congr (by ring)
  refine ⟨powerSumPoly n (MvPolynomial.X 0) (MvPolynomial.X 1), _, _,
    hasDegree_wideEdgeU₁ n i₁ i₂ i₃ i₄, h₁', hasDegree_wideEdgeU₂ n i₁ i₂ i₃ i₄, h₂', hw,
    fun x y => ?_, ?_, ?_, ?_⟩
  · rw [hg, powerSumPoly_add_mul]
  · rw [hg, hg, ← wideEdgeU₁_mul, sub_sub]
  · rw [hg, hg, ← wideEdgeU₂_mul]
  · have hdeg₀ : (![0, 4 - 2 * (n : ℤ)] : Fin 2 → ℤ)
        = ![0, 2 * ((n : ℤ) + 1) - 2 * (n : ℤ) - (2 * (n : ℤ) - 2)] := by
      rw [show (2 : ℤ) * ((n : ℤ) + 1) - 2 * (n : ℤ) - (2 * (n : ℤ) - 2) = 4 - 2 * n by ring]
    have hdeg₁ : (![1 - (n : ℤ), 3 - n] : Fin 2 → ℤ)
        = ![(n : ℤ) + 1 - 2 * (n : ℤ), (n : ℤ) + 1 - (2 * (n : ℤ) - 2)] := by
      rw [show (n : ℤ) + 1 - 2 * n = 1 - n by ring,
        show (n : ℤ) + 1 - (2 * (n : ℤ) - 2) = 3 - n by ring]
    have hD₀ : (resolutionOneMatrices n (MvPolynomial.X i₁ : MvPolynomial ι ℚ)
        (MvPolynomial.X i₂) (MvPolynomial.X i₃) (MvPolynomial.X i₄)).1
        = !![wideEdgeU₁ n (MvPolynomial.X i₁) (MvPolynomial.X i₂) (MvPolynomial.X i₃)
              (MvPolynomial.X i₄),
            MvPolynomial.X i₁ * MvPolynomial.X i₂ - MvPolynomial.X i₃ * MvPolynomial.X i₄;
          wideEdgeU₂ n (MvPolynomial.X i₁) (MvPolynomial.X i₂) (MvPolynomial.X i₃)
              (MvPolynomial.X i₄),
            -(MvPolynomial.X i₁ + MvPolynomial.X i₂ - MvPolynomial.X i₃ - MvPolynomial.X i₄)] := by
      rw [show -(MvPolynomial.X i₁ + MvPolynomial.X i₂ - MvPolynomial.X i₃ - MvPolynomial.X i₄
          : MvPolynomial ι ℚ)
        = MvPolynomial.X i₃ + MvPolynomial.X i₄ - MvPolynomial.X i₁ - MvPolynomial.X i₂ by ring]
      rfl
    obtain ⟨e⟩ := nonempty_ofMatrix_iso_koszul_tensor_koszul_of_eq n
      (wideEdgeU₁ n (MvPolynomial.X i₁ : MvPolynomial ι ℚ) (MvPolynomial.X i₂)
        (MvPolynomial.X i₃) (MvPolynomial.X i₄))
      (MvPolynomial.X i₁ + MvPolynomial.X i₂ - MvPolynomial.X i₃ - MvPolynomial.X i₄)
      (wideEdgeU₂ n (MvPolynomial.X i₁) (MvPolynomial.X i₂) (MvPolynomial.X i₃)
        (MvPolynomial.X i₄))
      (MvPolynomial.X i₁ * MvPolynomial.X i₂ - MvPolynomial.X i₃ * MvPolynomial.X i₄)
      (2 * n) (2 * n - 2) (hasDegree_wideEdgeU₁ n i₁ i₂ i₃ i₄) h₁'
      (hasDegree_wideEdgeU₂ n i₁ i₂ i₃ i₄) h₂' hw
      ![0, 4 - 2 * (n : ℤ)] ![1 - (n : ℤ), 3 - n]
      (resolutionOneMatrices n (MvPolynomial.X i₁) (MvPolynomial.X i₂) (MvPolynomial.X i₃)
        (MvPolynomial.X i₄)).1
      (resolutionOneMatrices n (MvPolynomial.X i₁) (MvPolynomial.X i₂) (MvPolynomial.X i₃)
        (MvPolynomial.X i₄)).2
      (hasDegree_resolutionOneMatrices_fst n _ _ _ _)
      (hasDegree_resolutionOneMatrices_snd n _ _ _ _)
      ((resolutionOneMatrices_snd_mul_fst n _ _ _ _).trans (by unfold crossingPotential; ring_nf))
      ((resolutionOneMatrices_fst_mul_snd n _ _ _ _).trans (by unfold crossingPotential; ring_nf))
      hdeg₀ hdeg₁ hD₀ rfl
    exact ⟨(gradingShiftFunctor ι n _ (-1)).mapIso e⟩

/-- The number of elements of a disjoint union of two sets of two elements with a property. -/
theorem natCard_subtype_sum_fin_two (P : Fin 2 ⊕ Fin 2 → Prop) [DecidablePred P] :
    Nat.card {g // P g} = (if P (Sum.inl 0) then 1 else 0) + (if P (Sum.inl 1) then 1 else 0)
      + (if P (Sum.inr 0) then 1 else 0) + (if P (Sum.inr 1) then 1 else 0) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Fintype.sum_sum_type,
    Fin.sum_univ_two, Fin.sum_univ_two]
  ring

/-- Value. For `n ≥ 1` the cohomology of the factorization of the oriented resolution of a
crossing has its four basis elements for a basis: it is of dimension one in even parity and
degree `0`, one in even parity and degree `2 - 2 n`, two in odd parity and degree `1 - n`. -/
theorem finrank_cohomology_resolutionZero (n : ℕ) (hn : 1 ≤ n) (i₁ i₂ i₃ i₄ : ι) (ε : ZMod 2)
    (j : ℤ) :
    Module.finrank ℚ ((resolutionZero n i₁ i₂ i₃ i₄).cohomology ε j)
      = (if ε = 0 ∧ j = 0 then 1 else 0) + (if ε = 0 ∧ j = 2 - 2 * n then 1 else 0)
        + (if ε = 1 ∧ j = 1 - n then 2 else 0) := by
  classical
  have hfin : Finite (resolutionZero n i₁ i₂ i₃ i₄).Gen := inferInstanceAs (Finite (Fin 2 ⊕ Fin 2))
  have hdeg : ∀ g h : Fin 2 ⊕ Fin 2,
      Sum.elim (fun _ => (0 : ZMod 2)) (fun _ => 1) h
        = Sum.elim (fun _ => (0 : ZMod 2)) (fun _ => 1) g + 1 →
      Sum.elim ![0, 2 - 2 * (n : ℤ)] ![1 - (n : ℤ), 1 - n] h
        ≠ Sum.elim ![0, 2 - 2 * (n : ℤ)] ![1 - (n : ℤ), 1 - n] g + (n + 1) := by
    have hn' : (1 : ℤ) ≤ n := by exact_mod_cast hn
    rintro (g | g) (h | h) hp <;> revert hp <;> fin_cases g <;> fin_cases h <;> simp <;> omega
  have key := GradedFactorization.finrank_cohomology_of_deg_ne (resolutionZero n i₁ i₂ i₃ i₄)
    hdeg ε j
  have hcard := natCard_subtype_sum_fin_two
    (fun g => Sum.elim (fun _ => (0 : ZMod 2)) (fun _ => 1) g = ε
      ∧ Sum.elim ![0, 2 - 2 * (n : ℤ)] ![1 - (n : ℤ), 1 - n] g = j)
  refine key.trans (hcard.trans ?_)
  have h01 : ¬ ((0 : ZMod 2) = 1) := by decide
  have h10 : ¬ ((1 : ZMod 2) = 0) := by decide
  have hε : ∀ e : ZMod 2, e = 0 ∨ e = 1 := by decide
  rcases hε ε with rfl | rfl
  · simp [h01, eq_comm]
  · simp [h10, eq_comm]
    split_ifs <;> rfl

/-- Value. For `n ≥ 2` the cohomology of the factorization of the wide edge has its four basis
elements for a basis: it is of dimension one in even parity and each of the degrees `-1` and
`3 - 2 n`, and in odd parity and each of the degrees `-n` and `2 - n`. -/
theorem finrank_cohomology_resolutionOne (n : ℕ) (hn : 2 ≤ n) (i₁ i₂ i₃ i₄ : ι) (ε : ZMod 2)
    (j : ℤ) :
    Module.finrank ℚ ((resolutionOne n i₁ i₂ i₃ i₄).cohomology ε j)
      = (if ε = 0 ∧ j = -1 then 1 else 0) + (if ε = 0 ∧ j = 3 - 2 * n then 1 else 0)
        + (if ε = 1 ∧ j = -n then 1 else 0) + (if ε = 1 ∧ j = 2 - n then 1 else 0) := by
  classical
  have hfin : Finite (resolutionOne n i₁ i₂ i₃ i₄).Gen := inferInstanceAs (Finite (Fin 2 ⊕ Fin 2))
  have hdeg : ∀ g h : Fin 2 ⊕ Fin 2,
      Sum.elim (fun _ => (0 : ZMod 2)) (fun _ => 1) h
        = Sum.elim (fun _ => (0 : ZMod 2)) (fun _ => 1) g + 1 →
      Sum.elim ![0, 4 - 2 * (n : ℤ)] ![1 - (n : ℤ), 3 - n] h + (-1)
        ≠ Sum.elim ![0, 4 - 2 * (n : ℤ)] ![1 - (n : ℤ), 3 - n] g + (-1) + (n + 1) := by
    have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn
    rintro (g | g) (h | h) hp <;> revert hp <;> fin_cases g <;> fin_cases h <;> simp <;> omega
  have key := GradedFactorization.finrank_cohomology_of_deg_ne (resolutionOne n i₁ i₂ i₃ i₄)
    hdeg ε j
  have hcard := natCard_subtype_sum_fin_two
    (fun g => Sum.elim (fun _ => (0 : ZMod 2)) (fun _ => 1) g = ε
      ∧ Sum.elim ![0, 4 - 2 * (n : ℤ)] ![1 - (n : ℤ), 3 - n] g + (-1) = j)
  refine key.trans (hcard.trans ?_)
  have h01 : ¬ ((0 : ZMod 2) = 1) := by decide
  have h10 : ¬ ((1 : ZMod 2) = 0) := by decide
  have e1 : ∀ a : ℤ, a + (-1) = j ↔ j = a - 1 := fun a => by constructor <;> intro h <;> omega
  have hε : ∀ e : ZMod 2, e = 0 ∨ e = 1 := by decide
  rcases hε ε with rfl | rfl
  · simp [h01, e1]
    congr 1 <;> exact if_congr (by constructor <;> intro h <;> omega) rfl rfl
  · simp [h10, e1]
    exact if_congr (by constructor <;> intro h <;> omega) rfl rfl

/-- Value. Reversing an arc keeps the first map and changes the sign of the second: on the
factorization of the arc from `i` to `j` the differential takes the even basis element `g₀` to
`π_{ij} g₁`, the polynomial `π_{ij} = ∑ₖ xᵢᵏ xⱼⁿ⁻ᵏ` being symmetric in its two variables, and the
odd one `g₁` to `-(xᵢ - xⱼ) g₀`. -/
theorem arcFactorization_form_reverse (n : ℕ) (i j : ι) :
    let K := arcFactorizationB n j i
    let x : MvPolynomial ι ℚ := MvPolynomial.X i
    let y : MvPolynomial ι ℚ := MvPolynomial.X j
    ∃ g₀ g₁ : K.Gen, K.parity g₀ = 0 ∧ K.parity g₁ = 1 ∧
      K.d (K.basis g₀) = (∑ k ∈ Finset.range (n + 1), x ^ k * y ^ (n - k)) • K.basis g₁ ∧
      K.d (K.basis g₁) = -((x - y) • K.basis g₀) := by
  intro _ _ _
  obtain ⟨g₀, g₁, -, hp0, hp1, -, -, h0, h1⟩ := arcFactorization_form n j i
  refine ⟨g₀, g₁, hp0, hp1, ?_, ?_⟩
  · refine h0.trans (congrArg (· • (arcFactorizationB n j i).basis g₁) ?_)
    rw [← Finset.sum_range_reflect
      (fun k => (MvPolynomial.X i : MvPolynomial ι ℚ) ^ k * MvPolynomial.X j ^ (n - k)) (n + 1)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show n + 1 - 1 - k = n - k by omega, show n - (n - k) = k by omega, mul_comm]
  · refine h1.trans ?_
    rw [← neg_smul, neg_sub]

/-- Value. An arc closed up at one mark `i`: the differential takes the even basis element `g₀`
to `(n + 1) xᵢⁿ g₁` and the odd one `g₁` to zero. -/
theorem arcFactorization_self_form (n : ℕ) (i : ι) :
    let K := arcFactorizationB n i i
    ∃ g₀ g₁ : K.Gen, K.parity g₀ = 0 ∧ K.parity g₁ = 1 ∧
      K.d (K.basis g₀)
        = (MvPolynomial.C ((n : ℚ) + 1) * MvPolynomial.X i ^ n : MvPolynomial ι ℚ) • K.basis g₁ ∧
      K.d (K.basis g₁) = 0 := by
  intro _
  obtain ⟨g₀, g₁, -, hp0, hp1, -, -, h0, h1⟩ := arcFactorization_form n i i
  refine ⟨g₀, g₁, hp0, hp1, ?_, ?_⟩
  · refine h0.trans (congrArg (· • (arcFactorizationB n i i).basis g₁) ?_)
    rw [Finset.sum_congr rfl (fun k hk => by
      rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp
  · exact h1.trans (by rw [sub_self (MvPolynomial.X i : MvPolynomial ι ℚ), zero_smul])

/-- Value. The factorization of an arc has rank one: it has two basis elements. -/
theorem natCard_gen_arcFactorization (n : ℕ) (i j : ι) :
    Nat.card (arcFactorizationB n i j).Gen = 2 :=
  Nat.card_fin 2

/-- Example. For `n = 2` the differential of the factorization of an arc from `j` to `i` takes
the even basis element `g₀` to `(xᵢ² + xᵢ xⱼ + xⱼ²) g₁` and the odd one `g₁` to `(xᵢ - xⱼ) g₀`. -/
theorem arcFactorization_form_two (i j : ι) :
    let K := arcFactorizationB 2 i j
    let x : MvPolynomial ι ℚ := MvPolynomial.X i
    let y : MvPolynomial ι ℚ := MvPolynomial.X j
    ∃ g₀ g₁ : K.Gen, K.parity g₀ = 0 ∧ K.parity g₁ = 1 ∧
      K.d (K.basis g₀) = (x ^ 2 + x * y + y ^ 2) • K.basis g₁ ∧
      K.d (K.basis g₁) = (x - y) • K.basis g₀ := by
  intro _ _ _
  obtain ⟨g₀, g₁, -, hp0, hp1, -, -, h0, h1⟩ := arcFactorization_form 2 i j
  refine ⟨g₀, g₁, hp0, hp1, h0.trans (congrArg (· • (arcFactorizationB 2 i j).basis g₁) ?_), h1⟩
  simp [Finset.sum_range_succ]
  ring

/-- Non-example. For `n ≥ 1` the factorization of an arc is not contractible: its identity is not
homotopic to zero, as its cohomology does not vanish. -/
theorem not_homotopic_id_zero_arcFactorization (n : ℕ) (hn : 1 ≤ n) (i j : ι) :
    ¬ GradedFactorization.Homotopic (𝟙 (arcFactorizationB n i j)) 0 := by
  intro h
  have hs := GradedFactorization.subsingleton_cohomology_of_homotopic_id_zero _ h 0 0
  have hf := finrank_cohomology_arcFactorization n hn i j 0 0
  rw [if_pos (Or.inl ⟨rfl, rfl⟩), Module.finrank_zero_of_subsingleton] at hf
  exact absurd hf (by norm_num)

/-- Value. The differential of the factorization of a circle is zero. -/
theorem circleFactorization_d (n : ℕ) : (circleFactorizationB n).d = 0 :=
  rfl

/-- Value. The factor of a loop has rank `n`. -/
theorem natCard_gen_loopFactor (ι : Type) (n : ℕ) : Nat.card (loopFactor ι n).Gen = n :=
  Nat.card_fin n

/-- Value. The factorization of a circle has rank `n`, the dimension of the algebra `ℚ[X]/(Xⁿ)`:
its basis has `n` elements. -/
theorem natCard_gen_circleFactorization (n : ℕ) : Nat.card (circleFactorizationB n).Gen = n :=
  Nat.card_fin n

/-- Value. The basis elements `1, X, …, Xⁿ⁻¹` of the factorization of a circle are all odd, `Xⁱ`
has degree `2 i + 1 - n`, and the degrees are symmetric about zero: that of `Xⁿ⁻¹⁻ⁱ` is the
opposite of that of `Xⁱ`. -/
theorem circleFactorization_parity_deg (n : ℕ) (i : Fin n) :
    (circleFactorizationB n).parity i = 1
      ∧ (circleFactorizationB n).deg i = 2 * (i : ℤ) + 1 - n
      ∧ (circleFactorizationB n).deg (Fin.rev i) = -(circleFactorizationB n).deg i := by
  refine ⟨rfl, rfl, ?_⟩
  show 2 * ((Fin.rev i : Fin n) : ℤ) + 1 - n = -(2 * (i : ℤ) + 1 - n)
  rw [Fin.val_rev]
  have := i.2
  omega

open scoped TensorProduct in
/-- Property. The module of the factor of a loop is the algebra `A = ℚ[X]/(Xⁿ)` with
scalars extended to the polynomial ring, the `i`-th basis element being `Xⁱ`. -/
theorem exists_linearEquiv_loopFactor_tensor (ι : Type) (n : ℕ) :
    ∃ e : (loopFactor ι n).carrier ≃ₗ[MvPolynomial ι ℚ]
        MvPolynomial ι ℚ ⊗[ℚ] AdjoinRoot (Polynomial.X ^ n : Polynomial ℚ),
      ∀ i : Fin n, e ((loopFactor ι n).basis i)
        = 1 ⊗ₜ[ℚ] (AdjoinRoot.root (Polynomial.X ^ n : Polynomial ℚ) ^ (i : ℕ)) := by
  refine ⟨(loopFactor ι n).basis.equiv
    (Algebra.TensorProduct.basis (MvPolynomial ι ℚ) (CohomologyRing.powBasis n))
    (Equiv.refl (Fin n)), fun i => ?_⟩
  exact (Module.Basis.equiv_apply _ _ _ _).trans
    ((Algebra.TensorProduct.basis_apply _ _).trans
      (congrArg (fun a => (1 : MvPolynomial ι ℚ) ⊗ₜ[ℚ] a) (CohomologyRing.powBasis_apply n i)))

/-- Link. Next to no other marks the factor of a loop is the factorization of a circle. -/
theorem loopFactor_empty (n : ℕ) : loopFactor Empty n = circleFactorizationB n :=
  rfl

open scoped TensorProduct in
/-- Value. Without variables the factorization of a circle is the algebra `A = ℚ[X]/(Xⁿ)` itself,
as a rational vector space: the scalars are `ℚ` and the `i`-th basis element is `Xⁱ`. -/
theorem exists_linearEquiv_circleFactorization_empty (n : ℕ) :
    ∃ e : (circleFactorizationB n).carrier ≃+
        AdjoinRoot (Polynomial.X ^ n : Polynomial ℚ),
      (∀ i : Fin n, e ((circleFactorizationB n).basis i)
        = AdjoinRoot.root (Polynomial.X ^ n : Polynomial ℚ) ^ (i : ℕ)) ∧
      ∀ (q : ℚ) (x : (circleFactorizationB n).carrier),
        e ((MvPolynomial.C q : MvPolynomial Empty ℚ) • x) = q • e x := by
  let f := MvPolynomial.isEmptyAlgEquiv ℚ Empty
  obtain ⟨e, he⟩ : ∃ e : (circleFactorizationB n).carrier ≃ₗ[MvPolynomial Empty ℚ]
      MvPolynomial Empty ℚ ⊗[ℚ] AdjoinRoot (Polynomial.X ^ n : Polynomial ℚ),
      ∀ i : Fin n, e ((circleFactorizationB n).basis i)
        = 1 ⊗ₜ[ℚ] (AdjoinRoot.root (Polynomial.X ^ n : Polynomial ℚ) ^ (i : ℕ)) :=
    exists_linearEquiv_loopFactor_tensor Empty n
  let u := (TensorProduct.congr f.toLinearEquiv (LinearEquiv.refl ℚ _)).trans
    (TensorProduct.lid ℚ (AdjoinRoot (Polynomial.X ^ n : Polynomial ℚ)))
  refine ⟨e.toAddEquiv.trans u.toAddEquiv, fun i => ?_, fun q x => ?_⟩
  · show u (e _) = _
    rw [he]
    simp [u]
  · show u (e _) = q • u (e x)
    rw [map_smul, ← MvPolynomial.algebraMap_eq, algebraMap_smul, map_smul]

/-- Value. The complex is a complex over `ℚ`: the rational numbers map onto its scalars. -/
theorem circleFactorization_scalars_bijective :
    Function.Bijective (algebraMap ℚ (MvPolynomial Empty ℚ)) := by
  have h := (MvPolynomial.isEmptyAlgEquiv ℚ Empty).symm.bijective
  convert h using 1
  exact funext fun q => ((MvPolynomial.isEmptyAlgEquiv ℚ Empty).symm.commutes q).symm

/-- Link. The graded factorization of a circle in the library's other form, taken over the same
ground ring, has the same parities and degrees of its basis and the same differential, zero. -/
theorem circleFactorizationB_eq_circleFactorization (n : ℕ) :
    letI C : _root_.GradedFactorization
        (MvPolynomial.weightedHomogeneousSubmodule ℚ fun _ : Empty => (2 : ℤ)) ((n : ℤ) + 1)
        (0 : MvPolynomial Empty ℚ) := KhovanovRozansky.circleFactorization n
    (∀ i : Fin n, C.parity i = (circleFactorizationB n).parity i
      ∧ C.deg i = (circleFactorizationB n).deg i)
      ∧ C.d = 0 ∧ (circleFactorizationB n).d = 0 :=
  ⟨fun _ => ⟨rfl, rfl⟩, rfl, rfl⟩

/-- Value. The grading of `A` shifted down by `n - 1`: the unit `1` has degree `1 - n` and each
power of `X` has degree `2` more than the power before it. -/
theorem circleFactorization_deg_succ (n : ℕ) :
    (circleFactorizationB (n + 1)).deg (0 : Fin (n + 1)) = -(n : ℤ) ∧
      ∀ i : Fin n, (circleFactorizationB (n + 1)).deg i.succ
        = (circleFactorizationB (n + 1)).deg i.castSucc + 2 := by
  constructor
  · show 2 * ((0 : Fin (n + 1)) : ℤ) + 1 - ((n + 1 : ℕ) : ℤ) = -(n : ℤ)
    simp
  · intro i
    show 2 * ((i.succ : Fin (n + 1)) : ℤ) + 1 - ((n + 1 : ℕ) : ℤ)
      = 2 * ((i.castSucc : Fin (n + 1)) : ℤ) + 1 - ((n + 1 : ℕ) : ℤ) + 2
    simp only [Fin.val_succ, Fin.val_castSucc]
    omega

/-- Link. The factor of a loop is the base change of the factorization of a circle from `ℚ` to
the polynomial ring in the variables at other marks. -/
theorem nonempty_loopFactor_iso_rename (ι : Type) (n : ℕ) :
    Nonempty ((ofEqFunctor (map_zero (MvPolynomial.rename (Empty.elim : Empty → ι))).symm).obj
        (loopFactor ι n) ≅
      (renameFunctor (Empty.elim : Empty → ι) n 0).obj (circleFactorizationB n)) :=
  ⟨GradedFactorization.isoBaseChange (MvPolynomial.rename Empty.elim)
    (hasDegree_rename_X Empty.elim) (map_zero (MvPolynomial.rename Empty.elim)).symm
    (circleFactorizationB n) (loopFactor ι n) (Equiv.refl _) (fun _ => rfl) (fun _ => rfl)
    (fun (g g' : Fin n) => by
      show Finsupp.basisSingleOne.repr
          ((0 : (Fin n →₀ MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ] (Fin n →₀ MvPolynomial ι ℚ))
            (Finsupp.basisSingleOne g)) g' =
        MvPolynomial.rename Empty.elim (Finsupp.basisSingleOne.repr
          ((0 : (Fin n →₀ MvPolynomial Empty ℚ) →ₗ[MvPolynomial Empty ℚ]
              (Fin n →₀ MvPolynomial Empty ℚ))
            (Finsupp.basisSingleOne g)) g')
      simp)⟩

/-- Example. For `n = 2` two circles, `A⟨1⟩ ⊗ A⟨1⟩`, have even cohomology only, of dimensions
`1, 2, 1` in the degrees `-2, 0, 2`: the graded dimension is the square of `s (q⁻¹ + q)`. -/
theorem finrank_cohomology_circleFactorization_tensor_two :
    Module.finrank ℚ (((circleFactorizationB 2).tensor (circleFactorizationB 2)).cohomology 0 (-2))
        = 1
      ∧ Module.finrank ℚ (((circleFactorizationB 2).tensor (circleFactorizationB 2)).cohomology 0 0)
        = 2
      ∧ Module.finrank ℚ (((circleFactorizationB 2).tensor (circleFactorizationB 2)).cohomology 0 2)
        = 1
      ∧ ∀ j : ℤ, Module.finrank ℚ
          (((circleFactorizationB 2).tensor (circleFactorizationB 2)).cohomology 1 j) = 0 :=
  finrank_cohomology_tensor_zeroDifferential_fin_two

/-- Example. For `n = 1` the cohomology of the factorization of a circle is of dimension one in
odd parity and degree `0`, and zero elsewhere. -/
theorem finrank_cohomology_circleFactorization_one (ε : ZMod 2) (j : ℤ) :
    Module.finrank ℚ ((circleFactorizationB 1).cohomology ε j)
      = if ε = 1 ∧ j = 0 then 1 else 0 := by
  rw [finrank_cohomology_circleFactorization]
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro ⟨h1, i, hi⟩
    refine ⟨h1, ?_⟩
    have := i.2
    have hi' : j = 2 * ((i : ℕ) : ℤ) + 1 - ((1 : ℕ) : ℤ) := hi
    omega
  · rintro ⟨h1, rfl⟩
    exact ⟨h1, 0, by norm_num⟩

/-- Example. For `n = 0` the factorization of a circle is zero: it has no basis elements. -/
theorem isEmpty_gen_circleFactorization_zero :
    IsEmpty (circleFactorizationB 0).Gen :=
  inferInstanceAs (IsEmpty (Fin 0))

/-- Non-example. For `n ≥ 1` the factorization `A⟨1⟩` of a circle is not isomorphic in the
homotopy category to its shift, the factorization `A` with the same basis in even parity: the
first has cohomology in odd parity and degree `1 - n`, the second has none there. -/
theorem not_nonempty_circleFactorization_iso_shift (n : ℕ) (hn : 1 ≤ n) :
    ¬ Nonempty ((toHmfAll Empty n 0).obj (circleFactorizationB n)
      ≅ (toHmfAll Empty n 0).obj (circleFactorizationB n).shift) := by
  rintro ⟨e⟩
  obtain ⟨f⟩ := nonempty_cohomology_linearEquiv_of_iso e 1 (1 - n)
  have f' : (circleFactorizationB n).cohomology 1 (1 - n)
      ≃ₗ[ℚ] (circleFactorizationB n).shift.cohomology 1 (1 - n) := f
  have h1 : Module.finrank ℚ ((circleFactorizationB n).cohomology 1 (1 - n)) = 1 := by
    rw [finrank_cohomology_circleFactorization, if_pos ⟨rfl, ⟨0, hn⟩, by simp⟩]
  have h2 : Subsingleton ((circleFactorizationB n).shift.cohomology 1 (1 - n)) :=
    GradedFactorization.subsingleton_cohomology_of_forall_ne _ 1 (1 - n) (fun g hg => by
      have h : (1 : ZMod 2) + 1 = 1 := hg.1
      exact absurd h (by decide))
  have h := f'.finrank_eq
  rw [h1, Module.finrank_zero_of_subsingleton] at h
  exact absurd h (by norm_num)

/-- Example. For `n = 2` the differential of the factorization of the oriented resolution takes
the even basis element `1` to `(x₁² + x₁ x₄ + x₄²) a + (x₂² + x₂ x₃ + x₃²) b` and the odd basis
element `a` to `(x₁ - x₄) 1 + (x₂² + x₂ x₃ + x₃²) ab`. -/
theorem resolutionZero_d_two (i₁ i₂ i₃ i₄ : ι) :
    let x₁ : MvPolynomial ι ℚ := MvPolynomial.X i₁
    let x₂ : MvPolynomial ι ℚ := MvPolynomial.X i₂
    let x₃ : MvPolynomial ι ℚ := MvPolynomial.X i₃
    let x₄ : MvPolynomial ι ℚ := MvPolynomial.X i₄
    let C := resolutionZero 2 i₁ i₂ i₃ i₄
    let B := C.basis
    C.d (B (Sum.inl 0)) = (x₁ ^ 2 + x₁ * x₄ + x₄ ^ 2) • B (Sum.inr 0)
        + (x₂ ^ 2 + x₂ * x₃ + x₃ ^ 2) • B (Sum.inr 1)
      ∧ C.d (B (Sum.inr 0)) = (x₁ - x₄) • B (Sum.inl 0)
        + (x₂ ^ 2 + x₂ * x₃ + x₃ ^ 2) • B (Sum.inl 1) := by
  intro _ _ _ _ _ _
  have hπ : ∀ x y : MvPolynomial ι ℚ,
      ∑ k ∈ Finset.range (2 + 1), x ^ k * y ^ (2 - k) = x ^ 2 + x * y + y ^ 2 := by
    intro x y
    simp [Finset.sum_range_succ]
    ring
  obtain ⟨h0, -, h2, -⟩ := resolutionZero_d 2 i₁ i₂ i₃ i₄
  rw [hπ, hπ] at h0
  rw [hπ] at h2
  exact ⟨h0, h2⟩

/-- Non-example. The factorization of the oriented resolution distinguishes its two outgoing
marks: when they are different, exchanging them changes the differential, so that no single
linear map of the module of functions on the basis is the differential for both orders. -/
theorem resolutionZero_d_swap_ne (n : ℕ) (i₁ i₂ i₃ i₄ : ι) (h : i₁ ≠ i₂) :
    ¬ ∃ D : (Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ)
        →ₗ[MvPolynomial ι ℚ] (Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ),
      (resolutionZero n i₁ i₂ i₃ i₄).d = D ∧ (resolutionZero n i₂ i₁ i₃ i₄).d = D := by
  rintro ⟨D, h₁, h₂⟩
  have h₁' : Matrix.toLin' (Matrix.fromBlocks 0
        (resolutionZeroMatrices n (MvPolynomial.X i₁ : MvPolynomial ι ℚ) (MvPolynomial.X i₂)
          (MvPolynomial.X i₃) (MvPolynomial.X i₄)).2
        (resolutionZeroMatrices n (MvPolynomial.X i₁ : MvPolynomial ι ℚ) (MvPolynomial.X i₂)
          (MvPolynomial.X i₃) (MvPolynomial.X i₄)).1 0) = D := h₁
  have h₂' : Matrix.toLin' (Matrix.fromBlocks 0
        (resolutionZeroMatrices n (MvPolynomial.X i₂ : MvPolynomial ι ℚ) (MvPolynomial.X i₁)
          (MvPolynomial.X i₃) (MvPolynomial.X i₄)).2
        (resolutionZeroMatrices n (MvPolynomial.X i₂ : MvPolynomial ι ℚ) (MvPolynomial.X i₁)
          (MvPolynomial.X i₃) (MvPolynomial.X i₄)).1 0) = D := h₂
  have hb := Matrix.toLin'.injective (h₁'.trans h₂'.symm)
  rw [Matrix.fromBlocks_inj] at hb
  have h01 := congrFun (congrFun hb.2.2.1 0) 1
  simp only [resolutionZeroMatrices, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at h01
  exact h (MvPolynomial.X_injective (sub_left_injective h01)).symm

/-- Value. The differential of the factorization of the wide edge on its basis: the columns of
the matrices `Q₁ = (u₁, x₁ x₂ - x₃ x₄; u₂, x₃ + x₄ - x₁ - x₂)` and
`Q₂ = (x₁ + x₂ - x₃ - x₄, x₁ x₂ - x₃ x₄; u₂, -u₁)`, where `u₁` and `u₂` are the two quotients of
the wide edge. -/
theorem resolutionOne_d (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    let x₁ : MvPolynomial ι ℚ := MvPolynomial.X i₁
    let x₂ : MvPolynomial ι ℚ := MvPolynomial.X i₂
    let x₃ : MvPolynomial ι ℚ := MvPolynomial.X i₃
    let x₄ : MvPolynomial ι ℚ := MvPolynomial.X i₄
    let u₁ := wideEdgeU₁ n x₁ x₂ x₃ x₄
    let u₂ := wideEdgeU₂ n x₁ x₂ x₃ x₄
    let C := resolutionOne n i₁ i₂ i₃ i₄
    let B := C.basis
    C.d (B (Sum.inl 0)) = u₁ • B (Sum.inr 0) + u₂ • B (Sum.inr 1)
      ∧ C.d (B (Sum.inl 1))
        = (x₁ * x₂ - x₃ * x₄) • B (Sum.inr 0) + (x₃ + x₄ - x₁ - x₂) • B (Sum.inr 1)
      ∧ C.d (B (Sum.inr 0)) = (x₁ + x₂ - x₃ - x₄) • B (Sum.inl 0) + u₂ • B (Sum.inl 1)
      ∧ C.d (B (Sum.inr 1)) = (x₁ * x₂ - x₃ * x₄) • B (Sum.inl 0) - u₁ • B (Sum.inl 1) := by
  intro _ _ _ _ _ _ _ _
  have hM : ∀ (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (MvPolynomial ι ℚ)) (g : Fin 2 ⊕ Fin 2),
      Matrix.toLin' A (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2) g) = fun h => A h g := by
    intro A g
    rw [Matrix.toLin'_apply, Pi.basisFun_apply, Matrix.mulVec_single_one]
    rfl
  obtain ⟨Q, hQ⟩ : ∃ Q : Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ)
      × Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ),
      Q = resolutionOneMatrices n (MvPolynomial.X i₁) (MvPolynomial.X i₂) (MvPolynomial.X i₃)
        (MvPolynomial.X i₄) := ⟨_, rfl⟩
  have h0 : Matrix.toLin' (Matrix.fromBlocks 0 Q.2 Q.1 0)
      (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2) (Sum.inl 0))
      = wideEdgeU₁ n (MvPolynomial.X i₁ : MvPolynomial ι ℚ) (MvPolynomial.X i₂)
            (MvPolynomial.X i₃) (MvPolynomial.X i₄)
          • Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2) (Sum.inr 0)
        + wideEdgeU₂ n (MvPolynomial.X i₁ : MvPolynomial ι ℚ) (MvPolynomial.X i₂)
            (MvPolynomial.X i₃) (MvPolynomial.X i₄)
          • Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2) (Sum.inr 1) := by
    rw [hM, hQ]
    funext h
    rcases h with h | h <;> fin_cases h <;> simp [resolutionOneMatrices, Pi.basisFun_apply]
  have h1 : Matrix.toLin' (Matrix.fromBlocks 0 Q.2 Q.1 0)
      (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2) (Sum.inl 1))
      = (MvPolynomial.X i₁ * MvPolynomial.X i₂ - MvPolynomial.X i₃ * MvPolynomial.X i₄
            : MvPolynomial ι ℚ)
          • Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2) (Sum.inr 0)
        + (MvPolynomial.X i₃ + MvPolynomial.X i₄ - MvPolynomial.X i₁ - MvPolynomial.X i₂
            : MvPolynomial ι ℚ)
          • Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2) (Sum.inr 1) := by
    rw [hM, hQ]
    funext h
    rcases h with h | h <;> fin_cases h <;> simp [resolutionOneMatrices, Pi.basisFun_apply]
  have h2 : Matrix.toLin' (Matrix.fromBlocks 0 Q.2 Q.1 0)
      (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2) (Sum.inr 0))
      = (MvPolynomial.X i₁ + MvPolynomial.X i₂ - MvPolynomial.X i₃ - MvPolynomial.X i₄
            : MvPolynomial ι ℚ)
          • Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2) (Sum.inl 0)
        + wideEdgeU₂ n (MvPolynomial.X i₁ : MvPolynomial ι ℚ) (MvPolynomial.X i₂)
            (MvPolynomial.X i₃) (MvPolynomial.X i₄)
          • Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2) (Sum.inl 1) := by
    rw [hM, hQ]
    funext h
    rcases h with h | h <;> fin_cases h <;> simp [resolutionOneMatrices, Pi.basisFun_apply]
  have h3 : Matrix.toLin' (Matrix.fromBlocks 0 Q.2 Q.1 0)
      (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2) (Sum.inr 1))
      = (MvPolynomial.X i₁ * MvPolynomial.X i₂ - MvPolynomial.X i₃ * MvPolynomial.X i₄
            : MvPolynomial ι ℚ)
          • Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2) (Sum.inl 0)
        - wideEdgeU₁ n (MvPolynomial.X i₁ : MvPolynomial ι ℚ) (MvPolynomial.X i₂)
            (MvPolynomial.X i₃) (MvPolynomial.X i₄)
          • Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2) (Sum.inl 1) := by
    rw [hM, hQ]
    funext h
    rcases h with h | h <;> fin_cases h <;> simp [resolutionOneMatrices, Pi.basisFun_apply]
  subst hQ
  exact ⟨h0, h1, h2, h3⟩

/-- Property. The factorization of the wide edge does not distinguish its two outgoing marks, nor
its two incoming marks: exchanging them does not change the differential, one linear map of the
module of functions on the basis for all these orders. -/
theorem resolutionOne_d_swap (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    ∃ D : (Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ)
        →ₗ[MvPolynomial ι ℚ] (Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ),
      (resolutionOne n i₁ i₂ i₃ i₄).d = D ∧ (resolutionOne n i₂ i₁ i₃ i₄).d = D
        ∧ (resolutionOne n i₁ i₂ i₄ i₃).d = D := by
  have hout : ∀ a b c d : MvPolynomial ι ℚ,
      resolutionOneMatrices n b a c d = resolutionOneMatrices n a b c d := by
    intro a b c d
    have h₁ : wideEdgeU₁ n b a c d = wideEdgeU₁ n a b c d := by
      unfold wideEdgeU₁
      rw [mul_comm b a, add_comm b a]
    have h₂ : wideEdgeU₂ n b a c d = wideEdgeU₂ n a b c d := by
      unfold wideEdgeU₂
      rw [mul_comm b a]
    unfold resolutionOneMatrices
    rw [h₁, h₂, mul_comm b a, add_comm b a, sub_right_comm (c + d) b a]
  have hin : ∀ a b c d : MvPolynomial ι ℚ,
      resolutionOneMatrices n a b d c = resolutionOneMatrices n a b c d := by
    intro a b c d
    have h₁ : wideEdgeU₁ n a b d c = wideEdgeU₁ n a b c d := by
      unfold wideEdgeU₁
      rw [add_comm d c]
    have h₂ : wideEdgeU₂ n a b d c = wideEdgeU₂ n a b c d := by
      unfold wideEdgeU₂
      rw [mul_comm d c, add_comm d c]
    unfold resolutionOneMatrices
    rw [h₁, h₂, mul_comm d c, add_comm d c, sub_right_comm (a + b) d c]
  refine ⟨Matrix.toLin' (Matrix.fromBlocks 0
      (resolutionOneMatrices n (MvPolynomial.X i₁ : MvPolynomial ι ℚ) (MvPolynomial.X i₂)
        (MvPolynomial.X i₃) (MvPolynomial.X i₄)).2
      (resolutionOneMatrices n (MvPolynomial.X i₁ : MvPolynomial ι ℚ) (MvPolynomial.X i₂)
        (MvPolynomial.X i₃) (MvPolynomial.X i₄)).1 0), rfl, ?_, ?_⟩
  · rw [← hout]
    rfl
  · rw [← hin]
    rfl

/-- Property. On the factorization of the wide edge the multiplications by `x₁ + x₂` and by
`x₃ + x₄` are homotopic: the multiplication by `x₁ + x₂ - x₃ - x₄` is `h d + d h` for a map `h`
that reverses parity and has degree `1 - n`. -/
theorem resolutionOne_add_sub_add_smul_eq_homotopy (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    let C := resolutionOne n i₁ i₂ i₃ i₄
    ∃ h : C.carrier →ₗ[MvPolynomial ι ℚ] C.carrier,
      IsGradedMap C.basis C.parity C.deg C.basis C.parity C.deg h 1 (1 - n)
        ∧ (MvPolynomial.X i₁ + MvPolynomial.X i₂ - MvPolynomial.X i₃ - MvPolynomial.X i₄
            : MvPolynomial ι ℚ) • (LinearMap.id : C.carrier →ₗ[MvPolynomial ι ℚ] C.carrier)
          = h ∘ₗ C.d + C.d ∘ₗ h := by
  intro _
  refine ⟨Matrix.toLin' (Matrix.fromBlocks 0 !![0, 0; 0, -1] !![1, 0; 0, 0] 0), ?_, ?_⟩
  · show IsGradedMap (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2))
      (Sum.elim (fun _ => 0) (fun _ => 1))
      (fun g => Sum.elim ![0, 4 - 2 * (n : ℤ)] ![1 - (n : ℤ), 3 - n] g + (-1))
      (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2))
      (Sum.elim (fun _ => 0) (fun _ => 1))
      (fun g => Sum.elim ![0, 4 - 2 * (n : ℤ)] ![1 - (n : ℤ), 3 - n] g + (-1))
      _ 1 (1 - n)
    rw [isGradedMap_matrix_iff]
    rintro (g | g) (h | h) <;> fin_cases g <;> fin_cases h <;>
      first
        | exact ⟨fun _ => rfl, HasDegree.zero _⟩
        | exact ⟨fun hne => absurd (by decide) hne,
            (HasDegree.one (ι := ι)).congr (by simp; ring)⟩
        | exact ⟨fun hne => absurd (by decide) hne,
            (HasDegree.one (ι := ι)).neg.congr (by simp; ring)⟩
  · exact smul_id_eq_toLin'_fromBlocks_homotopy _ _ _ _ _
      (by
        refine Matrix.ext fun i j => ?_
        fin_cases i <;> fin_cases j <;> simp [resolutionOneMatrices]
        ring)
      (by
        refine Matrix.ext fun i j => ?_
        fin_cases i <;> fin_cases j <;> simp [resolutionOneMatrices]
        ring)

/-- Property. On the factorization of the wide edge the multiplications by `x₁ x₂` and by
`x₃ x₄` are homotopic: the multiplication by `x₁ x₂ - x₃ x₄` is `h d + d h` for a map `h` that
reverses parity and has degree `3 - n`. -/
theorem resolutionOne_mul_sub_mul_smul_eq_homotopy (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    let C := resolutionOne n i₁ i₂ i₃ i₄
    ∃ h : C.carrier →ₗ[MvPolynomial ι ℚ] C.carrier,
      IsGradedMap C.basis C.parity C.deg C.basis C.parity C.deg h 1 (3 - n)
        ∧ (MvPolynomial.X i₁ * MvPolynomial.X i₂ - MvPolynomial.X i₃ * MvPolynomial.X i₄
            : MvPolynomial ι ℚ) • (LinearMap.id : C.carrier →ₗ[MvPolynomial ι ℚ] C.carrier)
          = h ∘ₗ C.d + C.d ∘ₗ h := by
  intro _
  refine ⟨Matrix.toLin' (Matrix.fromBlocks 0 !![0, 0; 1, 0] !![0, 0; 1, 0] 0), ?_, ?_⟩
  · show IsGradedMap (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2))
      (Sum.elim (fun _ => 0) (fun _ => 1))
      (fun g => Sum.elim ![0, 4 - 2 * (n : ℤ)] ![1 - (n : ℤ), 3 - n] g + (-1))
      (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2))
      (Sum.elim (fun _ => 0) (fun _ => 1))
      (fun g => Sum.elim ![0, 4 - 2 * (n : ℤ)] ![1 - (n : ℤ), 3 - n] g + (-1))
      _ 1 (3 - n)
    rw [isGradedMap_matrix_iff]
    rintro (g | g) (h | h) <;> fin_cases g <;> fin_cases h <;>
      first
        | exact ⟨fun _ => rfl, HasDegree.zero _⟩
        | exact ⟨fun hne => absurd (by decide) hne,
            (HasDegree.one (ι := ι)).congr (by simp; ring)⟩
  · exact smul_id_eq_toLin'_fromBlocks_homotopy _ _ _ _ _
      (by
        refine Matrix.ext fun i j => ?_
        fin_cases i <;> fin_cases j <;> simp [resolutionOneMatrices])
      (by
        refine Matrix.ext fun i j => ?_
        fin_cases i <;> fin_cases j <;> simp [resolutionOneMatrices]
        ring)

/-- Value. The factorizations of the two resolutions of a crossing have rank two: each has four
basis elements. -/
theorem natCard_gen_resolutionZero_resolutionOne (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    Nat.card (resolutionZero n i₁ i₂ i₃ i₄).Gen = 4
      ∧ Nat.card (resolutionOne n i₁ i₂ i₃ i₄).Gen = 4 := by
  have h : Nat.card (Fin 2 ⊕ Fin 2) = 4 := by
    rw [Nat.card_eq_fintype_card]
    rfl
  exact ⟨h, h⟩

/-- Non-example. For `n ≥ 2` the factorizations of the two resolutions of a crossing are not
isomorphic in the homotopy category: the factorization of the wide edge has cohomology in even
parity and degree `-1`, the factorization of the oriented resolution has none there. -/
theorem not_nonempty_resolutionZero_iso_resolutionOne (n : ℕ) (hn : 2 ≤ n) (i₁ i₂ i₃ i₄ : ι) :
    ¬ Nonempty ((toHmfAll ι n (crossingPotential n i₁ i₂ i₃ i₄)).obj (resolutionZero n i₁ i₂ i₃ i₄)
      ≅ (toHmfAll ι n (crossingPotential n i₁ i₂ i₃ i₄)).obj (resolutionOne n i₁ i₂ i₃ i₄)) := by
  rintro ⟨e⟩
  obtain ⟨f⟩ := nonempty_cohomology_linearEquiv_of_iso e 0 (-1)
  have f' : (resolutionZero n i₁ i₂ i₃ i₄).cohomology 0 (-1)
      ≃ₗ[ℚ] (resolutionOne n i₁ i₂ i₃ i₄).cohomology 0 (-1) := f
  have h := f'.finrank_eq
  rw [finrank_cohomology_resolutionZero n (by omega), finrank_cohomology_resolutionOne n hn] at h
  have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn
  have h0 : ¬ ((0 : ZMod 2) = 0 ∧ (-1 : ℤ) = 0) := fun h => absurd h.2 (by norm_num)
  have h1 : ¬ ((0 : ZMod 2) = 0 ∧ (-1 : ℤ) = 2 - 2 * n) := fun h => by omega
  have h2 : ¬ ((0 : ZMod 2) = 1 ∧ (-1 : ℤ) = 1 - n) := fun h => absurd h.1 (by decide)
  rw [if_neg h0, if_neg h1, if_neg h2, if_pos ⟨rfl, rfl⟩] at h
  omega

/-- Value. For `n = 2`, where `g(s, p) = s³ - 3 s p`, the differential of the factorization of
the wide edge has the quotients `u₁ = s² + s t + t² - 3 x₁ x₂` and `u₂ = -3 t` among its
coefficients, where `s = x₁ + x₂` and `t = x₃ + x₄`. -/
theorem resolutionOne_d_two (i₁ i₂ i₃ i₄ : ι) :
    let x₁ : MvPolynomial ι ℚ := MvPolynomial.X i₁
    let x₂ : MvPolynomial ι ℚ := MvPolynomial.X i₂
    let x₃ : MvPolynomial ι ℚ := MvPolynomial.X i₃
    let x₄ : MvPolynomial ι ℚ := MvPolynomial.X i₄
    let s := x₁ + x₂
    let t := x₃ + x₄
    let u₁ := s ^ 2 + s * t + t ^ 2 - 3 * (x₁ * x₂)
    let u₂ := -3 * t
    let C := resolutionOne 2 i₁ i₂ i₃ i₄
    let B := C.basis
    C.d (B (Sum.inl 0)) = u₁ • B (Sum.inr 0) + u₂ • B (Sum.inr 1)
      ∧ C.d (B (Sum.inl 1))
        = (x₁ * x₂ - x₃ * x₄) • B (Sum.inr 0) + (x₃ + x₄ - x₁ - x₂) • B (Sum.inr 1)
      ∧ C.d (B (Sum.inr 0)) = (x₁ + x₂ - x₃ - x₄) • B (Sum.inl 0) + u₂ • B (Sum.inl 1)
      ∧ C.d (B (Sum.inr 1)) = (x₁ * x₂ - x₃ * x₄) • B (Sum.inl 0) - u₁ • B (Sum.inl 1) := by
  intro x₁ x₂ x₃ x₄ _ _ _ _ _ _
  have h := resolutionOne_d 2 i₁ i₂ i₃ i₄
  simp only [wideEdgeU₁_two, wideEdgeU₂_two] at h
  exact h

/-- Value. For `n = 3`, where `g(s, p) = s⁴ - 4 s² p + 2 p²`, with four different marks, the
differential of the factorization of the wide edge takes the first even basis element to
`((s + t) (s² + t²) - 4 (s + t) q) a' + (-4 t² + 2 (q + r)) b'`, where `s = x₁ + x₂`,
`t = x₃ + x₄`, `q = x₁ x₂` and `r = x₃ x₄`. -/
theorem resolutionOne_d_three :
    let x : Fin 4 → MvPolynomial (Fin 4) ℚ := MvPolynomial.X
    let s := x 0 + x 1
    let t := x 2 + x 3
    let q := x 0 * x 1
    let r := x 2 * x 3
    let C := resolutionOne 3 (0 : Fin 4) 1 2 3
    C.d (C.basis (Sum.inl 0))
      = ((s + t) * (s ^ 2 + t ^ 2) - 4 * (s + t) * q) • C.basis (Sum.inr 0)
        + (-4 * t ^ 2 + 2 * (q + r)) • C.basis (Sum.inr 1) := by
  intro x s t q r C
  obtain ⟨h, -⟩ := resolutionOne_d 3 (0 : Fin 4) 1 2 3
  have hg : ∀ a b : MvPolynomial (Fin 4) ℚ,
      powerSumPoly 3 a b = a ^ 4 - 4 * a ^ 2 * b + 2 * b ^ 2 := by
    intro a b
    unfold powerSumPoly
    rw [show (3 : ℕ) + 1 = 2 + 2 from rfl, Polynomial.dickson_add_two,
      show (2 : ℕ) + 1 = 1 + 2 from rfl, Polynomial.dickson_add_two, Polynomial.dickson_two,
      Polynomial.dickson_one]
    simp
    ring
  have hne₁ : s - t ≠ 0 := fun e => by
    have := congrArg (MvPolynomial.eval ![(1 : ℚ), 0, 0, 0]) e
    simp [s, t, x] at this
  have hne₂ : q - r ≠ 0 := fun e => by
    have := congrArg (MvPolynomial.eval ![(1 : ℚ), 1, 0, 0]) e
    simp [q, r, x] at this
  have h₁ : wideEdgeU₁ 3 (x 0) (x 1) (x 2) (x 3) = (s + t) * (s ^ 2 + t ^ 2) - 4 * (s + t) * q :=
    mul_right_cancel₀ hne₁ <| (wideEdgeU₁_mul 3 (x 0) (x 1) (x 2) (x 3)).trans
      (by rw [hg, hg]; ring)
  have h₂ : wideEdgeU₂ 3 (x 0) (x 1) (x 2) (x 3) = -4 * t ^ 2 + 2 * (q + r) :=
    mul_right_cancel₀ hne₂ <| (wideEdgeU₂_mul 3 (x 0) (x 1) (x 2) (x 3)).trans
      (by rw [hg, hg]; ring)
  rw [← h₁, ← h₂]
  exact h

/-- The composite of two block diagonal maps minus `c` times the identity is `h d + d h` for the
block antidiagonal map `h` with only its first block nonzero, as soon as this holds for the
blocks. -/
theorem blockDiag_comp_sub_smul_eq_homotopy {R : Type} [CommRing R] (c : R)
    (F₀ F₁ G₀ G₁ H D₀ D₁ : Matrix (Fin 2) (Fin 2) R)
    (h₀ : G₀ * F₀ = c • 1 + D₁ * H) (h₁ : G₁ * F₁ = c • 1 + H * D₁) :
    Matrix.toLin' (Matrix.fromBlocks G₀ 0 0 G₁) ∘ₗ Matrix.toLin' (Matrix.fromBlocks F₀ 0 0 F₁)
        - c • LinearMap.id
      = Matrix.toLin' (Matrix.fromBlocks 0 0 H 0) ∘ₗ Matrix.toLin' (Matrix.fromBlocks 0 D₁ D₀ 0)
        + Matrix.toLin' (Matrix.fromBlocks 0 D₁ D₀ 0)
          ∘ₗ Matrix.toLin' (Matrix.fromBlocks 0 0 H 0) := by
  rw [sub_eq_iff_eq_add', ← Matrix.toLin'_one, ← map_smul, ← Matrix.fromBlocks_one,
    Matrix.fromBlocks_smul, ← Matrix.toLin'_mul, ← Matrix.toLin'_mul, ← Matrix.toLin'_mul,
    ← map_add, ← map_add, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, Matrix.fromBlocks_add]
  simp [h₀, h₁]

/-- An endomorphism `φ` of a factorization agrees with the multiplication by `c` up to a homotopy
`h` of parity `1` and degree `k`. -/
def IsHomotopicToSmul {n : ℕ} {w : MvPolynomial ι ℚ} (C : GradedFactorization ι n w)
    (φ : C.carrier →ₗ[MvPolynomial ι ℚ] C.carrier) (c : MvPolynomial ι ℚ) (k : ℤ) : Prop :=
  ∃ h : C.carrier →ₗ[MvPolynomial ι ℚ] C.carrier,
    IsGradedMap C.basis C.parity C.deg C.basis C.parity C.deg h 1 k
      ∧ φ - c • LinearMap.id = h ∘ₗ C.d + C.d ∘ₗ h

/-- Property. The maps `χ₀` and `χ₁` of the source exist between the factorizations of the two
resolutions, both of degree `1`: both composites `χ₁ χ₀` and `χ₀ χ₁` are homotopic to the
multiplication by `x₁ - x₃`, and `χ₀` takes `ab` to `a'b'`. -/
theorem exists_chi_resolution_maps (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    let Γ₀ := resolutionZero n i₁ i₂ i₃ i₄
    let Γ₁ := resolutionOne n i₁ i₂ i₃ i₄
    let c : MvPolynomial ι ℚ := MvPolynomial.X i₁ - MvPolynomial.X i₃
    ∃ (χ₀ : Γ₀.gradingShift (1 - n) ⟶ Γ₁.gradingShift (-n))
      (χ₁ : Γ₁.gradingShift n ⟶ Γ₀.gradingShift (n - 1)),
      let f : Γ₀.carrier →ₗ[MvPolynomial ι ℚ] Γ₁.carrier := χ₀.1
      let g : Γ₁.carrier →ₗ[MvPolynomial ι ℚ] Γ₀.carrier := χ₁.1
      IsHomotopicToSmul Γ₀ (g ∘ₗ f) c (1 - n) ∧ IsHomotopicToSmul Γ₁ (f ∘ₗ g) c (1 - n)
        ∧ f (Γ₀.basis (Sum.inl 1)) = Γ₁.basis (Sum.inl 1) := by
  intro Γ₀ Γ₁ c
  have hM : ∀ (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (MvPolynomial ι ℚ)) (g : Fin 2 ⊕ Fin 2),
      Matrix.toLin' A (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2) g) = fun h => A h g := by
    intro A g
    rw [Matrix.toLin'_apply, Pi.basisFun_apply, Matrix.mulVec_single_one]
    rfl
  obtain ⟨U, hU⟩ : ∃ U, U = chiZeroMatrices n 0 (MvPolynomial.X i₁ : MvPolynomial ι ℚ)
      (MvPolynomial.X i₂) (MvPolynomial.X i₃) (MvPolynomial.X i₄) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = chiOneMatrices n 0 (MvPolynomial.X i₁ : MvPolynomial ι ℚ)
      (MvPolynomial.X i₂) (MvPolynomial.X i₃) (MvPolynomial.X i₄) := ⟨_, rfl⟩
  refine ⟨⟨Matrix.toLin' (Matrix.fromBlocks U.1 0 0 U.2), ?_, ?_⟩,
    ⟨Matrix.toLin' (Matrix.fromBlocks V.1 0 0 V.2), ?_, ?_⟩,
    ⟨Matrix.toLin' (Matrix.fromBlocks 0 0 !![-1, 0; -1, 0] 0), ?_, ?_⟩,
    ⟨Matrix.toLin' (Matrix.fromBlocks 0 0 !![-1, 0; 0, 0] 0), ?_, ?_⟩, ?_⟩
  · subst hU
    exact isGradedMap_toLin'_fromBlocks
      (fun g => Sum.elim ![0, 2 - 2 * (n : ℤ)] ![1 - (n : ℤ), 1 - n] g + (1 - n))
      (fun g => Sum.elim ![0, 4 - 2 * (n : ℤ)] ![1 - (n : ℤ), 3 - n] g + (-1) + (-n)) _ _
      (fun i j => (hasDegree_chiZeroMatrices_fst n i₁ i₂ i₃ i₄ 0 i j).congr
        (by fin_cases i <;> fin_cases j <;> simp <;> ring))
      (fun i j => (hasDegree_chiZeroMatrices_snd n i₁ i₂ i₃ i₄ 0 i j).congr
        (by fin_cases i <;> fin_cases j <;> simp <;> ring))
  · subst hU
    exact toLin'_fromBlocks_comp (chiZeroMatrices_snd_mul n _ _ _ _ 0)
      (chiZeroMatrices_fst_mul n _ _ _ _ 0)
  · subst hV
    exact isGradedMap_toLin'_fromBlocks
      (fun g => Sum.elim ![0, 4 - 2 * (n : ℤ)] ![1 - (n : ℤ), 3 - n] g + (-1) + n)
      (fun g => Sum.elim ![0, 2 - 2 * (n : ℤ)] ![1 - (n : ℤ), 1 - n] g + (n - 1)) _ _
      (fun i j => (hasDegree_chiOneMatrices_fst n i₁ i₂ i₃ i₄ 0 i j).congr
        (by fin_cases i <;> fin_cases j <;> simp <;> ring))
      (fun i j => (hasDegree_chiOneMatrices_snd n i₁ i₂ i₃ i₄ 0 i j).congr
        (by fin_cases i <;> fin_cases j <;> simp <;> ring))
  · subst hV
    exact toLin'_fromBlocks_comp (chiOneMatrices_snd_mul n _ _ _ _ 0)
      (chiOneMatrices_fst_mul n _ _ _ _ 0)
  · show IsGradedMap (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2))
      (Sum.elim (fun _ => 0) (fun _ => 1)) (Sum.elim ![0, 2 - 2 * (n : ℤ)] ![1 - (n : ℤ), 1 - n])
      (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2))
      (Sum.elim (fun _ => 0) (fun _ => 1)) (Sum.elim ![0, 2 - 2 * (n : ℤ)] ![1 - (n : ℤ), 1 - n])
      _ 1 (1 - n)
    rw [isGradedMap_matrix_iff]
    rintro (g | g) (h | h) <;> fin_cases g <;> fin_cases h <;>
      first
        | exact ⟨fun _ => rfl, HasDegree.zero _⟩
        | exact ⟨fun hne => absurd (by decide) hne,
            (HasDegree.one (ι := ι)).neg.congr (by simp)⟩
  · have h1 := arcPoly_eq_add_crossingQuot n (MvPolynomial.X i₁ : MvPolynomial ι ℚ)
      (MvPolynomial.X i₂) (MvPolynomial.X i₃) (MvPolynomial.X i₄)
    have h2 := arcPoly_eq_sub_crossingQuot n (MvPolynomial.X i₁ : MvPolynomial ι ℚ)
      (MvPolynomial.X i₂) (MvPolynomial.X i₃) (MvPolynomial.X i₄)
    subst hU hV
    refine blockDiag_comp_sub_smul_eq_homotopy _ _ _ _ _ _ _ _ ?_ ?_
    · refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;>
        simp [resolutionZeroMatrices, chiZeroMatrices, chiOneMatrices]
      all_goals first | ring1 | (rw [h1, h2]; ring1)
    · refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;>
        simp [resolutionZeroMatrices, chiZeroMatrices, chiOneMatrices]
      all_goals ring1
  · show IsGradedMap (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2))
      (Sum.elim (fun _ => 0) (fun _ => 1))
      (fun g => Sum.elim ![0, 4 - 2 * (n : ℤ)] ![1 - (n : ℤ), 3 - n] g + (-1))
      (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2))
      (Sum.elim (fun _ => 0) (fun _ => 1))
      (fun g => Sum.elim ![0, 4 - 2 * (n : ℤ)] ![1 - (n : ℤ), 3 - n] g + (-1))
      _ 1 (1 - n)
    rw [isGradedMap_matrix_iff]
    rintro (g | g) (h | h) <;> fin_cases g <;> fin_cases h <;>
      first
        | exact ⟨fun _ => rfl, HasDegree.zero _⟩
        | exact ⟨fun hne => absurd (by decide) hne,
            (HasDegree.one (ι := ι)).neg.congr (by simp; ring)⟩
  · subst hU hV
    refine blockDiag_comp_sub_smul_eq_homotopy _ _ _ _ _ _ _ _ ?_ ?_
    · refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;>
        simp [resolutionOneMatrices, chiZeroMatrices, chiOneMatrices]
      all_goals ring1
    · refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;>
        simp [resolutionOneMatrices, chiZeroMatrices, chiOneMatrices]
      all_goals ring1
  · have k : Matrix.toLin' (Matrix.fromBlocks U.1 0 0 U.2)
        (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2) (Sum.inl 1))
        = Pi.basisFun (MvPolynomial ι ℚ) (Fin 2 ⊕ Fin 2) (Sum.inl 1) := by
      rw [hM, hU]
      funext h
      rcases h with h | h <;> fin_cases h <;> simp [chiZeroMatrices, Pi.basisFun_apply]
    exact k

/-- Non-example. For `n = 2` and four different marks the multiplication by `x₁ - x₃` is not
nullhomotopic on the factorization of the wide edge: at the point `x₁ = -x₂ = ε`, `x₃ = x₄ = 0` of
the dual numbers the differential vanishes and `x₁ - x₃` does not. So `χ₀ χ₁` is not nullhomotopic
there, and neither are `χ₀` and `χ₁`. -/
theorem resolutionOne_X_sub_X_smul_not_homotopy :
    let C := resolutionOne 2 (0 : Fin 4) 1 2 3
    ¬ ∃ h : C.carrier →ₗ[MvPolynomial (Fin 4) ℚ] C.carrier,
      (MvPolynomial.X 0 - MvPolynomial.X 2 : MvPolynomial (Fin 4) ℚ) •
          (LinearMap.id : C.carrier →ₗ[MvPolynomial (Fin 4) ℚ] C.carrier)
        = h ∘ₗ C.d + C.d ∘ₗ h := by
  rintro _ ⟨h, he⟩
  obtain ⟨D, hD⟩ : ∃ D : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (MvPolynomial (Fin 4) ℚ),
      D = Matrix.fromBlocks 0
        (resolutionOneMatrices 2 (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℚ) (MvPolynomial.X 1)
          (MvPolynomial.X 2) (MvPolynomial.X 3)).2
        (resolutionOneMatrices 2 (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℚ) (MvPolynomial.X 1)
          (MvPolynomial.X 2) (MvPolynomial.X 3)).1 0 := ⟨_, rfl⟩
  obtain ⟨h', hh'⟩ : ∃ h' : (Fin 2 ⊕ Fin 2 → MvPolynomial (Fin 4) ℚ)
      →ₗ[MvPolynomial (Fin 4) ℚ] (Fin 2 ⊕ Fin 2 → MvPolynomial (Fin 4) ℚ), h' = h := ⟨h, rfl⟩
  have he' : (MvPolynomial.X 0 - MvPolynomial.X 2 : MvPolynomial (Fin 4) ℚ) • (LinearMap.id :
      (Fin 2 ⊕ Fin 2 → MvPolynomial (Fin 4) ℚ)
        →ₗ[MvPolynomial (Fin 4) ℚ] (Fin 2 ⊕ Fin 2 → MvPolynomial (Fin 4) ℚ))
      = h' ∘ₗ Matrix.toLin' D + Matrix.toLin' D ∘ₗ h' := by
    rw [hh', hD]
    exact he
  have hm := congrArg LinearMap.toMatrix' he'
  simp only [map_smul, LinearMap.toMatrix'_id, map_add, LinearMap.toMatrix'_comp,
    LinearMap.toMatrix'_toLin'] at hm
  have hentry := congrFun (congrFun hm (Sum.inl 0)) (Sum.inl 0)
  rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.add_apply,
    Matrix.mul_apply, Matrix.mul_apply] at hentry
  let φ : MvPolynomial (Fin 4) ℚ →+* DualNumber ℚ :=
    (MvPolynomial.aeval (fun i : Fin 4 => if i = 0 then (DualNumber.eps : DualNumber ℚ)
      else if i = 1 then -DualNumber.eps else 0)).toRingHom
  have hφD : ∀ k l, φ (D k l) = 0 := by
    rw [hD]
    rintro (k | k) (l | l) <;> fin_cases k <;> fin_cases l <;>
      simp [φ, resolutionOneMatrices, wideEdgeU₁_two, wideEdgeU₂_two, pow_two]
  have hφ := congrArg φ hentry
  rw [map_add, map_sum, map_sum] at hφ
  simp only [map_mul, hφD, mul_zero, zero_mul, Finset.sum_const_zero, add_zero] at hφ
  have hε : φ (MvPolynomial.X 0 - MvPolynomial.X 2) = (DualNumber.eps : DualNumber ℚ) := by
    simp [φ]
  rw [hε] at hφ
  have := congrArg TrivSqZeroExt.snd hφ
  simp at this

end

end KhovanovRozansky
