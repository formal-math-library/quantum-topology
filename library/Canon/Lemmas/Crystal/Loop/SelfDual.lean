/-
Self-duality of the crystal lattice of an integrable module in the grand loop.
-/
import Canon.Lemmas.Crystal.Loop.Consequences
import Canon.Lemmas.Crystal.Loop.Lattice

/-!
# Self-duality of `L(λ)` below the level of the induction

Consequences of the statement **O** of Kashiwara's grand loop (`FormRegular`, `FormOrthonormal`)
for one module `V(λ)`: in the weights of height at most `l` the monomials outside `q L(λ)` give,
after the choice of one monomial in each class modulo `q L(λ)`, a family that is orthonormal at
`q = 0` for the polarization.  Such a family is a basis of `L(λ)_ξ` over `A₀` and of the weight
space over `ℚ(q)`, and `L(λ)_ξ` is the set of the vectors of weight `λ - ξ` whose polarization
with `L(λ)_ξ` is regular at `q = 0`.

## Main results

* `Crystal.mem_regularAtZero_of_bilin_sum_smul_mem`, `Crystal.linearIndependent_of_evalZero_bilin`:
  families that are orthonormal at `q = 0`.
* `QuantumGroup.IntegrableModule.RootForm.weightSpace_le_span_mono`: the monomials
  `f̃_{w₁} ⋯ f̃_{w_r} v_λ` span the weight spaces over `ℚ(q)`.
* `QuantumGroup.IntegrableModule.RootForm.exists_isMonomialRepresentatives`: representatives of the
  monomials modulo `q L(λ)`; they span `L(λ)_ξ` over `A₀`.
* `QuantumGroup.IntegrableModule.RootForm.mem_crystalLattice_of_polarization_mem`: self-duality.
* `QuantumGroup.IntegrableModule.RootForm.mem_X_smul_crystalLattice_of_evalZero_eq_zero`: a vector of
  `L(λ)_ξ` orthogonal at `q = 0` to the monomials lies in `q L(λ)`.
-/

namespace Crystal

variable {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V]

/-- The pairing of a combination of an almost orthonormal family with one of its members: if the
values `B (t j) (t k)` are regular at `q = 0`, equal to `1` there for `j = k` and to `0` for
`j ≠ k`, then `B (∑ c j • t j) (t k)` is regular at `0` with the value of `c k` there, for
coefficients `c j` regular at `0`. -/
theorem evalZero_bilin_sum_smul {ι : Type*} (s : Finset ι)
    (B : LinearMap.BilinForm (RatFunc ℚ) V) (t : ι → V)
    (hB : ∀ j ∈ s, ∀ k ∈ s, B (t j) (t k) ∈ regularAtZero)
    (hB0 : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → evalZero (B (t j) (t k)) = 0)
    (hB1 : ∀ j ∈ s, evalZero (B (t j) (t j)) = 1)
    {c : ι → RatFunc ℚ} (hc : ∀ j ∈ s, c j ∈ regularAtZero) {k : ι} (hk : k ∈ s) :
    B (∑ j ∈ s, c j • t j) (t k) ∈ regularAtZero ∧
      evalZero (B (∑ j ∈ s, c j • t j) (t k)) = evalZero (c k) := by
  have h1 : B (∑ j ∈ s, c j • t j) (t k) = ∑ j ∈ s, c j * B (t j) (t k) := by
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  have h2 : ∀ j ∈ s, c j * B (t j) (t k) ∈ regularAtZero :=
    fun j hj => mul_mem (hc j hj) (hB j hj k hk)
  rw [h1]
  refine ⟨sum_mem h2, ?_⟩
  rw [evalZero_sum s _ h2, Finset.sum_eq_single k]
  · rw [evalZero_mul (hc k hk) (hB k hk k hk), hB1 k hk, mul_one]
  · intro j hj hjk
    rw [evalZero_mul (hc j hj) (hB j hj k hk), hB0 j hj k hk hjk, mul_zero]
  · intro h
    exact absurd hk h

/-- Coefficients along an almost orthonormal family are regular at `q = 0` as soon as the
pairings with the members of the family are. -/
theorem mem_regularAtZero_of_bilin_sum_smul_mem {ι : Type*} (s : Finset ι)
    (B : LinearMap.BilinForm (RatFunc ℚ) V) (t : ι → V)
    (hB : ∀ j ∈ s, ∀ k ∈ s, B (t j) (t k) ∈ regularAtZero)
    (hB0 : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → evalZero (B (t j) (t k)) = 0)
    (hB1 : ∀ j ∈ s, evalZero (B (t j) (t j)) = 1)
    {c : ι → RatFunc ℚ} (h : ∀ k ∈ s, B (∑ j ∈ s, c j • t j) (t k) ∈ regularAtZero) :
    ∀ j ∈ s, c j ∈ regularAtZero := by
  by_contra hcon
  push Not at hcon
  obtain ⟨j₁, hj₁, hc₁⟩ := hcon
  have hne : c j₁ ≠ 0 := fun h0 => hc₁ (h0 ▸ zero_mem _)
  obtain ⟨e, he, j₀, hj₀, hev⟩ := exists_X_zpow_mul_mem_regularAtZero s c ⟨j₁, hj₁, hne⟩
  have he1 : 1 ≤ e := by
    by_contra hlt
    apply hc₁
    have h1 : c j₁ = RatFunc.X ^ (-e) * (RatFunc.X ^ e * c j₁) := by
      rw [← mul_assoc, ← zpow_add₀ RatFunc.X_ne_zero, neg_add_cancel, zpow_zero, one_mul]
    rw [h1]
    exact mul_mem (X_zpow_mem_regularAtZero (by omega)) (he j₁ hj₁)
  have h2 := (evalZero_bilin_sum_smul s B t hB hB0 hB1 he hj₀).2
  have h3 : ∑ j ∈ s, (RatFunc.X ^ e * c j) • t j =
      (RatFunc.X : RatFunc ℚ) • ((RatFunc.X : RatFunc ℚ) ^ (e - 1) • ∑ j ∈ s, c j • t j) := by
    rw [smul_smul, ← zpow_one_add₀ RatFunc.X_ne_zero, add_sub_cancel, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_smul _ _ _
  rw [h3, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
    smul_eq_mul, evalZero_X_mul (mul_mem (X_zpow_mem_regularAtZero (by omega)) (h j₀ hj₀))] at h2
  exact hev h2.symm

/-- An almost orthonormal family is linearly independent. -/
theorem linearIndependent_of_evalZero_bilin {ι : Type*}
    (B : LinearMap.BilinForm (RatFunc ℚ) V) (t : ι → V)
    (hB : ∀ j k, B (t j) (t k) ∈ regularAtZero)
    (hB0 : ∀ j k, j ≠ k → evalZero (B (t j) (t k)) = 0)
    (hB1 : ∀ j, evalZero (B (t j) (t j)) = 1) : LinearIndependent (RatFunc ℚ) t := by
  rw [linearIndependent_iff']
  intro s g hg
  by_contra hcon
  push Not at hcon
  obtain ⟨e, he, j₀, hj₀, hev⟩ := exists_X_zpow_mul_mem_regularAtZero s g hcon
  have h2 := (evalZero_bilin_sum_smul s B t (fun j _ k _ => hB j k)
    (fun j _ k _ hjk => hB0 j k hjk) (fun j _ => hB1 j) he hj₀).2
  have h3 : ∑ j ∈ s, (RatFunc.X ^ e * g j) • t j = 0 := by
    simp_rw [mul_smul]
    rw [← Finset.smul_sum, hg, smul_zero]
  rw [h3, map_zero, LinearMap.zero_apply, evalZero_zero] at h2
  exact hev h2.symm

end Crystal

namespace QuantumGroup

namespace IntegrableModule.RootForm

open scoped Pointwise

open Crystal (regularAtZero evalZero)

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-! ### The monomials span the weight spaces -/

/-- `F_i` maps the vectors of weight `λ - ν` into the image of this weight space under `f̃_i`. -/
theorem exists_kashiwaraF_eq_opF (i : I) {ν : I →₀ ℕ} {y : IntegrableModule.RootForm C n}
    (hy : y ∈ weightSpace C n ν) :
    ∃ z ∈ weightSpace C n ν, kashiwaraF C n i z = opF C n i y := by
  refine Submodule.span_induction
    (p := fun y _ => ∃ z ∈ weightSpace C n ν, kashiwaraF C n i z = opF C n i y) ?_ ?_ ?_ ?_
    (weightSpace_le_span_weightStrings C n i ν hy)
  · rintro _ ⟨m, μ, u, hμ, hu, hE, rfl⟩
    by_cases h0 : dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (LusztigAlgebraB.theta C i) m • u = 0
    · exact ⟨0, zero_mem _, by rw [h0, map_zero, map_zero]⟩
    · obtain ⟨l, hml, hK⟩ := exists_opK_eq_of_dividedPower_smul_ne_zero C n i hu hE h0
      have hmem : dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (LusztigAlgebraB.theta C i) m • u ∈ weightSpace C n ν := by
        have h := dividedPower_theta_smul_mem_weightSpace C n i m hu
        rwa [hμ] at h
      refine ⟨qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ((m : ℤ) + 1) •
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (LusztigAlgebraB.theta C i) m • u), Submodule.smul_mem _ _ hmem, ?_⟩
      rw [map_smul, kashiwaraF_dividedPower_smul C n i hml hE hK, opF_apply, ← mul_smul,
        mul_dividedPower _ _ (qFactorial_X_pow_ne_zero (C.d_pos i) (m + 1)), smul_assoc]
  · exact ⟨0, zero_mem _, by rw [map_zero, map_zero]⟩
  · rintro a b _ _ ⟨za, hza, ha⟩ ⟨zb, hzb, hb⟩
    exact ⟨za + zb, add_mem hza hzb, by rw [map_add, map_add, ha, hb]⟩
  · rintro c b _ ⟨zb, hzb, hb⟩
    exact ⟨c • zb, Submodule.smul_mem _ c hzb, by rw [map_smul, map_smul, hb]⟩

/-- The monomials `f̃_{w₁} ⋯ f̃_{w_r} v_λ` of weight `λ - ξ` span the weight space `V(λ)_ξ` over
`ℚ(q)`. -/
theorem weightSpace_le_span_mono (ξ : I →₀ ℕ) :
    weightSpace C n ξ ≤ Submodule.span (RatFunc ℚ)
      (mono C n '' {w : List I | LusztigFree.weight w = ξ}) := by
  suffices H : ∀ (d : ℕ) (ξ : I →₀ ℕ), ξ.degree = d → weightSpace C n ξ ≤
      Submodule.span (RatFunc ℚ) (mono C n '' {w : List I | LusztigFree.weight w = ξ}) from
    H _ ξ rfl
  intro d
  induction d with
  | zero =>
    intro ξ hξ
    obtain rfl : ξ = 0 := (Finsupp.degree_eq_zero_iff ξ).mp hξ
    rw [show weightSpace C n 0 = _ from weightSpace_zero C n]
    refine Submodule.span_mono ?_
    rintro _ rfl
    exact ⟨[], LusztigFree.weight_nil, mono_nil C n⟩
  | succ d ih =>
    intro ξ hξ
    refine (weightSpace_le_span_wordVector C n ξ).trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨w, hw, rfl⟩
    cases w with
    | nil =>
      exfalso
      rw [LusztigFree.weight_nil] at hw
      rw [← hw, map_zero] at hξ
      exact Nat.succ_ne_zero d hξ.symm
    | cons i w =>
      rw [LusztigFree.weight_cons] at hw
      have hdeg : (LusztigFree.weight w).degree = d := by
        have h1 := congrArg Finsupp.degree hw
        rw [map_add, Finsupp.degree_single, hξ] at h1
        omega
      obtain ⟨z, hz, hzF⟩ := exists_kashiwaraF_eq_opF C n i (wordVector_mem_weightSpace C n w)
      rw [wordVector_cons, ← hzF]
      have hle : Submodule.span (RatFunc ℚ)
          (mono C n '' {v : List I | LusztigFree.weight v = LusztigFree.weight w}) ≤
          (Submodule.span (RatFunc ℚ)
            (mono C n '' {v : List I | LusztigFree.weight v = ξ})).comap
              (kashiwaraF C n i) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨v, hv, rfl⟩
        refine Submodule.subset_span ⟨i :: v, ?_, mono_cons C n i v⟩
        change LusztigFree.weight (i :: v) = ξ
        rw [LusztigFree.weight_cons, show LusztigFree.weight v = LusztigFree.weight w from hv, hw]
      exact hle (ih _ hdeg hz)

/-! ### Representatives of the monomials modulo `q` -/

/-- The length of a word is the height of its weight. -/
theorem length_eq_degree_weight (w : List I) : w.length = (LusztigFree.weight w).degree :=
  (sum_weight_eq_length w).symm

/-- A set of representatives of the monomials of weight `λ - ξ` modulo `q L(λ)`. -/
structure IsMonomialRepresentatives (ξ : I →₀ ℕ) (s : Finset (List I)) : Prop where
  /-- The words of `s` have weight `ξ`. -/
  weight_eq : ∀ w ∈ s, LusztigFree.weight w = ξ
  /-- The monomials of the words of `s` are not in `q L(λ)`. -/
  not_mem : ∀ w ∈ s, mono C n w ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n
  /-- The monomials of the words of `s` are pairwise incongruent modulo `q L(λ)`. -/
  sub_not_mem : ∀ w ∈ s, ∀ w' ∈ s, w ≠ w' →
    mono C n w - mono C n w' ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n
  /-- Every monomial of weight `λ - ξ` outside `q L(λ)` is congruent to a monomial of `s`. -/
  exists_sub_mem : ∀ w, LusztigFree.weight w = ξ →
    mono C n w ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n →
    ∃ w' ∈ s, mono C n w - mono C n w' ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n
  /-- The monomials of the words of `s` span `L(λ)_ξ` over `A₀`. -/
  latticePart_eq : latticePart C n ξ =
    Submodule.span regularAtZero (mono C n '' (s : Set (List I)))

open Classical in
/-- Representatives of the monomials of weight `λ - ξ` modulo `q L(λ)` exist: choose one word in
each class of a monomial outside `q L(λ)`; by Nakayama's lemma their monomials span `L(λ)_ξ` over
`A₀`. -/
theorem exists_isMonomialRepresentatives (ξ : I →₀ ℕ) :
    ∃ s : Finset (List I), IsMonomialRepresentatives C n ξ s := by
  set qL := (RatFunc.X : RatFunc ℚ) • crystalLattice C n with hqL
  let π : List I → IntegrableModule.RootForm C n ⧸ qL := fun w => Submodule.Quotient.mk (mono C n w)
  let T : Finset (List I) :=
    (LusztigFree.finite_setOf_weight_eq ξ).toFinset.filter fun w => mono C n w ∉ qL
  have hT : ∀ w, w ∈ T ↔ LusztigFree.weight w = ξ ∧ mono C n w ∉ qL := by
    intro w
    rw [Finset.mem_filter, Set.Finite.mem_toFinset]
    rfl
  let g : (IntegrableModule.RootForm C n ⧸ qL) → List I := fun b =>
    if h : ∃ w ∈ T, π w = b then h.choose else []
  have hg : ∀ b ∈ T.image π, g b ∈ T ∧ π (g b) = b := by
    intro b hb
    obtain ⟨w, hw, hwb⟩ := Finset.mem_image.mp hb
    have h : ∃ w ∈ T, π w = b := ⟨w, hw, hwb⟩
    have hgb : g b = h.choose := dif_pos h
    rw [hgb]
    exact h.choose_spec
  have hπ : ∀ w w', π w = π w' ↔ mono C n w - mono C n w' ∈ qL :=
    fun w w' => Submodule.Quotient.eq qL
  refine ⟨(T.image π).image g, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro w hw
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hw
    exact ((hT _).mp (hg b hb).1).1
  · intro w hw
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hw
    exact ((hT _).mp (hg b hb).1).2
  · intro w hw w' hw' hne hmem
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hw'
    apply hne
    have h1 := (hπ _ _).mpr hmem
    rw [(hg b hb).2, (hg b' hb').2] at h1
    rw [h1]
  · intro w hw hwq
    have hwT : w ∈ T := (hT w).mpr ⟨hw, hwq⟩
    have hb : π w ∈ T.image π := Finset.mem_image_of_mem π hwT
    refine ⟨g (π w), Finset.mem_image_of_mem g hb, ?_⟩
    exact (hπ _ _).mp (hg _ hb).2.symm
  · have hmem : ∀ w ∈ (T.image π).image g, mono C n w ∈ latticePart C n ξ := by
      intro w hw
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hw
      have h1 := mono_mem_latticePart C n (g b)
      rwa [((hT _).mp (hg b hb).1).1] at h1
    have hN : Submodule.span regularAtZero
        (mono C n '' (((T.image π).image g : Finset (List I)) : Set (List I))) ≤
        latticePart C n ξ := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨w, hw, rfl⟩
      exact hmem w (Finset.mem_coe.mp hw)
    refine (Crystal.eq_of_le_of_le_sup_X_smul (latticePart_fg C n ξ) hN ?_).symm
    nth_rewrite 1 [latticePart_eq_span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨w, hw, rfl⟩
    have hw' : LusztigFree.weight w = ξ := hw
    have hwW : mono C n w ∈ weightSpace C n ξ := by
      have h1 := mono_mem_weightSpace C n w
      rwa [hw'] at h1
    by_cases hwq : mono C n w ∈ qL
    · exact Submodule.mem_sup_right (mem_X_smul_latticePart C n hwq hwW)
    · have hwT : w ∈ T := (hT w).mpr ⟨hw', hwq⟩
      have hb : π w ∈ T.image π := Finset.mem_image_of_mem π hwT
      have h1 : mono C n w - mono C n (g (π w)) ∈ qL := (hπ _ _).mp (hg _ hb).2.symm
      have h2 : mono C n (g (π w)) ∈ latticePart C n ξ :=
        hmem _ (Finset.mem_image_of_mem g hb)
      have h3 : mono C n w = mono C n (g (π w)) +
          (mono C n w - mono C n (g (π w))) := by abel
      rw [SetLike.mem_coe, h3]
      exact Submodule.add_mem_sup
        (Submodule.subset_span ⟨_, Finset.mem_coe.mpr (Finset.mem_image_of_mem g hb), rfl⟩)
        (mem_X_smul_latticePart C n h1 (sub_mem hwW h2.2))

variable {C n}

/-! ### Orthonormality of the representatives and self-duality of the lattice -/

section Orthonormal

variable {l : ℕ} {ξ : I →₀ ℕ} {s : Finset (List I)}

/-- The monomials of a set of representatives lie in `L(λ)_ξ`. -/
theorem IsMonomialRepresentatives.mono_mem (hs : IsMonomialRepresentatives C n ξ s)
    {w : List I} (hw : w ∈ s) : mono C n w ∈ latticePart C n ξ := by
  have h := mono_mem_latticePart C n w
  rwa [hs.weight_eq w hw] at h

/-- The polarization of two monomials of a set of representatives is regular at `q = 0`. -/
theorem IsMonomialRepresentatives.polarization_mem (hs : IsMonomialRepresentatives C n ξ s)
    (hO1 : FormRegular C n l) (hξ : ξ.degree ≤ l) {w w' : List I} (hw : w ∈ s) (hw' : w' ∈ s) :
    polarization C n (mono C n w) (mono C n w') ∈ regularAtZero :=
  hO1 ξ hξ _ (hs.mono_mem hw) _ (hs.mono_mem hw')

/-- The monomials of a set of representatives have norm `1` at `q = 0`. -/
theorem IsMonomialRepresentatives.evalZero_polarization_self
    (hs : IsMonomialRepresentatives C n ξ s) (hO2 : FormOrthonormal C n l) (hξ : ξ.degree ≤ l)
    {w : List I} (hw : w ∈ s) :
    evalZero (polarization C n (mono C n w) (mono C n w)) = 1 := by
  have hlen : w.length ≤ l := by
    rw [length_eq_degree_weight, hs.weight_eq w hw]
    exact hξ
  refine (hO2 w w hlen rfl (hs.not_mem w hw) (hs.not_mem w hw)).1 ?_
  rw [sub_self]
  exact zero_mem _

/-- Two different monomials of a set of representatives are orthogonal at `q = 0`. -/
theorem IsMonomialRepresentatives.evalZero_polarization_of_ne
    (hs : IsMonomialRepresentatives C n ξ s) (hO2 : FormOrthonormal C n l) (hξ : ξ.degree ≤ l)
    {w w' : List I} (hw : w ∈ s) (hw' : w' ∈ s) (hne : w ≠ w') :
    evalZero (polarization C n (mono C n w) (mono C n w')) = 0 := by
  have hlen : w.length ≤ l := by
    rw [length_eq_degree_weight, hs.weight_eq w hw]
    exact hξ
  exact (hO2 w w' hlen ((hs.weight_eq w hw).trans (hs.weight_eq w' hw').symm)
    (hs.not_mem w hw) (hs.not_mem w' hw')).2 (hs.sub_not_mem w hw w' hw' hne)

/-- The monomials of a set of representatives span the weight space `V(λ)_ξ` over `ℚ(q)`. -/
theorem IsMonomialRepresentatives.weightSpace_le_span (hs : IsMonomialRepresentatives C n ξ s) :
    weightSpace C n ξ ≤
      Submodule.span (RatFunc ℚ) (Set.range fun w : s => mono C n (w : List I)) := by
  have hrange : (Set.range fun w : s => mono C n (w : List I)) =
      mono C n '' (s : Set (List I)) := by
    ext x
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨w, w.2, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨w, hw⟩, rfl⟩
  rw [hrange]
  refine (weightSpace_le_span_mono C n ξ).trans (Submodule.span_le.mpr ?_)
  rintro _ ⟨w, hw, rfl⟩
  have hw' : LusztigFree.weight w = ξ := hw
  have h1 : mono C n w ∈ latticePart C n ξ := by
    have h := mono_mem_latticePart C n w
    rwa [hw'] at h
  rw [hs.latticePart_eq] at h1
  exact Submodule.span_le_restrictScalars regularAtZero (RatFunc ℚ) _ h1

/-- The lattice `L(λ)` is self-dual in the weights of height at most `l`: a vector of weight
`λ - ξ` whose polarization with every vector of `L(λ)_ξ` is regular at `q = 0` lies in `L(λ)`. -/
theorem mem_crystalLattice_of_polarization_mem (hO1 : FormRegular C n l)
    (hO2 : FormOrthonormal C n l) (hξ : ξ.degree ≤ l) {x : IntegrableModule.RootForm C n}
    (hx : x ∈ weightSpace C n ξ)
    (h : ∀ y ∈ latticePart C n ξ, polarization C n x y ∈ regularAtZero) :
    x ∈ crystalLattice C n := by
  obtain ⟨s, hs⟩ := exists_isMonomialRepresentatives C n ξ
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (RatFunc ℚ)).mp
    (hs.weightSpace_le_span hx)
  have hc := Crystal.mem_regularAtZero_of_bilin_sum_smul_mem Finset.univ (polarization C n)
    (fun w : s => mono C n (w : List I))
    (fun w _ w' _ => hs.polarization_mem hO1 hξ w.2 w'.2)
    (fun w _ w' _ hne => hs.evalZero_polarization_of_ne hO2 hξ w.2 w'.2
      (fun h => hne (Subtype.ext h)))
    (fun w _ => hs.evalZero_polarization_self hO2 hξ w.2)
    (c := c) (fun w _ => h _ (hs.mono_mem w.2))
  refine sum_mem fun w _ => ?_
  exact (crystalLattice C n).smul_mem ⟨c w, hc w (Finset.mem_univ w)⟩
    (mono_mem_crystalLattice C n w)

/-- A vector of `L(λ)_ξ`, `|ξ| ≤ l`, whose polarization with every monomial of weight `λ - ξ`
outside `q L(λ)` vanishes at `q = 0`, lies in `q L(λ)`. -/
theorem mem_X_smul_crystalLattice_of_evalZero_eq_zero (hO1 : FormRegular C n l)
    (hO2 : FormOrthonormal C n l) (hξ : ξ.degree ≤ l) {x : IntegrableModule.RootForm C n}
    (hx : x ∈ latticePart C n ξ)
    (h : ∀ w, LusztigFree.weight w = ξ →
      mono C n w ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n →
      evalZero (polarization C n x (mono C n w)) = 0) :
    x ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
  obtain ⟨s, hs⟩ := exists_isMonomialRepresentatives C n ξ
  have hrange : mono C n '' (s : Set (List I)) =
      Set.range fun w : s => mono C n (w : List I) := by
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨w, hw⟩, rfl⟩
    · rintro ⟨w, rfl⟩
      exact ⟨w, w.2, rfl⟩
  rw [hs.latticePart_eq, hrange] at hx
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun regularAtZero).mp hx
  have hev : ∀ k : s, evalZero ((a k : RatFunc ℚ)) = 0 := by
    intro k
    have h1 := (Crystal.evalZero_bilin_sum_smul Finset.univ (polarization C n)
      (fun w : s => mono C n (w : List I))
      (fun w _ w' _ => hs.polarization_mem hO1 hξ w.2 w'.2)
      (fun w _ w' _ hne => hs.evalZero_polarization_of_ne hO2 hξ w.2 w'.2
        (fun h => hne (Subtype.ext h)))
      (fun w _ => hs.evalZero_polarization_self hO2 hξ w.2)
      (c := fun w => (a w : RatFunc ℚ)) (fun w _ => (a w).2) (Finset.mem_univ k)).2
    rw [← h1]
    exact h _ (hs.weight_eq _ k.2) (hs.not_mem _ k.2)
  rw [Crystal.mem_X_smul_iff, Finset.smul_sum]
  refine sum_mem fun w _ => ?_
  obtain ⟨b, hb, hab⟩ := (Crystal.evalZero_eq_zero_iff (a w).2).mp (hev w)
  have h2 : (RatFunc.X : RatFunc ℚ)⁻¹ • a w • mono C n (w : List I) =
      (⟨b, hb⟩ : regularAtZero) • mono C n (w : List I) := by
    change (RatFunc.X : RatFunc ℚ)⁻¹ • ((a w : RatFunc ℚ) • mono C n (w : List I)) =
      b • mono C n (w : List I)
    rw [hab, smul_smul, inv_mul_cancel_left₀ RatFunc.X_ne_zero]
  rw [h2]
  exact (crystalLattice C n).smul_mem _ (mono_mem_crystalLattice C n w)

end Orthonormal

/-! ### The statements in terms of the induction hypothesis -/

section Contract

variable {l : ℕ} {n : I → ℕ} {ξ : I →₀ ℕ}

/-- Self-duality of `L(λ)` from the induction hypothesis: a vector of weight `λ - ξ`, `|ξ| ≤ l`,
whose polarization with every vector of `L(λ)_ξ` is regular at `q = 0`, lies in `L(λ)`. -/
theorem LoopInv.mem_of_form_mem (h : LoopInv C l) (hξ : ξ.degree ≤ l)
    {x : IntegrableModule.RootForm C n} (hx : x ∈ weightSpace C n ξ)
    (hf : ∀ y ∈ crystalLattice C n, y ∈ weightSpace C n ξ →
      polarization C n x y ∈ regularAtZero) :
    x ∈ crystalLattice C n :=
  mem_crystalLattice_of_polarization_mem (h.formRegular n) (h.formOrthonormal n) hξ hx
    fun y hy => hf y hy.1 hy.2

/-- From the induction hypothesis: a vector of `L(λ)_ξ`, `|ξ| ≤ l`, whose polarization with
every monomial of weight `λ - ξ` outside `q L(λ)` vanishes at `q = 0`, lies in `q L(λ)`. -/
theorem LoopInv.mem_smul_of_form (h : LoopInv C l) (hξ : ξ.degree ≤ l)
    {x : IntegrableModule.RootForm C n} (hx : x ∈ crystalLattice C n) (hxξ : x ∈ weightSpace C n ξ)
    (hf : ∀ w : List I, LusztigFree.weight w = ξ →
      mono C n w ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n →
      evalZero (polarization C n x (mono C n w)) = 0) :
    x ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n :=
  mem_X_smul_crystalLattice_of_evalZero_eq_zero (h.formRegular n) (h.formOrthonormal n) hξ
    ⟨hx, hxξ⟩ hf

/-- Every vector of a weight space of `V(λ)` is brought into `L(λ)` by a power of `q`. -/
theorem exists_pow_smul_mem_crystalLattice {x : IntegrableModule.RootForm C n}
    (hx : x ∈ weightSpace C n ξ) :
    ∃ N : ℕ, (RatFunc.X : RatFunc ℚ) ^ N • x ∈ crystalLattice C n := by
  have hpow : ∀ (M : ℕ) {y : IntegrableModule.RootForm C n}, y ∈ crystalLattice C n →
      (RatFunc.X : RatFunc ℚ) ^ M • y ∈ crystalLattice C n := fun M y hy =>
    Submodule.smul_mem _
      (⟨RatFunc.X ^ M, pow_mem Crystal.X_mem_regularAtZero M⟩ : regularAtZero) hy
  refine Submodule.span_induction (p := fun x _ => ∃ N : ℕ,
    (RatFunc.X : RatFunc ℚ) ^ N • x ∈ crystalLattice C n) ?_ ?_ ?_ ?_
    (weightSpace_le_span_mono C n ξ hx)
  · rintro _ ⟨w, -, rfl⟩
    exact ⟨0, by rw [pow_zero, one_smul]; exact mono_mem_crystalLattice C n w⟩
  · exact ⟨0, by rw [smul_zero]; exact zero_mem _⟩
  · rintro a b _ _ ⟨N, hN⟩ ⟨M, hM⟩
    refine ⟨N + M, ?_⟩
    have e : (RatFunc.X : RatFunc ℚ) ^ (N + M) • (a + b) =
        (RatFunc.X : RatFunc ℚ) ^ M • ((RatFunc.X : RatFunc ℚ) ^ N • a) +
          (RatFunc.X : RatFunc ℚ) ^ N • ((RatFunc.X : RatFunc ℚ) ^ M • b) := by
      rw [smul_add, smul_smul, smul_smul, ← pow_add, ← pow_add, add_comm M N]
    rw [e]
    exact add_mem (hpow M hN) (hpow N hM)
  · rintro c b _ ⟨N, hN⟩
    obtain ⟨M, hM⟩ : ∃ M : ℕ, (RatFunc.X : RatFunc ℚ) ^ M * c ∈ regularAtZero := by
      rcases eq_or_ne c 0 with rfl | hc
      · exact ⟨0, by rw [mul_zero]; exact zero_mem _⟩
      · obtain ⟨k, u, hu, rfl⟩ := Crystal.exists_zpow_mul_unit hc
        refine ⟨(-k).toNat, ?_⟩
        rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ RatFunc.X_ne_zero]
        exact mul_mem (Crystal.X_zpow_mem_regularAtZero (by omega)) hu.mem
    refine ⟨N + M, ?_⟩
    have e : (RatFunc.X : RatFunc ℚ) ^ (N + M) • c • b =
        ((RatFunc.X : RatFunc ℚ) ^ M * c) • ((RatFunc.X : RatFunc ℚ) ^ N • b) := by
      rw [smul_smul, smul_smul, pow_add]
      ring_nf
    rw [e]
    exact Submodule.smul_mem _ (⟨_, hM⟩ : regularAtZero) hN

/-- Under the induction hypothesis at height `l`, every vector of weight `λ - ξ`, `|ξ| ≤ l + 1`,
is brought into `L(λ)` by a power of `q`.  (This holds for every weight:
`exists_pow_smul_mem_crystalLattice`.) -/
theorem LoopInv.exists_pow_smul_mem (_h : LoopInv C l) (_hξ : ξ.degree ≤ l + 1)
    {x : IntegrableModule.RootForm C n} (hx : x ∈ weightSpace C n ξ) :
    ∃ N : ℕ, (RatFunc.X : RatFunc ℚ) ^ N • x ∈ crystalLattice C n :=
  exists_pow_smul_mem_crystalLattice hx

end Contract

end IntegrableModule.RootForm

end QuantumGroup
