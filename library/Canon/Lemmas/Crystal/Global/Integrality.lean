/-
The lower global basis of `f` is a basis of Lusztig's integral form and is almost orthonormal.
-/
import Canon.Lemmas.Crystal.Global.Depth
import Canon.Lemmas.Crystal.Global.Final
import Canon.Lemmas.Crystal.Global.FormIntegral
import Canon.Lemmas.Crystal.Global.Gram
import Canon.Lemmas.QuantumGroup.IntegerLaurent
import Canon.Lemmas.Crystal.InfinityImage
import Canon.Lemmas.Crystal.HighestWeightImage
import Canon.Lemmas.Crystal.GlobalImage

/-!
# Integrality of the lower global basis

Kashiwara's lower global basis of the negative part `f` is constructed inside the form of `f`
over `ℚ[q, q⁻¹]`.  This file shows that it lies in Lusztig's form over `ℤ[q, q⁻¹]`, spans it,
and is almost orthonormal for Lusztig's form; with the invariance under the bar involution these
are the properties that characterise Lusztig's canonical basis up to signs.

The proof is an induction on the height and, in a given weight, a downward induction on the
depth along a ladder `θ_i^(c) g`: the member `G` of the global basis attached to `(c, g)` is
`θ_i^(c) g - ∑ τ_j G_j` over deeper members `G_j`, with bar-invariant coefficients `τ_j` in
`ℚ[q, q⁻¹]`.  Pairing with a deeper `G_k` gives `∑ τ_j (G_j, G_k) = (θ_i^(c) g, G_k) - (G, G_k)`,
whose Laurent expansion at `q = 0` has integer coefficients in degrees `≤ 0`; the Gram matrix
`(G_j, G_k)` has integral expansions and value `δ` at `q = 0`, so the `τ_j` have integer
coefficients in degrees `≤ 0`, and all their coefficients are integers by bar-invariance.

## Main statements

* `QuantumGroup.LusztigAlgebraB.mem_integralForm_of_mem_globalBasis`: the global basis lies in
  the integral form.
* `QuantumGroup.LusztigAlgebraB.isAlmostOrthonormal_globalBasis`: `(G, G') ∈ δ + q ℤ[[q]]`.
* `QuantumGroup.LusztigAlgebraB.span_int_globalBasis`: the global basis spans the integral form
  over `ℤ[q, q⁻¹]`.
-/

namespace QuantumGroup

open scoped Pointwise RatFunc

open Crystal (regularAtZero evalZero)

/-- A rational function that is regular at `q = 0` with value `0` there has no coefficient of
degree `≤ 0` in its Laurent expansion. -/
theorem coeff_eq_zero_of_evalZero_eq_zero {a : RatFunc ℚ} (h0 : a ∈ regularAtZero)
    (h1 : evalZero a = 0) {t : ℤ} (ht : t ≤ 0) :
    (algebraMap (RatFunc ℚ) (LaurentSeries ℚ) a).coeff t = 0 := by
  obtain ⟨y, hy, rfl⟩ := (Crystal.evalZero_eq_zero_iff h0).mp h1
  obtain ⟨p, hp⟩ := exists_ofPowerSeries_eq_of_mem_regularAtZero hy
  rw [map_mul, hp, RatFunc.coe_X, ← HahnSeries.ofPowerSeries_X, ← map_mul]
  exact coeff_ofPowerSeries_X_mul_of_nonpos p ht

namespace LusztigAlgebraB

variable {I : Type*} {C : CartanDatum I}

/-- Two members of the global basis with the same class modulo `q L(∞)` are equal. -/
theorem eq_of_mk_eq_of_mem_globalBasis (h : IntegrableModule.RootForm.LoopOutput C)
    (hf : ∀ r, GlobalInv C r) {G G' : LusztigAlgebraB C} (hG : G ∈ globalBasis C)
    (hG' : G' ∈ globalBasis C)
    (hmk : (Submodule.Quotient.mk G : LusztigAlgebraB C ⧸
      (RatFunc.X : RatFunc ℚ) • crystalLattice C) = Submodule.Quotient.mk G') : G = G' :=
  ((global_basis_of_globalInv h (toSubmodule_rationalForm_le_iSup C) hf).2.1 _
    (mk_mem_crystalImage_of_mem_globalBasis hG)).unique ⟨hG, rfl⟩ ⟨hG', hmk.symm⟩

/-- Every member of the global basis is homogeneous. -/
theorem exists_mem_weightSpace_of_mem_globalBasis (h : IntegrableModule.RootForm.LoopOutput C)
    (hf : ∀ r, GlobalInv C r) {G : LusztigAlgebraB C} (hG : G ∈ globalBasis C) :
    ∃ ξ : I →₀ ℕ, G ∈ weightSpace C ξ := by
  obtain ⟨hG0, w, hw⟩ :=
    (mk_mem_crystalImage_iff C).mp (mk_mem_crystalImage_of_mem_globalBasis hG)
  have hw0 : mono C w ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C := by
    intro hc
    have h1 := add_mem hw hc
    rw [sub_add_cancel] at h1
    exact hG0 h1
  obtain ⟨G', hG', hG'w, hG'm⟩ := (hf w.length).exists_mk w le_rfl hw0
  have h1 : G = G' := by
    refine eq_of_mk_eq_of_mem_globalBasis h hf hG hG' ((Submodule.Quotient.eq _).mpr ?_)
    have h2 := sub_mem hw hG'm
    rwa [sub_sub_sub_cancel_right] at h2
  exact ⟨_, h1 ▸ hG'w⟩

open Classical in
/-- The global basis is orthonormal at `q = 0` for Lusztig's form. -/
theorem evalZero_form_of_mem_globalBasis (h : IntegrableModule.RootForm.LoopOutput C)
    (hf : ∀ r, GlobalInv C r) {G G' : LusztigAlgebraB C} (hG : G ∈ globalBasis C)
    (hG' : G' ∈ globalBasis C) : evalZero (form C G G') = if G = G' then 1 else 0 := by
  rw [h.evalZero_form_of_mk_mem_crystalImage (mk_mem_crystalImage_of_mem_globalBasis hG)
    (mk_mem_crystalImage_of_mem_globalBasis hG')]
  by_cases hGG : G = G'
  · rw [if_pos hGG, if_pos (by rw [hGG])]
  · rw [if_neg hGG, if_neg fun hc => hGG (eq_of_mk_eq_of_mem_globalBasis h hf hG hG' hc)]

/-- The member of weight `0` of the global basis is `1`. -/
theorem eq_one_of_mem_globalBasis_of_mem_weightSpace_zero {G : LusztigAlgebraB C}
    (hG : G ∈ globalBasis C) (hG0 : G ∈ weightSpace C 0) : G = 1 := by
  rw [weightSpace_zero, Submodule.mem_span_singleton] at hG0
  obtain ⟨a, rfl⟩ := hG0
  obtain ⟨h1, h2, h3, h4⟩ := (mem_globalBasis_iff C).mp hG
  have ha : a ∈ laurentSubalgebra ℚ ℚ :=
    (smul_one_mem_integralForm_iff C (laurentSubalgebra ℚ ℚ) a).mp h1
  have ha0 : a ∈ regularAtZero := (smul_one_mem_crystalLattice_iff C a).mp h2
  have hab : ratFuncBar a = a := (bar_smul_one_eq_iff C a).mp h3
  obtain ⟨y, hy, hay⟩ := (mk_smul_one_mem_crystalImage_iff C a).mp h4
  obtain ⟨c, hc⟩ := Crystal.exists_rat_eq_of_mem_laurentSubalgebra_of_bar_mem ha ha0
    (by rw [hab]; exact ha0)
  have hc1 : c = 1 := by
    have h5 := Crystal.evalZero_one_add_X_mul hy
    rw [← hay, hc, Crystal.evalZero_algebraMap] at h5
    exact h5
  rw [hc, hc1, map_one, one_smul]

/-- The depth of a pair of the ladder in weight `ξ` is at most the height of `ξ`. -/
theorem lowerIndex_fst_le (i : I) (ξ : I →₀ ℕ) (j : lowerIndex C i ξ) : j.1.1 ≤ ξ.degree := by
  obtain ⟨-, -, ⟨η, hη, -⟩, -⟩ := j.2
  have h1 := congrArg Finsupp.degree hη
  rw [map_add, Finsupp.degree_single] at h1
  omega

/-- **Integrality along a ladder.**  If the products `θ_i^(c) g` of the ladder of weight `ξ`
along `θ_i` lie in the integral form of `f`, then so do the members of the global basis
attached to the ladder. -/
theorem ladder_mem_integralForm (h : IntegrableModule.RootForm.LoopOutput C) (hf : ∀ r, GlobalInv C r)
    (i : I) (ξ : I →₀ ℕ) (Gl : lowerIndex C i ξ → LusztigAlgebraB C)
    (hG1 : ∀ j, Gl j ∈ globalBasis C)
    (hG4 : ∀ j, lowerProduct C i ξ j - Gl j ∈ Submodule.span (laurentSubalgebra ℚ ℚ)
      (Gl '' {j' | j.1.1 < j'.1.1}))
    (hinj : Function.Injective Gl)
    (hT : ∀ j, lowerProduct C i ξ j ∈ integralForm C) (j : lowerIndex C i ξ) :
    Gl j ∈ integralForm C := by
  classical
  suffices H : ∀ (k : ℕ) (j : lowerIndex C i ξ), ξ.degree - j.1.1 = k → Gl j ∈ integralForm C from
    H _ j rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro j hjk
    have ih' : ∀ j' : lowerIndex C i ξ, j.1.1 < j'.1.1 → Gl j' ∈ integralForm C := by
      intro j' hj'
      have h1 := lowerIndex_fst_le i ξ j'
      exact ih (ξ.degree - j'.1.1) (by omega) j' rfl
    obtain ⟨l, hl, hlx⟩ := (Finsupp.mem_span_image_iff_linearCombination _).mp (hG4 j)
    have hsupp : ∀ j' ∈ l.support, j.1.1 < j'.1.1 := fun j' hj' => hl hj'
    have hsum : ∑ j' ∈ l.support, ((l j' : laurentSubalgebra ℚ ℚ) : RatFunc ℚ) • Gl j' =
        lowerProduct C i ξ j - Gl j := by
      rw [← hlx, Finsupp.linearCombination_apply, Finsupp.sum]
      rfl
    -- the coefficients are bar-invariant
    have hind : LinearIndependent (RatFunc ℚ) Gl := by
      have h1 := (global_basis_of_globalInv h (toSubmodule_rationalForm_le_iSup C) hf).2.2.2.2.1
      have h2 : Function.Injective (fun j => (⟨Gl j, hG1 j⟩ : globalBasis C)) := by
        intro j₁ j₂ h12
        exact hinj (congrArg Subtype.val h12)
      exact h1.comp _ h2
    have hTbar : bar C (lowerProduct C i ξ j) = lowerProduct C i ξ j := by
      unfold lowerProduct
      rw [map_mul, bar_dividedPower_theta, j.2.2.1.2.2.1]
    have hbar : ∀ j' ∈ l.support,
        ratFuncBar ((l j' : laurentSubalgebra ℚ ℚ) : RatFunc ℚ) = (l j' : RatFunc ℚ) := by
      have h1 : ∑ j' ∈ l.support, ((l j' : RatFunc ℚ) -
          ratFuncBar ((l j' : laurentSubalgebra ℚ ℚ) : RatFunc ℚ)) • Gl j' = 0 := by
        have h2 := congrArg (bar C) hsum
        rw [map_sub, hTbar, (hG1 j).2.2.1, map_sum] at h2
        simp only [sub_smul, Finset.sum_sub_distrib]
        rw [hsum, ← h2, sub_eq_zero]
        refine Finset.sum_congr rfl fun j' _ => ?_
        rw [bar_smul, (hG1 j').2.2.1]
      intro j' hj'
      have h3 := linearIndependent_iff'.mp hind l.support _ h1 j' hj'
      exact (sub_eq_zero.mp h3).symm
    -- the Gram system
    have hgram := exists_int_coeff_of_gram_evalZero l.support
      (fun j' j'' => form C (Gl j') (Gl j''))
      (fun j' hj' j'' hj'' =>
        form_mem_integerExpansion C (ih' j' (hsupp j' hj')) (ih' j'' (hsupp j'' hj'')))
      (fun j' _ j'' _ => h.form_mem_regularAtZero (hG1 j').2.1 (hG1 j'').2.1)
      (fun j' _ j'' _ => by
        rw [evalZero_form_of_mem_globalBasis h hf (hG1 j') (hG1 j'')]
        by_cases hjj : j' = j''
        · rw [if_pos hjj, if_pos (congrArg Gl hjj)]
        · rw [if_neg hjj, if_neg fun hc => hjj (hinj hc)])
      (fun j' => ((l j' : laurentSubalgebra ℚ ℚ) : RatFunc ℚ)) 0
      (fun j'' hj'' t ht => by
        have h1 : ∑ j' ∈ l.support, ((l j' : laurentSubalgebra ℚ ℚ) : RatFunc ℚ) *
            form C (Gl j') (Gl j'') =
            form C (lowerProduct C i ξ j) (Gl j'') - form C (Gl j) (Gl j'') := by
          rw [← LinearMap.sub_apply, ← map_sub, ← hsum, map_sum, LinearMap.sum_apply]
          refine Finset.sum_congr rfl fun j' _ => ?_
          rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
        have hne : Gl j ≠ Gl j'' := by
          intro hc
          have h2 := hsupp j'' hj''
          rw [← hinj hc] at h2
          exact lt_irrefl _ h2
        have h3 := evalZero_form_of_mem_globalBasis h hf (hG1 j) (hG1 j'')
        rw [if_neg hne] at h3
        obtain ⟨z, hz⟩ := form_mem_integerExpansion C (hT j) (ih' j'' (hsupp j'' hj'')) t
        refine ⟨z, ?_⟩
        rw [h1, map_sub, HahnSeries.coeff_sub, hz, coeff_eq_zero_of_evalZero_eq_zero
          (h.form_mem_regularAtZero (hG1 j).2.1 (hG1 j'').2.1) h3 ht, sub_zero])
    have hZ : ∀ j' ∈ l.support, ((l j' : laurentSubalgebra ℚ ℚ) : RatFunc ℚ) ∈
        laurentSubalgebra ℤ ℚ := fun j' hj' =>
      mem_laurentSubalgebra_int_of_ratFuncBar_eq (l j').2 (hbar j' hj') (hgram j' hj')
    have hfin : Gl j = lowerProduct C i ξ j -
        ∑ j' ∈ l.support, ((l j' : laurentSubalgebra ℚ ℚ) : RatFunc ℚ) • Gl j' := by
      rw [hsum, sub_sub_cancel]
    rw [hfin]
    exact sub_mem (hT j) (sum_mem fun j' hj' =>
      smul_mem_integralForm C (laurentSubalgebra ℤ ℚ) (hZ j' hj') (ih' j' (hsupp j' hj')))

/-- **The global basis lies in Lusztig's integral form.**  Every member of the lower global
basis of `f` is a combination, with coefficients in `ℤ[q, q⁻¹]`, of products of divided
powers. -/
theorem mem_integralForm_of_mem_globalBasis (h : IntegrableModule.RootForm.LoopOutput C)
    (hf : ∀ r, GlobalInv C r) {G : LusztigAlgebraB C} (hG : G ∈ globalBasis C) :
    G ∈ integralForm C := by
  obtain ⟨ξ, hGξ⟩ := exists_mem_weightSpace_of_mem_globalBasis h hf hG
  suffices H : ∀ (r : ℕ) (ξ : I →₀ ℕ) (G : LusztigAlgebraB C), ξ.degree = r → G ∈ globalBasis C →
      G ∈ weightSpace C ξ → G ∈ integralForm C from H _ ξ G rfl hG hGξ
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro ξ G hr hG hGξ
    by_cases hξ : ξ = 0
    · subst hξ
      rw [eq_one_of_mem_globalBasis_of_mem_weightSpace_zero hG hGξ]
      exact one_mem _
    · obtain ⟨i, c, g, η, hc, hg, hgη, hηξ, hgE, hGg, -⟩ :=
        exists_sub_mem_lowerForm h hf hξ hG hGξ
      have hE : kashiwaraE C i G ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C := by
        intro hcon
        obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
        have h1 := h.kashiwaraE_mem_X_smul i hGg
        rw [map_sub, pow_succ', Module.End.mul_apply, kashiwaraE_kashiwaraF_apply] at h1
        have h2 := sub_mem hcon h1
        rw [sub_sub_cancel] at h2
        exact ((mk_mem_crystalImage_iff C).mp
          (mk_kashiwaraF_pow_mem_crystalImage h i c'
            (mk_mem_crystalImage_of_mem_globalBasis hg))).1 h2
      obtain ⟨Gl, hG1, -, -, hG4, -, hinj, -, hG8⟩ := exists_ladder h hf i ξ
      obtain ⟨j, rfl⟩ := hG8 G hG hGξ hE
      refine ladder_mem_integralForm h hf i ξ Gl hG1 hG4 hinj ?_ j
      rintro ⟨⟨c', g'⟩, hc', hg', ⟨η', hη', hgη'⟩, hgE'⟩
      have hdeg : η'.degree < r := by
        have h1 := congrArg Finsupp.degree hη'
        rw [map_add, Finsupp.degree_single, hr] at h1
        simp only at hc' h1
        omega
      exact mul_mem (dividedPower_theta_mem_integralForm C (laurentSubalgebra ℤ ℚ) i c')
        (ih _ hdeg η' g' rfl hg' hgη')

/-- **The global basis is almost orthonormal.**  For `G`, `G'` in the lower global basis of `f`,
the value `(G, G')` of Lusztig's form has Laurent expansion in `δ + q ℤ[[q]]`. -/
theorem isAlmostOrthonormal_globalBasis (h : IntegrableModule.RootForm.LoopOutput C)
    (hf : ∀ r, GlobalInv C r) : IsAlmostOrthonormal C (globalBasis C) :=
  isAlmostOrthonormal_of_evalZero C _ (fun _ hb => mem_integralForm_of_mem_globalBasis h hf hb)
    (fun _ hb _ hb' => h.form_mem_regularAtZero hb.2.1 hb'.2.1)
    (fun _ hb _ hb' => evalZero_form_of_mem_globalBasis h hf hb hb')

/-- **The global basis spans Lusztig's integral form** over `ℤ[q, q⁻¹]`. -/
theorem span_int_globalBasis (h : IntegrableModule.RootForm.LoopOutput C) (hf : ∀ r, GlobalInv C r) :
    Submodule.span (laurentSubalgebra ℤ ℚ) (globalBasis C) =
      Subalgebra.toSubmodule (integralForm C) := by
  classical
  refine le_antisymm (Submodule.span_le.mpr fun G hG =>
    mem_integralForm_of_mem_globalBasis h hf hG) ?_
  intro x hx
  have hxA : x ∈ Submodule.span (laurentSubalgebra ℚ ℚ) (globalBasis C) := by
    rw [(global_basis_of_globalInv h (toSubmodule_rationalForm_le_iSup C) hf).2.2.2.1]
    exact mem_rationalForm_of_mem_integralForm C hx
  obtain ⟨l, hlx⟩ := (Finsupp.mem_span_iff_linearCombination _ _ _).mp hxA
  have hsum : ∑ G ∈ l.support, ((l G : laurentSubalgebra ℚ ℚ) : RatFunc ℚ) •
      (G : LusztigAlgebraB C) = x := by
    rw [← hlx, Finsupp.linearCombination_apply, Finsupp.sum]
    rfl
  have hgram : ∀ G ∈ l.support, ((l G : laurentSubalgebra ℚ ℚ) : RatFunc ℚ) ∈
      integerExpansion := by
    intro G hG t
    refine exists_int_coeff_of_gram_evalZero l.support
      (fun G' G'' : globalBasis C => form C (G' : LusztigAlgebraB C) G'')
      (fun G' _ G'' _ => form_mem_integerExpansion C
        (mem_integralForm_of_mem_globalBasis h hf G'.2)
        (mem_integralForm_of_mem_globalBasis h hf G''.2))
      (fun G' _ G'' _ => h.form_mem_regularAtZero G'.2.2.1 G''.2.2.1)
      (fun G' _ G'' _ => by
        rw [evalZero_form_of_mem_globalBasis h hf G'.2 G''.2]
        by_cases hGG : G' = G''
        · rw [if_pos hGG, if_pos (congrArg Subtype.val hGG)]
        · rw [if_neg hGG, if_neg fun hc => hGG (Subtype.ext hc)])
      (fun G' => ((l G' : laurentSubalgebra ℚ ℚ) : RatFunc ℚ)) t
      (fun G'' _ u _ => by
        have h1 : ∑ G' ∈ l.support, ((l G' : laurentSubalgebra ℚ ℚ) : RatFunc ℚ) *
            form C (G' : LusztigAlgebraB C) G'' = form C x G'' := by
          rw [← hsum, map_sum, LinearMap.sum_apply]
          refine Finset.sum_congr rfl fun G' _ => ?_
          rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
        rw [h1]
        exact form_mem_integerExpansion C hx
          (mem_integralForm_of_mem_globalBasis h hf G''.2) u) G hG t le_rfl
  rw [← hsum]
  refine sum_mem fun G hG => ?_
  exact Submodule.smul_mem _ (⟨_, mem_laurentSubalgebra_int_of_mem_integerExpansion (l G).2
    (hgram G hG)⟩ : laurentSubalgebra ℤ ℚ) (Submodule.subset_span G.2)

end LusztigAlgebraB

end QuantumGroup
