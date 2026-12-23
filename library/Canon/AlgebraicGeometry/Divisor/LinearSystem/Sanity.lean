import Canon.AlgebraicGeometry.Divisor.LinearSystem

universe u

open CategoryTheory Order IsLocalRing

namespace AlgebraicGeometry

namespace Scheme

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- The spectrum of a field has exactly one point. -/
theorem subsingleton_spec_field' : Subsingleton (Spec (.of k)) :=
  ⟨fun x y ↦ PrimeSpectrum.ext <| by
    have hx : x.asIdeal = ⊥ := by have := x.isPrime; exact Ideal.eq_bot_of_prime _
    have hy : y.asIdeal = ⊥ := by have := y.isPrime; exact Ideal.eq_bot_of_prime _
    rw [hx, hy]⟩

/-- Every point of `Spec k` has codimension `0`. -/
theorem coheight_spec (x : Spec (.of k)) : coheight x = 0 := by
  have : Subsingleton (Spec (.of k)) := subsingleton_spec_field'
  exact coheight_eq_zero.mpr fun y _ ↦ (Subsingleton.elim y x).le

/-- The only divisor on `Spec k` is `0`. -/
theorem divisors_spec_eq_zero {D : AlgebraicCycle (Spec (.of k)) ℤ}
    (hD : D ∈ (Spec (.of k)).divisors) : D = 0 := by
  have hD' : ∀ x, D x ≠ 0 → coheight x = 1 := hD
  refine DFunLike.ext _ _ fun x ↦ ?_
  rw [Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply]
  by_contra h
  have := hD' x h
  rw [coheight_spec] at this
  exact zero_ne_one this

/-- Orders of vanishing on `Spec k` are `0`. -/
theorem ord_spec (g : (Spec (.of k)).functionField) (x : Spec (.of k)) : ord g x = 0 :=
  ord_eq_zero_of_coheight_neq_one (by rw [coheight_spec]; exact zero_ne_one) g

/-- The `k`-structure on `k(Spec k)` used by the definitions (through `𝟙 : Spec k ⟶ Spec k`). -/
noncomputable abbrev specFunctionFieldAlgebra : Algebra k (Spec (.of k)).functionField :=
  letI : Nonempty (⊤ : (Spec (.of k)).Opens) := ⟨⟨Classical.arbitrary _, trivial⟩⟩
  ((ΓSpecIso (.of k)).inv ≫ Hom.appTop (𝟙 (Spec (.of k))) ≫
    (Spec (.of k)).germToFunctionField ⊤).hom.toAlgebra

attribute [local instance] specFunctionFieldAlgebra

/-- `k → k(Spec k)` is surjective. -/
theorem algebraMap_spec_surjective :
    Function.Surjective (algebraMap k (Spec (.of k)).functionField) := by
  have : Nonempty (⊤ : (Spec (.of k)).Opens) := ⟨⟨Classical.arbitrary _, trivial⟩⟩
  intro y
  have hΓ : IsField Γ(Spec (.of k), ⊤) :=
    MulEquiv.isField (Field.toIsField k)
      (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.toMulEquiv
  have hs : Function.Surjective
      (algebraMap Γ(Spec (.of k), ⊤) (Spec (.of k)).functionField) := by
    have := functionField_isFractionRing_of_isAffineOpen (Spec (.of k)) ⊤ (isAffineOpen_top _)
    exact IsFractionRing.surjective_iff_isField.mpr hΓ
  obtain ⟨a, rfl⟩ := hs y
  refine ⟨(Scheme.ΓSpecIso (.of k)).hom.hom a, ?_⟩
  have key : (Scheme.ΓSpecIso (.of k)).inv.hom ((Scheme.ΓSpecIso (.of k)).hom.hom a) = a := by
    show ((Scheme.ΓSpecIso (.of k)).hom ≫ (Scheme.ΓSpecIso (.of k)).inv).hom a = a
    rw [Iso.hom_inv_id]
    rfl
  exact congrArg (fun z ↦ ((Spec (.of k)).germToFunctionField ⊤).hom z) key

/-- The tangent space of `Spec k` at its point is `0`. -/
theorem tangent_eq_zero_spec (P : Spec (.of k))
    (t : Module.Dual (ResidueField ((Spec (.of k)).presheaf.stalk P))
      (CotangentSpace ((Spec (.of k)).presheaf.stalk P))) : t = 0 := by
  have hc : coheight P ≤ ((0 : ℕ) : ℕ∞) := by simp [coheight_spec P]
  have := krullDimLE_of_coheight_le hc
  have hbot : maximalIdeal ((Spec (.of k)).presheaf.stalk P) = ⊥ :=
    IsLocalRing.isField_iff_maximalIdeal_eq.mp Ring.KrullDimLE.isField_of_isReduced
  refine LinearMap.ext fun v ↦ ?_
  obtain ⟨m, rfl⟩ := (maximalIdeal _).toCotangent_surjective v
  have hm : m = 0 := Subtype.ext ((Submodule.mem_bot _).mp (by rw [← hbot]; exact m.2))
  simp [hm]

open Classical in
/-- The cycle `1 · pt` on `Spec k` is nonzero. -/
theorem single_spec_ne_zero :
    Function.locallyFinsuppWithin.single (genericPoint (Spec (.of k))) (1 : ℤ) ≠ 0 := by
  intro h
  have := DFunLike.congr_fun h (genericPoint _)
  rw [Function.locallyFinsuppWithin.single_apply, if_pos rfl] at this
  exact one_ne_zero this

/-- On the complete variety `Spec k`, `|0| = {0}`. -/
theorem completeLinearSystem_zero_spec :
    (Spec (.of k)).completeLinearSystem 0 = {0} := by
  ext D
  simp only [completeLinearSystem, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hD, -, -⟩
    exact divisors_spec_eq_zero hD
  · rintro rfl
    refine ⟨zero_mem _, le_rfl, ?_⟩
    show (0 : AlgebraicCycle _ ℤ) - 0 ∈ _
    rw [sub_zero]
    exact zero_mem _

/-- An effective divisor lies in its own complete linear system. -/
theorem self_mem_completeLinearSystem [IsIntegral X] [IsLocallyNoetherian X]
    {D₀ : AlgebraicCycle X ℤ} (h : D₀ ∈ X.divisors) (h0 : 0 ≤ D₀) :
    D₀ ∈ X.completeLinearSystem D₀ :=
  ⟨h, h0, by show D₀ - D₀ ∈ _; rw [sub_self]; exact zero_mem _⟩

/-- Linearly equivalent divisors have the same complete linear system. -/
theorem completeLinearSystem_eq_of_linearlyEquivalent [IsIntegral X] [IsLocallyNoetherian X]
    {D₀ D₁ : AlgebraicCycle X ℤ} (h : X.LinearlyEquivalent D₀ D₁) :
    X.completeLinearSystem D₀ = X.completeLinearSystem D₁ := by
  have h' : D₀ - D₁ ∈ X.principalDivisors := h
  ext D
  refine ⟨fun ⟨hD, h0, hl⟩ ↦ ⟨hD, h0, ?_⟩, fun ⟨hD, h0, hl⟩ ↦ ⟨hD, h0, ?_⟩⟩
  · have hl' : D - D₀ ∈ X.principalDivisors := hl
    show D - D₁ ∈ _
    rw [← sub_add_sub_cancel D D₀ D₁]
    exact add_mem hl' h'
  · have hl' : D - D₁ ∈ X.principalDivisors := hl
    show D - D₀ ∈ _
    rw [← sub_sub_sub_cancel_right D D₀ D₁]
    exact sub_mem hl' h'

theorem completeLinearSystem_eq_empty_of_not_mem_divisors [IsIntegral X] [IsLocallyNoetherian X]
    {D₀ : AlgebraicCycle X ℤ} (h : D₀ ∉ X.divisors) :
    X.completeLinearSystem D₀ = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr ?_
  rintro D ⟨hD, -, hl⟩
  apply h
  have hle : X.principalDivisors ≤ X.divisors := by
    refine (AddSubgroup.closure_le _).mpr ?_
    rintro E ⟨g, -, hE⟩ x hx
    by_contra hc
    exact hx (by rw [hE x, ord_eq_zero_of_coheight_neq_one hc])
  have hl' : D - D₀ ∈ X.divisors := hle hl
  have := sub_mem hD hl'
  rwa [sub_sub_cancel] at this

/-- Degenerate case: the empty set is a linear system (`W = 0`). -/
theorem isLinearSystem_empty [IsIntegral X] [IsLocallyNoetherian X] (f : X ⟶ Spec (.of k)) :
    IsLinearSystem f (∅ : Set (AlgebraicCycle X ℤ)) := by
  have : Nonempty (⊤ : X.Opens) := ⟨⟨Classical.arbitrary X, trivial⟩⟩
  let : Algebra k X.functionField :=
    ((ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.germToFunctionField ⊤).hom.toAlgebra
  refine ⟨0, zero_mem _, le_rfl, ⊥, fun g hg hg0 ↦ absurd ((Submodule.mem_bot _).mp hg) hg0, ?_⟩
  ext D
  simp only [Set.mem_empty_iff_false, Set.mem_ofPred_eq, false_iff, not_exists, not_and]
  intro g hg hg0
  exact absurd ((Submodule.mem_bot _).mp hg) hg0

/-- Non-degenerate: for an effective divisor `D₀`, `{D₀}` is a linear system (`W = k · 1`, since
`div c = 0` for a nonzero constant `c`). -/
theorem isLinearSystem_singleton [IsIntegral X] [IsLocallyNoetherian X] (f : X ⟶ Spec (.of k))
    {D₀ : AlgebraicCycle X ℤ} (hD : D₀ ∈ X.divisors) (h0 : 0 ≤ D₀) : IsLinearSystem f {D₀} := by
  have : Nonempty (⊤ : X.Opens) := ⟨⟨Classical.arbitrary X, trivial⟩⟩
  let : Algebra k X.functionField :=
    ((ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.germToFunctionField ⊤).hom.toAlgebra
  have hord : ∀ c : k, c ≠ 0 → ∀ x, ord (algebraMap k X.functionField c) x = 0 := by
    intro c hc x
    have hu : IsUnit (f.appTop.hom ((ΓSpecIso (.of k)).inv.hom c)) :=
      ((isUnit_iff_ne_zero.mpr hc).map _).map _
    by_cases hx : coheight x = 1
    · exact ord_of_isUnit hu (Set.mem_univ x)
    · exact ord_eq_zero_of_coheight_neq_one hx _
  refine ⟨D₀, hD, h0, Submodule.span k {1}, ?_, ?_⟩
  · intro g hg hg0 x
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hg
    have hc : c ≠ 0 := by rintro rfl; simp at hg0
    rw [Algebra.smul_def, mul_one, hord c hc x, add_zero]
    exact h0 x
  · ext D
    simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro rfl
      exact ⟨1, Submodule.mem_span_singleton_self 1, one_ne_zero, fun x ↦ by
        simpa using hord 1 one_ne_zero x⟩
    · rintro ⟨g, hg, hg0, hDg⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hg
      have hc : c ≠ 0 := by rintro rfl; simp at hg0
      refine DFunLike.ext _ _ fun x ↦ ?_
      rw [hDg x, Algebra.smul_def, mul_one, hord c hc x, add_zero]

/-- Every linear system is contained in a complete linear system: its members are effective
divisors linearly equivalent to `D₀`. -/
theorem IsLinearSystem.exists_subset_completeLinearSystem [IsIntegral X] [IsLocallyNoetherian X]
    {f : X ⟶ Spec (.of k)} {d : Set (AlgebraicCycle X ℤ)} (h : IsLinearSystem f d) :
    ∃ D₀, d ⊆ X.completeLinearSystem D₀ := by
  obtain ⟨D₀, hD₀, h0, W, hW, rfl⟩ := h
  have hD₀' : ∀ x, D₀ x ≠ 0 → coheight x = 1 := hD₀
  refine ⟨D₀, ?_⟩
  rintro D ⟨g, hg, hg0, hD⟩
  have hdiv : ∀ x, D x ≠ 0 → coheight x = 1 := fun x hx ↦ by
    by_contra hc
    have h1 : D₀ x = 0 := by by_contra h1; exact hc (hD₀' x h1)
    exact hx (by simp [hD x, h1, ord_eq_zero_of_coheight_neq_one hc])
  refine ⟨hdiv, Function.locallyFinsuppWithin.le_def.mpr fun x ↦ ?_, ?_⟩
  · simpa [hD x] using hW g hg hg0 x
  · show D - D₀ ∈ _
    exact AddSubgroup.subset_closure ⟨g, hg0, fun x ↦ by simp [hD x]⟩

/-- The fixed divisors of the empty system are exactly the effective divisors. -/
theorem isFixedDivisor_empty_iff (E : AlgebraicCycle X ℤ) :
    IsFixedDivisor (∅ : Set (AlgebraicCycle X ℤ)) E ↔ E ∈ X.divisors ∧ 0 ≤ E := by
  simp [IsFixedDivisor]

/-- `0` is a fixed divisor of any set of effective divisors. -/
theorem isFixedDivisor_zero {d : Set (AlgebraicCycle X ℤ)} (hd : ∀ D ∈ d, 0 ≤ D) :
    IsFixedDivisor d 0 :=
  ⟨zero_mem _, le_rfl, hd⟩

/-- Milne's remark: if `E` is a fixed divisor of the system `d`, then every specialization `P` of a
point `x` in the support of `E` is a base point of `d`. -/
theorem IsFixedDivisor.isBasePoint {d : Set (AlgebraicCycle X ℤ)} {E : AlgebraicCycle X ℤ}
    (hE : IsFixedDivisor d E) {x P : X} (hx : E x ≠ 0) (hxP : x ⤳ P) : IsBasePoint d P := by
  intro D hD
  refine ⟨x, ?_, hxP⟩
  have h1 : (0 : ℤ) ≤ E x := by simpa using hE.2.1 x
  have h2 : E x ≤ D x := hE.2.2 D hD x
  omega

/-- A system containing the zero divisor has no base points. -/
theorem not_isBasePoint_of_zero_mem {d : Set (AlgebraicCycle X ℤ)} (hd : 0 ∈ d) (P : X) :
    ¬ IsBasePoint d P := fun h ↦ by
  obtain ⟨x, hx, -⟩ := h 0 hd
  exact hx (by simp)

/-- A tangent vector to `D` at `P` kills `(dφ)_P` for every local equation `φ ∈ 𝔪_P` of `D`. -/
theorem apply_toCotangent_eq_zero_of_mem_divisorTangentSpace [IsIntegral X]
    [IsLocallyNoetherian X] {D : AlgebraicCycle X ℤ} {P : X}
    {t : Module.Dual (ResidueField (X.presheaf.stalk P)) (CotangentSpace (X.presheaf.stalk P))}
    (ht : t ∈ divisorTangentSpace D P) (φ : maximalIdeal (X.presheaf.stalk P))
    (hφ : (φ : X.presheaf.stalk P) ≠ 0)
    (hD : ∀ x, x ⤳ P → D x = ord (algebraMap (X.presheaf.stalk P) X.functionField φ) x) :
    t ((maximalIdeal (X.presheaf.stalk P)).toCotangent φ) = 0 := by
  simp only [divisorTangentSpace, Submodule.mem_iInf, LinearMap.mem_ker,
    Module.Dual.eval_apply] at ht
  exact ht φ ⟨hφ, hD⟩

/-- Degenerate case: without a local equation in `𝔪_P`, `Tgt_P(D)` is all of `Tgt_P(X)`. -/
theorem divisorTangentSpace_eq_top [IsIntegral X] [IsLocallyNoetherian X]
    {D : AlgebraicCycle X ℤ} {P : X}
    (h : ∀ φ : maximalIdeal (X.presheaf.stalk P), (φ : X.presheaf.stalk P) ≠ 0 →
      ¬ ∀ x, x ⤳ P → D x = ord (algebraMap (X.presheaf.stalk P) X.functionField φ) x) :
    divisorTangentSpace D P = ⊤ := by
  refine eq_top_iff.mpr fun t _ ↦ ?_
  simp only [divisorTangentSpace, Submodule.mem_iInf]
  exact fun φ hφ ↦ absurd hφ.2 (h φ hφ.1)

/-- At a point of codimension one the stalk is not a field. -/
theorem not_isField_stalk_of_coheight_eq_one [IsIntegral X] {P : X} (hP : coheight P = 1) :
    ¬ IsField (X.presheaf.stalk P) := by
  intro hf
  have h1 := ringKrullDim_stalk_eq_coheight P
  rw [ringKrullDim_eq_zero_of_isField hf, hP] at h1
  exact absurd h1 (by decide)

/-- At a point of codimension one the tangent space is nonzero. -/
theorem exists_dual_ne_zero_of_coheight_eq_one [IsIntegral X] [IsLocallyNoetherian X] {P : X}
    (hP : coheight P = 1) :
    ∃ t : Module.Dual (ResidueField (X.presheaf.stalk P)) (CotangentSpace (X.presheaf.stalk P)),
      t ≠ 0 := by
  have : Nontrivial (CotangentSpace (X.presheaf.stalk P)) := by
    rw [← not_subsingleton_iff_nontrivial, subsingleton_cotangentSpace_iff]
    exact not_isField_stalk_of_coheight_eq_one hP
  obtain ⟨v, hv⟩ := exists_ne (0 : CotangentSpace (X.presheaf.stalk P))
  obtain ⟨t, ht⟩ := Module.Projective.exists_dual_ne_zero (ResidueField (X.presheaf.stalk P)) hv
  exact ⟨t, fun h ↦ ht (by simp [h])⟩

/-- A nonzero tangent vector at `P` is nonzero on the class of some `φ ∈ 𝔪_P`. -/
theorem exists_apply_toCotangent_ne_zero {P : X}
    {t : Module.Dual (ResidueField (X.presheaf.stalk P)) (CotangentSpace (X.presheaf.stalk P))}
    (ht : t ≠ 0) :
    ∃ φ : maximalIdeal (X.presheaf.stalk P), t ((maximalIdeal _).toCotangent φ) ≠ 0 := by
  have : ∃ v, t v ≠ 0 := by
    by_contra! h
    exact ht (LinearMap.ext h)
  obtain ⟨v, hv⟩ := this
  obtain ⟨φ, rfl⟩ := (maximalIdeal _).toCotangent_surjective v
  exact ⟨φ, hv⟩

open Classical in
/-- `ord(g)_P · [P]` agrees with `div g` at every generalisation of a codimension-one `P`. -/
theorem single_ord_apply_of_specializes [IsIntegral X] [IsLocallyNoetherian X] {P : X}
    (hP : coheight P = 1) (g : X.functionField) {x : X} (hx : x ⤳ P) :
    (Function.locallyFinsuppWithin.single P (ord g P) : AlgebraicCycle X ℤ) x = ord g x := by
  rw [Function.locallyFinsuppWithin.single_apply]
  split_ifs with h
  · rw [h]
  · have hlt : P < x := lt_of_le_not_ge (le_iff_specializes.mpr hx)
      fun h' ↦ h (hx.antisymm (le_iff_specializes.mp h')).eq
    have := coheight_add_one_le hlt
    rw [ord_eq_zero_of_coheight_neq_one fun h1 ↦ by rw [h1, hP] at this; norm_num at this]

/-- A nonzero `φ ∈ 𝔪_P` vanishes to positive order at a codimension-one point `P`. -/
theorem ord_pos_of_mem_maximalIdeal [IsIntegral X] [IsLocallyNoetherian X] {P : X}
    (hP : coheight P = 1) {φ : X.presheaf.stalk P} (hφ : φ ∈ maximalIdeal _) (h0 : φ ≠ 0) :
    0 < ord (algebraMap (X.presheaf.stalk P) X.functionField φ) P := by
  have : Ring.KrullDimLE 1 (X.presheaf.stalk P) := krullDimLE_of_coheight_le hP.le
  have hf : algebraMap (X.presheaf.stalk P) X.functionField φ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr h0
  have hnz : φ ∈ nonZeroDivisors _ := mem_nonZeroDivisors_of_ne_zero h0
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (Ring.ord_ne_top hnz)
  have key : ord (algebraMap _ X.functionField φ) P = m := by
    rw [ord_eq_iff hP hf]
    change Ring.ordFrac _ _ = _
    rw [Ring.ordFrac_eq_ord _ h0, Ring.ordMonoidWithZeroHom_eq_coe _ hnz hm.symm]
  rw [key]
  have hm0 : m ≠ 0 := by
    rintro rfl
    have hs : Subsingleton (X.presheaf.stalk P ⧸ Ideal.span {φ}) :=
      Module.length_eq_zero_iff.mp (by rw [← Ring.ord, ← hm]; rfl)
    rw [Ideal.Quotient.subsingleton_iff, Ideal.span_singleton_eq_top] at hs
    exact (mem_maximalIdeal _ |>.mp hφ) hs
  omega

open Classical in
/-- If `t((dφ)_P) ≠ 0` then `t ∉ Tgt_P(D)` for `D = ord(φ)_P · [P]`, of which `φ` is a local
equation. -/
theorem notMem_divisorTangentSpace_single_ord [IsIntegral X] [IsLocallyNoetherian X] {P : X}
    (hP : coheight P = 1) {φ : maximalIdeal (X.presheaf.stalk P)}
    {t : Module.Dual (ResidueField (X.presheaf.stalk P)) (CotangentSpace (X.presheaf.stalk P))}
    (ht : t ((maximalIdeal _).toCotangent φ) ≠ 0) :
    t ∉ divisorTangentSpace (Function.locallyFinsuppWithin.single P
      (ord (algebraMap (X.presheaf.stalk P) X.functionField φ) P)) P := by
  intro hmem
  simp only [divisorTangentSpace, Submodule.mem_iInf, LinearMap.mem_ker,
    Module.Dual.eval_apply] at hmem
  have hφ0 : (φ : X.presheaf.stalk P) ≠ 0 :=
    fun h ↦ ht (by rw [show φ = 0 from Subtype.ext h]; simp)
  exact ht (hmem φ ⟨hφ0, fun x hx ↦ single_ord_apply_of_specializes hP _ hx⟩)

open Classical in
/-- `ord(φ)_P · [P]` for a nonzero `φ ∈ 𝔪_P` at a codimension-one `P` is an effective divisor
through `P`. -/
theorem single_ord_mem_divisors [IsIntegral X] [IsLocallyNoetherian X] {P : X}
    (hP : coheight P = 1) {φ : X.presheaf.stalk P} (hφ : φ ∈ maximalIdeal _) (h0 : φ ≠ 0) :
    let D : AlgebraicCycle X ℤ := Function.locallyFinsuppWithin.single P
      (ord (algebraMap (X.presheaf.stalk P) X.functionField φ) P)
    D ∈ X.divisors ∧ 0 ≤ D ∧ D P ≠ 0 := by
  have hpos := ord_pos_of_mem_maximalIdeal hP hφ h0
  refine ⟨fun x hx ↦ ?_, Function.locallyFinsuppWithin.le_def.mpr fun x ↦ ?_, by
    simp [hpos.ne']⟩
  · rw [Function.locallyFinsuppWithin.single_apply] at hx
    split_ifs at hx with hxP
    · rw [hxP]; exact hP
    · exact absurd rfl hx
  · rw [Function.locallyFinsuppWithin.single_apply]
    split_ifs
    · simpa using hpos.le
    · simp

/-- The closed points of `Spec ℤ` have codimension one. -/
theorem coheight_specInt_of_isClosed {P : Spec (.of ℤ)} (hP : IsClosed {P}) :
    coheight P = 1 := by
  rw [← idealHeight_eq_coheight]
  have : P.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal P).mp hP
  exact IsPrincipalIdealRing.height_eq_one_of_isMaximal _ Int.not_isField

/-- The closed point `(2)` of `Spec ℤ`. -/
def twoPointSpecInt : Spec (.of ℤ) :=
  ⟨Ideal.span {2}, (PrincipalIdealRing.isMaximal_of_irreducible Int.prime_two.irreducible).isPrime⟩

/-- `(2)` is a closed point of `Spec ℤ`. -/
theorem isClosed_twoPointSpecInt : IsClosed {twoPointSpecInt} :=
  (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr
    (PrincipalIdealRing.isMaximal_of_irreducible Int.prime_two.irreducible)

/-- Non-degenerate: on `Spec ℤ` at the closed point `P = (2)` some effective divisor has
`Tgt_P(D) ≠ Tgt_P(X)`, namely `D = ord(φ)_P · [P]` (`= [P]` for a uniformiser) for `φ ∈ 𝔪_P` with
nonzero class in `𝔪_P/𝔪_P²`; `φ` is a local equation of `D` at `P`. -/
theorem exists_divisorTangentSpace_ne_top_specInt :
    ∃ D ∈ (Spec (.of ℤ)).divisors, 0 ≤ D ∧ divisorTangentSpace D twoPointSpecInt ≠ ⊤ := by
  have hP := coheight_specInt_of_isClosed isClosed_twoPointSpecInt
  obtain ⟨t, ht⟩ := exists_dual_ne_zero_of_coheight_eq_one hP
  obtain ⟨φ, hφ⟩ := exists_apply_toCotangent_ne_zero ht
  have hφ0 : (φ : (Spec (.of ℤ)).presheaf.stalk twoPointSpecInt) ≠ 0 :=
    fun h ↦ hφ (by rw [show φ = 0 from Subtype.ext h]; simp)
  obtain ⟨hD, hD0, -⟩ := single_ord_mem_divisors hP φ.2 hφ0
  exact ⟨_, hD, hD0, fun h ↦ notMem_divisorTangentSpace_single_ord hP hφ (h ▸ Submodule.mem_top)⟩

/-- A system of multiples of a single divisor does not separate two distinct closed points.
Separating `(P, Q)` needs a component `x` of `D` through `P`; separating `(Q, P)` needs a nonzero
multiple of `D` avoiding `P`, which `x` forbids. -/
theorem not_separatesPoints_of_multiples {d : Set (AlgebraicCycle X ℤ)}
    {D : AlgebraicCycle X ℤ} (hd : ∀ D' ∈ d, ∃ n : ℤ, D' = n • D) {P Q : X}
    (hP : IsClosed {P}) (hQ : IsClosed {Q}) (hPQ : P ≠ Q) : ¬ SeparatesPoints d := by
  intro h
  obtain ⟨D₁, h₁, ⟨x, hx, hxP⟩, -⟩ := h P Q hP hQ hPQ
  obtain ⟨D₂, h₂, ⟨y, hy, -⟩, hP₂⟩ := h Q P hQ hP hPQ.symm
  obtain ⟨m, rfl⟩ := hd D₁ h₁
  obtain ⟨n, rfl⟩ := hd D₂ h₂
  have hDx : D x ≠ 0 := fun h0 ↦ hx (by simp [h0])
  have hn : n ≠ 0 := by rintro rfl; simp at hy
  exact hP₂ x (by simp [hn, hDx]) hxP

/-- On the point `Spec k` every system, even `∅`, separates points. -/
theorem separatesPoints_spec (d : Set (AlgebraicCycle (Spec (.of k)) ℤ)) : SeparatesPoints d :=
  fun P Q _ _ h ↦ absurd (@Subsingleton.elim _ subsingleton_spec_field' P Q) h

/-- On the point `Spec k` every system, even `∅`, separates tangent directions. -/
theorem separatesTangentDirections_spec (d : Set (AlgebraicCycle (Spec (.of k)) ℤ)) :
    SeparatesTangentDirections d :=
  fun P _ t ht ↦ absurd (tangent_eq_zero_spec P t) ht

/-- If every closed point has codimension one, the effective divisors separate tangent
directions: for `t ≠ 0` at `P` take `D = ord(φ)_P · [P]` with `t((dφ)_P) ≠ 0`. -/
theorem separatesTangentDirections_effective [IsIntegral X] [IsLocallyNoetherian X]
    (h : ∀ P : X, IsClosed {P} → coheight P = 1) :
    SeparatesTangentDirections {D : AlgebraicCycle X ℤ | D ∈ X.divisors ∧ 0 ≤ D} := by
  intro P hP t ht
  have hP1 := h P hP
  obtain ⟨φ, hφ⟩ := exists_apply_toCotangent_ne_zero ht
  have hφ0 : (φ : X.presheaf.stalk P) ≠ 0 :=
    fun h ↦ hφ (by rw [show φ = 0 from Subtype.ext h]; simp)
  obtain ⟨hD, hD0, hDP⟩ := single_ord_mem_divisors hP1 φ.2 hφ0
  exact ⟨_, ⟨hD, hD0⟩, ⟨P, hDP, specializes_rfl⟩, notMem_divisorTangentSpace_single_ord hP1 hφ⟩

/-- Non-vacuous: on `Spec ℤ`, where every closed point has codimension one and a nonzero tangent
space (`exists_dual_ne_zero_of_coheight_eq_one`), the effective divisors separate tangent
directions. -/
theorem separatesTangentDirections_specInt :
    SeparatesTangentDirections
      {D : AlgebraicCycle (Spec (.of ℤ)) ℤ | D ∈ (Spec (.of ℤ)).divisors ∧ 0 ≤ D} :=
  separatesTangentDirections_effective fun _ ↦ coheight_specInt_of_isClosed

/-- Separating tangent directions produces a local equation `φ` with `t((dφ)_P) ≠ 0`. -/
theorem SeparatesTangentDirections.exists_apply_ne_zero [IsIntegral X] [IsLocallyNoetherian X]
    {d : Set (AlgebraicCycle X ℤ)} (h : SeparatesTangentDirections d) {P : X}
    (hP : IsClosed {P})
    (t : Module.Dual (ResidueField (X.presheaf.stalk P)) (CotangentSpace (X.presheaf.stalk P)))
    (ht : t ≠ 0) :
    ∃ D ∈ d, (∃ x, D x ≠ 0 ∧ x ⤳ P) ∧ ∃ φ : maximalIdeal (X.presheaf.stalk P),
      (φ : X.presheaf.stalk P) ≠ 0 ∧
      (∀ x, x ⤳ P → D x = ord (algebraMap (X.presheaf.stalk P) X.functionField φ) x) ∧
      t ((maximalIdeal (X.presheaf.stalk P)).toCotangent φ) ≠ 0 := by
  obtain ⟨D, hD, hPD, ht'⟩ := h P hP t ht
  refine ⟨D, hD, hPD, ?_⟩
  by_contra! hcon
  apply ht'
  simp only [divisorTangentSpace, Submodule.mem_iInf, LinearMap.mem_ker, Module.Dual.eval_apply]
  exact fun φ hφ ↦ hcon φ hφ.1 hφ.2

/-- At a codimension-one point with a DVR stalk, `φ ∈ 𝔪_P ∖ 𝔪_P²` is a uniformiser:
`ord(φ)_P = 1`. -/
theorem ord_eq_one_of_notMem_sq [IsIntegral X] [IsLocallyNoetherian X] {P : X}
    (hP : coheight P = 1) [IsDiscreteValuationRing (X.presheaf.stalk P)]
    {φ : X.presheaf.stalk P} (hφ : φ ∈ maximalIdeal _) (hφ2 : φ ∉ maximalIdeal _ ^ 2) :
    ord (algebraMap (X.presheaf.stalk P) X.functionField φ) P = 1 := by
  have : Ring.KrullDimLE 1 (X.presheaf.stalk P) := krullDimLE_of_coheight_le hP.le
  have h0 : φ ≠ 0 := by rintro rfl; exact hφ2 (zero_mem _)
  have hf : algebraMap (X.presheaf.stalk P) X.functionField φ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr h0
  have hnz : φ ∈ nonZeroDivisors _ := mem_nonZeroDivisors_of_ne_zero h0
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (X.presheaf.stalk P)
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h0 hϖ
  have hϖm : ϖ ∈ maximalIdeal (X.presheaf.stalk P) := hϖ.not_isUnit
  have hn : n = 1 := by
    rcases n with _ | _ | n
    · exact absurd (hu ▸ by simp : IsUnit φ) ((mem_maximalIdeal _).mp hφ)
    · rfl
    · refine absurd ?_ hφ2
      rw [hu, show ϖ ^ (n + 1 + 1) = ϖ ^ n * ϖ ^ 2 by ring]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hϖm 2))
  subst hn
  have hspan : Ideal.span {φ} = maximalIdeal (X.presheaf.stalk P) := by
    rw [hu, pow_one, Ideal.span_singleton_mul_left_unit u.isUnit,
      ← (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ]
  have hord : Ring.ord (X.presheaf.stalk P) φ = (1 : ℕ) := by
    have : IsSimpleModule (X.presheaf.stalk P)
        (X.presheaf.stalk P ⧸ maximalIdeal (X.presheaf.stalk P)) :=
      isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp (maximalIdeal.isMaximal _))
    unfold Ring.ord
    rw [hspan, Module.length_eq_one]
    rfl
  rw [ord_eq_iff hP hf]
  change Ring.ordFrac _ _ = _
  rw [Ring.ordFrac_eq_ord _ h0, Ring.ordMonoidWithZeroHom_eq_coe _ hnz hord]
  rfl

/-- The stalk of `Spec ℤ` at the closed point `(2)` is a DVR. -/
theorem isDiscreteValuationRing_stalk_twoPointSpecInt :
    IsDiscreteValuationRing ((Spec (.of ℤ)).presheaf.stalk twoPointSpecInt) := by
  let : Algebra ℤ ((Spec (.of ℤ)).presheaf.stalk twoPointSpecInt) :=
    StructureSheaf.stalkAlgebra _ twoPointSpecInt
  have : twoPointSpecInt.asIdeal.IsPrime := twoPointSpecInt.isPrime
  have : IsLocalization.AtPrime ((Spec (.of ℤ)).presheaf.stalk twoPointSpecInt)
      twoPointSpecInt.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk _ twoPointSpecInt
  have h2 : twoPointSpecInt.asIdeal ≠ ⊥ := by
    show Ideal.span {(2 : ℤ)} ≠ ⊥
    simp
  exact IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ h2 _

/-- Negative instance (from the tangent clause): on `Spec ℤ` the doubled effective divisors
`{2 • E}` pass through every closed point yet do not separate tangent directions at `P = (2)`: a
local equation `φ` of `2 • E` at `P` with `t((dφ)_P) ≠ 0` lies in `𝔪_P ∖ 𝔪_P²`, so it is a
uniformiser of the DVR `ℤ_(2)` and `ord(φ)_P = 1`, which is not `2 · E(P)`. -/
theorem not_separatesTangentDirections_two_smul_specInt :
    ¬ SeparatesTangentDirections {D : AlgebraicCycle (Spec (.of ℤ)) ℤ |
      ∃ E ∈ (Spec (.of ℤ)).divisors, 0 ≤ E ∧ D = 2 • E} := by
  intro h
  have := isDiscreteValuationRing_stalk_twoPointSpecInt
  have hP := coheight_specInt_of_isClosed isClosed_twoPointSpecInt
  obtain ⟨t, ht⟩ := exists_dual_ne_zero_of_coheight_eq_one hP
  obtain ⟨D, ⟨E, -, -, rfl⟩, -, φ, -, hDφ, htφ⟩ :=
    h.exists_apply_ne_zero isClosed_twoPointSpecInt t ht
  have hφ2 : (φ : (Spec (.of ℤ)).presheaf.stalk twoPointSpecInt) ∉ maximalIdeal _ ^ 2 :=
    fun h2 ↦ htφ (by rw [(Ideal.toCotangent_eq_zero _ φ).mpr h2, map_zero])
  have h1 := ord_eq_one_of_notMem_sq hP φ.2 hφ2
  rw [← hDφ _ specializes_rfl, Function.locallyFinsuppWithin.coe_nsmul, Pi.smul_apply,
    nsmul_eq_mul] at h1
  push_cast at h1
  omega

/-- The zero divisor (the trivial sheaf) is very ample on the point `Spec k`. -/
theorem isVeryAmple_zero_spec : IsVeryAmple (𝟙 (Spec (.of k))) 0 := by
  have hsurj := algebraMap_spec_surjective (k := k)
  refine ⟨zero_mem _, 0, fun _ ↦ 1, fun _ ↦ ⊤,
    (linearIndependent_unique_iff (ι := Fin 1)).mpr one_ne_zero,
    fun _ x ↦ by simp [ord_spec], ?_, ?_, fun _ ↦ ⟨0, trivial⟩, fun _ ↦ ⟨isAffineOpen_top _,
      fun _ ↦ ⟨1, fun _ _ ↦ by simp⟩, ?_⟩⟩
  · intro g _ _
    obtain ⟨c, rfl⟩ := hsurj g
    rw [Set.range_const, Submodule.mem_span_singleton]
    exact ⟨c, (Algebra.algebraMap_eq_smul_one c).symm⟩
  · intro _ _
    exact ⟨fun _ x _ ↦ by simp [ord_spec], fun _ ↦ trivial⟩
  · intro r P hP
    obtain ⟨c, hc⟩ := hsurj (algebraMap _ _ ((Spec (.of k)).presheaf.germ ⊤ P hP r))
    rw [← hc]
    exact Subalgebra.algebraMap_mem _ c

open Classical in
/-- The cycle `1 · pt` on `Spec k` is not a divisor, hence not very ample. -/
theorem not_isVeryAmple_single_spec : ¬ IsVeryAmple (𝟙 (Spec (.of k)))
    (Function.locallyFinsuppWithin.single (genericPoint (Spec (.of k))) (1 : ℤ)) := by
  rintro ⟨h1, -⟩
  exact single_spec_ne_zero (divisors_spec_eq_zero h1)

/-- A nonzero regular function on `X` has nonnegative order everywhere. -/
theorem ord_germToFunctionField_nonneg [IsIntegral X] [IsLocallyNoetherian X] {U : X.Opens}
    [Nonempty U] {a : Γ(X, U)} (ha : a ≠ 0) {x : X} (hx : x ∈ U) :
    0 ≤ ord (X.germToFunctionField U a) x := by
  have h := ord_le_smul hx ha 1
  rw [Algebra.smul_def, mul_one, ← map_one (X.germToFunctionField U).hom,
    ord_of_isUnit isUnit_one hx] at h
  exact h

/-- Non-degenerate negative: `0` is not very ample on the affine line `Spec k[X] → Spec k`, since
`L(0) ⊇ k[X]` is infinite-dimensional and so has no finite basis `s₀, …, sₙ`. -/
theorem not_isVeryAmple_zero_affineLine :
    ¬ IsVeryAmple (Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k)))) 0 := by
  set X := Spec (.of (Polynomial k))
  set f := Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k)))
  have : Nonempty (⊤ : X.Opens) := ⟨⟨Classical.arbitrary X, trivial⟩⟩
  let : Algebra k X.functionField :=
    ((ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.germToFunctionField ⊤).hom.toAlgebra
  rintro ⟨-, n, s, U, -, -, hspan, -⟩
  let g : Polynomial k →+* X.functionField :=
    (X.germToFunctionField ⊤).hom.comp (ΓSpecIso (.of (Polynomial k))).inv.hom
  have hΓ := (ConcreteCategory.bijective_of_isIso (ΓSpecIso (.of (Polynomial k))).inv).1
  have hg : Function.Injective g := (germToFunctionField_injective X ⊤).comp hΓ
  let L : Polynomial k →ₐ[k] X.functionField :=
    { g with
      commutes' := fun c ↦ by
        change (X.germToFunctionField ⊤).hom ((ΓSpecIso (.of (Polynomial k))).inv.hom
          (algebraMap k (Polynomial k) c)) = (X.germToFunctionField ⊤).hom
            (f.appTop.hom ((ΓSpecIso (.of k)).inv.hom c))
        congr 1
        exact congrArg (fun φ ↦ φ.hom c)
          (ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k (Polynomial k)))) }
  have hsub : ∀ p, L p ∈ Submodule.span k (Set.range s) := by
    intro p
    by_cases hp : p = 0
    · rw [hp, map_zero]; exact zero_mem _
    have ha : (ΓSpecIso (.of (Polynomial k))).inv.hom p ≠ 0 :=
      fun h ↦ hp (hΓ (h.trans (map_zero _).symm))
    refine hspan (L p) (fun h ↦ hp (hg (h.trans (map_zero g).symm))) fun x ↦ ?_
    have := ord_germToFunctionField_nonneg ha (x := x) trivial
    simp only [Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply, zero_add]
    exact this
  have : FiniteDimensional k (Submodule.span k (Set.range s)) :=
    FiniteDimensional.span_of_finite k (Set.finite_range s)
  exact Polynomial.not_finite (Module.Finite.of_injective
    (L.toLinearMap.codRestrict _ hsub) fun p q h ↦ hg (congrArg Subtype.val h))

/-- A very ample divisor is ample (`n = 1`). -/
theorem IsVeryAmple.isAmple [IsIntegral X] [IsLocallyNoetherian X] {f : X ⟶ Spec (.of k)}
    {D : AlgebraicCycle X ℤ} (h : IsVeryAmple f D) : IsAmple f D :=
  ⟨1, one_pos, by rwa [one_smul]⟩

/-- The zero divisor is ample on `Spec k`. -/
theorem isAmple_zero_spec : IsAmple (𝟙 (Spec (.of k))) 0 :=
  isVeryAmple_zero_spec.isAmple

open Classical in
/-- The cycle `1 · pt` on `Spec k` is not ample: no positive multiple is a divisor. -/
theorem not_isAmple_single_spec : ¬ IsAmple (𝟙 (Spec (.of k)))
    (Function.locallyFinsuppWithin.single (genericPoint (Spec (.of k))) (1 : ℤ)) := by
  rintro ⟨n, hn, h1, -⟩
  have := DFunLike.congr_fun (divisors_spec_eq_zero h1) (genericPoint _)
  rw [Function.locallyFinsuppWithin.coe_nsmul, Pi.smul_apply,
    Function.locallyFinsuppWithin.single_apply, if_pos rfl,
    Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply, nsmul_eq_mul, mul_one] at this
  omega

/-- `(𝒪_X, 1)` is a line bundle with canonical section for the zero divisor (`I = 𝒪_X`). -/
theorem nonempty_lineBundleWithSection_top (X : Scheme.{u}) :
    Nonempty (⊤ : X.IdealSheafData).LineBundleWithSection :=
  ⟨{ L := SheafOfModules.unit X.ringCatSheaf
     s := (1 : Γ(X, ⊤))
     locally := fun x ↦ by
       obtain ⟨W, hW, hxW, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) trivial
       refine ⟨⟨W, hW⟩, hxW, (1 : Γ(X, W)), 1, by simp [IdealSheafData.ideal_top],
         one_mem _, ?_, fun V hV ↦ ?_⟩
       · change (X.presheaf.map (homOfLE le_top).op).hom 1 = 1 * 1
         rw [map_one, one_mul]
       · change Function.Bijective fun r : Γ(X, V) ↦ r * (X.presheaf.map (homOfLE hV).op).hom 1
         simp only [map_one, mul_one]
         exact Function.bijective_id }⟩

/-- For the zero divisor the canonical section is nonzero on a nonempty scheme. -/
theorem IdealSheafData.LineBundleWithSection.s_ne_zero_top [Nonempty X]
    (B : (⊤ : X.IdealSheafData).LineBundleWithSection) : B.s ≠ 0 := by
  intro hs
  obtain ⟨U, hxU, e, g, hI, -, hse, hbij⟩ := B.locally (Classical.arbitrary X)
  simp only [IdealSheafData.ideal_top, Pi.top_apply] at hI
  obtain ⟨u, rfl⟩ := Ideal.span_singleton_eq_top.mp hI.symm
  rw [hs, map_zero] at hse
  have he : e = 0 := by
    have := congrArg (fun z ↦ (↑u⁻¹ : Γ(X, U.1)) • z) hse
    simpa [smul_smul] using this.symm
  have h10 : (1 : Γ(X, U.1)) = 0 :=
    (hbij U.1 le_rfl).1 (by simp only [he, map_zero, smul_zero])
  have := congrArg (X.presheaf.germ U.1 _ hxU) h10
  simp at this

/-- Exclusion: the zero ideal sheaf on a nonempty scheme is not locally generated by a
non-zero-divisor, so it has no line bundle with canonical section. -/
theorem IdealSheafData.isEmpty_lineBundleWithSection_bot [Nonempty X] :
    IsEmpty (⊥ : X.IdealSheafData).LineBundleWithSection := by
  refine ⟨fun B ↦ ?_⟩
  obtain ⟨U, hxU, -, g, hI, hg, -⟩ := B.locally (Classical.arbitrary X)
  have : Nonempty U.1 := ⟨⟨_, hxU⟩⟩
  have hg0 : g = 0 := by
    have h : Ideal.span {g} = ⊥ := hI.symm.trans (by simp)
    simpa using h
  subst hg0
  exact zero_notMem_nonZeroDivisors hg

/-- The global function `2` on `Spec ℤ`. -/
noncomputable def twoSpecInt : Γ(Spec (.of ℤ), ⊤) := (ΓSpecIso (.of ℤ)).inv.hom 2

/-- `2` is a non-zero-divisor on `Spec ℤ`. -/
theorem twoSpecInt_mem_nonZeroDivisors :
    twoSpecInt ∈ nonZeroDivisors Γ(Spec (.of ℤ), ⊤) := by
  have hinj : Function.Injective (ΓSpecIso (.of ℤ)).inv.hom :=
    (ConcreteCategory.bijective_of_isIso (ΓSpecIso (.of ℤ)).inv).1
  exact nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ hinj
    (mem_nonZeroDivisors_of_ne_zero (by norm_num))

/-- `2` is not a unit on `Spec ℤ`. -/
theorem twoSpecInt_not_isUnit : ¬ IsUnit twoSpecInt := by
  intro h
  have := h.map (ΓSpecIso (.of ℤ)).hom.hom
  have e : (ΓSpecIso (.of ℤ)).hom.hom twoSpecInt = 2 := by
    show ((ΓSpecIso (.of ℤ)).inv ≫ (ΓSpecIso (.of ℤ)).hom).hom 2 = 2
    rw [Iso.inv_hom_id]; rfl
  rw [e] at this
  exact absurd (Int.isUnit_iff.mp this) (by omega)

/-- The ideal sheaf `I(D)` of the prime divisor `D = (2)` on `Spec ℤ`. -/
noncomputable abbrev idealTwoSpecInt : (Spec (.of ℤ)).IdealSheafData :=
  IdealSheafData.ofIdealTop (Ideal.span {twoSpecInt})

/-- The divisor `(2)` is not the zero divisor: `I(D) ≠ 𝒪_X`. -/
theorem idealTwoSpecInt_ne_top : idealTwoSpecInt ≠ ⊤ := by
  intro h
  have h' := congrArg (fun J : (Spec (.of ℤ)).IdealSheafData ↦
    IdealSheafData.equivOfIsAffine J) h
  simp only [IdealSheafData.equivOfIsAffine_apply, IdealSheafData.ideal_top, Pi.top_apply] at h'
  have hid : (homOfLE le_top : (⊤ : (Spec (.of ℤ)).Opens) ⟶ ⊤) = 𝟙 _ := rfl
  simp only [IdealSheafData.ofIdealTop_ideal, hid, op_id, CategoryTheory.Functor.map_id] at h'
  rw [CommRingCat.hom_id, Ideal.map_id, Ideal.span_singleton_eq_top] at h'
  exact twoSpecInt_not_isUnit h'

/-- `(L(D), s_D) = (𝒪_X, 2)` for the prime divisor `D = (2)` on `Spec ℤ`: on
`U = Spec ℤ` the local equation is `g = 2`, `L(D)|_U = 2⁻¹ 𝒪_U ≅ 𝒪_U` is free on `e = 2⁻¹ ↦ 1`,
and `s_D = 1 ∈ 2⁻¹ ℤ` is `g • e = 2`. -/
theorem nonempty_lineBundleWithSection_two :
    Nonempty (IdealSheafData.LineBundleWithSection idealTwoSpecInt) :=
  ⟨{ L := SheafOfModules.unit (Spec (.of ℤ)).ringCatSheaf
     s := twoSpecInt
     locally := fun _ ↦ by
       refine ⟨⟨⊤, isAffineOpen_top _⟩, trivial, (1 : Γ(Spec (.of ℤ), ⊤)), twoSpecInt, ?_,
         twoSpecInt_mem_nonZeroDivisors, ?_, fun V hV ↦ ?_⟩
       · simp [IdealSheafData.ofIdealTop_ideal]
       · change ((Spec (.of ℤ)).presheaf.map (homOfLE le_top).op).hom twoSpecInt
           = (twoSpecInt * 1 : Γ(Spec (.of ℤ), ⊤))
         have h : (homOfLE le_top : (⊤ : (Spec (.of ℤ)).Opens) ⟶ ⊤) = 𝟙 _ := rfl
         rw [h, op_id, CategoryTheory.Functor.map_id, mul_one]
         rfl
       · change Function.Bijective fun r : Γ(Spec (.of ℤ), V) ↦
           r * ((Spec (.of ℤ)).presheaf.map (homOfLE hV).op).hom 1
         simp only [map_one, mul_one]
         exact Function.bijective_id }⟩

end Scheme

end AlgebraicGeometry
