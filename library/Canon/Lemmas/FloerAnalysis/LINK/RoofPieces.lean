/-
Quasi-isomorphic filtered complexes have isomorphic associated graded pieces modulo variables.
-/
import Canon.Lemmas.FloerAnalysis.LINK.LevelCube
import Canon.Lemmas.Grid.FilteredGraded
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Graded pieces through a roof

A filtered complex over the field with two elements is indexed by a degree and a level, with the
variables and the inclusions of lower levels as operators.  A filtered quasi-isomorphism is then
bijective on the homology at every index, as the part of one degree of a cycle is a cycle.  So
quasi-isomorphic filtered complexes have isomorphic homology of the levels modulo any regular list
of these operators, and a projection identifies this homology with that of a smaller complex.

## Main definitions

* `FloerAnalysis.Link.indexedLevel`, `FloerAnalysis.Link.levelShift`,
  `FloerAnalysis.Link.levelOp`: the indexing.

## Main results

* `FloerAnalysis.Link.nonempty_quotientHomology_addEquiv_of_filteredQuasiIsomorphic`.
* `FloerAnalysis.Link.nonempty_quotientHomology_addEquiv_of_projection`.
* `FloerAnalysis.Link.nonempty_quotient_addEquiv_submodule`.
-/

noncomputable section

namespace FloerAnalysis.Link

variable {σ ι : Type} [DecidableEq ι] {g : σ → ι → ℚ} {A : Type} [AddCommGroup A]
  [Module (MvPolynomial σ (ZMod 2)) A] {gradeA : ℤ → AddSubgroup A}
  {levelA : (ι → ℚ) → Submodule (MvPolynomial σ (ZMod 2)) A}
  {dA : A →ₗ[MvPolynomial σ (ZMod 2)] A}

/-- The degree lowered by a differential. -/
abbrev degreeShift (ι : Type) : ℤ × (ι → ℚ) := (1, 0)

/-- The elements of one degree in one level. -/
def indexedLevel (grade : ℤ → AddSubgroup A)
    (level : (ι → ℚ) → Submodule (MvPolynomial σ (ZMod 2)) A) (i : ℤ × (ι → ℚ)) : AddSubgroup A :=
  (level i.2).toAddSubgroup ⊓ grade i.1

/-- The shifts: a variable lowers the degree by two and the level by its degree, an inclusion
raises the level of its direction by `ε`. -/
def levelShift (g : σ → ι → ℚ) (ε : ι → ℚ) : σ ⊕ ι → ℤ × (ι → ℚ)
  | .inl i => (2, g i)
  | .inr j => (0, -Pi.single j (ε j))

/-- The operators: the variables and, for every direction, an inclusion. -/
def levelOp (σ ι A : Type) [AddCommGroup A] [Module (MvPolynomial σ (ZMod 2)) A] :
    σ ⊕ ι → A →+ A
  | .inl i => (LinearMap.lsmul (MvPolynomial σ (ZMod 2)) A (MvPolynomial.X i)).toAddMonoidHom
  | .inr _ => AddMonoidHom.id A

/-- A module over polynomials with coefficients in the field with two elements is killed by
two. -/
theorem add_self_eq_zero_of_module (σ : Type) [Module (MvPolynomial σ (ZMod 2)) A] (c : A) :
    c + c = 0 := by
  have h : (1 : MvPolynomial σ (ZMod 2)) + 1 = 0 := by
    rw [← MvPolynomial.C_1, ← map_add, show (1 : ZMod 2) + 1 = 0 from rfl, map_zero]
  rw [← one_smul (MvPolynomial σ (ZMod 2)) c, ← add_smul, h, zero_smul]

/-- A filtered complex is a levelled complex with operators. -/
theorem isOperatorComplex_of_isFilteredComplex (h : Grid.IsFilteredComplex g gradeA levelA dA)
    {ε : ι → ℚ} (hε : ∀ j, 0 ≤ ε j) :
    IsOperatorComplex (degreeShift ι) (levelShift g ε) (indexedLevel gradeA levelA)
      dA.toAddMonoidHom (levelOp σ ι A) where
  add_self := add_self_eq_zero_of_module σ
  d_mem i c hc := by
    obtain ⟨h1, h2⟩ := hc
    refine ⟨h.d_mem_level _ _ (by simpa using h1), ?_⟩
    have h3 := h.d_mem_grade _ _ h2
    simpa using h3
  op_mem ω i c hc := by
    obtain ⟨h1, h2⟩ := hc
    rcases ω with a | j
    · refine ⟨?_, ?_⟩
      · have h3 := h.X_smul_mem_level a _ _ h1
        simpa [levelShift, levelOp] using h3
      · have h3 := h.X_smul_mem_grade a _ _ h2
        simpa [levelShift, levelOp] using h3
    · refine ⟨h.level_mono _ _ ?_ h1, by simpa [levelShift, levelOp] using h2⟩
      intro j'
      by_cases hj : j' = j
      · subst hj
        simp [levelShift, hε]
      · simp [levelShift, hj]
  op_d ω c := by rcases ω with a | j <;> simp [levelOp]
  d_d c := LinearMap.congr_fun h.d_comp_d c
  op_comm ω ω' c := by
    rcases ω with a | j <;> rcases ω' with b | k <;> simp only [levelOp, AddMonoidHom.id_apply]
    exact smul_comm (MvPolynomial.X a : MvPolynomial σ (ZMod 2)) (MvPolynomial.X b) c

variable {C : Type} [AddCommGroup C] [Module (MvPolynomial σ (ZMod 2)) C]
  {gradeC : ℤ → AddSubgroup C} {levelC : (ι → ℚ) → Submodule (MvPolynomial σ (ZMod 2)) C}
  {dC : C →ₗ[MvPolynomial σ (ZMod 2)] C}

omit [DecidableEq ι] in
/-- An element of one degree that is a sum of elements of the other degrees vanishes. -/
theorem eq_zero_of_mem_grade_of_mem_iSup_ne (h : Grid.IsFilteredComplex g gradeA levelA dA)
    {e : ℤ} {c : A} (h₁ : c ∈ gradeA e) (h₂ : c ∈ ⨆ j, ⨆ (_ : j ≠ e), gradeA j) : c = 0 := by
  have h3 := (((GradedModule.isInternal_addSubgroup_iff gradeA).1 h.grade_isInternal).1 e).le_bot
    (show c ∈ gradeA e ⊓ ⨆ j, ⨆ (_ : j ≠ e), gradeA j from ⟨h₁, h₂⟩)
  simpa using h3

omit [DecidableEq ι] in
/-- A filtered quasi-isomorphism is bijective on the homology at every index. -/
theorem isCyclesIso_of_isFilteredQuasiIso (hC : Grid.IsFilteredComplex g gradeC levelC dC)
    (hA : Grid.IsFilteredComplex g gradeA levelA dA) {φ : C →ₗ[MvPolynomial σ (ZMod 2)] A}
    (hφ : Grid.IsFilteredQuasiIso gradeC levelC dC gradeA levelA dA φ) :
    IsCyclesIso (degreeShift ι) (indexedLevel gradeC levelC) dC.toAddMonoidHom (levelOp σ ι C)
      (indexedLevel gradeA levelA) ⊥ dA.toAddMonoidHom (levelOp σ ι A) φ.toAddMonoidHom := by
  obtain ⟨hg, hl, hd, hq⟩ := hφ
  have h2 := add_self_eq_zero_of_module (A := A) σ
  have hneg : ∀ x : A, -x = x := fun x => neg_eq_iff_add_eq_zero.2 (h2 x)
  refine ⟨fun i c hc => ⟨hl _ _ hc.1, hg _ _ hc.2⟩, fun i c _ => ?_, fun ω c => ?_,
    fun i a ha hda b hb hab => ?_, fun i b hb hdb => ?_⟩
  · change φ (dC c) + dA (φ c) ∈ (⊥ : AddSubgroup A)
    rw [hd, h2]
    exact zero_mem _
  · rcases ω with k | j <;> simp [levelOp]
  · obtain ⟨e, s⟩ := i
    have hb' : dA b = φ a := by
      have : φ a + dA b = 0 := by simpa using hab
      rw [eq_neg_of_add_eq_zero_right this, hneg]
    obtain ⟨c, hc, hdc⟩ := (hq s).1 a ha.1 hda ⟨b, by simpa using hb.1, hb'⟩
    obtain ⟨c₀, hc₀, hc₀e, r, -, hre, rfl⟩ := hC.exists_add_of_mem_level hc (e + 1)
    refine ⟨c₀, ⟨by simpa using hc₀, by simpa using hc₀e⟩, ?_⟩
    change dC c₀ = a
    have h4 : a - dC c₀ = dC r := by rw [← hdc, map_add]; abel
    refine (sub_eq_zero.1 (eq_zero_of_mem_grade_of_mem_iSup_ne hC (e := e) ?_ ?_)).symm
    · have := hC.d_mem_grade _ _ hc₀e
      exact sub_mem ha.2 (by simpa using this)
    · rw [h4]
      have := hC.d_mem_iSup_ne hre
      simpa using this
  · obtain ⟨e, s⟩ := i
    have hb1 : b ∈ levelA s := by simpa using hb.1
    have hb2 : b ∈ gradeA (e + 1) := by simpa using hb.2
    obtain ⟨c, hc, hdc, b₁, hb₁, hdb₁⟩ := (hq s).2 b hb1 (by simpa using hdb)
    obtain ⟨c₀, hc₀, hc₀e, hdc₀, r, -, hre, rfl⟩ := hC.exists_cycle_of_mem_level hc hdc (e + 1)
    obtain ⟨b₂, hb₂, hb₂e, r', -, hr'e, rfl⟩ := hA.exists_add_of_mem_level hb₁ (e + 1 + 1)
    refine ⟨c₀, ⟨by simpa using hc₀, by simpa using hc₀e⟩, hdc₀, b₂,
      ⟨by simpa using hb₂, by simpa using hb₂e⟩, ?_⟩
    change φ c₀ + b + dA b₂ ∈ (⊥ : AddSubgroup A)
    rw [AddSubgroup.mem_bot]
    refine eq_zero_of_mem_grade_of_mem_iSup_ne hA (e := e + 1) ?_ ?_
    · have := hA.d_mem_grade _ _ hb₂e
      exact add_mem (add_mem (hg _ _ hc₀e) hb2) (by simpa using this)
    · have h5 : φ c₀ + b + dA b₂ = φ r - dA r' := by
        rw [map_add, map_add] at hdb₁
        have e1 : dA b₂ = φ c₀ + φ r - b - dA r' := eq_sub_of_add_eq hdb₁
        rw [e1, show φ c₀ + b + (φ c₀ + φ r - b - dA r') = (φ c₀ + φ c₀) + (φ r - dA r') by abel,
          h2, zero_add]
      rw [h5]
      refine sub_mem ?_ (by simpa using hA.d_mem_iSup_ne hr'e)
      have hle : (⨆ j, ⨆ (_ : j ≠ e + 1), gradeC j) ≤
          (⨆ j, ⨆ (_ : j ≠ e + 1), gradeA j).comap φ.toAddMonoidHom := by
        refine iSup₂_le fun j hj x hx => ?_
        exact (le_iSup₂ (f := fun j (_ : j ≠ e + 1) => gradeA j) j hj) (hg j x hx)
      exact hle hre

/-- **Quasi-isomorphic filtered complexes** have isomorphic homology of the levels modulo any
list of operators that is regular on both. -/
theorem nonempty_quotientHomology_addEquiv_of_filteredQuasiIsomorphic {B : Type} [AddCommGroup B]
    [Module (MvPolynomial σ (ZMod 2)) B] {gradeB : ℤ → AddSubgroup B}
    {levelB : (ι → ℚ) → Submodule (MvPolynomial σ (ZMod 2)) B}
    {dB : B →ₗ[MvPolynomial σ (ZMod 2)] B} (hA : Grid.IsFilteredComplex g gradeA levelA dA)
    (hB : Grid.IsFilteredComplex g gradeB levelB dB)
    (h : Grid.FilteredQuasiIsomorphic g gradeA levelA dA gradeB levelB dB) {ε : ι → ℚ}
    (hε : ∀ j, 0 ≤ ε j) (l : List (σ ⊕ ι))
    (hlA : IsRegularList (levelShift g ε) (indexedLevel gradeA levelA) (levelOp σ ι A) l)
    (hlB : IsRegularList (levelShift g ε) (indexedLevel gradeB levelB) (levelOp σ ι B) l)
    (i : ℤ × (ι → ℚ)) :
    Nonempty (quotientHomology (degreeShift ι) (indexedLevel gradeA levelA)
        (modPart (levelShift g ε) (indexedLevel gradeA levelA) (levelOp σ ι A) l)
        dA.toAddMonoidHom i ≃+
      quotientHomology (degreeShift ι) (indexedLevel gradeB levelB)
        (modPart (levelShift g ε) (indexedLevel gradeB levelB) (levelOp σ ι B) l)
        dB.toAddMonoidHom i) := by
  obtain ⟨C, _, _, gradeC, levelC, dC, hC, ⟨φ, hφ⟩, ψ, hψ⟩ := h
  exact nonempty_quotientHomology_addEquiv (isOperatorComplex_of_isFilteredComplex hC hε)
    (isOperatorComplex_of_isFilteredComplex hA hε) (isOperatorComplex_of_isFilteredComplex hB hε)
    (isCyclesIso_of_isFilteredQuasiIso hC hA hφ) (isCyclesIso_of_isFilteredQuasiIso hC hB hψ)
    l hlA hlB i

/-- A projection that carries the levels onto subgroups of a smaller complex, with kernel `R`,
identifies the homology modulo `R` with that of the smaller complex, at the indices of a set `P`
that is invariant under the shift. -/
theorem nonempty_quotientHomology_addEquiv_of_projection {I X W : Type*} [AddCommGroup I]
    [AddCommGroup X] [AddCommGroup W] {δ : I} {L R : I → AddSubgroup X} {d : X →+ X}
    {dW : W →+ W} (π : I → X →+ W) (T : I → AddSubgroup W)
    (P : I → Prop) (hP : ∀ i, P (i + δ) ↔ P i) (hmap : ∀ i, P i → (L i).map (π i) = T i)
    (hker : ∀ i c, P i → c ∈ L i → (π i c = 0 ↔ c ∈ R i))
    (hRL : ∀ i, R i ≤ L i) (hd : ∀ i c, c ∈ L (i + δ) → d c ∈ L i)
    (hπd : ∀ i c, P i → c ∈ L (i + δ) → π i (d c) = dW (π (i + δ) c)) {i : I} (hi : P i) :
    Nonempty (quotientHomology δ L R d i ≃+
      (↥(T i ⊓ dW.ker) ⧸ ((T (i + δ)).map dW).addSubgroupOf (T i ⊓ dW.ker))) := by
  have hm : P (i - δ) := (hP _).1 (by rwa [sub_add_cancel])
  have hp : P (i + δ) := (hP i).2 hi
  have hcyc : ∀ c ∈ L i ⊓ (R (i - δ)).comap d, π i c ∈ T i ⊓ dW.ker := fun c hc => by
    have hc' : c ∈ L (i - δ + δ) := by rw [sub_add_cancel]; exact hc.1
    refine ⟨hmap i hi ▸ ⟨c, hc.1, rfl⟩, ?_⟩
    change dW (π i c) = 0
    rw [show π i c = π (i - δ + δ) c by rw [sub_add_cancel],
      ← hπd _ _ hm hc', (hker _ _ hm (hd _ _ hc')).2 hc.2]
  let f : ↥(L i ⊓ (R (i - δ)).comap d) →+
      ↥(T i ⊓ dW.ker) ⧸ ((T (i + δ)).map dW).addSubgroupOf (T i ⊓ dW.ker) :=
    (QuotientAddGroup.mk' _).comp (((π i).comp (AddSubgroup.subtype _)).codRestrict _
      fun c => hcyc c.1 c.2)
  have hf : Function.Surjective f := fun q => by
    obtain ⟨⟨t, ht, hdt⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨c, hc, rfl⟩ : t ∈ (L i).map (π i) := (hmap i hi).symm ▸ ht
    have hc' : c ∈ L (i - δ + δ) := by rw [sub_add_cancel]; exact hc
    refine ⟨⟨c, hc, (hker _ _ hm (hd _ _ hc')).1 ?_⟩, rfl⟩
    rw [hπd _ _ hm hc', sub_add_cancel]
    exact hdt
  have hk : f.ker = (R i ⊔ (L (i + δ)).map d).addSubgroupOf (L i ⊓ (R (i - δ)).comap d) := by
    ext ⟨c, hc⟩
    refine (QuotientAddGroup.eq_zero_iff _).trans ?_
    change π i c ∈ (T (i + δ)).map dW ↔ c ∈ R i ⊔ (L (i + δ)).map d
    constructor
    · rintro ⟨t, ht, htc⟩
      obtain ⟨b, hb, rfl⟩ : t ∈ (L (i + δ)).map (π (i + δ)) := (hmap (i + δ) hp).symm ▸ ht
      refine AddSubgroup.mem_sup.2 ⟨c - d b,
        (hker i _ hi (sub_mem hc.1 (hd _ _ hb))).1 ?_, d b, ⟨b, hb, rfl⟩, sub_add_cancel _ _⟩
      rw [map_sub, hπd _ _ hi hb, htc, sub_self]
    · intro h
      obtain ⟨r, hr, _, ⟨b, hb, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 h
      refine ⟨π (i + δ) b, hmap (i + δ) hp ▸ ⟨b, hb, rfl⟩, ?_⟩
      rw [map_add, (hker i r hi (hRL i hr)).2 hr, hπd _ _ hi hb, zero_add]
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hk.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective f hf)⟩

/-- Quotients of equal subgroups by equal subgroups. -/
theorem nonempty_quotient_addEquiv_submodule {k V : Type*} [Ring k] [AddCommGroup V] [Module k V]
    {S T : AddSubgroup V} {P N : Submodule k V} (hS : ∀ v, v ∈ S ↔ v ∈ P)
    (hT : ∀ v, v ∈ T ↔ v ∈ N) :
    Nonempty (↥S ⧸ T.addSubgroupOf S ≃+ ↥P ⧸ N.comap P.subtype) := by
  let f : ↥S →+ ↥P ⧸ N.comap P.subtype :=
    (Submodule.mkQ _).toAddMonoidHom.comp (S.subtype.codRestrict P fun v => (hS v).1 v.2)
  have hf : Function.Surjective f := fun q => by
    obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ⟨⟨v, (hS v).2 hv⟩, rfl⟩
  have hk : f.ker = T.addSubgroupOf S := by
    ext ⟨v, hv⟩
    exact (Submodule.Quotient.mk_eq_zero _).trans (hT v).symm
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hk.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective f hf)⟩

end FloerAnalysis.Link
