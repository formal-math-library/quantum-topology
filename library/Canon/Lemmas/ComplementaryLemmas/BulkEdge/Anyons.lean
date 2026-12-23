import Canon.Lemmas.SharedLemmasB.RibbonFusionDimensions
import Canon.Lemmas.TensorCat.VecG.FusionRules
import Canon.Lemmas.TensorCat.VecG.GaussSum

/-!
# Four anyons with a fermion

The vector spaces graded by the cyclic group of order four, with the abelian cocycle of the eighth
root of unity `ξ = e^{2πi/8}`, are the anyons `1`, `a`, `ε`, `ā` with `a ⊗ a = ε` and the spins `1`,
`ξ`, `-1`, `ξ`.
-/

open CategoryTheory MonoidalCategory TensorCat TensorCat.VecG groupCohomology
  groupCohomology.mulAbelianCocycles₃

noncomputable section

namespace ComplementaryLemmas.BulkEdge

/-- The eighth root of unity `e^{2πi/8}`. -/
def root : ℂˣ := Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / 8)) (Complex.exp_ne_zero _)

theorem root_pow (n : ℕ) :
    ((root ^ n : ℂˣ) : ℂ) = Complex.exp (2 * Real.pi * Complex.I * (n / 8)) := by
  rw [Units.val_pow_eq_pow_val, root, Units.val_mk0, ← Complex.exp_nat_mul]
  congr 1
  ring

theorem root_pow_eight : root ^ (2 * 4) = 1 :=
  Units.ext (by rw [root_pow]; norm_num)

theorem root_pow_sixteen : root ^ (4 * 4) = 1 := by
  rw [show 4 * 4 = 2 * 4 * 2 by norm_num, pow_mul, root_pow_eight, one_pow]

/-- The abelian cocycle. -/
abbrev cocycle : mulAbelianCocycles₃ (Multiplicative (ZMod 4)) ℂˣ :=
  cyclic (n := 4) root root_pow_eight root_pow_sixteen

/-- The anyons. -/
abbrev Anyons : Type _ := VecG ℂ (toCocycle cocycle)

instance : RibbonCategory Anyons where
  twist X := (twist cocycle).app X
  twist_naturality f := (twist cocycle).hom.naturality f
  twist_tensor X Y := (isRibbon_twist cocycle).1 X Y
  twist_rightDual X := ((isRibbon_twist cocycle).2 X).symm

/-- The anyon of a class modulo `4`. -/
abbrev anyon (a : ZMod 4) : Anyons := single ℂ (toCocycle cocycle) (Multiplicative.ofAdd a)

instance (a : ZMod 4) : IsAbsolutelySimple ℂ (anyon a) where
  surjective_algebraMap f := by
    have h := (finrank_eq_one_iff_of_nonzero' (𝟙 (anyon a)) (id_single_ne_zero _)).1
      ((finrank_single_hom_single _ _).trans (if_pos rfl)) f
    obtain ⟨c, hc⟩ := h
    exact ⟨c, by rw [Algebra.algebraMap_eq_smul_one, ← hc]; rfl⟩

instance : IsAbsolutelySimple ℂ (𝟙_ Anyons) := inferInstanceAs (IsAbsolutelySimple ℂ (anyon 0))

/-- The class of simple objects of an anyon. -/
def label (a : ZMod 4) : CategoryTheory.SimpleClass Anyons :=
  ⟨_root_.Quotient.mk (isIsomorphicSetoid Anyons) (anyon a),
    Simple.of_iso (Nonempty.some (α := _ ≅ anyon a)
      (_root_.Quotient.mk_out (s := isIsomorphicSetoid Anyons) _))⟩

theorem nonempty_out_label_iso (a : ZMod 4) : Nonempty ((label a).1.out ≅ anyon a) :=
  _root_.Quotient.mk_out (s := isIsomorphicSetoid Anyons) _

/-- The classes of the anyons are those of the simple objects. -/
def labelEquiv : ZMod 4 ≃ CategoryTheory.SimpleClass Anyons :=
  Equiv.ofBijective label <| by
    refine ⟨fun a b h => ?_, fun c => ?_⟩
    · have h1 : Nonempty (anyon a ≅ anyon b) := _root_.Quotient.exact (congrArg Subtype.val h)
      exact Multiplicative.ofAdd.injective (single_iso_iff.1 h1)
    · have := c.2
      obtain ⟨i, hi⟩ := exists_iso_single_of_simple c.1.out
      refine ⟨Multiplicative.toAdd (c.1.out.deg i), Subtype.ext ?_⟩
      exact (_root_.Quotient.sound (s := isIsomorphicSetoid Anyons)
        ⟨asIso (incl c.1.out i)⟩).trans (_root_.Quotient.out_eq c.1)

/-- The classes of the anyons fuse as the elements of the group. -/
theorem exists_ne_zero_iff (a b c : ZMod 4) :
    (∃ f : (label c).1.out ⟶ (label a).1.out ⊗ (label b).1.out, f ≠ 0) ↔ c = a + b := by
  obtain ⟨ea⟩ := nonempty_out_label_iso a
  obtain ⟨eb⟩ := nonempty_out_label_iso b
  obtain ⟨ec⟩ := nonempty_out_label_iso c
  obtain ⟨e⟩ := nonempty_single_tensor_single_iso (k := ℂ) (ω := toCocycle cocycle)
    (Multiplicative.ofAdd a) (Multiplicative.ofAdd b)
  let φ := Linear.homCongr ℂ ec ((ea ⊗ᵢ eb) ≪≫ e)
  constructor
  · rintro ⟨f, hf⟩
    by_contra h
    exact hf (φ.map_eq_zero_iff.1
      (single_hom_eq_zero (fun h' => h (Multiplicative.ofAdd.injective h')) _))
  · rintro rfl
    exact ⟨φ.symm (𝟙 (anyon (a + b))), fun h => id_single_ne_zero _ (φ.symm.map_eq_zero_iff.1 h)⟩

theorem exists_hom_ne_zero_iff (a b c : CategoryTheory.SimpleClass Anyons) :
    (∃ f : c.1.out ⟶ a.1.out ⊗ b.1.out, f ≠ 0) ↔
      labelEquiv.symm c = labelEquiv.symm a + labelEquiv.symm b := by
  obtain ⟨a, rfl⟩ := labelEquiv.surjective a
  obtain ⟨b, rfl⟩ := labelEquiv.surjective b
  obtain ⟨c, rfl⟩ := labelEquiv.surjective c
  simp only [Equiv.symm_apply_apply]
  exact exists_ne_zero_iff a b c

theorem twistScalar_label (a : ZMod 4) :
    RibbonCategory.twistScalar (label a).1.out = ((root ^ (a.val * a.val) : ℂˣ) : ℂ) := by
  obtain ⟨e⟩ := nonempty_out_label_iso a
  have h1 : (BalancedCategory.twist (label a).1.out).hom =
      ((root ^ (a.val * a.val) : ℂˣ) : ℂ) • 𝟙 _ := by
    have h := (twist cocycle).hom.naturality e.hom
    rw [twist_hom_app_single] at h
    refine (cancel_mono e.hom).1 (h.symm.trans ?_)
    rw [Linear.comp_smul, Linear.smul_comp, Category.id_comp]
    exact congrArg _ (Category.comp_id e.hom)
  have h2 := Classical.epsilon_spec (p := fun c : ℂ =>
    (BalancedCategory.twist (label a).1.out).hom = c • 𝟙 _) ⟨_, h1⟩
  have := (label a).2
  exact smul_left_injective ℂ (id_nonzero (label a).1.out) (h2.symm.trans h1)

/-- The spins of the anyons. -/
theorem twistScalar_eq (c : CategoryTheory.SimpleClass Anyons) :
    RibbonCategory.twistScalar c.1.out = Complex.exp (2 * Real.pi * Complex.I *
      (((labelEquiv.symm c).valMinAbs : ℝ) ^ 2 / 8 : ℝ)) := by
  obtain ⟨a, rfl⟩ := labelEquiv.surjective c
  rw [Equiv.symm_apply_apply, show labelEquiv a = label a from rfl, twistScalar_label, root_pow]
  obtain ⟨n, hn⟩ : (8 : ℤ) ∣ (a.val * a.val : ℕ) - a.valMinAbs ^ 2 := by
    revert a
    decide
  have h : ((a.val * a.val : ℕ) : ℂ) = (a.valMinAbs : ℂ) ^ 2 + 8 * n := by
    exact_mod_cast sub_eq_iff_eq_add'.1 hn
  rw [h, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨n, ?_⟩
  push_cast
  ring

theorem labelEquiv_symm_unit : labelEquiv.symm SimpleClass.unit = 0 :=
  labelEquiv.symm_apply_eq.2 rfl

theorem qdim_label (a : ZMod 4) : RibbonCategory.qdim ℂ (label a).1.out = 1 := by
  obtain ⟨e⟩ := nonempty_out_label_iso a
  rw [SharedLemmasB.RibbonFusionDimensions.qdim_eq_ribbonScalarDim, ribbonScalarDim_eq_of_iso ℂ _ e]
  exact endScalar_ribbonDim_twist_single cocycle _

/-- The dimension of the phase is `4`. -/
theorem globalDim_eq : RibbonCategory.globalDim Anyons = 4 := by
  have h (a : ZMod 4) : RibbonCategory.qdim ℂ (labelEquiv a).1.out ^ 2 = 1 := by
    rw [show labelEquiv a = label a from rfl, qdim_label, one_pow]
  rw [RibbonCategory.globalDim, ← finsum_comp_equiv labelEquiv, finsum_eq_sum_of_fintype]
  simp only [h, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one,
    Nat.cast_ofNat]

/-- The Gauss sum of the phase is that of an edge of central charge `1`. -/
theorem gaussSum_eq : RibbonCategory.gaussSum Anyons =
    2 * Complex.exp (2 * Real.pi * Complex.I / 8) := by
  have h (a : ZMod 4) : RibbonCategory.qdim ℂ (labelEquiv a).1.out ^ 2 *
      RibbonCategory.twistScalar (labelEquiv a).1.out = ((root ^ (a.val * a.val) : ℂˣ) : ℂ) := by
    rw [show labelEquiv a = label a from rfl, qdim_label, one_pow, one_mul, twistScalar_label]
  rw [RibbonCategory.gaussSum, ← finsum_comp_equiv labelEquiv, finsum_eq_sum_of_fintype]
  simp only [h]
  change ∑ a : Fin 4, ((root ^ (ZMod.val (n := 4) a * ZMod.val (n := 4) a) : ℂˣ) : ℂ) = _
  rw [Fin.sum_univ_four]
  change ((root ^ 0 : ℂˣ) : ℂ) + ((root ^ 1 : ℂˣ) : ℂ) + ((root ^ 4 : ℂˣ) : ℂ) +
    ((root ^ 9 : ℂˣ) : ℂ) = _
  have h4 : ((root ^ 4 : ℂˣ) : ℂ) = -1 := by
    rw [root_pow, ← Complex.exp_pi_mul_I]
    congr 1
    push_cast
    ring
  rw [show root ^ 9 = root ^ (2 * 4) * root ^ 1 by rw [← pow_add], root_pow_eight, one_mul, h4,
    pow_zero, pow_one, Units.val_one, root, Units.val_mk0]
  ring

end ComplementaryLemmas.BulkEdge
