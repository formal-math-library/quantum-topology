import Canon.FurtherTheory.StolzTeichner.ProjectiveSpace
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Tests for the product of lines in complex projective spaces
-/

namespace FurtherTheory

open Polynomial TensorProduct
open scoped LinearAlgebra.Projectivization

namespace ProjectiveSpace

variable {m n : ℕ}

/-- The line through a polynomial of degree at most `m`. -/
noncomputable def line (m : ℕ) (f : ℂ[X]) (hf : f ≠ 0) (hd : f.natDegree ≤ m) : ProjectiveSpace m :=
  .mk ℂ (toFn (m + 1) f) (toFn_ne_zero hf (Nat.lt_succ_of_le hd))

theorem exists_line (x : ProjectiveSpace m) : ∃ f hf hd, line m f hf hd = x := by
  induction x using Projectivization.ind with | _ v hv =>
  refine ⟨ofFn (m + 1) v, (map_ne_zero_iff _ (injective_ofFn _)).2 hv,
    Nat.le_of_lt_succ (ofFn_natDegree_lt m.succ_pos v), ?_⟩
  simp only [line, toFn_comp_ofFn_eq_id]

theorem line_eq_line_iff {f g : ℂ[X]} {hf hd hg hd'} :
    line m f hf hd = line m g hg hd' ↔ Associated f g := by
  refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).trans ⟨fun ⟨a, ha⟩ => ?_, fun ⟨u, hu⟩ => ?_⟩
  · have h : C a * g = f := by
      rw [← map_smul] at ha
      have h := congrArg (ofFn (m + 1)) ha
      rwa [ofFn_comp_toFn_eq_id_of_natDegree_lt (Nat.lt_succ_of_le hd),
        ofFn_comp_toFn_eq_id_of_natDegree_lt
          (Nat.lt_succ_of_le ((natDegree_smul_le a g).trans hd')),
        smul_eq_C_mul] at h
    have ha : a ≠ 0 := by
      rintro rfl
      exact hf (h.symm.trans (by rw [C_0, zero_mul]))
    exact h ▸ associated_unit_mul_left g (C a) (isUnit_C.2 ha.isUnit)
  · obtain ⟨a, -, ha⟩ := Polynomial.isUnit_iff.1 (u⁻¹).isUnit
    refine ⟨a, ?_⟩
    rw [← map_smul, smul_eq_C_mul, ha, ← hu, _root_.mul_comm, mul_assoc, Units.mul_inv,
      _root_.mul_one]

/-- The product of the lines through two polynomials is the line through their product. -/
theorem mul_line {f g : ℂ[X]} (hf : f ≠ 0) (hd : f.natDegree ≤ m) (hg : g ≠ 0)
    (hd' : g.natDegree ≤ n) : mul m n (line m f hf hd, line n g hg hd') =
      line (m + n) (f * g) (_root_.mul_ne_zero hf hg) (natDegree_mul_le_of_le hd hd') := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ _
    (toFn_ne_zero hf (Nat.lt_succ_of_le hd))
  obtain ⟨b, hb⟩ := Projectivization.exists_smul_eq_mk_rep ℂ _
    (toFn_ne_zero hg (Nat.lt_succ_of_le hd'))
  refine (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).2 ⟨a * b, ?_⟩
  simp only [line, ← ha, ← hb, Units.smul_def, map_smul, smul_mul_smul_comm, Units.val_mul,
    ofFn_comp_toFn_eq_id_of_natDegree_lt (Nat.lt_succ_of_le hd),
    ofFn_comp_toFn_eq_id_of_natDegree_lt (Nat.lt_succ_of_le hd')]

theorem inclusion_line {f : ℂ[X]} (hf : f ≠ 0) (hd : f.natDegree ≤ m) :
    inclusion m (line m f hf hd) = line (m + 1) f hf (hd.trans m.le_succ) := by
  refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨1, (one_smul ℂ _).trans ?_⟩
  exact congrArg (toFn (m + 2)) (ofFn_comp_toFn_eq_id_of_natDegree_lt (Nat.lt_succ_of_le hd)).symm

/-- The product is compatible with the inclusions. -/
theorem mul_inclusion (x : ProjectiveSpace m) (y : ProjectiveSpace n) :
    mul m (n + 1) (x, inclusion n y) = inclusion (m + n) (mul m n (x, y)) := by
  obtain ⟨f, hf, hd, rfl⟩ := exists_line x
  obtain ⟨g, hg, hd', rfl⟩ := exists_line y
  rw [inclusion_line, mul_line, mul_line, inclusion_line]
  rfl

/-- The tautological line at a product is the tensor product of the tautological lines. -/
theorem exists_tensor_equiv (x : ProjectiveSpace m) (y : ProjectiveSpace n) :
    ∃ e : x.submodule ⊗[ℂ] y.submodule ≃ₗ[ℂ] (mul m n (x, y)).submodule,
      ∀ v w, ofFn (m + n + 1) (e (v ⊗ₜ w)).1 = ofFn (m + 1) v.1 * ofFn (n + 1) w.1 := by
  let b : (Fin (m + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ) →ₗ[ℂ] Fin (m + n + 1) → ℂ :=
    ((LinearMap.mul ℂ ℂ[X]).compl₁₂ (ofFn (m + 1)) (ofFn (n + 1))).compr₂ (toFn (m + n + 1))
  have hb (v w) : ofFn (m + n + 1) (b v w) = ofFn (m + 1) v * ofFn (n + 1) w :=
    ofFn_comp_toFn_eq_id_of_natDegree_lt (Nat.lt_succ_of_le (natDegree_mul_le_of_le
      (Nat.le_of_lt_succ (ofFn_natDegree_lt m.succ_pos v))
      (Nat.le_of_lt_succ (ofFn_natDegree_lt n.succ_pos w))))
  have hm : (mul m n (x, y)).submodule = ℂ ∙ b x.rep y.rep := Projectivization.submodule_mk _ _
  let f : x.submodule ⊗[ℂ] y.submodule →ₗ[ℂ] Fin (m + n + 1) → ℂ :=
    TensorProduct.lift (b.domRestrict₁₂ x.submodule y.submodule)
  let p : x.submodule := ⟨x.rep, x.submodule_eq.ge (Submodule.mem_span_singleton_self _)⟩
  let q : y.submodule := ⟨y.rep, y.submodule_eq.ge (Submodule.mem_span_singleton_self _)⟩
  have hz (z : x.submodule ⊗[ℂ] y.submodule) : ∃ c : ℂ, c • (p ⊗ₜ q) = z := by
    induction z with
    | zero => exact ⟨0, zero_smul ℂ _⟩
    | add z z' hz hz' =>
      obtain ⟨c, rfl⟩ := hz
      obtain ⟨c', rfl⟩ := hz'
      exact ⟨c + c', add_smul c c' _⟩
    | tmul v w =>
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (x.submodule_eq.le v.2)
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (y.submodule_eq.le w.2)
      refine ⟨a * c, ?_⟩
      rw [show v = a • p from Subtype.ext ha.symm, show w = c • q from Subtype.ext hc.symm,
        TensorProduct.smul_tmul_smul]
  have hr : LinearMap.range f = (mul m n (x, y)).submodule := by
    refine le_antisymm ?_ (hm.trans_le ((Submodule.span_singleton_le_iff_mem _ _).2 ⟨p ⊗ₜ q, rfl⟩))
    rintro _ ⟨z, rfl⟩
    obtain ⟨c, rfl⟩ := hz z
    rw [map_smul, hm]
    exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)
  have hi : Function.Injective f := fun z z' h => by
    obtain ⟨c, rfl⟩ := hz z
    obtain ⟨c', rfl⟩ := hz z'
    rw [map_smul, map_smul] at h
    rw [smul_left_injective ℂ (mul_ne_zero x.rep_nonzero y.rep_nonzero) h]
  exact ⟨(LinearEquiv.ofInjective f hi).trans (LinearEquiv.ofEq _ _ hr), fun v w => hb v.1 w.1⟩

/-- Example: every point of `ℂP²` is a product of two points of `ℂP¹`. -/
theorem surjective_mul : Function.Surjective (mul 1 1) := fun z => by
  obtain ⟨h, hh, hd, rfl⟩ := exists_line z
  obtain ⟨f, g, rfl, hf, hg⟩ : ∃ f g : ℂ[X], f * g = h ∧ f.natDegree ≤ 1 ∧ g.natDegree ≤ 1 := by
    by_cases h1 : h.natDegree ≤ 1
    · exact ⟨1, h, one_mul h, natDegree_one.trans_le zero_le_one, h1⟩
    · obtain ⟨a, ha⟩ := IsAlgClosed.exists_root h fun h0 =>
        h1 ((natDegree_eq_of_degree_eq_some h0).trans_le zero_le_one)
      obtain ⟨g, rfl⟩ := dvd_iff_isRoot.2 ha
      refine ⟨X - C a, g, rfl, (natDegree_X_sub_C a).le, ?_⟩
      have := natDegree_mul (left_ne_zero_of_mul hh) (right_ne_zero_of_mul hh)
      rw [natDegree_X_sub_C] at this
      omega
  exact ⟨(line 1 f (left_ne_zero_of_mul hh) hf, line 1 g (right_ne_zero_of_mul hh) hg),
    mul_line _ hf _ hg⟩

/-- Example: the factors of a point of `ℂP²` are unique up to their order. -/
theorem mul_eq_mul_iff (x y x' y' : ProjectiveSpace 1) :
    mul 1 1 (x, y) = mul 1 1 (x', y') ↔ (x = x' ∧ y = y') ∨ (x = y' ∧ y = x') := by
  obtain ⟨f, hf, hd, rfl⟩ := exists_line x
  obtain ⟨g, hg, hd', rfl⟩ := exists_line y
  obtain ⟨f', hf', he, rfl⟩ := exists_line x'
  obtain ⟨g', hg', he', rfl⟩ := exists_line y'
  rw [mul_line, mul_line]
  simp only [line_eq_line_iff]
  constructor
  · intro h
    have key {a b : ℂ[X]} (ha : a ≠ 0) (e : a * b = f' * g') (hd : f ∣ a)
        (hn : a.natDegree ≤ f.natDegree) : Associated f a ∧ Associated g b := by
      have h1 := associated_of_dvd_of_natDegree_le hd ha hn
      exact ⟨h1, (h.trans (.of_eq e.symm)).of_mul_left h1 hf⟩
    suffices H : (f ∣ f' ∧ f'.natDegree ≤ f.natDegree) ∨ (f ∣ g' ∧ g'.natDegree ≤ f.natDegree) from
      H.imp (fun H => key hf' rfl H.1 H.2) fun H => key hg' (_root_.mul_comm _ _) H.1 H.2
    obtain h0 | h0 : f.natDegree = 0 ∨ f.natDegree = 1 := by omega
    · have hu : IsUnit f := isUnit_iff_degree_eq_zero.2 ((degree_eq_iff_natDegree_eq hf).2 h0)
      have h1 := natDegree_eq_of_degree_eq (degree_eq_degree_of_associated h)
      rw [natDegree_mul hf hg, natDegree_mul hf' hg'] at h1
      obtain h2 | h2 : f'.natDegree = 0 ∨ g'.natDegree = 0 := by omega
      exacts [Or.inl ⟨hu.dvd, by omega⟩, Or.inr ⟨hu.dvd, by omega⟩]
    · have hp := (irreducible_of_degree_eq_one ((degree_eq_iff_natDegree_eq hf).2 h0)).prime
      exact ((hp.dvd_mul).1 ((dvd_mul_right f g).trans h.dvd)).imp (fun hd => ⟨hd, by omega⟩)
        fun hd => ⟨hd, by omega⟩
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
    exacts [h.mul_mul h', (h.mul_mul h').trans (.of_eq (_root_.mul_comm _ _))]

end ProjectiveSpace

end FurtherTheory
