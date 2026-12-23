import Canon.Algebra.Homology.YonedaRing
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Tests for the Yoneda ring

* In degree `0` it is `End X`, in the same order of multiplication; so it need not be commutative.
* Degrees add, the classes of distinct degree are independent, and every element is a sum of classes
  of finitely many degrees.
* Over a field it is `End X` and nothing more; for `ℤ/2` over `ℤ` degree `1` is not zero.
* For `ℤ/2` over `ℤ/4` it is the ring of polynomials over the field of two elements in the class of
  `ℤ/4`, so products of classes of positive degree need not vanish.
* For `ℤ/3` over `ℤ/9` the square of the class of `ℤ/9` is its composite with itself, without a
  sign.
-/

noncomputable section

universe w v u

open CategoryTheory Abelian Limits

namespace CategoryTheory.Abelian.ExtAlgebraSanity

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {X : C}

/-- Degree zero is `End X`, composed in the same order. -/
theorem of_mk₀_mul (f g : End X) :
    ExtAlgebra.of 0 (Ext.mk₀ f) * ExtAlgebra.of 0 (Ext.mk₀ g) =
      ExtAlgebra.of 0 (Ext.mk₀ (f * g : End X)) := by
  rw [ExtAlgebra.of_mul_of, Ext.mk₀_comp_mk₀, End.mul_def]

/-- The unit is the identity of `X` in degree zero. -/
theorem of_mk₀_id : ExtAlgebra.of 0 (Ext.mk₀ (𝟙 X)) = 1 :=
  ExtAlgebra.one_def.symm

/-- The graded product of classes in degree zero is multiplication in `End X`, whose unit is the
graded unit. -/
theorem extGRing_mk₀ (f g : End X) :
    (extGRing X).mul (Ext.mk₀ f) (Ext.mk₀ g) = Ext.mk₀ (f * g : End X) ∧
      (extGRing X).one = Ext.mk₀ (1 : End X) :=
  ⟨Ext.mk₀_comp_mk₀ _ _, rfl⟩

/-- The product of classes of degrees `i` and `j` has degree `i + j` and is the composite of the
second class followed by the first. -/
theorem of_mul_of_eq {i j n : ℕ} (f : Ext X X i) (g : Ext X X j) (h : j + i = n) :
    ExtAlgebra.of i f * ExtAlgebra.of j g = ExtAlgebra.of n (g.comp f h) := by
  subst h
  rw [ExtAlgebra.of_mul_of]
  exact DirectSum.of_eq_of_gradedMonoid_eq (Ext.mk_comp_congr g f _ _)

/-- A class of each degree is determined by its image. -/
theorem of_injective (n : ℕ) : Function.Injective (ExtAlgebra.of (X := X) n) :=
  DirectSum.of_injective n

/-- Classes of different degrees are different unless both vanish. -/
theorem of_eq_of_ne {i j : ℕ} (h : i ≠ j) (f : Ext X X i) (g : Ext X X j)
    (hfg : ExtAlgebra.of i f = ExtAlgebra.of j g) : f = 0 := by
  have h1 := congrArg (fun x : DirectSum ℕ (fun n => Ext X X n) => x i) hfg
  exact ((DirectSum.of_eq_same i f).symm.trans h1).trans (DirectSum.of_eq_of_ne j i g h)

/-- Every element is a sum of classes of finitely many degrees. -/
theorem exists_eq_sum (x : ExtAlgebra X) :
    ∃ (s : Finset ℕ) (f : ∀ n, Ext X X n), x = ∑ n ∈ s, ExtAlgebra.of n (f n) := by
  classical
  let y : DirectSum ℕ fun n => Ext X X n := x
  exact ⟨DFinsupp.support y, fun n => y n, (DirectSum.sum_support_of y).symm⟩

/-- **Computation.**  Let `X` have the endomorphisms `0 ≠ 1` only, and let `X → P → X` be an
extension with `P` projective in which every map `P → X` vanishes on the subobject `X`. Then every
element of the Yoneda ring is a sum of different powers of the class of this extension, in one way
only: the ring is that of the polynomials over the field of two elements. -/
theorem existsUnique_sum_pow {P : C} [Projective P] {i : X ⟶ P} {p : P ⟶ X} {w : i ≫ p = 0}
    (hS : (ShortComplex.mk i p w).ShortExact) (hi : ∀ f : P ⟶ X, i ≫ f = 0)
    (hX : ∀ f : X ⟶ X, f = 0 ∨ f = 𝟙 X) (h0 : 𝟙 X ≠ 0) (x : ExtAlgebra X) :
    ∃! s : Finset ℕ, x = ∑ n ∈ s, ExtAlgebra.of 1 (hS.extClass : Ext X X 1) ^ n := by
  classical
  let c : ∀ n, Ext X X n := fun n => Nat.rec (Ext.mk₀ (𝟙 X))
    (fun n d => (hS.extClass : Ext X X 1).comp d (add_comm 1 n)) n
  have hc : ∀ n, ExtAlgebra.of 1 (hS.extClass : Ext X X 1) ^ n = ExtAlgebra.of n (c n) := by
    intro n
    induction n with
    | zero => exact (pow_zero _).trans of_mk₀_id.symm
    | succ n ih => rw [pow_succ, ih, ExtAlgebra.of_mul_of]
  have hall : ∀ (n : ℕ) (f : Ext X X n), f ≠ 0 → f = c n := by
    intro n
    induction n with
    | zero =>
      intro f hf
      obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 f
      obtain rfl | rfl := hX g
      · exact (hf (Ext.mk₀_zero X X)).elim
      · rfl
    | succ n ih =>
      intro f hf
      obtain ⟨g, rfl⟩ := Ext.contravariant_sequence_exact₃ hS X f
        (((Ext.mk₀ p).comp f (zero_add (n + 1))).eq_zero_of_projective) (add_comm 1 n)
      rw [ih g fun h => hf (by rw [h, Ext.comp_zero])]
  have hne : ∀ n, c n ≠ 0 := by
    intro n
    induction n with
    | zero => exact fun h => h0 ((Ext.mk₀_bijective X X).1 (h.trans (Ext.mk₀_zero X X).symm))
    | succ n ih =>
      intro h
      obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₁ hS X (c n) (add_comm 1 n) h
      apply ih
      rw [← hy]
      rcases n with _ | n
      · obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
        simp [Ext.mk₀_comp_mk₀, hi]
      · rw [show y = 0 from y.eq_zero_of_projective]
        exact Ext.comp_zero _ _ _ _ _
  simp only [hc]
  let y : DirectSum ℕ fun n => Ext X X n := x
  refine ⟨DFinsupp.support y, (DirectSum.sum_support_of y).symm.trans
    (Finset.sum_congr rfl fun n hn => congrArg (ExtAlgebra.of n)
      (hall n _ (DFinsupp.mem_support_iff.1 hn))), fun t ht => Finset.ext fun m => ?_⟩
  let ev : ExtAlgebra X →+ Ext X X m :=
    (DFinsupp.evalAddMonoidHom m : (DirectSum ℕ fun n => Ext X X n) →+ Ext X X m)
  have h1 : ∀ n ∈ t, n ≠ m → ev (ExtAlgebra.of n (c n)) = 0 := fun n _ hn =>
    DirectSum.of_eq_of_ne n m (c n) hn.symm
  have h2 : ev x = ∑ n ∈ t, ev (ExtAlgebra.of n (c n)) := (congrArg ev ht).trans (map_sum ev _ _)
  refine Iff.trans ⟨fun hm => ?_, fun hm => ?_⟩ DFinsupp.mem_support_iff.symm
  · exact (h2.trans ((Finset.sum_eq_single_of_mem m hm h1).trans
      (DirectSum.of_eq_same m (c m)))).trans_ne (hne m)
  · by_contra h
    exact hm (h2.trans (Finset.sum_eq_zero fun n hn => h1 n hn fun e => h (e ▸ hn)))

/-- The class of an extension without a section is not zero. -/
theorem extClass_ne_zero {E : C} {i : X ⟶ E} {p : E ⟶ X} {w : i ≫ p = 0}
    (hS : (ShortComplex.mk i p w).ShortExact) (hs : ∀ s : X ⟶ E, s ≫ p ≠ 𝟙 X) :
    (hS.extClass : Ext X X 1) ≠ 0 := by
  intro h
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ (X := X) hS (Ext.mk₀ (𝟙 X) : Ext X X 0)
    (zero_add 1) (by rw [h, Ext.comp_zero])
  obtain ⟨s, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
  exact hs s ((Ext.mk₀_bijective _ _).1 ((Ext.mk₀_comp_mk₀ _ _).symm.trans hy))

section Examples

/-- Two endomorphisms of `ℚ²` whose classes do not commute. -/
theorem exists_not_commute :
    ∃ a b : ExtAlgebra (ModuleCat.of ℚ (Fin 2 → ℚ)), a * b ≠ b * a := by
  let p : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, 0]
  let q : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 0, 0]
  refine ⟨ExtAlgebra.of 0 (Ext.mk₀ (ModuleCat.ofHom p.toLin')),
    ExtAlgebra.of 0 (Ext.mk₀ (ModuleCat.ofHom q.toLin')), fun h => ?_⟩
  rw [of_mk₀_mul, of_mk₀_mul] at h
  have h1 := (Ext.mk₀_bijective _ _).1 (of_injective 0 h)
  have h2 := congrFun (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h1) ![0, 1]) 0
  simp [p, q, End.mul_def, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h2

/-- Over a field there is nothing in positive degree: the ring is `End X`. -/
theorem bijective_of_mk₀_of_field (k : Type) [Field k] (M : ModuleCat.{0} k) :
    Function.Bijective fun f : M ⟶ M => ExtAlgebra.of 0 (Ext.mk₀ f) := by
  refine ⟨fun f g h => (Ext.mk₀_bijective M M).1 (of_injective 0 h), fun x => ?_⟩
  induction x using ExtAlgebra.induction_on with
  | zero => exact ⟨0, by simp⟩
  | of' n f =>
    cases n with
    | zero =>
      obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective M M).2 f
      exact ⟨g, rfl⟩
    | succ n =>
      have : Projective M :=
        (IsProjective.iff_projective (R := k) M).1
          (Module.Projective.of_basis (Module.Basis.ofVectorSpace k M))
      exact ⟨0, by simp [Ext.eq_zero_of_projective f]⟩
  | add a b ha hb =>
    obtain ⟨f, rfl⟩ := ha
    obtain ⟨g, rfl⟩ := hb
    exact ⟨f + g, by simp [Ext.mk₀_add]⟩

/-- For `ℤ/2` over `ℤ` the extension by `ℤ/4` is a nonzero class of degree one, so the ring is more
than the endomorphism ring. -/
theorem exists_degree_one_ne_zero :
    ∃ x : Ext (ModuleCat.of ℤ (ZMod 2)) (ModuleCat.of ℤ (ZMod 2)) 1,
      ExtAlgebra.of 1 x ≠ 0 := by
  let i : ZMod 2 →+ ZMod 4 := ZMod.lift 2 ⟨zmultiplesHom (ZMod 4) 2, by decide⟩
  let π : ZMod 4 →+ ZMod 2 := (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)).toAddMonoidHom
  let M : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 2)
  let E : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 4)
  let f : M ⟶ E := ModuleCat.ofHom i.toIntLinearMap
  let g : E ⟶ M := ModuleCat.ofHom π.toIntLinearMap
  have w : f ≫ g = 0 := ModuleCat.hom_ext (LinearMap.ext fun (z : ZMod 2) =>
    show π (i z) = 0 by revert z; decide)
  have hS : (ShortComplex.mk f g w).ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
    · refine (ShortComplex.moduleCat_exact_iff _).2 fun (y : ZMod 4) (hy : π y = 0) => ?_
      revert y
      show ∀ y : ZMod 4, π y = 0 → ∃ z : ZMod 2, i z = y
      decide
    · exact (ModuleCat.mono_iff_injective _).2 (show Function.Injective i by decide)
    · exact (ModuleCat.epi_iff_surjective _).2 (show Function.Surjective π by decide)
  refine ⟨hS.extClass, fun h => extClass_ne_zero hS (fun s hs => ?_)
    (of_injective 1 (h.trans (map_zero _).symm))⟩
  have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hs) (1 : ZMod 2)
  have h2 : s.hom (1 : ZMod 2) + s.hom (1 : ZMod 2) = (0 : ZMod 4) := by
    rw [← map_add]
    exact map_zero s.hom
  have h3 : ∀ z : ZMod 4, z + z = 0 → π z ≠ 1 := by decide
  exact h3 _ h2 h1

/-- The class of a self-extension `0 → X → P → X → 0` with projective middle term has a non-zero
square, unless it vanishes itself. -/
theorem of_extClass_mul_self_ne_zero {P : C} [Projective P] {i : X ⟶ P} {p : P ⟶ X}
    {w : i ≫ p = 0} (hS : (ShortComplex.mk i p w).ShortExact)
    (hx : (hS.extClass : Ext X X 1) ≠ 0) :
    ExtAlgebra.of 1 hS.extClass * ExtAlgebra.of 1 hS.extClass ≠ (0 : ExtAlgebra X) := by
  intro h
  rw [of_mul_of_eq _ _ (rfl : 1 + 1 = 2)] at h
  have h0 : (hS.extClass : Ext X X 1).comp hS.extClass (rfl : 1 + 1 = 2) = 0 :=
    of_injective 2 (h.trans (map_zero _).symm)
  obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₁ hS X hS.extClass (rfl : 1 + 1 = 2) h0
  exact hx (hy.symm.trans (by
    rw [show y = 0 from y.eq_zero_of_projective]
    exact Ext.comp_zero _ _ _ _ _))

/-- The `ℤ/4`-module `ℤ/2`. -/
def residueFour : ModuleCat.{0} (ZMod 4) :=
  letI : Module (ZMod 4) (ZMod 2) :=
    Module.compHom (ZMod 2) (ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2))
  ModuleCat.of (ZMod 4) (ZMod 2)

/-- The extension of `ℤ/2` by itself with the projective module `ℤ/4` in the middle: all its maps to
`ℤ/2` vanish on the subobject, and it has no section, not even an additive one. -/
theorem exists_extension_residueFour :
    ∃ (P : ModuleCat.{0} (ZMod 4)) (i : residueFour ⟶ P) (p : P ⟶ residueFour) (w : i ≫ p = 0),
      Projective P ∧ (ShortComplex.mk i p w).ShortExact ∧ (∀ f : P ⟶ residueFour, i ≫ f = 0) ∧
        ∀ s : residueFour →+ P, ∃ z, p.hom (s z) ≠ z := by
  let c : ZMod 4 →+* ZMod 2 := ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)
  let _ : Module (ZMod 4) (ZMod 2) := Module.compHom _ c
  let i : ZMod 2 →ₗ[ZMod 4] ZMod 4 :=
    { toFun := fun z => ((2 * z.val : ℕ) : ZMod 4)
      map_add' := by decide
      map_smul' := show ∀ (r : ZMod 4) (z : ZMod 2),
        ((2 * (c r * z).val : ℕ) : ZMod 4) = r * ((2 * z.val : ℕ) : ZMod 4) by decide }
  let π : ZMod 4 →ₗ[ZMod 4] ZMod 2 :=
    { toFun := c
      map_add' := map_add c
      map_smul' := fun r z => map_mul c r z }
  refine ⟨ModuleCat.of (ZMod 4) (ZMod 4), ModuleCat.ofHom i, ModuleCat.ofHom π,
    ModuleCat.hom_ext (LinearMap.ext fun (z : ZMod 2) => show π (i z) = 0 by revert z; decide),
    (IsProjective.iff_projective (R := ZMod 4) _).1
      (Module.Projective.of_free (R := ZMod 4) (P := ZMod 4)),
    ShortComplex.ShortExact.mk' ?_ ?_ ?_, fun h => ?_,
    fun (s : ZMod 2 →+ ZMod 4) => ⟨(1 : ZMod 2), ?_⟩⟩
  · refine (ShortComplex.moduleCat_exact_iff _).2 fun (y : ZMod 4) (hy : π y = 0) => ?_
    revert y
    show ∀ y : ZMod 4, π y = 0 → ∃ z : ZMod 2, i z = y
    decide
  · exact (ModuleCat.mono_iff_injective _).2 (show Function.Injective i by decide)
  · exact (ModuleCat.epi_iff_surjective _).2 (show Function.Surjective π by decide)
  · refine ModuleCat.hom_ext (LinearMap.ext fun (z : ZMod 2) => ?_)
    have h2 : ∀ z v : ZMod 2, c (i z) * v = 0 := by decide
    exact ((congrArg h.hom (mul_one (i z)).symm).trans (h.hom.map_smul (i z) (1 : ZMod 4))).trans
      (h2 z (h.hom (1 : ZMod 4)))
  · have h2 : s 1 + s 1 = 0 := (map_add s 1 1).symm.trans (map_zero s)
    exact (show ∀ z : ZMod 4, z + z = 0 → c z ≠ 1 by decide) _ h2

/-- **Example.**  The Yoneda ring of `ℤ/2` over `ℤ/4` is the ring of polynomials over the field of
two elements in a class `x` of degree one: every element is a sum of different powers of `x`, in
one way only. -/
theorem exists_forall_existsUnique_sum_pow :
    ∃ x : Ext residueFour residueFour 1, ∀ y : ExtAlgebra residueFour,
      ∃! s : Finset ℕ, y = ∑ n ∈ s, ExtAlgebra.of 1 x ^ n := by
  obtain ⟨P, i, p, w, hP, hS, hi, -⟩ := exists_extension_residueFour
  refine ⟨hS.extClass, existsUnique_sum_pow hS hi (fun h => ?_) fun h => ?_⟩
  · have h2 : ∀ v : ZMod 2, v = 0 ∨ v = 1 := by decide
    refine (h2 (h.hom (1 : ZMod 2))).imp (fun h1 => ?_) fun h1 => ?_ <;>
      refine ModuleCat.hom_ext (LinearMap.ext fun (z : ZMod 2) => ?_) <;>
      obtain rfl | rfl := h2 z
    · exact h.hom.map_zero
    · exact h1
    · exact h.hom.map_zero
    · exact h1
  · exact one_ne_zero (α := ZMod 2)
      (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) (1 : ZMod 2))

/-- **Example.**  For `ℤ/2` as a module over `ℤ/4`, the class of the extension by `ℤ/4` is a
class of degree one with non-zero square. -/
theorem exists_degree_one_mul_ne_zero :
    ∃ (M : ModuleCat.{0} (ZMod 4)) (x : Ext M M 1),
      ExtAlgebra.of 1 x * ExtAlgebra.of 1 x ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_forall_existsUnique_sum_pow
  refine ⟨residueFour, x, fun h => Finset.singleton_ne_empty 2 ((hx 0).unique ?_ ?_)⟩
  · rw [Finset.sum_singleton, sq, h]
  · rw [Finset.sum_empty]

/-- **No sign in the product.**  For `ℤ/3` as a module over `ℤ/9`, the square of the class of the
extension by `ℤ/9` is the class of its Yoneda composite with itself, and this is not its own
negative: a product with the sign `(-1)^(i j)` in degrees `i` and `j` would be another one. -/
theorem exists_degree_one_mul_ne_neg :
    ∃ (M : ModuleCat.{0} (ZMod 9)) (x : Ext M M 1),
      ExtAlgebra.of 1 x * ExtAlgebra.of 1 x = ExtAlgebra.of 2 (x.comp x rfl) ∧
        ExtAlgebra.of 1 x * ExtAlgebra.of 1 x ≠ -ExtAlgebra.of 2 (x.comp x rfl) := by
  let c : ZMod 9 →+* ZMod 3 := ZMod.castHom (by norm_num : 3 ∣ 9) (ZMod 3)
  let _ : Module (ZMod 9) (ZMod 3) := Module.compHom _ c
  let i : ZMod 3 →ₗ[ZMod 9] ZMod 9 :=
    { toFun := fun z => ((3 * z.val : ℕ) : ZMod 9)
      map_add' := by decide
      map_smul' := show ∀ (r : ZMod 9) (z : ZMod 3),
        ((3 * (c r * z).val : ℕ) : ZMod 9) = r * ((3 * z.val : ℕ) : ZMod 9) by decide }
  let π : ZMod 9 →ₗ[ZMod 9] ZMod 3 :=
    { toFun := c
      map_add' := map_add c
      map_smul' := fun r z => map_mul c r z }
  let P : ModuleCat.{0} (ZMod 9) := ModuleCat.of (ZMod 9) (ZMod 9)
  let M : ModuleCat.{0} (ZMod 9) := ModuleCat.of (ZMod 9) (ZMod 3)
  let f : M ⟶ P := ModuleCat.ofHom i
  let g : P ⟶ M := ModuleCat.ofHom π
  have w : f ≫ g = 0 := ModuleCat.hom_ext (LinearMap.ext fun (z : ZMod 3) =>
    show π (i z) = 0 by revert z; decide)
  have hS : (ShortComplex.mk f g w).ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
    · refine (ShortComplex.moduleCat_exact_iff _).2 fun (y : ZMod 9) (hy : π y = 0) => ?_
      revert y
      show ∀ y : ZMod 9, π y = 0 → ∃ z : ZMod 3, i z = y
      decide
    · exact (ModuleCat.mono_iff_injective _).2 (show Function.Injective i by decide)
    · exact (ModuleCat.epi_iff_surjective _).2 (show Function.Surjective π by decide)
  have : Projective P :=
    (IsProjective.iff_projective (R := ZMod 9) P).1
      (Module.Projective.of_free (R := ZMod 9) (P := ZMod 9))
  have h3 : 𝟙 M + 𝟙 M + 𝟙 M = 0 := ModuleCat.hom_ext (LinearMap.ext fun (z : ZMod 3) =>
    show z + z + z = 0 by revert z; decide)
  have hsq := of_extClass_mul_self_ne_zero hS <| extClass_ne_zero hS fun s hs => by
    have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hs) (1 : ZMod 3)
    have h2 : s.hom (1 : ZMod 3) + s.hom (1 : ZMod 3) + s.hom (1 : ZMod 3) = (0 : ZMod 9) := by
      rw [← map_add, ← map_add]
      exact map_zero s.hom
    have h4 : ∀ z : ZMod 9, z + z + z = 0 → π z ≠ 1 := by decide
    exact h4 _ h2 h1
  have h5 (z : Ext M M 2) : z + z + z = 0 := by
    simpa [Ext.mk₀_add, Ext.comp_add] using
      congrArg (fun t => z.comp (Ext.mk₀ t) (add_zero 2)) h3
  refine ⟨M, hS.extClass, of_mul_of_eq _ _ rfl, fun h => hsq ?_⟩
  rw [of_mul_of_eq _ _ (rfl : 1 + 1 = 2)] at h ⊢
  have h6 := congrArg (ExtAlgebra.of 2) (h5 (hS.extClass.comp hS.extClass rfl))
  rwa [map_add, map_add, map_zero, add_eq_zero_iff_eq_neg.2 h, zero_add] at h6

end Examples

end CategoryTheory.Abelian.ExtAlgebraSanity

end
