import Canon.Khovanov.GradedFrobeniusModule
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Data.Finsupp.Basic
import Mathlib.Tactic.Ring

/-!
# Tests for graded modules over the Frobenius algebra of Khovanov homology

* The algebra `A` itself is a graded `A`-module: it has the basis `cᵏ` in degree `2k` and `cᵏ X`
  in degree `2k - 2`; its components of odd degree and of degree below `-2` vanish, `X` sends
  `1` to `X` and is not zero, and `c` is injective on it.
* The Laurent polynomials in `c`, with `X` acting by zero, form a graded `A`-module on which `c`
  is bijective; the grading of a graded `A`-module can be shifted.
* In a graded `A`-module, `c` preserves the kernel of `X`, the operator `c X` squares to zero,
  and if `X` is injective on a component then `X` vanishes on the component two degrees above.
-/

namespace Khovanov.GradedFrobeniusModule.Sanity

/-! ### Properties -/

section Properties

/-- If `X` is injective on the component `Mⱼ`, then `X` vanishes on `Mⱼ₊₂`. -/
theorem X_eq_zero_of_injective :
    ∀ (M : GradedFrobeniusModule.{0}) {i j k : ℤ} (hj : j + 2 = i) (hk : k + 2 = j),
      Function.Injective (M.X hk) → M.X hj = 0 := by
  intro M i j k hj hk hinj
  refine AddMonoidHom.ext fun m => hinj ?_
  rw [AddMonoidHom.zero_apply, map_zero]
  exact DFunLike.congr_fun (M.X_comp_X hj hk) m

/-- The operator `c` preserves the kernel of `X`. -/
theorem X_c_eq_zero_of_X_eq_zero :
    ∀ (M : GradedFrobeniusModule.{0}) {i j k : ℤ} (hj : i + 2 = j) (hk : k + 2 = i)
      (m : M.component i), M.X hk m = 0 → M.X hj (M.c hj m) = 0 := by
  intro M i j k hj hk m hm
  have h := DFunLike.congr_fun (M.X_comp_c hj hk) m
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hm, map_zero] at h
  exact h

/-- The operator `c X` on a component squares to zero. -/
theorem cX_comp_cX (M : GradedFrobeniusModule.{0}) {i k : ℤ} (hk : k + 2 = i) :
    ((M.c hk).comp (M.X hk)).comp ((M.c hk).comp (M.X hk)) = 0 := by
  have hl : k - 2 + 2 = k := by ring
  have h1 := M.X_comp_c hk hl
  have h2 := M.X_comp_X hk hl
  refine AddMonoidHom.ext fun m => ?_
  have h3 := DFunLike.congr_fun h1 (M.X hk m)
  have h4 := DFunLike.congr_fun h2 m
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.zero_apply] at h3 h4 ⊢
  rw [h3, h4, map_zero, map_zero]

end Properties

/-! ### The algebra `A` as a graded module over itself -/

section Free

/-- The degree of the basis element `cᵏ` (second entry `false`) or `cᵏ X` (second entry `true`)
of `A`. -/
def deg (b : ℕ × Bool) : ℤ := 2 * b.1 - if b.2 then 2 else 0

/-- The basis elements of degree `0` are `1` and `c X`. -/
theorem deg_eq_zero_iff (b : ℕ × Bool) : deg b = 0 ↔ b = (0, false) ∨ b = (1, true) := by
  obtain ⟨k, ε⟩ := b
  cases ε
  · simp [deg]
  · simp [deg]
    omega

/-- The action of `X` on the basis elements of degree `i`: `cᵏ` goes to `cᵏ X`, and `cᵏ X` goes
to zero. -/
noncomputable def freeX {i j : ℤ} (h : j + 2 = i) :
    ({b : ℕ × Bool // deg b = i} →₀ ℤ) →+ ({b : ℕ × Bool // deg b = j} →₀ ℤ) :=
  Finsupp.liftAddHom fun b =>
    if hb : b.1.2 = false then
      Finsupp.singleAddHom (⟨(b.1.1, true), by
        have h1 := b.2
        simp only [deg, hb] at h1 ⊢
        simp only [Bool.false_eq_true, if_false, if_true] at h1 ⊢
        omega⟩ : {b : ℕ × Bool // deg b = j})
    else 0

/-- The action of `c` on the basis elements of degree `i`: `cᵏ Xᵉ` goes to `cᵏ⁺¹ Xᵉ`. -/
noncomputable def freeC {i j : ℤ} (h : i + 2 = j) :
    ({b : ℕ × Bool // deg b = i} →₀ ℤ) →+ ({b : ℕ × Bool // deg b = j} →₀ ℤ) :=
  Finsupp.mapDomain.addMonoidHom fun b => ⟨(b.1.1 + 1, b.1.2), by
    have h1 := b.2
    simp only [deg] at h1 ⊢
    push_cast
    omega⟩

/-- The algebra `A`, free of rank two over `ℤ[c]` with basis `1`, `X`, as a graded module over
itself: the component of degree `i` is free on the elements `cᵏ` and `cᵏ X` of degree `i`. -/
noncomputable def free : GradedFrobeniusModule.{0} where
  component i := {b : ℕ × Bool // deg b = i} →₀ ℤ
  X h := freeX h
  c h := freeC h
  X_comp_c := by
    intro i j k hj hk
    refine Finsupp.addHom_ext fun b n => ?_
    obtain ⟨⟨a, ε⟩, hb⟩ := b
    cases ε <;>
      simp [freeX, freeC, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single]
  X_comp_X := by
    intro i j k hj hk
    refine Finsupp.addHom_ext fun b n => ?_
    obtain ⟨⟨a, ε⟩, hb⟩ := b
    cases ε <;> simp [freeX]

/-- The components of `A` of odd degree vanish. -/
theorem subsingleton_free_component_one : Subsingleton (free.component 1) := by
  have h : IsEmpty {b : ℕ × Bool // deg b = 1} :=
    ⟨fun b => by
      obtain ⟨⟨a, ε⟩, hb⟩ := b
      cases ε <;> simp [deg] at hb <;> omega⟩
  exact inferInstanceAs (Subsingleton ({b : ℕ × Bool // deg b = 1} →₀ ℤ))

/-- The components of `A` of degree below `-2` vanish. -/
theorem subsingleton_free_component_neg_four : Subsingleton (free.component (-4)) := by
  have h : IsEmpty {b : ℕ × Bool // deg b = -4} :=
    ⟨fun b => by
      obtain ⟨⟨a, ε⟩, hb⟩ := b
      cases ε <;> simp [deg] at hb <;> omega⟩
  exact inferInstanceAs (Subsingleton ({b : ℕ × Bool // deg b = -4} →₀ ℤ))

theorem deg_zero_false : deg (0, false) = 0 := by simp [deg]

theorem deg_zero_true : deg (0, true) = -2 := by simp [deg]

/-- In `A`, the operator `X` sends the unit `1`, of degree `0`, to the basis element `X`, of
degree `-2`. -/
theorem free_X_one :
    free.X (i := 0) (j := -2) rfl (Finsupp.single ⟨(0, false), deg_zero_false⟩ 1) =
      Finsupp.single ⟨(0, true), deg_zero_true⟩ 1 := by
  show freeX (i := 0) (j := -2) rfl (Finsupp.single ⟨(0, false), deg_zero_false⟩ 1) = _
  simp [freeX]

/-- In `A`, the operator `X` is not zero on the component of degree `0`. -/
theorem free_X_ne_zero : free.X (i := 0) (j := -2) rfl ≠ 0 := by
  intro h
  have h0 : free.X (i := 0) (j := -2) rfl (Finsupp.single ⟨(0, false), deg_zero_false⟩ 1) = 0 := by
    rw [h]
    rfl
  have h1 : (0 : {b : ℕ × Bool // deg b = -2} →₀ ℤ) =
      Finsupp.single ⟨(0, true), deg_zero_true⟩ 1 := h0.symm.trans free_X_one
  have h2 := congrArg
    (fun f : {b : ℕ × Bool // deg b = -2} →₀ ℤ => f ⟨(0, true), deg_zero_true⟩) h1
  simp at h2

/-- On `A`, the operator `c` is injective: `A` is free over `ℤ[c]`. -/
theorem injective_free_c {i j : ℤ} (h : i + 2 = j) : Function.Injective (free.c h) := by
  change Function.Injective (Finsupp.mapDomain _)
  refine Finsupp.mapDomain_injective fun b b' hbb => ?_
  have h1 := congrArg Subtype.val hbb
  simp only [Prod.mk.injEq, add_left_inj] at h1
  exact Subtype.ext (Prod.ext h1.1 h1.2)

/-- Some graded `A`-module has an element on which `c c` does not vanish. -/
theorem exists_c_c_ne_zero :
    ∃ (M : GradedFrobeniusModule.{0}) (i j k : ℤ) (hj : i + 2 = j) (hk : j + 2 = k)
      (m : M.component i), M.c hk (M.c hj m) ≠ 0 := by
  refine ⟨free, 0, 2, 4, rfl, rfl, Finsupp.single ⟨(0, false), deg_zero_false⟩ 1, fun h => ?_⟩
  have h1 : free.c (i := 0) (j := 2) rfl (Finsupp.single ⟨(0, false), deg_zero_false⟩ 1) = 0 :=
    injective_free_c (i := 2) (j := 4) rfl (h.trans (map_zero (free.c (i := 2) (j := 4) rfl)).symm)
  have h2 : (Finsupp.single ⟨(0, false), deg_zero_false⟩ 1 : free.component 0) = 0 :=
    injective_free_c (i := 0) (j := 2) rfl (h1.trans (map_zero (free.c (i := 0) (j := 2) rfl)).symm)
  have h3 := congrArg
    (fun f : {b : ℕ × Bool // deg b = 0} →₀ ℤ => f ⟨(0, false), deg_zero_false⟩) h2
  simp at h3

end Free

/-! ### Further examples -/

section Examples

/-- The Laurent polynomials in `c`, one copy of `ℤ` in every degree, with `c` the identity of
`ℤ` and `X` acting by zero. -/
def laurent : GradedFrobeniusModule.{0} where
  component _ := ℤ
  X _ := 0
  c _ := AddMonoidHom.id ℤ
  X_comp_c _ _ := rfl
  X_comp_X _ _ := rfl

/-- On the Laurent polynomials in `c`, the operator `c` is bijective. -/
theorem bijective_laurent_c {i j : ℤ} (h : i + 2 = j) : Function.Bijective (laurent.c h) :=
  Function.bijective_id

/-- The graded `A`-module `M{n}` with the grading shifted: its component of degree `i` is the
component of `M` of degree `i + n`. -/
def shift (M : GradedFrobeniusModule.{0}) (n : ℤ) : GradedFrobeniusModule.{0} where
  component i := M.component (i + n)
  X {i j} h := M.X (show j + n + 2 = i + n by rw [← h]; ring)
  c {i j} h := M.c (show i + n + 2 = j + n by rw [← h]; ring)
  X_comp_c _ _ := M.X_comp_c _ _
  X_comp_X _ _ := M.X_comp_X _ _

/-- The shift `A{2}` has the unit of `A` in degree `-2`, and `X` does not vanish on it. -/
theorem shift_free_X_ne_zero : (shift free 2).X (i := -2) (j := -4) rfl ≠ 0 :=
  free_X_ne_zero

end Examples

end Khovanov.GradedFrobeniusModule.Sanity
