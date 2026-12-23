import Canon.Lemmas.CategoryTheory.Enriched.DGHomotopy
import Mathlib.Algebra.DualNumber

/-!
# The differential graded category of the dual numbers

For a commutative ring `k` and `c : k`, the dual numbers `k[ε]`, graded with `ε` in degree `1` and
with the differential `d (a + b ε) = c b`, form a commutative differential graded algebra, viewed
here as a differential graded category with one object. Its category `Z⁰` has the endomorphism
ring `k`, and its category `H⁰` has the endomorphism ring `k / (c)`.
-/

universe u

open CategoryTheory

namespace CategoryTheory

namespace EnrichedDGCategory

/-- The single object of the differential graded category of the dual numbers `k[ε]` with
`d ε = c`. -/
inductive DualNumberObj {k : Type u} (c : k) : Type
  | pt : DualNumberObj c

variable (k : Type u) [CommRing k]

/-- The part of degree `n` of the dual numbers `k[ε]`, where `ε` has degree `1`: the multiples of
`1` for `n = 0`, the multiples of `ε` for `n = 1`, and zero otherwise. -/
def dualNumberDeg (n : ℤ) : Submodule k (DualNumber k) where
  carrier := {x | (n ≠ 0 → x.fst = 0) ∧ (n ≠ 1 → x.snd = 0)}
  add_mem' := by
    rintro x y ⟨h₁, h₂⟩ ⟨h₃, h₄⟩
    exact ⟨fun h ↦ by simp [h₁ h, h₃ h], fun h ↦ by simp [h₂ h, h₄ h]⟩
  zero_mem' := ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  smul_mem' := by
    rintro a x ⟨h₁, h₂⟩
    exact ⟨fun h ↦ by simp [h₁ h], fun h ↦ by simp [h₂ h]⟩

variable {k}

/-- Membership in the part of degree `n` of the dual numbers. -/
theorem mem_dualNumberDeg {n : ℤ} {x : DualNumber k} :
    x ∈ dualNumberDeg k n ↔ (n ≠ 0 → x.fst = 0) ∧ (n ≠ 1 → x.snd = 0) :=
  Iff.rfl

/-- The product of elements of degrees `p` and `q` has degree `p + q`. -/
theorem mul_mem_dualNumberDeg {p q n : ℤ} (h : p + q = n) {x y : DualNumber k}
    (hx : x ∈ dualNumberDeg k p) (hy : y ∈ dualNumberDeg k q) : x * y ∈ dualNumberDeg k n := by
  rw [mem_dualNumberDeg] at hx hy ⊢
  refine ⟨fun hn ↦ ?_, fun hn ↦ ?_⟩
  · rw [TrivSqZeroExt.fst_mul]
    by_cases hp : p = 0
    · rw [hy.1 (by omega), mul_zero]
    · rw [hx.1 hp, zero_mul]
  · rw [TrivSqZeroExt.snd_mul]
    have h₁ : x.fst • y.snd = 0 := by
      by_cases hq : q = 1
      · rw [hx.1 (by omega), zero_smul]
      · rw [hy.2 hq, smul_zero]
    have h₂ : MulOpposite.op y.fst • x.snd = 0 := by
      by_cases hp : p = 1
      · rw [hy.1 (by omega), MulOpposite.op_zero, zero_smul]
      · rw [hx.2 hp, smul_zero]
    rw [h₁, h₂, add_zero]

variable (k) in
/-- The differential `a + b ε ↦ c b` of the dual numbers, for which `d ε = c`. -/
def dualNumberD (c : k) : DualNumber k →ₗ[k] DualNumber k :=
  c • (Algebra.linearMap k (DualNumber k) ∘ₗ TrivSqZeroExt.sndHom k k)

/-- The scalar part of `d x` is `c` times the `ε`-part of `x`. -/
@[simp]
theorem fst_dualNumberD (c : k) (x : DualNumber k) : (dualNumberD k c x).fst = c * x.snd := by
  simp [dualNumberD, TrivSqZeroExt.algebraMap_eq_inl]

/-- The `ε`-part of `d x` vanishes. -/
@[simp]
theorem snd_dualNumberD (c : k) (x : DualNumber k) : (dualNumberD k c x).snd = 0 := by
  simp [dualNumberD, TrivSqZeroExt.algebraMap_eq_inl]

/-- The differential lowers the degree by one. -/
theorem dualNumberD_mem (c : k) {i j : ℤ} (h : j + 1 = i) {x : DualNumber k}
    (hx : x ∈ dualNumberDeg k i) : dualNumberD k c x ∈ dualNumberDeg k j := by
  rw [mem_dualNumberDeg] at hx ⊢
  exact ⟨fun hj ↦ by rw [fst_dualNumberD, hx.2 (by omega), mul_zero], fun _ ↦ snd_dualNumberD c x⟩

/-- The differential from degree `i` to degree `j`, which is zero unless `j + 1 = i`. -/
def dualNumberDif (c : k) (i j : ℤ) : dualNumberDeg k i →ₗ[k] dualNumberDeg k j :=
  (if j + 1 = i then dualNumberD k c else 0).restrict (q := dualNumberDeg k j) fun x hx ↦ by
    split_ifs with h
    · exact dualNumberD_mem c h hx
    · exact zero_mem _

/-- Between consecutive degrees, `dualNumberDif` is the differential. -/
theorem dualNumberDif_apply (c : k) {i j : ℤ} (h : j + 1 = i) (x : dualNumberDeg k i) :
    (dualNumberDif c i j x : DualNumber k) = dualNumberD k c x := by
  simp [dualNumberDif, h]

/-- Between degrees that are not consecutive, `dualNumberDif` is zero. -/
theorem dualNumberDif_eq_zero (c : k) {i j : ℤ} (h : ¬ j + 1 = i) : dualNumberDif c i j = 0 := by
  refine LinearMap.ext fun x ↦ Subtype.ext ?_
  simp [dualNumberDif, h]

/-- The dual numbers `k[ε]` as a chain complex, with `ε` in degree `1` and `d ε = c`. -/
noncomputable def dualNumberComplex (c : k) : ChainComplex (ModuleCat.{u} k) ℤ where
  X n := ModuleCat.of k (dualNumberDeg k n)
  d i j := ModuleCat.ofHom (dualNumberDif c i j)
  shape i j h := by rw [dualNumberDif_eq_zero c h]; rfl
  d_comp_d' i j l hij hjl := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ Subtype.ext ?_)
    refine TrivSqZeroExt.ext ?_ ?_
    · simp [dualNumberDif_apply c hjl, dualNumberDif_apply c hij]
    · simp [dualNumberDif_apply c hjl]

/-- The multiplication of the dual numbers on the parts of degrees `p` and `q`. -/
def dualNumberComp {p q n : ℤ} (h : p + q = n) :
    dualNumberDeg k p →ₗ[k] dualNumberDeg k q →ₗ[k] dualNumberDeg k n :=
  LinearMap.mk₂ k (fun g f ↦ ⟨(g : DualNumber k) * f, mul_mem_dualNumberDeg h g.2 f.2⟩)
    (fun _ _ _ ↦ Subtype.ext (add_mul _ _ _)) (fun _ _ _ ↦ Subtype.ext (smul_mul_assoc _ _ _))
    (fun _ _ _ ↦ Subtype.ext (mul_add _ _ _)) (fun _ _ _ ↦ Subtype.ext (mul_smul_comm _ _ _))

/-- An element of the dual numbers of degree other than `0` and `1` is zero. -/
theorem eq_zero_of_mem_dualNumberDeg {p : ℤ} (h₀ : p ≠ 0) (h₁ : p ≠ 1) {x : DualNumber k}
    (hx : x ∈ dualNumberDeg k p) : x = 0 :=
  TrivSqZeroExt.ext (hx.1 h₀) (hx.2 h₁)

/-- The graded Leibniz rule `d (x y) = (d x) y + (-1) ^ p x (d y)` for `x` of degree `p`. -/
theorem dualNumberD_mul (c : k) {p : ℤ} {x : DualNumber k} (hx : x ∈ dualNumberDeg k p)
    (y : DualNumber k) :
    dualNumberD k c (x * y) =
      dualNumberD k c x * y + ((p.negOnePow : ℤ) : k) • (x * dualNumberD k c y) := by
  by_cases h₀ : p = 0
  · subst h₀
    have hs : x.snd = 0 := hx.2 (by norm_num)
    refine TrivSqZeroExt.ext ?_ ?_
    · simp [hs]
      ring
    · simp [hs]
  by_cases h₁ : p = 1
  · subst h₁
    have hf : x.fst = 0 := hx.1 (by norm_num)
    refine TrivSqZeroExt.ext ?_ ?_
    · simp [hf]
      ring
    · simp [hf]
      ring
  · rw [eq_zero_of_mem_dualNumberDeg h₀ h₁ hx]
    simp

/-- The Leibniz rule for the graded pieces of the dual numbers. -/
theorem dualNumberDif_comp (c : k) {p q n p' q' n' : ℤ} (h : p + q = n) (hp : p' + 1 = p)
    (hq : q' + 1 = q) (hn : n' + 1 = n) (g : dualNumberDeg k p) (f : dualNumberDeg k q) :
    dualNumberDif c n n' (dualNumberComp h g f) =
      dualNumberComp (by omega) (dualNumberDif c p p' g) f +
        p.negOnePow • dualNumberComp (by omega) g (dualNumberDif c q q' f) := by
  refine Subtype.ext ?_
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul k]
  exact ((dualNumberDif_apply c hn _).trans (dualNumberD_mul c g.2 f)).trans (congrArg₂ (· + ·)
    (congrArg (· * (f : DualNumber k)) (dualNumberDif_apply c hp g).symm)
    (congrArg (fun z ↦ ((p.negOnePow : ℤ) : k) • ((g : DualNumber k) * z))
      (dualNumberDif_apply c hq f).symm))

/-- The dual numbers `k[ε]`, with `ε` of degree `1` and `d ε = c`, as a differential graded
category with one object: composition is the product and the identity is `1`. -/
noncomputable instance dualNumberDG (c : k) : EnrichedDGCategory.{u} k (DualNumberObj c) where
  hom _ _ := dualNumberComplex c
  comp _ _ _ h := dualNumberComp h
  id _ := ⟨1, fun h ↦ absurd rfl h, fun _ ↦ rfl⟩
  leibniz _ _ _ _ _ _ h hp hq hn g f := dualNumberDif_comp c h hp hq hn g f
  id_comp _ _ := Subtype.ext (one_mul _)
  comp_id _ _ := Subtype.ext (mul_one _)
  assoc _ _ _ _ _ _ _ _ _ _ _ _ _ := Subtype.ext (mul_assoc _ _ _)

/-- Scalars are closed. -/
theorem dualNumberD_inl (c a : k) : dualNumberD k c (TrivSqZeroExt.inl a) = 0 :=
  TrivSqZeroExt.ext (by simp) (by simp)

/-- The differential of `z ε` is `c z`. -/
theorem dualNumberD_inr (c z : k) :
    dualNumberD k c (TrivSqZeroExt.inr z) = TrivSqZeroExt.inl (c * z) :=
  TrivSqZeroExt.ext (fst_dualNumberD c _) (snd_dualNumberD c _)

/-- The object of `Z⁰` of the differential graded category of the dual numbers. -/
abbrev dualNumberPt (c : k) : ZeroCycles k (DualNumberObj c) :=
  EnrichedDGCategory.ZeroCycles.mk .pt

/-- The endomorphism of `Z⁰` of the dual numbers given by the scalar `a`: scalars have degree `0`
and are closed. -/
def dualNumberZ (c a : k) : dualNumberPt c ⟶ dualNumberPt c :=
  ⟨⟨TrivSqZeroExt.inl a, fun h ↦ absurd rfl h, fun _ ↦ TrivSqZeroExt.snd_inl _ _⟩,
    LinearMap.mem_ker.2 (Subtype.ext ((dualNumberDif_apply c (by norm_num) _).trans
      (dualNumberD_inl c a)))⟩

/-- The dual number underlying `dualNumberZ c a` is the scalar `a`. -/
theorem dualNumberZ_val (c a : k) :
    ((Subtype.val (dualNumberZ c a) : dualNumberDeg k 0) : DualNumber k) = TrivSqZeroExt.inl a :=
  rfl

/-- Every endomorphism of `Z⁰` of the dual numbers is a scalar. -/
theorem exists_eq_dualNumberZ (c : k) (f : dualNumberPt c ⟶ dualNumberPt c) :
    ∃ a, f = dualNumberZ c a := by
  refine ⟨((Subtype.val f : dualNumberDeg k 0) : DualNumber k).fst, Subtype.ext (Subtype.ext ?_)⟩
  exact TrivSqZeroExt.ext rfl ((Subtype.val f : dualNumberDeg k 0).2.2 (by norm_num))

/-- Distinct scalars give distinct endomorphisms of `Z⁰` of the dual numbers. -/
theorem dualNumberZ_injective (c : k) : Function.Injective (dualNumberZ c) := fun a b h ↦ by
  have h' := congrArg (fun f : dualNumberPt c ⟶ dualNumberPt c ↦
    ((Subtype.val f : dualNumberDeg k 0) : DualNumber k).fst) h
  exact h'

/-- Composition in `Z⁰` of the dual numbers is the product of scalars. -/
theorem dualNumberZ_comp (c a b : k) :
    dualNumberZ c a ≫ dualNumberZ c b = dualNumberZ c (b * a) :=
  Subtype.ext (Subtype.ext (TrivSqZeroExt.inl_mul_inl k b a))

/-- The identity of `Z⁰` of the dual numbers is the scalar `1`. -/
theorem dualNumberZ_one (c : k) : dualNumberZ c 1 = 𝟙 (dualNumberPt c) :=
  rfl

/-- Two scalars are identified in `H⁰` of the dual numbers exactly when they differ by a multiple
of `c = d ε`; so `H⁰` has the endomorphism ring `k / (c)`. -/
theorem homotopyRel_dualNumberZ_iff (c a b : k) :
    homotopyRel k (DualNumberObj c) (dualNumberZ c a) (dualNumberZ c b) ↔ ∃ z, c * z = a - b := by
  constructor
  · rintro ⟨(z : dualNumberDeg k 1), hz⟩
    refine ⟨(z : DualNumber k).snd, ?_⟩
    have h := congrArg (fun x : dualNumberDeg k 0 ↦ (x : DualNumber k).fst) hz
    exact ((fst_dualNumberD c _).symm.trans
      (congrArg TrivSqZeroExt.fst (dualNumberDif_apply c (by norm_num) z)).symm).trans h
  · rintro ⟨z, hz⟩
    refine ⟨(⟨TrivSqZeroExt.inr z, fun _ ↦ rfl, fun h ↦ absurd rfl h⟩ : dualNumberDeg k 1),
      Subtype.ext ?_⟩
    refine (dualNumberDif_apply c (by norm_num) _).trans ((dualNumberD_inr c z).trans ?_)
    rw [hz]
    exact TrivSqZeroExt.inl_sub k a b

/-- The class of the scalar `a` in `H⁰` of the dual numbers is invertible exactly when `a` is
invertible modulo `c`. -/
theorem isIso_map_dualNumberZ_iff (c a : k) :
    IsIso ((Quotient.functor (homotopyRel k (DualNumberObj c))).map (dualNumberZ c a)) ↔
      ∃ b z, a * b = 1 + c * z := by
  rw [isIso_homotopyCategory_map_iff]
  constructor
  · rintro ⟨g, h, -⟩
    obtain ⟨b, rfl⟩ := exists_eq_dualNumberZ c g
    rw [dualNumberZ_comp, ← dualNumberZ_one, homotopyRel_dualNumberZ_iff] at h
    obtain ⟨z, hz⟩ := h
    exact ⟨b, z, by rw [hz]; ring⟩
  · rintro ⟨b, z, h⟩
    refine ⟨dualNumberZ c b, ?_, ?_⟩
    · rw [dualNumberZ_comp, ← dualNumberZ_one, homotopyRel_dualNumberZ_iff]
      exact ⟨z, by rw [mul_comm b a, h]; ring⟩
    · rw [dualNumberZ_comp, ← dualNumberZ_one, homotopyRel_dualNumberZ_iff]
      exact ⟨z, by rw [h]; ring⟩

/-- The scalar `a` is an isomorphism of `Z⁰` of the dual numbers exactly when `a` is a unit. -/
theorem isIso_dualNumberZ_iff (c a : k) : IsIso (dualNumberZ c a) ↔ IsUnit a := by
  constructor
  · rintro ⟨g, h, -⟩
    obtain ⟨b, rfl⟩ := exists_eq_dualNumberZ c g
    rw [dualNumberZ_comp, ← dualNumberZ_one] at h
    exact IsUnit.of_mul_eq_one _ ((mul_comm a b).trans (dualNumberZ_injective c h))
  · intro h
    obtain ⟨b, hb⟩ := h.exists_right_inv
    refine ⟨dualNumberZ c b, ?_, ?_⟩
    · rw [dualNumberZ_comp, mul_comm, hb, dualNumberZ_one]
    · rw [dualNumberZ_comp, hb, dualNumberZ_one]

end EnrichedDGCategory

end CategoryTheory
