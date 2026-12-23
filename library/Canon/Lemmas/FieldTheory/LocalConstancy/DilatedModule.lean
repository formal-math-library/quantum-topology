/-
Prefactorization algebras on Euclidean space made of a module that is moved by dilations.
-/
import Canon.FieldTheory.TranslationAction
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# A module moved by dilations

Functions on a set `κ` form an algebra, over which the functions on a set `ι` with a map to `κ` are
a module. With a differential on the module, both together form a prefactorization algebra on
Euclidean space in which elements of the module have product zero. Extension maps either keep the
module or forget it; for instance they forget it unless the two open subsets are equal.

## Main definitions

* `DilatedModule.algebra`: the prefactorization algebra.
* `DilatedModule.dilation`: the map of a dilation, given by a linear map of the module.
* `DilatedModule.derivation`: the derivation given by a linear map of the module.
* `DilatedModule.coordinates`: the coordinates, which make the values convenient vector spaces.
-/

open CategoryTheory TopologicalSpace Set Filter
open scoped Topology ContDiff

noncomputable section

/-- A complex of functions on `ι`, a module over the functions on `κ`, with the numbers by which
dilations and extensions multiply it: one where they keep the module and zero where they forget it.
-/
structure DilatedModule (n : ℕ) (κ ι : Type) where
  /-- The point of `κ` at which the algebra acts on a coordinate. -/
  base : ι → κ
  /-- The differential of the module. -/
  δ : (ι → ℝ) →ₗ[ℝ] ι → ℝ
  δ_δ (m : ι → ℝ) : δ (δ m) = 0
  δ_smul (a : κ → ℝ) (m : ι → ℝ) : δ (fun i => a (base i) * m i) = fun i => a (base i) * δ m i
  /-- The number by which the dilation by `t` from one open subset to another multiplies. -/
  keep : ℝ → Opens (EuclideanSpace ℝ (Fin n)) → Opens (EuclideanSpace ℝ (Fin n)) → ℝ
  keep_mul_keep {s t : ℝ} {U V W : Opens (EuclideanSpace ℝ (Fin n))} (hs : 0 < s) (ht : 0 < t)
    (h : ∀ y ∈ U, s • y ∈ V) (h' : ∀ y ∈ V, t • y ∈ W) :
    keep s U V * keep t V W = keep (t * s) U W

namespace DilatedModule

variable {n : ℕ} {κ ι : Type} (M : DilatedModule n κ ι)
  {U V W : Opens (EuclideanSpace ℝ (Fin n))}

/-- Extension maps compose. -/
theorem keep_one_mul (h : U ≤ V) (h' : V ≤ W) : M.keep 1 U V * M.keep 1 V W = M.keep 1 U W := by
  simpa using M.keep_mul_keep one_pos one_pos (fun y hy => by simpa using h hy)
    (fun y hy => by simpa using h' hy)

/-- An extension before a dilation. -/
theorem keep_one_mul_keep {t : ℝ} (ht : 0 < t) (h : U ≤ V) (h' : ∀ y ∈ V, t • y ∈ W) :
    M.keep 1 U V * M.keep t V W = M.keep t U W := by
  simpa using M.keep_mul_keep one_pos ht (fun y hy => by simpa using h hy) h'

/-- An extension after a dilation. -/
theorem keep_mul_keep_one {t : ℝ} (ht : 0 < t) (h : ∀ y ∈ U, t • y ∈ V) (h' : V ≤ W) :
    M.keep t U V * M.keep 1 V W = M.keep t U W := by
  simpa using M.keep_mul_keep ht one_pos h (fun y hy => by simpa using h' hy)

/-- The elements of degree `p` on an open subset. -/
def values (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ) :
    Submodule ℝ ((κ → ℝ) × (ι → ℝ)) where
  carrier := {a | (p ≠ 0 → a.1 = 0) ∧ M.keep 1 U U • a.2 = a.2}
  zero_mem' := by simp
  add_mem' {a b} ha hb := ⟨fun h => by simp [ha.1 h, hb.1 h], by
    rw [Prod.snd_add, smul_add, ha.2, hb.2]⟩
  smul_mem' c a ha := ⟨fun h => by simp [ha.1 h], by rw [Prod.smul_snd, smul_comm, ha.2]⟩

/-- Linear maps of the module that keep or forget it give maps of the values. -/
def map (c : ℝ) (T : (ι → ℝ) →ₗ[ℝ] ι → ℝ) (hc : c * M.keep 1 V V = c) (p : ℤ) :
    M.values U p →ₗ[ℝ] M.values V p :=
  ((LinearMap.id.prodMap (c • T)).comp (M.values U p).subtype).codRestrict _ fun a =>
    ⟨a.2.1, by simp [smul_smul, mul_comm _ c, hc]⟩

/-- The differential, on elements of any degree. -/
def differential : (κ → ℝ) × (ι → ℝ) →ₗ[ℝ] (κ → ℝ) × (ι → ℝ) := (0 : _ →ₗ[ℝ] _).prodMap M.δ

/-- The differential raises the degree by one. -/
theorem differential_mem {p q : ℤ} {a : (κ → ℝ) × (ι → ℝ)} (ha : a ∈ M.values U p) :
    M.differential a ∈ M.values U q :=
  ⟨fun _ => rfl, by
    change M.keep 1 U U • M.δ a.2 = M.δ a.2
    rw [← map_smul, ha.2]⟩

/-- The complex of an open subset. -/
def complex (U : Opens (EuclideanSpace ℝ (Fin n))) : CochainComplex (ModuleCat.{0} ℝ) ℤ :=
  CochainComplex.of (fun p => ModuleCat.of ℝ (M.values U p))
    (fun _ => ModuleCat.ofHom (M.differential.restrict fun _ ha => M.differential_mem ha))
    (fun _ => ModuleCat.hom_ext (LinearMap.ext fun a => Subtype.ext
      (Prod.ext rfl (M.δ_δ a.1.2))))

/-- The differential of the complex is the restriction of `differential`. -/
theorem complex_d (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ) (a : M.values U p) :
    Subtype.val (show M.values U (p + 1) from (M.complex U).d p (p + 1) a) =
      M.differential a.1 := by
  simp [complex, CochainComplex.of_d]
  rfl

/-- Linear maps of the module that commute with the differential give maps of complexes. -/
def hom (c : ℝ) (T : (ι → ℝ) →ₗ[ℝ] ι → ℝ) (hT : ∀ m, T (M.δ m) = M.δ (T m))
    (hc : c * M.keep 1 V V = c) : M.complex U ⟶ M.complex V where
  f p := ModuleCat.ofHom (M.map c T hc p)
  comm' p q hpq := by
    obtain rfl : p + 1 = q := hpq
    refine ModuleCat.hom_ext (LinearMap.ext fun a => Subtype.ext ((M.complex_d V p _).trans ?_))
    refine Eq.trans ?_ (congrArg (LinearMap.id.prodMap (c • T)) (M.complex_d U p a).symm)
    refine Prod.ext rfl ?_
    change M.δ (c • T (a : M.values U p).1.2) = c • T (M.δ (a : M.values U p).1.2)
    rw [map_smul, hT]

/-- The product. -/
def times (U V W : Opens (EuclideanSpace ℝ (Fin n))) : (κ → ℝ) × (ι → ℝ) →ₗ[ℝ]
    (κ → ℝ) × (ι → ℝ) →ₗ[ℝ] (κ → ℝ) × (ι → ℝ) :=
  LinearMap.mk₂ ℝ (fun a b => (a.1 * b.1, fun i =>
      M.keep 1 U W * (b.1 (M.base i) * a.2 i) + M.keep 1 V W * (a.1 (M.base i) * b.2 i)))
    (fun _ _ _ => Prod.ext (add_mul _ _ _) (funext fun i => by simp; ring))
    (fun _ _ _ => Prod.ext (smul_mul_assoc _ _ _) (funext fun i => by simp; ring))
    (fun _ _ _ => Prod.ext (mul_add _ _ _) (funext fun i => by simp; ring))
    (fun _ _ _ => Prod.ext (mul_smul_comm _ _ _) (funext fun i => by simp; ring))

/-- The product in coordinates. -/
theorem times_apply (a b : (κ → ℝ) × (ι → ℝ)) : M.times U V W a b = (a.1 * b.1, fun i =>
    M.keep 1 U W * (b.1 (M.base i) * a.2 i) + M.keep 1 V W * (a.1 (M.base i) * b.2 i)) := rfl

/-- The degrees of two elements add up under the product. -/
theorem times_mem (hU : U ≤ W) (hV : V ≤ W) {p q r : ℤ} (hr : p + q = r)
    {a b : (κ → ℝ) × (ι → ℝ)} (ha : a ∈ M.values U p) (hb : b ∈ M.values V q) :
    M.times U V W a b ∈ M.values W r := by
  refine ⟨fun h => ?_, funext fun i => ?_⟩
  · by_cases hp : p = 0
    · simp [times_apply, hb.1 (by omega)]
    · simp [times_apply, ha.1 hp]
  · simp only [times_apply, Pi.smul_apply, smul_eq_mul]
    rw [← M.keep_one_mul hU le_rfl, ← M.keep_one_mul hV le_rfl]
    have h : M.keep 1 W W * M.keep 1 W W = M.keep 1 W W := M.keep_one_mul le_rfl le_rfl
    linear_combination (M.keep 1 U W * (b.1 (M.base i) * a.2 i) +
      M.keep 1 V W * (a.1 (M.base i) * b.2 i)) * h

/-- The product of two open subsets inside a third. -/
def product (hU : U ≤ W) (hV : V ≤ W) {p q r : ℤ} (hr : p + q = r) :
    M.values U p →ₗ[ℝ] M.values V q →ₗ[ℝ] M.values W r :=
  LinearMap.mk₂ ℝ (fun a b => ⟨M.times U V W a.1 b.1, M.times_mem hU hV hr a.2 b.2⟩)
    (fun _ _ _ => by ext : 1; simp) (fun _ _ _ => by ext : 1; simp)
    (fun _ _ _ => by ext : 1; simp) (fun _ _ _ => by ext : 1; simp)

/-- The differential satisfies the graded Leibniz rule for the product. -/
theorem differential_times {p : ℤ} {a b : (κ → ℝ) × (ι → ℝ)} (ha : a ∈ M.values U p) :
    M.differential (M.times U V W a b) = M.times U V W (M.differential a) b +
      p.negOnePow • M.times U V W a (M.differential b) := by
  have key : M.differential (M.times U V W a b) =
      M.times U V W (M.differential a) b + M.times U V W a (M.differential b) := by
    refine Prod.ext (by simp [times_apply, differential]) ?_
    have e : (M.times U V W a b).2 =
        M.keep 1 U W • (fun i => b.1 (M.base i) * a.2 i) +
          M.keep 1 V W • fun i => a.1 (M.base i) * b.2 i := rfl
    change M.δ (M.times U V W a b).2 = _
    rw [e, map_add, map_smul, map_smul, M.δ_smul, M.δ_smul]
    ext i
    simp [times_apply, differential]
  by_cases hp : p = 0
  · rw [key, hp, Int.negOnePow_zero, one_smul]
  · have h : M.times U V W a (M.differential b) = 0 := by
      ext i <;> simp [times_apply, differential, ha.1 hp]
    rw [key, h, smul_zero]

/-- The product is commutative up to the sign of the degrees. -/
theorem times_comm {p q : ℤ} {a b : (κ → ℝ) × (ι → ℝ)} (ha : a ∈ M.values U p)
    (hb : b ∈ M.values V q) : M.times U V W a b = (p * q).negOnePow • M.times V U W b a := by
  have key : M.times U V W a b = M.times V U W b a :=
    Prod.ext (mul_comm _ _) (funext fun i => add_comm _ _)
  by_cases hp : p = 0
  · rw [hp, zero_mul, Int.negOnePow_zero, one_smul, key]
  · by_cases hq : q = 0
    · rw [hq, mul_zero, Int.negOnePow_zero, one_smul, key]
    · have h : M.times V U W b a = 0 := by
        ext i <;> simp [times_apply, ha.1 hp, hb.1 hq]
      rw [key, h, smul_zero]

/-- The prefactorization algebra of the module. -/
def algebra : PrefactorizationAlgebra.{0} ℝ (EuclideanSpace ℝ (Fin n)) where
  obj := M.complex
  extend {U V} h := M.hom (M.keep 1 U V) LinearMap.id (fun _ => rfl) (M.keep_one_mul h le_rfl)
  extend_refl U := HomologicalComplex.hom_ext _ _ fun p => ModuleCat.hom_ext
    (LinearMap.ext fun a => Subtype.ext (Prod.ext rfl (a : M.values U p).2.2))
  extend_trans {U V W} h h' := HomologicalComplex.hom_ext _ _ fun p => ModuleCat.hom_ext
    (LinearMap.ext fun a => Subtype.ext (Prod.ext rfl (by
      change M.keep 1 V W • M.keep 1 U V • (a : M.values U p).1.2 =
        M.keep 1 U W • (a : M.values U p).1.2
      rw [smul_smul, mul_comm, M.keep_one_mul h h'])))
  mul hU hV _ _ _ _ hr := M.product hU hV hr
  one := ⟨(1, 0), fun h => absurd rfl h, smul_zero _⟩
  d_mul {U V W} _ _ _ p q r hr a b := by
    refine Subtype.ext ((M.complex_d W r _).trans ((M.differential_times a.2).trans ?_))
    rw [← M.complex_d U p a, ← M.complex_d V q b]
    rfl
  extend_mul {U V W W'} hU hV _ hW p q r _ a b := Subtype.ext (Prod.ext rfl (funext fun i => by
    change M.keep 1 W W' * (M.keep 1 U W * (b.1.1 (M.base i) * a.1.2 i) +
      M.keep 1 V W * (a.1.1 (M.base i) * b.1.2 i)) =
        M.keep 1 U W' * (b.1.1 (M.base i) * a.1.2 i) + M.keep 1 V W' * (a.1.1 (M.base i) * b.1.2 i)
    rw [← M.keep_one_mul hU hW, ← M.keep_one_mul hV hW]
    ring))
  mul_extend {U U' V V' W} hU hV hU' hV' _ p q r _ a b :=
    Subtype.ext (Prod.ext rfl (funext fun i => by
      change M.keep 1 U' W * (b.1.1 (M.base i) * (M.keep 1 U U' * a.1.2 i)) +
        M.keep 1 V' W * (a.1.1 (M.base i) * (M.keep 1 V V' * b.1.2 i)) =
          M.keep 1 U W * (b.1.1 (M.base i) * a.1.2 i) + M.keep 1 V W * (a.1.1 (M.base i) * b.1.2 i)
      rw [← M.keep_one_mul hU hU', ← M.keep_one_mul hV hV']
      ring))
  mul_comm _ _ _ _ _ _ _ a b := Subtype.ext (M.times_comm a.2 b.2)
  mul_assoc {U V W S S' T} hU hV _ hV' hW _ hS hWT _ hUT hS' _ p q r pq qr t _ _ _ a b c :=
    Subtype.ext (Prod.ext (mul_assoc _ _ _) (funext fun i => by
      change M.keep 1 S T * (c.1.1 (M.base i) * (M.keep 1 U S * (b.1.1 (M.base i) * a.1.2 i) +
          M.keep 1 V S * (a.1.1 (M.base i) * b.1.2 i))) +
        M.keep 1 W T * (a.1.1 (M.base i) * b.1.1 (M.base i) * c.1.2 i) =
        M.keep 1 U T * (b.1.1 (M.base i) * c.1.1 (M.base i) * a.1.2 i) +
        M.keep 1 S' T * (a.1.1 (M.base i) * (M.keep 1 V S' * (c.1.1 (M.base i) * b.1.2 i) +
          M.keep 1 W S' * (b.1.1 (M.base i) * c.1.2 i)))
      have e := (M.keep_one_mul hV hS).trans (M.keep_one_mul hV' hS').symm
      rw [← M.keep_one_mul hU hS, ← M.keep_one_mul hW hS']
      linear_combination (a.1.1 (M.base i) * c.1.1 (M.base i) * b.1.2 i) * e))
  one_mul {U W} _ p a := Subtype.ext (Prod.ext (one_mul _) (funext fun i => by
    change M.keep 1 ⊥ W * (a.1.1 (M.base i) * 0) + M.keep 1 U W * (1 * a.1.2 i) =
      M.keep 1 U W * a.1.2 i
    ring))

/-- The coordinates of the elements of degree `p` on an open subset. -/
def coordinates (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ) :
    Set ((M.algebra.obj U).X p → ℝ) :=
  range (fun (k : κ) (a : M.values U p) => a.1.1 k) ∪
    range fun (i : ι) (a : M.values U p) => a.1.2 i

/-- Bounded sets are those with bounded coordinates. -/
theorem isScalarlyBounded_iff {p : ℤ} {A : Set (M.values U p)} :
    IsScalarlyBounded (fun φ : M.coordinates U p => φ.1) A ↔
      (∀ k, ∃ C, ∀ a ∈ A, |a.1.1 k| ≤ C) ∧ ∀ i, ∃ C, ∀ a ∈ A, |a.1.2 i| ≤ C := by
  refine ⟨fun h => ⟨fun k => h ⟨_, Or.inl ⟨k, rfl⟩⟩, fun i => h ⟨_, Or.inr ⟨i, rfl⟩⟩⟩, ?_⟩
  rintro ⟨h, h'⟩ ⟨_, ⟨k, rfl⟩ | ⟨i, rfl⟩⟩
  exacts [h k, h' i]

/-- The values are convenient vector spaces. -/
theorem isConvenientOn_coordinates (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ) :
    IsConvenientOn (fun φ : M.coordinates U p => φ.1) (univ : Set (M.values U p)) where
  zero_mem := trivial
  add_mem _ _ _ _ := trivial
  smul_mem _ _ _ := trivial
  map_add := by rintro ⟨_, ⟨k, rfl⟩ | ⟨i, rfl⟩⟩ a - b - <;> rfl
  map_smul := by rintro ⟨_, ⟨k, rfl⟩ | ⟨i, rfl⟩⟩ c a - <;> rfl
  eq_zero a _ h := Subtype.ext (Prod.ext (funext fun k => h ⟨_, Or.inl ⟨k, rfl⟩⟩)
    (funext fun i => h ⟨_, Or.inr ⟨i, rfl⟩⟩))
  exists_tendsto x t B _ _ hB ht hx := by
    have hlim (φ : M.coordinates U p) : ∃ l, Tendsto (fun j => φ.1 (x j)) atTop (𝓝 l) := by
      obtain ⟨C, hC⟩ := hB φ
      refine cauchySeq_tendsto_of_complete (cauchySeq_iff_tendsto_dist_atTop_0.2 ?_)
      refine squeeze_zero (g := fun p => |t p.1 p.2| * C) (fun _ => dist_nonneg) (fun q => ?_)
        (by simpa using ht.abs.mul_const C)
      obtain ⟨b, hb, e⟩ := hx q.1 q.2
      have e' : φ.1 (x q.1) - φ.1 (x q.2) = t q.1 q.2 * φ.1 b := by
        obtain ⟨_, ⟨k, rfl⟩ | ⟨i, rfl⟩⟩ := φ
        exacts [congrArg (fun a : M.values U p => a.1.1 k) e,
          congrArg (fun a : M.values U p => a.1.2 i) e]
      rw [Real.dist_eq, e', abs_mul]
      exact mul_le_mul_of_nonneg_left (hC b hb) (abs_nonneg _)
    choose l hl using hlim
    refine ⟨⟨(fun k => l ⟨_, Or.inl ⟨k, rfl⟩⟩, fun i => l ⟨_, Or.inr ⟨i, rfl⟩⟩),
      fun hp => funext fun k => ?_, funext fun i => ?_⟩, trivial, ?_⟩
    · exact tendsto_nhds_unique (hl _)
        (tendsto_const_nhds.congr fun j => (congrFun ((x j).2.1 hp) k).symm)
    · exact tendsto_nhds_unique (((hl ⟨_, Or.inr ⟨i, rfl⟩⟩).const_mul _).congr fun j =>
        congrFun (x j).2.2 i) (hl _)
    · rintro ⟨_, ⟨k, rfl⟩ | ⟨i, rfl⟩⟩ <;> exact hl _

/-- A linear map of the module that sends bounded sets to bounded sets. -/
def IsBounded (T : (ι → ℝ) →ₗ[ℝ] ι → ℝ) : Prop :=
  ∀ A : Set (ι → ℝ), (∀ i, ∃ C, ∀ a ∈ A, |a i| ≤ C) → ∀ i, ∃ C, ∀ a ∈ A, |T a i| ≤ C

/-- Multiplication of the module by a real number. -/
def scale (ι : Type) (c : ℝ) : (ι → ℝ) →ₗ[ℝ] ι → ℝ := c • .id

/-- Multiplication by a real number is linear over the functions on `κ`. -/
theorem scale_mul (c : ℝ) (a : κ → ℝ) (m : ι → ℝ) :
    scale ι c (fun i => a (M.base i) * m i) = fun i => a (M.base i) * scale ι c m i :=
  funext fun _ => mul_left_comm _ _ _

/-- Multiplication by a real number commutes with the differential. -/
theorem scale_δ (c : ℝ) (m : ι → ℝ) : scale ι c (M.δ m) = M.δ (scale ι c m) :=
  (map_smul M.δ c m).symm

/-- Multiplication by a real number is bounded. -/
theorem isBounded_scale (c : ℝ) : IsBounded (scale ι c) := fun _ h i =>
  (h i).imp' (|c| * ·) fun _ hC a ha => (abs_mul _ _).trans_le
    (mul_le_mul_of_nonneg_left (hC a ha) (abs_nonneg c))

/-- On functions on a finite set all linear maps are bounded. -/
theorem isBounded_of_finite [Finite ι] (T : (ι → ℝ) →ₗ[ℝ] ι → ℝ) : IsBounded T := fun A h i => by
  have := Fintype.ofFinite ι
  classical
  choose C hC using h
  refine ⟨∑ j, C j * |T (Pi.single j 1) i|, fun a ha => ?_⟩
  have e : T a i = ∑ j, a j * T (Pi.single j 1) i := by
    conv_lhs => rw [← Finset.univ_sum_single a]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_one (a j), ← smul_eq_mul, Pi.single_smul, map_smul]
    simp
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hC j a ha) (abs_nonneg _)

/-- Bounded linear maps of the module give bounded maps of the values. -/
theorem isScalarlyBoundedMap {T : (ι → ℝ) →ₗ[ℝ] ι → ℝ} (hT : IsBounded T) {p q : ℤ}
    (f : M.values U p → M.values V q) (c c' : ℝ) (hf : ∀ a, (f a).1 = (c • a.1.1, c' • T a.1.2)) :
    IsScalarlyBoundedMap (fun φ : M.coordinates U p => φ.1) (fun φ : M.coordinates V q => φ.1) univ
      f := fun B _ hB => by
  obtain ⟨h, h'⟩ := M.isScalarlyBounded_iff.1 hB
  refine M.isScalarlyBounded_iff.2 ⟨fun k => ?_, fun i => ?_⟩
  · obtain ⟨C, hC⟩ := h k
    refine ⟨|c| * C, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    exact (congrArg (fun z : (κ → ℝ) × (ι → ℝ) => |z.1 k|) (hf a)).trans_le
      ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hC a ha) (abs_nonneg c)))
  · obtain ⟨C, hC⟩ := hT ((fun a : M.values U p => a.1.2) '' B)
      (fun i => (h' i).imp fun C hC => forall_mem_image.2 hC) i
    refine ⟨|c'| * C, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    exact (congrArg (fun z : (κ → ℝ) × (ι → ℝ) => |z.2 i|) (hf a)).trans_le
      ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hC _ ⟨a, ha, rfl⟩) (abs_nonneg c')))

/-- The differential is bounded if that of the module is. -/
theorem isScalarlyBoundedMap_d (hδ : IsBounded M.δ) (U : Opens (EuclideanSpace ℝ (Fin n)))
    (p q : ℤ) : IsScalarlyBoundedMap (fun φ : M.coordinates U p => φ.1)
      (fun φ : M.coordinates U q => φ.1) univ ((M.algebra.obj U).d p q) := by
  by_cases hpq : p + 1 = q
  · subst hpq
    exact M.isScalarlyBoundedMap hδ _ 0 1 fun a => (M.complex_d U p a).trans
      (Prod.ext (zero_smul ℝ a.1.1).symm (one_smul ℝ (M.δ a.1.2)).symm)
  · rw [(M.algebra.obj U).shape _ _ hpq]
    exact M.isScalarlyBoundedMap hδ _ 0 0 fun a =>
      Prod.ext (zero_smul ℝ a.1.1).symm (zero_smul ℝ (M.δ a.1.2)).symm

/-- The products are bounded. -/
theorem isScalarlyBounded_mul (hU : U ≤ W) (hV : V ≤ W) (hd : Disjoint U V) {p q r : ℤ}
    (hr : p + q = r) (A : Set (M.values U p)) (B : Set (M.values V q))
    (hA : IsScalarlyBounded (fun φ : M.coordinates U p => φ.1) A)
    (hB : IsScalarlyBounded (fun φ : M.coordinates V q => φ.1) B) :
    IsScalarlyBounded (fun φ : M.coordinates W r => φ.1)
      (image2 (fun a b => M.algebra.mul hU hV hd hr a b) A B) := by
  obtain ⟨h, h'⟩ := M.isScalarlyBounded_iff.1 hA
  obtain ⟨k, k'⟩ := M.isScalarlyBounded_iff.1 hB
  refine M.isScalarlyBounded_iff.2 ⟨fun j => ?_, fun i => ?_⟩
  · obtain ⟨C, hC⟩ := h j
    obtain ⟨D, hD⟩ := k j
    refine ⟨C * D, ?_⟩
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact (abs_mul _ _).trans_le (mul_le_mul (hC a ha) (hD b hb) (abs_nonneg _)
      ((abs_nonneg _).trans (hC a ha)))
  · obtain ⟨C, hC⟩ := h (M.base i)
    obtain ⟨D, hD⟩ := k (M.base i)
    obtain ⟨C', hC'⟩ := h' i
    obtain ⟨D', hD'⟩ := k' i
    refine ⟨|M.keep 1 U W| * (D * C') + |M.keep 1 V W| * (C * D'), ?_⟩
    rintro _ ⟨a, ha, b, hb, rfl⟩
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul, abs_mul] <;>
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    · exact mul_le_mul (hD b hb) (hC' a ha) (abs_nonneg _) ((abs_nonneg _).trans (hD b hb))
    · exact mul_le_mul (hC a ha) (hD' b hb) (abs_nonneg _) ((abs_nonneg _).trans (hC a ha))

/-- A linear map of the module over the functions on `κ` gives a derivation of any degree. -/
def derivation (k : ℤ) (T : (ι → ℝ) →ₗ[ℝ] ι → ℝ)
    (hT : ∀ (a : κ → ℝ) m, T (fun i => a (M.base i) * m i) = fun i => a (M.base i) * T m i) :
    M.algebra.Derivation k where
  app U {p q} _ := (((0 : _ →ₗ[ℝ] _).prodMap T).comp (M.values U p).subtype).codRestrict
    (M.values U q) fun a => ⟨fun _ => rfl, by
      change M.keep 1 U U • T a.1.2 = T a.1.2
      rw [← map_smul, a.2.2]⟩
  app_extend {U V} _ p q _ a := Subtype.ext (Prod.ext rfl (map_smul T (M.keep 1 U V) a.1.2))
  app_mul {U V W} hU hV hd p q r s hr hs a b := Subtype.ext (by
    have key : ∀ A B : (κ → ℝ) × (ι → ℝ), (p ≠ 0 → A.1 = 0) →
        ((0 : (κ → ℝ) →ₗ[ℝ] κ → ℝ).prodMap T) (M.times U V W A B) =
          M.times U V W (0, T A.2) B + (k * p).negOnePow • M.times U V W A (0, T B.2) := by
      intro A B hA
      have e : (M.times U V W A B).2 = M.keep 1 U W • (fun i => B.1 (M.base i) * A.2 i) +
          M.keep 1 V W • fun i => A.1 (M.base i) * B.2 i := rfl
      have e' : ((0 : (κ → ℝ) →ₗ[ℝ] κ → ℝ).prodMap T) (M.times U V W A B) =
          M.times U V W (0, T A.2) B + M.times U V W A (0, T B.2) := by
        refine Prod.ext (by simp [times_apply]) ?_
        change T (M.times U V W A B).2 = _
        rw [e, map_add, map_smul, map_smul, hT, hT]
        ext i
        simp [times_apply]
      by_cases hp : p = 0
      · rw [e', hp, mul_zero, Int.negOnePow_zero, one_smul]
      · have h : M.times U V W A (0, T B.2) = 0 := by
          ext i <;> simp [times_apply, hA hp]
        rw [e', h, smul_zero]
    exact key a.1 b.1 a.2.1)

/-- The dilation by `t`, acting on the module by a linear map. -/
def dilation (T : (ι → ℝ) →ₗ[ℝ] ι → ℝ) (hT : ∀ m, T (M.δ m) = M.δ (T m)) {t : ℝ} (ht : 0 < t)
    (h : ∀ y ∈ U, t • y ∈ V) : M.algebra.obj U ⟶ M.algebra.obj V :=
  M.hom (M.keep t U V) T hT (M.keep_mul_keep_one ht h le_rfl)

/-- The dilation by one is the extension map when the linear map is the identity. -/
theorem dilation_one {T : (ι → ℝ) →ₗ[ℝ] ι → ℝ} (hT : ∀ m, T (M.δ m) = M.δ (T m)) (hT' : T = .id)
    (h1 : (0 : ℝ) < 1) (h : ∀ y ∈ U, (1 : ℝ) • y ∈ V) (hUV : U ≤ V) :
    M.dilation T hT h1 h = M.algebra.extend hUV := by
  subst hT'
  rfl

/-- Dilations keep the unit. -/
theorem dilation_unit {T : (ι → ℝ) →ₗ[ℝ] ι → ℝ} (hT : ∀ m, T (M.δ m) = M.δ (T m)) {t : ℝ}
    (ht : 0 < t) (h : ∀ y ∈ (⊥ : Opens (EuclideanSpace ℝ (Fin n))), t • y ∈
      (⊥ : Opens (EuclideanSpace ℝ (Fin n)))) :
    (M.dilation T hT ht h).f 0 M.algebra.one = M.algebra.one :=
  Subtype.ext (Prod.ext rfl (by
    change M.keep t ⊥ ⊥ • T 0 = 0
    rw [map_zero, smul_zero]))

/-- Dilations are bounded when the linear maps are. -/
theorem isScalarlyBoundedMap_dilation {T : (ι → ℝ) →ₗ[ℝ] ι → ℝ} (hT : ∀ m, T (M.δ m) = M.δ (T m))
    (hT' : IsBounded T) {t : ℝ} (ht : 0 < t) (h : ∀ y ∈ U, t • y ∈ V) (p : ℤ) :
    IsScalarlyBoundedMap (fun φ : M.coordinates U p => φ.1) (fun φ : M.coordinates V p => φ.1) univ
      ((M.dilation T hT ht h).f p) :=
  M.isScalarlyBoundedMap hT' _ 1 (M.keep t U V) fun a => Prod.ext (one_smul ℝ a.1.1).symm rfl

/-- Derivations are bounded when the linear maps are. -/
theorem isScalarlyBoundedMap_derivation {k : ℤ} {T : (ι → ℝ) →ₗ[ℝ] ι → ℝ}
    (hT : ∀ (a : κ → ℝ) m, T (fun i => a (M.base i) * m i) = fun i => a (M.base i) * T m i)
    (hT' : IsBounded T) (U : Opens (EuclideanSpace ℝ (Fin n))) {p q : ℤ} (h : p + k = q) :
    IsScalarlyBoundedMap (fun φ : M.coordinates U p => φ.1) (fun φ : M.coordinates U q => φ.1) univ
      ((M.derivation k T hT).app U h) :=
  M.isScalarlyBoundedMap hT' _ 0 1 fun a =>
    Prod.ext (zero_smul ℝ a.1.1).symm (one_smul ℝ (T a.1.2)).symm

/-- Derivations of degree zero commute with the differential when the linear maps do. -/
theorem derivation_d {T : (ι → ℝ) →ₗ[ℝ] ι → ℝ}
    (hT : ∀ (a : κ → ℝ) m, T (fun i => a (M.base i) * m i) = fun i => a (M.base i) * T m i)
    (hT' : ∀ m, T (M.δ m) = M.δ (T m)) (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ)
    (a : (M.algebra.obj U).X p) : (M.derivation 0 T hT).app U (add_zero (p + 1))
      ((M.algebra.obj U).d p (p + 1) a) =
        (M.algebra.obj U).d p (p + 1) ((M.derivation 0 T hT).app U (add_zero p) a) := by
  refine Subtype.ext (Eq.trans ?_ (M.complex_d U p _).symm)
  refine (congrArg (fun z : (κ → ℝ) × (ι → ℝ) => ((0 : κ → ℝ), T z.2)) (M.complex_d U p a)).trans ?_
  exact Prod.ext rfl (hT' _)

/-- Dilations compose when the linear maps do. -/
theorem dilation_comp {T T' T'' : (ι → ℝ) →ₗ[ℝ] ι → ℝ} (hT : ∀ m, T (M.δ m) = M.δ (T m))
    (hT' : ∀ m, T' (M.δ m) = M.δ (T' m)) (hT'' : ∀ m, T'' (M.δ m) = M.δ (T'' m))
    (hTT' : ∀ m, T' (T m) = T'' m) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : 0 < t * s)
    (h : ∀ y ∈ U, s • y ∈ V) (h' : ∀ y ∈ V, t • y ∈ W) (h'' : ∀ y ∈ U, (t * s) • y ∈ W) :
    M.dilation T hT hs h ≫ M.dilation T' hT' ht h' = M.dilation T'' hT'' hst h'' :=
  HomologicalComplex.hom_ext _ _ fun p => ModuleCat.hom_ext (LinearMap.ext fun a =>
    Subtype.ext (Prod.ext rfl (by
      change M.keep t V W • T' (M.keep s U V • T (a : M.values U p).1.2) =
        M.keep (t * s) U W • T'' (a : M.values U p).1.2
      rw [map_smul, smul_smul, hTT', mul_comm, M.keep_mul_keep hs ht h h'])))

/-- Derivations of degree `-1` are homotopies when the linear maps are. -/
theorem derivation_homotopy {S T : (ι → ℝ) →ₗ[ℝ] ι → ℝ}
    (hS : ∀ (a : κ → ℝ) m, S (fun i => a (M.base i) * m i) = fun i => a (M.base i) * S m i)
    (hT : ∀ (a : κ → ℝ) m, T (fun i => a (M.base i) * m i) = fun i => a (M.base i) * T m i)
    (hST : ∀ m, M.δ (S m) + S (M.δ m) = T m) (U : Opens (EuclideanSpace ℝ (Fin n))) {p q r : ℤ}
    (h : p + -1 = q) (h' : r + -1 = p) (a : (M.algebra.obj U).X p) :
    (M.algebra.obj U).d q p ((M.derivation (-1) S hS).app U h a) +
      (M.derivation (-1) S hS).app U h' ((M.algebra.obj U).d p r a) =
        (M.derivation 0 T hT).app U (add_zero p) a := by
  obtain rfl : q + 1 = p := by omega
  obtain rfl : q + 1 + 1 = r := by omega
  refine Subtype.ext ((congrArg₂ (· + ·) (M.complex_d U q _) (congrArg
    (fun z : (κ → ℝ) × (ι → ℝ) => ((0 : κ → ℝ), S z.2)) (M.complex_d U (q + 1) a))).trans ?_)
  exact Prod.ext (add_zero 0) (hST _)

/-- Derivations commute with dilations when the linear maps do. -/
theorem derivation_dilation {S T : (ι → ℝ) →ₗ[ℝ] ι → ℝ} {k : ℤ}
    (hS : ∀ (a : κ → ℝ) m, S (fun i => a (M.base i) * m i) = fun i => a (M.base i) * S m i)
    (hT : ∀ m, T (M.δ m) = M.δ (T m)) (hST : ∀ m, S (T m) = T (S m)) {t : ℝ} (ht : 0 < t)
    (h : ∀ y ∈ U, t • y ∈ V) {p q : ℤ} (hq : p + k = q) (a : (M.algebra.obj U).X p) :
    (M.derivation k S hS).app V hq ((M.dilation T hT ht h).f p a) =
      (M.dilation T hT ht h).f q ((M.derivation k S hS).app U hq a) :=
  Subtype.ext (Prod.ext rfl (by
    change S (M.keep t U V • T (a : M.values U p).1.2) =
      M.keep t U V • T (S (a : M.values U p).1.2)
    rw [map_smul, hST]))

/-- Dilations are compatible with products when the linear map is one over the functions on `κ`. -/
theorem dilation_mul {T : (ι → ℝ) →ₗ[ℝ] ι → ℝ} (hT : ∀ m, T (M.δ m) = M.δ (T m))
    (hT' : ∀ (a : κ → ℝ) m, T (fun i => a (M.base i) * m i) = fun i => a (M.base i) * T m i)
    {t : ℝ} {U' V' W' : Opens (EuclideanSpace ℝ (Fin n))} (ht : 0 < t) (hx : ∀ y ∈ U, t • y ∈ U')
    (hy : ∀ y ∈ V, t • y ∈ V') (hz : ∀ y ∈ W, t • y ∈ W') (hU : U ≤ W) (hV : V ≤ W)
    (hd : Disjoint U V) (hU' : U' ≤ W') (hV' : V' ≤ W') (hd' : Disjoint U' V') {p q r : ℤ}
    (hr : p + q = r) (a : (M.algebra.obj U).X p) (b : (M.algebra.obj V).X q) :
    (M.dilation T hT ht hz).f r (M.algebra.mul hU hV hd hr a b) =
      M.algebra.mul hU' hV' hd' hr ((M.dilation T hT ht hx).f p a)
        ((M.dilation T hT ht hy).f q b) := by
  refine Subtype.ext (Prod.ext rfl ?_)
  have key : ∀ A B : (κ → ℝ) × (ι → ℝ), M.keep t W W' • T (M.times U V W A B).2 =
      (M.times U' V' W' (A.1, M.keep t U U' • T A.2) (B.1, M.keep t V V' • T B.2)).2 := by
    intro A B
    have e : (M.times U V W A B).2 = M.keep 1 U W • (fun i => B.1 (M.base i) * A.2 i) +
        M.keep 1 V W • fun i => A.1 (M.base i) * B.2 i := rfl
    rw [e, map_add, map_smul, map_smul, hT', hT', smul_add, smul_smul, smul_smul,
      mul_comm, M.keep_one_mul_keep ht hU hz, mul_comm, M.keep_one_mul_keep ht hV hz,
      ← M.keep_mul_keep_one ht hx hU', ← M.keep_mul_keep_one ht hy hV']
    ext i
    simp only [times_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  exact key (a : M.values U p).1 (b : M.values V q).1

/-- The coordinates of dilates are smooth where no two factors are allowed, and where the module is
forgotten. -/
theorem exists_contDiffOn (ρ : ℝ → (ι → ℝ) →ₗ[ℝ] ι → ℝ) (hρ : ∀ t m, ρ t (M.δ m) = M.δ (ρ t m))
    (T : (ι → ℝ) →ₗ[ℝ] ι → ℝ)
    (hT : ∀ (a : κ → ℝ) m, T (fun i => a (M.base i) * m i) = fun i => a (M.base i) * T m i)
    {D : Set ℝ} (hD : ∀ t ∈ D, 0 < t ∧ ∀ y ∈ U, t • y ∈ V)
    (h : D.Subsingleton ∨ ∀ t ∈ D, M.keep t U V = 0) (p : ℤ) (a : (M.algebra.obj U).X p)
    (φ : (M.algebra.obj V).X p → ℝ) (hφ : φ ∈ M.coordinates V p) :
    ∃ g : ℝ → ℝ, ContDiffOn ℝ ∞ g D ∧ ∀ t (ht : t ∈ D),
      g t = φ ((M.dilation (ρ t) (hρ t) (hD t ht).1 (hD t ht).2).f p a) ∧
        HasDerivWithinAt g (t⁻¹ * φ ((M.dilation (ρ t) (hρ t) (hD t ht).1 (hD t ht).2).f p
          ((M.derivation 0 T hT).app U (add_zero p) a))) D t := by
  classical
  rcases h with h | h
  · rcases h.eq_empty_or_singleton with rfl | ⟨s, rfl⟩
    · exact ⟨0, contDiffOn_const, fun t ht => ht.elim⟩
    · refine ⟨fun _ => φ ((M.dilation (ρ s) (hρ s) (hD s rfl).1 (hD s rfl).2).f p a),
        contDiffOn_const, ?_⟩
      rintro t rfl
      exact ⟨rfl, HasFDerivWithinAt.singleton⟩
  · obtain ⟨k, rfl⟩ | ⟨i, rfl⟩ := hφ
    · refine ⟨fun _ => (a : M.values U p).1.1 k, contDiffOn_const, fun t ht => ⟨rfl, ?_⟩⟩
      exact (hasDerivWithinAt_const t D _).congr_deriv (mul_zero _).symm
    · refine ⟨fun _ => 0, contDiffOn_const, fun t ht => ⟨?_, ?_⟩⟩
      · change 0 = M.keep t U V * _
        rw [h t ht, zero_mul]
      · refine (hasDerivWithinAt_const t D _).congr_deriv ?_
        change 0 = t⁻¹ * (M.keep t U V * _)
        rw [h t ht, zero_mul, mul_zero]

/-- The coordinates of dilates are smooth when dilations multiply the module by a power. -/
theorem exists_contDiffOn_rpow (c : ℝ) {D : Set ℝ} (hD : ∀ t ∈ D, 0 < t ∧ ∀ y ∈ U, t • y ∈ V)
    (h : ∀ t, M.keep t U V = 1) (p : ℤ) (a : (M.algebra.obj U).X p)
    (φ : (M.algebra.obj V).X p → ℝ) (hφ : φ ∈ M.coordinates V p) :
    ∃ g : ℝ → ℝ, ContDiffOn ℝ ∞ g D ∧ ∀ t (ht : t ∈ D),
      g t = φ ((M.dilation _ (M.scale_δ (t ^ c)) (hD t ht).1 (hD t ht).2).f p a) ∧
        HasDerivWithinAt g (t⁻¹ * φ ((M.dilation _ (M.scale_δ (t ^ c)) (hD t ht).1 (hD t ht).2).f p
          ((M.derivation 0 _ (M.scale_mul c)).app U (add_zero p) a))) D t := by
  obtain ⟨k, rfl⟩ | ⟨i, rfl⟩ := hφ
  · refine ⟨fun _ => (a : M.values U p).1.1 k, contDiffOn_const, fun t ht => ⟨rfl, ?_⟩⟩
    exact (hasDerivWithinAt_const t D _).congr_deriv (mul_zero _).symm
  · refine ⟨fun t => t ^ c * (a : M.values U p).1.2 i, ?_, fun t ht => ⟨?_, ?_⟩⟩
    · exact ContDiffOn.mul (fun t ht => (Real.contDiffAt_rpow_const_of_ne
        (hD t ht).1.ne').contDiffWithinAt) contDiffOn_const
    · change _ = M.keep t U V * (t ^ c * (a : M.values U p).1.2 i)
      rw [h, one_mul]
    · refine (((Real.hasDerivAt_rpow_const (Or.inl (hD t ht).1.ne')).mul_const
        ((a : M.values U p).1.2 i)).hasDerivWithinAt).congr_deriv ?_
      change _ = t⁻¹ * (M.keep t U V * (t ^ c * (c * (a : M.values U p).1.2 i)))
      rw [h, Real.rpow_sub_one (hD t ht).1.ne']
      ring

/-- Open subsets that no dilation but the identity sends into themselves. -/
def IsRigid (U : Opens (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ s : ℝ, 0 < s → (∀ y ∈ U, s • y ∈ U) → s = 1

/-- Open subsets that all dilations send into themselves. -/
def IsCone (U : Opens (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ s : ℝ, 0 < s → ∀ y ∈ U, s • y ∈ U

open scoped Classical in
/-- The number one if dilation by `t` sends the first open subset, for which `N` holds, onto the
second, and zero otherwise. -/
def isolated (N : Opens (EuclideanSpace ℝ (Fin n)) → Prop) (t : ℝ)
    (U V : Opens (EuclideanSpace ℝ (Fin n))) : ℝ :=
  if N U ∧ ∀ y, t • y ∈ V → y ∈ U then 1 else 0

/-- Dilations onto the next open subset compose. -/
theorem isolated_mul_isolated {N : Opens (EuclideanSpace ℝ (Fin n)) → Prop}
    (hN : ∀ {s : ℝ} {U V : Opens (EuclideanSpace ℝ (Fin n))}, (∀ y, s • y ∈ V ↔ y ∈ U) →
      N U → N V) {s t : ℝ} (hs : 0 < s) (h : ∀ y ∈ U, s • y ∈ V) (h' : ∀ y ∈ V, t • y ∈ W) :
    isolated N s U V * isolated N t V W = isolated N (t * s) U W := by
  classical
  have key : (N U ∧ ∀ y, s • y ∈ V → y ∈ U) ∧ (N V ∧ ∀ y, t • y ∈ W → y ∈ V) ↔
      N U ∧ ∀ y, (t * s) • y ∈ W → y ∈ U := by
    constructor
    · rintro ⟨⟨hU, k⟩, -, k'⟩
      exact ⟨hU, fun y hy => k y (k' _ (by rwa [smul_smul]))⟩
    · rintro ⟨hU, k⟩
      have k₁ : ∀ y, s • y ∈ V → y ∈ U := fun y hy => k y (by rw [mul_smul]; exact h' _ hy)
      refine ⟨⟨hU, k₁⟩, hN (fun y => ⟨k₁ y, h y⟩) hU, fun y hy => ?_⟩
      have e : s • s⁻¹ • y = y := smul_inv_smul₀ hs.ne' y
      rw [← e]
      exact h _ (k _ (by rwa [mul_smul, e]))
  rw [isolated, isolated, isolated, ite_zero_mul_ite_zero, mul_one]
  exact if_congr key rfl rfl

/-- The dilates of a rigid open subset are rigid. -/
theorem IsRigid.dilate {s : ℝ} (h : ∀ y, s • y ∈ V ↔ y ∈ U) (hU : IsRigid U) :
    IsRigid V := fun t ht k => hU t ht fun y hy => (h _).1 (by
  rw [smul_comm]
  exact k _ ((h y).2 hy))

/-- The dilates of an open subset that is not a cone are no cones. -/
theorem not_isCone_dilate {s : ℝ} (h : ∀ y, s • y ∈ V ↔ y ∈ U) (hU : ¬IsCone U) :
    ¬IsCone V := fun hV => hU fun t ht y hy => (h _).1 (by
  rw [smul_comm]
  exact hV t ht _ ((h y).2 hy))

/-- From a rigid open subset onto another there is only one dilation. -/
theorem subsingleton_or_isolated_eq_zero {D : Set ℝ} (hD : ∀ t ∈ D, 0 < t ∧ ∀ y ∈ U, t • y ∈ V) :
    D.Subsingleton ∨ ∀ t ∈ D, isolated IsRigid t U V = 0 := by
  by_contra! h
  obtain ⟨h, t, ht, k⟩ := h
  refine Set.not_subsingleton_iff.2 h fun s hs r hr => ?_
  have k' : IsRigid U ∧ ∀ y, t • y ∈ V → y ∈ U := by
    by_contra e
    exact k (if_neg e)
  have key : ∀ s ∈ D, s = t := fun s hs => by
    have e := k'.1 (t⁻¹ * s) (mul_pos (inv_pos.2 (hD t ht).1) (hD s hs).1) fun y hy => k'.2 _ (by
      rw [mul_smul, smul_inv_smul₀ (hD t ht).1.ne']
      exact (hD s hs).2 y hy)
    rw [inv_mul_eq_one₀ (hD t ht).1.ne'] at e
    exact e.symm
  rw [key s hs, key r hr]

/-- Linear maps are linear over the functions on a point. -/
theorem map_mul (T : (ι → ℝ) →ₗ[ℝ] ι → ℝ) (a : Unit → ℝ) (m : ι → ℝ) :
    T (fun i => a () * m i) = fun i => a () * T m i := map_smul T (a ()) m

/-- A complex of real vector spaces that all dilations keep. -/
def constant (n : ℕ) (δ : (ι → ℝ) →ₗ[ℝ] ι → ℝ) (hδ : ∀ m, δ (δ m) = 0) :
    DilatedModule n Unit ι where
  base _ := ()
  δ := δ
  δ_δ := hδ
  δ_smul := map_mul δ
  keep _ _ _ := 1
  keep_mul_keep _ _ _ _ := mul_one 1

/-- A complex of real vector spaces on the rigid open subsets, which dilations forget unless they
send an open subset onto the next. -/
def rigid (n : ℕ) (δ : (ι → ℝ) →ₗ[ℝ] ι → ℝ) (hδ : ∀ m, δ (δ m) = 0) : DilatedModule n Unit ι where
  base _ := ()
  δ := δ
  δ_δ := hδ
  δ_smul := map_mul δ
  keep := isolated IsRigid
  keep_mul_keep hs _ := isolated_mul_isolated IsRigid.dilate hs

/-- The complement of a point other than the origin is rigid. -/
theorem isRigid_compl {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    IsRigid (⟨{y}ᶜ, isOpen_compl_singleton⟩ : Opens (EuclideanSpace ℝ (Fin n))) := fun s hs h => by
  by_contra hs'
  refine h (s⁻¹ • y) (fun e => hs' ?_) (smul_inv_smul₀ hs.ne' y)
  have e' : (s⁻¹ - 1) • y = 0 := by rw [sub_smul, one_smul, sub_eq_zero]; exact e
  exact inv_eq_one.1 (sub_eq_zero.1 ((smul_eq_zero.1 e').resolve_right hy))

/-- An element of the complex on a rigid open subset. -/
def rigidElement {δ : (ι → ℝ) →ₗ[ℝ] ι → ℝ} {hδ : ∀ m, δ (δ m) = 0} (hU : IsRigid U) (p : ℤ)
    (m : ι → ℝ) : ((rigid n δ hδ).algebra.obj U).X p :=
  ⟨(0, m), fun _ => rfl, by
    have : (rigid n δ hδ).keep 1 U U = 1 := if_pos ⟨hU, fun y hy => by rwa [one_smul] at hy⟩
    rw [this, one_smul]⟩

end DilatedModule
