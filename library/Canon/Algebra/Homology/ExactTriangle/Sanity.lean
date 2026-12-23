import Canon.Algebra.Homology.ExactTriangle
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Span.Basic

open CategoryTheory Limits Opposite

namespace ExactTriangleSanity

/-- Multiplication by `2` on `ℤ`. -/
def twoMul : ℤ →ₗ[ℤ] ℤ := 2 • LinearMap.id

/-- Reduction mod `2`, `ℤ → ℤ/2`. -/
def modTwo : ℤ →ₗ[ℤ] ZMod 2 := (Int.castAddHom (ZMod 2)).toIntLinearMap

/-- Multiplication by `2` is `x ↦ 2 * x`. -/
lemma twoMul_apply (x : ℤ) : twoMul x = 2 * x := by simp [twoMul]

/-- An integer reduces to `0` mod `2` iff it is even. -/
lemma modTwo_eq_zero_iff (x : ℤ) : modTwo x = 0 ↔ 2 ∣ x := by
  have := ZMod.intCast_zmod_eq_zero_iff_dvd x 2
  exact this

/-- The short exact sequence `0 → ℤ --2--> ℤ → ℤ/2 → 0` in `ModuleCat ℤ`. -/
noncomputable def twoSES : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.moduleCatMk twoMul modTwo
    (LinearMap.ext fun x => (modTwo_eq_zero_iff _).2 ⟨x, twoMul_apply x⟩)

/-- `0 → ℤ --2--> ℤ → ℤ/2 → 0` is short exact. -/
lemma twoSES_shortExact : twoSES.ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff]
    intro (x : ℤ) hx
    obtain ⟨k, hk⟩ := (modTwo_eq_zero_iff x).1 hx
    exact ⟨k, (twoMul_apply k).trans hk.symm⟩
  · rw [ModuleCat.mono_iff_injective]
    intro (x : ℤ) (y : ℤ) h
    have h' : 2 * x = 2 * y := (twoMul_apply x).symm.trans (h.trans (twoMul_apply y))
    show (x : ℤ) = y
    omega
  · rw [ModuleCat.epi_iff_surjective]
    intro (z : ZMod 2)
    obtain ⟨x, rfl⟩ := ZMod.intCast_surjective z
    exact ⟨x, rfl⟩

/-- Test (Davis–Kirk, Exercise 20): `Hom_ℤ(ℤ, -)` is an exact functor `ℤ-MOD → ℤ-MOD`
(`Hom_R(F, -)` is exact for `F` free). -/
theorem preservesShortExact_linearCoyoneda_int :
    ((linearCoyoneda ℤ (ModuleCat.{0} ℤ)).obj (op (ModuleCat.of ℤ ℤ))).PreservesShortExact := by
  intro S hS
  have hg := hS.moduleCat_surjective_g
  have hex := (ShortComplex.moduleCat_exact_iff S).1 hS.exact
  have := hS.mono_f
  refine ⟨?_, ?_⟩
  · rw [← Functor.map_comp, S.zero, Functor.map_zero]
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff]
    intro (φ : ModuleCat.of ℤ ℤ ⟶ S.X₂) hφ
    have hφ' : φ ≫ S.g = 0 := hφ
    have h1 : S.g.hom (φ.hom 1) = 0 := by
      have := congrArg (fun ψ : ModuleCat.of ℤ ℤ ⟶ S.X₃ => ψ.hom 1) hφ'
      simpa using this
    obtain ⟨x, hx⟩ := hex _ h1
    refine ⟨(ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ S.X₁ x) : ModuleCat.of ℤ ℤ ⟶ S.X₁), ?_⟩
    show ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ S.X₁ x) ≫ S.f = φ
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
      LinearMap.toSpanSingleton_apply_one]
    exact hx
  · rw [ModuleCat.mono_iff_injective]
    intro (φ : ModuleCat.of ℤ ℤ ⟶ S.X₁) (ψ : ModuleCat.of ℤ ℤ ⟶ S.X₁) h
    have h' : φ ≫ S.f = ψ ≫ S.f := h
    exact (cancel_mono S.f).1 h'
  · rw [ModuleCat.epi_iff_surjective]
    intro (φ : ModuleCat.of ℤ ℤ ⟶ S.X₃)
    obtain ⟨y, hy⟩ := hg (φ.hom 1)
    refine ⟨(ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ S.X₂ y) : ModuleCat.of ℤ ℤ ⟶ S.X₂), ?_⟩
    show ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ S.X₂ y) ≫ S.g = φ
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
      LinearMap.toSpanSingleton_apply_one]
    exact hy

/-- Degenerate case: the constant functor at the zero module is exact. -/
theorem preservesShortExact_const_punit :
    ((Functor.const (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ PUnit)).PreservesShortExact := by
  intro S _
  refine ⟨ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim (α := PUnit) _ _), ?_⟩
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff]
    intro x _
    exact ⟨x, Subsingleton.elim (α := PUnit) _ _⟩
  · rw [ModuleCat.mono_iff_injective]
    intro x y _
    exact Subsingleton.elim (α := PUnit) x y
  · rw [ModuleCat.epi_iff_surjective]
    intro y
    exact ⟨y, Subsingleton.elim (α := PUnit) _ _⟩

/-- Non-instance: `Hom_ℤ(ℤ/2, -)` is not exact. It sends `ℤ → ℤ/2` to
`Hom(ℤ/2, ℤ) = 0 → Hom(ℤ/2, ℤ/2)`, which is not surjective (it is only left exact). -/
theorem not_preservesShortExact_linearCoyoneda_zmod_two :
    ¬ ((linearCoyoneda ℤ (ModuleCat.{0} ℤ)).obj
      (op (ModuleCat.of ℤ (ZMod 2)))).PreservesShortExact := by
  intro h
  obtain ⟨_, hw⟩ := h twoSES twoSES_shortExact
  have hsurj := (ModuleCat.epi_iff_surjective _).1 hw.epi_g
  obtain ⟨φ₀, hφ⟩ := hsurj (𝟙 (ModuleCat.of ℤ (ZMod 2)) : ModuleCat.of ℤ (ZMod 2) ⟶ twoSES.X₃)
  let φ : ModuleCat.of ℤ (ZMod 2) ⟶ ModuleCat.of ℤ ℤ := φ₀
  have hφ' : φ ≫ twoSES.g = 𝟙 _ := hφ
  have h0 : @Eq ℤ (φ.hom 1) 0 := by
    have h2 : φ.hom ((2 : ℤ) • (1 : ZMod 2)) = (2 : ℤ) • φ.hom 1 := map_smul φ.hom (2 : ℤ) 1
    have h3 : (2 : ℤ) • (1 : ZMod 2) = 0 := by decide
    rw [h3, map_zero φ.hom, smul_eq_mul] at h2
    have h7 : (0 : ℤ) = 2 * (φ.hom 1 : ℤ) := h2
    omega
  have h4 := congrArg (fun ψ : ModuleCat.of ℤ (ZMod 2) ⟶ ModuleCat.of ℤ (ZMod 2) => ψ.hom 1) hφ'
  have h5 : modTwo (φ.hom 1) = (1 : ZMod 2) := h4
  have h6 : modTwo 0 = 0 := map_zero modTwo
  rw [h0, h6] at h5
  exact absurd h5 (by decide)

/-- Non-instance: the constant functor at `ℤ` is not exact. It preserves monomorphisms and
epimorphisms, but the image `ℤ --𝟙--> ℤ --𝟙--> ℤ` of a short exact sequence is not a complex. -/
theorem not_preservesShortExact_const_int :
    ¬ ((Functor.const (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).PreservesShortExact := by
  intro h
  obtain ⟨w, _⟩ := h twoSES twoSES_shortExact
  have h1 := congrArg (fun ψ : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ => ψ.hom 1) w
  have h2 : (1 : ℤ) = 0 := h1
  exact one_ne_zero h2

/-- `ℤ --2--> ℤ --mod 2--> ℤ/2 --0--> ℤ` is an exact triangle of `ℤ`-modules. -/
theorem isExactTriangle_twoMul_modTwo :
    LinearMap.IsExactTriangle twoMul modTwo (0 : ZMod 2 →ₗ[ℤ] ℤ) := by
  refine ⟨fun y => ?_, fun z => ?_, fun x => ?_⟩
  · rw [modTwo_eq_zero_iff]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, (twoMul_apply k).trans hk.symm⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k, twoMul_apply k⟩
  · exact ⟨fun _ => ZMod.intCast_surjective z, fun _ => rfl⟩
  · constructor
    · intro hx
      have h2 : 2 * x = 0 := (twoMul_apply x).symm.trans hx
      refine ⟨0, ?_⟩
      show (0 : ℤ) = x
      omega
    · rintro ⟨z, rfl⟩
      show twoMul 0 = 0
      exact map_zero _

/-- Non-instance: `ℤ → 0 → 0 → ℤ` with zero maps is not an exact triangle. It is exact at the two
zero modules and all composites vanish, but at `ℤ` the kernel `ℤ` of `α` is not the image `0` of
`γ`. -/
theorem not_isExactTriangle_int_punit :
    ¬ LinearMap.IsExactTriangle (0 : ℤ →ₗ[ℤ] PUnit) (0 : PUnit →ₗ[ℤ] PUnit)
      (0 : PUnit →ₗ[ℤ] ℤ) := by
  rintro ⟨-, -, h⟩
  obtain ⟨z, hz⟩ := (h (1 : ℤ)).1 rfl
  have h1 : (0 : ℤ) = 1 := hz
  omega

/-- The submodule of `ℤ` that is the degree-`q` part of `ℤ[n]`: all of `ℤ` if `q = n`, else `0`. -/
def sphereSub (n q : ℤ) : Submodule ℤ ℤ := if q = n then ⊤ else ⊥

/-- The graded `ℤ`-module `ℤ[n]`: `ℤ` in degree `n` and `0` elsewhere. -/
abbrev intIn (n : ℤ) : GradedModuleCat.{0, 0} ℤ := fun q => ModuleCat.of ℤ (sphereSub n q)

/-- The zero graded `ℤ`-module. -/
abbrev zeroGr : GradedModuleCat.{0, 0} ℤ := fun _ => ModuleCat.of ℤ PUnit

/-- The constant graded `ℤ`-module with `ℤ` in every degree. -/
abbrev constInt : GradedModuleCat.{0, 0} ℤ := fun _ => ModuleCat.of ℤ ℤ

/-- Away from degree `n`, the degree-`q` part of `ℤ[n]` is `0`. -/
lemma sphereSub_eq_bot {n q : ℤ} (h : q ≠ n) : sphereSub n q = ⊥ := if_neg h

/-- An element of `ℤ[n]` in a degree `q ≠ n` is `0`. -/
lemma eq_zero_of_mem_sphereSub {n q x : ℤ} (h : q ≠ n) (hx : x ∈ sphereSub n q) : x = 0 := by
  rw [sphereSub_eq_bot h] at hx
  exact (Submodule.mem_bot ℤ).1 hx

/-- `ℤ[1]_q ⊆ ℤ[0]_{q-1}` as submodules of `ℤ`, so the boundary is an inclusion. -/
lemma sphereSub_le (q : ℤ) : sphereSub 1 q ≤ sphereSub 0 (q + -1) := by
  unfold sphereSub
  split_ifs with h1 h2
  · exact le_rfl
  · omega
  · exact bot_le
  · exact bot_le

/-- The degree `-1` map `ℤ[1] → ℤ[0]`, the identity of `ℤ` from degree `1` to degree `0`: the
boundary `H₁(D¹, S⁰) → H̃₀(S⁰)`. -/
noncomputable def bdry (q : ℤ) : intIn 1 q ⟶ intIn 0 (q + -1) :=
  ModuleCat.ofHom (Submodule.inclusion (sphereSub_le q))

/-- The reduced long exact sequence of the pair `(D¹, S⁰)`,
`H̃_*(S⁰) = ℤ[0] → H̃_*(D¹) = 0 → H_*(D¹, S⁰) = ℤ[1] --∂--> ℤ[0]`, with `i_*`, `j_*` of degree `0`
and `∂` of degree `-1`, is an exact triangle of graded modules. -/
theorem isExactTriangle_pair_disk_sphere :
    GradedModuleCat.IsExactTriangle (A := intIn 0) (B := zeroGr) (C := intIn 1)
      (a := 0) (b := 0) (c := -1) (fun _ => 0) (fun _ => 0) bdry := by
  refine ⟨fun q y => ?_, fun q (y : sphereSub 1 (q + 0)) => ?_,
    fun q (y : sphereSub 0 (q + -1)) => ?_⟩
  · exact ⟨fun _ => ⟨0, Subsingleton.elim (α := PUnit) _ _⟩, fun _ => rfl⟩
  · constructor
    · intro hy
      have hy' : (y : ℤ) = 0 := congrArg Subtype.val hy
      refine ⟨PUnit.unit, ?_⟩
      show (0 : sphereSub 1 (q + 0)) = y
      exact Subtype.ext hy'.symm
    · rintro ⟨x, rfl⟩
      show (bdry (q + 0)).hom 0 = 0
      exact map_zero _
  · refine ⟨fun _ => ?_, fun _ => rfl⟩
    by_cases hq : q = 1
    · exact ⟨⟨y.1, by simp [sphereSub, hq]⟩, rfl⟩
    · have hy : (y : ℤ) = 0 := eq_zero_of_mem_sphereSub (show q + -1 ≠ 0 by omega) y.2
      refine ⟨0, Subtype.ext ?_⟩
      rw [hy]
      exact congrArg Subtype.val (map_zero (bdry q).hom)

/-- Non-instance: for any degrees `a`, `b`, `c`, the zero maps `ℤ_* → 0 → 0 → ℤ_*` on the
constant graded module `ℤ_*` do not form an exact triangle: in each degree the kernel of
`α` is `ℤ`, while the image of `γ` is `0`. -/
theorem not_isExactTriangle_constInt (a b c : ℤ) :
    ¬ GradedModuleCat.IsExactTriangle (A := constInt) (B := zeroGr) (C := zeroGr)
      (a := a) (b := b) (c := c) (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
  rintro ⟨-, -, h⟩
  obtain ⟨z, hz⟩ := (h 0 (1 : ℤ)).1 rfl
  have h1 : (0 : ℤ) = 1 := hz
  omega

end ExactTriangleSanity
