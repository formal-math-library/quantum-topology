import Canon.Lemmas.ComplementaryLemmas.UpperShriek.GermOf

/-!
# Conductors over a finite extension

If `A'` is finite over `A`, then near zero in an `A'`-algebra `B` means the same over `A` and over
`A'`: conductors over `A'` are conductors over `A` (`IsConductor.restrictScalars`), and each
conductor over `A` contains one over `A'` (`IsConductor.exists_restrictScalars_le`).
-/

namespace ComplementaryLemmas.UpperShriek

open CategoryTheory Filter

section

variable {A A' B : Type*} [CommRing A] [CommRing A'] [CommRing B] [Algebra A A'] [Algebra A' B]
  [Algebra A B] [IsScalarTower A A' B] [Module.Finite A A']

theorem IsConductor.restrictScalars {J : Submodule A' B} (hJ : IsConductor A' B J) :
    IsConductor A B (J.restrictScalars A) where
  fg := hJ.fg.restrictScalars
  mul_le := Submodule.mul_le.2 fun _ hx _ hy => hJ.mul_le (Submodule.mul_mem_mul hx hy)
  span_eq_top := hJ.span_eq_top
  exists_mul_mem b := by
    obtain ⟨n, hn⟩ := hJ.exists_mul_mem b
    refine ⟨n, fun x hx => hn x ?_⟩
    rwa [← Submodule.restrictScalars_pow n.succ_ne_zero] at hx

theorem IsConductor.exists_restrictScalars_le {J : Submodule A B} (hJ : IsConductor A B J) :
    ∃ J' : Submodule A' B, IsConductor A' B J' ∧ J'.restrictScalars A ≤ J := by
  obtain ⟨n, hn⟩ := hJ.exists_mul_pow_le
    (K := (⊤ : Submodule A A').map (IsScalarTower.toAlgHom A A' B).toLinearMap)
    (Module.Finite.fg_top.map _)
  refine ⟨_, (hJ.pow n).span, fun x hx => ?_⟩
  suffices h : ∀ a : A', a • x ∈ J by simpa using h 1
  induction hx using Submodule.span_induction with
  | mem x hx =>
    intro a
    rw [Algebra.smul_def]
    exact hn (Submodule.mul_mem_mul ⟨a, trivial, rfl⟩ hx)
  | zero => exact fun a => by rw [smul_zero]; exact J.zero_mem
  | add x y _ _ hx hy => exact fun a => by rw [smul_add]; exact J.add_mem (hx a) (hy a)
  | smul a' x _ hx => exact fun a => by rw [← mul_smul]; exact hx _

end

universe u

variable {A B : CommRingCat.{u}} {M : ModuleCat.{u} A} {f : A ⟶ B} {S : Subring B}
  {hS : ∀ a, f.hom a ∈ S}

/-- Near zero for `f : A ⟶ B` can be tested on conductors over a subring `S` finite over `A`. -/
theorem eventually_nhdZeroOf (hq : f.hom.QuasiFinite) (ht : f.hom.FiniteType)
    (hfin : (f.hom.codRestrict S hS).Finite) {p : B → Prop} :
    (∀ᶠ b in nhdZeroOf f hq ht, p b) ↔
      ∃ J : Submodule S B, IsConductor S B J ∧ ∀ b ∈ J, p b := by
  let := f.hom.toAlgebra
  let := (f.hom.codRestrict S hS).toAlgebra
  have : IsScalarTower A S B := .of_algebraMap_eq' rfl
  have : Module.Finite A S := hfin
  have : Algebra.QuasiFinite A B := hq
  have : Algebra.FiniteType A B := ht
  refine eventually_nhdZero.trans ⟨fun ⟨J, hJ, h⟩ => ?_, fun ⟨J, hJ, h⟩ =>
    ⟨_, hJ.restrictScalars (A := A), h⟩⟩
  obtain ⟨J', hJ', hle⟩ := hJ.exists_restrictScalars_le (A' := S)
  exact ⟨J', hJ', fun b hb => h b (hle hb)⟩

/-- Being linear near zero for `f : A ⟶ B` can be tested on conductors over a subring `S` finite
over `A`. -/
theorem isNearlyLinear_iff (hfin : (f.hom.codRestrict S hS).Finite) {φ : B → M} :
    IsNearlyLinear f φ ↔ ∃ J : Submodule S B, IsConductor S B J ∧
      (∀ x ∈ J, ∀ y ∈ J, φ (x + y) = φ x + φ y) ∧
      ∀ (a : A), ∀ x ∈ J, φ (f.hom a * x) = a • φ x := by
  let := f.hom.toAlgebra
  let := (f.hom.codRestrict S hS).toAlgebra
  have : IsScalarTower A S B := .of_algebraMap_eq' rfl
  have : Module.Finite A S := hfin
  refine ⟨fun ⟨J, hJ, h⟩ => ?_, fun ⟨J, hJ, h, h'⟩ =>
    ⟨_, hJ.restrictScalars (A := A), h, h'⟩⟩
  obtain ⟨J', hJ', hle⟩ := hJ.exists_restrictScalars_le (A' := S)
  exact ⟨J', hJ', fun x hx y hy => h.map_add x (hle hx) y (hle hy),
    fun a x hx => h.map_smul a x (hle hx)⟩

end ComplementaryLemmas.UpperShriek
