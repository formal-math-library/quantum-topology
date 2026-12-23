import Canon.Lemmas.AlgebraicTopology.CohomologyRing
import Canon.Lemmas.SingularCohomology.Zero
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Topology.VectorBundle.Constructions

/-!
# Families of mod 2 cohomology classes of real vector bundles

Three families of classes `w_i(ξ)` in `H^i(B; ℤ/2)`, one class for every `i ≥ 0` and every real
vector bundle `ξ` over a space `B`, all concentrated in degree `0`, and what is needed to compare
their values along bundle maps.

## Main definitions and statements

* `Bundle.ClassFamilies.constClass c`: the class of the constant cocycle `c` in degree `0`, and
  zero in positive degrees; it is natural (`map_constClass`) and determines `c` on a non-empty
  space (`constClass_injective`).
* `Bundle.ClassFamilies.unitFamily`: `w_0(ξ) = 1`.
* `Bundle.ClassFamilies.rankFamily`: `w_0(ξ)` is the rank of `ξ` modulo 2.
* `Bundle.ClassFamilies.pointFamily`: `w_0(ξ) = 1` when the base has at most one point, and
  `w_0(ξ) = 0` otherwise.
* `Bundle.ClassFamilies.continuous_trivialZero`: the zero map of the trivial bundles over a
  space is continuous.
* `Bundle.ClassFamilies.finrank_eq_of_fibre_equiv`: two vector bundles with linearly isomorphic
  fibres have the same rank.
* `Bundle.ClassFamilies.continuous_trivialMap`: a continuous map of the bases is covered by a
  bundle map of the trivial bundles with the same fibre.
-/

open AlgebraicTopology

namespace Bundle

namespace ClassFamilies

/-- The class of the constant cocycle with the value `c` in degree `0`, and zero in the positive
degrees. -/
noncomputable def constClass {B : Type} [TopologicalSpace B] (c : ZMod 2) :
    (i : ℕ) → singularCohomologyB (ZMod 2) B (ZMod 2) i
  | 0 => Submodule.Quotient.mk (constantCocycle (ZMod 2) B c)
  | _ + 1 => 0

/-- The class `constClass c` vanishes in every positive degree. -/
theorem constClass_succ {B : Type} [TopologicalSpace B] (c : ZMod 2) (i : ℕ) :
    constClass (B := B) c (i + 1) = 0 :=
  rfl

/-- The class `constClass 0` vanishes in every degree. -/
theorem constClass_zero_eq {B : Type} [TopologicalSpace B] (i : ℕ) :
    constClass (B := B) 0 i = 0 := by
  cases i with
  | zero => exact Submodule.Quotient.mk_zero _
  | succ i => rfl

/-- The classes of the constant cocycles are natural. -/
theorem map_constClass {B₁ B₂ : Type} [TopologicalSpace B₁] [TopologicalSpace B₂] (f : C(B₁, B₂))
    (c : ZMod 2) (i : ℕ) :
    singularCohomologyB.map (ZMod 2) (ZMod 2) i f (constClass c i) = constClass c i := by
  cases i with
  | zero => rfl
  | succ i => exact map_zero _

/-- On a non-empty space the class of a constant cocycle determines its value. -/
theorem constClass_injective {B : Type} [TopologicalSpace B] [Nonempty B] {c d : ZMod 2}
    (h : constClass (B := B) c 0 = constClass d 0) : c = d :=
  mk_constantCocycle_injective (R := ZMod 2) (X := B) (A := ZMod 2) h

/-- The cohomology of the empty space vanishes. -/
theorem subsingleton_singularCohomology_of_isEmpty {B : Type} [TopologicalSpace B] [IsEmpty B]
    (i : ℕ) : Subsingleton (singularCohomologyB (ZMod 2) B (ZMod 2) i) := by
  cases i with
  | zero =>
    have : IsEmpty (ZerothHomotopy B) := ⟨fun c => by
      induction c using Quotient.inductionOn with
      | _ x => exact isEmptyElim x⟩
    exact ⟨fun a b =>
      (singularCohomologyZeroEquiv (ZMod 2) B (ZMod 2)).injective (Subsingleton.elim _ _)⟩
  | succ i =>
    exact subsingleton_singularCohomology_of_subsingleton (ZMod 2) B (ZMod 2) (Nat.succ_ne_zero i)

/-- The unit family: `w_0(ξ)` is the class of the cocycle `1` and `w_i(ξ) = 0` for `i > 0`, for
every real vector bundle `ξ`. -/
noncomputable def unitFamily :
    ∀ (i : ℕ) {B : Type} [TopologicalSpace B] (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
      [FiniteDimensional ℝ F] (E : B → Type) [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
      [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
      [VectorBundle ℝ F E], singularCohomologyB (ZMod 2) B (ZMod 2) i :=
  fun i _ _ _ _ _ _ _ _ _ _ _ _ _ => constClass 1 i

/-- The rank family: `w_0(ξ)` is the class of the constant cocycle with the value the rank of `ξ`
modulo 2, and `w_i(ξ) = 0` for `i > 0`. -/
noncomputable def rankFamily :
    ∀ (i : ℕ) {B : Type} [TopologicalSpace B] (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
      [FiniteDimensional ℝ F] (E : B → Type) [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
      [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
      [VectorBundle ℝ F E], singularCohomologyB (ZMod 2) B (ZMod 2) i :=
  fun i _ _ F _ _ _ _ _ _ _ _ _ _ => constClass (Module.finrank ℝ F : ZMod 2) i

open Classical in
/-- The family with `w_0(ξ)` the class of the cocycle `1` when the base of `ξ` has at most one
point, and `w_i(ξ) = 0` in every other case. -/
noncomputable def pointFamily :
    ∀ (i : ℕ) {B : Type} [TopologicalSpace B] (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
      [FiniteDimensional ℝ F] (E : B → Type) [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
      [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
      [VectorBundle ℝ F E], singularCohomologyB (ZMod 2) B (ZMod 2) i :=
  fun i B _ _ _ _ _ _ _ _ _ _ _ _ => if Subsingleton B then constClass 1 i else 0

section PointFamily

variable {B : Type} [TopologicalSpace B] (i : ℕ) (F : Type) [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] (E : B → Type) [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E]

/-- Over a base with at most one point, the family `pointFamily` is `constClass 1`. -/
theorem pointFamily_of_subsingleton [Subsingleton B] : pointFamily i F E = constClass 1 i :=
  if_pos ‹Subsingleton B›

/-- Over a base which is not a subsingleton, the family `pointFamily` vanishes. -/
theorem pointFamily_of_not_subsingleton (h : ¬ Subsingleton B) : pointFamily i F E = 0 :=
  if_neg h

/-- The family `pointFamily` vanishes in every positive degree. -/
theorem pointFamily_succ : pointFamily (i + 1) F E = 0 := by
  by_cases h : Subsingleton B
  · rw [pointFamily_of_subsingleton, constClass_succ]
  · exact pointFamily_of_not_subsingleton (i + 1) F E h

end PointFamily

section Rank

variable {B₁ B₂ : Type} [TopologicalSpace B₁] [TopologicalSpace B₂] {F₁ F₂ : Type}
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  {E₁ : B₁ → Type} {E₂ : B₂ → Type}
  [∀ b, AddCommMonoid (E₁ b)] [∀ b, Module ℝ (E₁ b)] [TopologicalSpace (TotalSpace F₁ E₁)]
  [∀ b, TopologicalSpace (E₁ b)] [FiberBundle F₁ E₁] [VectorBundle ℝ F₁ E₁]
  [∀ b, AddCommMonoid (E₂ b)] [∀ b, Module ℝ (E₂ b)] [TopologicalSpace (TotalSpace F₂ E₂)]
  [∀ b, TopologicalSpace (E₂ b)] [FiberBundle F₂ E₂] [VectorBundle ℝ F₂ E₂]

/-- Two vector bundles with a fibre of the first linearly isomorphic to a fibre of the second
have the same rank. -/
theorem finrank_eq_of_fibre_equiv (b₁ : B₁) (b₂ : B₂) (L : E₁ b₁ ≃ₗ[ℝ] E₂ b₂) :
    Module.finrank ℝ F₁ = Module.finrank ℝ F₂ :=
  ((((trivializationAt F₁ E₁ b₁).continuousLinearEquivAt ℝ b₁
    (mem_baseSet_trivializationAt F₁ E₁ b₁)).toLinearEquiv.symm.trans L).trans
      ((trivializationAt F₂ E₂ b₂).continuousLinearEquivAt ℝ b₂
        (mem_baseSet_trivializationAt F₂ E₂ b₂)).toLinearEquiv).finrank_eq

end Rank

/-- A continuous map `f` of the bases is covered by the bundle map `(b, v) ↦ (f b, v)` of the
trivial bundles with the fibre `F`, which is continuous. -/
theorem continuous_trivialMap {B₁ B₂ : Type} [TopologicalSpace B₁] [TopologicalSpace B₂]
    (F : Type) [TopologicalSpace F] (f : C(B₁, B₂)) :
    Continuous (fun x : TotalSpace F (Bundle.Trivial B₁ F) =>
      (⟨f x.1, x.2⟩ : TotalSpace F (Bundle.Trivial B₂ F))) := by
  rw [(Bundle.Trivial.isInducing_toProd B₂ F).continuous_iff]
  exact ((f.continuous.comp continuous_fst).prodMk continuous_snd).comp
    (Bundle.Trivial.isInducing_toProd B₁ F).continuous

/-- The map `(b, v) ↦ (b, 0)` of the trivial bundles with the fibres `F₁` and `F₂` over a space
is continuous. -/
theorem continuous_trivialZero (B : Type) [TopologicalSpace B] (F₁ F₂ : Type)
    [TopologicalSpace F₁] [TopologicalSpace F₂] [Zero F₂] :
    Continuous (fun x : TotalSpace F₁ (Bundle.Trivial B F₁) =>
      (⟨x.1, (0 : F₂)⟩ : TotalSpace F₂ (Bundle.Trivial B F₂))) := by
  rw [(Bundle.Trivial.isInducing_toProd B F₂).continuous_iff]
  exact (continuous_fst.prodMk continuous_const).comp
    (Bundle.Trivial.isInducing_toProd B F₁).continuous

end ClassFamilies

end Bundle
