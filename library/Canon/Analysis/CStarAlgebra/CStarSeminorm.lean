import Canon.Analysis.CStarAlgebra.CStarSeminorm.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Seminorm

/-!
# Completions for C*-seminorms

Completing a complex `*`-algebra for a C*-seminorm gives a C*-algebra; the elements of seminorm zero
become zero in it.

## Main definitions

* `CStarSeminorm.Completion p`: the C*-algebra completion for `p`.
* `CStarSeminorm.toCompletion p`: the `*`-homomorphism into it, with dense range.
* `CStarSeminorm.extend`: a `*`-homomorphism into a C*-algebra that is dominated by `p` extends
  to the completion.
* `CStarSeminorm.ofHom φ`: the C*-seminorm `x ↦ ‖φ x‖`.
-/

noncomputable section

open scoped CStarAlgebra

universe u v

namespace CStarSeminorm

variable {S : Type u} [Ring S] [Algebra ℂ S] [StarRing S] (p : CStarSeminorm S)

/-- The adjoint is isometric for a C*-seminorm. -/
theorem map_star (x : S) : p (star x) = p x := by
  have key : ∀ y : S, p y ≤ p (star y) := by
    intro y
    have h := p.map_mul_le (star y) y
    rw [p.map_star_mul_self, sq] at h
    rcases (p.nonneg y).eq_or_lt with h0 | h0
    · rw [← h0]; exact p.nonneg _
    · exact le_of_mul_le_mul_right h h0
  exact le_antisymm (by simpa using key (star x)) (key x)

/-- A copy of `S`, to carry the seminorm `p`. -/
@[nolint unusedArguments]
def Space (_p : CStarSeminorm S) : Type u := S

instance : Ring p.Space := inferInstanceAs (Ring S)
instance : Algebra ℂ p.Space := inferInstanceAs (Algebra ℂ S)
instance : StarRing p.Space := inferInstanceAs (StarRing S)
instance [StarModule ℂ S] : StarModule ℂ p.Space := inferInstanceAs (StarModule ℂ S)

instance : SeminormedRing p.Space where
  __ : Ring p.Space := inferInstance
  __ : SeminormedAddCommGroup p.Space :=
    (p.toSeminorm.toAddGroupSeminorm : AddGroupSeminorm p.Space).toSeminormedAddCommGroup
  norm_mul_le := p.map_mul_le

theorem norm_space_def (x : p.Space) : ‖x‖ = p x := rfl

instance : NormedAlgebra ℂ p.Space where
  norm_smul_le c x := (map_smul_eq_mul p.toSeminorm c x).le

instance : NormedStarGroup p.Space where
  norm_star_le x := (p.map_star x).le

/-- The completion of a `*`-algebra for a C*-seminorm. -/
abbrev Completion : Type u := UniformSpace.Completion p.Space

instance : Star p.Completion := ⟨UniformSpace.Completion.map star⟩

theorem coe_star (x : p.Space) : star (x : p.Completion) = ((star x : p.Space) : p.Completion) :=
  UniformSpace.Completion.map_coe (starNormedAddGroupHom : NormedAddGroupHom p.Space p.Space).uniformContinuous x

theorem continuous_star : Continuous (star : p.Completion → p.Completion) :=
  UniformSpace.Completion.continuous_map

open UniformSpace in
instance : StarRing p.Completion where
  star_involutive x := Completion.induction_on x
    (isClosed_eq (p.continuous_star.comp p.continuous_star) continuous_id)
    fun a => by rw [coe_star, coe_star, star_star]
  star_mul x y := Completion.induction_on₂ x y
    (isClosed_eq (p.continuous_star.comp (by fun_prop))
      ((p.continuous_star.comp continuous_snd).mul (p.continuous_star.comp continuous_fst)))
    fun a b => by
      simp only [← Completion.coe_mul, coe_star, star_mul]
  star_add x y := Completion.induction_on₂ x y
    (isClosed_eq (p.continuous_star.comp (by fun_prop))
      ((p.continuous_star.comp continuous_fst).add (p.continuous_star.comp continuous_snd)))
    fun a b => by
      simp only [← Completion.coe_add, coe_star, star_add]

open UniformSpace in
instance : CStarRing p.Completion where
  norm_mul_self_le x := Completion.induction_on x
    (isClosed_le (by fun_prop) (continuous_norm.comp (p.continuous_star.mul continuous_id)))
    fun a => by
      simp only [coe_star, ← Completion.coe_mul, Completion.norm_coe, norm_space_def]
      exact ((sq (p a)).symm.trans (p.map_star_mul_self a).symm).le

open UniformSpace in
instance : NormedAlgebra ℂ p.Completion where
  norm_smul_le := norm_smul_le

open UniformSpace in
instance [StarModule ℂ S] : StarModule ℂ p.Completion where
  star_smul c x := Completion.induction_on x
    (isClosed_eq (p.continuous_star.comp (continuous_const_smul c))
      (p.continuous_star.const_smul (star c)))
    fun a => by simp only [← Completion.coe_smul, coe_star, star_smul]

instance [StarModule ℂ S] : CStarAlgebra p.Completion where

/-- The `*`-homomorphism from `S` to its completion. -/
def toCompletion : S →⋆ₐ[ℂ] p.Completion where
  toFun := fun x => UniformSpace.Completion.coe' (α := p.Space) x
  map_one' := UniformSpace.Completion.coe_one p.Space
  map_mul' := UniformSpace.Completion.coe_mul (α := p.Space)
  map_zero' := UniformSpace.Completion.coe_zero
  map_add' := UniformSpace.Completion.coe_add (α := p.Space)
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    exact (UniformSpace.Completion.coe_smul c (1 : p.Space)).trans
      (congrArg _ (UniformSpace.Completion.coe_one p.Space))
  map_star' x := (p.coe_star x).symm

theorem norm_toCompletion (x : S) : ‖p.toCompletion x‖ = p x :=
  UniformSpace.Completion.norm_coe (E := p.Space) x

theorem denseRange_toCompletion : DenseRange p.toCompletion :=
  UniformSpace.Completion.denseRange_coe (α := p.Space)

variable {B : Type v} [CStarAlgebra B]

/-- A `*`-homomorphism dominated by `p` is uniformly continuous for it. -/
theorem uniformContinuous_of_le (φ : S →⋆ₐ[ℂ] B) (h : ∀ x, ‖φ x‖ ≤ p x) :
    UniformContinuous fun x : p.Space => φ (x : S) :=
  ((LinearMap.mkContinuous (E := p.Space) (F := B) φ.toAlgHom.toLinearMap 1
    fun x => le_of_le_of_eq (h x) (one_mul _).symm)).uniformContinuous

open UniformSpace in
/-- The extension to the completion of a `*`-homomorphism dominated by `p`. -/
def extend (φ : S →⋆ₐ[ℂ] B) (h : ∀ x, ‖φ x‖ ≤ p x) : p.Completion →⋆ₐ[ℂ] B where
  toFun := Completion.extension fun x : p.Space => φ (x : S)
  map_one' := (Completion.extension_coe (p.uniformContinuous_of_le φ h) 1).trans φ.map_one'
  map_zero' := (Completion.extension_coe (p.uniformContinuous_of_le φ h) 0).trans φ.map_zero'
  map_mul' x y := Completion.induction_on₂ x y
    (isClosed_eq (Completion.continuous_extension.comp (by fun_prop))
      ((Completion.continuous_extension.comp continuous_fst).mul
        (Completion.continuous_extension.comp continuous_snd)))
    fun a b => by
      rw [← Completion.coe_mul, Completion.extension_coe (p.uniformContinuous_of_le φ h),
        Completion.extension_coe (p.uniformContinuous_of_le φ h),
        Completion.extension_coe (p.uniformContinuous_of_le φ h)]
      exact map_mul φ (a : S) (b : S)
  map_add' x y := Completion.induction_on₂ x y
    (isClosed_eq (Completion.continuous_extension.comp (by fun_prop))
      ((Completion.continuous_extension.comp continuous_fst).add
        (Completion.continuous_extension.comp continuous_snd)))
    fun a b => by
      rw [← Completion.coe_add, Completion.extension_coe (p.uniformContinuous_of_le φ h),
        Completion.extension_coe (p.uniformContinuous_of_le φ h),
        Completion.extension_coe (p.uniformContinuous_of_le φ h)]
      exact map_add φ (a : S) (b : S)
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, ← Completion.coe_one p.Space, ← Completion.coe_smul,
      Completion.extension_coe (p.uniformContinuous_of_le φ h),
      ← Algebra.algebraMap_eq_smul_one]
    exact AlgHomClass.commutes φ c
  map_star' x := Completion.induction_on x
    (isClosed_eq (Completion.continuous_extension.comp p.continuous_star)
      Completion.continuous_extension.star)
    fun a => by
      rw [coe_star, Completion.extension_coe (p.uniformContinuous_of_le φ h),
        Completion.extension_coe (p.uniformContinuous_of_le φ h)]
      exact StarHomClass.map_star φ (a : S)

theorem extend_toCompletion (φ : S →⋆ₐ[ℂ] B) (h : ∀ x, ‖φ x‖ ≤ p x) (x : S) :
    p.extend φ h (p.toCompletion x) = φ x :=
  UniformSpace.Completion.extension_coe (p.uniformContinuous_of_le φ h) x

variable [StarModule ℂ S]

/-- Two `*`-homomorphisms out of the completion that agree on `S` are equal. -/
theorem hom_ext {φ ψ : p.Completion →⋆ₐ[ℂ] B}
    (h : ∀ x, φ (p.toCompletion x) = ψ (p.toCompletion x)) : φ = ψ := by
  refine DFunLike.ext' ?_
  exact p.denseRange_toCompletion.equalizer (map_continuous φ) (map_continuous ψ)
    (funext h)

end CStarSeminorm

namespace CStarSeminorm

variable {S : Type u} [Ring S] [Algebra ℂ S] [StarRing S] {B : Type v} [CStarAlgebra B]

/-- The C*-seminorm `x ↦ ‖φ x‖` of a `*`-homomorphism into a C*-algebra. -/
def ofHom (φ : S →⋆ₐ[ℂ] B) : CStarSeminorm S where
  toFun x := ‖φ x‖
  map_zero' := by simp
  add_le' x y := by rw [map_add]; exact norm_add_le _ _
  neg' x := by rw [map_neg, norm_neg]
  smul' c x := by rw [map_smul, norm_smul]
  map_mul_le' x y := by rw [map_mul]; exact norm_mul_le _ _
  map_star_mul_self' x := by rw [map_mul, StarHomClass.map_star, CStarRing.norm_star_mul_self, sq]

theorem ofHom_apply (φ : S →⋆ₐ[ℂ] B) (x : S) : ofHom φ x = ‖φ x‖ := rfl

end CStarSeminorm
