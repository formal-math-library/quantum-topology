import Canon.Lemmas.ClassicalLanglands.Picard.OneCurve.EulerClass
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.SemilinearMap

/-!
# Euler characteristics of rescaled bundles

Multiplying the restriction maps by units on the overlap changes the Euler characteristic by a
number that does not depend on the bundle, nor on the field if the units are defined over a smaller
one.  So bundles without first cohomology after such a change have bounded Euler characteristics.

## Main results

* `ClassicalLanglands.Picard.TwoChartCurve.Bundle.euler_rescale`: the change.
* `ClassicalLanglands.Picard.TwoChartCurve.Bundle.exists_le_euler`: the bound.
-/

open scoped TensorProduct

universe u

namespace ClassicalLanglands.Picard.TwoChartCurve.Bundle

variable {k : Type u} [Field k] [IsAlgClosed k] {C : TwoChartCurve k} {K : Type u} [Field K]
  [Algebra k K]

/-- **The Euler characteristic of a rescaled bundle.** -/
theorem euler_rescale (L : C.Bundle K) (v w : (K ⊗[k] C.A)ˣ) :
    (L.rescale v w).euler + (trivial C K).euler = L.euler + ((trivial C K).rescale v w).euler := by
  let e := L.tensorTrivial
  let f : Hom (L.tensor ((trivial C K).rescale v w)) (L.rescale v w) :=
    { map₀ := e.toHom.map₀
      map₁ := e.toHom.map₁
      map := e.toHom.map
      map_ι₀ := forall_apply_eq_of_tmul
        (e.toHom.map.toAddMonoidHom.comp
          (L.tensor ((trivial C K).rescale v w)).ι₀.toAddMonoidHom)
        ((L.rescale v w).ι₀.toAddMonoidHom.comp e.toHom.map₀.toAddMonoidHom)
        fun m (a : K ⊗[k] C.A₀) ↦ by
          change ((v : K ⊗[k] C.A) * C.res₀ K a) • L.ι₀ m = (v : K ⊗[k] C.A) • L.ι₀ (a • m)
          rw [L.map_smul₀, mul_smul]
      map_ι₁ := forall_apply_eq_of_tmul
        (e.toHom.map.toAddMonoidHom.comp
          (L.tensor ((trivial C K).rescale v w)).ι₁.toAddMonoidHom)
        ((L.rescale v w).ι₁.toAddMonoidHom.comp e.toHom.map₁.toAddMonoidHom)
        fun m (a : K ⊗[k] C.A₁) ↦ by
          change ((w : K ⊗[k] C.A) * C.res₁ K a) • L.ι₁ m = (w : K ⊗[k] C.A) • L.ι₁ (a • m)
          rw [L.map_smul₁, mul_smul] }
  have hf : f.IsIso := ⟨e.equiv.bijective, e.equiv₀.bijective, e.equiv₁.bijective⟩
  rw [hf.euler_eq, euler_tensor]

variable (K) in
/-- The Euler characteristic of a rescaled structure bundle does not depend on the field. -/
theorem euler_trivial_rescale (v w : (k ⊗[k] C.A)ˣ) :
    ((trivial C K).rescale (v.map (paramMap (Algebra.ofId k K) C.A))
      (w.map (paramMap (Algebra.ofId k K) C.A))).euler = ((trivial C k).rescale v w).euler := by
  let := chartAlgebra (k := k) (R := k) K C.A₀
  let := chartAlgebra (k := k) (R := k) K C.A₁
  let := chartAlgebra (k := k) (R := k) K C.A
  let τ := Algebra.ofId k K
  let σ := paramMap τ C.A
  let L := (trivial C k).rescale v w
  let L' := (trivial C K).rescale (v.map σ) (w.map σ)
  let e := trivialBaseChange C k K
  let f : Hom (L.baseChange K) L' :=
    { map₀ := e.toHom.map₀
      map₁ := e.toHom.map₁
      map := e.toHom.map
      map_ι₀ := forall_apply_eq_of_tmul
        (e.toHom.map.toAddMonoidHom.comp (L.baseChange K).ι₀.toAddMonoidHom)
        (L'.ι₀.toAddMonoidHom.comp e.toHom.map₀.toAddMonoidHom) fun c (a : k ⊗[k] C.A₀) ↦ by
          change σ (v * C.res₀ k a) * C.res₀ K c = σ v * C.res₀ K (paramMap τ C.A₀ a * c)
          rw [map_mul, map_mul, paramMap_res₀, mul_assoc]
      map_ι₁ := forall_apply_eq_of_tmul
        (e.toHom.map.toAddMonoidHom.comp (L.baseChange K).ι₁.toAddMonoidHom)
        (L'.ι₁.toAddMonoidHom.comp e.toHom.map₁.toAddMonoidHom) fun c (a : k ⊗[k] C.A₁) ↦ by
          change σ (w * C.res₁ k a) * C.res₁ K c = σ w * C.res₁ K (paramMap τ C.A₁ a * c)
          rw [map_mul, map_mul, paramMap_res₁, mul_assoc] }
  have hf : f.IsIso := ⟨e.equiv.bijective, e.equiv₀.bijective, e.equiv₁.bijective⟩
  rw [hf.euler_eq, euler_baseChange]

/-- **Bundles without first cohomology after a twist** by a power of the coordinate have bounded
Euler characteristics. -/
theorem exists_le_euler (C : TwoChartCurve k) (m : ℤ) :
    ∃ N : ℤ, ∀ (K : Type u) [Field K] [Algebra k K] (L : C.Bundle K),
      Function.Surjective (L.rescale 1 (C.coord K ^ m)).cech → N ≤ L.euler := by
  refine ⟨(trivial C k).euler - ((trivial C k).rescale 1 (C.coord k ^ m)).euler,
    fun K _ _ L h ↦ ?_⟩
  have h₁ := L.euler_rescale 1 (C.coord K ^ m)
  have h₂ := euler_trivial_rescale K 1 (C.coord k ^ m)
  have h₃ : (C.coord k).map (paramMap (Algebra.ofId k K) C.A) = C.coord K :=
    Units.ext (congrArg (· ⊗ₜ[k] C.i₀ C.t) (map_one (Algebra.ofId k K)))
  rw [map_one, map_zpow, h₃] at h₂
  have h₄ := (L.rescale 1 (C.coord K ^ m)).euler_eq
  rw [h1_eq_zero_iff.2 h] at h₄
  rw [euler_trivial] at h₁ ⊢
  omega

end ClassicalLanglands.Picard.TwoChartCurve.Bundle
