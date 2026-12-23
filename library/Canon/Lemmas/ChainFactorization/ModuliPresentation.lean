import Canon.ChainFactorization.ModuliAlgebra
import Mathlib.Algebra.Ring.Ext

/-!
# The algebra structure of the moduli algebra

## Main results

* `ChainFactorization.moduliAlgebra.eq_ring_iff`: the quotient map from the free algebra on the
  matrix entries determines the ring structure.
* `ChainFactorization.moduliAlgebra.eq_algebra_iff`: it determines the action of the scalars.
-/

open QuantumGroup

namespace ChainFactorization

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- A ring structure is determined by a surjective homomorphism of rings. -/
private theorem ring_eq {A B : Type*} [Ring A] {r r' : Ring B}
    {f : @RingHom A B _ r.toNonAssocRing.toNonAssocSemiring}
    {f' : @RingHom A B _ r'.toNonAssocRing.toNonAssocSemiring} (h : ∀ x, f x = f' x)
    (hs : Function.Surjective f') : r = r' := by
  refine Ring.ext (funext₂ (hs.forall₂.2 fun x y => ?_)) (funext₂ (hs.forall₂.2 fun x y => ?_))
  · exact (congrArg₂ r.add (h x) (h y)).symm.trans
      ((@RingHom.map_add _ _ _ _ f x y).symm.trans ((h _).trans (@RingHom.map_add _ _ _ _ f' x y)))
  · exact (congrArg₂ r.mul (h x) (h y)).symm.trans
      ((@RingHom.map_mul _ _ _ _ f x y).symm.trans ((h _).trans (@RingHom.map_mul _ _ _ _ f' x y)))

/-- The quotient map from the free algebra is a surjective homomorphism of rings. -/
private theorem exists_ringHom (D : RibbonDatum G ℂ q) (g : ℕ) :
    ∃ f : TensorAlgebra ℂ (ModuliGenerators.Space G q g) →+* moduliAlgebra D g,
      (∀ x, f x = moduliAlgebra.mk D g x) ∧ Function.Surjective f :=
  ⟨(moduliAlgebra.mk D g).toRingHom, fun _ => rfl, RingQuot.mkAlgHom_surjective ℂ _⟩

/-- **The ring structure of the moduli algebra** is the only one for which the quotient map from the
free algebra on the matrix entries is a homomorphism of rings. -/
theorem moduliAlgebra.eq_ring_iff (D : RibbonDatum G ℂ q) (g : ℕ) (r : Ring (moduliAlgebra D g)) :
    r = moduliAlgebra.ring D g ↔
      ∃ f : @RingHom (TensorAlgebra ℂ (ModuliGenerators.Space G q g)) (moduliAlgebra D g) _
        r.toNonAssocRing.toNonAssocSemiring, ∀ x, f x = moduliAlgebra.mk D g x := by
  obtain ⟨f', hf', hs⟩ := exists_ringHom D g
  exact ⟨fun h => h ▸ ⟨f', hf'⟩, fun ⟨_, hf⟩ => ring_eq (fun x => (hf x).trans (hf' x).symm) hs⟩

/-- The quotient map from the free algebra is linear. -/
private theorem smul_mk (D : RibbonDatum G ℂ q) (g : ℕ) (c : ℂ)
    (x : TensorAlgebra ℂ (ModuliGenerators.Space G q g)) :
    (moduliAlgebra.algebra D g).smul c (moduliAlgebra.mk D g x) = moduliAlgebra.mk D g (c • x) :=
  ((moduliAlgebra.mk D g).toLinearMap.map_smul c x).symm

/-- **The algebra structure of the moduli algebra** is the only one for which the quotient map from
the free algebra on the matrix entries is linear. -/
theorem moduliAlgebra.eq_algebra_iff (D : RibbonDatum G ℂ q) (g : ℕ)
    (a : Algebra ℂ (moduliAlgebra D g)) : a = moduliAlgebra.algebra D g ↔
      ∀ (c : ℂ) x, a.smul c (moduliAlgebra.mk D g x) = moduliAlgebra.mk D g (c • x) := by
  refine ⟨fun h c x => h ▸ smul_mk D g c x, fun h => Algebra.algebra_ext _ _ fun c => ?_⟩
  have h1 := (h c 1).trans (smul_mk D g c 1).symm
  rw [map_one] at h1
  exact (@Algebra.algebraMap_eq_smul_one _ _ _ _ a c).trans (h1.trans
    (@Algebra.algebraMap_eq_smul_one _ _ _ _ (moduliAlgebra.algebra D g) c).symm)

end ChainFactorization
