import Canon.Lemmas.DrinfeldCategory.ComponentTwistPackage
import Canon.Lemmas.DrinfeldCategory.TwistPackageOpForm
import Canon.Lemmas.Lie.RationalForm.BlockForm
import Canon.Lemmas.QuantumGroup.RMatrix.OppositeFormBaseChange
import Canon.Lemmas.QuantumGroup.UhComp.RMatrix

/-!
# The twist package of the quantum group matched to a nondegenerate invariant form

Let `k` be a commutative `ℚ`-algebra, `C` a Cartan datum of finite type and `g` a Lie algebra
over `k`, finite and free as a module, with Chevalley generators `eᵢ`, `fᵢ`, `hᵢ` of the type of
`C`.  A nondegenerate invariant symmetric form `B` on `g` is matched to `C` by one scalar for
each component of the Dynkin diagram: `B(hᵢ, hᵢ) · c(κ) · dᵢ = 1` for the nodes `i` of the
component `κ`.  The quantum group with the parameter `c(κ)` on the component `κ`
(`QuantumGroup.UhComp.ofSeries`) then has a twist package for the Casimir tensor of `B`
(`QuantumGroup.UhComp.ofSeries.IsTwistPackage`) in which the element `R` is its universal R-matrix
`D Θ⁻¹` (`QuantumGroup.UhComp.rMatrixOp.ofSeries`).

## Main results

* `QuantumGroup.UhComp.ofSeries.exists_isTwistPackage_of_subsingleton`: the twist package over the
  zero ring.
* `QuantumGroup.UhComp.ofSeries.exists_isTwistPackage_of_rat`: the twist package for the Casimir
  tensor of `B`, with the universal R-matrix, from the universal R-matrix of `U_h(𝔤)` over the
  rational numbers.
-/

open scoped TensorProduct

open PowerSeries UniversalEnvelopingAlgebra

universe u v

namespace QuantumGroup

namespace UhComp.ofSeries

section Degenerate

variable {I : Type*} (k : Type u) [CommRing k] [Algebra ℚ k] (C : CartanDatum I)
  (t : C.Component → k⟦X⟧) (g : Type v) [LieRing g] [LieAlgebra k g]

/-- **The twist package over the zero ring.**  Over the zero ring, `UhComp.ofSeries k C t` and
`U(g)[[ℏ]]` are zero, and the twist `1` forms a twist package with their isomorphism, for every
family of parameters, Lie algebra, tensor and element of the completed tensor square. -/
theorem exists_isTwistPackage_of_subsingleton [Subsingleton k] (τ : g ⊗[k] g)
    (R : Hadic.completedTensor k (ofSeries k C t) (ofSeries k C t)) :
    ∃ (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
      (ψ : ofSeries k C t ≃ₐ[k⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)),
      IsTwistPackage k C t g τ R F ψ := by
  have : Subsingleton k⟦X⟧ := Module.subsingleton k _
  have : Subsingleton (ofSeries k C t) := Module.subsingleton k⟦X⟧ _
  have : Subsingleton (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) :=
    Module.subsingleton k⟦X⟧ _
  have : Subsingleton (g ⊗[k] g) := Module.subsingleton k _
  have : ∀ n : ℕ, Subsingleton (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g) :=
    fun n => Module.subsingleton k _
  have : ∀ n : ℕ, Subsingleton (PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g)) :=
    fun n => Module.subsingleton k _
  have h₁ : Function.Bijective (algebraMap k⟦X⟧ (ofSeries k C t)) :=
    ⟨Function.injective_of_subsingleton _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
  have h₂ : Function.Bijective
      (algebraMap k⟦X⟧ (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) :=
    ⟨Function.injective_of_subsingleton _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
  refine ⟨1, (AlgEquiv.ofBijective (Algebra.ofId k⟦X⟧ (ofSeries k C t)) h₁).symm.trans
    (AlgEquiv.ofBijective (Algebra.ofId k⟦X⟧ _) h₂), Subsingleton.elim _ _,
    fun i => Subsingleton.elim _ _, ?_, fun x => Subsingleton.elim _ _, Subsingleton.elim _ _,
    fun x => Subsingleton.elim _ _⟩
  rw [Subsingleton.elim τ 0, Subsingleton.elim (twistAssociator k g 1) 1]
  exact LieAlgebra.isAlgAssociator_zero_one k g

end Degenerate

/-- **The twist package for the Casimir tensor of a nondegenerate invariant form.**  Let `k` be a
commutative `ℚ`-algebra, `C` a Cartan datum of finite type with a reduced word `w` of the
longest element, `g` a Lie algebra over `k`, finite and free as a module, with Chevalley
generators `b` of the type of `C`, and `B` a nondegenerate invariant symmetric form on `g`, with
scalars `c κ` for the components `κ` of the Dynkin diagram such that `B(hᵢ, hᵢ) · c(κ) · dᵢ = 1`
for every node `i` of `κ`.  If the product `R̃ R̊` along `w` is a universal R-matrix of `U_h(𝔤)`
over the rational numbers at the parameter `-1`, then the algebra `UhComp.ofSeries` over `k` with
the parameter `c(κ)` on the component `κ` has a twist package `(F, ψ)` for the Casimir tensor of `B`
in which `R` is its R-matrix `D Θ⁻¹` along `w`, and this element is a universal R-matrix for its
coproduct. -/
theorem exists_isTwistPackage_of_rat {k : Type u} [CommRing k] [Algebra ℚ k] {I : Type}
    [Fintype I] [DecidableEq I] (C : CartanDatum I) (hC : C.IsFiniteType)
    {g : Type u} [LieRing g] [LieAlgebra k g] [Module.Finite k g] [Module.Free k g]
    {H : LieSubalgebra k g} (b : LieAlgebra.Basis I H) (hb : ∀ i j, b.A i j = C.cartan j i)
    (B : LinearMap.BilinForm k g) (hB : Function.Bijective B) (hsymm : B.IsSymm)
    (hinv : B.lieInvariant g) (c : C.Component → k)
    (hc : ∀ i, B (b.h i) (b.h i) * (c (C.component i) * C.d i) = 1)
    (w : List I) (hw : C.IsLongestWord w)
    (hRℚ : Hadic.IsUniversalRMatrix ℚ (UhB.comul ℚ C (-1))
      (UhB.rMatrix.quasi ℚ C (-1) w * UhB.rMatrix.cartan ℚ C (-1) 1)) :
    (∃ (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
      (ψ : ofSeries k C (PowerSeries.C ∘ c) ≃ₐ[k⟦X⟧]
        Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)),
      IsTwistPackage k C (PowerSeries.C ∘ c) g (LieAlgebra.casimirTensor B)
        (rMatrixOp.ofSeries k C (PowerSeries.C ∘ c) hC w) F ψ) ∧
    Hadic.IsUniversalRMatrix k (comul k C (PowerSeries.C ∘ c))
      (rMatrixOp.ofSeries k C (PowerSeries.C ∘ c) hC w) := by
  classical
  rcases subsingleton_or_nontrivial k with hk | hk
  · refine ⟨exists_isTwistPackage_of_subsingleton k C _ g _ _, ?_⟩
    have : Subsingleton k⟦X⟧ := Module.subsingleton k _
    have : Subsingleton (ofSeries k C (PowerSeries.C ∘ c)) :=
      Module.subsingleton k⟦X⟧ _
    have : Subsingleton (Hadic.completedTensor k (ofSeries k C (PowerSeries.C ∘ c))
        (ofSeries k C (PowerSeries.C ∘ c))) := Module.subsingleton k⟦X⟧ _
    rw [Subsingleton.elim (rMatrixOp.ofSeries k C (PowerSeries.C ∘ c) hC w) 1]
    exact Hadic.isUniversalRMatrix_one_of_surjective k (fun y => ⟨0, Subsingleton.elim _ _⟩) _
  have : Fintype C.Component := Fintype.ofFinite _
  have hcu : ∀ κ, IsUnit (c κ) := fun κ => by
    obtain ⟨i, rfl⟩ := C.component_surjective κ
    exact IsUnit.of_mul_eq_one (B (b.h i) (b.h i) * C.d i) (by rw [← hc i]; ring)
  -- the universal R-matrix
  have hUR : Hadic.IsUniversalRMatrix k (comul k C (PowerSeries.C ∘ c))
      (rMatrixOp.ofSeries k C (PowerSeries.C ∘ c) hC w) :=
    isUniversalRMatrix_rMatrixOp k C _ hC w fun κ =>
      UhB.isUniversalRMatrix_rMatrixOp_of_rat k C hC (hcu κ) w hRℚ
  refine ⟨?_, hUR⟩
  -- the blocks of `g` and the forms of the components
  obtain ⟨π, B', hπ, hπe, hπf, hπh, hbij, hsy, hin, hval, hcas, hsum⟩ :=
    b.exists_isBlockFamily_blockForm C hb hC B hB hsymm hinv C.component
      (fun i j hij => (C.component_eq_of_cartan_ne_zero (by rwa [hb] at hij)).symm)
      (fun κ => (hcu κ).unit) hc
  -- the twist packages of the components
  choose F ψκ hpkg _ _ hψH using fun κ =>
    UhB.exists_isTwistPackageOp_of_rat C hC b hb (B' κ) (hbij κ) (hsy κ) (hin κ) (c κ) (hval κ)
      (hcu κ) w hw hRℚ
  obtain ⟨ψ, -, hψ⟩ := exists_isTwistPackage (t := PowerSeries.C ∘ c) b.e b.f b.h b.sl2
    b.span_ef π hπ hπe hπf
    (fun κ i hi => by rw [hπh, if_neg hi]) (fun κ => LieAlgebra.casimirTensor (B' κ)) F ψκ
    (fun κ => UhB.rMatrixOp k C (PowerSeries.C (c κ)) hC w) (fun κ => (hpkg κ).coeff_zero)
    (fun κ => (hpkg κ).counit_twist) (fun κ => (hpkg κ).assoc) (fun κ => (hpkg κ).comul)
    (fun κ => (hpkg κ).rMatrix) hψH Finset.univ.toList (Finset.nodup_toList _)
    fun κ => Finset.mem_toList.2 (Finset.mem_univ κ)
  refine ⟨blockProdUnits hπ 2 F, ψ, ?_⟩
  rw [Finset.sum_congr rfl fun κ _ => hcas κ, hsum] at hψ
  rw [rMatrixOp_eq_list_prod k C _ hC w Finset.univ.toList (Finset.nodup_toList _)
    fun κ => Finset.mem_toList.2 (Finset.mem_univ κ)]
  exact hψ

end UhComp.ofSeries

end QuantumGroup
