/-
The coordinate ring of a connected reductive group given by its root datum.
-/
import Canon.QuantumGroup.ClassicalRepMonoidal
import Canon.Lemmas.QuantumGroup.ClassicalWeights
import Canon.Lemmas.Hopf.MatrixCoefficient
import Mathlib.Analysis.Complex.Basic

/-!
# The coordinate ring of a connected reductive group

The connected reductive group `G` of a root datum over `ℂ` has as representations the
finite-dimensional `U(𝔤)`-modules with weights in the weight lattice.  Their matrix coefficients
form a commutative Hopf algebra of linear functionals on `U(𝔤)`, the coordinate ring `O(G)`:
the product is the convolution product, the coproduct the transpose of the product of `U(𝔤)`.

* `ChainFactorization.ClassicalFunctions G`: the Hopf algebra `O(G)`.
* `ChainFactorization.ClassicalFunctions.coeff`: the coefficient `g ↦ φ (g v)`.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct WithConv

namespace ChainFactorization

open QuantumGroup QuantumGroup.ReductiveDatum QuantumGroup.ReductiveDatum.envelopingAlgebra

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ)

/-- A finite-dimensional representation of `U(𝔤)` is a representation of `G` when it is spanned
by vectors of weights in the weight lattice. -/
def isGroupRep : ObjectProperty (Hopf.FDRep ℂ (G.envelopingAlgebra ℂ)) :=
  fun M => ⨆ x : Λ, weightSpace G ℂ M.ρ x = ⊤

/-- A representation of `G` as an object of `Rep(G)`. -/
def toClassicalRep (M : Hopf.FDRep ℂ (G.envelopingAlgebra ℂ))
    (hM : ⨆ x : Λ, weightSpace G ℂ M.ρ x = ⊤) : ClassicalRep G ℂ where
  V := M.V
  ρ := M.ρ
  locallyFinite _ :=
    ⟨⊤, Submodule.mem_top, inferInstanceAs (Module.Finite ℂ (⊤ : Submodule ℂ M.V)), fun _ _ _ => Submodule.mem_top⟩
  iSup_weightSpace := hM

instance : (isGroupRep G).IsMonoidal where
  prop_unit := (ClassicalRep.trivial G ℂ).iSup_weightSpace
  prop_tensor M N hM hN :=
    ClassicalRep.iSup_weightSpace_tensor (toClassicalRep G M hM) (toClassicalRep G N hN)

theorem antipode_ι (x : G.lieAlgebra ℂ) :
    HopfAlgebra.antipode ℂ (ι G ℂ x) = -ι G ℂ x :=
  UniversalEnvelopingAlgebra.hopfAlgebra.antipode_ι ℂ (G.lieAlgebra ℂ) x

/-- The dual of a representation of `G` is one: a functional that kills all weight spaces but
that of `x` has weight `-x`. -/
theorem isGroupRep_dual (M : Hopf.FDRep ℂ (G.envelopingAlgebra ℂ)) (hM : isGroupRep G M) :
    isGroupRep G Mᘁ := by
  classical
  have hint : DirectSum.IsInternal (weightSpace G ℂ M.ρ) :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_weightSpace M.ρ) hM
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap (weightSpace G ℂ M.ρ)) hint
  let p : Λ → M.V →ₗ[ℂ] M.V := fun x => (weightSpace G ℂ M.ρ x).subtype ∘ₗ
    DirectSum.component ℂ Λ (fun y => weightSpace G ℂ M.ρ y) x ∘ₗ e.symm.toLinearMap
  have he : ∀ (y : Λ) (v : weightSpace G ℂ M.ρ y),
      e.symm (v : M.V) = DirectSum.lof ℂ Λ (fun y => weightSpace G ℂ M.ρ y) y v := fun y v =>
    e.symm_apply_eq.2 (DirectSum.coeLinearMap_of (weightSpace G ℂ M.ρ) y v).symm
  have hp : ∀ (x y : Λ), ∀ v ∈ weightSpace G ℂ M.ρ y, p x v = if y = x then v else 0 := by
    intro x y v hv
    simp only [p, LinearMap.comp_apply, LinearEquiv.coe_coe, he y ⟨v, hv⟩]
    by_cases h : y = x
    · subst h
      simp
    · simp [h, DirectSum.component.of]
  -- the functional `φ ∘ p x` has weight `-x`
  have hweight : ∀ (x : Λ) (φ : Module.Dual ℂ M.V),
      φ ∘ₗ p x ∈ weightSpace G ℂ (Hopf.dualRep M.ρ) (-x) := by
    intro x φ
    refine mem_weightSpace.2 fun μ => LinearMap.ext fun v => ?_
    have hv : v ∈ ⨆ y, weightSpace G ℂ M.ρ y := hM.symm ▸ Submodule.mem_top
    rw [Hopf.dualRep_apply_apply, antipode_ι, map_neg, LinearMap.neg_apply]
    induction hv using Submodule.iSup_induction' with
    | mem y v hv =>
      simp only [LinearMap.comp_apply, map_neg, mem_weightSpace.1 hv μ, map_smul, hp x y v hv,
        LinearMap.smul_apply, Int.cast_neg, smul_eq_mul]
      by_cases h : y = x
      · subst h
        simp
      · simp [h]
    | zero => simp
    | add v w _ _ h h' => simp only [map_add, neg_add, h, h']
  refine eq_top_iff.2 fun φ _ => ?_
  change φ ∈ ⨆ x, weightSpace G ℂ (Hopf.dualRep M.ρ) x
  obtain ⟨s, hs⟩ : ∃ s : Finset Λ, ∀ y ∉ s, weightSpace G ℂ M.ρ y = ⊥ := by
    have hfin := WellFoundedGT.finite_ne_bot_of_iSupIndep (iSupIndep_weightSpace M.ρ)
    exact ⟨hfin.toFinset, fun y hy => by simpa using hy⟩
  have hsum : φ = ∑ x ∈ s, φ ∘ₗ p x := by
    refine LinearMap.ext fun v => ?_
    have hv : v ∈ ⨆ y, weightSpace G ℂ M.ρ y := hM.symm ▸ Submodule.mem_top
    induction hv using Submodule.iSup_induction' with
    | mem y v hv =>
      simp only [LinearMap.sum_apply, LinearMap.comp_apply, hp _ y v hv]
      by_cases hy : y ∈ s
      · rw [Finset.sum_eq_single y (fun b _ hb => by simp [Ne.symm hb]) (fun h => absurd hy h)]
        simp
      · rw [hs y hy] at hv
        simp [(Submodule.mem_bot ℂ).1 hv]
    | zero => simp
    | add v w _ _ h h' => rw [map_add, map_add, h, h']
  rw [hsum]
  exact Submodule.sum_mem _ fun x _ => Submodule.mem_iSup_of_mem (-x) (hweight x φ)

/-- A finite-dimensional object of `Rep(G)` is a representation of `G`. -/
theorem isGroupRep_of_classicalRep (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V] :
    isGroupRep G ({ V := V.V, ρ := V.ρ } : Hopf.FDRep ℂ (G.envelopingAlgebra ℂ)) :=
  V.iSup_weightSpace

theorem envelopingAlgebra_isCocomm : Coalgebra.IsCocomm ℂ (G.envelopingAlgebra ℂ) := by
  refine ⟨?_⟩
  have h : (Algebra.TensorProduct.comm ℂ (G.envelopingAlgebra ℂ)
      (G.envelopingAlgebra ℂ)).toAlgHom.comp
        (Bialgebra.comulAlgHom ℂ (G.envelopingAlgebra ℂ)) =
      Bialgebra.comulAlgHom ℂ (G.envelopingAlgebra ℂ) := by
    refine AlgHom.ext_of_adjoin_eq_top (adjoin_range_ιLinear G ℂ) ?_
    rintro _ ⟨x, rfl⟩
    simp [ιLinear_apply, comul_ι, add_comm]
  exact LinearMap.ext fun a => DFunLike.congr_fun h a

/-- The **coordinate ring** `O(G)` of the connected reductive group `G` over `ℂ` of a root
datum.  For a connected reductive group of matrices with this root datum it is the Hopf algebra of
the regular functions on the group, by
`ChainFactorization.ClassicalFunctions.exists_algHom_groupFunctions`.  The commutative Hopf algebras
isomorphic to it are exactly the coordinate rings of the connected reductive groups with this root
datum, by `ChainFactorization.ClassicalFunctions.nonempty_bialgEquiv_iff_isReductive`.

It is the algebra, under convolution, of the linear functionals on `U(𝔤)` spanned by the matrix
coefficients `a ↦ φ (a v)` of the finite-dimensional representations of `G`, that is, of the
finite-dimensional `U(𝔤)`-modules with weights in the weight lattice.  It is a commutative Hopf
algebra.

See more: standard textbooks
Convention: `G` is recovered from its Lie algebra and weight lattice through its representations, with Hopf structure transposed from `U(𝔤)`; connectedness makes the functionals determine the functions. -/
def ClassicalFunctions : Type _ :=
  Hopf.FDRep.coeffSubalgebra (isGroupRep G)

namespace ClassicalFunctions

/-- The ring structure of `O(G)`: the pointwise product of functions, which is the convolution
product of functionals on `U(𝔤)`. With it `O(G)` is the coordinate ring of the connected reductive
group with the given root datum:
`ChainFactorization.ClassicalFunctions.nonempty_bialgEquiv_iff_isReductive`.

See more: standard textbooks -/
@[implicit_reducible]
def commRing : CommRing (ClassicalFunctions G) :=
  { (inferInstance : Ring (Hopf.FDRep.coeffSubalgebra (isGroupRep G))) with
    mul_comm := fun a b => by
      have := envelopingAlgebra_isCocomm G
      exact Subtype.ext (mul_comm (a.1 : WithConv (G.envelopingAlgebra ℂ →ₗ[ℂ] ℂ)) b.1) }

instance : CommRing (ClassicalFunctions G) := commRing G

/-- The Hopf algebra structure of `O(G)`: the transpose of that of `U(𝔤)`. For a connected reductive
group of matrices with this root datum it has the only coproduct that is the transpose of the
product of the group: `ChainFactorization.ClassicalFunctions.exists_eq_hopfAlgebra_iff`. With it
`O(G)` is isomorphic, as a Hopf algebra, to the coordinate rings of the connected reductive groups
with the given root datum, and to no other commutative Hopf algebra
(`ChainFactorization.ClassicalFunctions.nonempty_bialgEquiv_iff_isReductive`).

See more: standard textbooks -/
@[implicit_reducible]
def hopfAlgebra : HopfAlgebra ℂ (ClassicalFunctions G) :=
  Hopf.DualSubalgebra.hopfAlgebra (Hopf.FDRep.coeffSubalgebra (isGroupRep G))
    (Hopf.FDRep.isClosed_coeffSubalgebra (isGroupRep_dual G))

instance : HopfAlgebra ℂ (ClassicalFunctions G) := hopfAlgebra G

variable {G}

/-- The function `g ↦ φ (g v)` on `G`: the matrix coefficient of a finite-dimensional object of
`Rep(G)` at a vector `v` and a functional `φ`.  For a group of matrices with the root datum it is
this function on the group itself, by
`ChainFactorization.ClassicalFunctions.exists_algHom_groupFunctions`.

See more: standard textbooks -/
def coeff (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V] (v : V.V) (φ : Module.Dual ℂ V.V) :
    ClassicalFunctions G :=
  ⟨toConv (Hopf.FDRep.coeff ({ V := V.V, ρ := V.ρ } : Hopf.FDRep ℂ (G.envelopingAlgebra ℂ)) v φ),
    Hopf.FDRep.toConv_coeff_mem_coeffSpan
      (M := ({ V := V.V, ρ := V.ρ } : Hopf.FDRep ℂ (G.envelopingAlgebra ℂ)))
      (isGroupRep_of_classicalRep G V) v φ⟩

end ClassicalFunctions

end ChainFactorization

end
