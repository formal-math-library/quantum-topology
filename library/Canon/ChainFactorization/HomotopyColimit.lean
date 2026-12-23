/-
Homotopy colimits of diagrams of chain complexes over a preorder.
-/
import Mathlib.Algebra.Homology.HomologicalBicomplex
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex

/-!
# Homotopy colimits over a preorder

For a diagram `F` of chain complexes on a preorder, the homotopy colimit has one copy of
`F x₀` for each weakly increasing sequence `x₀ ≤ ⋯ ≤ xₘ`, shifted up by `m`; its differential
combines that of `F x₀` with the alternating sum of the faces, the face omitting `x₀` being
followed by the map `F x₀ → F x₁`.

## Main definitions

* `ChainFactorization.sequenceObject F`: the simplicial object of sequences.
* `ChainFactorization.hocolim F`: the homotopy colimit.
* `ChainFactorization.hocolim.ι F σ q h`: the inclusion of the copy of `F x₀` at a sequence `σ`.
-/

open CategoryTheory Limits

universe v u

noncomputable section

namespace ChainFactorization

variable {P : Type} [Preorder P]

section Simplicial

variable {A : Type u} [Category.{v} A] [∀ J : Type, HasColimitsOfShape (Discrete J) A]

/-- The simplicial object that has, in degree `m`, one copy of `F x₀` for each sequence
`x₀ ≤ ⋯ ≤ xₘ`. -/
def sequenceObject (F : P ⥤ A) : SimplicialObject A where
  obj n := ∐ fun σ : Fin (n.unop.len + 1) →o P => F.obj (σ 0)
  map θ := Sigma.desc fun σ => F.map (homOfLE (σ.monotone (Fin.zero_le _))) ≫
    Sigma.ι (fun τ => F.obj (τ 0)) (σ.comp θ.unop.toOrderHom)
  map_id n := by
    refine Sigma.hom_ext _ _ fun σ => ?_
    rw [Sigma.ι_desc, Category.comp_id]
    exact (congrArg (· ≫ _) (F.map_id (σ 0))).trans (Category.id_comp _)
  map_comp θ θ' := by
    refine Sigma.hom_ext _ _ fun σ => ?_
    rw [Sigma.ι_desc, Sigma.ι_desc_assoc]
    erw [Category.assoc, Sigma.ι_desc, ← Functor.map_comp_assoc]
    rfl

end Simplicial

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [∀ J : Type, HasColimitsOfShape (Discrete J) C]

/-- The **homotopy colimit** of a diagram `F` of chain complexes on a preorder: the sum over all
`m` and all sequences `x₀ ≤ ⋯ ≤ xₘ` of `F x₀` shifted up by `m`, with differential sending `a`
of degree `q` at such a sequence to `∂a + (-1)^q (g a at d₀ + Σ_{j>0} (-1)^j a at dⱼ)`, where `g`
is the map `F x₀ → F x₁` and `dⱼ` omits `xⱼ`.

See more: morrison-walker-blob-complex p.73
Convention: any functor on a preorder, in the source the one on the decompositions of a manifold; sequences may repeat a term, as in the nerve; the source's usual homotopy colimit, not its local variant. -/
def hocolim (F : P ⥤ ChainComplex C ℕ) : ChainComplex C ℕ :=
  (HomologicalComplex₂.flip
    ((AlgebraicTopology.alternatingFaceMapComplex _).obj (sequenceObject F))).total
    (ComplexShape.down ℕ)

/-- The inclusion of the degree `q` part of the copy of `F x₀` at the sequence
`σ = (x₀ ≤ ⋯ ≤ xₘ)`; it lands in degree `q + m`. -/
def hocolim.ι (F : P ⥤ ChainComplex C ℕ) {m : ℕ} (σ : Fin (m + 1) →o P) (q : ℕ) {n : ℕ}
    (h : q + m = n) : (F.obj (σ 0)).X q ⟶ (hocolim F).X n :=
  (Sigma.ι (fun τ : Fin ((SimplexCategory.mk m).len + 1) →o P => F.obj (τ 0)) σ).f q ≫
    (HomologicalComplex₂.flip
      ((AlgebraicTopology.alternatingFaceMapComplex _).obj (sequenceObject F))).ιTotal
      (ComplexShape.down ℕ) q m n h

end ChainFactorization

end
