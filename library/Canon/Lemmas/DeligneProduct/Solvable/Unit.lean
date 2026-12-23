import Canon.Lemmas.DeligneProduct.Solvable.Defs
import Canon.Lemmas.Bimod.Fusion
import Canon.Lemmas.DeligneProduct.Solvable.Fusion
import Canon.Lemmas.DeligneProduct.Solvable.Frobenius
import Canon.Lemmas.DeligneProduct.Solvable.HomEquiv
import Mathlib.LinearAlgebra.Trace

/-!
# The unit bimodule over the external product of two algebras, and fusion

* `TensorCat.deligneBimod_unit`: the functor `(M, N) ↦ T (M, N)` carries the pair of unit
  bimodules `(B, B')` to the unit bimodule `T (B, B')`; the two bimodules have the same
  underlying object and the same actions (`TensorCat.deligneBimod_obj_one`).
* `TensorCat.isFusion_bimodCat_deligneMon`: the bimodules over `T (B, B')` form a fusion
  category when those over `B` and over `B'` do: the endomorphisms of the unit bimodule are
  the tensor product of two lines, hence a line.
-/

universe w v v₁ v₂ u₁ u₂ u₃

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory MonObj

namespace TensorCat

section Unit

variable {C : Type u₁} [Category.{v} C] [MonoidalCategory C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {D : Type u₂} [Category.{v} D] [MonoidalCategory D] [HasCoequalizers D]
  [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {E : Type u₃} [Category.{v} E] [MonoidalCategory E] [HasCoequalizers E]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  (T : C × D ⥤ E) [T.Monoidal] (B : Mon C) (B' : Mon D)

/-- The image of the pair of unit bimodules is the unit bimodule, on the nose: both are the
object `T (B, B')` with the two actions `μ ≫ T (μ_B, μ_B')`. -/
theorem deligneBimod_obj_one :
    (deligneBimod T B B').obj (𝟙_ (BimodCatB B), 𝟙_ (BimodCatB B')) =
      𝟙_ (BimodCatB (deligneMon T B B')) :=
  rfl

/-- The image of the pair of unit bimodules is the unit bimodule. -/
theorem deligneBimod_unit :
    Nonempty ((deligneBimod T B B').obj (𝟙_ (BimodCatB B), 𝟙_ (BimodCatB B')) ≅
      𝟙_ (BimodCatB (deligneMon T B B'))) :=
  ⟨eqToIso (deligneBimod_obj_one T B B')⟩

end Unit

section Line

variable {k : Type w} [Field k] {R : Type v} [Ring R] [Algebra k R]

/-- An algebra over a field whose structure map is bijective has dimension one. -/
theorem finrank_eq_one_of_bijective_algebraMap (h : Function.Bijective (algebraMap k R)) :
    Module.finrank k R = 1 := by
  rw [← (LinearEquiv.ofBijective (Algebra.linearMap k R) h).finrank_eq, Module.finrank_self]

/-- The structure map of an algebra of dimension one over a field is bijective. -/
theorem bijective_algebraMap_of_finrank_eq_one (h : Module.finrank k R = 1) :
    Function.Bijective (algebraMap k R) := by
  have hpos : 0 < Module.finrank k R := by rw [h]; exact Nat.one_pos
  have : Nontrivial R := Module.nontrivial_of_finrank_pos (R := k) hpos
  have : Module.Finite k R := Module.finite_of_finrank_pos hpos
  have hinj : Function.Injective (Algebra.linearMap k R) := (algebraMap k R).injective
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [h, Module.finrank_self])).1 hinj⟩

end Line

section Fusion

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D] [HasCoequalizers D]
  [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [MonoidalPreadditive E] [MonoidalLinear k E] [HasCoequalizers E]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  (T : C × D ⥤ E) [T.Monoidal] (B : Mon C) (B' : Mon D)

/-- The bimodules over `T (B, B')` form a fusion category. -/
theorem isFusion_bimodCat_deligneMon [IsAlgClosed k] [IsFusion k C] [IsFusion k D]
    [IsFusion k E] (hT : IsDeligneProduct k T) (hB : IsSpecialFrobenius B.X)
    (hB' : IsSpecialFrobenius B'.X) (hfB : IsFusion k (BimodCatB B))
    (hfB' : IsFusion k (BimodCatB B')) : IsFusion k (BimodCatB (deligneMon T B B')) := by
  refine BimodCatB.isFusion k (deligneMon T B B') (isSpecialFrobenius_deligneMon T B B' hB hB')
    (bijective_algebraMap_of_finrank_eq_one ?_)
  obtain ⟨e, -⟩ := deligneBimod_exists_homEquiv T B B' hT (𝟙_ (BimodCatB B))
    (𝟙_ (BimodCatB B)) (𝟙_ (BimodCatB B')) (𝟙_ (BimodCatB B'))
  have h1 : Module.finrank k (End (𝟙_ (BimodCatB B))) = 1 :=
    finrank_eq_one_of_bijective_algebraMap hfB.unit_end
  have h2 : Module.finrank k (End (𝟙_ (BimodCatB B'))) = 1 :=
    finrank_eq_one_of_bijective_algebraMap hfB'.unit_end
  have h : Module.finrank k (End (𝟙_ (BimodCatB B))) *
        Module.finrank k (End (𝟙_ (BimodCatB B'))) =
      Module.finrank k (End (𝟙_ (BimodCatB (deligneMon T B B')))) :=
    (Module.finrank_tensorProduct (R := k) (S := k)).symm.trans e.finrank_eq
  rw [← h, h1, h2]

end Fusion

end TensorCat
