import Canon.AlgebraicTopology.SingularHomology.LongExactSequence
import Mathlib.Algebra.Homology.ConcreteCategory
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

universe u

noncomputable section

open CategoryTheory Limits

namespace SingularHomology.LongExactSequence.Sanity

variable (R : Type u) [CommRing R]

/-- The identity map of a pair induces the identity on `H_n(X, A; R)`. -/
theorem singularHomologyMap_id (P : TopPair.{u}) (n : ℕ) :
    TopPair.singularHomologyMap R (𝟙 P) n = 𝟙 _ := by
  rw [TopPair.singularHomologyMap, ← HomologicalComplex.homologyMap_id]
  congr 1
  apply coequalizer.hom_ext
  simp only [coequalizer_as_cokernel, MorphismProperty.Comma.id_hom, Comma.id_left,
    CategoryTheory.Functor.map_id, Comma.id_right, cokernel.map_id, Category.comp_id]

/-- For a map of pairs `f : (X, A) → (Y, B)`, the induced map on relative homology commutes
with the maps `H_n(X) → H_n(X, A)` and `H_n(Y) → H_n(Y, B)`. So `f_*` is the map induced by
the chain map `f_♯`. -/
theorem homologyMap_π_comp_singularHomologyMap {P Q : TopPair.{u}} (f : P ⟶ Q) (n : ℕ) :
    HomologicalComplex.homologyMap (cokernel.π ((TopCat.singularChainComplex R).map P.map)) n ≫
        TopPair.singularHomologyMap R f n =
      (TopCat.singularHomology R n).map f.hom.right ≫
        HomologicalComplex.homologyMap (cokernel.π ((TopCat.singularChainComplex R).map Q.map))
          n := by
  rw [TopPair.singularHomologyMap, ← HomologicalComplex.homologyMap_comp, cokernel.π_desc]
  exact HomologicalComplex.homologyMap_comp _ _ n

/-- Hatcher's description of `∂`. Let `α ∈ S_{n+1}(X)` be a chain whose boundary is the image
of a chain `β` of `A`. Then `∂` sends the class of the relative cycle `[α]` in `H_{n+1}(X, A)`
to the class of the cycle `β` in `H_n(A)`. There is no sign. -/
theorem singularHomologyδ_apply (P : TopPair.{u}) (n : ℕ)
    (x₃ : (forget₂ (ModuleCat.{u} R) Ab).obj ((P.singularChainComplex R).X (n + 1)))
    (hx₃ : (forget₂ (ModuleCat.{u} R) Ab).map ((P.singularChainComplex R).d (n + 1) n) x₃ = 0)
    (x₂ : (forget₂ (ModuleCat.{u} R) Ab).obj
      (((TopCat.singularChainComplex R).obj P.fst).X (n + 1)))
    (hx₂ : (forget₂ (ModuleCat.{u} R) Ab).map
      ((cokernel.π ((TopCat.singularChainComplex R).map P.map)).f (n + 1)) x₂ = x₃)
    (x₁ : (forget₂ (ModuleCat.{u} R) Ab).obj (((TopCat.singularChainComplex R).obj P.snd).X n))
    (hx₁ : (forget₂ (ModuleCat.{u} R) Ab).map (((TopCat.singularChainComplex R).map P.map).f n)
        x₁ = (forget₂ (ModuleCat.{u} R) Ab).map
          (((TopCat.singularChainComplex R).obj P.fst).d (n + 1) n) x₂)
    (k : ℕ) (hk : (ComplexShape.down ℕ).next n = k)
    (hd : (forget₂ (ModuleCat.{u} R) Ab).map
      (((TopCat.singularChainComplex R).obj P.snd).d n k) x₁ = 0) :
    (forget₂ (ModuleCat.{u} R) Ab).map (TopPair.singularHomologyδ R P n)
        ((forget₂ (ModuleCat.{u} R) Ab).map ((P.singularChainComplex R).homologyπ (n + 1))
          ((P.singularChainComplex R).cyclesMk x₃ n (ChainComplex.next_nat_succ n) hx₃)) =
      (forget₂ (ModuleCat.{u} R) Ab).map
        (((TopCat.singularChainComplex R).obj P.snd).homologyπ n)
        (((TopCat.singularChainComplex R).obj P.snd).cyclesMk x₁ k hk hd) := by
  have : Mono P.map := (TopCat.mono_iff_injective _).2 P.isEmbedding_map.injective
  exact (ShortComplex.ShortExact.mk'
    (S := ShortComplex.mk _ _ (cokernel.condition ((TopCat.singularChainComplex R).map P.map)))
    (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)) inferInstance
    inferInstance).δ_apply (n + 1) n rfl x₃ hx₃ x₂ hx₂ x₁ hx₁ k hk

/-- Naturality of `∂` in maps of pairs: for `f : (X, A) → (Y, B)`, `∂ ∘ f_* = (f|_A)_* ∘ ∂` as
maps `H_{n+1}(X, A; R) → H_n(B; R)`. -/
theorem singularHomologyMap_comp_singularHomologyδ {P Q : TopPair.{u}} (f : P ⟶ Q) (n : ℕ) :
    TopPair.singularHomologyMap R f (n + 1) ≫ TopPair.singularHomologyδ R Q n =
      TopPair.singularHomologyδ R P n ≫ (TopCat.singularHomology R n).map f.hom.left := by
  have : Mono P.map := (TopCat.mono_iff_injective _).2 P.isEmbedding_map.injective
  have : Mono Q.map := (TopCat.mono_iff_injective _).2 Q.isEmbedding_map.injective
  let S := TopCat.singularChainComplex R
  let φ : ShortComplex.mk _ _ (cokernel.condition (S.map P.map)) ⟶
      ShortComplex.mk _ _ (cokernel.condition (S.map Q.map)) :=
    { τ₁ := S.map f.hom.left
      τ₂ := S.map f.hom.right
      τ₃ := cokernel.map _ _ (S.map f.hom.left) (S.map f.hom.right)
        (by rw [← Functor.map_comp, ← Functor.map_comp, TopPair.Hom.w])
      comm₁₂ := by
        dsimp
        rw [← Functor.map_comp, ← Functor.map_comp, TopPair.Hom.w]
      comm₂₃ := by simp only [cokernel.π_desc] }
  exact (HomologicalComplex.HomologySequence.δ_naturality φ
    (ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _))
      inferInstance inferInstance)
    (ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _))
      inferInstance inferInstance) (n + 1) n rfl).symm

/-- Exactness at `H_n(A)`: a class of `H_n(A; R)` that dies in `H_n(X; R)` is the boundary
`∂` of a class of `H_{n+1}(X, A; R)`. -/
theorem exists_singularHomologyδ_eq_of_map_eq_zero (P : TopPair.{u}) (n : ℕ)
    (x : ((TopCat.singularHomology R n).obj P.snd))
    (hx : ((TopCat.singularHomology R n).map P.map).hom x = 0) :
    ∃ y, (TopPair.singularHomologyδ R P n).hom y = x := by
  have : Mono P.map := (TopCat.mono_iff_injective _).2 P.isEmbedding_map.injective
  exact (ShortComplex.moduleCat_exact_iff _).1 ((ShortComplex.ShortExact.mk'
    (S := ShortComplex.mk _ _ (cokernel.condition ((TopCat.singularChainComplex R).map P.map)))
    (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)) inferInstance
    inferInstance).homology_exact₁ (n + 1) n rfl) x hx

/-- Exactness at `H_{n+1}(X, A)`, composite half: `H_{n+1}(X; R) → H_{n+1}(X, A; R) → H_n(A; R)`
is zero. -/
theorem homologyMap_π_comp_singularHomologyδ (P : TopPair.{u}) (n : ℕ) :
    HomologicalComplex.homologyMap (cokernel.π ((TopCat.singularChainComplex R).map P.map))
        (n + 1) ≫ TopPair.singularHomologyδ R P n = 0 := by
  have : Mono P.map := (TopCat.mono_iff_injective _).2 P.isEmbedding_map.injective
  exact (ShortComplex.ShortExact.mk'
    (S := ShortComplex.mk _ _ (cokernel.condition ((TopCat.singularChainComplex R).map P.map)))
    (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)) inferInstance
    inferInstance).comp_δ (n + 1) n rfl

/-- Exactness at `H_{n+1}(X, A)`, kernel half: a class of `H_{n+1}(X, A; R)` killed by `∂` comes
from a class of `H_{n+1}(X; R)`. -/
theorem exists_homologyMap_π_eq_of_singularHomologyδ_eq_zero (P : TopPair.{u}) (n : ℕ)
    (y : P.singularHomology R (n + 1)) (hy : (TopPair.singularHomologyδ R P n).hom y = 0) :
    ∃ z, (HomologicalComplex.homologyMap
      (cokernel.π ((TopCat.singularChainComplex R).map P.map)) (n + 1)).hom z = y := by
  have : Mono P.map := (TopCat.mono_iff_injective _).2 P.isEmbedding_map.injective
  exact (ShortComplex.moduleCat_exact_iff _).1 ((ShortComplex.ShortExact.mk'
    (S := ShortComplex.mk _ _ (cokernel.condition ((TopCat.singularChainComplex R).map P.map)))
    (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)) inferInstance
    inferInstance).homology_exact₃ (n + 1) n rfl) y hy

/-- Degenerate case: for the pair `(X, ∅)`, `∂ : H_{n+1}(X, ∅; R) → H_n(∅; R)` is zero, because
`S_n(∅; R) = 0` (there is no singular simplex in the empty space). -/
theorem singularHomologyδ_ofTopCat (X : TopCat.{u}) (n : ℕ) :
    TopPair.singularHomologyδ R (TopPair.ofTopCat X) n = 0 :=
  (ShortComplex.isZero_homology_of_isZero_X₂ _ ((IsZero.iff_id_eq_zero _).2
    (SSet.chainComplex_hom_ext fun x ↦
      PEmpty.elim ((TopCat.toSSetObjEquiv _ _ x) (stdSimplex.vertex 0))))).eq_of_tgt _ _

end SingularHomology.LongExactSequence.Sanity
