import Canon.AlgebraicGeometry.DModule.Holonomic.Derived
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.RingTheory.Finiteness.Cardinality

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace DerivedCategory

namespace HolonomicDerivedSanity

universe w w' v u

/-- The complex `⋯ → M → M → ⋯` with `M` in every degree and zero differentials. -/
def constComplex {R : Type u} [Ring R] (M : ModuleCat.{u} R) :
    CochainComplex (ModuleCat.{u} R) ℤ where
  X _ := M
  d _ _ := 0

section Generic

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- An object of `P` placed in degree `n` lies in `D^b_P(C)` (`P` containing `0`, closed under
isomorphisms): its only nonzero cohomology is `H^n = M`. -/
theorem boundedWith_single (P : ObjectProperty C) [P.ContainsZero] [P.IsClosedUnderIsomorphisms]
    (M : C) (hM : P M) (n : ℤ) : boundedWith P ((singleFunctor C n).obj M) := by
  refine ⟨⟨⟨n, inferInstance⟩, ⟨n, inferInstance⟩⟩, fun i => ?_⟩
  rcases lt_trichotomy i n with hi | rfl | hi
  · exact P.prop_of_isZero (isZero_of_isGE _ n i hi)
  · exact P.prop_of_iso ((singleFunctorCompHomologyFunctorIso C _).app M).symm hM
  · exact P.prop_of_isZero (isZero_of_isLE _ n i hi)

end Generic

section Rat

local instance : HasDerivedCategory (ModuleCat.{0} ℚ) := HasDerivedCategory.standard _

/-- Finite-dimensional `ℚ`-vector spaces. -/
abbrev finiteRat : ObjectProperty (ModuleCat.{0} ℚ) := fun M => Module.Finite ℚ M

/-- `ℚ` in degree `0` lies in `D^b_fg(ℚ)`: bounded, with finite-dimensional cohomology. -/
theorem boundedWith_finiteRat_single :
    boundedWith finiteRat ((singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)) := by
  refine ⟨⟨⟨0, inferInstance⟩, ⟨0, inferInstance⟩⟩, fun i => ?_⟩
  rcases lt_trichotomy i 0 with hi | rfl | hi
  · have := ModuleCat.isZero_iff_subsingleton.1 (isZero_of_isGE
      ((singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)) 0 i hi)
    exact Module.Finite.of_finite
  · exact Module.Finite.equiv (M := ModuleCat.of ℚ ℚ)
      ((singleFunctorCompHomologyFunctorIso _ 0).app (ModuleCat.of ℚ ℚ)).toLinearEquiv.symm
  · have := ModuleCat.isZero_iff_subsingleton.1 (isZero_of_isLE
      ((singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)) 0 i hi)
    exact Module.Finite.of_finite

/-- `ℚ^(ℕ)` in degree `-1` is not in `D^b_fg(ℚ)`: its `H^{-1}` is infinite-dimensional. -/
theorem not_boundedWith_finiteRat_single_free :
    ¬ boundedWith finiteRat
      ((singleFunctor (ModuleCat.{0} ℚ) (-1)).obj (ModuleCat.of ℚ (ℕ →₀ ℚ))) := by
  rintro ⟨-, h⟩
  have : Module.Finite ℚ ((homologyFunctor (ModuleCat.{0} ℚ) (-1)).obj
      ((singleFunctor (ModuleCat.{0} ℚ) (-1)).obj (ModuleCat.of ℚ (ℕ →₀ ℚ)))) := h (-1)
  have hF : Module.Finite ℚ (ℕ →₀ ℚ) :=
    Module.Finite.equiv (M := (homologyFunctor (ModuleCat.{0} ℚ) (-1)).obj
        ((singleFunctor (ModuleCat.{0} ℚ) (-1)).obj (ModuleCat.of ℚ (ℕ →₀ ℚ))))
      ((singleFunctorCompHomologyFunctorIso _ (-1)).app (ModuleCat.of ℚ (ℕ →₀ ℚ))).toLinearEquiv
  exact Module.not_finite_of_infinite_basis Finsupp.basisSingleOne hF

/-- The complex with `ℚ` in every degree and zero differentials has finite-dimensional cohomology
in every degree but is not in `D^b_fg(ℚ)`: it is unbounded below. -/
theorem not_boundedWith_finiteRat_constComplex :
    ¬ boundedWith finiteRat (Q.obj (constComplex (ModuleCat.of ℚ ℚ))) := by
  rintro ⟨⟨⟨n, hn⟩, -⟩, -⟩
  have : (constComplex (ModuleCat.of ℚ ℚ)).IsGE n := (isGE_Q_obj_iff _ n).1 hn
  have hz := ((constComplex (ModuleCat.of ℚ ℚ)).exactAt_of_isGE n (n - 1)).isZero_homology
  have e := ((constComplex (ModuleCat.of ℚ ℚ)).isoHomologyπ (n - 1 - 1) (n - 1)
      (by simp) rfl).symm ≪≫ (constComplex (ModuleCat.of ℚ ℚ)).iCyclesIso (n - 1) n (by simp) rfl
  exact not_subsingleton ℚ ((ModuleCat.isZero_iff_subsingleton).1 (hz.of_iso e.symm))

end Rat

section Sheaf

variable {X : TopCat.{u}} (𝒜 : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
  [HasDerivedCategory.{w} (SheafOfModules.{u} 𝒜)]

/-- Every cohomology sheaf of an object of `D^b_coh(𝒜)` is locally finitely generated. -/
theorem derivedBoundedCoh_homology_isFiniteType (K : DerivedCategory (SheafOfModules.{u} 𝒜))
    (hK : SheafOfModules.derivedBoundedCoh 𝒜 K) (i : ℤ) :
    ((homologyFunctor _ i).obj K).IsFiniteType := by
  have : ((homologyFunctor _ i).obj K).IsFinitePresentation := hK.2 i
  infer_instance

/-- Every cohomology sheaf of an object of `D^b_coh(𝒜)` is quasi-coherent. -/
theorem derivedBoundedCoh_homology_isQuasicoherent (K : DerivedCategory (SheafOfModules.{u} 𝒜))
    (hK : SheafOfModules.derivedBoundedCoh 𝒜 K) (i : ℤ) :
    ((homologyFunctor _ i).obj K).IsQuasicoherent := by
  have : ((homologyFunctor _ i).obj K).IsFinitePresentation := hK.2 i
  infer_instance

/-- `D^b_hol(𝒜) ⊆ D^b_coh(𝒜)`: complexes with holonomic cohomology have coherent cohomology. -/
theorem derivedBounded_le_derivedBoundedCoh (H : SheafOfModules.HolonomicClass 𝒜) :
    H.derivedBounded ≤ SheafOfModules.derivedBoundedCoh 𝒜 := by
  intro K hK
  exact ⟨hK.1, fun i => H.le_coherent _ (hK.2 i)⟩

/-- The zero complex lies in `D^b_hol(𝒜)`, for every holonomic class (the zero class included):
it is bounded (`IsGE 0`, `IsLE 0`) and its cohomology sheaves are zero, hence holonomic. -/
theorem derivedBounded_of_isZero (H : SheafOfModules.HolonomicClass 𝒜)
    (K : DerivedCategory (SheafOfModules.{u} 𝒜)) (hK : IsZero K) : H.derivedBounded K := by
  have := H.containsZero
  have := H.isClosedUnderIsomorphisms
  have hZ (i : ℤ) : IsZero ((homologyFunctor _ i).obj K) := (homologyFunctor _ i).map_isZero hK
  exact ⟨⟨⟨0, (isGE_iff K 0).2 fun i _ => hZ i⟩, ⟨0, (isLE_iff K 0).2 fun i _ => hZ i⟩⟩,
    fun i => H.hol.prop_of_isZero (hZ i)⟩

/-- A holonomic module placed in degree `n` lies in `D^b_hol(𝒜)`. -/
theorem derivedBounded_single (H : SheafOfModules.HolonomicClass 𝒜)
    (M : SheafOfModules.{u} 𝒜) (hM : H.hol M) (n : ℤ) :
    H.derivedBounded ((singleFunctor _ n).obj M) := by
  have := H.containsZero
  have := H.isClosedUnderIsomorphisms
  exact boundedWith_single H.hol M hM n

end Sheaf

section Comparison

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  (P : ObjectProperty C) [P.ContainsZero] [P.IsClosedUnderIsomorphisms]
  [P.IsClosedUnderKernels] [P.IsClosedUnderCokernels] [P.IsClosedUnderFiniteProducts]
  [HasDerivedCategory.{w'} P.FullSubcategory]

/-- `Ψ` sends `M[n]`, `M` in `P`, to `M[n]` in `D(C)`. -/
theorem boundedComparison_single (M : P.FullSubcategory) (n : ℤ) :
    Nonempty (((boundedComparison P).obj ⟨(singleFunctor _ n).obj M,
      ⟨⟨n, inferInstance⟩, ⟨n, inferInstance⟩⟩⟩).obj ≅ (singleFunctor C n).obj M.obj) := by
  have := fun {X Y : P.FullSubcategory} (f : X ⟶ Y) ↦ P.preservesKernels_ι f
  have := fun {X Y : P.FullSubcategory} (f : X ⟶ Y) ↦ P.preservesCokernels_ι f
  have : PreservesFiniteLimits P.ι := Functor.preservesFiniteLimits_of_preservesKernels _
  have : PreservesFiniteColimits P.ι := Functor.preservesFiniteColimits_of_preservesCokernels _
  exact ⟨(P.ι.mapDerivedCategorySingleFunctor n).app M⟩

/-- `Ψ` commutes with cohomology: `H^i(Ψ K) ≅ H^i(K)` (computed in `P`, viewed in `C`). -/
theorem boundedComparison_homology (K : Bounded P.FullSubcategory) (i : ℤ) :
    Nonempty ((homologyFunctor C i).obj ((boundedComparison P).obj K).obj ≅
      P.ι.obj ((homologyFunctor _ i).obj K.obj)) := by
  have := fun {X Y : P.FullSubcategory} (f : X ⟶ Y) ↦ P.preservesKernels_ι f
  have := fun {X Y : P.FullSubcategory} (f : X ⟶ Y) ↦ P.preservesCokernels_ι f
  have : PreservesFiniteLimits P.ι := Functor.preservesFiniteLimits_of_preservesKernels _
  have : PreservesFiniteColimits P.ι := Functor.preservesFiniteColimits_of_preservesCokernels _
  let L := (Q (C := P.FullSubcategory)).objPreimage K.obj
  exact ⟨(homologyFunctor C i).mapIso (P.ι.mapDerivedCategory.mapIso
      (Q.objObjPreimageIso K.obj).symm ≪≫ P.ι.mapDerivedCategoryFactors.app L) ≪≫
    (homologyFunctorFactors C i).app ((P.ι.mapHomologicalComplex _).obj L) ≪≫
    (L.sc i).mapHomologyIso P.ι ≪≫ P.ι.mapIso ((homologyFunctorFactors _ i).app L).symm ≪≫
    P.ι.mapIso ((homologyFunctor _ i).mapIso (Q.objObjPreimageIso K.obj))⟩

end Comparison

section Duality

/-- `n ↦ c - n`, a contravariant functor on `(ℤ, ≤)` (a ⸢duality⸣). -/
def negDual (c : ℤ) : ℤᵒᵖ ⥤ ℤ where
  obj n := c - unop n
  map f := homOfLE (sub_le_sub_left (leOfHom f.unop) c)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- `n ↦ n + c` on `(ℤ, ≤)`. -/
def shiftBy (c : ℤ) : ℤ ⥤ ℤ :=
  Monotone.functor (f := fun n => n + c) fun a b h => show a + c ≤ b + c by omega

/-- With `𝔻₁ n = 1 - n`, `F n = n + 5`, `𝔻₂ n = -n`: `𝔻₂(F(𝔻₁ 0)) = -((1 - 0) + 5) = -6`. -/
theorem dualConj_obj_int : (Functor.dualConj (negDual 1) (negDual 0) (shiftBy 5)).obj 0 = -6 := by
  show (0 : ℤ) - ((1 - 0) + 5) = -6
  norm_num

/-- For `φ = id` and an involutive duality, `φ_! = id`: `𝔻(𝔻 7) = 7` for `𝔻 n = -n`. -/
theorem dualConj_id_obj_int : (Functor.dualConj (negDual 0) (negDual 0) (𝟭 ℤ)).obj 7 = 7 := by
  show (0 : ℤ) - (0 - 7) = 7
  norm_num

/-- On even integers, with `𝔻 n = -n` and `F n = n + 2`: the restricted functor sends `4` to
`-((-4) + 2) = 2`. -/
theorem dualConjLift_obj_int :
    ((Functor.dualConjLift (fun n : ℤ => Even n) (fun n : ℤ => Even n) (negDual 0) (negDual 0)
      (shiftBy 2) (fun K ⟨r, hr⟩ => ⟨-r, by show (0 : ℤ) - K = -r + -r; omega⟩)
      (fun K ⟨r, hr⟩ => ⟨r + 1, by show K + 2 = r + 1 + (r + 1); omega⟩)
      (fun K ⟨r, hr⟩ => ⟨-r, by show (0 : ℤ) - K = -r + -r; omega⟩)).obj
        ⟨4, 2, by norm_num⟩).obj = 2 := by
  show (0 : ℤ) - ((0 - 4) + 2) = 2
  norm_num

/-- Bernstein's composition law `(φψ)_! ≅ φ_! ψ_!` (and `(φψ)^* ≅ ψ^* φ^*`) for the conjugates,
under an involutive middle duality `𝔻₂ ∘ 𝔻₂ ≅ id`: `(𝔻₃ G 𝔻₂) ∘ (𝔻₂ F 𝔻₁) ≅ 𝔻₃ (G ∘ F) 𝔻₁`.
The hypothesis is explicit because `dualConj` does not require its dualities to be involutive. -/
theorem dualConj_comp {C₁ C₂ C₃ : Type*} [Category C₁] [Category C₂] [Category C₃]
    (𝔻₁ : C₁ᵒᵖ ⥤ C₁) (𝔻₂ : C₂ᵒᵖ ⥤ C₂) (𝔻₃ : C₃ᵒᵖ ⥤ C₃) (F : C₁ ⥤ C₂) (G : C₂ ⥤ C₃)
    (e : 𝔻₂ ⋙ 𝔻₂.rightOp ≅ 𝟭 C₂ᵒᵖ) :
    Nonempty (Functor.dualConj 𝔻₁ 𝔻₂ F ⋙ Functor.dualConj 𝔻₂ 𝔻₃ G ≅
      Functor.dualConj 𝔻₁ 𝔻₃ (F ⋙ G)) :=
  ⟨Functor.isoWhiskerLeft (𝔻₁.rightOp ⋙ F.op)
    (Functor.isoWhiskerRight e (G.op ⋙ 𝔻₃) ≪≫ Functor.leftUnitor _)⟩

end Duality

end HolonomicDerivedSanity

