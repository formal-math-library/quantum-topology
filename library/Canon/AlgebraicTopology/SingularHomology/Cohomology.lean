import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.Quotient.Defs


open CategoryTheory Opposite Simplicial

universe u

namespace AlgebraicTopology

variable (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] [Module R M] (X : TopCat.{u})

noncomputable def singularCochainObject : CosimplicialObject (ModuleCat.{u} R) where
  obj n := ModuleCat.of R ((TopCat.toSSet.obj X).obj (op n) → M)
  map f := ModuleCat.ofHom (LinearMap.funLeft R M ((TopCat.toSSet.obj X).map f.op))
  map_id n := by
    ext c σ
    simp only [op_id, CategoryTheory.Functor.map_id, ConcreteCategory.hom_ofHom,
      LinearMap.funLeft_apply, id_apply, ModuleCat.hom_id, LinearMap.id_coe, id_eq]
  map_comp f g := by
    ext c σ
    simp only [op_comp, Functor.map_comp, ConcreteCategory.hom_ofHom, LinearMap.funLeft_apply,
      comp_apply, ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply]

noncomputable def singularCochainCoboundary (n : ℕ) :
    ((TopCat.toSSet.obj X) _⦋n⦌ → M) →ₗ[R] ((TopCat.toSSet.obj X) _⦋n + 1⦌ → M) :=
  (-1 : ℤ) ^ n • ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
    LinearMap.funLeft R M ((TopCat.toSSet.obj X).map (SimplexCategory.δ i).op)

noncomputable def singularCochainComplex : CochainComplex (ModuleCat.{u} R) ℕ :=
  CochainComplex.of (fun n => (singularCochainObject R M X).obj ⦋n⦌)
    (fun n => ModuleCat.ofHom (singularCochainCoboundary R M X n)) (fun n => by
      have h : ∀ k, ModuleCat.ofHom (singularCochainCoboundary R M X k) = (-1 : ℤ) ^ k •
          AlternatingCofaceMapComplex.objD (singularCochainObject R M X) k := fun k => by
        ext1
        change singularCochainCoboundary R M X k = (-1 : ℤ) ^ k •
          (AlternatingCofaceMapComplex.objD (singularCochainObject R M X) k).hom
        rw [AlternatingCofaceMapComplex.objD, ModuleCat.hom_sum]
        rfl
      rw [h, h, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
        AlternatingCofaceMapComplex.d_squared, smul_zero, smul_zero])

noncomputable def singularCocycles (n : ℕ) : Submodule R ((TopCat.toSSet.obj X) _⦋n⦌ → M) :=
  LinearMap.ker (singularCochainCoboundary R M X n)

noncomputable def singularCoboundaries (n : ℕ) : Submodule R ((TopCat.toSSet.obj X) _⦋n⦌ → M) :=
  match n with
  | 0 => ⊥
  | m + 1 => LinearMap.range (singularCochainCoboundary R M X m)

abbrev singularCohomology (n : ℕ) : Type u :=
  singularCocycles R M X n ⧸ (singularCoboundaries R M X n).comap (singularCocycles R M X n).subtype

noncomputable def relativeSingularCochains (𝒜 : Set (Set X)) (n : ℕ) :
    Submodule R ((TopCat.toSSet.obj X) _⦋n⦌ → M) :=
  ⨅ (σ) (_ : ∃ A ∈ 𝒜, Set.range (X.toSSetObjEquiv _ σ) ⊆ A), LinearMap.ker (LinearMap.proj σ)

noncomputable def relativeSingularCocycles (𝒜 : Set (Set X)) (n : ℕ) :
    Submodule R ((TopCat.toSSet.obj X) _⦋n⦌ → M) :=
  relativeSingularCochains R M X 𝒜 n ⊓ singularCocycles R M X n

noncomputable def relativeSingularCoboundaries (𝒜 : Set (Set X)) (n : ℕ) :
    Submodule R ((TopCat.toSSet.obj X) _⦋n⦌ → M) :=
  match n with
  | 0 => ⊥
  | m + 1 => (relativeSingularCochains R M X 𝒜 m).map (singularCochainCoboundary R M X m)

abbrev relativeSingularCohomology (𝒜 : Set (Set X)) (n : ℕ) : Type u :=
  relativeSingularCocycles R M X 𝒜 n ⧸
    (relativeSingularCoboundaries R M X 𝒜 n).comap (relativeSingularCocycles R M X 𝒜 n).subtype

variable {X} in
noncomputable def relativeSingularCohomologyMap {Y : TopCat.{u}} (f : X ⟶ Y) {A : Set X}
    {B : Set Y} (hf : Set.MapsTo f A B) (n : ℕ) :
    relativeSingularCohomology R M Y {B} n →ₗ[R] relativeSingularCohomology R M X {A} n := by
  let φ := fun k => LinearMap.funLeft R M ((TopCat.toSSet.map f).app (op ⦋k⦌))
  have hδ : ∀ k c, singularCochainCoboundary R M X k (φ k c) =
      φ (k + 1) (singularCochainCoboundary R M Y k c) := fun k c => by
    ext σ
    simp only [φ, singularCochainCoboundary, LinearMap.smul_apply, LinearMap.sum_apply,
      Finset.sum_apply, LinearMap.funLeft_apply, Pi.smul_apply, NatTrans.naturality_apply]
  have hP : ∀ k c, c ∈ relativeSingularCochains R M Y {B} k →
      φ k c ∈ relativeSingularCochains R M X {A} k := fun k c hc => by
    simp only [relativeSingularCochains, Submodule.mem_iInf, LinearMap.mem_ker,
      LinearMap.proj_apply, Set.mem_singleton_iff, exists_eq_left] at hc ⊢
    exact fun σ hσ => hc _ (by rintro _ ⟨z, rfl⟩; exact hf (hσ ⟨z, rfl⟩))
  refine Submodule.mapQ _ _ ((φ n).restrict (p := relativeSingularCocycles R M Y {B} n)
    (q := relativeSingularCocycles R M X {A} n) fun c hc => ⟨hP n c hc.1, ?_⟩) ?_
  · exact LinearMap.mem_ker.2 (by rw [hδ, LinearMap.mem_ker.1 hc.2, map_zero])
  · rintro ⟨x, hx⟩ hB
    cases n with
    | zero =>
      have hx0 : x = 0 := (Submodule.mem_bot R).1 (show x ∈ (⊥ : Submodule R _) from hB)
      show φ 0 x ∈ (⊥ : Submodule R _)
      rw [hx0, map_zero]
      exact Submodule.zero_mem _
    | succ m =>
      obtain ⟨c, hc, rfl⟩ := hB
      exact ⟨φ m c, hP m c hc, hδ m c⟩

noncomputable def singularCupProduct {A : Type u} [Ring A] {p q : ℕ}
    (a : (TopCat.toSSet.obj X) _⦋p⦌ → A) (b : (TopCat.toSSet.obj X) _⦋q⦌ → A) :
    (TopCat.toSSet.obj X) _⦋p + q⦌ → A := fun σ =>
  a ((TopCat.toSSet.obj X).map (SimplexCategory.subinterval 0 p (by omega)).op σ) *
    b ((TopCat.toSSet.obj X).map (SimplexCategory.subinterval p q le_rfl).op σ)

end AlgebraicTopology
