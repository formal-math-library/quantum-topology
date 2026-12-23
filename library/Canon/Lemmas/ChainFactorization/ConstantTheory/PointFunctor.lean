/-
The functor that counts the points of chains between open boundary types.
-/
import Canon.ChainFactorization.OpenCategory
import Canon.Lemmas.ChainFactorization.ConstantTheory.PointCount
import Canon.Lemmas.ChainFactorization.OnePointModules

/-!
# Counting points is a functor

For `d = 0` the count of the cells of dimension zero is multiplicative for the composition and the
disjoint union of chains between open boundary types, and it vanishes on boundaries. So it is a
symmetric monoidal dg functor to the category with one object and endomorphisms `ℚ`.

* `ChainFactorization.openComp_count`, `ChainFactorization.union_count`,
  `ChainFactorization.relabel_count`, `ChainFactorization.boundary_count`: the rules of the count.
* `ChainFactorization.pointFunctor`, `ChainFactorization.isHSplit_pointFunctor`: the functor.
-/

universe u

noncomputable section

namespace ChainFactorization

open CategoryTheory DGSymmetricMonoidalCategory
open CellList (boundaryChain glueChain)

section Count

variable {K : Type u} [Field K] [CharZero K] {L : Type u}

/-- The count of a composite is the product of the counts. -/
theorem openComp_count {a b c : Open K 0 L} (φ : a ⟶ b) (ψ : b ⟶ c) :
    pointChainCount K _ _ (φ ≫ ψ).hom =
      pointChainCount K _ _ φ.hom * pointChainCount K _ _ ψ.hom := by
  show pointChainCount K _ _ (glueChain K 0 _ _ _ φ.hom ψ.hom) = _
  refine DFunLike.congr_fun
    (f := pointChainCount K _ _ ∘ₗ glueChain K 0 _ _ _ φ.hom)
    (g := pointChainCount K a.obj.boundary b.obj.boundary φ.hom • pointChainCount K _ _)
    (surfaceChains_ext fun r hr => ?_) ψ.hom
  refine DFunLike.congr_fun
    (f := pointChainCount K _ _ ∘ₗ (glueChain K 0 _ _ _).flip (chainClass K 0 r))
    (g := LinearMap.smulRight (pointChainCount K a.obj.boundary b.obj.boundary)
      (pointChainCount K b.obj.boundary c.obj.boundary (chainClass K 0 r)))
    (surfaceChains_ext fun l hl => ?_) φ.hom
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.smulRight_apply, smul_eq_mul,
    glueChain_chainClass hl hr, pointChainCount_glueSum b.property hl hr,
    pointChainCount_chainClass hl, pointChainCount_chainClass hr]

/-- The count of a disjoint union is the product of the counts. -/
theorem union_count {α α' β β' : OpenClosedBoundary L} (f : SurfaceChains K 0 α α')
    (g : SurfaceChains K 0 β β') :
    pointChainCount K _ _ (CellList.unionChains K 0 α α' β β' f g) =
      pointChainCount K _ _ f * pointChainCount K _ _ g := by
  refine DFunLike.congr_fun (f := pointChainCount K _ _ ∘ₗ CellList.unionChains K 0 α α' β β' f)
    (g := pointChainCount K α α' f • pointChainCount K β β') (surfaceChains_ext fun r hr => ?_) g
  refine DFunLike.congr_fun
    (f := pointChainCount K _ _ ∘ₗ (CellList.unionChains K 0 α α' β β').flip (chainClass K 0 r))
    (g := LinearMap.smulRight (pointChainCount K α α')
      (pointChainCount K β β' (chainClass K 0 r)))
    (surfaceChains_ext fun l hl => ?_) f
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.smulRight_apply, smul_eq_mul,
    CellList.unionChains_chainClass, pointChainCount_chainClass (hl.disjointUnion hr),
    pointChainCount_chainClass hl, pointChainCount_chainClass hr,
    pointWeight_add hl hr (CellList.degree_disjointUnion l r 0)]

/-- Strips and thin annuli count one. -/
theorem relabel_count {α β : OpenClosedBoundary L} (e : BoundaryIso α β) :
    pointChainCount K α β (surfaceRelabel K 0 e) = 1 := by
  rw [surfaceRelabel, pointChainCount_chainClass (isNodal_relabelling_iso e), pointWeight,
    CellList.degree_relabelling, if_pos rfl]

/-- A boundary counts zero. -/
theorem boundary_count {a b : Open K 0 L} (φ : a ⟶ b) :
    pointChainCount K _ _ (ChainDGCategory.d (R := K) a b φ).hom = 0 := by
  show pointChainCount K _ _ (boundaryChain K 0 _ _ φ.hom) = 0
  refine DFunLike.congr_fun (f := pointChainCount K _ _ ∘ₗ boundaryChain K 0 _ _) (g := 0)
    (surfaceChains_ext fun l hl => ?_) φ.hom
  rw [LinearMap.comp_apply, boundaryChain_chainClass hl,
    pointChainCount_boundarySum b.property hl, LinearMap.zero_apply]

end Count

variable (L : Type)

/-- Every open boundary type goes to the one object, and a chain to its count. -/
def pointFunctor : DGSymmetricMonoidalFunctor ℚ (Open ℚ 0 L) OnePoint where
  obj _ := .pt
  map {X Y} φ := (pointChainCount ℚ X.obj.boundary Y.obj.boundary φ.hom : ℚ)
  map_id X := relabel_count (K := ℚ) (BoundaryIso.refl X.obj.boundary)
  map_comp φ ψ := openComp_count φ ψ
  map_add φ ψ := map_add (pointChainCount ℚ _ _) φ.hom ψ.hom
  map_smul c φ := map_smul (pointChainCount ℚ _ _) c φ.hom
  map_mem {X Y n φ} h := OnePoint.mem_deg.2 (or_iff_not_imp_left.2 fun hn =>
    pointChainCount_of_ne hn h)
  map_d φ := boundary_count φ
  μ _ _ := (1 : ℚ)
  μ_mem _ _ := ⟨OnePoint.mem_deg.2 (Or.inl rfl), rfl⟩
  μ_natural φ ψ := by
    show (pointChainCount ℚ _ _ φ.hom * pointChainCount ℚ _ _ ψ.hom * 1 : ℚ) =
      1 * pointChainCount ℚ _ _ (CellList.unionChains ℚ 0 _ _ _ _ φ.hom ψ.hom)
    rw [union_count, mul_one, one_mul]
  associativity X Y Z := by
    show (1 * 1 * (1 * pointChainCount ℚ _ _ (surfaceRelabel ℚ 0
      (BoundaryIso.assoc X.obj.boundary Y.obj.boundary Z.obj.boundary))) : ℚ) = 1 * (1 * 1 * 1)
    rw [relabel_count]
    norm_num
  symmetry X Y := by
    show (1 * 1 : ℚ) = 1 * pointChainCount ℚ _ _ (surfaceRelabel ℚ 0
      (BoundaryIso.swap X.obj.boundary Y.obj.boundary))
    rw [relabel_count]

/-- The functor that counts points is h-split: its comparison maps are identities. -/
theorem isHSplit_pointFunctor : (pointFunctor L).IsHSplit := fun _ _ =>
  show IsIso ((CategoryTheory.Quotient.functor (ChainDGCategory.zeroBoundaryRel OnePoint)).map
      (𝟙 (⟨.pt⟩ : ChainDGCategory.ZeroCycleCategory OnePoint))) by
    rw [CategoryTheory.Functor.map_id]
    infer_instance

end ChainFactorization

end
