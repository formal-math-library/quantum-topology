/-
Points of a `Γ`-object of composite algebras and their first algebras.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.PowerAtOne
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Membership.EquivalentValues
import Canon.TensorCat.TC.Presentation.MoritaTC

/-!
# Points of a `Γ`-object of composite algebras and their first algebras

At a multi-index with no maps between algebras, a point of the `Γ`-object of composite algebras in
rows is an algebra, and its component is determined by its first algebra up to equivalence over
`N(Fin_*)`.  In the row at `(0, …, 0)` every map equivalent to the first algebra of a point is the
first algebra of a point in the same component.

## Main results

* `ComparisonTheorems.TCPresentation.π₀_mk_eq_of_firstAlgebra`
* `ComparisonTheorems.TCPresentation.exists_firstAlgebra_eq`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp
open InfinityCat HigherCat HigherCat.Bridge

namespace ComparisonTheorems.TCPresentation

variable {n m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}}
  {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)} {ι : Y ⟶ rowsAmbient 𝒱 n}
  {K : Fin (n + 1 + m) → SimplexCategory}

/-- The first algebra of a chain of no maps is the value of its algebra. -/
theorem firstAlgebra_constMaps
    (x : (rowAlg π n (1 : ℕ) ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K))
      ((dropFunctor (n + 1) m).obj K) : SSet.{u}) _⦋0⦌) :
    firstAlgebra (K := K) ((constMaps _ _).app _ ((rowAlgIncl π (1 : ℕ) _ _).app _ x)) =
      powerValue x.1 := by
  let O := NDelta.over.{u} ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K))
  have h₁ : ((homVertexEquiv _ _).symm ((constMaps (SSet.stdSimplex.{u}.obj
      ((takeFunctor (n + 1) m).obj K (Fin.last n))) ((ihom O).obj (rowBase 𝒱 n (1 : ℕ)
        ((dropFunctor (n + 1) m).obj K)))).app _ ((rowAlgIncl π (1 : ℕ) _ _).app _ x))).app
          (op ⦋0⦌) (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)) =
      (rowAlgIncl π (1 : ℕ) _ _).app _ x := by
    rw [← HigherCat.Bridge.evalAt_app_vertex, evalAt_app_constMaps]
  have h₂ : (homVertexEquiv O _).symm ((rowAlgIncl π (1 : ℕ) _ _).app _ x) =
      (homVertexEquiv O _).symm x.1 ≫ (deltaPower _ n (1 : ℕ)).ι :=
    homVertexEquiv_symm_ihom_map _ _
  have h₃ := comp_lift_const_uncurry (gammaIdentity.{u} (1 : ℕ))
    (((homVertexEquiv O _).symm x.1 ≫ (deltaPower _ n (1 : ℕ)).ι) ≫ fst _ _) (𝟙 _)
    (((homVertexEquiv O _).symm x.1 ≫ (deltaPower _ n (1 : ℕ)).ι) ≫ fst _ _) (𝟙 _) (by simp)
  rw [Category.comp_id, Category.assoc, Category.assoc] at h₃
  refine Eq.trans ?_ h₃.symm
  refine congrArg (fun z => lift (SSet.const (gammaIdentity.{u} (1 : ℕ))) (𝟙 O) ≫
    MonoidalClosed.uncurry (z ≫ fst _ _)) ?_
  exact (congrArg (homVertexEquiv O _).symm h₁).trans h₂

/-- An isomorphism is surjective on vertices. -/
theorem exists_app_eq_of_iso {A B : SSet.{u}} (θ : A ≅ B) (b : B _⦋0⦌) :
    ∃ a, θ.hom.app _ a = b :=
  ⟨θ.inv.app _ b, ConcreteCategory.congr_hom (NatTrans.congr_app θ.inv_hom_id _) b⟩

/-- In a space identified with a core, points with equivalent images lie in one component. -/
theorem π₀_mk_eq_of_edge {A X : SSet.{u}} [Quasicategory X] {θ : A ≅ (core X : SSet.{u})}
    {y y' : A _⦋0⦌} {f : Edge (θ.hom.app _ y).1 (θ.hom.app _ y').1} (hf : IsEquivalenceEdge_o f) :
    SSet.π₀.mk y = SSet.π₀.mk y' := by
  have hmem : f.edge ∈ (core X).obj (op ⦋1⦌) :=
    (Published3.Links.Quasicategory.core_eq (X := X)).le _
      (SSet.edge_mem_core (isEquivalenceEdge_of_edge_eq (e := f) rfl hf))
  have h : SSet.π₀.mk (θ.hom.app _ y) = SSet.π₀.mk (θ.hom.app _ y') :=
    SSet.π₀.sound (X := (core X : SSet.{u})) (Edge.mk ⟨f.edge, hmem⟩ (Subtype.ext f.src_eq)
      (Subtype.ext f.tgt_eq))
  have e : ∀ z : A _⦋0⦌, θ.inv.app _ (θ.hom.app _ z) = z := fun z =>
    ConcreteCategory.congr_hom (NatTrans.congr_app θ.hom_inv_id _) z
  have h' := congrArg (SSet.mapπ₀ θ.inv) h
  rwa [SSet.mapπ₀_mk, SSet.mapπ₀_mk, e, e] at h'

variable (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l)) (hι : IsAlgRowsEmbedding π ι)
  (hj : (takeFunctor (n + 1) m).obj K (Fin.last n) = ⦋0⦌)

/-- The shape of the algebras at a multi-index. -/
noncomputable abbrev levelShape (n m : ℕ) (K : Fin (n + 1 + m) → SimplexCategory) : SSet.{u} :=
  NDelta.over.{u} ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K))

include hπ hι hj

/-- The first algebra of a point lies over the cut map. -/
theorem firstAlgebra_comp (y : ((Y.obj (1 : ℕ)).obj (op K)) _⦋0⦌) :
    firstAlgebra (((ι.app (1 : ℕ)).app (op K)).app _ y) ≫ π.app _ =
      NDelta.overProj.{u} _ ≫ NDelta.cut.{u} n := by
  obtain ⟨θ, hθ⟩ := exists_iso_core_rowAlg (hι (1 : ℕ) K).1 (hι (1 : ℕ) K).2 hj
  have hx : firstAlgebra (((ι.app (1 : ℕ)).app (op K)).app _ y) =
      powerValue (θ.hom.app _ y).1.1 := by
    rw [← hθ]
    exact firstAlgebra_constMaps (θ.hom.app _ y).1
  rw [hx, ← lift_const_comp_gammaBase]
  exact powerValue_comp (hπ (op ((dropFunctor (n + 1) m).obj K))).1
    ((Subcomplex.homOfLE (rowAlg_le_rowHom π (1 : ℕ) _ _)).app _ (θ.hom.app _ y).1)

/-- Points whose first algebras are equivalent over the base lie in one component. -/
theorem π₀_mk_eq_of_firstAlgebra {y y' : ((Y.obj (1 : ℕ)).obj (op K)) _⦋0⦌}
    {h : levelShape.{u} n m K ⊗ Δ[1] ⟶ 𝒱.obj (op ((dropFunctor (n + 1) m).obj K))}
    (h₀ : ι₀ ≫ h = firstAlgebra (((ι.app (1 : ℕ)).app (op K)).app _ y))
    (h₁ : ι₁ ≫ h = firstAlgebra (((ι.app (1 : ℕ)).app (op K)).app _ y'))
    (hb : h ≫ π.app _ = fst _ _ ≫ ι₀ ≫ h ≫ π.app _)
    (he : ∀ x : (levelShape.{u} n m K) _⦋0⦌, IsEquivalenceEdge_o
      (Edge.mk' (h.app _ ((levelShape.{u} n m K).σ 0 x, stdSimplex.objEquiv.symm (𝟙 _))))) :
    SSet.π₀.mk y = SSet.π₀.mk y' := by
  obtain ⟨θ, hθ⟩ := exists_iso_core_rowAlg (hι (1 : ℕ) K).1 (hι (1 : ℕ) K).2 hj
  have := quasicategory_rowAlg hπ (1 : ℕ) ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K))
    ((dropFunctor (n + 1) m).obj K)
  have hx : ∀ z, firstAlgebra (((ι.app (1 : ℕ)).app (op K)).app _ z) =
      powerValue (θ.hom.app _ z).1.1 := fun z => by
    rw [← hθ]
    exact firstAlgebra_constMaps (θ.hom.app _ z).1
  have hq := (hπ (op ((dropFunctor (n + 1) m).obj K))).1
  have hv := powerValue_comp hq
    ((Subcomplex.homOfLE (rowAlg_le_rowHom π (1 : ℕ) _ _)).app _ (θ.hom.app _ y).1)
  have hb' : h ≫ π.app _ = fst _ _ ≫ valueBase (1 : ℕ) _ := by
    rw [hb, ← Category.assoc ι₀, h₀, hx]
    exact congrArg (fst _ _ ≫ ·) hv
  obtain ⟨g, hg⟩ := exists_equivalenceEdge_of_powerValue hq hb' he
    (x := (Subcomplex.homOfLE (rowAlg_le_rowHom π (1 : ℕ) _ _)).app _ (θ.hom.app _ y).1)
    (x' := (Subcomplex.homOfLE (rowAlg_le_rowHom π (1 : ℕ) _ _)).app _ (θ.hom.app _ y').1)
    (h₀.trans (hx y)) (h₁.trans (hx y'))
  obtain ⟨f, hf⟩ := exists_equivalenceEdge_rowAlg hg
  exact π₀_mk_eq_of_edge hf

/-- A map equivalent over the base to the first algebra of a point, in the row at `(0, …, 0)`, is
the first algebra of a point in the same component. -/
theorem exists_firstAlgebra_eq (hl : (dropFunctor (n + 1) m).obj K = zeroIndex m)
    {y : ((Y.obj (1 : ℕ)).obj (op K)) _⦋0⦌}
    {h : levelShape.{u} n m K ⊗ Δ[1] ⟶ 𝒱.obj (op ((dropFunctor (n + 1) m).obj K))}
    (h₀ : ι₀ ≫ h = firstAlgebra (((ι.app (1 : ℕ)).app (op K)).app _ y))
    (hb : h ≫ π.app _ = fst _ _ ≫ ι₀ ≫ h ≫ π.app _)
    (he : ∀ x : (levelShape.{u} n m K) _⦋0⦌, IsEquivalenceEdge_o
      (Edge.mk' (h.app _ ((levelShape.{u} n m K).σ 0 x, stdSimplex.objEquiv.symm (𝟙 _))))) :
    ∃ y', SSet.π₀.mk y = SSet.π₀.mk y' ∧
      firstAlgebra (((ι.app (1 : ℕ)).app (op K)).app _ y') = ι₁ ≫ h := by
  obtain ⟨θ, hθ⟩ := exists_iso_core_rowAlg (hι (1 : ℕ) K).1 (hι (1 : ℕ) K).2 hj
  have hx : ∀ z, firstAlgebra (((ι.app (1 : ℕ)).app (op K)).app _ z) =
      powerValue (θ.hom.app _ z).1.1 := fun z => by
    rw [← hθ]
    exact firstAlgebra_constMaps (θ.hom.app _ z).1
  have hq := (hπ (op ((dropFunctor (n + 1) m).obj K))).1
  let x := (Subcomplex.homOfLE (rowAlg_le_rowHom π (1 : ℕ) _ _)).app _ (θ.hom.app _ y).1
  have hb' : h ≫ π.app _ = fst _ _ ≫ valueBase (1 : ℕ) _ := by
    rw [hb, ← Category.assoc ι₀, h₀, hx]
    exact congrArg (fst _ _ ≫ ·) (powerValue_comp hq x)
  obtain ⟨x', hx'⟩ := exists_powerValue_eq hq (a := ι₁ ≫ h) (by
    rw [Category.assoc, hb', ι₁_fst_assoc])
  obtain ⟨g, hg⟩ := exists_equivalenceEdge_of_powerValue hq (x := x) hb' he (h₀.trans (hx y))
    hx'.symm
  have hmem := mem_rowAlg_of_edge hπ hl hg (θ.hom.app _ y).1.2
  obtain ⟨y', hy'⟩ := exists_app_eq_of_iso θ ⟨⟨x'.1, hmem⟩, vertex_mem_core _ _⟩
  have hv : firstAlgebra (((ι.app (1 : ℕ)).app (op K)).app _ y') = ι₁ ≫ h := by
    rw [hx, hy']
    exact hx'
  exact ⟨y', π₀_mk_eq_of_firstAlgebra hπ hι hj h₀ hv.symm hb he, hv⟩

end ComparisonTheorems.TCPresentation
