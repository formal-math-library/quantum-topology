/-
Membership of families of chains of maps in the spaces of algebras.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.Values
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Membership.FirstAlgebra

/-!
# Families in the spaces of algebras

A family, indexed by a simplicial set `L`, of chains of maps over the base into the first power of a
row is a family in the `Γ`-object of composite algebras as soon as its vertices are algebras and the
values of its edges at the identity of `⟨1⟩` are equivalences.

## Main results

* `ComparisonTheorems.TCPresentation.exists_level_family`
* `ComparisonTheorems.TCPresentation.exists_power_family`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp
open InfinityCat HigherCat HigherCat.Bridge

namespace ComparisonTheorems.TCPresentation

section General

variable {O J L V : SSet.{u}}

/-- Every map of three variables is one of a family of maps of maps. -/
theorem exists_totalMap_eq (F : (O ⊗ J) ⊗ L ⟶ V) :
    ∃ f : L ⟶ (ihom J).obj ((ihom O).obj V), totalMap f = F :=
  ⟨MonoidalClosed.curry (MonoidalClosed.curry ((α_ O J L).inv ≫ F)), by
    rw [totalMap, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry,
      Iso.hom_inv_id_assoc]⟩

/-- The value at a vertex of a family of chains of maps. -/
theorem evalVertex_uncurry (x : L ⟶ (ihom J).obj ((ihom O).obj V)) (o : O _⦋0⦌) (j : J _⦋0⦌)
    (e : L _⦋1⦌) :
    (Canon.evalVertex o V).app _ ((MonoidalClosed.uncurry x).app _ (J.σ 0 j, e)) =
      (totalMap x).app _ ((O ⊗ J).σ 0 (o, j), e) := by
  have h := congrArg (fun φ : J ⊗ L ⟶ V => φ.app (op ⦋1⦌) (J.σ 0 j, e))
    (Canon.comp_evalVertex (MonoidalClosed.uncurry x) o)
  refine h.trans ?_
  exact congrArg (fun z => (MonoidalClosed.uncurry (MonoidalClosed.uncurry x)).app (op ⦋1⦌)
    ((z, (J.σ 0 j, e)) : (O ⊗ J ⊗ L : SSet.{u}) _⦋1⦌)) (const_app_one o (A := J ⊗ L) (J.σ 0 j, e))

/-- The maps over the base are the families of maps that lie over it. -/
theorem range_le_overHom_iff {n : ℕ} {t : O ⟶ NDelta.{u} n} {p : V ⟶ NDelta.{u} n}
    {y : L ⟶ (ihom O).obj V} :
    Subcomplex.range y ≤ overHom t p ↔ MonoidalClosed.uncurry y ≫ p = fst _ _ ≫ t := by
  have h : y ≫ (ihom O).map p = SSet.const (homVertexEquiv O _ t) ↔
      MonoidalClosed.uncurry y ≫ p = fst _ _ ≫ t := by
    rw [← Monadicity.curry_fst_eq_const, ← MonoidalClosed.uncurry_natural_right,
      MonoidalClosed.eq_curry_iff]
  refine ⟨fun hy => h.1 ?_, fun hy => range_le_fibre _ _ _ (h.2 hy)⟩
  rw [← Subcomplex.lift_ι y hy, Category.assoc, fibre_ι_comp, comp_const]

/-- The value of a restriction of a map to simplicial subsets. -/
theorem app_val_of_comp_eq {E : O.Subcomplex} {F : V.Subcomplex} {e : (E : SSet.{u}) ⟶ F}
    {ψ : O ⟶ V} (h : e ≫ F.ι = E.ι ≫ ψ) {d : SimplexCategoryᵒᵖ} (r : (E : SSet.{u}).obj d) :
    (e.app d r).1 = ψ.app d r.1 :=
  congrArg (fun φ : (E : SSet.{u}) ⟶ V => φ.app d r) h

/-- An edge of the maps over the base is an equivalence if its values at vertices are. -/
theorem isEquivalenceEdge_fibre {S : SSet.{u}} [Quasicategory S] {q : V ⟶ S} [InnerFibration q]
    {b : O ⟶ S} (f : (fibre ((ihom O).map q) (homVertexEquiv O S b) : SSet.{u}) _⦋1⦌)
    (h : ∀ x : O _⦋0⦌, IsEquivalenceEdge_o (Edge.mk' ((Canon.evalVertex x V).app _ f.1))) :
    IsEquivalenceEdge_o (Edge.mk' f) := by
  have := quasicategory_of_innerFibration q
  have hF : Quasicategory (fibre ((ihom O).map q) (homVertexEquiv O S b) : SSet.{u}) :=
    quasicategory_fibre _ _
  exact isEquivalenceEdge_of_fibre (F := (ihom O).map q) hasEquivalenceHornLifts
    (fibre_ι_comp _ _) (fun u hu => ⟨Subcomplex.lift u (range_le_fibre _ _ _ hu),
      Subcomplex.lift_ι _ _⟩) _ ((isEquivalenceEdge_iff_evalVertex _).2 h)

end General

section Power

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} {n : ℕ} {k : SegalGamma} {I : Fin n → SimplexCategory}

/-- The evaluation of a power at the identity of `⟨k⟩`. -/
noncomputable abbrev powerEval (q : V ⟶ NFin.{u}) (n : ℕ) (k : SegalGamma) :
    (deltaPower q n k : SSet.{u}) ⟶ V :=
  (deltaPower q n k).ι ≫ fst _ _ ≫ evalAt (gammaIdentity k) V

/-- An edge of maps over the base into a power is an equivalence if its values are. -/
theorem isEquivalenceEdge_of_powerEval (hq : IsCoCartesianFibration q)
    {r : (overHom (NDelta.overProj.{u} I) (deltaPower.proj q n k) : SSet.{u}) _⦋1⦌}
    (h : ∀ x : (NDelta.over.{u} I) _⦋0⦌, IsEquivalenceEdge_o (Edge.mk' ((Canon.evalVertex x V).app _
      (((ihom (NDelta.over.{u} I)).map (powerEval q n k)).app _ r.1)))) :
    IsEquivalenceEdge_o (Edge.mk' r) := by
  have := hq.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  obtain ⟨e, hrlp, heι⟩ := exists_rlp_overHom_value hq k I
  refine isEquivalenceEdge_of_rlp hrlp ?_
  refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' (e.app _ r)) rfl ?_
  refine isEquivalenceEdge_fibre _ fun x => ?_
  rw [app_val_of_comp_eq heι r]
  exact h x

end Power

section Rows

variable {n m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}}
  (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l))

include hπ in
/-- An edge of the algebras of a row is an equivalence if its values are. -/
theorem isEquivalenceEdge_rowAlg {k : SegalGamma} {I : Fin n → SimplexCategory}
    {l : Fin m → SimplexCategory} {r : (rowAlg π n k I l : SSet.{u}) _⦋1⦌}
    (h : ∀ x : (NDelta.over.{u} I) _⦋0⦌, IsEquivalenceEdge_o (Edge.mk' ((Canon.evalVertex x _).app _
      (((ihom (NDelta.over.{u} I)).map (powerEval (π.app (op l)) n k)).app _ r.1)))) :
    IsEquivalenceEdge_o (Edge.mk' r) := by
  let r' : (rowHom π n k I l : SSet.{u}) _⦋1⦌ :=
    (Subcomplex.homOfLE (rowAlg_le_rowHom π k I l)).app _ r
  have hr' : IsEquivalenceEdge_o (Edge.mk' r') := isEquivalenceEdge_of_powerEval (hπ (op l)).1 h
  have h' : IsEquivalenceEdge_o (Edge.mk' ((rowAlgIso π n k I l).hom.app _ r)) :=
    isEquivalenceEdge_fullSubcomplex _ (isEquivalenceEdge_of_edge_eq (e := Edge.mk' r') rfl hr')
  exact isEquivalenceEdge_of_edge_eq rfl (isEquivalenceEdge_mk'_app h' (rowAlgIso π n k I l).inv)

variable {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)} {ι : Y ⟶ rowsAmbient 𝒱 n}
  (hι : IsAlgRowsEmbedding π ι) {K : Fin (n + 1 + m) → SimplexCategory} {L : SSet.{u}}

/-- The first power of the row at a multi-index. -/
noncomputable abbrev levelPower (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}) (n : ℕ)
    (K : Fin (n + 1 + m) → SimplexCategory) :
    (rowBase 𝒱 n (1 : ℕ) ((dropFunctor (n + 1) m).obj K)).Subcomplex :=
  deltaPower (π.app (op ((dropFunctor (n + 1) m).obj K))) n (1 : ℕ)

/-- The maps of chains to the first power of the row at a multi-index. -/
noncomputable abbrev levelChains (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}) (n : ℕ)
    (K : Fin (n + 1 + m) → SimplexCategory) : SSet.{u} :=
  (ihom (SSet.stdSimplex.{u}.obj ((takeFunctor (n + 1) m).obj K (Fin.last n)))).obj
    ((ihom (NDelta.over.{u} ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K)))).obj
      (levelPower π n K : SSet.{u}))

variable (π) in
/-- The maps of chains to the power of a row among all maps of chains. -/
noncomputable abbrev levelChainsIncl (K : Fin (n + 1 + m) → SimplexCategory) :
    levelChains π n K ⟶ ((rowsAmbient 𝒱 n).obj (1 : ℕ)).obj (op K) :=
  (ihom _).map ((ihom _).map (levelPower π n K).ι)

include hι in
/-- The space of algebras at a multi-index is the core of the chains of algebras of the row. -/
theorem exists_level_iso : ∃ θ : (Y.obj (1 : ℕ)).obj (op K) ≅
      (core ((ihom (SSet.stdSimplex.{u}.obj ((takeFunctor (n + 1) m).obj K (Fin.last n)))).obj
        (rowAlg π n (1 : ℕ) ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K))
          ((dropFunctor (n + 1) m).obj K) : SSet.{u})) : SSet.{u}),
    (ι.app (1 : ℕ)).app (op K) =
      θ.hom ≫ (core _).ι ≫ (ihom _).map (Subcomplex.ι _) ≫ levelChainsIncl π K := by
  obtain ⟨θ, hθ⟩ := @exists_iso_comp_eq_of_range_eq _ _ _ ((ι.app (1 : ℕ)).app (op K))
    (levelIncl π n (1 : ℕ) ((takeFunctor (n + 1) m).obj K) ((dropFunctor (n + 1) m).obj K))
    (hι _ _).1 (mono_levelIncl π _ _ _) ((hι _ _).2.trans (Subcomplex.range_comp _ _).symm)
  exact ⟨θ, hθ.symm.trans (congrArg (θ.hom ≫ ·) (Category.assoc _ _ _))⟩

include hι in
/-- A family in the space of algebras consists of maps over the base into the power of the row,
which are algebras. -/
theorem exists_power_family (G : L ⟶ (Y.obj (1 : ℕ)).obj (op K)) :
    ∃ F : L ⟶ levelChains π n K, F ≫ levelChainsIncl π K = G ≫ (ι.app (1 : ℕ)).app (op K) ∧
      totalMap F ≫ deltaPower.proj _ n (1 : ℕ) = fst _ _ ≫ fst _ _ ≫ NDelta.overProj.{u} _ ∧
        ∀ j x, (MonoidalClosed.uncurry F).app (op ⦋0⦌) (j, x) ∈
          (rowAlg π n (1 : ℕ) _ _).obj (op ⦋0⦌) := by
  obtain ⟨θ, hθ⟩ := exists_level_iso hι (K := K)
  let R := rowAlg π n (1 : ℕ) ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K))
    ((dropFunctor (n + 1) m).obj K)
  let f := G ≫ θ.hom ≫ (core _).ι
  have hf : MonoidalClosed.uncurry (f ≫ (ihom _).map R.ι) = MonoidalClosed.uncurry f ≫ R.ι :=
    MonoidalClosed.uncurry_natural_right _ _
  refine ⟨f ≫ (ihom _).map R.ι, ?_, ?_, fun j x => ?_⟩
  · rw [hθ]
    simp only [f, Category.assoc]
    rfl
  · rw [totalMap, hf, Category.assoc, range_le_overHom_iff.1 ((Subcomplex.range_comp _ _).le.trans
      ((Subcomplex.image_le_range _ _).trans ((Subfunctor.range_ι R).le.trans
        (rowAlg_le_rowHom π _ _ _)))), associator_hom_fst_assoc]
  · rw [hf]
    exact ((MonoidalClosed.uncurry f).app _ (j, x)).2

include hπ hι in
/-- A family of maps over the base into the power of a row is one in the space of algebras if its
vertices are algebras and the values of its edges are equivalences. -/
theorem exists_level_family {F : L ⟶ levelChains π n K}
    (hp : totalMap F ≫ deltaPower.proj _ n (1 : ℕ) = fst _ _ ≫ fst _ _ ≫ NDelta.overProj.{u} _)
    (hv : ∀ j x, (MonoidalClosed.uncurry F).app (op ⦋0⦌) (j, x) ∈
      (rowAlg π n (1 : ℕ) _ _).obj (op ⦋0⦌))
    (he : ∀ x e, IsEquivalenceEdge_o (Edge.mk' ((totalMap F ≫ powerEval _ n (1 : ℕ)).app (op ⦋1⦌)
      ((chainDomain n m K).σ 0 x, e)))) :
    ∃ G : L ⟶ (Y.obj (1 : ℕ)).obj (op K),
      G ≫ (ι.app (1 : ℕ)).app (op K) = F ≫ levelChainsIncl π K := by
  obtain ⟨θ, hθ⟩ := exists_level_iso hι (K := K)
  let R := rowAlg π n (1 : ℕ) ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K))
    ((dropFunctor (n + 1) m).obj K)
  let ψ := powerEval (π.app (op ((dropFunctor (n + 1) m).obj K))) n (1 : ℕ)
  have hov : Subcomplex.range (MonoidalClosed.uncurry F) ≤ overHom (NDelta.overProj.{u} _)
      (deltaPower.proj _ n (1 : ℕ)) := range_le_overHom_iff.2 ((cancel_epi (α_ _ _ _).hom).1 (by
    rw [associator_hom_fst_assoc, ← hp, totalMap, Category.assoc]))
  have hle : Subcomplex.range (MonoidalClosed.uncurry F) ≤ R := by
    rintro Δ _ ⟨z, rfl⟩
    refine mem_rowAlg_of_vertices (hov Δ ⟨z, rfl⟩) fun v => ?_
    rw [← NatTrans.naturality_apply]
    exact hv _ _
  have hF : MonoidalClosed.curry (Subcomplex.lift _ hle) ≫ (ihom _).map R.ι = F := by
    rw [← MonoidalClosed.curry_natural_right, Subcomplex.lift_ι, MonoidalClosed.curry_uncurry]
  have := quasicategory_rowAlg hπ (1 : ℕ) ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K))
    ((dropFunctor (n + 1) m).obj K)
  have hc : Subcomplex.range (MonoidalClosed.curry (Subcomplex.lift _ hle)) ≤
      core ((ihom _).obj (R : SSet.{u})) := by
    rw [← Published3.Links.Quasicategory.core_eq]
    refine range_le_core_ihom _ fun j e => isEquivalenceEdge_rowAlg hπ fun x => ?_
    have h := evalVertex_uncurry (F ≫ (ihom _).map ((ihom _).map ψ)) x j e
    rw [MonoidalClosed.uncurry_natural_right, totalMap_map] at h
    exact isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) h.symm (he (x, j) e)
  refine ⟨Subcomplex.lift _ hc ≫ θ.inv, ?_⟩
  rw [hθ, Category.assoc, Iso.inv_hom_id_assoc, Subcomplex.lift_ι_assoc]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hF)

end Rows

end ComparisonTheorems.TCPresentation
