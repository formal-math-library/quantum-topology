import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Membership.EquivalentValues
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.FibrantEnds.RowSections
import Canon.Lemmas.InfinityCat.CoCartesianEdgesEquivalentOver
import Canon.Lemmas.InfinityCat.Proofs.MapsToPowers

/-!
# Algebras of the row at `(0, …, 0)` and natural equivalences
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite InfinityCat HigherCat HigherCat.Bridge
open CartesianMonoidalCategory (fst snd lift)
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

noncomputable section

namespace ComparisonTheorems.TCPresentation

variable {n m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}} {k : SegalGamma} {I : Fin n → SimplexCategory}

/-- Maps to a power of a row, as maps to the row. -/
theorem rowIncl_toRow (l : Fin m → SimplexCategory) : rowIncl π n k I l ≫ toRow 𝒱 k I l =
    deltaPowerValues n (NDelta.over.{u} I) (π.app (op l)) k := by
  refine MonoidalClosed.uncurry_injective ?_
  rw [uncurry_toRow, ← Category.id_comp (deltaPowerValues _ _ _ _), uncurry_deltaPowerValues,
    ← Category.id_comp (rowIncl π n k I l), MonoidalClosed.uncurry_natural_right, Category.assoc]

/-- A map which is equivalent, over pointed finite sets, to an algebra of the row at `(0, …, 0)`, is
one. -/
theorem mem_of_areNaturallyEquivalentOver (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l))
    {x y : ((ihom (algDomain k I)).obj (𝒱.obj (op (zeroIndex m)))) _⦋0⦌}
    (h : AreNaturallyEquivalentOver (π.app (op (zeroIndex m)) : 𝒱.obj _ ⟶ NFin.{u})
      ((homVertexEquiv _ _).symm x) ((homVertexEquiv _ _).symm y))
    (hx : x ∈ ((rowImage π n k I (zeroIndex m)).image (toRow 𝒱 k I (zeroIndex m))).obj (op ⦋0⦌)) :
    y ∈ ((rowImage π n k I (zeroIndex m)).image (toRow 𝒱 k I (zeroIndex m))).obj (op ⦋0⦌) := by
  let q : 𝒱.obj (op (zeroIndex m)) ⟶ NFin.{u} := π.app (op (zeroIndex m))
  have hq : IsCoCartesianFibration q := (hπ _).1
  have : InnerFibration q := hq.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory (𝒱.obj (op (zeroIndex m))) := quasicategory_of_innerFibration q
  let t := NDelta.overProj.{u} I
  have hv (a) : (toRow 𝒱 k I (zeroIndex m)).app _ ((rowIncl π n k I (zeroIndex m)).app (op ⦋0⦌) a) =
      (deltaPowerValues n (NDelta.over.{u} I) q k).app _ a :=
    congrArg (fun f => f.app (op ⦋0⦌) a) (rowIncl_toRow (zeroIndex m))
  obtain ⟨_, ⟨a, ha, rfl⟩, rfl⟩ := hx
  rw [hv] at h
  let a' : (rowHom π n k I (zeroIndex m) : SSet.{u}) _⦋0⦌ := ⟨a, rowAlg_le_rowHom π k I _ _ ha⟩
  let x := (deltaPowerHom q k t).app _ a'
  have hx : (homVertexEquiv _ _).symm x.1 ∈ deltaPowerMaps q k t :=
    (vertex_mem_fullSubcomplex_iff _).1 x.2.2
  have hy : (homVertexEquiv _ _).symm y ∈ deltaPowerMaps q k t := by
    refine ⟨?_, fun e o => (h.isCoCartesianEdge_app_iff hq _).1 (hx.2 e o)⟩
    obtain ⟨-, H, -, h₁, hH, -⟩ := id h
    rw [← h₁, Category.assoc, hH]
    exact hx.1
  let y' : (mapsOver (deltaPowerBase k t) q (deltaPowerMaps q k t) : SSet.{u}) _⦋0⦌ :=
    ⟨y, (vertex_mem_fibre_iff _ _ _).2 ((Equiv.symm_apply_eq _).1
      ((homVertexEquiv_symm_ihom_map q y).trans hy.1)), (vertex_mem_fullSubcomplex_iff _).2 hy⟩
  have := innerFibration_deltaPower_proj (hπ (op (zeroIndex m))) (n := n) k
  have : Quasicategory (NDelta.{u} n) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (rowHom π n k I (zeroIndex m) : SSet.{u}) := quasicategory_fibre _ _
  obtain ⟨e, he⟩ := exists_edge_mapsOver (x := x) (y := y') h
  have := isIso_deltaPowerHom q k t
  have hinv : (inv (deltaPowerHom q k t)).app _ x = a' :=
    congrArg (fun φ => φ.app (op ⦋0⦌) a') (IsIso.hom_inv_id (deltaPowerHom q k t))
  let b := (inv (deltaPowerHom q k t)).app _ y'
  have hb : (deltaPowerHom q k t).app _ b = y' :=
    congrArg (fun φ => φ.app (op ⦋0⦌) y') (IsIso.inv_hom_id (deltaPowerHom q k t))
  refine ⟨_, ⟨b.1, mem_rowAlg_of_edge hπ rfl (x := a') (y := b)
    (g := (e.map (inv (deltaPowerHom q k t))).ofEq hinv rfl)
      ((isInvertibleEdge_iff_isEquivalenceEdge _).1 (isInvertibleEdge_of_edge_eq
        (f := e.map (inv (deltaPowerHom q k t))) rfl (he.map _))) ha, rfl⟩,
      (hv b.1).trans (congrArg Subtype.val hb)⟩

end ComparisonTheorems.TCPresentation
