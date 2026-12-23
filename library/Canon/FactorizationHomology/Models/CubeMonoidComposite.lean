import Canon.FactorizationHomology.Models.CubeMonoid
import Canon.InfinityCat.CompositeAlgebra
import Canon.InfinityCat.Models.TypeFamiliesComposite
import Canon.InfinityCat.Models.TypeProductsColimits
import Canon.Lemmas.InfinityCat.CutAxis
import Canon.Lemmas.InfinityCat.CutBaseChange
import Canon.Lemmas.InfinityCat.GoodOfCompatible
import Canon.Lemmas.InfinityCat.TrivialTensor

/-!
# The composite algebra of a commutative monoid over the point

Sets with the cartesian product and `n` compatible tensor products have good relative tensor
products, and in them a commutative monoid `A` with `n` equal additions, regarded as an algebra
over `Δⁿ_{/([0], …, [0])}`, is composite: every morphism to `([0], …, [0])` is cellular, so the
colimit over its factorisations is the value at the morphism itself.

## Main results

* `FactorizationHomology.hasGoodRelativeTensorProducts_typeProd`: the good relative tensor
  products of sets.
* `FactorizationHomology.exists_composite_monoidDeltaAlg`: the colimit at a cellular morphism.
* `FactorizationHomology.isComposite_overProj_monoidDeltaAlg`: the algebra is composite.
-/

open CategoryTheory SSet Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
  InfinityCat

noncomputable section

namespace FactorizationHomology

variable (A : Type) [AddCommMonoid A] {n : ℕ}

/-- The underlying monoidal infinity-categories of sets with `n` compatible cartesian products
have good relative tensor products: a product with a fixed set preserves all colimits. -/
theorem hasGoodRelativeTensorProducts_typeProd (k : Fin n) {D : SSet.{1}}
    (r : D ⟶ NDelta.{1} 1)
    (hr : IsUnderlyingMonoidal (pullback.snd TypeProd.proj (NDelta.cut.{1} n)) k r) :
    HasGoodRelativeTensorProducts r := by
  obtain ⟨-, t, sq⟩ := hr
  exact hasGoodRelativeTensorProducts_of_isCompatible_nerveMap (P := TypeProd.index)
    (NDelta.incl_comp_cut k ▸ sq.paste_horiz (IsPullback.of_hasPullback _ _))
    TypeProd.isSymmetricMonoidal_proj (TypeProd.isCompatibleWithColimitsOfShape_proj _)

/-- The tuples of finitely supported functions on the members of tuples of types, with the
pushforwards. -/
def finsuppTuples (N : ℕ) : (Fin N → Type) ⥤ (Fin N → Type) where
  obj X i := X i →₀ A
  map φ i := ↾(Finsupp.mapDomain (M := A) (φ i))
  map_id X := funext fun i => ConcreteCategory.hom_ext _ _ fun (_ : X i →₀ A) => Finsupp.mapDomain_id
  map_comp {X _ _} φ ψ := funext fun i => ConcreteCategory.hom_ext _ _ fun (z : X i →₀ A) =>
    Finsupp.mapDomain_comp (f := φ i) (g := ψ i) (v := z)

/-- The functor of a monoid sends a tuple of types to the tuple of the finitely supported
functions on them. -/
theorem fam_comp_free (N : ℕ) :
    TypeFam.fam N ⋙ TypeProd.free A = finsuppTuples A N ⋙ TypeProd.fam N := by
  refine CategoryTheory.Functor.hext (fun X => rfl) fun X Y φ => heq_of_eq ?_
  refine TypeProd.hom_ext rfl fun j x => ?_
  refine (TypeProd.freeMap_fam_map (A := A) φ _ j).trans ?_
  exact congrArg (Finsupp.mapDomain (φ j))
    (TypeProd.extend_of_eq (X := fun i => X i →₀ A) (α := some) x rfl)

/-- A morphism from the corolla to `I` that is cellular is the first factorisation of itself. -/
theorem exists_isTerminal_actCell {I : Fin n → SimplexCategory}
    {ξ : DeltaN.corolla.{1} n ⟶ DeltaN.of I} (hξ : DeltaN.IsCellular ξ) :
    ∃ a : DeltaN.ActCell ξ, DeltaN.numCells a.mid.shape = 1 ∧
      Nonempty (IsTerminal (op a)) := by
  refine ⟨⟨⟨DeltaN.corolla n, 𝟙 _, ξ⟩, fun k => ⟨rfl, rfl⟩, hξ, Category.id_comp ξ⟩,
    DeltaN.numCells_corolla.{1} n, ⟨?_⟩⟩
  refine IsTerminal.ofUniqueHom (fun b => Quiver.Hom.op
    (⟨b.unop.act, Category.id_comp _, b.unop.fac⟩ : _ ⟶ b.unop)) fun b g => ?_
  exact Quiver.Hom.unop_inj (Subtype.ext ((Category.id_comp g.unop.1).symm.trans g.unop.2.1))

/-- Every morphism to `([0], …, [0])` is cellular. -/
theorem isCellular_of_point {X : DeltaN.{1} n} (f : X ⟶ DeltaN.of fun _ => ⦋0⦌) :
    DeltaN.IsCellular f := fun k i =>
  (Nat.lt_succ_iff.1 ((f k).toOrderHom i.succ : Fin _).2).trans (Nat.zero_le _)

/-- At a cellular morphism the algebra of a monoid, pushed forward to the underlying
infinity-category, has its value as the colimit. -/
theorem exists_composite_monoidDeltaAlg {I : Fin n → SimplexCategory}
    {ξ : DeltaN.corolla.{1} n ⟶ DeltaN.of I} (hξ : DeltaN.IsCellular ξ) :
    ∃ (G : nerve (DeltaN.ActCell ξ)ᵒᵖ ⊗ Δ[2] ⟶ pullback TypeProd.proj (NDelta.cut.{1} n))
      (h : nerve (DeltaN.ActCell ξ)ᵒᵖ ⊗ Δ[1] ⟶
        (deltaUnderlying n (pullback.snd TypeProd.proj (NDelta.cut.{1} n)) : SSet.{1}))
      (x : (deltaUnderlying n (pullback.snd TypeProd.proj (NDelta.cut.{1} n)) : SSet.{1}) _⦋0⦌),
      (_ ◁ stdSimplex.δ 1) ≫ G =
          nerveCocone (DeltaN.ActCell.cocone ξ) ≫ NDelta.overProj I ≫ monoidDeltaAlg A n ∧
        IsActivePushforward (pullback.snd TypeProd.proj (NDelta.cut.{1} n))
          ((_ ◁ stdSimplex.δ 2) ≫ G) ∧
        (_ ◁ stdSimplex.δ 0) ≫ G = h ≫ (deltaUnderlying n _).ι ∧ IsColimitCocone h x := by
  let J := (DeltaN.ActCell ξ)ᵒᵖ
  let U : (Over (DeltaN.of.{1} I))ᵒᵖ ⥤ (DeltaN.{1} n)ᵒᵖ := (Over.forget (DeltaN.of.{1} I)).op
  let c := U.mapCocone (DeltaN.ActCell.cocone ξ)
  have htot : ∀ j x, ((DeltaN.cut n).map (c.ι.app j) x).isSome := fun j x =>
    Option.ne_none_iff_isSome.1 (DeltaN.cut_map_ne_none_of_isActive j.unop.2.1 x)
  have h₁ : ((DeltaN.cut.{1} n).obj c.pt).card = 1 := DeltaN.numCells_corolla.{1} n
  let N := ((DeltaN.cut.{1} n).obj c.pt).card
  let β := ((TypeFam.fam N).mapCocone (TypeFam.pointsCocone PUnit.{1} c htot)).ι
  let GT : nerve J ⊗ Δ[2] ⟶ nerve TypeFam :=
    nervePrism (TypeFam.toPoints PUnit.{1} c htot) β
  have sq := IsPullback.of_hasPullback TypeProd.proj (NDelta.cut.{1} n)
  let p := pullback.snd TypeProd.proj (NDelta.cut.{1} n)
  let G : nerve J ⊗ Δ[2] ⟶ pullback TypeProd.proj (NDelta.cut.{1} n) :=
    pullback.lift (GT ≫ nerveMap (TypeProd.free A))
      (nervePrism c.ι (𝟙 ((Functor.const J).obj c.pt)))
      ((Category.assoc _ _ _).trans (congrArg (fun X => prismMap J 2 ≫ nerveMap X)
        (TypeFam.prismFunctor_toPoints_comp_index PUnit.{1} c htot)))
  have hGt : G ≫ pullback.fst _ _ = GT ≫ nerveMap (TypeProd.free A) := pullback.lift_fst _ _ _
  have hGp : G ≫ p = nervePrism c.ι (𝟙 ((Functor.const J).obj c.pt)) := pullback.lift_snd _ _ _
  have h0p : ((nerve J ◁ stdSimplex.δ 0) ≫ G) ≫ p = const (nerveEquiv.symm c.pt) := by
    rw [Category.assoc, hGp]
    exact (δ_zero_nervePrism c.ι (𝟙 _)).trans (TypeFam.nerveHomotopy_id_const c.pt)
  let h : nerve J ⊗ Δ[1] ⟶ (fibre p (nerveEquiv.symm c.pt) : SSet.{1}) :=
    Subcomplex.lift ((nerve J ◁ stdSimplex.δ 0) ≫ G) (range_le_fibre p _ _ h0p)
  have hh : h ≫ (fibre p (nerveEquiv.symm c.pt)).ι = (nerve J ◁ stdSimplex.δ 0) ≫ G :=
    Subcomplex.lift_ι _ _
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback sq (TypeFam.nerveMap_app_symm c.pt)
  let d := (finsuppTuples A N).mapCocone (TypeFam.pointsCocone PUnit.{1} c htot)
  have hhe : h ≫ e.hom = nerveCocone d ≫ (TypeProd.fibreIso N).hom := by
    rw [← cancel_mono (fibre TypeProd.proj (NFin.pt N)).ι, Category.assoc, he, ← Category.assoc,
      hh, Category.assoc, hGt, ← Category.assoc, δ_zero_nervePrism, Category.assoc,
      TypeProd.fibreIso_hom_ι, nerveCocone_comp_nerveMap]
    refine (nerveCocone_comp_nerveMap ((TypeFam.fam N).mapCocone
      (TypeFam.pointsCocone PUnit.{1} c htot)) (TypeProd.free A)).trans ?_
    exact congrArg (fun (Φ : (Fin N → Type) ⥤ TypeProd) =>
      nerveCocone (Φ.mapCocone (TypeFam.pointsCocone PUnit.{1} c htot))) (fam_comp_free A N)
  obtain ⟨a₀, ha₀, ⟨hterm⟩⟩ := exists_isTerminal_actCell hξ
  have hcard : Subsingleton (Fin ((DeltaN.cut.{1} n).obj
      (((DeltaN.ActCell.toOver ξ).op ⋙ U).obj (op a₀))).card) :=
    (finCongr ha₀).injective.subsingleton
  let x₀ : Fin ((DeltaN.cut.{1} n).obj (((DeltaN.ActCell.toOver ξ).op ⋙ U).obj (op a₀))).card :=
    Fin.cast ha₀.symm 0
  have hiso : ∀ i, IsIso ((TypeFam.pointsCocone PUnit.{1} c htot).ι.app (op a₀) i) := fun i =>
    (isIso_iff_bijective _).2 ⟨fun _ _ h => Prod.ext (hcard.elim _ _) h,
      fun w => ⟨(x₀, w), rfl⟩⟩
  have : IsIso ((TypeFam.pointsCocone PUnit.{1} c htot).ι.app (op a₀)) :=
    (isIso_pi_iff _).2 hiso
  have : IsIso (d.ι.app (op a₀)) :=
    inferInstanceAs (IsIso ((finsuppTuples A N).map
      ((TypeFam.pointsCocone PUnit.{1} c htot).ι.app (op a₀))))
  have hd : IsColimit d := (colimitOfDiagramTerminal hterm _).ofIsoColimit
    (Cocone.ext (asIso (d.ι.app (op a₀))) fun j => d.w (hterm.from j))
  have hcol := ((isColimitCocone_nerveCocone_iff d).2 ⟨hd⟩).comp_iso (TypeProd.fibreIso N)
  rw [← hhe] at hcol
  have hcol' := hcol.comp_iso e.symm
  rw [Category.assoc, Iso.symm_hom, Iso.hom_inv_id, Category.comp_id] at hcol'
  refine ⟨G, h, _, ?_, fun v => ?_, hh.symm, hcol'⟩
  · apply sq.hom_ext
    · rw [Category.assoc, hGt, ← Category.assoc, δ_one_nervePrism,
        TypeFam.toPoints_comp_mapCocone_ι, Category.assoc, Category.assoc, monoidDeltaAlg_fst]
      refine (nerveCocone_comp_nerveMap ((pointFam (DeltaN.cut n)).mapCocone c)
        (TypeProd.free A)).trans ?_
      exact (nerveCocone_comp_nerveMap (DeltaN.ActCell.cocone ξ)
        (U ⋙ pointFam (DeltaN.cut n) ⋙ TypeProd.free A)).symm
    · rw [Category.assoc, hGp, Category.assoc, Category.assoc,
        (isDeltaAlg_monoidDeltaAlg A n).1, Category.comp_id]
      refine (δ_one_nervePrism c.ι (𝟙 _)).trans ?_
      rw [Category.comp_id]
      exact (nerveCocone_comp_nerveMap (DeltaN.ActCell.cocone ξ) U).symm
  · obtain ⟨j, rfl⟩ : ∃ j, v = nerveEquiv.symm j :=
      ⟨nerveEquiv v, (nerveEquiv.symm_apply_apply v).symm⟩
    constructor
    · apply IsCoCartesianEdge.of_isPullback sq
      have h2t : (nerve J ◁ stdSimplex.δ 2) ≫ G ≫ pullback.fst _ _ =
          nerveHomotopy (TypeFam.toPoints PUnit.{1} c htot) ≫ nerveMap (TypeProd.free A) := by
        rw [hGt, ← Category.assoc, δ_two_nervePrism]
      have ht : (pullback.fst TypeProd.proj (NDelta.cut.{1} n)).app (op ⦋1⦌)
          (SSet.yonedaEquiv (lift (const (nerveEquiv.symm j)) (𝟙 Δ[1]) ≫
            (nerve J ◁ stdSimplex.δ 2) ≫ G)) =
          (nerveMap (TypeProd.free A)).app (op ⦋1⦌)
            (ComposableArrows.mk₁ ((TypeFam.toPoints PUnit.{1} c htot).app j)) := by
        rw [← component_nerveHomotopy (TypeFam.toPoints PUnit.{1} c htot) j,
          ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp]
        simp only [Category.assoc]
        rw [h2t]
      rw [ht]
      exact (TypeProd.isSymMonFunctor_nerveMap_free A).2 _ (TypeFam.isCoCartesianEdge_of_bijective
        _ (TypeFam.existsUnique_toPointsHom PUnit.{1} c htot h₁ j))
    · have h2p : (nerve J ◁ stdSimplex.δ 2) ≫ G ≫ p = nerveHomotopy c.ι := by
        rw [hGp]
        exact δ_two_nervePrism c.ι (𝟙 _)
      have hp2 : p.app _ (SSet.yonedaEquiv (lift (const (nerveEquiv.symm j)) (𝟙 Δ[1]) ≫
          (nerve J ◁ stdSimplex.δ 2) ≫ G)) = ComposableArrows.mk₁ (c.ι.app j) := by
        rw [← component_nerveHomotopy c.ι j, ← h2p, ← SSet.yonedaEquiv_comp]
        simp only [Category.assoc]
        rfl
      exact (congrArg NDelta.IsActiveEdge hp2).mpr j.unop.2.1

/-- A commutative monoid with `n` equal additions, over the morphisms to `([0], …, [0])`, is a
composite algebra in sets with `n` compatible cartesian products. -/
theorem isComposite_overProj_monoidDeltaAlg (n : ℕ) :
    DeltaAlg.IsComposite (pullback.snd TypeProd.proj (NDelta.cut.{1} n)) (fun _ => ⦋0⦌)
      (NDelta.overProj _ ≫ monoidDeltaAlg A n) := by
  obtain ⟨h1, h2⟩ := isDeltaAlg_monoidDeltaAlg A n
  refine ⟨isDeltaMonoidal_of_isPullback_cut (IsPullback.of_hasPullback _ _)
      TypeProd.isSymmetricMonoidal_proj, fun k D r hr => hasGoodRelativeTensorProducts_typeProd k r hr,
    ⟨by rw [Category.assoc, h1, Category.comp_id], fun e _ hin => ?_⟩,
    fun ξ => exists_composite_monoidDeltaAlg A (isCellular_of_point ξ)⟩
  exact h2 _ (InfinityCat.isCoCartesianEdge_of_isIso (𝟙 (NDelta.{1} n)) _) hin

end FactorizationHomology
