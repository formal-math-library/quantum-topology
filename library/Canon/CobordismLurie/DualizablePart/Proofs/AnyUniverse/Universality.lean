import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.CoherentLift
import Canon.CobordismLurie.AnyUniverse.Proofs.Assembly.FdPieces
import Canon.CobordismLurie.AnyUniverse.Proofs.Assembly.Transport
import Canon.CobordismLurie.ComponentInclusion

/-!
# Universality of a part with duals in any universe, from small pieces

The values of a symmetric monoidal functor from a category with duals in any universe are values
of functors from small such categories, as each point of the source lies in a small piece with
duals; and a functor from a small category factors through a small piece of the target. So a
union of path components of the target that contains the values of all functors between the small
models has the universal property of the part with duals.

## Main results

* `CobordismLurie.DualizablePart.value_mem_range_of_small_sources`
* `CobordismLurie.DualizablePart.value_mem_range_of_small_models`
* `CobordismLurie.DualizablePart.value_mem_range_of_isWeakEquivalence`
* `CobordismLurie.DualizablePart.isIso_funPostcomp_of_small_models`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CobordismLurie.AnyUniverse

noncomputable section

namespace CobordismLurie.DualizablePart

variable {n : ℕ}

/-- The diagram whose coherent transformations are the symmetric monoidal functors out of `B`. -/
abbrev funSource (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u} :=
  Functor.uncurry.obj B ⊗ (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
    (NUpleSimplicialSpace.cell.{u} n).obj (zeroIndex n))

variable {B C D : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} {ι : D ⟶ C}

/-- **The source may be small.** The values of a functor from a symmetric monoidal complete
category with duals lie in the part when those of functors from lifts of small ones do. -/
theorem value_mem_range_of_small_sources (hB : IsSymmetricMonoidalComplete B) (hd : HasDuals B)
    (h : ∀ B₀ : SegalGamma ⥤ NUpleSimplicialSpace.{0} n, IsSymmetricMonoidalComplete B₀ →
      HasDuals B₀ → ∀ (Z : (coherentNat (funSource (liftGamma.{u} B₀))
        (Functor.uncurry.obj C)) _⦋0⦌) (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ)
        (x : (funSource (liftGamma.{u} B₀)).obj d _⦋0⦌),
        (coherentNat.evalAt d x).app (op ⦋0⦌) Z ∈
          Set.range (((Functor.uncurry.map ι).app d).app (op ⦋0⦌)))
    (Z : (coherentNat (funSource B) (Functor.uncurry.obj C)) _⦋0⦌)
    (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (x : (funSource B).obj d _⦋0⦌) :
    (coherentNat.evalAt d x).app (op ⦋0⦌) Z ∈
      Set.range (((Functor.uncurry.map ι).app d).app (op ⦋0⦌)) := by
  obtain ⟨T, hT, hmem⟩ := exists_small_subDiagram_mem (X := Functor.uncurry.obj B)
    (fun _ : Unit ↦ (d, op ⦋0⦌)) fun _ ↦ x.1
  obtain ⟨Y, B₀, e, hTY, -, hB₀, hd₀⟩ := exists_small_piece hB T hT
  let a : funSource (liftGamma.{u} B₀) ⟶ funSource B :=
    Functor.uncurry.map (e.hom ≫ Y.curriedIncl) ▷ _
  let x₀ : (funSource (liftGamma.{u} B₀)).obj d _⦋0⦌ :=
    (((e.inv.app d.1).app d.2).app (op ⦋0⦌) ⟨x.1, hTY _ (hmem ())⟩, x.2)
  have hx : (a.app d).app (op ⦋0⦌) x₀ = x := by
    refine Prod.ext ?_ rfl
    exact congrArg (fun g : Y.curried ⟶ B ↦ ((g.app d.1).app d.2).app (op ⦋0⦌)
      ⟨x.1, hTY _ (hmem ())⟩) (Iso.inv_hom_id_assoc e Y.curriedIncl)
  have hv := h B₀ hB₀ (hd₀ hd) ((coherentNat.precomp a _).app _ Z) d x₀
  have hev := congrArg (fun g ↦ g.app (op ⦋0⦌) Z)
    (coherentNat.precomp_evalAt (G := Functor.uncurry.obj C) a d x₀)
  rw [hx] at hev
  exact hev ▸ hv

/-- **The target may be small.** The values of a functor from the lift of a small category lie in
the part when, for every small piece of the target, those of functors between the small models
do. -/
theorem value_mem_range_of_small_models (hC : IsSymmetricMonoidalComplete C)
    (B₀ : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (h : ∀ (Y : SubDiagram (Functor.uncurry.obj C))
      (C₀ : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (e : liftGamma.{u} C₀ ≅ Y.curried),
      IsSymmetricMonoidalComplete C₀ →
      ∀ (Z : (coherentNat (funSource B₀) (Functor.uncurry.obj C₀)) _⦋0⦌)
        (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (x : (funSource B₀).obj d _⦋0⦌),
        (((e.hom ≫ Y.curriedIncl).app d.1).app d.2).app (op ⦋0⦌)
            (ULift.up ((coherentNat.evalAt d x).app (op ⦋0⦌) Z)) ∈
          Set.range (((Functor.uncurry.map ι).app d).app (op ⦋0⦌)))
    (Z : (coherentNat (funSource (liftGamma.{u} B₀)) (Functor.uncurry.obj C)) _⦋0⦌)
    (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ)
    (x : (funSource (liftGamma.{u} B₀)).obj d _⦋0⦌) :
    (coherentNat.evalAt d x).app (op ⦋0⦌) Z ∈
      Set.range (((Functor.uncurry.map ι).app d).app (op ⦋0⦌)) := by
  obtain ⟨T, hT, hT'⟩ := exists_symmMonoidalFun_support (isSmallDiagram_liftGamma B₀)
    (op (zeroIndex n)) (CobordismGeneral.Localisation.small_stdSimplex_obj ⦋0⦌)
    (SSet.yonedaEquiv.symm Z)
  obtain ⟨Y, C₀, e, hTY, -, hC₀, -⟩ := exists_small_piece hC T hT
  obtain ⟨s, hs⟩ := hT' Y hTY
  let W : ((symmMonoidalFun (liftGamma.{u} B₀) Y.curried).obj (op (zeroIndex n))) _⦋0⦌ :=
    SSet.yonedaEquiv s
  have hW : (coherentNat.postcomp _ (Functor.uncurry.map Y.curriedIncl)).app (op ⦋0⦌) W = Z :=
    (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv hs).trans (Equiv.apply_symm_apply _ _))
  let V := ((symmMonoidalFunLiftIso B₀ C₀).inv.app (op (zeroIndex n))).app (op ⦋0⦌)
    ((coherentNat.postcomp _ (Functor.uncurry.map e.inv)).app (op ⦋0⦌) W)
  let x₀ : (funSource B₀).obj d _⦋0⦌ := ((ULift.down.{u, 0} x.1), ULift.up.{0, 0} x.2.down)
  have hv := h Y C₀ e hC₀ V.down d x₀
  have hev : (ULift.up ((coherentNat.evalAt d x₀).app (op ⦋0⦌) V.down) :
      (((liftGamma.{u} C₀).obj d.1).obj d.2) _⦋0⦌) =
      ((e.inv.app d.1).app d.2).app (op ⦋0⦌) ((coherentNat.evalAt d x).app (op ⦋0⦌) W) := by
    rfl
  have hpost : (coherentNat.evalAt d x).app (op ⦋0⦌) Z =
      ((Y.curriedIncl.app d.1).app d.2).app (op ⦋0⦌)
        ((coherentNat.evalAt d x).app (op ⦋0⦌) W) := by
    rw [← hW]
    exact congrArg (fun g ↦ g.app (op ⦋0⦌) W)
      (coherentNat.postcomp_evalAt (Functor.uncurry.map Y.curriedIncl) d x)
  rw [hpost]
  rw [hev] at hv
  refine Eq.mp (congrArg (· ∈ _) ?_) hv
  exact congrArg (fun g : Y.curried ⟶ C ↦ ((g.app d.1).app d.2).app (op ⦋0⦌)
    ((coherentNat.evalAt d x).app (op ⦋0⦌) W)) (Iso.inv_hom_id_assoc e Y.curriedIncl)

/-- **A universal part contains all values.** If composition with an inclusion of path components
is a weak equivalence on functors out of `B₀`, then the values of all functors out of `B₀` lie in
it. -/
theorem value_mem_range_of_isWeakEquivalence {B C D : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    {ι : D ⟶ C} (hι : ∀ m K, IsPathComponentInclusion ((ι.app m).app K))
    (hw : IsWeakEquivalence ((funPostcomp B ι).app (op (zeroIndex n))))
    (Z : (coherentNat (funSource B) (Functor.uncurry.obj C)) _⦋0⦌)
    (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (x : (funSource B).obj d _⦋0⦌) :
    (coherentNat.evalAt d x).app (op ⦋0⦌) Z ∈
      Set.range (((Functor.uncurry.map ι).app d).app (op ⦋0⦌)) := by
  obtain ⟨c, hc⟩ := hw.bijective_mapπ₀.surjective (SSet.π₀.mk Z)
  obtain ⟨W, rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk] at hc
  have e := congrArg (SSet.mapπ₀ (coherentNat.evalAt d x)) hc
  replace e := (SSet.mapπ₀_mk _ _).symm.trans (e.trans (SSet.mapπ₀_mk _ _))
  refine (CobordismLow.DualLink.IsComponentInclusion.mem_range_of_π₀_eq
    (i := (Functor.uncurry.map ι).app d) ⟨(hι d.1 d.2).1, (hι d.1 d.2).2⟩ e).1
    ⟨(coherentNat.evalAt d x).app (op ⦋0⦌) W, ?_⟩
  exact (congrArg (fun g ↦ g.app (op ⦋0⦌) W)
    (coherentNat.postcomp_evalAt (Functor.uncurry.map ι) d x)).symm

variable (hC : IsSymmetricMonoidalComplete C)
  (hι : ∀ m K, IsPathComponentInclusion ((ι.app m).app K))
  (h : ∀ (Y : SubDiagram (Functor.uncurry.obj C))
      (C₀ : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (e : liftGamma.{u} C₀ ≅ Y.curried),
      IsSymmetricMonoidalComplete C₀ →
      ∀ B₀ : SegalGamma ⥤ NUpleSimplicialSpace.{0} n, IsSymmetricMonoidalComplete B₀ →
        HasDuals B₀ → ∀ (Z : (coherentNat (funSource B₀) (Functor.uncurry.obj C₀)) _⦋0⦌)
        (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (x : (funSource B₀).obj d _⦋0⦌),
        (((e.hom ≫ Y.curriedIncl).app d.1).app d.2).app (op ⦋0⦌)
            (ULift.up ((coherentNat.evalAt d x).app (op ⦋0⦌) Z)) ∈
          Set.range (((Functor.uncurry.map ι).app d).app (op ⦋0⦌)))
include hC hι h

/-- **Universality.** When the part contains the values of the functors between small models,
postcomposition with its inclusion is an isomorphism of spaces of symmetric monoidal functors out
of a category with duals in any universe. -/
theorem isIso_funPostcomp_of_small_models (hB : IsSymmetricMonoidalComplete B)
    (hd : HasDuals B) : IsIso ((funPostcomp B ι).app (op (zeroIndex n))) :=
  CobordismLow.DimensionTwo.DualPart.isIso_postcomp
    (fun d ↦ ⟨(hι d.1 d.2).1, (hι d.1 d.2).2⟩) fun Z d x ↦
    value_mem_range_of_small_sources hB hd
      (fun B₀ hB₀ hd₀ ↦ value_mem_range_of_small_models hC B₀
        fun Y C₀ e hC₀ ↦ h Y C₀ e hC₀ B₀ hB₀ hd₀) Z d x

/-- Universality as a weak equivalence of spaces of functors. -/
theorem isWeakEquivalence_funPostcomp_of_small_models (hB : IsSymmetricMonoidalComplete B)
    (hd : HasDuals B) : IsWeakEquivalence ((funPostcomp B ι).app (op fun _ ↦ ⦋0⦌)) :=
  @isWeakEquivalence_of_isIso _ _ _ (isIso_funPostcomp_of_small_models hC hι h hB hd)

end CobordismLurie.DualizablePart

end
