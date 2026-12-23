import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.HomotopyValues
import Canon.Bridge.Proofs.InfinityCat.LinearColimits.BarEnds
import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.Cocontinuous
import Canon.Lemmas.InfinityCat.ForgetConservative

/-!
# The values of an exterior product over `[0]`

Every pair of objects of `B` and `C` is, up to equivalence, the pair of components of an object
over `[0]` of the bar construction, so every `bf b ⊗ cf c` is a value of an exterior product
(Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, proof of Theorem 4.7).

## Main results

* `InfinityCat.functorBar.exists_markedColours_iso`: objects over `[0]` with given components.
* `InfinityCat.IsExteriorProduct.Operations.exists_valueColours_iso`: every `bf b ⊗ cf c` is a
  value.
* `InfinityCat.IsExteriorProduct.Operations.exists_isInvertibleEdge_value`: an object equivalent
  to such a product receives an invertible edge from a value.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace InfinityCat

open Operators SymmetricMonoidalInfinityCategory

/-- An equivalence of infinity-categories meets every object up to an invertible edge. -/
theorem IsEquivalence.exists_iso_app {X Y : SSet.{u}} {F : X ⟶ Y} (hF : IsEquivalence F)
    (y : Y _⦋0⦌) : ∃ x, Nonempty ((mapHomotopyCategory ((truncation 2).map F)).obj
      (HomotopyCategory.mk x) ≅ HomotopyCategory.mk (V := (truncation 2).obj Y) y) := by
  obtain ⟨-, hY, G, -, H, h₀, h₁, hH⟩ := hF
  let e := MapEdge.component H h₀ h₁ y
  have he : IsInvertibleEdge e := isInvertibleEdge_of_edge_eq
    (f := Edge.mk' (SSet.yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫ H))) rfl (hH y)
  exact ⟨G.app _ y, ⟨@asIso _ _ _ _ (HomotopyCategory.homMk e.toTruncated)
    ((SSet.isInvertibleEdge_iff_isIso_homMk e).1 ((isInvertibleEdge_iff_edge e).1 he))⟩⟩

/-- Isomorphic objects over `{*, 1}` come from objects joined by an invertible edge. -/
theorem exists_isInvertibleEdge_of_assocColours_iso {E : SymmetricMonoidalInfinityCategory.{u}}
    {x y : (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u}) _⦋0⦌}
    (i : (assocColours E).obj (HomotopyCategory.mk x) ≅
      (assocColours E).obj (HomotopyCategory.mk y)) :
    ∃ e : Edge x y, IsInvertibleEdge e := by
  have := E.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory (underlying E.proj : SSet.{u}) := quasicategory_fibre _ _
  have := isIso_associativeUnderlying E.proj
  let j := (underlyingToColours E).preimageIso i
  obtain ⟨k, hk⟩ := TwoCells.exists_homMk_eq j.hom
  have hk' : IsInvertibleEdge k := (isInvertibleEdge_iff_edge k).2
    ((SSet.isInvertibleEdge_iff_isIso_homMk k).2 (by rw [hk]; exact j.isIso_hom))
  have e : ∀ z : (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u}) _⦋0⦌,
      (inv (associativeUnderlying E.proj)).app _ ((associativeUnderlying E.proj).app _ z) = z :=
    fun z => ConcreteCategory.congr_hom
      (NatTrans.congr_app (IsIso.hom_inv_id (associativeUnderlying E.proj)) (op ⦋0⦌)) z
  refine ⟨Edge.mk ((inv (associativeUnderlying E.proj)).app _ k.edge) ?_ ?_,
    isInvertibleEdge_of_edge_eq (f := k.map (inv (associativeUnderlying E.proj))) rfl
      (hk'.map _)⟩
  · exact ((k.map (inv (associativeUnderlying E.proj))).src_eq).trans (e x)
  · exact ((k.map (inv (associativeUnderlying E.proj))).tgt_eq).trans (e y)

variable {A : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {B C E : SymmetricMonoidalInfinityCategory.{u}}
  {f : A ⟶ associativeMonoidalTotal B.proj} {g : A ⟶ associativeMonoidalTotal C.proj}

namespace functorBar

/-- Every pair of objects is, up to isomorphism, the pair of components of an object over `[0]`
of the bar construction. -/
theorem exists_markedColours_iso (hp : IsDeltaMonoidal 1 p)
    (hf : IsMonoidalFunctor p (associativeMonoidal B.proj) f)
    (hg : IsMonoidalFunctor p (associativeMonoidal C.proj) g)
    (b : (deltaUnderlying 1 (associativeMonoidal B.proj) : SSet.{u}) _⦋0⦌)
    (c : (deltaUnderlying 1 (associativeMonoidal C.proj) : SSet.{u}) _⦋0⦌) :
    ∃ v : (fibre (IsExteriorProduct.barProj f g p) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) _⦋0⦌,
      Nonempty ((rightModuleOfFunctor.markedColours hf.1).obj
          (HomotopyCategory.mk ((fibreFst p f g _).app _ v)) ≅
        (assocColours B).obj (HomotopyCategory.mk b)) ∧
      Nonempty ((leftModuleOfFunctor.markedColours hg.1).obj
          (HomotopyCategory.mk ((fibreSnd p f g _).app _ v)) ≅
        (assocColours C).obj (HomotopyCategory.mk c)) := by
  have hB := isDeltaMonoidal_associativeMonoidal (hq := B.isSymmetricMonoidal) B.proj
  have hC := isDeltaMonoidal_associativeMonoidal (hq := C.isSymmetricMonoidal) C.proj
  obtain ⟨b', ⟨ib⟩⟩ := (rightModuleOfFunctor.isEquivalence_fibreSource hp hB hf).exists_iso_app b
  obtain ⟨c', ⟨ic⟩⟩ := (leftModuleOfFunctor.isEquivalence_fibreSource hp hC hg).exists_iso_app c
  have := (hf.isCoCartesianFibration_rightModule hp.isCoCartesianFibration
    hB.isCoCartesianFibration).1
  have := (hg.isCoCartesianFibration_module hp.isCoCartesianFibration
    hC.isCoCartesianFibration).1
  let bc : ((tensoredUnderlying p (rightModuleOfFunctor.toAlgebra (associativeMonoidal B.proj) f) :
        SSet.{u}) ⊗ (tensoredUnderlying p
          (leftModuleOfFunctor.toAlgebra (associativeMonoidal C.proj) g) : SSet.{u})) _⦋0⦌ :=
    (b', c')
  obtain ⟨v, ⟨iv⟩⟩ := (isEquivalence_barEnds hp (leftModuleOfFunctor.isIsofibration_toAlgebra
    hp.isCoCartesianFibration hC.isCoCartesianFibration)).exists_iso_app bc
  let i₀ := (mapHomotopyCategory ((truncation 2).map (fst _ _))).mapIso iv
  let i₁ := (mapHomotopyCategory ((truncation 2).map (snd _ _))).mapIso iv
  exact ⟨v, ⟨(rightModuleOfFunctor.markedColours hf.1).mapIso i₀ ≪≫ (assocColours B).mapIso ib⟩,
    ⟨(leftModuleOfFunctor.markedColours hg.1).mapIso i₁ ≪≫ (assocColours C).mapIso ic⟩⟩

end functorBar

namespace IsExteriorProduct.Operations

open functorBar

variable {P : functorBar (associativeMonoidal B.proj) (associativeMonoidal C.proj) f g ⟶
    (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u})}
  {bf : B.total ⟶ E.total} {cf : C.total ⟶ E.total} (O : Operations P p bf cf)
  (hbf : IsSymmetricMonoidalFunctor B E bf) (hcf : IsSymmetricMonoidalFunctor C E cf)
  (hf : IsMonoidalFunctor p (associativeMonoidal B.proj) f)
  (hg : IsMonoidalFunctor p (associativeMonoidal C.proj) g) (hp : IsDeltaMonoidal 1 p)

include O hp hf hg in
/-- **Every `bf b ⊗ cf c` is a value of an exterior product.** -/
theorem exists_valueColours_iso
    (b : (deltaUnderlying 1 (associativeMonoidal B.proj) : SSet.{u}) _⦋0⦌)
    (c : (deltaUnderlying 1 (associativeMonoidal C.proj) : SSet.{u}) _⦋0⦌) :
    ∃ v : (fibre (barProj f g p) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) _⦋0⦌,
      Nonempty ((valueColours P p).obj (HomotopyCategory.mk v) ≅
        (colourFunctor (isOperatorCategory_homotopyIndex B) (isOperatorCategory_homotopyIndex E)
            (ofSymMon hbf)).obj ((assocColours B).obj (HomotopyCategory.mk b)) ⊗
          (colourFunctor (isOperatorCategory_homotopyIndex C) (isOperatorCategory_homotopyIndex E)
            (ofSymMon hcf)).obj ((assocColours C).obj (HomotopyCategory.mk c))) := by
  obtain ⟨v, ⟨ib⟩, ⟨ic⟩⟩ := exists_markedColours_iso hp hf hg b c
  exact ⟨v, ⟨valueIso O hbf hcf hf hg v ≪≫ tensorIso
    ((colourFunctor (isOperatorCategory_homotopyIndex B) (isOperatorCategory_homotopyIndex E)
      (ofSymMon hbf)).mapIso ib)
    ((colourFunctor (isOperatorCategory_homotopyIndex C) (isOperatorCategory_homotopyIndex E)
      (ofSymMon hcf)).mapIso ic)⟩⟩

include O hp hf hg in
/-- An object isomorphic to some `bf b ⊗ cf c` receives an invertible edge from a value. -/
theorem exists_isInvertibleEdge_value
    {s : (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u}) _⦋0⦌}
    {b : (deltaUnderlying 1 (associativeMonoidal B.proj) : SSet.{u}) _⦋0⦌}
    {c : (deltaUnderlying 1 (associativeMonoidal C.proj) : SSet.{u}) _⦋0⦌}
    (i : (assocColours E).obj (HomotopyCategory.mk s) ≅
      (colourFunctor (isOperatorCategory_homotopyIndex B) (isOperatorCategory_homotopyIndex E)
          (ofSymMon hbf)).obj ((assocColours B).obj (HomotopyCategory.mk b)) ⊗
        (colourFunctor (isOperatorCategory_homotopyIndex C) (isOperatorCategory_homotopyIndex E)
          (ofSymMon hcf)).obj ((assocColours C).obj (HomotopyCategory.mk c))) :
    ∃ (k : (functorBar (associativeMonoidal B.proj) (associativeMonoidal C.proj) f g) _⦋0⦌)
      (e : Edge (P.app _ k) s), IsInvertibleEdge e := by
  obtain ⟨v, ⟨j⟩⟩ := exists_valueColours_iso O hbf hcf hf hg hp b c
  exact ⟨v.1, exists_isInvertibleEdge_of_assocColours_iso (x := P.app _ v.1) (j ≪≫ i.symm)⟩

end IsExteriorProduct.Operations

end InfinityCat
