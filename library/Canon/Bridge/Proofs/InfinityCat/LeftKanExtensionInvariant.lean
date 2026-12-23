/-
Left Kan extensions and natural equivalences over finite pointed sets.
-/
import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Cocones
import Canon.Bridge.Proofs.InfinityCat.Rectification.Transformations
import Canon.Bridge.Proofs.InfinityCat.Rectification.SectionEdges
import Canon.FactorizationHomology.SurfaceHomology
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitInvariance

/-!
# Left Kan extensions and natural equivalences

A map naturally equivalent over finite pointed sets to a left Kan extension at an object is one at
that object: an invertible transformation moves its cocone, with the vertex along the component at
the object, and so keeps colimit cocones.

## Main results

* `InfinityCat.IsLeftKanExtendedAt.of_areNaturallyEquivalentOver`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

noncomputable section

/-- A map naturally equivalent over finite pointed sets to a left Kan extension at an object is
a left Kan extension there. -/
theorem IsLeftKanExtendedAt.of_areNaturallyEquivalentOver {P V : SSet.{u}} {q : V ⟶ NFin.{u}}
    [hq : IsSymmetricMonoidal q] {p : P ⟶ NFin.{u}} {D : P.Subcomplex} {F G : P ⟶ V}
    (hFp : F ≫ q = p) (e : AreNaturallyEquivalentOver q F G)
    {m : (underlying p : SSet.{u}) _⦋0⦌} (hF : IsLeftKanExtendedAt q p D F m) :
    IsLeftKanExtendedAt q p D G m := by
  obtain ⟨H, h₀, h₁, hH, hHi⟩ := e.exists_invertibleTransformation
  rw [hFp] at hH
  have hin : InnerFibration q := hq.isCoCartesianFibration.1
  have : InnerFibration (show V ⟶ nerve FinPtd.{u} from q) := hin
  have : Quasicategory V := quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{u} from q)
  have : Quasicategory (underlying q : SSet.{u}) :=
    quasicategory_fibre (show V ⟶ nerve FinPtd.{u} from q) (NFin.pt 1)
  obtain ⟨h, x, hh, hx, hcol⟩ := hF
  let K : SSet.{u} := subcomplexOver p D m
  let c : K ⊗ Δ[1] ⟶ P := subcomplexOverCocone p D m ≫ (underlying p).ι
  have hc : c ≫ p = SSet.const (NFin.pt 1) := by
    rw [Category.assoc, fibre_ι_comp, SSet.comp_const]
  let L₀ : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ V := c ▷ Δ[1] ≫ H
  have hL₀ : L₀ ≫ q = SSet.const (NFin.pt 1) := by
    rw [Category.assoc, hH, whiskerRight_fst_assoc, hc, SSet.comp_const]
  let L : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ (underlying q : SSet.{u}) :=
    Subcomplex.lift L₀ (range_le_fibre q _ _ hL₀)
  have hL : L ≫ (underlying q).ι = L₀ := Subcomplex.lift_ι _ _
  have hm : p.app _ m.1 = NFin.pt 1 := (vertex_mem_fibre_iff p _ _).1 m.2
  have hy : G.app _ m.1 ∈ (underlying q).obj (op ⦋0⦌) := (vertex_mem_fibre_iff q _ _).2 (by
    rw [← h₁]
    exact (congrArg (fun k : P ⊗ Δ[1] ⟶ NFin.{u} => k.app (op ⦋0⦌)
      (m.1, stdSimplex.const 1 1 _)) hH).trans hm)
  have e₀ : ι₀ ≫ L = h := by
    rw [← cancel_mono (underlying q).ι, Category.assoc, hL, ι₀_comp_assoc, h₀, hh]
    exact Category.assoc _ _ _
  have heq : q.app _ (track H m.1) = NFin.σ 0 (NFin.pt.{u} 1) := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hH (op ⦋1⦌)) _).trans ?_
    exact (σ_naturality_apply p 0 m.1).trans (congrArg _ hm)
  let t : (underlying q : SSet.{u}) _⦋1⦌ := ⟨track H m.1,
    (Subcomplex.mem_ofSimplex_obj_iff (NFin.pt.{u} 1) _).2 ⟨SimplexCategory.σ 0, heq.symm⟩⟩
  have hδ : ∀ (i : Fin 2) (j : Fin 2), (∀ a : Fin 1, (i.succAbove a : Fin 2) = j) →
      ((underlying q : SSet.{u}).δ i t).1 = H.app (op ⦋0⦌) (m.1, stdSimplex.const 1 j _) :=
    fun i j hij => by
      show V.δ i (track H m.1) = _
      refine (δ_naturality_apply H i _).symm.trans (congrArg (H.app _) (Prod.ext ?_ ?_))
      · fin_cases i
        · exact δ_comp_σ_self_apply (S := P) (i := (0 : Fin 1)) m.1
        · exact δ_comp_σ_succ_apply (S := P) (i := (0 : Fin 1)) m.1
      · obtain rfl := hij 0
        exact stdSimplex.obj₀Equiv.injective (by fin_cases i <;> rfl)
  let ed : SSet.Edge x (⟨G.app _ m.1, hy⟩ : (underlying q : SSet.{u}) _⦋0⦌) := SSet.Edge.mk t
    (Subtype.ext ((hδ 1 0 (by decide)).trans
      ((ConcreteCategory.congr_hom (NatTrans.congr_app h₀ _) m.1).trans hx.symm)))
    (Subtype.ext ((hδ 0 1 (by decide)).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ _) m.1)))
  have hfib : ∀ (w : (underlying q : SSet.{u}) _⦋1⦌),
      IsEquivalenceEdge_o (Edge.mk' w.1) → IsEquivalenceEdge_o (Edge.mk' w) := fun w hw =>
    SSet.isEquivalenceEdge_of_fibre (F := (show V ⟶ nerve FinPtd.{u} from q))
      (j := (underlying q).ι) hasEquivalenceHornLifts (fibre_ι_comp q _)
      (fun u hu => ⟨Subcomplex.lift u (range_le_fibre q _ u hu), rfl⟩) w hw
  have hLi : (Homotopy.ofCylinder L rfl rfl).IsInvertible := by
    refine (isInvertibleTransformation_iff_isInvertible _).1
      ((isInvertibleTransformation_iff_edges _).2 fun z => hfib _ ?_)
    refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_
      ((isInvertibleTransformation_iff_edges H).1 hHi (c.app _ z))
    exact congrArg (fun w => H.app _ (w, stdSimplex.objMk₁ 1))
      (σ_naturality_apply c 0 z).symm
  refine ⟨ι₁ ≫ L, ⟨G.app _ m.1, hy⟩, ?_, rfl, ?_⟩
  · rw [Category.assoc, hL, ι₁_comp_assoc, h₁]
    exact Category.assoc _ _ _
  replace hcol := (isColimitCocone_iff_isColimitCylinder (C := (underlying q : SSet.{u}))).1 hcol
  rw [← e₀] at hcol
  refine (isColimitCocone_iff_isColimitCylinder (C := (underlying q : SSet.{u}))).2 ?_
  refine (IsColimitCylinder.iff_of_homotopy (Homotopy.ofCylinder L rfl rfl) hLi ed ?_ ?_).1 hcol
  · exact isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) rfl
      (hfib t ((isInvertibleTransformation_iff_edges H).1 hHi m.1))
  show ι₁ ▷ Δ[1] ≫ L = snd _ _ ≫ SSet.yonedaEquiv.symm t
  rw [← cancel_mono (underlying q).ι, Category.assoc, hL, Category.assoc]
  have hvert : ι₁ ≫ c = SSet.const m.1 := by
    show ι₁ ≫ ((subcomplexOver p D m).ι ▷ Δ[1] ≫ altSliceOver.cocone m) ≫ (underlying p).ι = _
    rw [Category.assoc, ι₁_comp_assoc, reassoc_of% altSliceOver.ι₁_cocone, SSet.const_comp,
      SSet.comp_const]
    rfl
  rw [← comp_whiskerRight_assoc, hvert]
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun z => ?_
  show _ = V.map (stdSimplex.objEquiv z.2).op (track H m.1)
  refine Eq.trans ?_ (NatTrans.naturality_apply H (stdSimplex.objEquiv z.2).op
    ((P.σ 0 m.1, stdSimplex.objMk₁ 1) : (P ⊗ Δ[1] : SSet.{u}) _⦋1⦌))
  refine congrArg (H.app n) (Prod.ext ?_ ?_)
  · refine Eq.trans ?_ (P.map_comp_apply _ _ m.1)
    exact congrArg (fun k => P.map k m.1)
      (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))
  · exact SSet.stdSimplex.ext _ _ fun a => by
      show stdSimplex.asOrderHom z.2 a = stdSimplex.asOrderHom
        (stdSimplex.objMk₁ (n := 1) 1 : (Δ[1] : SSet.{u}) _⦋1⦌) (stdSimplex.asOrderHom z.2 a)
      generalize stdSimplex.asOrderHom z.2 a = w
      fin_cases w <;> rfl

end

end InfinityCat
