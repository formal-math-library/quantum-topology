import Canon.Bridge.Proofs.InfinityCat.Directions.BarTransfer
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.ProductInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitInvariance

/-!
# Bar colimits in products

Sections, cocones and colimit cocones in a product are componentwise, so a product of diagrams
with bar colimits has them, and so has a diagram which is levelwise categorically equivalent to a
product of such diagrams.

## Main results

* `Canon.hasBarColimits_of_bijective`
* `Canon.hasBarColimits_of_isCategoricalEquivalence_pi`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon

open MultiSimplex

variable {ι : Type} {F : (MultiSimplex 1)ᵒᵖ ⥤ SSet.{u}}
  {G : ι → (MultiSimplex 1)ᵒᵖ ⥤ SSet.{u}} (hG : ∀ i k, SSet.Quasicategory ((G i).obj k))
  (π : ∀ i, F ⟶ G i)

include hG

/-- A product of diagrams with bar colimits has bar colimits. -/
theorem hasBarColimits_of_bijective
    (hπ : ∀ k m, Function.Bijective fun (x : (F.obj k).obj m) i ↦ ((π i).app k).app m x)
    (h : ∀ i, HasBarColimits (G i)) : HasBarColimits F := by
  intro s hs
  have key : ∀ i, _ := fun i ↦ h i (s.push (π i))
    ((NerveSection.isAlgebra_iff_of_bijective π hπ s _).1 hs i)
  refine ⟨?_, fun c c' hne d w θ hcore ⟨e, he⟩ hcol ↦ ?_⟩
  · have hex : ∀ i, ∃ η : (SSet.coconeSpace_o (barDiagram s ≫ (π i).app _)) _⦋0⦌,
        SSet.IsColimitCocone_o η := fun i ↦ by
      rw [← barDiagram_push]
      exact (key i).1
    choose η hη using hex
    obtain ⟨η₀, hη₀⟩ :=
      (SSet.coconeSpace_o.bijective_map_of_bijective (F := barDiagram s) (hπ _) _).2 η
    exact ⟨η₀, (SSet.isColimitCocone_iff_of_bijective (hπ _) η₀).2
      fun i ↦ Eq.mpr (congrArg SSet.IsColimitCocone_o (congrFun hη₀ i)) (hη i)⟩
  · refine (SSet.isColimitCocone_iff_of_bijective (hπ _) _).2 fun i ↦ ?_
    let θ' : SSet.Homotopy (d ≫ (π i).app _) (SSet.const (((π i).app _).app _ w)) :=
      SSet.Homotopy.ofCylinder (θ.h ≫ (π i).app _) (θ.h₀_assoc _)
        (by rw [θ.h₁_assoc, SSet.const_comp])
    have nat : ∀ g : (op two : (MultiSimplex 1)ᵒᵖ) ⟶ op (one 1),
        F.map g ≫ (π i).app _ = (π i).app _ ≫ (G i).map g := fun g ↦ (π i).naturality g
    have conv : ∀ g : (op two : (MultiSimplex 1)ᵒᵖ) ⟶ op (one 1),
        SSet.IsColimitCocone_o ((SSet.coconeSpace_o.map (d ≫ F.map g) ((π i).app _)).app _
          ((SSet.coconeSpace_o.map d (F.map g)).app _ (SSet.coconeSpace_o.ofHomotopy θ))) ↔
        SSet.IsColimitCocone_o ((SSet.coconeSpace_o.map (d ≫ (π i).app _) ((G i).map g)).app _
          (SSet.coconeSpace_o.ofHomotopy θ')) := fun g ↦ by
      refine SSet.isColimitCocone_congr (by rw [Category.assoc, nat, Category.assoc]) ?_ ?_
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app (nat g) _) w
      · show ((fst _ _ ▷ Δ[1] ≫ θ.h) ≫ F.map g) ≫ (π i).app _ =
          (fst _ _ ▷ Δ[1] ≫ θ.h ≫ (π i).app _) ≫ (G i).map g
        simp only [Category.assoc, nat]
    have := hG i (op (one 1))
    refine (conv _).2 ((key i).2 c c' hne _ _ θ' ?_ ?_
      ((conv _).1 ((SSet.isColimitCocone_iff_of_bijective (hπ _) _).1 hcol i)))
    · have hh : θ'.h ≫ (G i).map (cellMap c).op = (θ.h ≫ F.map (cellMap c).op) ≫ (π i).app _ := by
        show (θ.h ≫ (π i).app _) ≫ _ = _
        simp only [Category.assoc, nat]
      rw [hh]
      rintro m _ ⟨x, rfl⟩ φ
      refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _)
        (NatTrans.naturality_apply ((π i).app _) φ.op _) ?_
      exact SSet.isEquivalenceEdge_mk'_app (hcore m ⟨x, rfl⟩ φ) _
    · have := (SSet.AreEquivalentMaps.of_homotopy e he).postcomp ((π i).app _)
      rw [Category.assoc, nat, ← Category.assoc, ← barDiagram_push] at this
      exact this.exists_homotopy

/-- A diagram which is levelwise categorically equivalent to a product of diagrams with bar
colimits has bar colimits. -/
theorem hasBarColimits_of_isCategoricalEquivalence_pi
    (hF : ∀ k, SSet.Quasicategory (F.obj k))
    (hπ : ∀ k, SSet.IsCategoricalEquivalence_o (Pi.lift fun i ↦ (π i).app k))
    (h : ∀ i, HasBarColimits (G i)) : HasBarColimits F := by
  let P : (MultiSimplex 1)ᵒᵖ ⥤ SSet.{u} :=
    { obj := fun k ↦ ∏ᶜ fun i ↦ (G i).obj k
      map := fun f ↦ Limits.Pi.map fun i ↦ (G i).map f
      map_id := fun k ↦ Pi.hom_ext _ _ fun i ↦ by simp
      map_comp := fun f g ↦ Pi.hom_ext _ _ fun i ↦ by simp }
  let φ : F ⟶ P :=
    { app := fun k ↦ Pi.lift fun i ↦ (π i).app k
      naturality := fun k l f ↦ Pi.hom_ext _ _ fun i ↦ by simp [P] }
  have hP : ∀ k, SSet.Quasicategory (P.obj k) := fun k ↦
    have := fun i ↦ hG i k
    SSet.quasicategory_pi
  refine (hasBarColimits_iff_of_isCategoricalEquivalence hF hP φ hπ).2 ?_
  exact hasBarColimits_of_bijective hG (F := P)
    (fun i ↦ { app := fun k ↦ Pi.π (fun i ↦ (G i).obj k) i
               naturality := fun k l f ↦ Pi.map_π (fun i ↦ (G i).map f) i })
    (fun k m ↦ SSet.bijective_of_isLimit_fan (productIsProduct fun i ↦ (G i).obj k) m) h

end Canon
