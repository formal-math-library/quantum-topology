import Canon.Other.Proofs.HigherCategory.Morita.RelativeTensor
import Canon.Other.Proofs.Lemmas.HigherCategory.CoconeReindex
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.TrivialFibrationInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalentMapsInvertible
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.HomotopyLifts
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.PathStart
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.TrivialFibrationEquivalence

/-!
# Bar colimits along levelwise equivalences

Sections, cocones and invertible homotopies lift along levelwise trivial fibrations of diagrams of
quasicategories, so such a map preserves and reflects having bar colimits; through the diagram of
invertible paths, every levelwise categorical equivalence does.

## Main results

* `Canon.hasBarColimits_iff_of_isCategoricalEquivalence`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial Limits
open CartesianMonoidalCategory (fst snd lift)
open SSet.modelCategoryQuillen

universe u

namespace SSet

variable {K A A' B B' : SSet.{u}}

/-- Along a square whose second side is a trivial fibration a cocone and its image are sent to
colimit cocones at the same time. -/
theorem isColimitCocone_map_iff_of_square {a : B ⟶ B'} {b : A ⟶ A'} {g : A ⟶ B} {g' : A' ⟶ B'}
    (ha : (MorphismProperty.monomorphisms SSet.{u}).rlp a) (sq : g ≫ a = b ≫ g')
    {d : K ⟶ A} {d' : K ⟶ A'} {w : A _⦋0⦌} {w' : A' _⦋0⦌} (hd : d ≫ b = d')
    (hw : b.app _ w = w') (θ : Homotopy d (const w)) (θ' : Homotopy d' (const w'))
    (hθ : θ.h ≫ b = θ'.h) :
    IsColimitCocone_o ((coconeSpace_o.map d g).app _ (coconeSpace_o.ofHomotopy θ)) ↔
      IsColimitCocone_o ((coconeSpace_o.map d' g').app _ (coconeSpace_o.ofHomotopy θ')) := by
  refine (isColimitCocone_map_iff_of_rlp (d ≫ g) ha _).symm.trans
    (isColimitCocone_congr (by rw [Category.assoc, sq, reassoc_of% hd]) ?_ ?_)
  · show a.app _ (g.app _ w) = g'.app _ w'
    rw [← hw]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app sq _) w
  · show ((fst _ _ ▷ Δ[1] ≫ θ.h) ≫ g) ≫ a = (fst _ _ ▷ Δ[1] ≫ θ'.h) ≫ g'
    rw [← hθ]
    simp only [Category.assoc, sq]

/-- A trivial fibration is surjective on vertices. -/
theorem exists_vertex_of_rlp {p : A ⟶ B}
    (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p) (v : B _⦋0⦌) :
    ∃ u : A _⦋0⦌, p.app _ u = v := by
  obtain ⟨l, -, hl⟩ := exists_lift_of_family hp (ι := Empty) (Z := fun e ↦ e.elim)
    (fun e ↦ e.elim) (fun e ↦ e.elim) (yonedaEquiv.symm v) (fun e ↦ e.elim) fun e ↦ e.elim
  exact ⟨yonedaEquiv l, by rw [← yonedaEquiv_comp, hl, Equiv.apply_symm_apply]⟩

/-- A homotopy to a constant map lifts along a trivial fibration. -/
theorem exists_lift_homotopy_const {p : A ⟶ B}
    (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p) {d : K ⟶ B} {w : B _⦋0⦌}
    (θ : Homotopy d (const w)) :
    ∃ (d' : K ⟶ A) (w' : A _⦋0⦌) (θ' : Homotopy d' (const w')),
      d' ≫ p = d ∧ p.app _ w' = w ∧ θ'.h ≫ p = θ.h := by
  obtain ⟨w', hw⟩ := exists_vertex_of_rlp hp w
  obtain ⟨l, hl, hlp⟩ := exists_lift_of_family hp (fun _ : Unit ↦ (ι₁ : K ⟶ K ⊗ Δ[1]))
    (fun _ ↦ const w') θ.h (fun _ ↦ by rw [θ.h₁, const_comp, hw])
    fun _ _ m z z' h ↦ congrArg _ (congrArg Prod.fst h :)
  exact ⟨ι₀ ≫ l, w', Homotopy.ofCylinder l rfl (hl ()),
    by rw [Category.assoc, hlp, θ.h₀], hw, hlp⟩

/-- A map into the core after a map is one into the core, for a trivial fibration. -/
theorem range_le_core_iff_of_rlp {p : A ⟶ B}
    (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p) {f : K ⟶ A} :
    Subcomplex.range (f ≫ p) ≤ core B ↔ Subcomplex.range f ≤ core A := by
  constructor
  · rintro h m _ ⟨x, rfl⟩ e
    refine isEquivalenceEdge_of_rlp hp (isEquivalenceEdge_of_edge_eq (e := Edge.mk' _)
      (NatTrans.naturality_apply p e.op _).symm (h m ⟨x, rfl⟩ e))
  · rintro h m _ ⟨x, rfl⟩ e
    exact isEquivalenceEdge_of_edge_eq (e := Edge.mk' _)
      (NatTrans.naturality_apply p e.op _)
      (isEquivalenceEdge_mk'_app (h m ⟨x, rfl⟩ e) p)

end SSet

namespace Canon

open MultiSimplex

variable {F G : (MultiSimplex 1)ᵒᵖ ⥤ SSet.{u}}

/-- The bar diagram of a pushed section is the image of the bar diagram. -/
theorem barDiagram_push (s : NerveSection (nerveMap (ObjectProperty.ι _ ⋙ Over.forget two :
    CellularOver two ⥤ MultiSimplex 1).op) F) (α : F ⟶ G) :
    barDiagram (s.push α) = barDiagram s ≫ α.app (op (one 1)) := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (α.naturality _) m) _).symm

/-- Levelwise trivial fibrations preserve and reflect having bar colimits. -/
theorem hasBarColimits_iff_of_rlp (hG : ∀ k, SSet.Quasicategory (G.obj k)) (α : F ⟶ G)
    (hα : ∀ k, (MorphismProperty.monomorphisms SSet.{u}).rlp (α.app k)) :
    HasBarColimits G ↔ HasBarColimits F := by
  have hF : ∀ k, SSet.Quasicategory (F.obj k) := fun k ↦
    have := hG k
    SSet.quasicategory_of_rlp (hα k)
  have := hF (op (one 1))
  have := hG (op (one 1))
  have he := SSet.isCategoricalEquivalence_of_rlp (hα (op (one 1)))
  constructor
  · intro h s hs
    obtain ⟨⟨η, hη⟩, h₂⟩ := h (s.push α) ((s.isAlgebra_push_iff hα _).2 hs)
    refine ⟨?_, fun c c' hne d w θ hcore ⟨e, he'⟩ hcol ↦ ?_⟩
    · obtain ⟨η₁, hη₁⟩ : ∃ η₁ : (SSet.coconeSpace_o (barDiagram s ≫ α.app _)) _⦋0⦌,
          SSet.IsColimitCocone_o η₁ := by
        rw [← barDiagram_push]
        exact ⟨η, hη⟩
      obtain ⟨η', rfl⟩ := SSet.exists_vertex_of_rlp
        (SSet.coconeSpace_o.rlp_map (barDiagram s) (hα _)) η₁
      exact ⟨η', (SSet.isColimitCocone_map_iff_of_rlp _ (hα _) _).1 hη₁⟩
    · let θ' : SSet.Homotopy (d ≫ α.app _) (SSet.const ((α.app _).app _ w)) :=
        SSet.Homotopy.ofCylinder (θ.h ≫ α.app _) (θ.h₀_assoc _)
          (by rw [θ.h₁_assoc, SSet.const_comp])
      have hcell : ∀ g : (op two : (MultiSimplex 1)ᵒᵖ) ⟶ op (one 1),
          F.map g ≫ α.app _ = α.app _ ≫ G.map g := fun g ↦ α.naturality g
      refine (SSet.isColimitCocone_map_iff_of_square (hα _) (hcell _) rfl rfl θ θ' rfl).2
        (h₂ c c' hne _ _ θ' ?_ ?_
          ((SSet.isColimitCocone_map_iff_of_square (hα _) (hcell _) rfl rfl θ θ' rfl).1 hcol))
      · refine Eq.mpr (congrArg (fun f ↦ SSet.Subcomplex.range f ≤ SSet.core _) ?_)
          ((SSet.range_le_core_iff_of_rlp (hα _)).2 hcore)
        show (θ.h ≫ α.app _) ≫ G.map _ = (θ.h ≫ F.map _) ≫ α.app _
        rw [Category.assoc, Category.assoc, hcell]
      · have := ((SSet.AreEquivalentMaps.of_homotopy e he').postcomp (α.app _))
        rw [Category.assoc, hcell, ← Category.assoc, ← barDiagram_push] at this
        exact this.exists_homotopy
  · intro h t ht
    obtain ⟨s, -, hs⟩ := NerveSection.exists_lift_of_rlp α hα (S := ⊥)
      { app := fun x ↦ x.2.elim, compat := fun g x ↦ x.2.elim } t fun x ↦ x.2.elim
    obtain rfl : s.push α = t := NerveSection.ext (funext fun {m} ↦ funext fun x ↦ hs x)
    obtain ⟨⟨η, hη⟩, h₂⟩ := h s ((s.isAlgebra_push_iff hα _).1 ht)
    refine ⟨?_, fun c c' hne d w θ hcore ⟨e, he'⟩ hcol ↦ ?_⟩
    · rw [barDiagram_push]
      exact ⟨_, (SSet.isColimitCocone_map_iff_of_rlp _ (hα _) η).2 hη⟩
    · obtain ⟨d', w', θ', hd, hw, hθ⟩ := SSet.exists_lift_homotopy_const (hα _) θ
      have hcell : ∀ g : (op two : (MultiSimplex 1)ᵒᵖ) ⟶ op (one 1),
          F.map g ≫ α.app _ = α.app _ ≫ G.map g := fun g ↦ α.naturality g
      refine (SSet.isColimitCocone_map_iff_of_square (hα _) (hcell _) hd hw θ' θ hθ).1
        (h₂ c c' hne _ _ θ' ?_ ?_
          ((SSet.isColimitCocone_map_iff_of_square (hα _) (hcell _) hd hw θ' θ hθ).2 hcol))
      · refine (SSet.range_le_core_iff_of_rlp (hα _)).1 ?_
        rw [Category.assoc, hcell, reassoc_of% hθ]
        exact hcore
      · refine SSet.AreEquivalentMaps.exists_homotopy (SSet.AreEquivalentMaps.of_postcomp he ?_)
        rw [Category.assoc, hcell, reassoc_of% hd, ← barDiagram_push]
        exact SSet.AreEquivalentMaps.of_homotopy e he'

/-- Levelwise categorical equivalences preserve and reflect having bar colimits. -/
theorem hasBarColimits_iff_of_isCategoricalEquivalence
    (hF : ∀ k, SSet.Quasicategory (F.obj k)) (hG : ∀ k, SSet.Quasicategory (G.obj k))
    (φ : F ⟶ G) (h : ∀ k, SSet.IsCategoricalEquivalence_o (φ.app k)) :
    HasBarColimits F ↔ HasBarColimits G := by
  have hs : ∀ k, (MorphismProperty.monomorphisms SSet.{u}).rlp
      ((SSet.pathDiagramStart φ).app k) := fun k ↦ have := hG k; SSet.rlp_pathStart (φ.app k)
  have he : ∀ k, (MorphismProperty.monomorphisms SSet.{u}).rlp
      ((SSet.pathDiagramEnd φ).app k) := fun k ↦
    have := hG k
    have := hF k
    SSet.rlp_pathEnd (h k).hasHomotopyLifts
  exact (hasBarColimits_iff_of_rlp hF _ hs).trans (hasBarColimits_iff_of_rlp hG _ he).symm

end Canon
