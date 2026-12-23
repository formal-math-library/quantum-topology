import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.Vertices
import Canon.HigherFusion.Ribbon.Proofs.BeadCalculus
import Canon.HigherFusion.Ribbon.Proofs.BoxIndex

/-!
# Every rigid braided category is a vertex

Rigid braided monoidal (∞,1)-categories have graphical calculi, so each of them is a vertex of the
∞-groupoid `Brd`, and cells lose nothing of a triple simplicial space, so the components of `Brd`
are these categories up to equivalence.

## Main results

* `Supplements.exists_vertex_of_isKMonoidal`
* `Supplements.mk_eq_mk_iff_areEquivalent`
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherFusion

namespace Supplements

variable {Y Y' : NUpleSimplicialSpace.{0} 3}

/-- **Every rigid braided category is a vertex of `Brd`.** -/
theorem exists_vertex_of_isKMonoidal (hY : IsKMonoidal 2 0 Y) (ha : HasAdjoints Y) :
    ∃ (x : Brd _⦋0⦌) (Γ : FramedPictureKanExtension Y),
      Nonempty (Γ.G ≅ solidFramings.atVertex 0 1 ⋙ x.1) :=
  let ⟨Γ⟩ := nonempty_graphicalCalculus_of_isKMonoidal hY ha
  exists_vertex hY ha Γ

section Reindex

variable {C D : Type} [SmallCategory C] [SmallCategory D] {F F' : D ⥤ SSet.{0}}

/-- Diagrams of Kan complexes are equivalent exactly when a coherent transformation whose components
are weak equivalences joins them. -/
theorem areEquivalent_iff_exists_component (hF' : ∀ d, SSet.KanComplex (F'.obj d)) :
    AreEquivalent F F' ↔
      ∃ c : (coherentNat F F') _⦋0⦌, ∀ d, IsWeakEquivalence (coherentNat.component c d) := by
  refine ⟨fun ⟨M, a, a', _, ha, ha'⟩ => ?_, fun ⟨c, hc⟩ => .of_component hF' c hc⟩
  obtain ⟨v, hv, -⟩ := coherentNat.exists_isWeakEquivalence_component a' (𝟙 F') ha'
    (fun _ => isWeakEquivalence_id _) hF'
  refine ⟨(coherentNat.precomp a F').app _ v, fun d => ?_⟩
  rw [FusionFieldTheory.component_precomp]
  exact (ha d).comp (hv d)

/-- If restriction along a functor that reaches all objects loses no coherent transformations, it
loses no equivalences. -/
theorem AreEquivalent.of_reindex (Φ : C ⥤ D) (hΦ : Function.Surjective Φ.obj)
    (hF' : ∀ d, SSet.KanComplex (F'.obj d)) (h : IsWeakEquivalence (coherentNat.reindex Φ F F'))
    (e : AreEquivalent (Φ ⋙ F) (Φ ⋙ F')) : AreEquivalent F F' := by
  obtain ⟨c, hc⟩ := (areEquivalent_iff_exists_component (F' := Φ ⋙ F') fun _ => hF' _).1 e
  obtain ⟨v, hv⟩ := h.bijective_mapπ₀.2 (SSet.π₀.mk c)
  obtain ⟨w, rfl⟩ := SSet.π₀.mk_surjective v
  rw [SSet.mapπ₀_mk] at hv
  refine .of_component hF' w fun d => ?_
  obtain ⟨b, rfl⟩ := hΦ d
  rw [← FusionFieldTheory.component_reindex]
  exact (hc b).of_homotopyClass_eq (coherentNat.homotopyClass_component_eq hv.symm b)

end Reindex

/-- **The components of `Brd` are the rigid braided categories up to equivalence.** -/
theorem mk_eq_mk_iff_areEquivalent (hY : ∀ k, SSet.KanComplex (Y.obj k))
    (hY' : ∀ k, SSet.KanComplex (Y'.obj k)) {Γ : FramedPictureKanExtension Y}
    {Γ' : FramedPictureKanExtension Y'} {x x' : Brd _⦋0⦌}
    (e : Γ.G ≅ solidFramings.atVertex 0 1 ⋙ x.1) (e' : Γ'.G ≅ solidFramings.atVertex 0 1 ⋙ x'.1) :
    SSet.π₀.mk x = SSet.π₀.mk x' ↔ AreEquivalent Y Y' :=
  (mk_eq_mk_iff hY hY' e e').trans ⟨.of_reindex BoxCell.toIndex.op
    (fun k => ⟨op (Cell.standard fun i => (k.unop i).len), rfl⟩) hY'
      (isWeakEquivalence_reindex_toIndex hY' Y), fun h => h.restrict _⟩

end Supplements
