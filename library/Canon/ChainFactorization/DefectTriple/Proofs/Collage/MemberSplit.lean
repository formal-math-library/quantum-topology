/-
In an operadic nerve the slices over a family split into those over its members.
-/
import Canon.Bridge.Proofs.InfinityCat.DiskKanExtension.Transformation
import Canon.Bridge.Proofs.InfinityCat.SliceProducts
import Canon.Lemmas.InfinityCat.OperadicNerveMemberEdge
import Canon.Lemmas.InfinityCat.OperadicNerveMemberSimplexSum

/-!
# Slices over families split over the members

For a property of objects, the simplices over the identity in the slice over a family, on the
families all whose members have the property, are the product of those over its members: taking
the members pushes to the coordinates.

See more: Lurie, *Higher algebra*, Proposition 3.1.3.20.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.memberMap`: taking the member of an index, on fibres.
* `FieldTheoryResults.DefectTriple.splitsInto_members`: the splitting.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory Opposite SSet InfinityCat
open InfinityCat.Rectification (idPart toSegalNerve)
open InfinityCat.DiskKanExtension Canon.RelativeExtension Limits

noncomputable section

namespace FieldTheoryResults.DefectTriple

open OperadicNerve

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  (U : C ⥤ Type u) (hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2)

/-- Taking the member of an index, from the families of a length to those of length one. -/
def memberMap (m : ℕ) (i : Fin m) :
    (fibre (proj U hC) (NFin.pt.{u + 1} m) : SSet.{u + 1}) ⟶ fibre (proj U hC) (NFin.pt 1) :=
  SSet.Subcomplex.lift (ι₁ ≫ memberTransformation U hC m i) (range_le_fibre _ _ _ (by
    rw [Category.assoc, memberTransformation_comp_proj, ι₁_snd_yonedaEquiv_symm]
    exact congrArg SSet.const (NFin.rho.{u + 1} m i).tgt_eq))

variable {U hC}

/-- Simplices over a length with the same members are equal. -/
theorem eq_of_memberMap_eq {m : ℕ} {a : SimplexCategoryᵒᵖ}
    {x y : (fibre (proj U hC) (NFin.pt.{u + 1} m) : SSet.{u + 1}).obj a}
    (h : ∀ i, (memberMap U hC m i).app a x = (memberMap U hC m i).app a y) : x = y :=
  Subtype.ext (eq_of_memberSimplex_eq (isOver_of_mem_ofSimplex x.2) (isOver_of_mem_ofSimplex y.2)
    fun i => congrArg Subtype.val (h i))

/-- Members exist for all simplices of single members. -/
theorem exists_memberMap_eq {m : ℕ} {a : SimplexCategoryᵒᵖ}
    (w : Fin m → (fibre (proj U hC) (NFin.pt.{u + 1} 1) : SSet.{u + 1}).obj a) :
    ∃ x, ∀ i, (memberMap U hC m i).app a x = w i := by
  obtain ⟨σ, hσ, hw⟩ := exists_memberSimplex_eq (fun i => (w i).1)
    fun i => isOver_of_mem_ofSimplex (w i).2
  exact ⟨⟨σ, mem_ofSimplex_of_isOver hσ⟩, fun i => Subtype.ext (hw i)⟩

variable (P : C → Prop)

/-- A family has members with a property when its single members have it. -/
theorem forall_member_of_memberMap {m : ℕ}
    {v : (fibre (proj U hC) (NFin.pt.{u + 1} m) : SSet.{u + 1}) _⦋0⦌}
    (h : ∀ i, ∀ j, P ((family ((memberMap U hC m i).app _ v).1).2 j))
    (j : Fin (family v.1).1) : P ((family v.1).2 j) :=
  h (Fin.cast ((isOver_of_mem_ofSimplex v.2).card ⟨0⟩) j) (0 : Fin 1)

/-- A single member of a family has the property of all members. -/
theorem forall_memberMap {m : ℕ} (i : Fin m)
    (v : (fibre (proj U hC) (NFin.pt.{u + 1} m) : SSet.{u + 1}) _⦋0⦌)
    (h : ∀ j, P ((family v.1).2 j)) (j : Fin (family ((memberMap U hC m i).app _ v).1).1) :
    P ((family ((memberMap U hC m i).app _ v).1).2 j) :=
  h _

variable (U hC)

/-- **The slice over a family splits into those over its members.** -/
theorem splitsInto_members (Q : SSet.{u + 1} → Prop)
    (hQ : ∀ y : (OperadicNerve U hC) _⦋0⦌, (proj U hC).app _ y = NFin.pt 1 →
      Q (idPart (proj U hC) (fun v => ∀ j, P ((family v).2 j)) y : SSet.{u + 1}))
    (x : (OperadicNerve U hC) _⦋0⦌) :
    SplitsInto (proj U hC) (fun v => ∀ j, P ((family v).2 j)) Q x := by
  let π := proj U hC
  let P' : (OperadicNerve U hC) _⦋0⦌ → Prop := fun v => ∀ j, P ((family v).2 j)
  let n := (vertexObj (π ≫ toSegalNerve) x).card
  have hx : π.app _ x = NFin.pt n := ComposableArrows.ext₀ rfl
  let x' : (fibre π (NFin.pt n) : SSet.{u + 1}) _⦋0⦌ := ⟨x, (vertex_mem_fibre_iff _ _ _).2 hx⟩
  let y : Fin n → (fibre π (NFin.pt 1) : SSet.{u + 1}) _⦋0⦌ := fun i =>
    (memberMap U hC n i).app _ x'
  have hy : ∀ i, π.app _ (y i).1 = NFin.pt 1 := fun i => (vertex_mem_fibre_iff _ _ _).1 (y i).2
  have hpush : ∀ i : Fin n,
      ∃ r : (idPart π P' x : SSet.{u + 1}) ⟶ (idPart π P' (y i).1 : SSet.{u + 1}),
        IsCoordinatePush π P' (x := x) i r ∧ ∀ a σ, (r.app a σ).1.1.1 =
          ((memberMap U hC n i).app (op ⦋a.unop.len + 1⦌) (fibreSimplex hx σ)).1 := fun i =>
    isCoordinatePush_of_transformation
      ⟨memberTransformation_comp_proj U hC n i,
        isCoCartesianEdge_memberTransformation_component U hC n i⟩
      (ι₀_comp_memberTransformation U hC n i) rfl (forall_memberMap P i) x' i rfl
  choose r hr hr₁ using hpush
  refine ⟨fun i => (y i).1, r, hr, ?_, fun i => hQ _ (hy i)⟩
  have : IsIso (Pi.lift r) := by
    refine isIso_pi_lift_of_bijective _ _ (fun a σ σ' h => ?_) fun a w => ?_
    · refine Subtype.ext (Subtype.ext (Subtype.ext ?_))
      have e : fibreSimplex hx σ = fibreSimplex hx σ' := eq_of_memberMap_eq fun i =>
        Subtype.ext ((hr₁ i a σ).symm.trans
          ((congrArg (fun z => z.1.1.1) (h i)).trans (hr₁ i a σ')))
      exact congrArg (fun z => z.1) e
    · obtain ⟨z, hz⟩ := exists_memberMap_eq (fun i => fibreSimplex (hy i) (w i))
      have hlast : (fibre π (NFin.pt n) : SSet.{u + 1}).map
          (vertexMap (Fin.last (a.unop.len + 1))).op z = x' := by
        refine eq_of_memberMap_eq fun i => ?_
        rw [NatTrans.naturality_apply, hz]
        exact Subtype.ext (w i).1.1.2
      have hP : ∀ v : Fin (a.unop.len + 1),
          P' ((fibre π (NFin.pt n) : SSet.{u + 1}).map (vertexMap v.castSucc).op z).1 := fun v =>
        forall_member_of_memberMap P fun i => by
          rw [NatTrans.naturality_apply, hz]
          exact fibreSimplex_property (hy i) (w i) v
      let p : ((((OperadicNerve U hC).fullSubcomplex_o P').preimage
          (fibre π (NFin.pt n)).ι).preimage (SSet.overVertex.forget x') : SSet.{u + 1}).obj a :=
        ⟨⟨z, hlast⟩, fun v => (congrArg P' (map_vertexMap
          (SSet.overVertex.initialFace a.unop) (z.1 : (OperadicNerve U hC).obj _) v)).mpr (hP v)⟩
      exact ⟨(fibreSlicePartMap π P' x' hx).app a p, fun i => Subtype.ext (Subtype.ext
        (Subtype.ext ((hr₁ i a _).trans (congrArg Subtype.val (hz i)))))⟩
  exact isCofinal_of_rightAnodyne (SSet.rightAnodyne.of_isIso _)

end FieldTheoryResults.DefectTriple

end
