import Canon.CobordismLow.DimensionTwo.Proofs.Generation.Attach
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.OverPoints

/-!
# Attaching a cell slot by slot

A cell times a space of parameters is a disjoint union of copies of the parameters, one for each
map out of the index of the cell.  If the new families at an index have a locally constant slot
among those maps which lie off a given part of the cell, then attaching is a weak equivalence
there as soon as the parameters correspond by weak equivalences to the new families of each slot.

## Main results

* `CobordismLow.Local.Sub.isWeakEquivalence_newPartMap_of_slots`: the criterion.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat

namespace CobordismLow.Local

namespace Sub

variable {N : ℕ} {F : Diagram N} {V W : Sub F} {d₀ : Index N} {S : SSet.{0}}

/-- The maps out of the index of a cell which lie off a part of it. -/
abbrev OffPart (B : Sub (corep d₀)) (d : Index N) : Type :=
  {g : d₀ ⟶ d // ¬ B.Mem (d := d) (l := op ⦋0⦌) g}

/-- Membership in a part of a cell does not see the degree. -/
theorem mem_degree_iff {B : Sub (corep d₀)} {d : Index N} (g : d₀ ⟶ d)
    (l l' : SimplexCategoryᵒᵖ) : B.Mem (d := d) (l := l) g ↔ B.Mem (d := d) (l := l') g :=
  ⟨B.mem_map (SimplexCategory.const l'.unop l.unop 0).op,
    B.mem_map (SimplexCategory.const l.unop l'.unop 0).op⟩

variable (hV : ∀ {d : Index N} {l l' : SimplexCategoryᵒᵖ} (f : l ⟶ l') (z : (F.obj d).obj l),
    W.Mem z → V.Mem ((F.obj d).map f z) → V.Mem z)
  {B : Sub (corep d₀)} {d : Index N}
  (q : (newPart hV d : SSet.{0}) ⟶ Canon.discreteSSet (OffPart B d))

/-- The new families of one slot. -/
def slotPart (t : OffPart B d) : (newPart hV d : SSet.{0}).Subcomplex where
  obj l := {z | (q.app l z : OffPart B d) = t}
  map f z hz := by
    change (q.app _ _ : OffPart B d) = t
    rw [NatTrans.naturality_apply q f z]
    exact hz

variable (φ : corep d₀ ⋙ tensorRight S ⟶ F)
  (hφ : ∀ {d : Index N} {l : SimplexCategoryᵒᵖ} (z : ((corep d₀ ⋙ tensorRight S).obj d).obj l),
    W.Mem ((φ.app d).app l z))
  (hB : ∀ {d : Index N} {l : SimplexCategoryᵒᵖ} (z : ((corep d₀ ⋙ tensorRight S).obj d).obj l),
    V.Mem ((φ.app d).app l z) ↔ B.Mem z.1)
  (hq : ∀ (l : SimplexCategoryᵒᵖ) (z : ((corep d₀ ⋙ tensorRight S).obj d).obj l)
    (h : (φ.app d).app l z ∈ (newPart hV d).obj l),
      (q.app l ⟨(φ.app d).app l z, h⟩ : OffPart B d).1 = z.1)

/-- The copy of the parameters at one slot of the cell. -/
noncomputable def cellLeg (t : OffPart B d) :
    S ⟶ ((newPart hV d).preimage (φ.app d) : SSet.{0}) :=
  SSet.Subcomplex.lift
    { app := fun l ↦ ↾fun s ↦ ((t.1, s) : ((corep d₀ ⋙ tensorRight S).obj d).obj l) } (by
    rintro l _ ⟨s, rfl⟩
    exact ⟨hφ _, fun h ↦ t.2 ((mem_degree_iff t.1 _ _).1 ((hB _).1 h))⟩)

/-- The parameters as new families of one slot. -/
noncomputable def slotLeg (t : OffPart B d) : S ⟶ (slotPart hV q t : SSet.{0}) :=
  SSet.Subcomplex.lift (cellLeg hV φ hφ hB t ≫ newPartMap φ hV d) (by
    rintro l _ ⟨s, rfl⟩
    exact Subtype.ext (hq l _ _))

include hq in
/-- **Attaching slot by slot.** When at each slot the parameters are weakly equivalent to the new
families of that slot, the map of new parts is a weak equivalence. -/
theorem isWeakEquivalence_newPartMap_of_slots
    (h : ∀ t, Canon.IsWeakEquivalence (slotLeg hV q φ hφ hB hq t)) :
    Canon.IsWeakEquivalence (newPartMap φ hV d) := by
  refine Canon.IsWeakEquivalence.of_overPoints q (cellLeg hV φ hφ hB)
    (fun t ↦ (slotPart hV q t).ι) (slotLeg hV q φ hφ hB hq) (fun t ↦ rfl) (fun t l ↦ ?_)
    (fun t l ↦ ⟨Subtype.val_injective, Subtype.range_coe⟩) h
  refine ⟨fun x y e ↦ congrArg (fun z ↦ z.1.2) e, Set.ext fun z ↦ ⟨?_, fun hz ↦ ⟨z.1.2, ?_⟩⟩⟩
  · rintro ⟨s, rfl⟩
    exact Subtype.ext (hq l _ _)
  · refine Subtype.ext (Prod.ext ?_ rfl)
    exact (congrArg Subtype.val hz).symm.trans (hq l _ _)

end Sub

end CobordismLow.Local
