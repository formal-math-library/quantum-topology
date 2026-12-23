import Canon.CobordismLow.Structured.Proofs.Stage.Points
import Canon.CobordismLow.DimensionOne.Proofs.Circles.Contractible
import Canon.CobordismLow.DimensionOne.Proofs.Circles.Existence
import Canon.CobordismLow.Structured.Proofs.One.Circles.Insert
import Canon.CobordismLow.Structured.Proofs.One.Circles.NonLevel
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.MappingSimplexCover
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Simplex

/-!
# The cut bordisms with fields

Pairs of a chain of cut sets and a bordism with fields on which all sets of the chain are valid.
At each index they model the bordisms without level pieces, so forgetting the cuts is a weak
equivalence.

## Main definitions

* `CobordismLow.DimensionOne.FieldCuts.cutDiagram`, `cutProjection`.
* `CobordismLow.DimensionOne.FieldCuts.pointsToCut`: marked points as cut bordisms.

## Main results

* `CobordismLow.DimensionOne.FieldCuts.isWeakEquivalence_cutProjection_app`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits Set Canon.Bordism
open CartesianMonoidalCategory (fst snd)

namespace CobordismLow.DimensionOne.FieldCuts

open Local

variable {D : FieldType 1}

section Diagram

open HigherCat

variable (D) in
/-- The valid part of the cut set at a vertex of the nerve of cut sets. -/
noncomputable abbrev cutFamily (d : Index) : (nerve CutSet) _⦋0⦌ → ((fieldBord D).obj d).Subcomplex
    :=
  fun t => validPart D d (t.obj 0)

variable (D) in
/-- The bordisms with fields and a chain of cut sets. -/
noncomputable abbrev chainBord : Diagram := (fieldBord D) ⋙ tensorLeft (nerve CutSet)

variable (D) in
/-- The chains of cut sets together with a simplex on which all their sets are valid. -/
noncomputable def cutSub : Local.Sub (chainBord D) where
  set d := SSet.mappingSimplex (cutFamily D d)
  map_mem u _ _ h i := map_mem_validPart u (h i)

variable (D) in
/-- The cut bordisms as a diagram. -/
noncomputable abbrev cutDiagram : Diagram := (cutSub D).toDiagram

variable (D) in
/-- Forgetting the cuts. -/
noncomputable def cutProjection : (cutDiagram D) ⟶ (fieldBord D) :=
  (cutSub D).ι ≫ { app := fun d => snd (nerve CutSet) ((fieldBord D).obj d)
                   naturality := fun _ _ _ => CartesianMonoidalCategory.whiskerLeft_snd _ _ }

/-- A chain of cut sets with a simplex lies in the cut bordisms when each set is valid on it. -/
theorem mem_cutSub_iff {d : Index} {n : ℕ} (p : ((chainBord D).obj d) _⦋n⦌) :
    (cutSub D).Mem p ↔ ∀ i : Fin (n + 1), IsValid (p.1.obj i) p.2.1 :=
  Iff.rfl

/-- A chain of cut bordisms comes from marked points exactly when it is in the cut bordisms. -/
theorem exists_pointsToChains_validMarking_iff {d : Index} {n : ℕ}
    (p : ((chainBord D).obj d) _⦋n⦌) :
    (∃ z, ((Local.pointsToChains (validMarking D)).app d).app (op ⦋n⦌) z = p) ↔ (cutSub D).Mem p :=
  (Local.exists_pointsToChains_iff p).trans (mem_cutSub_iff p).symm

/-- The diagonal of the marked points with valid cut sets, as cut bordisms. -/
noncomputable def pointsToCut :
    Local.diagonal.obj (Local.pointDiagram (validMarking D)) ⟶ (cutDiagram D) :=
  Local.Sub.lift (Local.pointsToChains (validMarking D)) (cutSub D) fun {d L} z ↦
    (exists_pointsToChains_validMarking_iff (d := d) (n := L.unop.len) _).1 ⟨z, rfl⟩

/-- The diagonal of the marked points with valid cut sets is the diagram of cut bordisms. -/
instance isIso_pointsToCut : IsIso (pointsToCut (D := D)) := by
  refine Local.isIso_of_bijective _ fun d L ↦ ⟨fun z z' e ↦ ?_, ?_⟩
  · exact Local.injective_pointsToChains d L (congrArg Subtype.val e)
  · rintro ⟨p, hp⟩
    obtain ⟨z, hz⟩ := (exists_pointsToChains_validMarking_iff (d := d) (n := L.unop.len) p).2 hp
    exact ⟨z, Subtype.ext hz⟩

end Diagram

section Cover

open Canon

/-- A valid part lies among the families without level pieces. -/
theorem validPart_le_fieldNonLevelPart (D : FieldType 1) (d : Index) (S : CutSet) :
    validPart D d S ≤ fieldNonLevelPart D d :=
  fun _ σ h => IsValid.hasNoLevelPiece (σ := σ.1) h

/-- The pullback of a simplex of the bordisms with fields along a continuous map of parameters. -/
noncomputable def pullBord (d : Index) {l n : ℕ}
    (u : C(Canon.TopologicalSimplex l, Canon.TopologicalSimplex n))
    (σ : ((fieldBord D).obj d) _⦋n⦌) : ((fieldBord D).obj d) _⦋l⦌ :=
  pullField (a := ⦋l⦌) (b := ⦋n⦌) u σ

/-- Pullback along an affine map of simplices is the simplicial map. -/
theorem pullBord_map (d : Index) {l n : ℕ} (α : ⦋l⦌ ⟶ ⦋n⦌) (σ : ((fieldBord D).obj d) _⦋n⦌) :
    pullBord d (Canon.TopologicalSimplex.map α) σ = ((fieldBord D).obj d).map α.op σ :=
  pullField_map α σ

/-- The nerve of the cut sets valid on a simplex is the part of the index at that simplex. -/
noncomputable def validCutsNerveIso {d : Index} {n : ℕ} (σ : ((fieldBord D).obj d) _⦋n⦌) :
    nerve (ValidCuts (a := ⦋n⦌) σ.1) ≅ (SSet.indexPart (cutFamily D d) σ : SSet.{0}) :=
  { hom :=
      { app := fun L => ↾fun x =>
          ⟨(nerveMap (Monotone.functor (f := Subtype.val) fun (_ _ : ValidCuts (a := ⦋n⦌) σ.1) h =>
            h)).app L x, fun i => (x.obj i).2⟩
        naturality := fun _ _ _ => rfl }
    inv :=
      { app := fun L => ↾fun x =>
          { obj := fun i => (⟨x.1.obj i, x.2 i⟩ : ValidCuts (a := ⦋n⦌) σ.1)
            map := fun f => homOfLE (leOfHom (x.1.map f)) }
        naturality := fun _ _ _ => rfl }
    hom_inv_id := rfl
    inv_hom_id := rfl }

/-- The cut bordisms map by a weak equivalence to the bordisms without level pieces. -/
theorem isWeakEquivalence_toNonLevel (d : Index) :
    IsWeakEquivalence (SSet.mappingSimplex.toUnion (cutFamily D d) (fieldNonLevelPart D d)
      fun t => validPart_le_fieldNonLevelPart D d (t.obj 0)) := by
  refine SSet.mappingSimplex.isWeakEquivalence_toUnion_of_openCover
    (fun {l n} u σ => pullBord d u σ) (fun α σ => pullBord_map d α σ)
    (fun {a l n} v u σ => pullField_pullField (a := ⦋a⦌) (b := ⦋l⦌) (c := ⦋n⦌) v u σ)
    _ _ _ (fun {l n} u σ h => HasNoLevelPiece.pull (a := ⦋l⦌) (b := ⦋n⦌) h u)
    (fun t {l n} u σ h => IsValid.pull (a := ⦋l⦌) (b := ⦋n⦌) h u)
    (fun {n} σ hσ x => ?_) fun {n} σ t ht => ?_
  · obtain ⟨S, hS, hmiss⟩ := exists_isValidAt (a := ⦋n⦌) hσ x
    obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1 (hS.eventually hmiss)
    exact ⟨ComposableArrows.mk₀ S, O, hOo, hxO, fun {l} u hu =>
      (isValid_iff_forall_isValidAt (a := ⦋l⦌)).2 fun s =>
        (isValidAt_pullFamily_iff (a := ⦋l⦌) (b := ⦋n⦌) u).2 (hO _ (hu ⟨s, rfl⟩))⟩
  · have h := isContractible_nerve_validCuts (a := ⦋n⦌) ⟨t.obj 0, ht⟩
    have h' : IsWeakEquivalence (terminal.from (nerve (ValidCuts (a := ⦋n⦌) σ.1))) := by
      have := h.comp (IsWeakEquivalence.of_isIso
        (SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal).hom)
      rwa [terminalIsTerminal.hom_ext (_ ≫ _) (terminal.from _)] at this
    have := (IsWeakEquivalence.of_isIso (validCutsNerveIso σ).inv).comp h'
    rwa [terminal.comp_from] at this

variable (D) in
/-- The cut projection is a weak equivalence at each index. -/
theorem isWeakEquivalence_cutProjection_app (d : Index) :
    IsWeakEquivalence ((cutProjection D).app d) := by
  rw [show (cutProjection D).app d = SSet.mappingSimplex.toUnion (cutFamily D d)
      (fieldNonLevelPart D d) (fun t => validPart_le_fieldNonLevelPart D d (t.obj 0)) ≫
        (fieldNonLevelPart D d).ι from rfl]
  exact (isWeakEquivalence_toNonLevel d).comp (isWeakEquivalence_fieldNonLevelPart (D := D) d)

end Cover

end CobordismLow.DimensionOne.FieldCuts
