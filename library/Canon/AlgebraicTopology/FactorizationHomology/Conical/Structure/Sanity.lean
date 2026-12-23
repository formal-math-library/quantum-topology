/-
Tests for structures on a singular manifold.
-/
import Canon.AlgebraicTopology.FactorizationHomology.Conical.Structure
import Canon.AlgebraicTopology.FactorizationHomology.Conical.Sanity
import Canon.Lemmas.Topology.Conical.CategoryOfBasics

/-!
# Tests for structures on a singular manifold

* The structures on `X` are the `B`-manifolds on `X`, and the lifts to `B` of `Entr(X) → Bsc`.
* Over all basics every singular manifold has exactly one structure; over no basics a basic has
  none; over the smooth basics the line has one and the stratified line none; over two copies
  of all basics the line has two.
* The empty space has exactly one structure for every category of basics.
-/

noncomputable section

namespace BStructureSanity

open CategoryTheory Opposite Simplicial SSet Topology BManifoldSanity

/-- The `B`-manifold of a structure on `X`. -/
def toBManifold {B : CategoryOfBasics} {X : SnglrInfty} (g : BManifold.BStructure B X) :
    {M : BManifold B // (BManifold.forget B).app (op ⦋0⦌) M = snglrNerve.vertex X} :=
  ⟨⟨_, g⟩, Equiv.apply_symm_apply _ _⟩

/-- The structures on `X` are the manifolds over `X`: pairs of `X` and a structure. -/
theorem bijective_toBManifold (B : CategoryOfBasics) (X : SnglrInfty) :
    Function.Bijective (toBManifold (B := B) (X := X)) := by
  refine ⟨fun g g' h => eq_of_heq (Sigma.mk.inj_iff.1 (congrArg Subtype.val h)).2, fun x => ?_⟩
  obtain ⟨⟨τ, g⟩, hx⟩ := x
  obtain rfl : τ = yonedaEquiv.symm (snglrNerve.vertex X) := (Equiv.eq_symm_apply _).2 hx
  exact ⟨g, rfl⟩

/-- The structures on `X` are the lifts to `B` of `Entr(X) → Bsc`. -/
theorem nonempty_equiv_entrance (B : CategoryOfBasics) (X : SnglrInfty) :
    Nonempty (BManifold.BStructure B X ≃
      {g : (Entrance X : SSet.{1}) ⟶ B.carrier //
        g ≫ B.toBsc ≫ bscNerveι = (Entrance X).ι ≫ InfinityCat.altSliceOver.forget _}) :=
  (nonempty_objects_equiv B X).map fun e =>
    (Equiv.ofBijective _ (bijective_toBManifold B X)).trans e

/-- Over all basics a structure is no datum. -/
theorem unique_allBasics (X : SnglrInfty) :
    Nonempty (Unique (BManifold.BStructure EntranceSanity.allBasics X)) := by
  obtain ⟨M, hM, hu⟩ := existsUnique_allBasics X
  obtain ⟨g, hg⟩ := (bijective_toBManifold allBasics X).2 ⟨M, hM⟩
  exact ⟨⟨⟨g⟩, fun g' => (bijective_toBManifold allBasics X).1
    (Subtype.ext ((hu _ (toBManifold g').2).trans (congrArg Subtype.val hg).symm))⟩⟩

/-- Over no basics no basic has a structure. -/
theorem isEmpty_noBasics (U : BscInfty) :
    IsEmpty (BManifold.BStructure noBasics U.toSnglr) :=
  ⟨fun g => not_isBasic_noBasics (toBManifold g).1 U (toBManifold g).2⟩

/-- Over the smooth basics the line has a structure and the stratified line none. -/
theorem smoothBasics_structures :
    Nonempty (BManifold.BStructure EntranceSanity.smoothBasics EntranceSanity.line.toSnglr) ∧
      IsEmpty (BManifold.BStructure EntranceSanity.smoothBasics
        EntranceSanity.stratifiedLine.toSnglr) := by
  obtain ⟨⟨M, hM⟩, hne⟩ := smoothBasics_manifolds
  obtain ⟨g, -⟩ := (bijective_toBManifold _ _).2 ⟨M, hM⟩
  exact ⟨⟨g⟩, ⟨fun g' => hne _ (toBManifold g').2⟩⟩

/-- A structure is a lift and not the property that one exists: over two copies of all basics
the line has two. -/
theorem exists_nontrivial :
    ∃ (B : CategoryOfBasics) (X : SnglrInfty), Nontrivial (BManifold.BStructure B X) := by
  obtain ⟨M, N, h, hM, hN⟩ := exists_two_structures
  obtain ⟨g, hg⟩ := (bijective_toBManifold _ _).2 ⟨M, hM⟩
  obtain ⟨g', hg'⟩ := (bijective_toBManifold _ _).2 ⟨N, hN⟩
  exact ⟨twoSheets, line.toSnglr, g, g', fun e => h <| (congrArg Subtype.val hg).symm.trans
    ((congrArg (fun k => (toBManifold k).1) e).trans (congrArg Subtype.val hg'))⟩

/-- No basic lies over the empty space, so it has exactly one structure for every `B`. -/
theorem unique_emptySpace (B : CategoryOfBasics) :
    Nonempty (Unique (BManifold.BStructure B (Conical.emptySpace : SnglrInfty))) := by
  let σ : (Δ[0] : SSet.{1}) ⟶ snglrNerve :=
    yonedaEquiv.symm (snglrNerve.vertex (Conical.emptySpace : SnglrInfty))
  have he (d : SimplexCategoryᵒᵖ) : IsEmpty ((BManifold.basicsOver σ).obj d) := by
    refine ⟨fun s => ?_⟩
    let v : ⦋0⦌ ⟶ d.unop := SimplexCategory.const _ _ 0
    let t := (BManifold.basicsOver σ).map v.op s
    obtain ⟨f⟩ := nonempty_hom_of_over σ (Equiv.apply_symm_apply _ _) t
    obtain ⟨φ, -, -⟩ := (((BManifold.basicsOver.toBsc σ).app (op ⦋0⦌) t).obj ⟨⟨0⟩⟩).2
    exact PEmpty.elim (f.1 ((fun _ => 0), φ.map (0, OpenCone.apex)))
  let g : BManifold.basicsOver σ ⟶ B.carrier :=
    { app := fun d => ↾fun s => (he d).elim s
      naturality := fun d _ _ => ConcreteCategory.hom_ext _ _ fun s => (he d).elim s }
  exact ⟨⟨⟨⟨g, NatTrans.ext (funext fun d =>
      ConcreteCategory.hom_ext _ _ fun s => (he d).elim s)⟩⟩,
    fun g' => Subtype.ext (NatTrans.ext (funext fun d =>
      ConcreteCategory.hom_ext _ _ fun s => (he d).elim s))⟩⟩

end BStructureSanity

end
