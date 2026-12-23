import Canon.Lemmas.InfinityCat.OppositeClasses

/-!
# The homotopy category of the opposite

The homotopy category of the opposite of an infinity-category is the opposite of its homotopy
category.

## Main definitions and results

* `ComplementaryLemmas.AlgebraCoproducts.hoOp`
* `ComplementaryLemmas.AlgebraCoproducts.isEquivalence_hoOp`
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace ComplementaryLemmas.AlgebraCoproducts

variable (X : SSet.{u})

/-- An edge of a simplicial set, read in the homotopy category of the opposite. -/
def hoOp : ((truncation 2).obj X).HomotopyCategory ⥤
    (((truncation 2).obj X.op).HomotopyCategory)ᵒᵖ :=
  HomotopyCategory.lift (fun x => op (HomotopyCategory.mk (opObjEquiv.symm x)))
    (fun e => (HomotopyCategory.homMk (opEdge (Edge.ofTruncated e)).toTruncated).op)
    (fun x => Quiver.Hom.unop_inj ((congrArg (fun e => HomotopyCategory.homMk (Edge.toTruncated e))
      (opEdge_id x)).trans (HomotopyCategory.homMk_id _)))
    (fun h => Quiver.Hom.unop_inj (HomotopyCategory.homMk_comp_homMk
      ((nonempty_compStruct_opEdge_iff _ _ _).2
        ⟨Edge.CompStruct.ofTruncated h⟩).some.toTruncated))

variable {X}

theorem hoOp_map {x y : X _⦋0⦌} (e : Edge x y) :
    (hoOp X).map (HomotopyCategory.homMk e.toTruncated) =
      (HomotopyCategory.homMk (opEdge e).toTruncated).op :=
  Category.id_comp _

instance isEquivalence_hoOp [Quasicategory X] : (hoOp X).IsEquivalence := by
  have : Quasicategory X.op := JoyalHorn.quasicategory_op
  have key (a : ((truncation 2).obj X).HomotopyCategory) :
      ∃ x : X _⦋0⦌, HomotopyCategory.mk x = a :=
    HomotopyCategory.mk_surjective a
  refine
    { faithful := ⟨fun {a b} f g h => ?_⟩
      full := ⟨fun {a b} f => ?_⟩
      essSurj := ⟨fun a => ?_⟩ }
  · obtain ⟨a, rfl⟩ := key a
    obtain ⟨b, rfl⟩ := key b
    obtain ⟨f, rfl⟩ := TwoCells.exists_homMk_eq f
    obtain ⟨g, rfl⟩ := TwoCells.exists_homMk_eq g
    exact (homMk_opEdge_eq_iff f g).1
      (Quiver.Hom.op_inj ((hoOp_map f).symm.trans (h.trans (hoOp_map g))))
  · obtain ⟨a, rfl⟩ := key a
    obtain ⟨b, rfl⟩ := key b
    obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (x := opObjEquiv.symm b) (y := opObjEquiv.symm a)
      f.unop
    obtain ⟨g, rfl⟩ := exists_opEdge_eq e
    exact ⟨HomotopyCategory.homMk g.toTruncated, (hoOp_map g).trans (congrArg Quiver.Hom.op he)⟩
  · obtain ⟨x, hx⟩ : ∃ x : X.op _⦋0⦌, HomotopyCategory.mk x = a.unop :=
      HomotopyCategory.mk_surjective a.unop
    exact ⟨HomotopyCategory.mk (opObjEquiv x), ⟨eqToIso (congrArg op hx)⟩⟩

end ComplementaryLemmas.AlgebraCoproducts
