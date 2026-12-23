/-
Every split union is isomorphic to the union of a pair, and the sides of a union of pieces of
one mark are the union itself.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Biproduct.SplitUnion
import Canon.Lemmas.FieldTheoryResults.DefectTriple.FamilyHomEquivalence

/-!
# Renumbering split unions

Renumbering the pieces of a tagged union with their marks and tags is an isomorphism.  So every
split union is isomorphic to the union of a pair, the union of a pair with an empty partner is
isomorphic to the unmarked or to the marked pieces, and memberwise isomorphisms give isomorphisms
of families.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.TaggedCubes.renumber`, `FieldTheoryResults.DefectTriple.familyIsoOfMembers`
* `FieldTheoryResults.DefectTriple.emptyCubeObj`: the empty union of cubes.
* `FieldTheoryResults.DefectTriple.nonempty_iso_pairUnion`
-/

universe u

open CategoryTheory InfinityCat InfinityCat.OperadicNerve FactorizationHomology ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {d n : ℕ}

/-- The renumbering of the pieces of a union with their marks and tags. -/
def TaggedCubes.renumberHom {a b : TaggedCubes d n}
    (e : Fin a.toMarked.card ≃ Fin b.toMarked.card)
    (hm : ∀ c, b.toMarked.marked (e c) = a.toMarked.marked c)
    (hs : ∀ c, b.split (e c) = a.split c) : a ⟶ b :=
  TaggedCubes.inclOf (M := fun _ : Unit => a)
    ((Equiv.uniqueSigma fun _ : Unit => Fin a.toMarked.card).trans e)
    (fun _ c => hm c) (fun _ c => hs c) ()

/-- Renumberings are composed as equivalences. -/
theorem TaggedCubes.renumberHom_comp {a b c : TaggedCubes d n}
    {e : Fin a.toMarked.card ≃ Fin b.toMarked.card} (hm) (hs)
    {e' : Fin b.toMarked.card ≃ Fin c.toMarked.card} (hm') (hs') (hm'') (hs'') :
    TaggedCubes.renumberHom e hm hs ≫ TaggedCubes.renumberHom e' hm' hs' =
      TaggedCubes.renumberHom (e.trans e') hm'' hs'' :=
  Subtype.ext <| Subtype.ext <| Emb1.ext (ContinuousMap.ext fun _ => rfl)
    (ContinuousMap.ext fun _ => mul_one _)

/-- The renumbering by the identity is the identity. -/
theorem TaggedCubes.renumberHom_refl (a : TaggedCubes d n) (hm) (hs) :
    TaggedCubes.renumberHom (Equiv.refl (Fin a.toMarked.card)) hm hs = 𝟙 a :=
  Subtype.ext <| Subtype.ext <| Emb1.ext (ContinuousMap.ext fun _ => rfl)
    (ContinuousMap.ext fun _ => rfl)

/-- A renumbering with marks and tags is an isomorphism. -/
def TaggedCubes.renumber {a b : TaggedCubes d n}
    (e : Fin a.toMarked.card ≃ Fin b.toMarked.card)
    (hm : ∀ c, b.toMarked.marked (e c) = a.toMarked.marked c)
    (hs : ∀ c, b.split (e c) = a.split c) : a ≅ b where
  hom := TaggedCubes.renumberHom e hm hs
  inv := TaggedCubes.renumberHom e.symm
    (fun c => (hm (e.symm c)).symm.trans (congrArg _ (e.apply_symm_apply c)))
    fun c => (hs (e.symm c)).symm.trans (congrArg _ (e.apply_symm_apply c))
  hom_inv_id := by
    rw [TaggedCubes.renumberHom_comp (e := e) (e' := e.symm)
      (hm'' := fun c => congrArg a.toMarked.marked (e.symm_apply_apply c))
      (hs'' := fun c => congrArg a.split (e.symm_apply_apply c))]
    simp only [Equiv.self_trans_symm]
    exact TaggedCubes.renumberHom_refl a _ _
  inv_hom_id := by
    rw [TaggedCubes.renumberHom_comp (e := e.symm) (e' := e)
      (hm'' := fun c => congrArg b.toMarked.marked (e.apply_symm_apply c))
      (hs'' := fun c => congrArg b.split (e.apply_symm_apply c))]
    simp only [Equiv.symm_trans_self]
    exact TaggedCubes.renumberHom_refl b _ _

/-- Every split union is isomorphic to the union of a pair. -/
theorem nonempty_iso_pairUnion (t : TaggedCubes d n) (ht : TaggedCubes.IsSplit t) :
    ∃ a : CubePairs d n, Nonempty (pairUnion a ≅ t) := by
  let a : CubePairs d n :=
    (⟨Fintype.card {c // t.toMarked.marked c = false}⟩,
      ⟨Fintype.card {c // t.toMarked.marked c = true}⟩)
  let f : ∀ β, Fin (kindObj a β).card ≃ {c // t.toMarked.marked c = β} := fun β =>
    match β with
    | false => (Fintype.equivFin {c // t.toMarked.marked c = false}).symm
    | true => (Fintype.equivFin {c // t.toMarked.marked c = true}).symm
  exact ⟨a, ⟨TaggedCubes.renumber
    ((kindsEquiv a).symm.trans ((Equiv.sigmaCongrRight f).trans
      (Equiv.sigmaFiberEquiv t.toMarked.marked)))
    (fun c => (f _ ((kindsEquiv a).symm c).2).2) fun c => ht _⟩⟩

/-- The empty union of cubes. -/
def emptyCubeObj (m : ℕ) : EmptyObject (CubeObj.points m) :=
  have h : IsDisjointUnion (CubeObj.points m) (fun i : PEmpty.{1} => i.elim) (⟨0⟩ : CubeObj m)
      fun i => i.elim :=
    Eq.mp (congrArg (IsDisjointUnion _ _ _) (funext fun i : PEmpty.{1} => i.elim))
      (isDisjointUnion_cubeObj (fun i : PEmpty.{1} => i.elim) ⟨0⟩ (Equiv.equivOfIsEmpty _ _))
  { obj := (⟨0⟩ : CubeObj m)
    isEmpty := ⟨fun p => p.1.elim0⟩
    unique := fun Z =>
      { default := (h.2.2.2.2 Z (fun i => i.elim) (fun i => i.elim) fun i => i.elim).choose
        uniq := fun _ => h.hom_ext fun i => i.elim } }

section Family

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}

/-- Isomorphisms of the members give an isomorphism of families. -/
def familyIsoOfMembers (hinj : ∀ {a b : C} (f : a ⟶ b), Function.Injective (U.map f)) {m : ℕ}
    {S T : Fin m → C} (i : ∀ j, S j ≅ T j) :
    (Fam.ofFn U hC S) ≅ Fam.ofFn U hC T where
  hom := memberwise (Y := Fam.ofFn U hC T) hinj fun j => (i j).hom
  inv := memberwise (Y := Fam.ofFn U hC S) hinj fun j => (i j).inv
  hom_inv_id := Subtype.ext <| funext fun j => congrArg
    (fun g => (Sum.inr ⟨j, g⟩ : Fam.Component (Fam.ofFn U hC S) (Fam.ofFn U hC S) j))
    (i j).hom_inv_id
  inv_hom_id := Subtype.ext <| funext fun j => congrArg
    (fun g => (Sum.inr ⟨j, g⟩ : Fam.Component (Fam.ofFn U hC T) (Fam.ofFn U hC T) j))
    (i j).inv_hom_id

end Family

end FieldTheoryResults.DefectTriple

end
