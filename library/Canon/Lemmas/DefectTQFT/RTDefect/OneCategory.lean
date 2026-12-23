import Canon.DefectTQFT.RTDefect.Data
import Canon.DefectTQFT.RTDefect.Data.Witnesses.OneCategory

/-!
# The defect data of one ribbon category

For one ribbon category the defect data of a family are those made of its Δ-separable symmetric
Frobenius algebras and of the cyclic multimodules over them.

* `DefectTQFT.RTDefect.exists_cyclicMultimodule_labels`: the comparison.
-/

open CategoryTheory MonoidalCategory TensorCat

noncomputable section

universe v

namespace DefectTQFT.RTDefect

open StratifiedComplex FurtherTheory.RTDefect FurtherNotions.RTDefect

attribute [local instance] categoryPivotal

/-- The labels of one category and their spheres are those of the data with the surfaces `A ⊠ 1`
alone. -/
theorem exists_categoryLabel_map {k : Type v} [Field k] (B : LinearRibbonCat.{v + 1, v} k)
    [Limits.HasFiniteBiproducts B.Obj] (hB : IsSplitSemisimple k B.Obj) :
    ∃ (P : ∀ _ _ : PUnit.{v + 2}, FoldedProduct k B.twist B.twist)
      (W : Set (WallLabel (C := fun _ => B.Obj) P)),
      ∀ E : ∀ {n : ℕ} (_ : Fin n → PUnit.{v + 2}),
          RegionProduct k (C := fun _ : Fin n => B.Obj) fun _ => B.twist,
        let D := rtDefectData (C := fun _ => B.Obj) (θ := fun _ => B.twist) P E (some W)
        ∃ f : ∀ i, (categoryData B).Label i → D.Label i,
          (∀ i x ε, ((categoryData B).adjacency i x ε).mapLabel f = D.adjacency i (f _ x) ε) ∧
          (f 3).Bijective ∧ (f 2).Bijective ∧ (∀ A : SymmetricFrobeniusAlgebra B.Obj,
            (f 2 A).1.surface.obj = (P ⟨⟩ ⟨⟩).pairing.obj (A.obj, 𝟙_ B.Obj)) ∧
          (∀ x : CategoryLine B, HasObject (r := ⟨⟩) (f 1 x).1 x.multimodule.obj) ∧
          ∀ y, ∃ x : CategoryLine B, HasObject (r := ⟨⟩) y.1 x.multimodule.obj ∧
            ∀ ε, D.adjacency 1 (f 1 x) ε = D.adjacency 1 y ε := by
  let P (_ _ : PUnit.{v + 2}) : FoldedProduct k B.twist B.twist :=
    constructedFoldedProduct B.isRibbon.1 B.isRibbon.1 hB hB
  have h (_ : PUnit.{v + 2}) : IsRibbon B.twist := B.isRibbon
  have hP : Function.Injective (algebraWall (C := fun _ => B.Obj) P h ⟨⟩) :=
    injective_algebraWall (C := fun _ => B.Obj) P h ⟨⟩ fun X Y e =>
      congrArg Prod.fst (congrFun (eq_of_heq (Mat_.mk.inj e).2.2) PUnit.unit)
  refine ⟨P, Set.range (algebraWall (C := fun _ => B.Obj) P h ⟨⟩), fun E => ?_⟩
  have hW := (rtDefectData (C := fun _ => B.Obj) (θ := fun _ => B.twist) P
    E).mapLabel_restrictedAdjacency (adjacency_mem_range_labelsWith (C := fun _ => B.Obj) P E
      (Set.range (algebraWall (C := fun _ => B.Obj) P h ⟨⟩)))
  refine ⟨categoryPart (C := fun _ => B.Obj) P E h ⟨⟩ hP, fun i x ε =>
      Class.mapLabel_injective (fun _ => Subtype.val_injective) ((mapLabel_mapLabel _ _ _).trans
        ((mapLabel_categoryPart (C := fun _ => B.Obj) (θ := fun _ => B.twist) P E h ⟨⟩ hP i _
          ε).trans (hW i _ ε).symm)),
    ⟨fun _ _ _ => rfl, fun _ => ⟨⟨⟩, rfl⟩⟩,
    ⟨fun _ _ e => hP (congrArg Subtype.val e), fun ⟨_, A, hA⟩ => ⟨A, Subtype.ext hA⟩⟩,
    fun _ => rfl, fun x => ⟨_, ⟨Iso.refl _⟩⟩, fun y => ?_⟩
  let z : LineLabel (C := fun _ => B.Obj) (θ := fun _ => B.twist) P E := y.1
  obtain ⟨x, hx, he⟩ := exists_categoryLine (C := fun _ => B.Obj) (θ := fun _ => B.twist)
    h ⟨⟩ hP z (fun _ => rfl) y.2
  exact ⟨x, hx, fun ε => Class.mapLabel_injective (fun _ => Subtype.val_injective)
    ((hW 1 _ ε).trans ((he ε).trans (hW 1 y ε).symm))⟩

/-- **The defect data of one ribbon category.**  With a suitable product and the surfaces `A ⊠ 1`
alone there is one label of regions, the labels of surfaces are the Δ-separable symmetric Frobenius
algebras `A`, with the region on both sides, and the labels of lines are the cyclic multimodules
over lists of such algebras with signs, with the surfaces of the list around the line. -/
theorem exists_cyclicMultimodule_labels {k : Type v} [Field k]
    (B : LinearRibbonCat.{v + 1, v} k) [Limits.HasFiniteBiproducts B.Obj]
    (hB : IsSplitSemisimple k B.Obj) :
    ∃ (P : ∀ _ _ : PUnit.{v + 2}, FoldedProduct k B.twist B.twist)
      (W : Set (WallLabel (C := fun _ => B.Obj) P)),
      ∀ E : ∀ {n : ℕ} (_ : Fin n → PUnit.{v + 2}),
          RegionProduct k (C := fun _ : Fin n => B.Obj) fun _ => B.twist,
        let D := rtDefectData (C := fun _ => B.Obj) (θ := fun _ => B.twist) P E (some W)
        ∃ (r : D.Label 3) (w : SymmetricFrobeniusAlgebra B.Obj ≃ D.Label 2), (∀ r', r' = r) ∧
          (∀ A, (w A).1.surface.obj = (P ⟨⟩ ⟨⟩).pairing.obj (A.obj, 𝟙_ B.Obj) ∧
            D.adjacency 2 (w A) 1 = Class.mk (twoPointSphere r r)) ∧
          Relator.BiTotal fun (x : Σ (n : ℕ) (a : Fin n → SymmetricFrobeniusAlgebra B.Obj × ℤˣ),
              CyclicMultimodule B (fun A => ⟨A.obj⟩) a) (y : D.Label 1) =>
            HasObject (r := ⟨⟩) y.1 x.2.2.obj ∧ D.adjacency 1 y (-1) =
              Class.mk (circleSphere (fun i => (w (x.2.1 i).1, (x.2.1 i).2)) fun _ => r) := by
  refine (exists_categoryLabel_map B hB).imp fun P => .imp fun W h E => ?_
  refine (h E).elim fun f hf => ?_
  have hK (x : CategoryLine B) : (categoryData B).adjacency 1 x (-1) = Class.mk
      (circleSphere (L := (categoryData B).Label) x.list fun _ => PUnit.unit) := rfl
  have hline (x : CategoryLine B) := (hf.1 1 x (-1)).symm.trans ((congrArg (Class.mapLabel f)
    (hK x)).trans (congrArg Class.mk (mapLabel_circleSphere _ _ _)))
  exact ⟨f 3 PUnit.unit, Equiv.ofBijective (f 2) hf.2.2.1,
    fun r' => (hf.2.1.2 r').elim fun _ h => h.symm,
    fun A => ⟨hf.2.2.2.1 A, (hf.1 2 A 1).symm.trans
      (congrArg Class.mk (mapLabel_twoPointSphere _ _ _))⟩,
    fun x => ⟨f 1 (⟨x.1, x.2.1, x.2.2⟩ : CategoryLine B), hf.2.2.2.2.1 _, hline _⟩,
    fun y => (hf.2.2.2.2.2 y).elim fun x hx =>
      ⟨⟨x.size, x.list, x.multimodule⟩, hx.1, (hx.2 (-1)).symm.trans (hline x)⟩⟩

end DefectTQFT.RTDefect

end
