import Canon.DerivedGeometry.DG.SemifreeOperators
import Canon.Lemmas.DerivedGeometry.DG.SemifreeInduction

/-!
# Multilinear maps of free modules with zero differential

Out of free modules with zero differential a multilinear chain map is any assignment of cycles,
of the total degree, to the tuples of generators, and two maps with the same values are equal.

## Main definitions and results

* `DerivedGeometry.freeHom α v`: the map with values `v`.
* `DerivedGeometry.SemifreeOperators.hom_ext_gen`: maps are determined by their values.
* `DerivedGeometry.comp_maps_eq`: the composite on a tuple, evaluated through the values.
-/

universe u

open CategoryTheory InfinityCat DerivedGeometry.Koszul

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k}

/-- A generator of a module with vanishing differential is a cycle. -/
theorem SemifreeModule.d_gen_of_differential_eq_zero (M : SemifreeModule R.obj)
    (hM : ∀ i, M.differential i = 0) (i : M.basis) : M.toDGModule.d (M.gen i).val = 0 := by
  refine (SemifreeModule.d_gen (M := M) i).trans ?_
  exact hM i

/-- Two maps of tuples over the same pointed map that agree on tuples of generators are equal. -/
theorem SemifreeOperators.hom_ext_gen {X Y : SemifreeOperators R} {F G : X ⟶ Y}
    (hI : F.1.indexHom = G.1.indexHom)
    (h : ∀ (j : Fin Y.index.card) (i : Gens X.obj (fibre F.1.indexHom j)),
      (F.1.maps j).toFun (genTuple i) = (G.1.maps j).toFun (genTuple i)) : F = G := by
  refine Subtype.ext (ModuleTuple.Hom.ext (F.2.trans G.2.symm) hI fun j x => sub_eq_zero.1 ?_)
  have hG : IsGradedMultilinear F.1.algHom.hom (fun a => (X.obj a).toDGModule)
      (fibre F.1.indexHom j) (Y.obj j).toDGModule 0 0 (G.1.maps j).toFun := by
    rw [F.2.trans G.2.symm, hI]
    exact (G.1.maps j).isGradedMultilinear
  exact ((F.1.maps j).isGradedMultilinear.sub hG).eq_zero (fun i => sub_eq_zero.2 (h j i)) x

section Free

variable {X Y : SemifreeOperators R} (hX : ∀ a i, (X.obj a).differential i = 0)
  (α : X.index ⟶ Y.index)
  (v : ∀ j, Gens X.obj (fibre α j) → (Y.obj j).toDGModule.carrier)
  (hdeg : ∀ j i, v j i ∈ (Y.obj j).toDGModule.deg (∑ a ∈ fibre α j, (genTuple i a).degree))
  (hd : ∀ j i, (Y.obj j).toDGModule.d (v j i) = 0)

include hX hdeg hd in
/-- Cycles of the right degrees are the values of a multilinear chain map. -/
theorem exists_freeMultilinearMap (j : Fin Y.index.card) :
    ∃ g : MultilinearMap (𝟙 R.obj) (fun a => (X.obj a).toDGModule) (fibre α j)
      (Y.obj j).toDGModule, ∀ i, g.toFun (genTuple i) = v j i := by
  refine exists_multilinearMap (M := X.obj) (𝟙 R.obj) (fibre α j) _ (v j)
    (fun i => sum_degree_genTuple (M := X.obj) i ▸ hdeg j i) fun f hf _ i => ?_
  rw [hd j i]
  refine (Finset.sum_eq_zero fun a ha => ?_).symm
  have hz : (genTuple i a).boundary = (⟨(genTuple i a).degree - 1, 0, zero_mem _⟩ :
      (X.obj a).toDGModule.Homog) := by
    refine DGModule.Homog.ext rfl ?_
    change (X.obj a).toDGModule.d (genTuple i a).val = 0
    rw [genTuple_of_mem i ha]
    exact SemifreeModule.d_gen_of_differential_eq_zero (X.obj a) (hX a) _
  rw [hz, hf.slot_zero ha, smul_zero]

/-- The map of tuples with prescribed values. -/
noncomputable def freeHom : X ⟶ Y :=
  ⟨⟨𝟙 R, α, fun j => Classical.choose (exists_freeMultilinearMap hX α v hdeg hd j)⟩, rfl⟩

@[simp] theorem freeHom_indexHom : (freeHom hX α v hdeg hd).1.indexHom = α := rfl

/-- The values of the map with prescribed values. -/
theorem freeHom_gen (j : Fin Y.index.card) (i : Gens X.obj (fibre α j)) :
    ((freeHom hX α v hdeg hd).1.maps j).toFun (genTuple i) = v j i :=
  Classical.choose_spec (exists_freeMultilinearMap hX α v hdeg hd j) i

end Free

section Comp

variable {X Y Z : SemifreeOperators R} (F : X ⟶ Y) (G : Y ⟶ Z)

/-- The composite on a tuple: the second map at a tuple that lists the values of the first, up to
the sign of regrouping. -/
theorem comp_maps_eq (l : Fin Z.index.card) (x : ∀ a, ((X.obj a).toDGModule).Homog)
    (y : ∀ b, ((Y.obj b).toDGModule).Homog)
    (hy : ∀ b ∈ fibre G.1.indexHom l, ((F.1.maps b).toFun x) = (y b).val ∧
      ∑ a ∈ fibre F.1.indexHom b, (x a).degree = (y b).degree) :
    ((F ≫ G).1.maps l).toFun x =
      ((crossing F.1.indexHom (fibre (F.1.indexHom ≫ G.1.indexHom : X.index ⟶ Z.index) l)
        fun a => (x a).degree).negOnePow : ℤ) • (G.1.maps l).toFun y := by
  change ((crossing _ _ _).negOnePow : ℤ) • (G.1.maps l).toFun _ = _
  exact congrArg _ ((G.1.maps l).congr' fun b hb => DGModule.Homog.ext (hy b hb).2 (hy b hb).1)

/-- The composite on a tuple when no two positions cross. -/
theorem comp_maps_eq_of_not_crosses (l : Fin Z.index.card)
    (hα : ∀ a b, ¬ Crosses F.1.indexHom a b)
    (x : ∀ a, ((X.obj a).toDGModule).Homog)
    (y : ∀ b, ((Y.obj b).toDGModule).Homog)
    (hy : ∀ b ∈ fibre G.1.indexHom l, ((F.1.maps b).toFun x) = (y b).val ∧
      ∑ a ∈ fibre F.1.indexHom b, (x a).degree = (y b).degree) :
    ((F ≫ G).1.maps l).toFun x = (G.1.maps l).toFun y := by
  rw [comp_maps_eq F G l x y hy, crossing_eq_zero _ fun a _ b _ => hα a b, Int.negOnePow_zero,
    Units.val_one, one_smul]

end Comp

end DerivedGeometry
