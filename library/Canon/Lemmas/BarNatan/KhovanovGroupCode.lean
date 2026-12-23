/-
The graded Khovanov homology groups of a link diagram are those of its code.
-/
import Canon.BarNatan.KhovanovGroup
import Canon.Lemmas.BarNatan.CodeHomology

/-!
# Khovanov's homology from the formal Khovanov complex

Khovanov's topological field theory makes a complex of abelian groups of the formal Khovanov
complex of a link diagram.  Its homology is, as a graded group, Khovanov's homology of the diagram,
computed from the enhanced states, whatever the orders of the crossings and of the states.

## Main results

* `BarNatan.exists_addEquiv_khovanovHomology`: this isomorphism of graded groups.
* `BarNatan.exists_linearEquiv_map_part_khovanovHomology`: the orders do not matter.
-/

open CategoryTheory DirectSum

namespace BarNatan

/-- Other orders of the crossings and of the states give the same graded group. -/
theorem exists_linearEquiv_map_part_khovanovHomology (D : OrientedTangleDiagram [])
    (lo lo' : LinearOrder D.Crossing) (so so' : LinearOrder D.State) (i : ℤ) :
    ∃ e : (khovanovHomology D lo so i).carrier ≃ₗ[ℤ] (khovanovHomology D lo' so' i).carrier,
      ∀ j, ((khovanovHomology D lo so i).part j).map e.toLinearMap =
        (khovanovHomology D lo' so' i).part j := by
  obtain ⟨h, h₁⟩ := exists_toKob_obj_khovanovBracket D lo so
  obtain ⟨_, h₂⟩ := exists_toKob_obj_khovanovBracket D lo' so'
  obtain ⟨e, he⟩ :=
    exists_linearEquiv_map_map_comap_cubeComplex D h lo so lo' so' D.numNegative i
  change ∃ e : (homology (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) i).obj
      ⟨(toKob 0).obj (khovanovBracket D lo so)⟩ ≃ₗ[ℤ]
        (homology (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) i).obj
          ⟨(toKob 0).obj (khovanovBracket D lo' so')⟩,
    ∀ j, (khovanovHomologyPart D lo so i j).map e.toLinearMap =
      khovanovHomologyPart D lo' so' i j
  unfold khovanovHomologyPart
  rw [show (toKob 0).obj (khovanovBracket D lo so) = _ from h₁,
    show (toKob 0).obj (khovanovBracket D lo' so') = _ from h₂]
  exact ⟨e, fun j => he _⟩

/-- The Khovanov homology of an oriented link diagram is the sum of Khovanov's groups `H^{i,j}` of
enhanced states, and its part of degree `j` is the summand `H^{i,j}`. -/
theorem exists_addEquiv_khovanovHomology (D : OrientedTangleDiagram [])
    (lo : LinearOrder D.Crossing) (so : LinearOrder D.State) (i : ℤ) :
    ∃ e : (khovanovHomology D lo so i).carrier ≃+
        ⨁ j : ℤ, KhovanovB.homology ℤ D.toCode.1 D.toCode.2 i j,
      ∀ j x, x ∈ (khovanovHomology D lo so i).part j ↔ ∀ j' ≠ j, e x j' = 0 := by
  classical
  have hp (j : ℤ) : Nonempty (↥((khovanovHomology D lo so i).part j) ≃+
      KhovanovB.homology ℤ D.toCode.1 D.toCode.2 i j) := by
    obtain ⟨e, he⟩ := exists_linearEquiv_map_part_khovanovHomology D lo Fin.instLinearOrder so so i
    obtain ⟨g⟩ := D.nonempty_khovanovHomologyPart_linearEquiv so i j
    exact ⟨(e.toAddEquiv.addSubmonoidMap ((khovanovHomology D lo so i).part j).toAddSubmonoid).trans
      ((AddEquiv.addSubmonoidCongr (congrArg Submodule.toAddSubmonoid (he j))).trans g.toAddEquiv)⟩
  let f (j : ℤ) := (hp j).some
  let P (j : ℤ) := ↥((khovanovHomology D lo so i).part j)
  let c : (⨁ j, P j) ≃+ (khovanovHomology D lo so i).carrier :=
    AddEquiv.ofBijective (DirectSum.coeAddMonoidHom _) (khovanovHomology D lo so i).isInternal
  have ho {j : ℤ} (y : P j) : c (of P j y) = y.1 := DirectSum.coeAddMonoidHom_of _ j y
  refine ⟨c.symm.trans (DFinsupp.mapRange.addEquiv f), fun j x => ?_⟩
  obtain ⟨y, rfl⟩ := c.surjective x
  have hy (j' : ℤ) : c.symm.trans (DFinsupp.mapRange.addEquiv f) (c y) j' = 0 ↔ y j' = 0 := by
    rw [AddEquiv.trans_apply, c.symm_apply_apply]
    exact (f j').map_eq_zero_iff
  simp only [hy]
  constructor
  · intro h j' hj
    rw [show y = of P j ⟨c y, h⟩ from c.injective (ho (⟨c y, h⟩ : P j)).symm]
    exact of_eq_of_ne (β := P) j j' _ hj
  · intro h
    have h0 : y = of P j (y j) := DFinsupp.ext fun j' => by
      by_cases hj : j' = j
      · subst hj
        exact (of_eq_same (β := P) j' _).symm
      · exact (h j' hj).trans (of_eq_of_ne (β := P) j j' _ hj).symm
    rw [h0, ho]
    exact (y j).2

end BarNatan
