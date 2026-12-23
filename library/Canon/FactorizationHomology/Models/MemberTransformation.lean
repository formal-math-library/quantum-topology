import Canon.FactorizationHomology.Models.MemberSimplex
import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.CoCartesian

/-!
# The transformation from a family of manifolds to its members

On the fibre of `MfldOp n` over the pointed set `⟨m⟩`, the morphisms from the families to the
one-member families of their members of index `i` form a map from the fibre times `Δ[1]` to
`MfldOp n`: it starts at the inclusion of the fibre and ends at the map that takes the member
of index `i`.

## Main definitions and results

* `FactorizationHomology.MfldOp.memberTransformation m i`: this map.
* `FactorizationHomology.MfldOp.ι₀_comp_memberTransformation`,
  `FactorizationHomology.MfldOp.ι₁_comp_memberTransformation_app`: its two ends.
* `FactorizationHomology.MfldOp.memberSubcomplex P`: the full simplicial subset of `MfldOp n`
  on the families all of whose members satisfy `P`; the transformation preserves it
  (`FactorizationHomology.MfldOp.memberTransformation_app_mem`).
-/

universe u

open CategoryTheory Simplicial SimplicialCategory Opposite

namespace FactorizationHomology

namespace MfldOp

variable {n : ℕ}

open MonoidalCategory CartesianMonoidalCategory InfinityCat

/-- The monotone map to `{0, 1}` that a simplex of `Δ[1]` is, on the copy of its set of vertices
in the universe of the manifolds. -/
def coord {d : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u + 1}).obj d) :
    ULift.{u} (Fin (d.unop.len + 1)) →o Fin 2 :=
  (SSet.stdSimplex.objEquiv t).toOrderHom.comp ⟨ULift.down, fun _ _ h => h⟩

/-- The transformation from the inclusion of the fibre of `MfldOp n` over `⟨m⟩` to the functor
that takes the member of index `i`: on a simplex of the fibre and a simplex of `Δ[1]` it is the
simplicial functor that is the given one on the vertices over `0` and the simplicial functor
of the members of index `i` on the vertices over `1`. -/
noncomputable def memberTransformation (m : ℕ) (i : Fin m) :
    (fibre (proj n) (NFin.pt.{u + 1} m) : SSet.{u + 1}) ⊗ Δ[1] ⟶ MfldOp.{u} n where
  app d := ↾fun x => (cylData (isOver_of_mem_ofSimplex x.1.2) i (coord x.2)).functor
  naturality d d' θ := by
    ext x
    exact (CoherentNerve.RetractData.functor_comap
      (cylData (isOver_of_mem_ofSimplex x.1.2) i (coord x.2)) θ.unop.toOrderHom.uliftMap).symm

/-- The transformation to the members of index `i` starts at the inclusion of the fibre. -/
theorem ι₀_comp_memberTransformation (m : ℕ) (i : Fin m) :
    SSet.ι₀ ≫ memberTransformation.{u} (n := n) m i = (fibre (proj n) (NFin.pt.{u + 1} m)).ι := by
  ext d x
  exact cylData_functor_zero (isOver_of_mem_ofSimplex x.2) i

/-- The transformation to the members of index `i` ends at the simplicial functors of the
members of index `i`. -/
theorem ι₁_comp_memberTransformation_app (m : ℕ) (i : Fin m) {d : SimplexCategoryᵒᵖ}
    (x : (fibre (proj n) (NFin.pt.{u + 1} m) : SSet.{u + 1}).obj d) :
    (SSet.ι₁ ≫ memberTransformation.{u} (n := n) m i).app d x =
      memberSimplex (isOver_of_mem_ofSimplex x.2) i :=
  rfl

variable (P : Mfld.{u} n → Prop)

/-- The full simplicial subset of `MfldOp n` on the families all of whose members satisfy
`P`. -/
noncomputable abbrev memberSubcomplex : (MfldOp.{u} n).Subcomplex :=
  fullSubcomplex (MfldOp.{u} n) {S | ∀ i, P ((family S).2 i)}

/-- If all members of a family satisfy `P`, then so do all members of the family itself and of
the one-member family of any of its members. -/
theorem Fam.forall_cylObj (ε : Fin 2) (y : MfldOp.Fam.{u} n) (jy : Fin y.1)
    (hy : ∀ j, P (y.2 j)) (j : Fin (Fam.cylObj ε y jy).1) : P ((Fam.cylObj ε y jy).2 j) := by
  fin_cases ε
  · exact hy j
  · exact hy jy

/-- The transformation to the members of index `i` preserves the simplicial subset of the
families all of whose members satisfy `P`. -/
theorem memberTransformation_app_mem (m : ℕ) (i : Fin m) {d : SimplexCategoryᵒᵖ}
    (x : ((fibre (proj n) (NFin.pt.{u + 1} m) : SSet.{u + 1}) ⊗ Δ[1]).obj d)
    (hx : x.1.1 ∈ (memberSubcomplex P).obj d) :
    (memberTransformation.{u} (n := n) m i).app d x ∈ (memberSubcomplex P).obj d :=
  fun v j => Fam.forall_cylObj P _ _ _ (hx v) j

end MfldOp

end FactorizationHomology
