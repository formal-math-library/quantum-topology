import Canon.HigherCat.Gamma.Witnesses.IsoNerveArrow
import Canon.HigherCat.Gamma.Witnesses.VectGamma
import Canon.Lemmas.HigherCat.ClosedCellsDiscrete
import Canon.Lemmas.HigherCat.ClosedCellsUnit
import Canon.Lemmas.HigherCat.DeloopingSegal
import Canon.Lemmas.HigherCat.PathArrow
import Canon.Lemmas.HigherCat.UnitEndomorphisms

/-!
# Closed cells of a symmetric monoidal category: morphisms between unit objects

A functor `G` from Segal's category `Γ` to categories that satisfies Segal's condition is a
symmetric monoidal category: `G⟨1⟩` is the category, `G⟨0⟩` is equivalent to a point, and the
functor `G⟨0⟩ ⥤ G⟨1⟩` of the morphism `⟨0⟩ ⟶ ⟨1⟩` picks the unit objects. For the functor
`HigherCat.gammaNerve G` to 1-uple simplicial spaces this file identifies the closed cells of
dimension one: a morphism between two unit objects is a closed cell, and for any two objects
`e`, `e'` of `G⟨0⟩` the path components of the space of closed cells are exactly the morphisms
from the unit object of `e` to the unit object of `e'`.

An endomorphism `f` of a unit object, as an arrow of the classification diagram of `G⟨1⟩`, has
the faces of the unit cell under it: it is closed on the nose, the closed cell on it
(`HigherCat.closedCells.ofCell`) is the closed cell of `f`, and so is the closed cell of the
loop at the unit object that `f` is.

For the vector spaces over a field `K` under the tensor product the morphisms between unit
objects are the scalars, so the path components of the closed cells of dimension one of
`HigherCat.vectGamma K` are the elements of `K`.

The closed cell `HigherCat.gammaNerve.closedCell G f` of a morphism `f` between unit objects,
the loop `HigherCat.gammaNerve.unitLoop G f` of an endomorphism of a unit object, the
endomorphism `HigherCat.TensorFamily.scalarEnd E a` of the unit object that multiplies the unit
line by a scalar and its closed cell and loop `HigherCat.vectGamma.scalarCell K E a`,
`HigherCat.vectGamma.scalarLoop K E a` are defined with the other lemmas on endomorphisms of
unit objects; this file proves that they exhaust the closed cells up to paths.

## Main statements

* `HigherCat.gammaNerve.bijective_π₀_mk_closedCell`.
* `HigherCat.TensorFamily.bijective_scalarEnd`.
* `HigherCat.vectGamma.bijective_π₀_mk_scalarCell`.
-/

universe v u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

open NUpleSimplicialSpace

/-! ### Arrows of a classification diagram between named end points -/

section IsoNerve

variable {C : Type u} [Category.{v} C]

/-- The morphisms of a category from `a` to `b` are the path components of the space of arrows
of its classification diagram between any two points `p`, `q` that are the points of `a` and
of `b`: the class of the point of the chain with the one arrow `f` corresponds to `f`. -/
theorem bijective_π₀_mk_point_isoNerveEdge {a b : C} {p q : ((isoNerve C) _⦋0⦌) _⦋0⦌}
    (hp : isoNervePoint a = p) (hq : isoNervePoint b = q) :
    Function.Bijective (fun f : a ⟶ b =>
      SSet.π₀.mk (mapSpace.point (isoNerve C) (isoNerveEdge f)
        ((isoNerveArrow_src f).trans hp) ((isoNerveArrow_tgt f).trans hq))) := by
  have key : ∀ f : a ⟶ b, (⟨p, q, SSet.π₀.mk (mapSpace.point (isoNerve C) (isoNerveEdge f)
      ((isoNerveArrow_src f).trans hp) ((isoNerveArrow_tgt f).trans hq))⟩ :
      HoArrow (isoNerve C)) = isoNerveArrow f :=
    fun f => HoArrow.mk_point_eq_ofEdge _ _ _
  constructor
  · intro f g h
    apply isoNerveArrow_injective
    rw [← key f, ← key g]
    exact congrArg (fun w => (⟨p, q, w⟩ : HoArrow (isoNerve C))) h
  · intro w
    obtain ⟨f, hf⟩ := exists_isoNerveArrow_of_src_tgt (⟨p, q, w⟩ : HoArrow (isoNerve C))
      hp.symm hq.symm
    refine ⟨f, ?_⟩
    rw [← key f] at hf
    exact (eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj hf).2)).2).symm

end IsoNerve

/-! ### Closed cells of a functor from Segal's category to categories -/

namespace gammaNerve

variable (G : SegalGamma ⥤ Cat.{v, u})

/-- The levels of the values of `gammaNerve G` are Kan complexes. -/
theorem kanComplex_obj_obj (m : SegalGamma) (M : (Fin 1 → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex (((gammaNerve G).obj m).obj M) :=
  kanComplex_isoNerve_obj (G.obj m) (op (M.unop 0))

/-- For a symmetric monoidal category `G` and two objects `e`, `e'` of `G⟨0⟩`, the path
components of the space of closed cells of dimension one are the morphisms from the unit
object of `e` to the unit object of `e'`: every closed cell lies in the path component of the
closed cell of exactly one such morphism. -/
theorem bijective_π₀_mk_closedCell (hG : IsSymmetricMonoidal (gammaNerve G))
    (e e' : G.obj (0 : ℕ)) :
    Function.Bijective (fun f : (unitFunctor G).obj e ⟶ (unitFunctor G).obj e' =>
      SSet.π₀.mk (closedCell G f)) := by
  have h₁ := bijective_π₀_mk_point_isoNerveEdge (C := G.obj (1 : ℕ))
    (objZero_objMap_isoNervePoint G e).symm (objZero_objMap_isoNervePoint G e').symm
  have h₂ := (isWeakEquivalence_homSpaceToRelHom_app
    ((gammaNerve G).map (SegalGamma.unitHom (1 : ℕ))) (isoNervePoint e) (isoNervePoint e')
    (kanComplex_obj_obj G _) (kanComplex_obj_obj G _)
    (fun M => hG.isWeakEquivalence_toUnit_obj_zero M) (op (zeroIndex 0))).bijective_mapπ₀
  exact h₂.comp h₁

end gammaNerve

/-! ### Vector spaces: the morphisms between unit objects are the scalars -/

namespace TensorFamily

variable {K : Type u} [Field K]

/-- The endomorphisms of the unit object are the scalars: every endomorphism of the unit
object of `E` multiplies the unit line by exactly one scalar. -/
theorem bijective_scalarEnd (E : TensorFamily K 0) : Function.Bijective (scalarEnd E) := by
  constructor
  · intro a b h
    have h₁ : ((scalarEnd E a).app {1} ⟨1, one_mem_V_unitObj E⟩ : (unitObj E).R) =
        (scalarEnd E b).app {1} ⟨1, one_mem_V_unitObj E⟩ := by rw [h]
    rw [scalarEnd_app, scalarEnd_app] at h₁
    have h₂ : algebraMap K (unitObj E).R a = algebraMap K (unitObj E).R b := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      exact h₁
    exact (algebraMap K (unitObj E).R).injective h₂
  · intro g
    have hg : ((g.app {1} ⟨1, one_mem_V_unitObj E⟩ : (unitObj E).V {1}) : (unitObj E).R) ∈
        (1 : Submodule K (unitObj E).R) := by
      rw [← V_unitObj]
      exact Subtype.property _
    obtain ⟨c, hc⟩ := Submodule.mem_one.1 hg
    refine ⟨c, Hom.ext_of_atoms (fun _ : Fin 1 => {1}) singleton_one_eq fun _ => ?_⟩
    rw [scalarEnd_app]
    ext y
    have hy' : (y : (unitObj E).R) ∈ (1 : Submodule K (unitObj E).R) := by
      rw [← V_unitObj]
      exact y.2
    obtain ⟨d, hd⟩ := Submodule.mem_one.1 hy'
    have hy : y = d • ⟨1, one_mem_V_unitObj E⟩ :=
      Subtype.ext (hd.symm.trans (Algebra.algebraMap_eq_smul_one d))
    rw [hy, LinearMap.smul_apply, LinearMap.id_apply, map_smul, Submodule.coe_smul,
      Submodule.coe_smul, Submodule.coe_smul, ← hc, Algebra.algebraMap_eq_smul_one,
      smul_comm]

end TensorFamily

namespace vectGamma

variable (K : Type u) [Field K]

/-- The path components of the closed cells of dimension one of the vector spaces over `K`
are the scalars: every closed cell lies in the path component of the closed cell of exactly
one scalar. -/
theorem bijective_π₀_mk_scalarCell (E : TensorFamily K 0) :
    Function.Bijective (fun a : K => SSet.π₀.mk (scalarCell K E a)) :=
  (gammaNerve.bijective_π₀_mk_closedCell (tensorFamilyGamma K) (isSymmetricMonoidal_vectGamma K)
    E E).comp (TensorFamily.bijective_scalarEnd E)

end vectGamma

end HigherCat
