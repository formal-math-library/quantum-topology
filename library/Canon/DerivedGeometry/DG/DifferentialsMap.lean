import Canon.DerivedGeometry.DG.Differentials
import Canon.DerivedGeometry.DG.ZeroHomologyMap

/-!
# Functoriality of the differentials

A map of commutative dg algebras induces a semilinear map of their modules of differentials,
which sends `d a` to `d (f a)`.

## Main definitions

* `DerivedGeometry.DG.differentialsMap f`.
-/

universe u v

open CategoryTheory CommDGAlgCat

namespace DerivedGeometry.DG

variable {k : Type v} [CommRing k] {A B : CommDGAlgCat.{u} k} (f : A ⟶ B)

theorem mulHom_tensorMap (x : TensorCarrier A A) :
    multiplicationAlgHom B (tensorMapLinear f f x) = f.hom.toAlgHom (multiplicationAlgHom A x) := by
  induction x using tensor_induction with
  | h0 => simp
  | hadd x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | h i j a b ha hb =>
    rw [tensorMapLinear_tm, multiplicationAlgHom_tm, multiplicationAlgHom_tm, map_mul]

theorem tensorMap_mem_diagonalSquare {x : (tensor A A).obj.carrier}
    (hx : x ∈ diagonalSquare A) : (tensorMap f f).hom.toAlgHom x ∈ diagonalSquare B := by
  rw [mem_diagonalSquare] at hx
  induction hx using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨x, y, hx, hy, rfl⟩ := hz
    rw [map_mul]
    exact mul_mem_diagonalSquare B
      ((mulHom_tensorMap f x).trans ((congrArg f.hom.toAlgHom hx).trans (map_zero _)))
      ((mulHom_tensorMap f y).trans ((congrArg f.hom.toAlgHom hy).trans (map_zero _)))
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact neg_mem hx

/-- The map of first neighbourhoods of the diagonals. -/
noncomputable def neighbourhoodHom :
    (firstNeighbourhood A).obj.carrier →ₐ[k] (firstNeighbourhood B).obj.carrier :=
  (diagonalSquare A).ringCon.liftₐ
    ((DGQuotient.mk (tensor B B).obj (diagonalSquare B)).comp (tensorMap f f).hom.toAlgHom)
    fun x y h => (RingCon.ker_apply _).2 <| sub_eq_zero.1 <| (map_sub _ x y).symm.trans <|
      DGQuotient.mk_eq_zero.2
        (tensorMap_mem_diagonalSquare f ((TwoSidedIdeal.rel_iff _ _ _).1 h))

theorem augmentation_neighbourhoodHom (x : (firstNeighbourhood A).obj.carrier) :
    (augmentation B).hom.toAlgHom (neighbourhoodHom f x) =
      f.hom.toAlgHom ((augmentation A).hom.toAlgHom x) := by
  obtain ⟨x, rfl⟩ := DGQuotient.mk_surjective x
  exact mulHom_tensorMap f x

/-- The map `Ω_A → Ω_B` of a map `f : A → B` of commutative dg algebras, semilinear over `f`,
that sends the differential of `a` to that of `f a`.

See more: standard textbooks -/
noncomputable def differentialsMap : (differentials A).carrier →+ (differentials B).carrier :=
  AddMonoidHom.mk'
    (fun x => ⟨neighbourhoodHom f x.1, by
      change (augmentation B).hom.toAlgHom (neighbourhoodHom f x.1) = 0
      exact (augmentation_neighbourhoodHom f x.1).trans
        ((congrArg f.hom.toAlgHom x.2).trans (map_zero _))⟩)
    fun x y => Subtype.ext (map_add (neighbourhoodHom f) x.1 y.1)

theorem differentialsMap_universalDerivation (a : A.obj.carrier) :
    differentialsMap f (universalDerivation A a) =
      universalDerivation B (f.hom.toAlgHom a) := by
  refine Subtype.ext ?_
  change neighbourhoodHom f
      ((derivationSection A).hom.toAlgHom a - (zeroSection A).hom.toAlgHom a) = _
  rw [map_sub]
  refine congrArg₂ (fun x y : (firstNeighbourhood B).obj.carrier => x - y) ?_ ?_
  · change DGQuotient.mk (tensor B B).obj (diagonalSquare B) (tensorMapLinear f f (tm 1 a)) =
      DGQuotient.mk (tensor B B).obj (diagonalSquare B) (tm 1 (f.hom.toAlgHom a))
    rw [tensorMapLinear_tm, map_one]
  · change DGQuotient.mk (tensor B B).obj (diagonalSquare B) (tensorMapLinear f f (tm a 1)) =
      DGQuotient.mk (tensor B B).obj (diagonalSquare B) (tm (f.hom.toAlgHom a) 1)
    rw [tensorMapLinear_tm, map_one]

end DerivedGeometry.DG
