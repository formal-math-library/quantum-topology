import Canon.LanglandsStatement.StackLine.Operations

/-!
# Constant lines and sections of gerbes of square roots

A line over the ground ring gives a constant line on every prestack.  A line `M` is a square root
of `M ⊗ M`, so it gives a section of the gerbe of square roots of the latter, and, with an
isomorphism of `M ⊗ M` with the inverse image of a line `L` along a morphism `F`, a lift of `F`
to the gerbe of `L`.

## Main definitions

* `LanglandsStatement.StackLine.constant X V`: the constant line.
* `LanglandsStatement.squareRootSection M`: the tautological section.
* `LanglandsStatement.rootSection F e`: the lift of `F` given by a square root.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct

namespace LanglandsStatement

open DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The constant line with value an invertible module `V` over the ground ring.

See more: glc-i-construction-functor p.11 -/
def StackLine.constant (X : ClassicalPrestack k) (V : ModuleCat.{u} k) [Module.Invertible k V] :
    StackLine X where
  module a := ModuleCat.of _ (X.p.obj a ⊗[k] V)
  invertible a := inferInstanceAs (Module.Invertible (X.p.obj a) (X.p.obj a ⊗[k] V))
  map φ := ((X.p.map φ).hom.toLinearMap.rTensor V).toAddMonoidHom
  map_smul φ r x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul s v => simp [smul_tmul', map_mul]
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  span_range_map {a b} φ := by
    refine Submodule.eq_top_iff'.2 fun z => ?_
    induction z using TensorProduct.induction_on with
    | zero => exact Submodule.zero_mem _
    | tmul s v =>
      have h : (s ⊗ₜ[k] v : X.p.obj b ⊗[k] V) = s • ((1 : X.p.obj b) ⊗ₜ[k] v) := by
        rw [smul_tmul', smul_eq_mul, mul_one]
      rw [h]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(1 : X.p.obj a) ⊗ₜ[k] v, by simp⟩)
    | add x y hx hy => exact Submodule.add_mem _ hx hy
  map_id a x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul s v => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  map_comp φ ψ x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul s v => simp
    | add x y hx hy => simp only [map_add, hx, hy]

variable {X Y : ClassicalPrestack k}

/-- A line as a square root of its square, the pairing being the tensor product. -/
def squareRootSectionPoint (M : StackLine X) (a : X.obj) : SquareRootPoint (M.tensor M) where
  point := a
  root := M.module a
  invertible := M.invertible a
  square := TensorProduct.mk (X.p.obj a) (M.module a) (M.module a)
  square_surjective := fun z =>
    ⟨z, congrArg (fun f => f z) (TensorProduct.lift_mk (R := X.p.obj a) (M := M.module a)
      (N := M.module a))⟩

/-- The section of the gerbe of square roots of the square of a line given by the line. -/
def squareRootSection (M : StackLine X) :
    X.toBasedCategory ⥤ᵇ (squareRootGerbe (M.tensor M)).toBasedCategory where
  obj := squareRootSectionPoint M
  map φ :=
    { point := φ
      root := M.map φ
      root_smul := M.map_smul φ
      span_range_root := M.span_range_map φ
      map_square := fun _ _ => rfl }
  map_id a := SquareRootPoint.Hom.ext rfl (AddMonoidHom.ext (M.map_id a))
  map_comp φ ψ := SquareRootPoint.Hom.ext rfl (AddMonoidHom.ext (M.map_comp φ ψ))
  w := rfl

/-- The lift of a morphism `F` to the gerbe of square roots of a line `L` given by a square root
of the inverse image of `L`.

See more: glc-i-construction-functor p.11 -/
def rootSection {L : StackLine X} {M : StackLine Y}
    (F : Y.toBasedCategory ⥤ᵇ X.toBasedCategory) (e : StackLine.Iso (M.tensor M) (L.pullback F)) :
    Y.toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory :=
  (squareRootSection M).comp (squareRootGerbeMap F e)

end LanglandsStatement

end
