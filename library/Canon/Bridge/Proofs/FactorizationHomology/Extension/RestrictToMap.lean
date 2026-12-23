/-
The restriction of the map of an extension to the objects with the property.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Extension.Restriction
import Canon.Bridge.Proofs.FactorizationHomology.Extension.SimplexData

/-!
# Restricting the map of coherent functors

* `LinearData.comp_toPrOp_eq`: a map agrees with that of coherent functors once it does on every
  triangle.
* `LinearStructure.tri_simplexData_linearData`: at objects with the property the triangles of
  prescribed values are those of the functor on disks.
-/

open CategoryTheory CategoryTheory.Limits Simplicial Opposite InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

universe w

open PrTensor OperadicNerve

variable {k : Type w} [CommRing k] {C : Type (w + 2)} [Category.{w + 1} C]
  [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {U : C ⥤ Type (w + 1)}
  {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}

/-- A map agrees with the map of coherent functors once it agrees on the triangles. -/
theorem LinearData.comp_toPrOp_eq (L : LinearData k C hC) {K : SSet.{w + 2}}
    (j : K ⟶ (underlying (proj U hC) : SSet.{w + 2})) (A : K ⟶ PrOp.{w} k)
    (h : ∀ σ : K _⦋2⦌,
      (L.simplexData (j.app _ σ)).tri (i := ULift.up 0) (j := ULift.up 1) (l := ULift.up 2)
          (show (0 : Fin 3) ≤ 1 by decide) (show (1 : Fin 3) ≤ 2 by decide) =
        imageTri A σ (i := 0) (j := 1) (l := 2) (by decide) (by decide)) :
    j ≫ L.toPrOp U = A := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun σ => ?_)
  refine Eq.trans ?_ (OrderData.toFunctor_ofFunctor (k := k)
    (A.app d σ : EnrichedFunctor SSet.{w + 1} _ (PrOp.Fam.{w} k)))
  refine congrArg OrderData.toFunctor (OrderData.ext_of_tri
    (D := L.simplexData (n := d.unop.len) (j.app d σ))
    (D' := imageData A (n := d.unop.len) σ) fun i i' l hi hl => ?_)
  let g := SimplexCategory.mkOfLeComp i.down i'.down l.down hi hl
  have h₀ := h (K.map g.op σ)
  rw [NatTrans.naturality_apply j g.op σ, L.simplexData_map g,
    imageTri, imageData_map A g σ] at h₀
  exact h₀

namespace DiskFunctor.LinearStructure

variable {P : C → Prop} {F : DiskFunctor.{w, w + 1} hC P} {L : F.LinearStructure k}
  {Large : C → Prop} (hL : ∀ {M N : C}, (M ⟶ N) → Large M → Large N)

/-- At objects with the property the triangle of prescribed values is that of the functor on
disks. -/
theorem tri_simplexData_linearData (pick : ∀ M, L.Pick Large M) (hF : F.IsStrictId)
    (hP : ∀ D : {D : C // P D}, ¬ Large D.1)
    (hpick : ∀ D : {D : C // P D}, pick D.1 = Pick.taut D (hP D))
    {J : Type (w + 1)} [LinearOrder J]
    {S : EnrichedFunctor SSet.{w + 1} (SimplicialThickening J) (OperadicNerve.Fam U hC)}
    (hS : IsUnarySimplex S) {i j l : J} (h : i ≤ j) (h' : j ≤ l)
    (hi : P (hS.vertexMember ⟨i⟩)) (hj : P (hS.vertexMember ⟨j⟩))
    (hl : P (hS.vertexMember ⟨l⟩)) :
    ((linearData hL pick).orderData hS).tri h h' =
      sideTriangle (D := ⟨hS.vertexMember ⟨i⟩, hi⟩) (D' := ⟨hS.vertexMember ⟨j⟩, hj⟩)
        (Pick.taut (L := L) (Large := Large) ⟨hS.vertexMember ⟨l⟩, hl⟩ (hP _))
        (hS.triangleClass h h') :=
  (tri_linearData_out hL pick (D := ⟨hS.vertexMember ⟨i⟩, hi⟩)
    (D' := ⟨hS.vertexMember ⟨j⟩, hj⟩) (hP _) (hP _) hF (hpick ⟨_, hi⟩) (hpick ⟨_, hj⟩)
    (hS.triangleClass h h')).trans
      (congrArg (fun p => sideTriangle (D := ⟨hS.vertexMember ⟨i⟩, hi⟩)
        (D' := ⟨hS.vertexMember ⟨j⟩, hj⟩) p (hS.triangleClass h h')) (hpick ⟨_, hl⟩))

end DiskFunctor.LinearStructure

end FactorizationHomology.Bridge

end
