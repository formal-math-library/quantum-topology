import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Torsors

/-!
# Points of a torsor as maps to trivial torsors

A point of a torsor with values in an algebra is the same as a map to the trivial torsor there. The
map of a point is natural in the torsor, and automorphisms of the trivial torsor move the point.

## Main definitions and results

* `HopfAlgebra.AffineTorsor.toTrivial`, `DerivedGeometry.LocallyTrivialTorsor.toTrivial`: the map of
  a point.
* `DerivedGeometry.LocallyTrivialTorsor.comp_toTrivial`: it is natural in the torsor.
* `DerivedGeometry.LocallyTrivialTorsor.toTrivial_comp`: maps of trivial torsors move the point.
-/

noncomputable section

universe u

open CategoryTheory HopfAlgebra WithConv RightComodule

namespace HopfAlgebra.AffineTorsor

variable {k H B B' C : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [CommRing B'] [Algebra k B'] [CommRing C] [Algebra k C]

/-- A point of a torsor with values in an algebra gives a map to the trivial torsor there. -/
def toTrivial (U : AffineTorsor k H B) (p : U.A →ₐ[k] C) :
    Hom (p.comp U.baseMap) U (trivial k H C) where
  toAlgHom := U.isAlgebraCoaction.act ((trivial k H C).baseMap.comp p)
    (homPoint (trivialisation k H C) : WithConv (H →ₐ[k] (trivial k H C).A))
  isEquivariant := by
    set T := trivial k H C
    set t := homPoint (trivialisation k H C)
    set f := U.isAlgebraCoaction.act (T.baseMap.comp p) (t : WithConv (H →ₐ[k] T.A))
    let L : T.A →ₐ[k] TensorProduct k T.A H := Algebra.TensorProduct.includeLeft
    have e : T.isAlgebraCoaction.algHom.comp f = U.isAlgebraCoaction.act (L.comp f)
        (toConv Algebra.TensorProduct.includeRight) := by
      have h₁ := congrArg (fun u : Points k H (TensorProduct k T.A H) =>
        (u : WithConv (H →ₐ[k] TensorProduct k T.A H))) (algHom_homPoint (trivialisation k H C))
      have h₂ : T.isAlgebraCoaction.algHom.comp (T.baseMap.comp p) = L.comp (T.baseMap.comp p) :=
        AlgHom.ext fun a => mem_invariants.mp (T.isTorsor.isInvariantOver (p a))
      refine (U.isAlgebraCoaction.comp_act _ _ _).trans ?_
      rw [h₂, U.isAlgebraCoaction.comp_act L, U.isAlgebraCoaction.act_act]
      exact congrArg (U.isAlgebraCoaction.act (L.comp (T.baseMap.comp p))) h₁
    refine LinearMap.ext fun a => ?_
    refine Eq.trans ?_ (DFunLike.congr_fun e a).symm
    rw [IsAlgebraCoaction.act_apply]
    show f.toLinearMap.rTensor H (U.coaction.coact a) = _
    induction U.coaction.coact a using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul b c => simp [L]
  map_algebraMap b := by
    rw [IsAlgebraCoaction.act_algebraMap _ U.isTorsor.isInvariantOver]
    rfl

/-- The map of a point is natural in the torsor. -/
theorem toTrivial_comp {ψ : B →ₐ[k] B'} {U : AffineTorsor k H B} {U' : AffineTorsor k H B'}
    (f : Hom ψ U U') (p : U'.A →ₐ[k] C) :
    (U'.toTrivial p).toAlgHom.comp f.toAlgHom = (U.toTrivial (p.comp f.toAlgHom)).toAlgHom :=
  U.isAlgebraCoaction.act_comp_of_isEquivariant U'.isAlgebraCoaction f.isEquivariant _ _

end HopfAlgebra.AffineTorsor

namespace DerivedGeometry

open AffineTorsor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- A map of trivial torsors moves the map of a point by the inverse of its element. -/
theorem classifyingTrivialMap_comp_toTrivial {B : Type u} [CommRing B] [Algebra k B]
    (U : AffineTorsor k H B)
    {a b : ActedFunctor.QuotientPoint (ActedFunctor.point (affineGroupFunctor k H))} (f : a ⟶ b)
    (p : U.A →ₐ[k] a.base) :
    (classifyingTrivialMap k H f).toAlgHom.comp (U.toTrivial p).toAlgHom =
      (U.toTrivial (U.isAlgebraCoaction.act (f.base.hom.comp p)
        ((f.elem⁻¹ : Points k H b.base) : WithConv (H →ₐ[k] b.base)))).toAlgHom := by
  have h := congrArg homPoint (classifyingTrivialMap_spec k H f)
  rw [homPoint_translateLeft] at h
  refine (U.isAlgebraCoaction.comp_act _ _ _).trans ?_
  have h₁ : (classifyingTrivialMap k H f).toAlgHom.comp ((trivial k H a.base).baseMap.comp p) =
      (trivial k H b.base).baseMap.comp (f.base.hom.comp p) :=
    AlgHom.ext fun x => (classifyingTrivialMap k H f).map_algebraMap (p x)
  rw [h₁]
  have h₂ : (toConv ((classifyingTrivialMap k H f).toAlgHom.comp
      (homPoint (trivialisation k H a.base) : WithConv (H →ₐ[k] (trivial k H a.base).A)).ofConv)) =
        toConv ((trivial k H b.base).baseMap.comp
          ((f.elem⁻¹ : Points k H b.base) : WithConv (H →ₐ[k] b.base)).ofConv) *
            (homPoint (trivialisation k H b.base) : WithConv (H →ₐ[k] (trivial k H b.base).A)) :=
    congrArg (fun u : Points k H (trivial k H b.base).A =>
      (u : WithConv (H →ₐ[k] (trivial k H b.base).A))) h
  rw [h₂, ← U.isAlgebraCoaction.act_act]
  exact congrArg (fun x => U.isAlgebraCoaction.act x _)
    (U.isAlgebraCoaction.comp_act (trivial k H b.base).baseMap (f.base.hom.comp p) _).symm

namespace LocallyTrivialTorsor

variable (T : LocallyTrivialTorsor k H)

/-- The map from a torsor to a trivial one of a point of the torsor. -/
def toTrivial (a : ActedFunctor.QuotientPoint (ActedFunctor.point (affineGroupFunctor k H)))
    (p : T.torsor.A →ₐ[k] a.base) : T ⟶ (torsorClassifyingFunctor k H).obj a where
  base := CommAlgCat.ofHom (p.comp T.torsor.baseMap)
  map := T.torsor.toTrivial p

variable {T}

/-- These maps are natural in the torsor. -/
theorem comp_toTrivial {T' : LocallyTrivialTorsor k H} (f : T ⟶ T')
    {a : ActedFunctor.QuotientPoint (ActedFunctor.point (affineGroupFunctor k H))}
    (p : T'.torsor.A →ₐ[k] a.base) :
    f ≫ T'.toTrivial a p = T.toTrivial a (p.comp f.map.toAlgHom) := by
  refine Hom.ext (CommAlgCat.hom_ext (AlgHom.ext fun x => ?_))
    (AffineTorsor.toTrivial_comp f.map p)
  exact congrArg p (f.map.map_algebraMap x).symm

/-- A map of trivial torsors moves the map of a point by the inverse of its element. -/
theorem toTrivial_comp
    {a b : ActedFunctor.QuotientPoint (ActedFunctor.point (affineGroupFunctor k H))} (f : a ⟶ b)
    (p : T.torsor.A →ₐ[k] a.base) :
    T.toTrivial a p ≫ (torsorClassifyingFunctor k H).map f =
      T.toTrivial b (T.torsor.isAlgebraCoaction.act (f.base.hom.comp p)
        ((f.elem⁻¹ : Points k H b.base) : WithConv (H →ₐ[k] b.base))) := by
  refine Hom.ext (CommAlgCat.hom_ext (AlgHom.ext fun x => ?_))
    (classifyingTrivialMap_comp_toTrivial T.torsor f p)
  exact (T.torsor.isAlgebraCoaction.act_algebraMap T.torsor.isTorsor.isInvariantOver
    (f.base.hom.comp p) ((f.elem⁻¹ : Points k H b.base) : WithConv (H →ₐ[k] b.base)) x).symm

end LocallyTrivialTorsor

end DerivedGeometry
