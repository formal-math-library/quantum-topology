import Canon.Lemmas.ComplementaryLemmas.GroupDevissage.Connected

/-!
# Base change of extensions

A base change of an extension of group schemes is an extension.

## Main results

* `ComplementaryLemmas.GroupDevissage.isExtension_pullback`.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped Obj

noncomputable section

namespace ComplementaryLemmas.GroupDevissage

variable {S T : Scheme.{u}}

/-- The points of a base change. -/
def pullbackPoints (P : CommGrp (Over S)) (f : T ⟶ S) (U : Over T) :
    ((Over.map f).obj U ⟶ P.X) ≃* (U ⟶ ((Over.pullback f).mapCommGrp.obj P).X) where
  __ := (Over.mapPullbackAdj f).homEquiv U P.X
  map_mul' x y := by
    have h (z) : (Over.mapPullbackAdj f).homEquiv U P.X z =
        (Over.mapPullbackAdj f).unit.app U ≫ (Over.pullback f).map z :=
      (Over.mapPullbackAdj f).homEquiv_unit _ _ _
    exact (h _).trans ((congrArg _ (map_mul (Functor.homMonoidHom (Over.pullback f)) x y)).trans
      ((comp_mul _ _ _).trans (congrArg₂ (· * ·) (h x).symm (h y).symm)))

/-- A base change of an fppf surjective morphism is fppf surjective. -/
theorem isFppfSurjective_pullback {B C : Over S} {q : B ⟶ C} (h : GroupScheme.IsFppfSurjective q)
    (f : T ⟶ S) : GroupScheme.IsFppfSurjective ((Over.pullback f).map q) := by
  intro U c
  let adj := Over.mapPullbackAdj f
  obtain ⟨W, g, b, hg, hb⟩ := h _ ((adj.homEquiv U C).symm c)
  let g' : Over.mk (g.left ≫ U.hom) ⟶ U := Over.homMk g.left
  let b' : (Over.map f).obj (Over.mk (g.left ≫ U.hom)) ⟶ B := Over.homMk b.left
    ((Over.w b).trans ((Over.w g).symm.trans (Category.assoc _ _ _).symm))
  refine ⟨_, g', adj.homEquiv _ B b', hg, (adj.homEquiv _ C).symm.injective ?_⟩
  rw [adj.homEquiv_naturality_left_symm, adj.homEquiv_naturality_right_symm,
    Equiv.symm_apply_apply]
  exact Over.OverMorphism.ext (congrArg (fun x => x.left) hb)

variable {A B C : Over S} [GrpObj A] [GrpObj B] [GrpObj C] {i : A ⟶ B} {q : B ⟶ C} [IsMonHom i]
  [IsMonHom q]

/-- An extension, in terms of the kernel. -/
theorem isExtension_of_isPullback (h : IsPullback i (toUnit A) q η[C])
    (hq : GroupScheme.IsFppfSurjective q) : GroupScheme.IsExtension i q where
  comp_eq_one := h.w.trans Hom.one_def.symm
  isIso_lift := by
    convert h.isoPullback.isIso_hom using 1
    exact pullback.hom_ext (by rw [pullback.lift_fst, h.isoPullback_hom_fst]) (toUnit_unique _ _)
  surjective := hq

/-- A base change of an extension is an extension. -/
theorem isExtension_pullback (h : GroupScheme.IsExtension i q) (f : T ⟶ S) :
    GroupScheme.IsExtension ((Over.pullback f).map i) ((Over.pullback f).map q) := by
  refine isExtension_of_isPullback ?_ (isFppfSurjective_pullback h.surjective f)
  exact ((isPullback_kernel h).map (Over.pullback f)).of_iso (.refl _) (.refl _)
    (Functor.Monoidal.εIso (Over.pullback f)).symm (.refl _) (by simp) (toUnit_unique _ _) (by simp)
    (by simp [Functor.obj.η_def])

end ComplementaryLemmas.GroupDevissage
