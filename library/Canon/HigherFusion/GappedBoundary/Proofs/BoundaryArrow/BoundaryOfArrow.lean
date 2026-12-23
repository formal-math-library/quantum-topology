import Canon.HigherFusion.GappedBoundary.Proofs.BoundaryArrow.BoundaryPush

/-!
# Boundary theories from an arrow in a part with duals

An arrow of a part with duals whose source is in the component of a unit object gives, in the
target, boundary theories whose value at the half-interval is equivalent, among arrows, to its
image.

## Main results

* `HigherFusion.exists_vertex_unitSourceArrows`: arrows with source a unit as vertices.
* `HigherFusion.exists_boundaryTheory_of_arrow`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord CobordismProgram
open HigherCat.NUpleSimplicialSpace MonoidalCategory

noncomputable section

namespace HigherFusion

variable {A D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- An arrow whose source is in the component of the unit object of `e` is the arrow of a vertex
of the space of arrows with source identified with the unit. -/
theorem exists_vertex_unitSourceArrows (hD : IsSymmetricMonoidalComplete D)
    (e : (D.obj (0 : ℕ)).Obj) (f : ((D.obj (1 : ℕ)).obj (op (arrowIndex 2))) _⦋0⦌)
    (hf : SSet.π₀.mk ((sourceMap (D.obj (1 : ℕ))).app (op ⦋0⦌) f) =
      SSet.π₀.mk (gammaBase D e (1 : ℕ))) :
    ∃ a : (unitSourceArrows (n := 2) D) _⦋0⦌,
      (unitSourceArrows.arrow (n := 2) D).app (op ⦋0⦌) a = f := by
  have : SSet.KanComplex (D.obj (1 : ℕ)).core := (hD.2 (1 : ℕ)).2.1 (zeroIndex 3)
  obtain ⟨E⟩ := nonempty_edge_of_π₀_mk_eq (K := (D.obj (1 : ℕ)).core) hf
  obtain ⟨p, h₀, h₁⟩ := (pathSpace.exists_hom_iff_nonempty_edge _ _).2 ⟨E⟩
  let φ : Δ[0] ⟶ unitFiberArrows D e :=
    hoPullback.mk (SSet.const f) (𝟙 _) p
      ((SSet.const_comp _ _).trans h₀.symm) ((Category.id_comp _).trans h₁.symm)
  refine ⟨(unitSourceArrows.ofFiber (n := 2) D e).app (op ⦋0⦌) (SSet.yonedaEquiv φ), ?_⟩
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (hoPullback.map_fst _ _ _ _ _)
    (op ⦋0⦌)) (SSet.yonedaEquiv φ)).trans ?_
  refine (SSet.yonedaEquiv_comp φ (unitFiberArrows.arrow D e)).symm.trans ?_
  exact (congrArg SSet.yonedaEquiv (hoPullback.mk_fst _ _ _ _ _)).trans (SSet.yonedaEquiv_const _)

/-- **Boundary theories from an arrow of a part with duals.**  If the source of an arrow `f` of
the part is in the component of a unit object, then every framed theory in the target with value
at the point the image of the target of `f` has a boundary theory whose value at the
half-interval is equivalent to the image of `f`; there is such a theory. -/
theorem exists_boundaryTheory_of_arrow (hA : IsSymmetricMonoidalComplete A) (ι : D ⟶ A)
    (hD : IsSymmetricMonoidalComplete D) (hd : HasDuals D) (e : (D.obj (0 : ℕ)).Obj)
    (f : ((D.obj (1 : ℕ)).obj (op (arrowIndex 2))) _⦋0⦌)
    (hf : SSet.π₀.mk ((sourceMap (D.obj (1 : ℕ))).app (op ⦋0⦌) f) =
      SSet.π₀.mk (gammaBase D e (1 : ℕ))) :
    (∃ Z : (symmMonoidalFun (PBordFrGamma 3 3) A).Obj,
      IsEquivalentObj (A.obj (1 : ℕ)) ((PBordFrGamma.evalPoint 3 A).app (op ⦋0⦌) Z)
        (objMap (ι.app (1 : ℕ))
          (((D.obj (1 : ℕ)).map (HalfInterval.targetHom 2).op).app (op ⦋0⦌) f))) ∧
    ∀ Z : (symmMonoidalFun (PBordFrGamma 3 3) A).Obj,
      IsEquivalentObj (A.obj (1 : ℕ)) ((PBordFrGamma.evalPoint 3 A).app (op ⦋0⦌) Z)
        (objMap (ι.app (1 : ℕ))
          (((D.obj (1 : ℕ)).map (HalfInterval.targetHom 2).op).app (op ⦋0⦌) f)) →
      ∃ Zb : (symmMonoidalFun (freeBoundaryBord 2) A).Obj,
        IsFramedBoundaryTheory Zb Z ∧
          IsEquivalentObj ((NUpleSimplicialSpace.curry (A.obj (1 : ℕ))).obj (op ⦋1⦌))
            ((symmMonoidalFun.evalAt A (op (arrowIndex 2)) (halfInterval 2)).app (op ⦋0⦌) Zb)
            (((ι.app (1 : ℕ)).app (op (arrowIndex 2))).app (op ⦋0⦌) f) := by
  obtain ⟨a, rfl⟩ := exists_vertex_unitSourceArrows hD e f hf
  refine ⟨?_, fun Z hZ => ?_⟩
  · obtain ⟨Z, -, hp, -, -⟩ := exists_framedTheory_boundaryTheory_map hA ι hD hd a
    exact ⟨Z, hp⟩
  · obtain ⟨Zb, hb, hv⟩ := exists_isFramedBoundaryTheory_map hA ι hD hd a Z hZ
    exact ⟨Zb, hb, isEquivalentObj_arrows_of_π₀_mk_eq hA hv⟩

end HigherFusion
