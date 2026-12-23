import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.EdgePath
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.PathArrows
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.StepArrows

/-!
# Paths at the lowest level of a space of arrows

A path in the lowest level gives an isomorphism in the homotopy category. It depends only on the
component of the path, every isomorphism of a complete space is one, and a path of arrows gives a
commuting square with the paths of its ends.

## Main results

* `HigherFusion.homOfPath_eq_of_π₀_mk_eq`, `exists_homOfPath_eq`
* `HigherFusion.homOfEdge_comp_homOfPath_eq`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart FusionFieldTheory

noncomputable section

namespace HigherFusion

variable {n : ℕ} {V : NUpleSimplicialSpace.{0} (n + 1)} {p q p' q' : V.Obj}

/-- **Paths in one component give one morphism.** -/
theorem homOfPath_eq_of_π₀_mk_eq {Q R : Δ[1] ⟶ V.zeroSlice _⦋0⦌}
    {h₀ : intervalVertex 0 ≫ Q = SSet.const (V.objZero p)}
    {h₁ : intervalVertex 1 ≫ Q = SSet.const (V.objZero q)}
    {g₀ : intervalVertex 0 ≫ R = SSet.const (V.objZero p)}
    {g₁ : intervalVertex 1 ≫ R = SSet.const (V.objZero q)}
    (h : SSet.π₀.mk (pathVertex Q h₀ h₁) = SSet.π₀.mk (pathVertex R g₀ g₁)) :
    hoCat.homOfPath Q h₀ h₁ = hoCat.homOfPath R g₀ g₁ := by
  refine hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq ?_)
  have e := (SSet.mapπ₀_mk (Core.pathToInvArrow V.zeroSlice (V.objZero p) (V.objZero q))
    (pathVertex Q h₀ h₁)).symm.trans ((congrArg _ h).trans (SSet.mapπ₀_mk _ (pathVertex R g₀ g₁)))
  have this := (SSet.mapπ₀_mk (Core.invMapInclusion V.zeroSlice (V.objZero p) (V.objZero q))
    _).symm.trans ((congrArg _ e).trans (SSet.mapπ₀_mk _ _))
  rw [pathToInvArrow_pathVertex, pathToInvArrow_pathVertex] at this
  exact this

/-- **Every isomorphism of a complete space is the morphism of a path.** -/
theorem exists_homOfPath_eq (hV : IsCompleteNFoldSegal V) (u : hoCat.mk p ⟶ hoCat.mk q)
    [IsIso u] : ∃ (Q : Δ[1] ⟶ V.zeroSlice _⦋0⦌)
      (h₀ : intervalVertex 0 ≫ Q = SSet.const (V.objZero p))
      (h₁ : intervalVertex 1 ≫ Q = SSet.const (V.objZero q)), hoCat.homOfPath Q h₀ h₁ = u := by
  have hZ := isCompleteSegalSpace_zeroSlice hV
  obtain ⟨a, rfl⟩ := hoCat.exists_homMk_eq hZ.1 u
  obtain ⟨v, hv⟩ := exists_invMapInclusion_eq_of_isIso hV a inferInstance
  obtain ⟨c, hc⟩ := (Core.isWeakEquivalence_pathToInvArrow V.zeroSlice (V.objZero p) (V.objZero q)
    hZ).bijective_mapπ₀.2 (SSet.π₀.mk v)
  obtain ⟨w, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨Q, h₀, h₁, rfl⟩ := exists_pathVertex_eq w
  refine ⟨Q, h₀, h₁, hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq ?_)⟩
  have e := (SSet.mapπ₀_mk (Core.pathToInvArrow V.zeroSlice (V.objZero p) (V.objZero q))
    (pathVertex Q h₀ h₁)).symm.trans hc
  have this := (SSet.mapπ₀_mk (Core.invMapInclusion V.zeroSlice (V.objZero p) (V.objZero q))
    _).symm.trans ((congrArg _ e).trans (SSet.mapπ₀_mk _ v))
  rw [pathToInvArrow_pathVertex, hv] at this
  exact this

/-- The lowest level is the space of objects. -/
theorem map_fromZero_toZero (V : NUpleSimplicialSpace.{0} (n + 1)) :
    V.map (fromZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op ≫
      V.map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op = 𝟙 _ := by
  rw [← V.map_comp, ← op_comp, toZero_fromZero _ (Fin.cases rfl fun _ => rfl), op_id, V.map_id]

/-- The vertex of an object in the lowest level restricts to the object. -/
theorem map_fromZero_objZero (x : V.Obj) :
    (V.map (fromZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op).app (op ⦋0⦌) (V.objZero x) =
      x := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (V.map_comp _ _) (op ⦋0⦌)) x).symm.trans ?_
  rw [← op_comp, show fromZero ((consFunctor n).obj (⦋0⦌, zeroIndex n)) ≫
    toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n)) = 𝟙 _ from hom_zeroIndex_ext _ _, op_id,
    CategoryTheory.Functor.map_id]
  rfl

/-- **A path of arrows gives a commuting square.** -/
theorem homOfEdge_comp_homOfPath_eq {e e' : (V.zeroSlice _⦋1⦌) _⦋0⦌}
    (γ : Δ[1] ⟶ V.zeroSlice _⦋1⦌) (hγ₀ : intervalVertex 0 ≫ γ = SSet.const e)
    (hγ₁ : intervalVertex 1 ≫ γ = SSet.const e') (Q R : Δ[1] ⟶ V.zeroSlice _⦋0⦌)
    (hQ : γ ≫ V.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op = Q)
    (hR : γ ≫ V.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op = R)
    (hQ₀ : intervalVertex 0 ≫ Q = SSet.const (V.objZero p))
    (hQ₁ : intervalVertex 1 ≫ Q = SSet.const (V.objZero p'))
    (hR₀ : intervalVertex 0 ≫ R = SSet.const (V.objZero q))
    (hR₁ : intervalVertex 1 ≫ R = SSet.const (V.objZero q'))
    (hs : edgeSource V.zeroSlice e = V.objZero p) (ht : edgeTarget V.zeroSlice e = V.objZero q)
    (hs' : edgeSource V.zeroSlice e' = V.objZero p')
    (ht' : edgeTarget V.zeroSlice e' = V.objZero q') :
    hoCat.homOfEdge e hs ht ≫ hoCat.homOfPath R hR₀ hR₁ =
      hoCat.homOfPath Q hQ₀ hQ₁ ≫ hoCat.homOfEdge e' hs' ht' := by
  let f := V.map (fromZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op
  let t := V.map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op
  have hft : ∀ S : Δ[1] ⟶ V.zeroSlice _⦋0⦌, (S ≫ f) ≫ t = S := fun S =>
    (Category.assoc _ _ _).trans ((congrArg (S ≫ ·) (map_fromZero_toZero V)).trans
      (Category.comp_id S))
  have ends : ∀ {S : Δ[1] ⟶ V.zeroSlice _⦋0⦌} {i : Fin 2} {x : V.Obj},
      intervalVertex i ≫ S = SSet.const (V.objZero x) →
        intervalVertex i ≫ S ≫ f = SSet.const x := fun {S i x} h =>
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) h).trans
      ((SSet.const_comp _ _).trans (congrArg SSet.const (map_fromZero_objZero x))))
  have k := FusionFieldTheory.homOfEdge_comp_pathHom γ hγ₀ hγ₁ (Q ≫ f) (R ≫ f) (ends hQ₀)
    (ends hQ₁) (ends hR₀) (ends hR₁) (hQ.trans (hft Q).symm) (hR.trans (hft R).symm) hs ht hs' ht'
  have key : ∀ {x y : V.Obj} (S : Δ[1] ⟶ V.zeroSlice _⦋0⦌) (g₀ g₁) (k₀ k₁),
      FusionFieldTheory.pathHom (a := x) (b := y) (S ≫ f) g₀ g₁ = hoCat.homOfPath S k₀ k₁ :=
    fun {x y} S g₀ g₁ k₀ k₁ => by
      have e : ∀ A (_ : A = S) a₀ a₁, hoCat.homOfPath (x := x) (y := y) A a₀ a₁ =
          hoCat.homOfPath S k₀ k₁ := by
        rintro A rfl a₀ a₁
        rfl
      exact e ((S ≫ f) ≫ t) (hft S)
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ t) g₀).trans (SSet.const_comp _ _)))
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ t) g₁).trans (SSet.const_comp _ _)))
  rw [key R _ _ hR₀ hR₁, key Q _ _ hQ₀ hQ₁] at k
  exact k

end HigherFusion
