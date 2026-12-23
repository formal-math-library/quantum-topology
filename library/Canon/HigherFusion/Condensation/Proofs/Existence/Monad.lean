import Canon.HigherFusion.Condensation.Completeness
import Canon.Lemmas.HigherCat.CoherentNat
import Canon.Lemmas.HigherCat.KanEdge
import Canon.HigherFusion.Condensation.Proofs.ShapePoints.Strict

/-!
# Functors out of the walking condensation monad

The walking condensation monad has a single object up to paths, so a functor out of it has a
single value on objects up to paths.  Splitting depends only on the path component of a monad
and is preserved by postcomposition with functors.

## Main results

* `HigherFusion.Condensation.π₀_mk_obj_eq`: any two objects of the walking monad are joined.
* `HigherFusion.Condensation.SplitsIn.congr`, `SplitsIn.postcomp`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

variable {n : ℕ} {R : NUpleSimplicialSpace.{u} n} {i : condensationPresentation.{u} n ⟶ R}

/-- Every object of the walking monad lies in the path component of the object `X` of the walking
condensation. -/
theorem π₀_mk_objMap_walkingCondensationMonadι (m : (modelMonad i).Obj) :
    SSet.π₀.mk (objMap (modelMonadι i) m) =
      SSet.π₀.mk (objMap i (condensationPresentationX n)) := by
  have h := m.2 (𝟙 _)
  change (R.map (𝟙 _)).app (op ⦋0⦌) m.1 ∈ _ at h
  rw [CategoryTheory.Functor.map_id] at h
  exact (mem_componentsSubcomplex_zero (S := monadComponent i)).1 h

/-- Any two objects of the walking monad lie in one path component. -/
theorem π₀_mk_obj_eq (hi : IsFreeOn i) (m m' : (modelMonad i).Obj) :
    SSet.π₀.mk m = SSet.π₀.mk m' := by
  have : SSet.KanComplex (R.obj (op (zeroIndex n))) := hi.1.2.1 _
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq (K := R.obj (op (zeroIndex n)))
    ((π₀_mk_objMap_walkingCondensationMonadι m).trans
      (π₀_mk_objMap_walkingCondensationMonadι m').symm)
  have hv : ∀ v : zeroIndex n ⟶ zeroIndex n, v = 𝟙 _ := fun v => hom_zeroIndex_ext _ _
  have he : e.edge ∈ (fullSubLevel R (monadComponent i) (zeroIndex n)).obj (op ⦋1⦌) := fun v => by
    rw [hv v]
    change (R.map (𝟙 _)).app _ e.edge ∈ _
    rw [CategoryTheory.Functor.map_id]
    refine mem_componentsSubcomplex_of_vertex (L := ⦋1⦌) 0 ?_
    rw [vertex, ← SimplexCategory.δ_one_eq_const]
    change SSet.π₀.mk ((R.obj (op (zeroIndex n))).map (SimplexCategory.δ (1 : Fin 2)).op e.edge) ∈ _
    rw [show (R.obj (op (zeroIndex n))).map
      (SimplexCategory.δ (1 : Fin 2)).op e.edge = _ from e.src_eq]
    exact π₀_mk_objMap_walkingCondensationMonadι m
  exact SSet.π₀.sound (SSet.Edge.mk (X := (modelMonad i).obj (op (zeroIndex n)))
    (⟨e.edge, he⟩) (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq))

variable {C D : NUpleSimplicialSpace.{u} n}

/-- Splitting depends only on the path component of a monad. -/
theorem SplitsIn.congr {φ φ' : (coherentNat (modelMonad i) C) _⦋0⦌}
    (h : SSet.π₀.mk φ = SSet.π₀.mk φ') : SplitsIn i φ → SplitsIn i φ' :=
  fun ⟨ψ, hψ⟩ => ⟨ψ, hψ.trans h⟩

/-- A functor carries split monads to split monads. -/
theorem SplitsIn.postcomp (f : C ⟶ D) {φ : (coherentNat (modelMonad i) C) _⦋0⦌} :
    SplitsIn i φ → SplitsIn i ((coherentNat.postcomp _ f).app (op ⦋0⦌) φ) := by
  rintro ⟨ψ, hψ⟩
  refine ⟨(coherentNat.postcomp R f).app (op ⦋0⦌) ψ, ?_⟩
  have e := congrArg (fun t => t.app (op ⦋0⦌) ψ)
    (coherentNat.precomp_postcomp (modelMonadι i) f)
  exact (congrArg SSet.π₀.mk e).trans ((SSet.mapπ₀_mk _ _).symm.trans
    ((congrArg (SSet.mapπ₀ (coherentNat.postcomp _ f)) hψ).trans (SSet.mapπ₀_mk _ _)))

/-- The values at one object of functors in one path component are joined. -/
theorem π₀_mk_evalAt_congr {M : NUpleSimplicialSpace.{u} n} (m : M.Obj)
    {φ φ' : (coherentNat M C) _⦋0⦌} (h : SSet.π₀.mk φ = SSet.π₀.mk φ') :
    SSet.π₀.mk ((coherentNat.evalAt (op (zeroIndex n)) m).app (op ⦋0⦌) φ) =
      SSet.π₀.mk ((coherentNat.evalAt (op (zeroIndex n)) m).app (op ⦋0⦌) φ') :=
  (SSet.mapπ₀_mk _ _).symm.trans ((congrArg _ h).trans (SSet.mapπ₀_mk _ _))

/-- A postcomposed functor takes at an object the image of the value. -/
theorem evalAt_postcomp {M : NUpleSimplicialSpace.{u} n} (f : C ⟶ D) (m : M.Obj)
    (φ : (coherentNat M C) _⦋0⦌) :
    (coherentNat.evalAt (op (zeroIndex n)) m).app (op ⦋0⦌)
        ((coherentNat.postcomp M f).app (op ⦋0⦌) φ) =
      objMap f ((coherentNat.evalAt (op (zeroIndex n)) m).app (op ⦋0⦌) φ) :=
  congrArg (fun t => t.app (op ⦋0⦌) φ) (coherentNat.postcomp_evalAt f (op (zeroIndex n)) m)

/-- The objects in one path component have images in one path component under a functor's
values. -/
theorem π₀_mk_evalAt_eq_of_π₀_mk_eq {M : NUpleSimplicialSpace.{u} n} {m m' : M.Obj}
    (h : SSet.π₀.mk m = SSet.π₀.mk m')
    (φ : (coherentNat M C) _⦋0⦌) :
    SSet.π₀.mk ((coherentNat.evalAt (op (zeroIndex n)) m).app (op ⦋0⦌) φ) =
      SSet.π₀.mk ((coherentNat.evalAt (op (zeroIndex n)) m').app (op ⦋0⦌) φ) := by
  rw [π₀_mk_evalAt_eq_iff]
  refine Eq.trans ?_ ((π₀_mk_evalAt_eq_iff φ _ m' _).1 rfl)
  rw [← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk, h]

end HigherFusion.Condensation
