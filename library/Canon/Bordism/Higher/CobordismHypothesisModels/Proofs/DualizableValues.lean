import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.CobordismLurie.AnyUniverse
import Canon.CobordismLurie.AnyUniverse.Proofs.Assembly.FullyDualizable
import Canon.HigherCat.DualizableCore

/-!
# Fully dualizable objects along levelwise weak equivalences

The framed cobordism hypothesis makes full dualizability a homotopy invariant notion: the fully
dualizable objects are the values at the point of the field theories, and field theories and their
values are carried along levelwise weak equivalences of targets. So full dualizability is
reflected along such equivalences.

## Main results

* `CobordismGeneral.Models.mem_fullyDualizableCore_iff_of_levelwise`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat CobordismLurie

namespace CobordismGeneral.Models

variable {n : ℕ}
  (hCH : ∀ (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (hC : IsSymmetricMonoidalComplete C),
    ∃ φ : (symmMonoidalFun (liftGamma.{u} (HigherBord.PBordFrGamma n n)) C).core ⟶
        (fullyDualizableCore C hC : SSet.{u}),
      φ ≫ (fullyDualizableCore C hC).ι = liftedEvalPoint n C ∧
        IsWeakEquivalence φ)
  {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- A vertex of the space of objects lies in the space of fully dualizable objects exactly when
it is fully dualizable. -/
theorem mem_fullyDualizableCore_vertex (hA : IsSymmetricMonoidalComplete A)
    (x : (A.obj (1 : ℕ)).Obj) :
    x ∈ (fullyDualizableCore A hA).obj (op ⦋0⦌) ↔ IsFullyDualizable A x := by
  constructor
  · intro h
    have h' := h (𝟙 _)
    rwa [op_id, CategoryTheory.Functor.map_id] at h'
  · intro h v
    obtain rfl : v = 𝟙 _ := Subsingleton.elim _ _
    rwa [op_id, CategoryTheory.Functor.map_id]

/-- The fully dualizable objects form whole path components of the space of objects. -/
theorem mem_fullyDualizableCore_of_π₀_mk_eq (hA : IsSymmetricMonoidalComplete A)
    {x y : (A.obj (1 : ℕ)).Obj} (h : SSet.π₀.mk x = SSet.π₀.mk y)
    (hx : x ∈ (fullyDualizableCore A hA).obj (op ⦋0⦌)) :
    y ∈ (fullyDualizableCore A hA).obj (op ⦋0⦌) := by
  obtain ⟨D, F, d, hD, hd, he⟩ := (mem_fullyDualizableCore_vertex hA x).1 hx
  exact (mem_fullyDualizableCore_vertex hA y).2 ⟨D, F, d, hD, hd,
    (isEquivalentObj_iff_of_isCompleteNFoldSegal (hA.2 _) _ _).2
      (((isEquivalentObj_iff_of_isCompleteNFoldSegal (hA.2 _) _ _).1 he).trans h)⟩

/-- A natural map of symmetric monoidal complete `n`-fold Segal spaces keeps the fully
dualizable objects. -/
theorem app_mem_fullyDualizableCore_of_natTrans (hA : IsSymmetricMonoidalComplete A)
    (hA' : IsSymmetricMonoidalComplete A') (G : A ⟶ A') {x : (A.obj (1 : ℕ)).Obj}
    (hx : x ∈ (fullyDualizableCore A hA).obj (op ⦋0⦌)) :
    ((G.app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌) x ∈
      (fullyDualizableCore A' hA').obj (op ⦋0⦌) :=
  (mem_fullyDualizableCore_vertex hA' _).2
    (AnyUniverse.isFullyDualizable_map G ((mem_fullyDualizableCore_vertex hA x).1 hx))

include hCH

/-- The value of a field theory at the point is fully dualizable. -/
theorem mem_fullyDualizableCore_evalPoint (hA : IsSymmetricMonoidalComplete A)
    (Z : (symmMonoidalFun (liftGamma.{u} (HigherBord.PBordFrGamma n n)) A).core _⦋0⦌) :
    (liftedEvalPoint n A).app _ Z ∈
      (fullyDualizableCore A hA).obj (op ⦋0⦌) := by
  obtain ⟨φ, hφ, -⟩ := hCH A hA
  rw [← hφ]
  exact (φ.app _ Z).2

/-- Every fully dualizable object is joined to the value of a field theory at the point. -/
theorem exists_π₀_mk_evalPoint_eq (hA : IsSymmetricMonoidalComplete A)
    {x : (A.obj (1 : ℕ)).Obj} (hx : x ∈ (fullyDualizableCore A hA).obj (op ⦋0⦌)) :
    ∃ Z, SSet.π₀.mk ((liftedEvalPoint n A).app _ Z) = SSet.π₀.mk x := by
  obtain ⟨φ, hφ, hW⟩ := hCH A hA
  obtain ⟨c, hc⟩ := (IsWeakEquivalence.bijective_mapπ₀ hW).2 (SSet.π₀.mk ⟨x, hx⟩)
  obtain ⟨Z, rfl⟩ := c.mk_surjective
  exact ⟨Z, by rw [← hφ]; exact congrArg (SSet.mapπ₀ (fullyDualizableCore A hA).ι) hc⟩

/-- Full dualizability is reflected along levelwise weak equivalences of symmetric monoidal
complete `n`-fold Segal spaces. -/
theorem mem_fullyDualizableCore_iff_of_levelwise (hA : IsSymmetricMonoidalComplete A)
    (hA' : IsSymmetricMonoidalComplete A') (G : A ⟶ A')
    (hG : ∀ m K, IsWeakEquivalence ((G.app m).app K)) (x : (A.obj (1 : ℕ)).Obj) :
    ((G.app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌) x ∈
        (fullyDualizableCore A' hA').obj (op ⦋0⦌) ↔
      x ∈ (fullyDualizableCore A hA).obj (op ⦋0⦌) := by
  refine ⟨fun hx => ?_, fun hx => app_mem_fullyDualizableCore_of_natTrans hA hA' G hx⟩
  let g := (G.app (1 : ℕ)).app (op (zeroIndex n))
  let T := Functor.uncurry.obj (liftGamma.{u} (HigherBord.PBordFrGamma n n)) ⊗
    (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
      (NUpleSimplicialSpace.cell.{u} n).obj (zeroIndex n))
  let post : (symmMonoidalFun (liftGamma.{u} (HigherBord.PBordFrGamma n n)) A).core ⟶
      (symmMonoidalFun (liftGamma.{u} (HigherBord.PBordFrGamma n n)) A').core :=
    coherentNat.postcomp T (Functor.uncurry.map G)
  have hpost : IsWeakEquivalence post :=
    Bridge.isWeakEquivalence_postcomp T (β := Functor.uncurry.map G) (fun d => hG d.1 d.2)
      (fun d => (hA.2 d.1).2.1 d.2.unop) (fun d => (hA'.2 d.1).2.1 d.2.unop)
  have hnat : post ≫ liftedEvalPoint n A' =
      liftedEvalPoint n A ≫ g := by
    refine (congrArg (post ≫ ·) (symmMonoidalFun.evalObj_eq A' _)).trans (Eq.trans ?_
      (congrArg (· ≫ g) (symmMonoidalFun.evalObj_eq A _).symm))
    exact coherentNat.postcomp_evalAt (F := T) (Functor.uncurry.map G) _ _
  obtain ⟨Z', hZ'⟩ := exists_π₀_mk_evalPoint_eq hCH hA' hx
  obtain ⟨c, hc⟩ := (IsWeakEquivalence.bijective_mapπ₀ hpost).2 (SSet.π₀.mk Z')
  obtain ⟨Z, rfl⟩ := c.mk_surjective
  refine mem_fullyDualizableCore_of_π₀_mk_eq hA ?_
    (mem_fullyDualizableCore_evalPoint hCH hA Z)
  refine (IsWeakEquivalence.bijective_mapπ₀ (hG _ _)).1 ?_
  refine Eq.trans ?_ ((congrArg (SSet.mapπ₀ (liftedEvalPoint n A')) hc).trans hZ')
  exact (congrArg (fun t => SSet.π₀.mk (t.app _ Z)) hnat).symm

end CobordismGeneral.Models
