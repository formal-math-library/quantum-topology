import Canon.CobordismGeneral.ClassifyingSpace.Proofs.Components
import Canon.CobordismGeneral.ClassifyingSpace.Proofs.Insertion
import Canon.CobordismGeneral.ClassifyingSpace.Proofs.SignTheory
import Canon.CobordismGeneral.ClassifyingSpace.Proofs.Special
import Canon.Lemmas.HigherCat.Strictification

/-!
# A loop of bordisms with a nonzero sign

A field theory with values in the sign Picard groupoid gives a strict map of classifying diagonals.
Under it the exchange of two points, moved to the component of the empty manifold, has a nonzero
sign.

## Main results

* `CobordismGeneral.exists_edge_loop_sign`: that loop of the edge groupoid.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord HigherCat.NUpleSimplicialSpace

noncomputable section

namespace CobordismGeneral

/-- The diagonal of a constant target is the target. -/
def constTargetDiagonal (n : ℕ) (T : SegalGamma ⥤ SSet.{0}) :
    T ≅ constTarget n T ⋙ classifyingDiagonalFunctor n :=
  NatIso.ofComponents fun _ => NatIso.ofComponents fun _ => Iso.refl _

/-- A strict map of diagonals sends the point to the component of the letter in a `Γ`-object
weakly equivalent to the sign groupoid. -/
theorem exists_map_point_sign (n : ℕ) :
    ∃ (G : SegalGamma ⥤ SSet.{0}) (β : bordismDiagonal n ⟶ G) (w : signNerveGamma ⟶ G),
      (∀ m : ℕ, IsWeakEquivalence (w.app m)) ∧
        SSet.π₀.mk ((β.app (1 : ℕ)).app (op ⦋0⦌) (PBordFrGamma.point n)) =
          SSet.π₀.mk ((w.app (1 : ℕ)).app (op ⦋0⦌) (signVertex (⟨[0]⟩ : SignWord 1))) := by
  obtain ⟨Z, hZ⟩ := exists_theory_signNerveGamma n
  let ρ := symmMonoidalFun.resolutionUnit (constTarget n signNerveGamma)
  refine ⟨_, Functor.whiskerRight (symmMonoidalFun.strictify Z) (classifyingDiagonalFunctor n),
    (constTargetDiagonal n signNerveGamma).hom ≫
      Functor.whiskerRight ρ (classifyingDiagonalFunctor n),
    fun m => (isWeakEquivalence_of_isIso ((constTargetDiagonal n signNerveGamma).hom.app m)).comp
      (isWeakEquivalence_classifyingDiagonalFunctor_map (ρ.app m)
        (symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app _ m)), ?_⟩
  have hs := symmMonoidalFun.π₀_mk_strictify Z (1 : ℕ) (op (zeroIndex n)) (PBordFrGamma.point n)
  rw [← symmMonoidalFun.evalObj_eq] at hs
  have hρ := ((SSet.mapπ₀_mk ((ρ.app (1 : ℕ)).app (op (zeroIndex n))) _).symm.trans
    (congrArg (SSet.mapπ₀ ((ρ.app (1 : ℕ)).app (op (zeroIndex n)))) hZ)).trans (SSet.mapπ₀_mk _ _)
  exact π₀_mk_diagonal_eq (hs.trans hρ)

/-- The monoid law on components: a triple folds to the sum. -/
theorem components_foldAll {S : SegalGamma ⥤ Type}
    (h : ∀ m, Function.Bijective (GammaSetMonoid.components S m)) (x : S.obj (3 : ℕ)) :
    letI := GammaSetMonoid.addCommMonoid h
    S.map foldAll x = GammaSetMonoid.components S 3 x 0 + GammaSetMonoid.components S 3 x 1 +
      GammaSetMonoid.components S 3 x 2 := by
  let _ := GammaSetMonoid.addCommMonoid h
  have e := congrFun (GammaSetMonoid.components_map h foldAll x) 0
  rw [GammaSetMonoid.components, segalMorphism_one, CategoryTheory.Functor.map_id] at e
  refine (Eq.trans ?_ e).trans ?_
  · rfl
  · simp [gammaPush, foldAll, Fin.sum_univ_three]

/-- Some triple has two entries in the component of the point and folds into the component of
the empty manifold. -/
theorem exists_triple (n : ℕ) (hn : 1 ≤ n) :
    ∃ u : ((bordismDiagonal n).obj (3 : ℕ)) _⦋0⦌,
      (∀ i : Fin 3, i ≠ 2 → SSet.π₀.mk
          (((bordismDiagonal n).map (SegalGamma.segalMorphism 3 i)).app (op ⦋0⦌) u) =
        SSet.π₀.mk (X := (bordismDiagonal n).obj (1 : ℕ)) (PBordFrGamma.point n)) ∧
      SSet.π₀.mk (((bordismDiagonal n).map foldAll).app (op ⦋0⦌) u) =
        SSet.π₀.mk (X := (bordismDiagonal n).obj (1 : ℕ)) (emptyFramedObject n) := by
  have h : ∀ m, Function.Bijective
      (GammaSetMonoid.components (componentSet (PBordFrGamma n n)) m) := fun m =>
    bijective_mapπ₀_bordismDiagonal n m
  let _ := GammaSetMonoid.addCommMonoid h
  obtain ⟨e, -⟩ := exists_componentSet_addEquiv_int h hn
  let p : (componentSet (PBordFrGamma n n)).obj (1 : ℕ) :=
    objectClass ((PBordFrGamma n n).obj (1 : ℕ)) (PBordFrGamma.point n)
  obtain ⟨q, hq⟩ := (h 3).2 ![p, p, e.symm (-(e p + e p))]
  obtain ⟨u, rfl⟩ := q.mk_surjective
  refine ⟨u, fun i hi => ?_, ?_⟩
  · refine (congrFun hq i).trans ?_
    fin_cases i <;> first | rfl | exact absurd rfl hi
  · refine (components_foldAll h (SSet.π₀.mk (X := classifyingDiagonal _) u)).trans ?_
    refine (congrArg (fun c => c 0 + c 1 + c 2) hq).trans ?_
    refine Eq.trans (b := (0 : (componentSet (PBordFrGamma n n)).obj (1 : ℕ))) (e.injective ?_) ?_
    · simp only [map_add, map_zero]
      show e p + e p + e (e.symm (-(e p + e p))) = 0
      simp
    · exact (objectClass_emptyFramedObject h).symm

/-- Some loop of the edge groupoid of the bordisms, in the component of the empty manifold, has a
nonzero sign. -/
theorem exists_edge_loop_sign (n : ℕ) (hn : 1 ≤ n) :
    ∃ (v : ((bordismDiagonal n).obj (1 : ℕ)) _⦋0⦌) (g : edgeVertex v ⟶ edgeVertex v)
      (D : EdgeGroupoid ((bordismDiagonal n).obj (1 : ℕ)) ⥤ SingleObj (Multiplicative (ZMod 2))),
      SSet.π₀.mk v = SSet.π₀.mk (X := (bordismDiagonal n).obj (1 : ℕ)) (emptyFramedObject n) ∧
        loopSign D g ≠ 0 := by
  obtain ⟨G, β, w, hw, hpt⟩ := exists_map_point_sign n
  obtain ⟨u, hu, hfold⟩ := exists_triple n hn
  obtain ⟨e, he⟩ := exists_exchange (bordismDiagonal n)
    (isWeakEquivalence_pi_lift_bordismDiagonal n 3) u
    ((hu 0 (by decide)).trans (hu 1 (by decide)).symm)
  obtain ⟨D, hD⟩ := exists_loop_sign β w hw u (fun i hi => by
    exact (((SSet.mapπ₀_mk (β.app (1 : ℕ)) _).symm.trans
      (congrArg (SSet.mapπ₀ (β.app (1 : ℕ))) (hu i hi))).trans (SSet.mapπ₀_mk _ _)).trans hpt) e he
  have h : ((bordismDiagonal n).map foldAll).app (op ⦋0⦌)
      (((bordismDiagonal n).map swapFirst).app (op ⦋0⦌) u) =
        ((bordismDiagonal n).map foldAll).app (op ⦋0⦌) u :=
    congrArg (fun t => t.app (op ⦋0⦌) u) (((bordismDiagonal n).map_comp _ _).symm.trans
      (congrArg (fun t => (bordismDiagonal n).map t) swapFirst_comp_foldAll))
  refine ⟨_, eqToHom (edgeMap_obj _ u).symm ≫ (edgeMap ((bordismDiagonal n).map foldAll)).map e ≫
    eqToHom ((edgeMap_obj _ _).trans (congrArg edgeVertex h)), D, hfold, ?_⟩
  rwa [loopSign_comp, loopSign_comp, loopSign_eqToHom, loopSign_eqToHom, zero_add, add_zero]

end CobordismGeneral
