import Canon.Bordism.Higher.Completion.Proofs
import Canon.CobordismGeneral.ClassifyingSpace.Proofs.DiagonalEquivalence
import Canon.Lemmas.Bordism.Higher.StrGammaEmpty
import Canon.Lemmas.HigherCat.PiAnodyne
import Canon.Lemmas.HigherCat.PiComponents

/-!
# The classifying diagonals of tuples of bordisms form a special Γ-object

The Segal maps of the tuples of framed bordisms are weak equivalences at every level, hence on
classifying diagonals, and taking the diagonal commutes with products.

## Main results

* `CobordismGeneral.isWeakEquivalence_pi_lift_bordismDiagonal`
* `CobordismGeneral.bijective_mapπ₀_bordismDiagonal`
-/

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherBord

namespace CobordismGeneral

/-- The classifying diagonal commutes with finite products. -/
theorem preservesLimitsOfShape_classifyingDiagonalFunctor (n m : ℕ) :
    PreservesLimitsOfShape (Discrete (Fin m)) (classifyingDiagonalFunctor.{u} n) :=
  preservesLimitsOfShape_of_evaluation _ _ fun l =>
    preservesLimitsOfShape_of_natIso
      (NatIso.ofComponents (fun _ => Iso.refl _) :
        (evaluation (Fin n → SimplexCategory)ᵒᵖ SSet.{u}).obj (op fun _ => l.unop) ⋙
            (evaluation SimplexCategoryᵒᵖ (Type u)).obj l ≅
          classifyingDiagonalFunctor.{u} n ⋙ (evaluation SimplexCategoryᵒᵖ (Type u)).obj l)

/-- The Segal maps of the tuples of framed bordisms are weak equivalences at every level. -/
theorem isWeakEquivalence_pi_lift_pBordFrGamma (n m : ℕ) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (Pi.lift fun β : Fin m =>
      ((PBordFrGamma n n).map (SegalGamma.segalMorphism m β)).app K) := by
  obtain ⟨R, η, hR, hη⟩ := exists_functor_anodyneExtensions_kanComplex.{0}
  let P := PBordFrGamma n n ⋙ (Functor.whiskeringRight _ _ _).obj R
  let j : PBordFrGamma n n ⟶ P :=
    { app := fun a => Functor.whiskerLeft ((PBordFrGamma n n).obj a) η
      naturality := fun a b g => by ext K : 2; exact η.naturality _ }
  have hj : ∀ a K, IsWeakEquivalence ((j.app a).app K) := fun a K =>
    IsWeakEquivalence.of_anodyneExtensions (hη _)
  have hP : IsSymmetricMonoidal P :=
    (isSymmetricMonoidal_of_isCompletion_pBordGamma_proved n).2.2.2.1 P j hj fun _ _ => hR _
  refine IsWeakEquivalence.of_comp_right (g := Limits.Pi.map fun _ : Fin m => (j.app (1 : ℕ)).app K)
    (@isWeakEquivalence_pi_map_of_kanComplex_target _ _ _ (fun _ => hR _) _ fun _ => hj _ _) ?_
  have e : (Pi.lift fun β : Fin m =>
      ((PBordFrGamma n n).map (SegalGamma.segalMorphism m β)).app K) ≫
        Limits.Pi.map (fun _ : Fin m => (j.app (1 : ℕ)).app K) =
      (j.app m).app K ≫ Pi.lift fun β : Fin m =>
        (P.map (SegalGamma.segalMorphism m β)).app K := by
    refine Limits.Pi.hom_ext _ _ fun β => ?_
    rw [Category.assoc, Category.assoc, Limits.Pi.map_π, Pi.lift_π_assoc, Pi.lift_π]
    exact congrArg (fun φ => NatTrans.app φ K) (j.naturality (SegalGamma.segalMorphism m β))
  rw [e]
  exact (hj _ _).comp (hP.2 m K)

/-- The classifying diagonals of tuples of bordisms form a special Γ-object: their Segal maps
are weak equivalences. -/
theorem isWeakEquivalence_pi_lift_bordismDiagonal (n m : ℕ) :
    IsWeakEquivalence
      (Pi.lift fun β : Fin m => (bordismDiagonal n).map (SegalGamma.segalMorphism m β)) := by
  have := preservesLimitsOfShape_classifyingDiagonalFunctor.{0} n m
  let A := PBordFrGamma n n
  let s : A.obj m ⟶ ∏ᶜ fun _ : Fin m => A.obj (1 : ℕ) :=
    Pi.lift fun β => A.map (SegalGamma.segalMorphism m β)
  have hs : ∀ K, IsWeakEquivalence (s.app K) := fun K => by
    refine IsWeakEquivalence.of_comp_right
      (g := piComparison ((evaluation _ _).obj K) fun _ : Fin m => A.obj (1 : ℕ))
      (isWeakEquivalence_of_isIso _) ?_
    have e : s.app K ≫ piComparison ((evaluation _ _).obj K) (fun _ : Fin m => A.obj (1 : ℕ)) =
        Pi.lift fun β : Fin m => (A.map (SegalGamma.segalMorphism m β)).app K :=
      map_lift_piComparison ((evaluation _ _).obj K) (fun _ : Fin m => A.obj (1 : ℕ)) _
        fun β => A.map (SegalGamma.segalMorphism m β)
    rw [e]
    exact isWeakEquivalence_pi_lift_pBordFrGamma n m K
  have e : (classifyingDiagonalFunctor n).map s ≫
      piComparison (classifyingDiagonalFunctor n) (fun _ : Fin m => A.obj (1 : ℕ)) =
      Pi.lift fun β : Fin m => (bordismDiagonal n).map (SegalGamma.segalMorphism m β) :=
    map_lift_piComparison (classifyingDiagonalFunctor n) (fun _ : Fin m => A.obj (1 : ℕ)) _
      fun β => A.map (SegalGamma.segalMorphism m β)
  have : IsIso (piComparison (classifyingDiagonalFunctor n) fun _ : Fin m => A.obj (1 : ℕ)) :=
    (PreservesProduct.iso (classifyingDiagonalFunctor n)
      fun _ : Fin m => A.obj (1 : ℕ)).isIso_hom
  rw [← e]
  exact (isWeakEquivalence_classifyingDiagonalFunctor_map s hs).comp
    (@isWeakEquivalence_of_isIso _ _ _ this)

/-- The components of the classifying diagonal of tuples are the tuples of components. -/
theorem bijective_mapπ₀_bordismDiagonal (n m : ℕ) :
    Function.Bijective fun (x : SSet.π₀ ((bordismDiagonal n).obj m)) (β : Fin m) =>
      SSet.mapπ₀ ((bordismDiagonal n).map (SegalGamma.segalMorphism m β)) x := by
  let F := fun _ : Fin m => (bordismDiagonal n).obj (1 : ℕ)
  let s : (bordismDiagonal n).obj m ⟶ ∏ᶜ F :=
    Pi.lift fun β => (bordismDiagonal n).map (SegalGamma.segalMorphism m β)
  have h : Function.Bijective (SSet.mapπ₀ s) :=
    IsWeakEquivalence.bijective_mapπ₀ (isWeakEquivalence_pi_lift_bordismDiagonal n m)
  have e : ∀ β x, SSet.mapπ₀ ((bordismDiagonal n).map (SegalGamma.segalMorphism m β)) x =
      SSet.mapπ₀ (Pi.π F β) (SSet.mapπ₀ s x) := fun β x => by
    rw [← SSet.mapπ₀_comp_apply, Pi.lift_π]
  have hπ : Function.Bijective fun (p : SSet.π₀ (∏ᶜ F)) (β : Fin m) => SSet.mapπ₀ (Pi.π F β) p := by
    refine ⟨fun p q hpq => ?_, fun c => ?_⟩
    · obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective p
      obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective q
      exact π₀_mk_eq_of_forall_pi_π fun β => congrFun hpq β
    · choose x hx using fun β => SSet.π₀.mk_surjective (c β)
      refine ⟨SSet.π₀.mk (SSet.yonedaEquiv
        (Pi.lift fun β => (SSet.yonedaEquiv (X := F β)).symm (x β))), funext fun β => ?_⟩
      show SSet.mapπ₀ (Pi.π F β) _ = c β
      rw [SSet.mapπ₀_mk, ← hx β, ← SSet.yonedaEquiv_comp, Pi.lift_π, Equiv.apply_symm_apply]
  exact (funext fun x => funext fun β => (e β x).symm :
    (fun p β => SSet.mapπ₀ (Pi.π F β) p) ∘ SSet.mapπ₀ s = _) ▸ hπ.comp h

end CobordismGeneral
