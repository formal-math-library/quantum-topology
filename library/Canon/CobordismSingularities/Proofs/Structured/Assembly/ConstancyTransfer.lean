import Canon.CobordismSingularities.Proofs.Assembly.Constancy.Criterion

/-!
# Essential constancy along a map that reaches every object

When a map `A' ⟶ A` reaches every object of `A` up to paths and the objects of `A'` come from
framed objects, then so do those of `A`: the symmetric monoidal functors out of a globular `A`
form an `∞`-groupoid.

## Main results

* `CobordismSingularities.Structured.isEssentiallyConstant_of_framedObjects_of_reached`
-/

open CategoryTheory Simplicial Opposite HigherBord
open CobordismProgram.Powers (pointedForm objectsAt)

noncomputable section

namespace CobordismSingularities.Structured

variable {N : ℕ} {A' A : HigherCat.SegalGamma ⥤ HigherCat.NUpleSimplicialSpace.{0} (N + 1)}

/-- A natural map commutes with the action of pointed maps on objects. -/
theorem pointedForm_map_app (R : A' ⟶ A) {m m' : ℕ}
    (u : Canon.SegalGamma.mk m ⟶ Canon.SegalGamma.mk m')
    (y : ((pointedForm A').obj (objectsAt (N + 1) m)) _⦋0⦌) :
    ((pointedForm A).map ((u, 𝟙 _) : objectsAt (N + 1) m ⟶ objectsAt (N + 1) m')).app (op ⦋0⦌)
        (((R.app (m : ℕ)).app (op (HigherCat.zeroIndex (N + 1)))).app (op ⦋0⦌) y) =
      ((R.app (m' : ℕ)).app (op (HigherCat.zeroIndex (N + 1)))).app (op ⦋0⦌)
        (((pointedForm A').map
          ((u, 𝟙 _) : objectsAt (N + 1) m ⟶ objectsAt (N + 1) m')).app (op ⦋0⦌) y) := by
  show ((A.map (HigherCat.Bridge.fromCanonGamma.map u)).app _ ≫
      (A.obj _).map (𝟙 (op (HigherCat.zeroIndex (N + 1))))).app (op ⦋0⦌) _ =
    ((R.app _).app _).app _ (((A'.map (HigherCat.Bridge.fromCanonGamma.map u)).app _ ≫
      (A'.obj _).map (𝟙 (op (HigherCat.zeroIndex (N + 1))))).app (op ⦋0⦌) y)
  rw [CategoryTheory.Functor.map_id, Category.comp_id, CategoryTheory.Functor.map_id,
    Category.comp_id]
  exact (congrArg (fun T => (T.app (op (HigherCat.zeroIndex (N + 1)))).app (op ⦋0⦌) y)
    (R.naturality (HigherCat.Bridge.fromCanonGamma.map u)) :).symm

/-- **Essential constancy along a map reaching every object.** -/
theorem isEssentiallyConstant_of_framedObjects_of_reached
    (hglob : ∀ (m : HigherCat.SegalGamma) (i : Fin (N + 1)) (k : Fin (N + 1) → SimplexCategory),
      HigherCat.IsEssentiallyConstant ((HigherCat.freezeFunctor i k).op ⋙ A.obj m))
    (R : A' ⟶ A)
    (hR : ∀ x : (A.obj (1 : ℕ)).Obj, ∃ x' : (A'.obj (1 : ℕ)).Obj, SSet.π₀.mk x =
      SSet.π₀.mk (((R.app (1 : ℕ)).app (op (HigherCat.zeroIndex (N + 1)))).app (op ⦋0⦌) x'))
    {L : Type*} (ι : L → (PBordFrGamma (N + 1) (N + 1) ⟶ A'))
    (hobj : ∀ x : (A'.obj (1 : ℕ)).Obj,
      ∃ (m : ℕ) (u : Canon.SegalGamma.mk m ⟶ Canon.SegalGamma.mk 1)
      (y : ((pointedForm A').obj (objectsAt (N + 1) m)) _⦋0⦌),
      SSet.π₀.mk x = SSet.π₀.mk (((pointedForm A').map
        ((u, 𝟙 _) : objectsAt (N + 1) m ⟶ objectsAt (N + 1) 1)).app (op ⦋0⦌) y) ∧
      ∀ β, ∃ (x' : L) (q : HigherCat.NUpleSimplicialSpace.Obj
          ((PBordFrGamma (N + 1) (N + 1)).obj (1 : ℕ))),
        SSet.π₀.mk (((pointedForm A').map ((Canon.SegalGamma.proj m β, 𝟙 _) :
          objectsAt (N + 1) m ⟶ objectsAt (N + 1) 1)).app (op ⦋0⦌) y) = SSet.π₀.mk
          ((((ι x').app (1 : ℕ)).app (op (HigherCat.zeroIndex (N + 1)))).app (op ⦋0⦌) q))
    (C : HigherCat.SegalGamma ⥤ HigherCat.NUpleSimplicialSpace.{0} (N + 1))
    (hC : HigherCat.IsSymmetricMonoidalComplete C) :
    HigherCat.IsEssentiallyConstant (HigherCat.symmMonoidalFun A C) := by
  refine Constancy.isEssentiallyConstant_of_framedObjects hglob (fun x' => ι x' ≫ R) (fun x => ?_)
    C hC
  obtain ⟨x', hx'⟩ := hR x
  obtain ⟨m, u, y, e, hy⟩ := hobj x'
  let Rm := (R.app (m : ℕ)).app (op (HigherCat.zeroIndex (N + 1)))
  let R1 := (R.app (1 : ℕ)).app (op (HigherCat.zeroIndex (N + 1)))
  refine ⟨m, u, Rm.app (op ⦋0⦌) y, ?_, fun β => ?_⟩
  · rw [pointedForm_map_app R u y, hx']
    exact congrArg (SSet.mapπ₀ R1) e
  · obtain ⟨z, q, hq⟩ := hy β
    refine ⟨z, q, ?_⟩
    rw [pointedForm_map_app R (Canon.SegalGamma.proj m β) y]
    exact congrArg (SSet.mapπ₀ R1) hq

end CobordismSingularities.Structured
