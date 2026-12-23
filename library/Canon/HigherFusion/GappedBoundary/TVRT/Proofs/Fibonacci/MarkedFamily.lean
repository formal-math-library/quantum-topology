import Canon.HigherCat.GammaComplete
import Canon.Lemmas.FurtherTheory.FusionLoops.Pinned.PairArrow
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.DwyerKan
import Canon.Lemmas.HigherCat.LoopingPath
import Canon.Lemmas.HigherCat.SegalInverse
import Canon.Lemmas.HigherCat.VertexPower
import Canon.Lemmas.FurtherProofs.RelativeLoops.Proofs.Integers

/-!
# A coherent family of powers through a given unit

## Main results

* `FurtherProofs.TVRT.exists_marked_family`: a family of powers of an object over contractible
  spaces can be moved so that its unit is a given object.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open FurtherProofs.RelativeLoops FurtherProofs.WittPowers

noncomputable section

namespace FurtherProofs.TVRT

/-- A family of powers of the object `w` over contractible spaces can be moved to the unit `e`. -/
theorem exists_marked_family {n : ℕ} {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (hD : IsSymmetricMonoidalComplete D) {θ : integerTuples ⟶ coreGamma D ⋙ SSet.π₀Functor}
    {w : (D.obj (1 : ℕ)).Obj}
    (hθ : θ.app (1 : ℕ) (fun _ => (1 : ℤ)) = (SSet.π₀.mk w : SSet.π₀ (D.obj (1 : ℕ)).core))
    {T : integerTuples.Elements ⥤ SSet.{0}} (hT : ∀ a k, Fills (T.obj a) k)
    (ψ : T ⟶ powersFamily θ) (e : (D.obj (0 : ℕ)).Obj) :
    ∃ (Q : SegalGamma ⥤ SSet.{0}) (μ : Q ⟶ integerTuples ⋙ discrete) (φ : Q ⟶ coreGamma D)
      (q : (Q.obj (0 : ℕ)) _⦋0⦌) (r : (Q.obj (1 : ℕ)) _⦋0⦌),
      (∀ m, SSet.KanComplex (Q.obj m)) ∧ (∀ m, IsWeakEquivalence (μ.app m)) ∧
        (φ.app (0 : ℕ)).app (op ⦋0⦌) q = e ∧
          IsEquivalentObj (D.obj (1 : ℕ)) w ((φ.app (1 : ℕ)).app (op ⦋0⦌) r) := by
  have kD (m) : SSet.KanComplex ((coreGamma D).obj m) := (hD.2 m).2.1 _
  have kT := kanComplex_total T hT
  let φ : total T ⟶ coreGamma D := total.desc (ψ ≫ powersFamilyι θ)
  have key (m : SegalGamma) (a : integerTuples.obj m) (y : (D.obj m).Obj)
      (h : θ.app m a = (SSet.π₀.mk y : SSet.π₀ (D.obj m).core)) :
      ∃ q : (hoPullback (φ.app m) (𝟙 ((coreGamma D).obj m))) _⦋0⦌,
        (hoPullback.snd (φ.app m) (𝟙 ((coreGamma D).obj m))).app (op ⦋0⦌) q = y := by
    obtain ⟨g, -⟩ := hT ⟨m, a⟩ 0
      (SSet.Subcomplex.homOfLE SSet.boundary_zero.le ≫ SSet.Subcomplex.isInitialBot.to _)
    let t : (T.obj ⟨m, a⟩) _⦋0⦌ := SSet.yonedaEquiv g
    obtain ⟨q, -, hq⟩ := hoPullback.exists_app_fst_eq_of_π₀_mk_eq (f := φ.app m)
      (g := 𝟙 ((coreGamma D).obj m)) (⟨a, t⟩ : ((total T).obj m) _⦋0⦌) y
      ((mem_componentsSubcomplex_zero.1 ((ψ.app ⟨m, a⟩).app (op ⦋0⦌) t).2).trans h)
    exact ⟨q, hq⟩
  obtain ⟨x, hx⟩ := SSet.π₀.mk_surjective (θ.app (0 : ℕ) (Fin.elim0 : Fin 0 → ℤ))
  obtain ⟨q, hq⟩ := key (0 : ℕ) (Fin.elim0 : Fin 0 → ℤ) e
    (hx.symm.trans (hD.1.π₀_mk_obj_zero_eq x e))
  obtain ⟨r, hr⟩ := key (1 : ℕ) (fun _ => (1 : ℤ)) w hθ
  refine ⟨hoPullbackFunctor φ (𝟙 (coreGamma D)), hoPullbackFunctor.fst _ _ ≫ total.mark T,
    FurtherTheory.FusionLoops.HigherCat.hoPullbackFunctor.snd _ _, q, r, fun m => ?_, fun m => ?_,
    hq, ?_⟩
  · exact kanComplex_hoPullback _ _
  · exact (isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence _ (isWeakEquivalence_id _)).comp
      (isWeakEquivalence_totalMark T hT m)
  · rw [show w = _ from hr.symm]
    exact FurtherTheory.FusionLoops.HigherCat.IsEquivalentObj.refl _ _

end FurtherProofs.TVRT

end
