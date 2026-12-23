import Canon.Bridge.Proofs.HigherBord.FieldTheory.EmbeddedCopies
import Canon.Bridge.Proofs.HigherBord.FieldTheory.Setup
import Canon.Bridge.Proofs.HigherCat.HoEquivalence.Replacement

/-!
# The equivalence with the homotopy category of a bordism category, from a model

If bordisms in one direction map by a levelwise weak equivalence to a symmetric monoidal Segal
space, and closed manifolds and bordisms are, as a symmetric monoidal category, the homotopy
category of that space compatibly with embedded copies, then they are the homotopy category of
every bordism category in one direction.

## Main results

* `HigherBord.exists_isBordismEquivalence_of_model`
-/

open CategoryTheory Simplicial Opposite HigherCat

namespace HigherBord

variable {k : ℕ}

/-- An equivalence of `nCob` with the homotopy category of a symmetric monoidal model `Y` of
bordisms in one direction, sending manifolds and bordisms to their embedded copies, gives the one
with that of every bordism category in one direction, if reading off fibres and slabs, followed by
the first, is the functor of the model. -/
theorem exists_isBordismEquivalence_of_model {Y : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 0)}
    (c : PBordGamma (1 + k) (1 + 0) ⟶ Y) (hc : ∀ m K, IsWeakEquivalence ((c.app m).app K))
    (hY : IsSymmetricMonoidal Y) {y : (Y.obj (0 : ℕ)).Obj}
    (hy : ((c.app (0 : ℕ)).app (op fun _ : Fin (1 + 0) => ⦋0⦌)).app (op ⦋0⦌)
      (PBordGamma.empty (1 + k) (1 + 0) 0) = y)
    (F₀ : Unoriented.BordismB.ClosedManifold k ⥤ hoCat ((loopGamma 0 Y y).obj (1 : ℕ)))
    (hF₀ : IsEquivalenceToEmbeddedCopies k c hy F₀)
    (hF : FactorsThroughFibres k F₀ (hoCat.map ((loopGammaMap 0 c hy).app (1 : ℕ))))
    (A : BordGamma (1 + k) (1 + 0)) {a : (A.obj.obj (0 : ℕ)).Obj}
    (ha : ((A.incl.app (0 : ℕ)).app (op fun _ : Fin (1 + 0) => ⦋0⦌)).app (op ⦋0⦌)
      (PBordGamma.empty (1 + k) (1 + 0) 0) = a) :
    ∃ E : Unoriented.BordismB.ClosedManifold k ⥤ hoCat ((loopGamma 0 A.obj a).obj (1 : ℕ)),
      IsBordismEquivalence A ha E := by
  obtain ⟨P, j, i, hji, hj, hi⟩ := A.isCompletion
  obtain ⟨⟨hY₀, hFe, hFb⟩, -⟩ := hF₀
  obtain ⟨F, hF, ⟨β⟩⟩ := hF
  have hA : IsSymmetricMonoidal A.obj := A.isSymmetricMonoidal_obj (Nat.le_add_right 1 k)
  obtain ⟨Φ, hΦ, ⟨α⟩, hΦb⟩ := Bridge.exists_equivalence_of_isCompletion j i c hj hi hc hY hA
  rw [hji] at α
  have γ := (Functor.associator F F₀ Φ).symm ≪≫ Functor.isoWhiskerRight β Φ ≪≫ α
  refine ⟨F₀ ⋙ Φ, ⟨hA.loopGamma a, @Functor.isEquivalence_trans _ _ _ _ _ _ F₀ Φ hFe hΦ, ?_⟩,
    F, hF, ⟨γ⟩⟩
  let mY := (hoSymmMonoidal hY₀).1
  let rY := (hoSymmMonoidal hY₀).2
  let mA := (hoSymmMonoidal (hA.loopGamma a)).1
  let rA := (hoSymmMonoidal (hA.loopGamma a)).2
  obtain ⟨bF⟩ := hFb
  obtain ⟨bΦ⟩ := @hΦb mY rY mA rA (hoSymmMonoidal_nonempty_comparisons hY₀)
    (hoSymmMonoidal_nonempty_comparisons (hA.loopGamma a))
  let _ : F₀.Braided := bF
  let _ : (show hoCat ((loopGamma 0 Y y).obj (1 : ℕ)) ⥤ hoCat ((loopGamma 0 A.obj a).obj (1 : ℕ))
    from Φ).Braided := bΦ
  exact ⟨inferInstanceAs (F₀ ⋙ (show hoCat ((loopGamma 0 Y y).obj (1 : ℕ)) ⥤
    hoCat ((loopGamma 0 A.obj a).obj (1 : ℕ)) from Φ)).Braided⟩

end HigherBord
