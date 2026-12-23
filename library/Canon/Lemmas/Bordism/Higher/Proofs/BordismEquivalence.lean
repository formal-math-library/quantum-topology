import Canon.Bridge.Proofs.HigherBord.FieldTheory.EmbeddedModel
import Canon.Lemmas.Bordism.Higher.StraightCopies

/-!
# The equivalence of `nCob` with a homotopy category exists and is unique

The homotopy category of a bordism `(∞, 1)`-category `A` is equivalent to `nCob` as a symmetric
monoidal category, by an inverse of reading off fibres and slabs.  Up to isomorphism there is one
such functor, and it suffices that a functor undoes the reading off: then it is an equivalence and
symmetric monoidal.

## Main results

* `HigherBord.isBordismEquivalence_iff_factorsThroughFibres`
* `HigherBord.exists_isBordismEquivalence_iff`
-/

open CategoryTheory Opposite Simplicial HigherCat

namespace HigherBord

variable {k : ℕ} (A : BordGamma (1 + k) (1 + 0)) {a : (A.obj.obj (0 : ℕ)).Obj}
  (ha : ((A.incl.app (0 : ℕ)).app (op fun _ : Fin (1 + 0) => ⦋0⦌)).app (op ⦋0⦌)
    (PBordGamma.empty (1 + k) (1 + 0) 0) = a)

/-- **`nCob` is the homotopy category of bordisms** (Calaque–Scheimbauer, Proposition 8.20), by one
functor only, up to isomorphism. -/
theorem exists_isBordismEquivalence_iff :
    ∃ E : Unoriented.BordismB.ClosedManifold k ⥤ hoCat ((loopGamma 0 A.obj a).obj (1 : ℕ)),
      ∀ E', IsBordismEquivalence A ha E' ↔ Nonempty (E' ≅ E) := by
  obtain ⟨E, hE⟩ := exists_isBordismEquivalence A ha
  refine ⟨E, fun E' => ⟨fun h => h.2.nonempty_iso hE.2, fun ⟨φ⟩ => ?_⟩⟩
  obtain ⟨⟨hA, h, ⟨_⟩⟩, F, hF, ⟨α⟩⟩ := hE
  refine ⟨⟨hA, Functor.isEquivalence_of_iso φ.symm, ?_⟩,
    F, hF, ⟨Functor.isoWhiskerLeft F φ ≪≫ α⟩⟩
  let _ := (hoSymmMonoidal hA).1
  let _ := (hoSymmMonoidal hA).2
  let _ : E'.Monoidal := Functor.Monoidal.transport φ.symm
  have := Functor.Monoidal.natTransIsMonoidal_of_transport φ.symm
  exact ⟨{ braided := (Functor.LaxBraided.ofNatIso φ.symm).braided }⟩

variable {A ha} in
/-- **A functor that undoes the reading off of fibres and slabs is the equivalence**: it is then
automatically an equivalence of categories and symmetric monoidal. -/
theorem isBordismEquivalence_iff_factorsThroughFibres
    {E : Unoriented.BordismB.ClosedManifold k ⥤ hoCat ((loopGamma 0 A.obj a).obj (1 : ℕ))} :
    IsBordismEquivalence A ha E ↔
      FactorsThroughFibres k E (hoCat.map ((loopGammaMap 0 A.incl ha).app (1 : ℕ))) := by
  refine ⟨fun h => h.2, fun h => ?_⟩
  obtain ⟨E₀, hE₀⟩ := exists_isBordismEquivalence_iff A ha
  exact (hE₀ E).2 (h.nonempty_iso ((hE₀ E₀).2 ⟨Iso.refl _⟩).2)

end HigherBord
