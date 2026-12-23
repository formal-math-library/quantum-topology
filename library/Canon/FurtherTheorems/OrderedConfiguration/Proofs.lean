/-
Proof that the ordered configurations of the plane are aspherical.
-/
import Canon.Lemmas.Braid.Arnold.Aspherical
import Canon.FurtherTheorems.OrderedConfiguration.Statements

/-!
# Asphericity of the ordered configurations of the plane: proof

The homotopy groups of the space of ordered configurations are known at every base point, and its
fundamental group is the pure braid group.
-/

open scoped Topology

namespace FurtherTheorems

/-- **Asphericity of the ordered configurations of the plane.**

Route: by induction on the number of points. Forgetting the last point is a fibration whose fibre
is a punctured plane, and the higher homotopy groups of that fibre are trivial
(`ConfigurationSpace.subsingleton_homotopyGroup`). The fundamental group is the pure braid group by
`Braid.nonempty_fundamentalGroup_mulEquiv`. Departure: the exact sequence of the fibration is not
used; a null homotopy of the first points is followed by the last point
(`ConfigurationSpace.exists_transport`). -/
theorem orderedConfigurationSpace_aspherical_proved (n : ℕ) (_hn : 1 ≤ n) :
    PathConnectedSpace (TopCat.configurationSpace (Fin n) ℂ) ∧
      (∀ (x : TopCat.configurationSpace (Fin n) ℂ) (k : ℕ), 2 ≤ k →
        Subsingleton (π_ k (TopCat.configurationSpace (Fin n) ℂ) x)) ∧
      IsEilenbergMacLaneOneB (Braid.ConfigPureBraidGroup n)
        (TopCat.configurationSpace (Fin n) ℂ) ∧
      Nonempty (Braid.ConfigPureBraidGroup n ≃* Braid.PureBraidGroup n) := by
  obtain ⟨hc, h⟩ := Braid.isEilenbergMacLaneOneB_configurationSpace n
  obtain ⟨e⟩ := (h (Braid.orderedBase n)).1
  let e' : Braid.ConfigPureBraidGroup n ≃* Braid.PureBraidGroup n := (MulEquiv.inv' _).symm.trans e
  exact ⟨hc, fun x => (h x).2, ⟨hc, fun x => ⟨(h x).1.map (·.trans e'.symm), (h x).2⟩⟩, ⟨e'⟩⟩

end FurtherTheorems
