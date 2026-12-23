/-
The levels of the planar algebra BMW: the value of a closed string changes nothing.
-/
import Canon.Lemmas.BMWPlanar.Main
import Canon.Lemmas.BMWPlanar.RelationsAlone

/-!
# The levels of the planar algebra BMW

The planar algebra BMW is presented here by the relations (i) to (v) of the source and the
relation that a closed string is `(a + a⁻¹) / x - 1` times the empty network.  The source has the
relations (i) to (v) only and regards its algebras as an increasing union, each inside the next
by adding a string on the right.  This file shows that the two agree:

* `PlanarAlgebraB.BMW.mk_insert_loop_eq_zero_iff`: on at least one string, a combination of
  tangles vanishes in the algebra with the value of a closed string if and only if it vanishes
  modulo (i) to (v) alone;
* `PlanarAlgebraB.BMW.mk_insert_loop_zero_eq_zero_iff`: a combination of closed networks
  vanishes if and only if its class modulo (i) to (v) alone is taken to zero by the map that
  adds a string on the right;
* `PlanarAlgebraB.BMW.nonempty_linkDiagrams`: every closed network has a link diagram.
-/

namespace PlanarAlgebraB

namespace BMW

/-- On at least one string the value of a closed string is a consequence of the relations (i) to
(v) of BMW: a combination of tangles vanishes in the algebra presented with the value of a closed
string if and only if it vanishes in the algebra presented by (i) to (v) alone. -/
theorem mk_insert_loop_eq_zero_iff (a x : ℂˣ)
    (S : Set (Σ j : ℕ, MonoidAlgebra ℂ (TangleB Label false j j)))
    (hS : S = insert ⟨0, MonoidAlgebra.of ℂ _ (TangleB.closeRight (1 : TangleB Label false 1 1)) -
      algebraMap ℂ _ (((a : ℂ) + ((a⁻¹ : ℂˣ) : ℂ)) / x - 1)⟩ (relations a x)) {n : ℕ}
    (hn : 1 ≤ n) (y : MonoidAlgebra ℂ (TangleB Label false n n)) :
    Presented.mk ℂ S n y = 0 ↔ Presented.mk ℂ (relations a (x : ℂ)) n y = 0 := by
  have hδ : ((a : ℂ) + ((a⁻¹ : ℂˣ) : ℂ)) / x - 1 = BMWAlgebraB.delta a x := by
    rw [BMWAlgebraB.delta, div_eq_mul_inv, ← Units.val_inv_eq_inv_val]
  have hS' : S = relationsWithLoop a x := by
    rw [hS, hδ]
    rfl
  rw [Presented.mk_eq_zero_iff, Presented.mk_eq_zero_iff, hS',
    relationSpan_relationsWithLoop (a := a) (x := x) hn]

/-- The closed networks of the planar algebra BMW are taken modulo what the relations (i) to
(v) give beside a string: a combination of closed networks vanishes in the algebra presented
with the value of a closed string if and only if its class modulo (i) to (v) alone is taken to
zero by the map that adds a string on the right. -/
theorem mk_insert_loop_zero_eq_zero_iff (a x : ℂˣ)
    (S : Set (Σ j : ℕ, MonoidAlgebra ℂ (TangleB Label false j j)))
    (hS : S = insert ⟨0, MonoidAlgebra.of ℂ _ (TangleB.closeRight (1 : TangleB Label false 1 1)) -
      algebraMap ℂ _ (((a : ℂ) + ((a⁻¹ : ℂˣ) : ℂ)) / x - 1)⟩ (relations a x))
    (y : MonoidAlgebra ℂ (TangleB Label false 0 0)) :
    Presented.mk ℂ S 0 y = 0 ↔
      Presented.incl ℂ (relations a (x : ℂ)) 0 (Presented.mk ℂ (relations a (x : ℂ)) 0 y) = 0 := by
  obtain ⟨Φ, -, -⟩ := (presented_insert_loop_bijective_bmwAlgebra a x S hS).2
  have hS1 : Presented.incl ℂ S 0 (Presented.mk ℂ S 0 y) =
      Presented.mk ℂ S 1 (MonoidAlgebra.mapDomain TangleB.addStrand y) := rfl
  have hR1 : Presented.incl ℂ (relations a (x : ℂ)) 0 (Presented.mk ℂ (relations a (x : ℂ)) 0 y) =
      Presented.mk ℂ (relations a (x : ℂ)) 1 (MonoidAlgebra.mapDomain TangleB.addStrand y) := rfl
  rw [hR1, ← mk_insert_loop_eq_zero_iff a x S hS le_rfl, ← hS1]
  exact ⟨fun h => by rw [h, map_zero], fun h => Φ.incl_injective 0 (h.trans (map_zero _).symm)⟩

/-- Every closed network labelled by `R` and `Q` has a link diagram: the code read off any of
its lists of slices. -/
theorem nonempty_linkDiagrams {s : Bool} (T : TangleB Label s 0 0) :
    (linkDiagrams T).Nonempty := by
  obtain ⟨w, h, rfl⟩ := T.exists_ofWord
  exact ⟨diagramOfWord w, w, h, rfl, rfl⟩

end BMW

end PlanarAlgebraB
