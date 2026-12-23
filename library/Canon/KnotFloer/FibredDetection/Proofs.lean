/-
Knot Floer homology detects fibred knots: proof of the equivalence in the hat groups.
-/
import Canon.KnotFloer.FibredDetection.Statements
import Canon.KnotFloer.Proofs.Fibred.TopGroup
import Canon.KnotFloer.Proofs.GenusDetection
import Canon.KnotFloer.Proofs.TopFibred
import Canon.Lemmas.Grid.HatTauExists
import Canon.Lemmas.Grid.PresentationExists
import Canon.Lemmas.Grid.SpinSign
import Canon.Lemmas.Grid.TileSurface.Nonvanishing

/-!
# Knot Floer homology detects fibred knots

For a knot the hat group of a choice of one column on each component is the grid homology with
the variable of that column set to zero, so the detection of the genus and of fibredness for grid
homology give the statement for `KnotFloer.hatHomology`.

## Main results

* `KnotFloer.isFibred_iff_top_addEquiv_int_proved`
-/

open scoped Manifold DirectSum

namespace KnotFloer

/-- Every knot in the 3-sphere has a grid diagram, and in each diagram of it the top Alexander
grading of the hat knot Floer homology is the genus, the group there being infinite cyclic
exactly when the knot is fibred.

Route: `KnotFloer.isGreatest_genus_proved` (Ozsváth and Szabó's detection of the genus),
`KnotFloer.isFibred_of_top` (the theorem of Ni and Juhász) and
`KnotFloer.top_addEquiv_int_of_isFibred_proved` (the converse, of Ozsváth and Szabó), moved from the
grid homology of one column by `Grid.Diagram.nonempty_hatHomology_addEquiv_gridHomology_singleton`;
the diagram exists by `Grid.Diagram.exists_presents_of_smooth`, its signs by
`Grid.nonempty_signAssignment`.
Departures: the theorem of Ni and Juhász is proved by a hierarchy, as in Juhász's proof, but without
sutured Floer homology and without Ni's horizontal decompositions. In place of Juhász's
decomposition theorem, two odd parts of a piece after a cut give two of the piece before it
(`FarFloer.FibredDetection.hasTwoParts_of_child`); the hierarchy is
`FarFloer.FibredDetection.property_of_not_hasTwoParts`, and products are detected by
`FarFloer.FibredDetection.isGermOnto_of_productSheet` and
`FarFloer.FibredDetection.isGermOnto_of_pair`. Ghiggini's case of genus one is not treated apart. -/
theorem isFibred_iff_top_addEquiv_int_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (∃ (n : ℕ) (G : Grid.Diagram n), G.Presents K) ∧
      ∀ (n : ℕ) (G : Grid.Diagram n), G.Presents K →
        Nonempty (Grid.SignAssignment n) ∧
          ∀ (S : Grid.SignAssignment n)
            (u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c}),
            IsGreatest {i : ℤ | Nontrivial (⨁ d : ℤ, hatHomology G S u (d : ℚ) i)}
                (Knot.genus K : ℤ) ∧
              (Knot.IsFibred K ↔
                Nonempty ((⨁ d : ℤ, hatHomology G S u (d : ℚ) (Knot.genus K : ℤ)) ≃+ ℤ)) := by
  refine ⟨?_, fun n G hG => ⟨Grid.nonempty_signAssignment n, fun S u => ?_⟩⟩
  · obtain ⟨n, G, -, hG⟩ := Grid.Diagram.exists_presents_of_smooth le_rfl K
    exact ⟨n, G, hG⟩
  classical
  -- the diagram has one component, so `u` is the choice of one column
  have hsub := G.subsingleton_component_of_forall_comp_eq hG.comp_eq
  obtain ⟨m, rfl⟩ := hG.exists_add_two
  set i : Fin (m + 2) := u.1 (G.comp 0) with hi
  have hu : u = ⟨fun _ => i, fun c => Subsingleton.elim _ _⟩ :=
    Subtype.ext (funext fun c => by rw [hi, Subsingleton.elim c (G.comp 0)])
  have e : ∀ s : ℤ, Nonempty ((⨁ d : ℤ, hatHomology G S u (d : ℚ) s) ≃+
      ⨁ d : ℤ, G.gridHomology ℤ S.sign {i} d fun _ => (s : ℚ)) := fun s =>
    ⟨DFinsupp.mapRange.addEquiv fun d => hu ▸
      (G.nonempty_hatHomology_addEquiv_gridHomology_singleton hG.comp_eq S i d s).some⟩
  have hset : {s : ℤ | Nontrivial (⨁ d : ℤ, hatHomology G S u (d : ℚ) s)} =
      {s : ℤ | Nontrivial (⨁ d : ℤ, G.gridHomology ℤ S.sign {i} d fun _ => (s : ℚ))} :=
    Set.ext fun s => ⟨fun h => @Equiv.nontrivial _ _ (e s).some.symm.toEquiv h,
      fun h => @Equiv.nontrivial _ _ (e s).some.toEquiv h⟩
  refine ⟨hset ▸ isGreatest_genus_proved K G hG S i, fun hK => ?_, fun ⟨f⟩ => ?_⟩
  · obtain ⟨t⟩ := top_addEquiv_int_of_isFibred_proved K hK G hG S i
    exact ⟨(e _).some.trans t⟩
  · exact isFibred_of_top hG S i ⟨((e _).some.symm.trans f)⟩

end KnotFloer
