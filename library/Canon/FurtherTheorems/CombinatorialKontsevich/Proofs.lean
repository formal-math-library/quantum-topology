/-
The combinatorial Kontsevich integral of a link is its Kontsevich integral: proof.
-/
import Canon.Lemmas.ChordDiagram.Deframing
import Canon.Lemmas.FurtherTheorems.CombinatorialKontsevich.MorseDiagram
import Canon.Lemmas.FurtherTheorems.CombinatorialKontsevich.Unnormalized
import Canon.FurtherTheorems.CombinatorialKontsevich.Statements

/-!
# The combinatorial and the analytic Kontsevich integral: proof

* `FurtherTheorems.CombinatorialKontsevich.ker_toReduced`: the chord diagrams with an isolated chord
  span the kernel of the projection onto unframed chord diagrams.
* `FurtherTheorems.CombinatorialKontsevich.combinatorialIntegral_sModEq_integral_proved`.
-/

open scoped Manifold

-- The statement is elaborated without `TopCat.of.chartedSpace` in scope; with it the space
-- `ℝ³` gets its structure of a manifold over itself by another path.
attribute [local instance 2000] chartedSpaceSelf

namespace FurtherTheorems.CombinatorialKontsevich

open Kontsevich ChordDiagram

/-- The kernel of the projection onto unframed chord diagrams is spanned by the classes of the
diagrams with an isolated chord. -/
theorem ker_toReduced (R : Type*) [CommRing R] (n : ℕ) :
    LinearMap.ker (Space.toReduced R n) = Submodule.span R
      {x : Space R n | ∃ D : OnCircles n, D.HasIsolatedChord ∧ x = Space.of R D} := by
  refine le_antisymm (fun x hx => ?_) (Submodule.span_le.2 ?_)
  · obtain ⟨z, rfl⟩ := (fourTerm R n).mkQ_surjective x
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1
      ((Submodule.Quotient.mk_eq_zero (fourTerm R n ⊔ oneTerm R n)).1 hx)
    rw [map_add, show (fourTerm R n).mkQ a = 0 from (Submodule.Quotient.mk_eq_zero _).2 ha,
      zero_add]
    refine Submodule.span_induction (fun y ⟨D, hD, e⟩ => ?_) ?_ (fun y y' _ _ hy hy' => ?_)
      (fun r y _ hy => ?_) hb
    · exact Submodule.subset_span ⟨D, hD, by rw [e]; rfl⟩
    · rw [map_zero]; exact Submodule.zero_mem _
    · rw [map_add]; exact Submodule.add_mem _ hy hy'
    · rw [map_smul]; exact Submodule.smul_mem _ r hy
  · rintro _ ⟨D, hD, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Space.toReduced_of]
    exact (Submodule.Quotient.mk_eq_zero (fourTerm R n ⊔ oneTerm R n)).2
      (Submodule.mem_sup_right (Submodule.subset_span ⟨D, hD, rfl⟩))

/-- **The combinatorial Kontsevich integral is the Kontsevich integral**, proved.

Route: the published proof writes the combinatorial integral of every parenthesised tangle as a
limit of Kontsevich integrals of deformed tangles with regularising factors.  Departures:

* The limit is taken for plats only (`Kontsevich.Plat.tendsto_term`).  The unframed combinatorial
  integral of a diagram is the value of its plat
  (`Kontsevich.ParenthesizedDiagram.toReduced_combinatorialIntegral`), small plats are isotopic to
  the link, and the final Kontsevich integral is an isotopy invariant
  (`Kontsevich.LinkInvariance.finalIntegral_eq_of_isotopic`).  So the normalised integrals agree
  (`Kontsevich.ParenthesizedDiagram.Presents.toReduced_normalized_eq_finalIntegral`).
* The integrals themselves come back from the normalised ones and the equal numbers of maxima
  (`toReduced_combinatorialIntegral_eq_integral`).
* That a Morse link has such a diagram, which the source takes for granted, is
  `exists_presents_of_isMorse`. -/
theorem combinatorialIntegral_sModEq_integral_proved {n : ℕ}
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (hL : L.IsMorse) :
    (∃ (D : ParenthesizedDiagram n) (f : Fin n → ℤ), D.Presents ⟨L, f⟩ ∧
      ∀ c, numCritical L c = 2 * D.numMaxima c) ∧
    ∀ (D : ParenthesizedDiagram n) (f : Fin n → ℤ), D.Presents ⟨L, f⟩ →
      (∀ c, numCritical L c = 2 * D.numMaxima c) →
      ∀ m, (D.combinatorialIntegral StrandChord.kzAssociator m : Space ℂ n) ≡
        unframedSection ℂ n (integral L m) [SMOD Submodule.span ℂ
          {x : Space ℂ n | ∃ E : OnCircles n, E.HasIsolatedChord ∧
            x = Submodule.Quotient.mk (Finsupp.single E 1)}] := by
  refine ⟨?_, fun D f hD hmax m => SModEq.sub_mem.2 ?_⟩
  · obtain ⟨D, hD, hmax⟩ := exists_presents_of_isMorse hL
    exact ⟨D, D.selfWrithe, hD, hmax⟩
  · refine (ker_toReduced ℂ n).le (LinearMap.sub_mem_ker_iff.2 ?_)
    rw [toReduced_unframedSection, ← toReduced_combinatorialIntegral_eq_integral hD hL
      (.refl L) hmax StrandChord.kzAssociator_isAssociator]
    rfl

end FurtherTheorems.CombinatorialKontsevich
