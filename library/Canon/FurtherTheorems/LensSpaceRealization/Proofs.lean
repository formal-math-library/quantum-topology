/-
Greene's theorem on the knots with a lens space surgery, with Berge's list: proof.
-/
import Canon.DehnSurgery.LensSpaceRealization.Proofs.IntegralHFK
import Canon.Lemmas.Grid.TileSurface.Nonvanishing
import Canon.FurtherTheorems.BergeKnots.Proofs
import Canon.FurtherTheorems.LensSpaceRealization.Statements

/-!
# Lens space surgeries and the knots that Berge enumerated: proof

* `FurtherTheorems.LensSpaceRealization.isBergeKnot_and_exists_surgery_proved`: the theorem.
-/

open scoped Manifold ContDiff

namespace FurtherTheorems.LensSpaceRealization

open BergeKnots

/-- On a diagram of a knot the hat knot Floer group is the grid homology with the variable of a
suitable column set to zero. -/
theorem exists_nonempty_hatHomology_addEquiv
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {a : ℕ}
    {G : Grid.Diagram a} (hG : G.Presents K) (S : Grid.SignAssignment a)
    (u : {u : G.Component → Fin a // ∀ c, G.comp (u c) = c}) :
    ∃ i : Fin a, ∀ d s : ℤ, Nonempty (KnotFloer.hatHomology G S u d s ≃+
      G.gridHomology ℤ S.sign {i} d fun _ => (s : ℚ)) := by
  have : Subsingleton G.Component := Fintype.card_le_one_iff_subsingleton.1 hG.card_eq.le
  obtain ⟨c₀⟩ := Fintype.card_pos_iff.1 (hG.card_eq.symm ▸ one_pos)
  refine ⟨u.1 c₀, fun d s => ?_⟩
  have hu : u = ⟨fun _ => u.1 c₀, fun c => Subsingleton.elim _ _⟩ :=
    Subtype.ext (funext fun c => congrArg u.1 (Subsingleton.elim c c₀))
  rw [hu]
  exact Grid.Diagram.nonempty_hatHomology_addEquiv_gridHomology_singleton hG.comp_eq S _ d s

/-- **Greene's theorem on Berge's list**, proved.

Route: Greene's proof.  The first part is
`FurtherTheorems.BergeKnots.isBergeKnot_of_isDoublyPrimitive_proved`: the class of the dual knot
satisfies the equations whose solutions are the classes of the list.  The second part is the
theorem that a lens space surgery is also a surgery on a doubly primitive knot with the same knot
Floer homology (`Knot.exists_isDoublyPrimitive_surgery_integralHFK_proved`), and by the first part
this knot is on the list. -/
theorem isBergeKnot_and_exists_surgery_proved :
    (∀ K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Knot.IsDoublyPrimitive K → IsBergeKnot K) ∧
    ∀ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Knot.Tube K)
      (p : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (oM : Manifold.Orientation (𝓡 3) M),
      T.IsZeroFramed → 0 < p →
      Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![(p : ℤ)] ![1] oM →
      (∃ (n : ℕ) (q : ℤ), 1 ≤ n ∧ IsCoprime (n : ℤ) q ∧
        Nonempty (M ≃ₜ Manifold3.LensSpace n q)) →
      ∃ (B : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T' : Knot.Tube B)
        (M' : Type) (_ : TopologicalSpace M') (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M')
        (_ : IsManifold (𝓡 3) ∞ M') (oM' : Manifold.Orientation (𝓡 3) M') (h : M' ≃ₜ M),
        IsBergeKnot B ∧ T'.IsZeroFramed ∧
          Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T' ![(p : ℤ)] ![1] oM' ∧
          oM'.HomeomorphPreserves oM h ∧
          (∃ (a : ℕ) (G : Grid.Diagram a), G.Presents K ∧ Nonempty (Grid.SignAssignment a)) ∧
          (∃ (b : ℕ) (G' : Grid.Diagram b), G'.Presents B ∧ Nonempty (Grid.SignAssignment b)) ∧
          ∀ (a b : ℕ) (G : Grid.Diagram a) (G' : Grid.Diagram b), G.Presents K → G'.Presents B →
            ∀ (S : Grid.SignAssignment a) (S' : Grid.SignAssignment b)
              (u : {u : G.Component → Fin a // ∀ c, G.comp (u c) = c})
              (u' : {u : G'.Component → Fin b // ∀ c, G'.comp (u c) = c}) (d s : ℤ),
              Nonempty
                (KnotFloer.hatHomology G S u d s ≃ₗ[ℤ] KnotFloer.hatHomology G' S' u' d s) := by
  refine ⟨isBergeKnot_of_isDoublyPrimitive_proved, fun K T p M _ _ _ oM hT hp hM hL => ?_⟩
  obtain ⟨B, T', M', i₁, i₂, i₃, oM', h, hB, hT', hM', hh, hK, hB', H⟩ :=
    Knot.exists_isDoublyPrimitive_surgery_integralHFK_proved K T hT p (by exact_mod_cast hp.ne') oM
      hM oM hL (.refl M) oM.homeomorphPreserves_id
  refine ⟨B, T', M', i₁, i₂, i₃, oM', h, isBergeKnot_of_isDoublyPrimitive_proved B hB, hT', hM', hh,
    hK, hB', fun a b G G' hG hG' S S' u u' d s => ?_⟩
  obtain ⟨i, hi⟩ := exists_nonempty_hatHomology_addEquiv hG S u
  obtain ⟨j, hj⟩ := exists_nonempty_hatHomology_addEquiv hG' S' u'
  obtain ⟨e₁⟩ := hi d s
  obtain ⟨e₂⟩ := H a b G G' hG hG' S S' i j d s
  obtain ⟨e₃⟩ := hj d s
  exact ⟨(e₁.trans (e₂.trans e₃.symm)).toIntLinearEquiv⟩

end FurtherTheorems.LensSpaceRealization
