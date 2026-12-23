/-
Seifert manifolds as surgeries on standard links: the proof.
-/
import Canon.Bridge.Proofs.Export.Surgery.SeifertSurgery
import Canon.Export.Surgery.SeifertPresentation.Statements

/-!
# Proof of the surgery presentations of Seifert manifolds
-/

open scoped Manifold ContDiff

namespace Export

/-- **Seifert manifolds are surgeries on the standard links of continued fractions.**

Route: after erasing the index at the regular tube (`Export.exists_isSectionOn_erase`) the section
makes the manifold the product over the punctured base (`Export.exists_positiveProduct`), filled
by tubes along the slopes of the pairs (`Export.exists_productTube`,
`Export.exists_seifertFillingData`); chains of continued fractions turn these fillings into a
presentation by the model link (`Export.SeifertFillingData.exists_seifertModel_isPresentedBy`),
whose braid is that of the statement (`Export.groupEquiv_seifertSurgeryBraid`,
`Export.exists_closedBraidFrom_of_isSeifertModel`), and homeomorphic manifolds are diffeomorphic,
so the presentation is a surgery (`Export.exists_seifertSurgery`). The Euler number is not
assumed zero; only the absence of a separate integer `b` is used. -/
theorem exists_seifertModel_isPresentedBy_proved {M : Type*} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) (S : Manifold3.SeifertFibration M)
    (g n : ℕ) (p : Fin n → ℕ) (q : Fin n → ℤ)
    (hinv : S.HasInvariants o ⟨0, true, g, Finset.univ.val.map fun i => (p i, q i)⟩) :
    ∃ c : Fin n → List ℤ,
      (∀ i,
        ((((c i).map fun a => !![a, -1; 1, 0]).prod 0 0 = (p i : ℤ) ∧
            ((c i).map fun a => !![a, -1; 1, 0]).prod 1 0 = q i) ∨
          (((c i).map fun a => !![a, -1; 1, 0]).prod 0 0 = -(p i : ℤ) ∧
            ((c i).map fun a => !![a, -1; 1, 0]).prod 1 0 = -q i))) ∧
      (∀ i, ∀ a ∈ (c i).tail, 2 ≤ a) ∧
      (∀ i, ∀ t : List ℤ, t <:+ c i → (t.map fun a => !![a, -1; 1, 0]).prod 0 0 ≠ 0) ∧
      ∃ L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
          (1 + (List.ofFn c).flatten.length + 2 * g),
        IsSeifertSurgeryLink (List.ofFn c) g 0 L ∧ Kirby.IsSurgery L M o := by
  obtain ⟨cs, hlen, hcol, hchain, w, L₀, L, hw, hL₀, hiso, hfr, hsurg⟩ :=
    exists_seifertSurgery o S hinv
  obtain ⟨c, hc, rfl⟩ : ∃ c : Fin n → List ℤ,
      (∀ i, c i = cs.get (Fin.cast hlen.symm i)) ∧ cs = List.ofFn c :=
    ⟨fun i => cs.get (Fin.cast hlen.symm i), fun _ => rfl,
      List.ext_getElem (by simp [hlen]) fun _ _ _ => by simp⟩
  refine ⟨c, fun i => ?_, fun i => (hchain _ (List.mem_ofFn.2 ⟨i, rfl⟩)).1,
    fun i => (hchain _ (List.mem_ofFn.2 ⟨i, rfl⟩)).2, L, ⟨hfr, w, L₀, hw, hL₀, hiso⟩, hsurg⟩
  simpa [← hc] using hcol i

end Export
