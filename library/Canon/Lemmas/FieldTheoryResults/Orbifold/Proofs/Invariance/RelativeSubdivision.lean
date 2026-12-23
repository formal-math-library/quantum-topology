/-
Two relative rounds make a glued system a triangulation.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.RelativeTriangulation

/-!
# Triangulations that keep the free faces

After one relative round the four vertices of every tetrahedron differ, and after a second the
system is that of a triangulation, the free faces staying as they are.  Their vertices come in
the order that was given on them.

## Main results

* `FieldTheoryResults.Orbifold.exists_triangulation_rel`: the system and its triangulation.
-/

open Function Set
open DefectTQFT DefectTQFT.TetraSystem

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W] {B : Set W}
  {Φ : TetraSystem W B → Prop} {T : TetraSystem W B} {o : W → ℕ}

/-- **A glued system with a simplicial rim becomes a triangulation** by moves that keep its free
faces, with their vertices in the given order.  The vertices of one tetrahedron that are vertices of
free faces are vertices of one free face. -/
theorem exists_triangulation_rel (hrim : IsSimplicialRim (freeFaces T) o)
    (hfree : ∀ T₁, Φ T₁ → freeFaces T₁ = freeFaces T) (hglue : ∀ T₁, Φ T₁ → T₁.IsGlued)
    (hmove : ∀ P, Fin.last 4 ∈ P → P ⊆ ({2, 3, 4} : Finset (Fin 5)) → HasMove Φ P) (hΦ : Φ T) :
    ∃ (T' : TetraSystem W B) (S : TriangulationB W) (σ : Fin T'.card ≃ S.Simplex 3),
      Φ T' ∧ (∀ t, (σ t).toSingular = T'.cell t) ∧ (∀ s ∈ S.faces, ∃ t, s ⊆ (σ t).1) ∧
        (∀ t (P : Finset (Fin 4)), P.Nonempty →
          (∀ p ∈ P, ∃ a, T'.mate a = none ∧
            ∃ l, (σ t).vertex p = (σ a.1).vertex (a.2.succAbove l)) →
          ∃ a, T'.mate a = none ∧
            ∀ p ∈ P, ∃ l, (σ t).vertex p = (σ a.1).vertex (a.2.succAbove l)) ∧
        ∀ a b, T'.mate a = none → T'.mate b = none → ∀ i j,
          o (faceMapping T' a (stdSimplex.vertex i)) < o (faceMapping T' b (stdSimplex.vertex j)) →
            (σ a.1).vertex (a.2.succAbove i) < (σ b.1).vertex (b.2.succAbove j) := by
  have hmono : ∀ {T₁}, Φ T₁ → ∀ a, T₁.mate a = none →
      StrictMono fun i : Fin 3 => o (faceMapping T₁ a (stdSimplex.vertex i)) :=
    fun {T₁} h a ha => hrim.strictMono _ (hfree T₁ h ▸ ⟨a, ha, rfl⟩)
  -- one round tells the vertices of a tetrahedron apart
  obtain ⟨T₁, u₁, hR₁, hΦ₁⟩ := exists_relativeRound hfree hmove hΦ
  obtain ⟨N₁, v₁, hlab₁, -⟩ := hR₁.exists_labelling (hglue T hΦ) o (hmono hΦ)
  -- another makes a triangulation
  obtain ⟨T₂, u₂, hR₂, hΦ₂⟩ := exists_relativeRound
    (fun T₃ h => (hfree T₃ h).trans (hfree T₁ hΦ₁).symm) hmove hΦ₁
  obtain ⟨N, v, hlab, hsep, hfull⟩ := hR₂.exists_separating (hglue T₁ hΦ₁)
    (hlab₁.vertex_ne (hglue T₁ hΦ₁)) ((hfree T₁ hΦ₁).symm ▸ hrim)
  obtain ⟨v', hlab', hsep', hfull', hord⟩ :=
    exists_rimNumbering (hglue T₂ hΦ₂) hlab hsep hfull o (hmono hΦ₂)
  obtain ⟨S, σ, ι, hι, -, hvert, hσ, hcover⟩ :=
    exists_triangulation_of_labelling (hglue T₂ hΦ₂) hlab' hsep'
  refine ⟨T₂, S, σ, hΦ₂, hσ, hcover, fun t P hP h => ?_, fun a b ha hb i j h => ?_⟩
  · obtain ⟨a, ha, hl⟩ := hfull'.exists_free t P hP fun p hp => by
      obtain ⟨a, ha, l, e⟩ := h p hp
      rw [hvert, hvert] at e
      exact ⟨a, ha, l, (hι.injective e).symm⟩
    refine ⟨a, ha, fun p hp => ?_⟩
    obtain ⟨l, e⟩ := hl p hp
    exact ⟨l, by rw [hvert, hvert, e]⟩
  · rw [hvert, hvert]
    exact hι (hord a b ha hb i j h)

end FieldTheoryResults.Orbifold

end
