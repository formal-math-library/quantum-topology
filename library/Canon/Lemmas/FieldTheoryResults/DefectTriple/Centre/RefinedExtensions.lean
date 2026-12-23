/-
Extensions from a part keep a further invariant property.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.ExtendedFamilies

/-!
# Refined extension of families

Extensions from a part are unique up to homotopies with invertible components.  So a property
kept by such homotopies holds for any extension at a parameter where some extension has it.

## Main results

* `FieldTheoryResults.DefectTriple.ExtendsFamilies.refine`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {X U E : SSet.{u}} {j : U ⟶ X} {K K' : (X ⟶ E) → Prop} {K₁ : (U ⟶ E) → Prop}

/-- **Extension with a further invariant property** from the restrictions of maps having it. -/
theorem ExtendsFamilies.refine (h : ExtendsFamilies j K K₁) (hres : ∀ f, K f → K₁ (j ≫ f))
    (hK' : ∀ H : X ⊗ Δ[1] ⟶ E, K' (ι₀ ≫ H) →
      (∀ x, E.IsInvertibleEdge (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H))) →
        K' (ι₁ ≫ H)) :
    ExtendsFamilies j (fun f => K f ∧ K' f) fun F => ∃ G, j ≫ G = F ∧ K G ∧ K' G :=
  fun T₀ T i _ f₀ f₁ hc h₀ h₁ => by
  obtain ⟨g, hgj, hgi, hg⟩ := h i f₀ f₁ hc (fun t => (h₀ t).1) fun t => by
    obtain ⟨G, hG, hGK, -⟩ := h₁ t
    exact hG ▸ hres G hGK
  refine ⟨g, hgj, hgi, fun t => ⟨hg t, ?_⟩⟩
  obtain ⟨G, hG, hGK, hGK'⟩ := h₁ t
  let gt := lift (𝟙 X) (SSet.const t) ≫ g
  have hjgt : j ≫ gt = j ≫ G := by
    rw [hG, ← hgj, lift_whiskerRight_assoc, Category.id_comp, comp_lift_assoc, Category.comp_id,
      comp_const]
  let s : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have hat : ∀ φ : X ⟶ E, lift (𝟙 X) (SSet.const s) ≫ fst X Δ[0] ≫ φ = φ := fun φ => by
    rw [lift_fst_assoc, Category.id_comp]
  obtain ⟨H, hH₀, hH₁, hHinv, -, -⟩ := h.exists_homotopy hres
    (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (fst X Δ[0] ≫ G) (fst X Δ[0] ≫ gt)
    (by rw [whiskerRight_fst_assoc, whiskerRight_fst_assoc, hjgt])
    (SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => z.2.2.elim)
    (fun t' => by rw [lift_fst_assoc, Category.id_comp]; exact hGK)
    (fun t' => by rw [lift_fst_assoc, Category.id_comp]; exact hg t)
  have key := map_end_of_invertible hK' H hHinv s (by rw [hH₀, hat]; exact hGK')
  rwa [hH₁, hat] at key

end FieldTheoryResults.DefectTriple

end
