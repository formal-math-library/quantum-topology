import Canon.Lemmas.CobordismLow.Equivariant.FreeSource

/-!
# Equivariant maps from a free simplicial set to a Kan complex form a Kan complex

For a simplicial group `G` acting freely on `P` and acting on a Kan complex `Y`, the equivariant
maps are the sections of a Kan fibration over the orbits of `P`, so they form a fibre of a Kan
fibration between function complexes.

## Main results

* `CobordismLurie.Equivariant.kanComplex_liftSpace`: the lifts to a Kan fibration form a Kan
  complex.
* `CobordismLurie.Equivariant.kanComplex_equivariantHom`: the equivariant maps form a Kan complex.
-/

universe u

open CategoryTheory Simplicial HomotopicalAlgebra
  HigherCat

open scoped SSet.modelCategoryQuillen

namespace CobordismLurie.Equivariant

open CobordismLow

/-- A simplicial set in which every horn has a filler is a Kan complex. -/
theorem kanComplex_of_hornFilling {S : SSet.{u}}
    (h : ∀ (n : ℕ) (i : Fin (n + 2)) (σ₀ : (Λ[n + 1, i] : SSet.{u}) ⟶ S),
      ∃ σ : Δ[n + 1] ⟶ S, Λ[n + 1, i].ι ≫ σ = σ₀) :
    SSet.KanComplex S :=
  SSet.KanComplex.iff.2 fun n i f hf => by
    obtain ⟨σ₀, hσ₀⟩ := hf.exists_desc
    obtain ⟨σ, hσ⟩ := h n i σ₀
    exact ⟨σ, fun j hj => by rw [← hσ₀ j hj, ← hσ]; simp⟩

/-- The lifts of a map to a Kan fibration form a Kan complex, over an arbitrary base. -/
theorem kanComplex_liftSpace {K E B : SSet.{u}} (q : E ⟶ B) [Fibration q] (f : K ⟶ B) :
    SSet.KanComplex (liftSpace q f).toSSet := by
  refine kanComplex_of_hornFilling fun n i σ₀ => ?_
  have sq : CommSq (σ₀ ≫ (liftSpace q f).ι) (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι
      ((ihom K).map q) (SSet.const (homVertex f)) := ⟨by
    rw [Category.assoc, liftSpace_ι_map, SSet.comp_const, SSet.comp_const]⟩
  refine ⟨SSet.Subcomplex.lift sq.lift (range_le_liftSpace sq.fac_right), ?_⟩
  rw [← cancel_mono (liftSpace q f).ι, Category.assoc, SSet.Subcomplex.lift_ι, sq.fac_left]

/-- **The equivariant maps from a free simplicial set to a Kan complex form a Kan complex.** -/
theorem kanComplex_equivariantHom {G P Y : SSet.{u}} [GrpObj G] [ModObj G P] [ModObj G Y]
    [SSet.KanComplex Y] (hfree : ∀ (c : SimplexCategoryᵒᵖ) (p : P.obj c),
      Function.Injective fun g : G.obj c => smulApp G P g p) :
    SSet.KanComplex (equivariantHom G P Y).toSSet := by
  have := isModHom_id (G := G) (P := P)
  have := fibration_orbitFst (Y := Y) hfree
  have := isIso_orbitLift (Y := Y) (𝟙 P) hfree
  have := kanComplex_liftSpace (orbitFst G P Y) (orbitMap (G := G) (𝟙 P))
  refine kanComplex_of_hornFilling fun n i σ₀ => ?_
  obtain ⟨σ, hσ⟩ := SSet.KanComplex.hornFilling (σ₀ ≫ orbitLift Y (𝟙 P))
  refine ⟨σ ≫ inv (orbitLift Y (𝟙 P)), ?_⟩
  rw [← Category.assoc, IsIso.comp_inv_eq]
  exact hσ.symm

end CobordismLurie.Equivariant
