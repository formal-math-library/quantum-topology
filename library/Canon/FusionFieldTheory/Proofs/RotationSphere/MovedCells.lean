/-
Cells with two moved ends, read as cells with one.
-/
import Canon.FusionFieldTheory.Proofs.RotationSphere.Detection
import Canon.FusionFieldTheory.Proofs.RotationSphere.MovingFibre
import Canon.Lemmas.HigherCat.CospanInvariance

/-!
# Cells with two moved ends

Let `p : E ⟶ B` be, up to isomorphisms, a Kan fibration `g`. A cell of `E` with a path to a free
end, and a further path from there, moves to a cell of the source of `g` with one path, over the
final end exactly. Over each final end this is a weak homotopy equivalence, and on the cells
which are strict it is the inclusion.

## Main results

* `FusionFieldTheory.RotationSphere.exists_movedCells`: the map and its fibres.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory.RotationSphere

open HigherCat

variable {E B E' B' : SSet.{u}} [SSet.KanComplex E] [SSet.KanComplex B] [SSet.KanComplex B']
  (p : E ⟶ B) (g : E' ⟶ B') [Fibration g] (ε : E ≅ E') (δ : B ≅ B')
  (w : ε.hom ≫ g = p ≫ δ.hom)

include w in
/-- **Two moved ends are one**: the comparison over the final ends, on each fibre a weak homotopy
equivalence, and on strict cells the inclusion. -/
theorem exists_movedCells :
    ∃ Ψ : hoPullback (hoPullback.snd p (𝟙 B)) (𝟙 B) ⟶ hoPullback g (𝟙 B'),
      Ψ ≫ hoPullback.snd g (𝟙 B') = hoPullback.snd _ (𝟙 B) ≫ δ.hom ∧
        ∀ (c₀ : B _⦋0⦌) (β : B' _⦋0⦌) (_ : δ.hom.app (op ⦋0⦌) c₀ = β),
          ∃ Ψ₀ : hoPullback (hoPullback.snd p (𝟙 B)) (SSet.const c₀ : Δ[0] ⟶ B) ⟶
              hoPullback g (SSet.const β : Δ[0] ⟶ B'),
            HigherCat.IsWeakEquivalence Ψ₀ ∧
              Ψ₀ ≫ hoPullback.map (𝟙 E') (SSet.const β) (𝟙 B') (by simp) rfl =
                fixedEndIncl _ c₀ ≫ Ψ ∧
              ∀ (hk : pullback.fst g (SSet.const β : Δ[0] ⟶ B') ≫ ε.inv ≫ p = SSet.const c₀),
                hoPullback.lift
                  (a := pullback.fst g (SSet.const β) ≫ ε.inv ≫
                    hoPullback.lift (a := 𝟙 E) (b := p) (f := p) (g := 𝟙 B) (by simp))
                  (b := pullback.snd g (SSet.const β)) (f := hoPullback.snd p (𝟙 B))
                  (g := (SSet.const c₀ : Δ[0] ⟶ B))
                  (by rw [Category.assoc, Category.assoc, hoPullback.lift_snd, hk,
                    SSet.comp_const]) ≫ Ψ₀ =
                hoPullback.lift (pullback.condition (f := g) (g := SSet.const β)) := by
  obtain ⟨T, hT, hTi⟩ := exists_strictify g
  have := isFibrant_of_fibration g
  have hw : p ≫ δ.hom = ε.hom ≫ g := w.symm
  let M := hoPullback.map (f := p) (g := 𝟙 B) (f' := g) (g' := 𝟙 B') ε.hom δ.hom δ.hom hw
    ((Category.id_comp _).trans (Category.comp_id _).symm)
  have hMT : (M ≫ T) ≫ g = hoPullback.snd p (𝟙 B) ≫ δ.hom := by
    rw [Category.assoc, hT]
    exact hoPullback.map_snd _ _ _ _ _
  have := kanComplex_stdSimplex_zero.{u}
  have := kanComplex_hoPullback p (𝟙 B)
  have := kanComplex_hoPullback g (𝟙 B')
  have hTw : HigherCat.IsWeakEquivalence T :=
    IsWeakEquivalence.of_comp_left (isWeakEquivalence_hoPullback_lift_id g) (by
      rw [hTi]
      exact isWeakEquivalence_id _)
  have hM : HigherCat.IsWeakEquivalence (M ≫ T) :=
    (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_of_isIso ε.hom)
      (isWeakEquivalence_of_isIso δ.hom) (isWeakEquivalence_of_isIso δ.hom) hw _).comp hTw
  have hlift : hoPullback.lift (a := 𝟙 E) (b := p) (f := p) (g := 𝟙 B) (by simp) ≫ M =
      ε.hom ≫ hoPullback.lift (a := 𝟙 E') (b := g) (f := g) (g := 𝟙 B') (by simp) :=
    (hoPullback.lift_map _ _ _ _ _ _).trans ((hoPullback.lift_congr _
      ((Category.id_comp _).trans (Category.comp_id _).symm) hw).trans
      (hoPullback.comp_lift _ _).symm)
  refine ⟨hoPullback.map (M ≫ T) δ.hom δ.hom hMT.symm
    ((Category.id_comp _).trans (Category.comp_id _).symm), hoPullback.map_snd _ _ _ _ _,
    fun c₀ β hβ ↦ ?_⟩
  have hc : (SSet.const c₀ : (Δ[0] : SSet.{u}) ⟶ B) ≫ δ.hom = 𝟙 _ ≫ SSet.const β := by
    rw [SSet.const_comp, hβ, Category.id_comp]
  refine ⟨hoPullback.map (M ≫ T) (𝟙 _) δ.hom hMT.symm hc,
    isWeakEquivalence_hoPullback_map_of_isWeakEquivalence hM (isWeakEquivalence_id _)
      (isWeakEquivalence_of_isIso δ.hom) hMT.symm hc, ?_, fun hk ↦ ?_⟩
  · refine (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).trans
      (Eq.trans ?_ (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).symm)
    congr 1
    simpa using congrArg SSet.const hβ.symm
  · refine (hoPullback.lift_map _ _ _ _ _ _).trans (hoPullback.lift_congr _ ?_
      (Category.comp_id _))
    simp only [Category.assoc]
    rw [← Category.assoc (hoPullback.lift _) M T, hlift, Category.assoc, hTi, Category.comp_id,
      ε.inv_hom_id, Category.comp_id]

end FusionFieldTheory.RotationSphere
