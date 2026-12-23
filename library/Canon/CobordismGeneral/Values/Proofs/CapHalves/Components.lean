import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CapBase

/-!
# Chosen components of the halves

Homotopic maps into chosen components are equivalences together. So, when theories on one half
are chosen components of the pairs of a theory on the overlap and a cap, read up to homotopy on an
equivalent cospan, they are the corresponding components of the fibre product of the overlap and a
side.

## Main results

* `CobordismGeneral.Values.exists_isWeakEquivalence_componentsLift_of_isHomotopic`
* `CobordismGeneral.Values.exists_isWeakEquivalence_sideComponents`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open Canon (componentsSubcomplex componentsLift)

noncomputable section

namespace CobordismGeneral.Values

variable {A Y : SSet.{0}} [SSet.KanComplex Y]

/-- A map homotopic to a weak equivalence onto chosen components is one too. -/
theorem exists_isWeakEquivalence_componentsLift_of_isHomotopic {T : Set (SSet.π₀ Y)}
    {f g : A ⟶ Y} (h : Canon.IsHomotopic f g)
    (hg : ∃ hT, Canon.IsWeakEquivalence (componentsLift T g hT)) :
    ∃ hT, Canon.IsWeakEquivalence (componentsLift T f hT) := by
  obtain ⟨hgT, hwe⟩ := hg
  have hfT : ∀ z, SSet.π₀.mk (f.app (op ⦋0⦌) z) ∈ T := fun z ↦ by
    rw [h.π₀_mk_eq z]
    exact hgT z
  obtain ⟨H, h₀, h₁⟩ := h.exists_homotopy
  have hHT : ∀ z, SSet.π₀.mk (H.app (op ⦋0⦌) z) ∈ T := fun z ↦ by
    rw [Canon.π₀_mk_homotopy H z, h₀]
    exact hfT _
  refine ⟨hfT, hwe.congr_isHomotopic (Canon.IsHomotopic.of_homotopy (componentsLift T H hHT)
    ((cancel_mono (componentsSubcomplex Y T).ι).1 ?_)
    ((cancel_mono (componentsSubcomplex Y T).ι).1 ?_)).symm⟩
  · rw [Category.assoc, Canon.componentsLift_ι, Canon.componentsLift_ι, h₀]
  · rw [Category.assoc, Canon.componentsLift_ι, Canon.componentsLift_ι, h₁]

variable {MV MW ME M₀ A B S : SSet.{0}} [SSet.KanComplex MW] [SSet.KanComplex M₀]
  [SSet.KanComplex A] [SSet.KanComplex S]

/-- **A half from the pairs of one dimension less.** Let the overlap with a side be equivalent to
the pairs of a theory `A` and a cap `B` agreeing on their boundary `S`, and let the theories `MV`
on a half be, up to homotopy, the components `U` of these pairs. Then they are the components of
the overlap with a side which the equivalence sends into `U`. -/
theorem exists_isWeakEquivalence_sideComponents {w : MW ⟶ M₀} {e : ME ⟶ M₀} [Fibration e]
    {v : A ⟶ S} {p : B ⟶ S} [Fibration p] {cE : MW ⟶ A} {bR : ME ⟶ B} {q : M₀ ⟶ S}
    (hwq : w ≫ q = cE ≫ v) (heq : e ≫ q = bR ≫ p) (hcE : Canon.IsWeakEquivalence cE)
    (hbR : Canon.IsWeakEquivalence bR) (hq : Canon.IsWeakEquivalence q)
    (U : Set (SSet.π₀ (pullback v p : SSet.{0})))
    {t : MV ⟶ pullback w e} {ρ : MV ⟶ pullback v p}
    (hρ : ∃ h, Canon.IsWeakEquivalence (componentsLift U ρ h))
    (htρ : Canon.IsHomotopic (t ≫ pullback.map w e v p cE bR q hwq heq) ρ) :
    ∃ h, Canon.IsWeakEquivalence
      (componentsLift (SSet.mapπ₀ (pullback.map w e v p cE bR q hwq heq) ⁻¹' U) t h) := by
  have := Canon.fibration_pullback_fst w e
  have := Canon.fibration_pullback_fst v p
  have : SSet.KanComplex (pullback w e) := isFibrant_of_fibration (pullback.fst w e)
  have : SSet.KanComplex (pullback v p) := isFibrant_of_fibration (pullback.fst v p)
  let κ := pullback.map w e v p cE bR q hwq heq
  have hκ : Canon.IsWeakEquivalence κ :=
    CobordismLow.Slices.isWeakEquivalence_pullback_map_flip hwq heq hcE hbR hq
  obtain ⟨hT, hwe⟩ := exists_isWeakEquivalence_componentsLift_of_isHomotopic htρ hρ
  exact ⟨fun z ↦ (by rw [Set.mem_preimage, SSet.mapπ₀_mk]; exact hT z),
    CobordismLow.Slices.isWeakEquivalence_componentsLift_preimage hκ t rfl hwe _⟩

end CobordismGeneral.Values
