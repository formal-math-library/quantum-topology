/-
The admissible colourings of a uni-trivalent graph by the simple objects of quantum `sl₂`.
-/
import Canon.DGGPR.SpineHandlebody
import Canon.Lemmas.FurtherTheory.HandlebodySpine.FusionTriple

/-!
# Admissible colourings for quantum `sl₂`

A colouring of a graph in a handlebody is admissible when there is a non-zero morphism at every
vertex.  For a uni-trivalent graph and the simple objects `W_0, …, W_K` of quantum `sl₂` this is the
rule for colours at a level: the three colours at a vertex have an even sum, which is at most `2 K`,
and obey the triangle inequalities.

## Main result

* `DGGPR.DecoratedCobordism.mem_admissibleColourings_quantumSl2_iff`.
-/

open BordismB CategoryTheory MonoidalCategory QuantumSl2 QuantumSl2.VerlindeCat

noncomputable section

namespace DGGPR.DecoratedCobordism

variable {k : Type} [Field k] {s : kˣ} {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hs : IsPrimitiveRoot ((s : k) ^ 4) ℓ)
  [RightRigidCategory (VerlindeCat s)]

/-- **The admissible colourings for quantum `sl₂`.**  Let three edges meet at every vertex of the
graph of `M`.  A colouring `c` of its edges by the simple objects `W_0, …, W_K` is admissible
exactly when it extends the colours of the marked points and, at every vertex, the colours of the
three edges have an even sum, obey the triangle inequalities and add up to at most `2 K`. -/
theorem mem_admissibleColourings_quantumSl2_iff {K : ℕ} (hK : K + 2 = ℓ)
    {S : DecoratedSurface (VerlindeCat s)} {M : DecoratedCobordism DecoratedSurface.empty S}
    (hM : ∀ v, M.graph.diagram.graph.legs v false = [] ∧
      (M.graph.diagram.graph.legs v true).length = 3)
    (c : Fin M.graph.diagram.graph.ribbons → Fin (K + 1)) :
    c ∈ M.admissibleColourings (fun i : Fin (K + 1) => weylSeq hℓ hs i) ↔
      (∀ b, M.graph.diagram.graph.IsFree b →
        weylSeq hℓ hs (c b.1) = M.graph.diagram.colouring.ribbon b.1) ∧
      ∀ v b₁ b₂ b₃, M.graph.diagram.graph.legs v true = [b₁, b₂, b₃] →
        Even (c b₁.1 + c b₂.1 + c b₃.1 : ℕ) ∧
          (c b₁.1 : ℕ) ≤ c b₂.1 + c b₃.1 ∧ (c b₂.1 : ℕ) ≤ c b₁.1 + c b₃.1 ∧
          (c b₃.1 : ℕ) ≤ c b₁.1 + c b₂.1 ∧ (c b₁.1 + c b₂.1 + c b₃.1 : ℕ) ≤ 2 * K := by
  refine and_congr_right fun _ => forall_congr' fun v => ?_
  have hleg : ∀ b, Nonempty (M.graph.diagram.graph.legColour
      (fun r => (weylSeq hℓ hs (c r) : VerlindeCat s)) false b ≅ weylSeq hℓ hs (c b.1)) := by
    intro b
    unfold RibbonGraphB.legColour
    split_ifs
    · exact ⟨Iso.refl _⟩
    · exact FurtherTheory.HandlebodySpine.nonempty_rightDual_weylSeq_iso hℓ hs K hK _ (by omega)
  obtain ⟨b₁, b₂, b₃, hb⟩ := List.length_eq_three.1 (hM v).2
  obtain ⟨e₁⟩ := hleg b₁
  obtain ⟨e₂⟩ := hleg b₂
  obtain ⟨e₃⟩ := hleg b₃
  rw [RibbonGraphB.baseColour, RibbonGraphB.baseColour, (hM v).1, hb]
  refine (((Linear.homCongr k (Iso.refl (𝟙_ (VerlindeCat s)))
      (e₁ ⊗ᵢ (e₂ ⊗ᵢ e₃))).toEquiv.nontrivial_congr.trans (nontrivial_iff_exists_ne 0)).trans
    (FurtherTheory.HandlebodySpine.exists_unit_hom_ne_zero_iff hℓ hs K hK (c b₁.1) (c b₂.1)
      (c b₃.1) (by omega) (by omega) (by omega))).trans ⟨fun h b₁' b₂' b₃' h' => ?_, fun h => ?_⟩
  · simp only [List.cons.injEq, and_true] at h'
    obtain ⟨rfl, rfl, rfl⟩ := h'
    tauto
  · have := h b₁ b₂ b₃ rfl
    tauto

end DGGPR.DecoratedCobordism

end
