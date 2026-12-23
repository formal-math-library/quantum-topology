import Canon.Lemmas.BordismPresentation.StringNet.Normal.LocalStep
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Realise.Margin
import Canon.Lemmas.BordismPresentation.StringNet.Normal.SideWindow

/-!
# Windows at the two sides of an edge

Finitely many graphs have windows at an edge when, over all but finitely many pairs of abscissae,
the rectangles in the kite above and below the band change the lines of the two sides by their
morphisms, and the readings of all polygons are common values followed by these morphisms.

## Main definition and result

* `BordismPresentation.StringNets.HasWindows`: the graphs have windows at an edge.
* `BordismPresentation.StringNets.HasWindows.flip`, `subset_kite_flip`: the reversed dart.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Autonomous
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u t w

section Kite

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {Δ : CellDecomposition σ M base}

/-- A rectangle in a kite is one in the kite of the reversed dart. -/
theorem subset_kite_flip {K : Set S} {d : D} {a b h : ℝ}
    (hbox : Ioo a b ×ℂ Ioo (-h) h ⊆ edgeRhombus)
    (hK : K ⊆ edgeKite Δ d '' (Ioo a b ×ℂ Ioo (-h) h)) :
    K ⊆ edgeKite Δ (M.flip d) '' (Ioo (1 - b) (1 - a) ×ℂ Ioo (-h) h) := by
  refine hK.trans ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := id hz
  exact ⟨1 - z, ⟨⟨by simp; linarith, by simp; linarith⟩, by simp; linarith, by simp; linarith⟩,
    (edgeKite_flip_sub Δ d (hbox hz)).symm⟩

end Kite

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {Δ : CellDecomposition σ M base}
  {ι : Type w}

/-- The graphs have windows at the edge of the dart `d`, between heights over `h` and abscissae
beyond `a` and `b`. -/
def HasWindows (Δ : CellDecomposition σ M base) (η : ℝ) (G : ι → GraphData C S)
    (Wc : ι → D → List (C × Bool)) (d : D) (a b h δ : ℝ) : Prop :=
  ∃ w ∈ Ioo h (h + δ), ∃ w' ∈ Ioo h (h + δ), ∃ P P' : ℝ → ℝ → Prop,
    (∀ᶠ A in cofinite, ∀ᶠ B in cofinite, P A B) ∧
    (∀ᶠ A in cofinite, ∀ᶠ B in cofinite, P' A B) ∧
    ∀ A B, kiteAbscissa η A ∈ Ioo (a - δ) a → kiteAbscissa η B ∈ Ioo b (b + δ) → P A B →
      P' (1 - B) (1 - A) →
      ∃ (bl br X₂ τ X₁' bl' br' Y₂ β Y₁' : List (C × Bool)) (T T' : ι → List (C × Bool))
        (cp : ∀ i, 𝟙_ C ⟶ lineObj (oppositeLine (T i) ++ (X₂ ++ (τ ++ X₁'))))
        (cq : ∀ i, 𝟙_ C ⟶ lineObj (oppositeLine (T' i) ++ (Y₂ ++ (β ++ Y₁'))))
        (eb : ∀ i, Wc i d = bl ++ (oppositeLine (T i) ++ br))
        (eb' : ∀ i, Wc i (M.flip d) = bl' ++ (oppositeLine (T' i) ++ br')),
        (∀ i, IsSquareValue (G i) (kiteFrame Δ η d ∘ rectMap A B η w)
            (oppositeLine (T i)) X₂ τ X₁' (cp i) ∧
          IsSquareValue (G i) (kiteFrame Δ η (M.flip d) ∘ rectMap (1 - B) (1 - A) η w')
            (oppositeLine (T' i)) Y₂ β Y₁' (cq i) ∧
          bl.length = {u ∈ Ioo (0 : ℝ) 1 | kiteFrame Δ η d ⟨A * u, η⟩ ∈ (G i).support}.ncard ∧
          bl'.length = {u ∈ Ioo (0 : ℝ) 1 |
            kiteFrame Δ η (M.flip d) ⟨(1 - B) * u, η⟩ ∈ (G i).support}.ncard) ∧
        ∀ W' : D → List (C × Bool),
          W' d = bl ++ (oppositeLine (X₂ ++ (τ ++ X₁')) ++ br) →
          W' (M.flip d) = bl' ++ (oppositeLine (Y₂ ++ (β ++ Y₁')) ++ br') →
          (∀ i x, x ≠ d → x ≠ M.flip d → W' x = Wc i x) →
          ∃ ν : ∀ f, 𝟙_ C ⟶ lineObj ((_root_.StringNet.walk M (base.1 f)).flatMap W'),
            ∀ i (g : ∀ x, lineObj (W' x) ⟶ lineObj (Wc i x)),
              (∀ x, x ≠ d → x ≠ M.flip d →
                ∃ e : W' x = Wc i x, g x = (castIso lineLetter e).hom) →
              HEq (g d) (inWord (o := lineLetter)
                (L := bl ++ (oppositeLine (X₂ ++ (τ ++ X₁')) ++ br))
                (L' := Wc i d) bl br rfl (eb i) (windowMate (cp i))) →
              HEq (g (M.flip d)) (inWord (o := lineLetter)
                (L := bl' ++ (oppositeLine (Y₂ ++ (β ++ Y₁')) ++ br')) (L' := Wc i (M.flip d))
                bl' br' rfl (eb' i) (windowMate (cq i))) →
              ∀ f, ∃ φ, IsFaceValue (G i) (faceDisc Δ η f)
                  ((_root_.StringNet.walk M (base.1 f)).flatMap (Wc i)) φ ∧
                φ = ν f ≫ blockLift g (_root_.StringNet.walk M (base.1 f))

/-- **Windows do not depend on the dart of the edge.** -/
theorem HasWindows.flip {η a b h δ : ℝ} {G : ι → GraphData C S} {Wc : ι → D → List (C × Bool)}
    {d : D} (H : HasWindows Δ η G Wc d a b h δ) :
    HasWindows Δ η G Wc (M.flip d) (1 - b) (1 - a) h δ := by
  obtain ⟨w, hw, w', hw', P, P', hP, hP', H⟩ := H
  refine ⟨w', hw', w, hw, P', P, hP', hP, fun A B hA hB hPA hPB => ?_⟩
  have e : ∀ x, kiteAbscissa η (1 - x) = 1 - kiteAbscissa η x := fun x => by
    simp only [kiteAbscissa]
    ring
  have hA' : kiteAbscissa η (1 - B) ∈ Ioo (a - δ) a := by
    rw [e]
    exact ⟨by linarith [hB.2], by linarith [hB.1]⟩
  have hB' : kiteAbscissa η (1 - A) ∈ Ioo b (b + δ) := by
    rw [e]
    exact ⟨by linarith [hA.2], by linarith [hA.1]⟩
  obtain ⟨bl, br, X₂, τ, X₁', bl', br', Y₂, β, Y₁', T, T', cp, cq, eb, eb', Hv, Hf⟩ :=
    H (1 - B) (1 - A) hA' hB' hPB (by rwa [sub_sub_cancel, sub_sub_cancel])
  simp only [sub_sub_cancel] at Hv
  revert eb eb' Hv Hf
  generalize hd' : M.flip d = d'
  obtain rfl : M.flip d' = d := hd' ▸ M.flip_flip d
  intro eb eb' Hf Hv
  exact ⟨bl', br', Y₂, β, Y₁', bl, br, X₂, τ, X₁', T', T, cq, cp, eb', eb,
    fun i => ⟨(Hv i).2.1, (Hv i).1, (Hv i).2.2.2, (Hv i).2.2.1⟩,
    fun W' h₁ h₂ h₃ => (Hf W' h₂ h₁ fun i x k₁ k₂ => h₃ i x k₂ k₁).imp fun ν hν i g g₁ g₂ g₃ =>
      hν i g (fun x k₁ k₂ => g₁ x k₂ k₁) g₃ g₂⟩

end BordismPresentation.StringNets
