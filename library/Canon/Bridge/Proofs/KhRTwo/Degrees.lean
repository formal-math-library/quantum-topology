/-
Maps of labelled states that raise the quantum degree.
-/
import Canon.Bridge.Proofs.KhRTwo.Carried
import Canon.Bridge.Proofs.KhRTwo.OneInteger

/-!
# Maps that raise the degree

A foam map of degree `d` is carried over to a map of labelled states that raises the quantum degree
by `-d`.  A map of the states of one link to themselves that keeps what lies outside a disc with at
most one crossing is zero if it raises the degree: there is no room above the labelling by `1`.

## Main definitions

* `KhRTwo.RaisesDegree`: the map raises the quantum degree and keeps the homological one.

## Main results

* `KhRTwo.raisesDegree_carry`: the degree of a carried map;
* `KhRTwo.KeepsOutside.eq_zero`: maps that keep all but one crossing and raise the degree vanish.
-/

noncomputable section

open FoamCat
open Canon Canon.LinkHomology

namespace KhRTwo

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- The map keeps the homological degree of labelled states and raises the quantum degree by
`s`. -/
def RaisesDegree (Z W : Canon.DrawnDiagram) (s : ℤ)
    (G : Chains ℤ Z.diagram →ₗ[ℤ] Chains ℤ W.diagram) : Prop :=
  ∀ v g', G v g' ≠ 0 → ∃ g, v g ≠ 0 ∧ g.homologicalDegree = g'.homologicalDegree ∧
    g.quantumDegree + s = g'.quantumDegree

variable {Z W V : Canon.DrawnDiagram} {s t : ℤ} {S : Set (ℝ × ℝ)}

/-- The degrees of a composite add up. -/
theorem RaisesDegree.comp {G : Chains ℤ W.diagram →ₗ[ℤ] Chains ℤ V.diagram}
    {F : Chains ℤ Z.diagram →ₗ[ℤ] Chains ℤ W.diagram} (hG : RaisesDegree W V t G)
    (hF : RaisesDegree Z W s F) : RaisesDegree Z V (s + t) (G ∘ₗ F) := fun v g'' hv => by
  obtain ⟨g', hg', h₁, h₂⟩ := hG _ _ hv
  obtain ⟨g, hg, h₃, h₄⟩ := hF _ _ hg'
  exact ⟨g, hg, h₃.trans h₁, by omega⟩

/-- **The degree of a carried map.** -/
theorem raisesDegree_carry {X Y : DrawnLink} {φ : ∀ i, X.diagram.Chain 2 ℤ i →+ MirrorChains X}
    {φ' : ∀ i, Y.diagram.Chain 2 ℤ i →+ MirrorChains Y} (h : IsComparison X φ)
    (h' : IsComparison Y φ') {d : ℤ} (f : GradedChainMap 2 X.diagram Y.diagram d) :
    RaisesDegree (mirrorDrawn X) (mirrorDrawn Y) (-d) (carry h φ' f.toFun) := fun _ _ hv =>
  exists_of_carry_apply_ne_zero h h' f.shifts hv

/-- Among the labellings of a state that by `1` has the highest degree. -/
theorem bracketDegree_le_ones {D : Canon.UnorientedDiagram} {B : Finset (Fin D.numCrossings)}
    (y : D.Circle B → KhovanovLabel) : KhovanovGenerator.bracketDegree (D := D) ⟨B, y⟩ ≤
      KhovanovGenerator.bracketDegree (D := D) ⟨B, fun _ => .one⟩ :=
  add_le_add_left (Finset.sum_le_sum fun C _ => by
    show (y C).degree ≤ KhovanovLabel.degree .one
    cases y C <;> decide) _

/-- **No room above.**  A map that keeps all but one crossing and raises the degree is zero. -/
theorem KeepsOutside.eq_zero {E : Chains ℤ Z.diagram →ₗ[ℤ] Chains ℤ Z.diagram}
    (hE : KeepsOutside Z Z id S E)
    (hcross : ∀ x x', Z.drawing.crossingPoint x ∉ S → Z.drawing.crossingPoint x' ∉ S → x = x')
    (hover : ∀ q, ∃ y ∈ S, IsOver Z q y) (hs : 0 < s) (hdeg : RaisesDegree Z Z s E) : E = 0 := by
  refine linearMap_ext_pointDot (fun q => pointDot ℤ Z.diagram q) (fun q => ?_) (fun q => by simp)
    fun B => funext fun g' => ?_
  · obtain ⟨y, hy, hq⟩ := hover q
    exact LinearMap.ext fun v => hE.pointDot_apply hy hq v
  · by_contra h0
    have hone : ∀ g, onesChain ℤ Z.diagram B g ≠ 0 → g = ⟨B, fun _ => .one⟩ := fun g hg => by
      by_contra h
      exact hg (Pi.single_eq_of_ne h _)
    obtain ⟨g, hg, hst⟩ := hE.state _ _ h0
    obtain ⟨g₁, hg₁, hhom, hdg⟩ := hdeg _ _ h0
    obtain rfl := hone g hg
    obtain rfl := hone g₁ hg₁
    obtain ⟨B', y⟩ := g'
    obtain rfl : B = B' := eq_of_card_eq (fun c hc => hst c c hc rfl) hcross (by
      simpa [KhovanovGenerator.homologicalDegree, KhovanovGenerator.bracketHeight] using hhom)
    have := bracketDegree_le_ones y
    simp only [KhovanovGenerator.quantumDegree] at hdg
    omega

end KhRTwo

end
