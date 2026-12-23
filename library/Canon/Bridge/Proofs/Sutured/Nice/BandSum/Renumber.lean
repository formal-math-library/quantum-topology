/-
Systems of curves with the same circles up to numbering.
-/
import Canon.Bridge.Proofs.Sutured.Nice.StageSystem
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.DartTransfer

/-!
# Renumbered systems of curves

The map of a system of curves with fixed lines knows the circles only as sets, and the base points
only through the regions that have one.  So two systems with the same circles in another order and
the same marked regions have isomorphic maps.

## Main results

* `Sutured.Nice.nonempty_renumberIso`.
-/

noncomputable section

open Set Filter Function Topology Canon.Floer.Heegaard
open Canon.Floer.Heegaard.CurveSystem (dartRegion dartChart)
open scoped Manifold ContDiff

namespace Sutured.Nice

attribute [local implicit_reducible] CurveSystem.CurveFrame.toSquareMap

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {m k : ℕ} {n l : ℕ} {H : CurveSystem S m k}
  {H₁ : CurveSystem S n l} {o : Canon.ManifoldOrientation (𝓡 2) S}
  (G : H.CurveFrame o) (G₁ : H₁.CurveFrame o) (ρ : Bool → Fin m ≃ Fin n)
  (hcirc : ∀ a i, H.circle a i = H₁.circle a (ρ a i))

omit [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  [TopologicalSpace S] in
include hcirc in
/-- The two systems have the same unions. -/
theorem circleUnion_renumber (a : Bool) : H.circleUnion a = H₁.circleUnion a :=
  (iUnion_congr (hcirc a)).trans ((ρ a).surjective.iUnion_comp fun i => H₁.circle a i)

omit [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  [TopologicalSpace S] in
include hcirc in
/-- The two systems have the same crossings. -/
theorem crossings_renumber : H.crossings = H₁.crossings := by
  show H.circleUnion true ∩ H.circleUnion false = H₁.circleUnion true ∩ H₁.circleUnion false
  rw [circleUnion_renumber ρ hcirc, circleUnion_renumber ρ hcirc]

/-- The bands of the renumbered system. -/
def renumberFrame : H.CurveFrame o where
  isTransverse := G.isTransverse
  band a i := G₁.band a (ρ a i)
  isOrientedBand a _ := G₁.isOrientedBand a _
  range_core a i := (G₁.range_core a _).trans (hcirc a i).symm
  disjoint := G.disjoint

include hcirc in
omit [T2Space S] in
/-- The times are the same. -/
theorem times_renumber (a : Bool) (i : Fin m) :
    (renumberFrame G G₁ ρ hcirc).times a i = G₁.times a (ρ a i) := by
  ext t
  show G₁.core a (ρ a i) t ∈ H.crossings ↔ G₁.core a (ρ a i) t ∈ H₁.crossings
  rw [crossings_renumber ρ hcirc]

omit [T2Space S] in
/-- A dart has a counterpart with the same names on either circle through it. -/
theorem exists_renumberDart (d : H.Dart) : ∃ D : H₁.Dart, ∀ a i t σ v,
    (renumberFrame G G₁ ρ hcirc).DartAt a i t σ v d → G₁.DartAt a (ρ a i) t σ v D := by
  set G' := renumberFrame G G₁ ρ hcirc
  obtain ⟨j, τ, α, w, hd⟩ := G'.exists_dartAt true d
  have hτ : τ ∈ G₁.times true (ρ true j) := times_renumber G G₁ ρ hcirc true j ▸ hd.mem_times
  obtain ⟨s, hs⟩ := G₁.exists_sign true (ρ true j) hτ
  refine ⟨(⟨_, hτ⟩, CurveSystem.quad true (s == α) (s == w)), fun a i t σ v h => ?_⟩
  have hp : G₁.core true (ρ true j) τ = d.1 := hd.1.symm
  have hp' : G₁.core a (ρ a i) t = d.1 := h.1.symm
  have hc := (dartChart G'.isTransverse d.1).isAxesAt
  have hc₁ : H₁.IsAxesAt o (dartChart G'.isTransverse d.1).chart (d.1 : S) :=
    ⟨hc.isPositive, hc.mem_source, hc.apply_eq_zero, fun b =>
      circleUnion_renumber ρ hcirc b ▸ hc.eventually_iff b⟩
  obtain ⟨εj, hεj⟩ := CurveSystem.CurveFrame.exists_axisSign (F := G₁) (a := true)
    (i := ρ true j) (t := τ) (by rw [hp]; exact hc₁)
  obtain ⟨εi, hεi⟩ := CurveSystem.CurveFrame.exists_axisSign (F := G₁) (a := a)
    (i := ρ a i) (t := t) (by rw [hp']; exact hc₁)
  exact (hs α w).dartAt_of_quad_eq hc₁ hp hp' hεj hεi (hd.quad_eq h hc hp hεj hεi)

/-- The counterpart of a dart. -/
def renumberDart (d : H.Dart) : H₁.Dart := (exists_renumberDart G G₁ ρ hcirc d).choose

omit [T2Space S] in
/-- The counterpart has the same names. -/
theorem dartAt_renumberDart {a : Bool} {i : Fin m} {t : ℝ} {σ v : Bool} {d : H.Dart}
    (h : (renumberFrame G G₁ ρ hcirc).DartAt a i t σ v d) :
    G₁.DartAt a (ρ a i) t σ v (renumberDart G G₁ ρ hcirc d) :=
  (exists_renumberDart G G₁ ρ hcirc d).choose_spec a i t σ v h

omit [T2Space S] in
/-- Each dart is the counterpart of one dart. -/
theorem bijective_renumberDart : Bijective (renumberDart G G₁ ρ hcirc) := by
  set G' := renumberFrame G G₁ ρ hcirc
  refine ⟨fun d d' he => ?_, fun D => ?_⟩
  · obtain ⟨i, t, σ, v, h⟩ := G'.exists_dartAt true d
    obtain ⟨i', t', σ', v', h'⟩ := G'.exists_dartAt true d'
    obtain ⟨hi, rfl, rfl, p, rfl⟩ := (dartAt_renumberDart G G₁ ρ hcirc h).rep_eq
      (he ▸ dartAt_renumberDart G G₁ ρ hcirc h')
    obtain rfl := (ρ true).injective hi
    exact (h.add_int p).eq h'
  · obtain ⟨i, t, σ, v, h⟩ := G₁.exists_dartAt true D
    obtain ⟨i, rfl⟩ := (ρ true).surjective i
    obtain ⟨s, hs⟩ := G'.exists_sign true i (times_renumber G G₁ ρ hcirc true i ▸ h.mem_times)
    exact ⟨_, (dartAt_renumberDart G G₁ ρ hcirc (hs σ v)).eq h⟩

/-- The edges are kept. -/
theorem edgeStep_renumberDart (a : Bool) (d : H.Dart) :
    G₁.edgeStep a (renumberDart G G₁ ρ hcirc d) =
      renumberDart G G₁ ρ hcirc ((renumberFrame G G₁ ρ hcirc).edgeStep a d) := by
  obtain ⟨i, t, t', σ, v, hlt, hfree, h, h'⟩ := CurveSystem.CurveFrame.joined_edgeStep
    (F := renumberFrame G G₁ ρ hcirc) a d
  exact CurveSystem.CurveFrame.edgeStep_eq ⟨ρ a i, t, t', σ, v, hlt, fun x h1 h2 =>
    times_renumber G G₁ ρ hcirc a i ▸ hfree x h1 h2, dartAt_renumberDart G G₁ ρ hcirc h,
    dartAt_renumberDart G G₁ ρ hcirc h'⟩

omit [T2Space S] in
/-- The axes are kept. -/
theorem flipDart_renumberDart (a : Bool) (d : H.Dart) :
    H₁.flipDart a (renumberDart G G₁ ρ hcirc d) =
      renumberDart G G₁ ρ hcirc (H.flipDart a d) := by
  obtain ⟨i, t, σ, v, h⟩ := (renumberFrame G G₁ ρ hcirc).exists_dartAt a d
  exact (dartAt_renumberDart G G₁ ρ hcirc h).flip_side.eq
    (dartAt_renumberDart G G₁ ρ hcirc h.flip_side)

omit [T2Space S] in
/-- The regions are kept. -/
theorem regionSet_renumberDart (d : H.Dart) :
    H₁.regionSet (dartRegion G₁.isTransverse (renumberDart G G₁ ρ hcirc d)) =
      H.regionSet (dartRegion G.isTransverse d) := by
  obtain ⟨i, t, σ, v, h⟩ := (renumberFrame G G₁ ρ hcirc).exists_dartAt true d
  obtain ⟨u, ⟨hu, hu₁⟩, hpos⟩ := (((CurveSystem.CurveFrame.tendsto_sgn_mul σ).eventually
    (h.eventually_sideMem.and (dartAt_renumberDart G G₁ ρ hcirc h).eventually_sideMem)).and
      (CurveSystem.CurveFrame.eventually_sgn_mul_pos σ)).exists
  obtain ⟨w, hw, hw₁⟩ := ((hu hpos).and (hu₁ hpos)).exists
  have hc : H₁.complement = H.complement := by
    show (H₁.circleUnion true ∪ H₁.circleUnion false)ᶜ = (H.circleUnion true ∪ H.circleUnion false)ᶜ
    rw [circleUnion_renumber ρ hcirc, circleUnion_renumber ρ hcirc]
  rw [CurveSystem.regionSet_eq_connectedComponentIn hw₁, hc]
  exact (CurveSystem.regionSet_eq_connectedComponentIn hw).symm

/-- **Renumbering the circles does not change the map.** -/
theorem nonempty_renumberIso {H : CurveSystem S m k} {H₁ : CurveSystem S n l}
    (G : H.CurveFrame o) (G₁ : H₁.CurveFrame o) (ρ : Bool → Fin m ≃ Fin n)
    (hcirc : ∀ a i, H.circle a i = H₁.circle a (ρ a i)) (P : Set S → Prop)
    (hP : ∀ d, (∃ j, H.base j ∈ H.regionSet (dartRegion G.isTransverse d)) ↔
      P (H.regionSet (dartRegion G.isTransverse d)))
    (hP₁ : ∀ d, (∃ j, H₁.base j ∈ H₁.regionSet (dartRegion G₁.isTransverse d)) ↔
      P (H₁.regionSet (dartRegion G₁.isTransverse d))) (A B : S → Prop) :
    Nonempty (LineMap.Iso ⟨G.toSquareMap, fun d => A d.1, fun d => B d.1⟩
      ⟨G₁.toSquareMap, fun d => A d.1, fun d => B d.1⟩) := by
  set G' := renumberFrame G G₁ ρ hcirc
  have hcoe : ∀ d, ((renumberDart G G₁ ρ hcirc d).1 : S) = d.1 := fun d => by
    obtain ⟨i, t, σ, v, h⟩ := G'.exists_dartAt true d
    exact (dartAt_renumberDart G G₁ ρ hcirc h).1.trans h.1.symm
  refine ⟨(frameIso G G' (fun _ => Iff.rfl) fun _ => Iff.rfl).trans
    { toEquiv := Equiv.ofBijective _ (bijective_renumberDart G G₁ ρ hcirc)
      sA := fun d => edgeStep_renumberDart G G₁ ρ hcirc true d
      sB := fun d => edgeStep_renumberDart G G₁ ρ hcirc false d
      fA := fun d => flipDart_renumberDart G G₁ ρ hcirc true d
      fB := fun d => flipDart_renumberDart G G₁ ρ hcirc false d
      parity := fun d => ?_
      marked := fun d => ?_
      fixedA := fun d => iff_of_eq (congrArg A (hcoe d))
      fixedB := fun d => iff_of_eq (congrArg B (hcoe d)) }⟩
  · obtain ⟨i, t, σ, v, h⟩ := G'.exists_dartAt true d
    show decide ((renumberDart G G₁ ρ hcirc d).2.val % 2 = 1) = decide (d.2.val % 2 = 1)
    rw [(dartAt_renumberDart G G₁ ρ hcirc h).parity, h.parity]
  · show (∃ j, H₁.base j ∈
        H₁.regionSet (dartRegion G₁.isTransverse (renumberDart G G₁ ρ hcirc d))) ↔
      ∃ j, H.base j ∈ H.regionSet (dartRegion G.isTransverse d)
    rw [hP₁, hP, regionSet_renumberDart G G₁ ρ hcirc]

end Sutured.Nice

end
