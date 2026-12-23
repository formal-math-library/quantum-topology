/-
The stages of the search for matched bands of two levels.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.Band
import Canon.Lemmas.LowDimensionalTopology.MoveBound.TowerArith
import Canon.Lemmas.LowDimensionalTopology.Tower.PiecesOn
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.CornerLabels

/-!
# Matched bands from classes and annuli

Both levels are triangulated so that the frontiers correspond, with bounded classes that are equal
there and whose level is one circle on each of two tori, in the class of the fibre.  The bounded
surfaces of the two classes are then annuli with these rims, and a bounded map carries a band about
one to a band about the other.  The fibre may be chosen again: when the piece is a thickened torus
every primitive class is one.

## Main definitions

* `LowDimensionalTopology.Tower.IsBandTriangulation`, `LowDimensionalTopology.Tower.IsFrontierRelabelling`,
  `LowDimensionalTopology.Tower.IsBandClass`.

## Main results

* `LowDimensionalTopology.Tower.exists_seifert_bands`: matched bands, from the two stages.
-/

open Set Diagram NormalSurfaces
open Path.Homotopic.Quotient renaming mk → qmk
open FundamentalGroup (fromPath)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A list of at most `B` tetrahedra that `P` carries linearly and one to one onto `X`, with the
frontier a union of faces. -/
structure IsBandTriangulation (B : ℕ) (X : Set (EuclideanSpace ℝ (Fin 3)))
    (d : ℕ × List (List ℕ)) (P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) : Prop where
  isList : Manifold3.IsTetrahedronList d
  card_tetraList_le : (tetraList d).length ≤ B
  card_label_le : d.1 ≤ B
  injOn : InjOn P (Manifold3.tetrahedraSpace d)
  image_eq : P '' Manifold3.tetrahedraSpace d = X
  frontier_face : ∀ u ∈ Manifold3.tetrahedraSpace d, ∀ v ∈ Manifold3.tetrahedraSpace d,
    (∀ i, u i = 0 → v i = 0) → P u ∈ frontier X → P v ∈ frontier X

/-- The labels `σ` carry the faces in the frontier to those of the other list as `g` does. -/
def IsFrontierRelabelling (X : Set (EuclideanSpace ℝ (Fin 3)))
    (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) {d d' : ℕ × List (List ℕ)}
    (P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (P' : (Fin (d'.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (σ : Fin (d.1 + 1) → Fin (d'.1 + 1)) : Prop :=
  ∀ u ∈ Manifold3.tetrahedraSpace d, P u ∈ frontier X →
    InjOn σ {i | u i ≠ 0} ∧ (∑ i, u i • Pi.single (σ i) (1 : ℝ)) ∈ Manifold3.tetrahedraSpace d' ∧
      P' (∑ i, u i • Pi.single (σ i) 1) = g (P u)

/-- The bounded turns `z` along the edges: a cocycle that changes by at most one on a face in the
frontier, where its middle level is two circles `ρ` in the class of the fibre, on two tori. -/
structure IsBandClass (B : ℕ) (X : Set (EuclideanSpace ℝ (Fin 3)))
    (h : ∀ x : X, FundamentalGroup X x) (d : ℕ × List (List ℕ))
    (P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (z : Fin (d.1 + 1) → Fin (d.1 + 1) → ℤ)
    (ρ : Fin 2 → Circle → EuclideanSpace ℝ (Fin 3)) : Prop where
  abs_le : ∀ u v, |z u v| ≤ B
  cocycle : ∀ l ∈ d.2, ∀ u v w : Fin (d.1 + 1), (u : ℕ) ∈ l → (v : ℕ) ∈ l → (w : ℕ) ∈ l →
    z u v + z v w = z u w
  abs_frontier_le : ∀ u ∈ Manifold3.tetrahedraSpace d, P u ∈ frontier X →
    ∀ a b, u a ≠ 0 → u b ≠ 0 → |z a b| ≤ 1
  continuous : ∀ i, Continuous (ρ i)
  injective : ∀ i, Function.Injective (ρ i)
  rim_eq : {x | ∃ u ∈ Manifold3.tetrahedraSpace d, P u = x ∧ x ∈ frontier X ∧
    ∃ o, u o ≠ 0 ∧ |∑ v, u v * (z o v : ℝ)| = 1 / 2} = range (ρ 0) ∪ range (ρ 1)
  components_ne : connectedComponentIn (frontier X) (ρ 0 1) ≠
    connectedComponentIn (frontier X) (ρ 1 1)
  core : ∀ i, ∀ x : X, (x : EuclideanSpace ℝ (Fin 3)) = ρ i 1 → ∃ l : Path x x,
    (∀ s : unitInterval,
      (l s : EuclideanSpace ℝ (Fin 3)) = ρ i (Circle.exp (2 * Real.pi * (s : ℝ)))) ∧
    fromPath (qmk l) = h x

/-- A band triangulation stays one with a larger bound. -/
theorem IsBandTriangulation.mono {B B' : ℕ} {X : Set (EuclideanSpace ℝ (Fin 3))}
    {d : ℕ × List (List ℕ)} {P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hP : IsBandTriangulation B X d P) (hB : B ≤ B') : IsBandTriangulation B' X d P :=
  { hP with
    card_tetraList_le := hP.card_tetraList_le.trans hB
    card_label_le := hP.card_label_le.trans hB }

/-- A band class stays one with a larger bound. -/
theorem IsBandClass.mono {B B' : ℕ} {X : Set (EuclideanSpace ℝ (Fin 3))}
    {h : ∀ x : X, FundamentalGroup X x} {d : ℕ × List (List ℕ)}
    {P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
    {z : Fin (d.1 + 1) → Fin (d.1 + 1) → ℤ} {ρ : Fin 2 → Circle → EuclideanSpace ℝ (Fin 3)}
    (hz : IsBandClass B X h d P z ρ) (hB : B ≤ B') : IsBandClass B' X h d P z ρ :=
  { hz with abs_le := fun u v => (hz.abs_le u v).trans (Int.ofNat_le.2 hB) }

/-- **Matched bands from two stages.**  `hclass`: a fibre, chosen again, with matched triangulations
and matched classes.  `hbands`: matched classes have matched bands and a bounded map between
them. -/
theorem exists_seifert_bands {c₁ c₂ : ℕ}
    (hclass : ∀ (t N : ℕ) (X : Set (EuclideanSpace ℝ (Fin 3)))
      (h : ∀ x : X, FundamentalGroup X x) (X' : Set (EuclideanSpace ℝ (Fin 3)))
      (h' : ∀ x : X', FundamentalGroup X' x)
      (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      IsSeifertLevel t X h → IsSeifertLevel t X' h' → HasPiecesOn N g (frontier X) →
      IsSeifertMatched X h X' h' g → ¬ IsConnected (frontier X) →
      let B := iteratedExp c₁ (t + N + 10)
      ∃ h₂ h₂' d d' P P' σ z z' ρ, IsSeifertLevel t X h₂ ∧ IsSeifertLevel t X' h₂' ∧
        IsSeifertMatched X h₂ X' h₂' g ∧
        IsBandTriangulation B X d P ∧ IsBandTriangulation B X' d' P' ∧
        IsFrontierRelabelling X g P P' σ ∧ IsBandClass B X h₂ d P z ρ ∧
        IsBandClass B X' h₂' d' P' z' (fun i => g ∘ ρ i) ∧
        ∀ u ∈ Manifold3.tetrahedraSpace d, P u ∈ frontier X →
          ∀ a b, u a ≠ 0 → u b ≠ 0 → z' (σ a) (σ b) = z a b)
    (hbands : ∀ (t B : ℕ) (X : Set (EuclideanSpace ℝ (Fin 3)))
      (h : ∀ x : X, FundamentalGroup X x) (X' : Set (EuclideanSpace ℝ (Fin 3)))
      (h' : ∀ x : X', FundamentalGroup X' x)
      (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) d d' P P' σ z z' ρ,
      IsSeifertLevel t X h → IsSeifertLevel t X' h' → IsSeifertMatched X h X' h' g →
      IsBandTriangulation B X d P → IsBandTriangulation B X' d' P' →
      IsFrontierRelabelling X g P P' σ → IsBandClass B X h d P z ρ →
      IsBandClass B X' h' d' P' z' (fun i => g ∘ ρ i) →
      (∀ u ∈ Manifold3.tetrahedraSpace d, P u ∈ frontier X →
        ∀ a b, u a ≠ 0 → u b ≠ 0 → z' (σ a) (σ b) = z a b) →
      let B' := iteratedExp c₂ (B + 10)
      ∃ (β β' : Circle × ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
        (G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
        IsSeifertBand X h β ∧ IsSeifertBand X' h' β' ∧
        (∀ p ∈ seifertBandBox 2, (p.2.1 = 0 ∨ p.2.1 = 1) → g (β p) = β' p) ∧
        (∀ p ∈ seifertBandBox 1, G (β p) = β' p) ∧
        IsPolyhedronWith B' (seifertCut X β) ∧ IsPolyhedronWith B' (seifertCut X' β') ∧
        HasPiecesOn B' G (β '' seifertBandBox 1))
    (t N : ℕ) (X : Set (EuclideanSpace ℝ (Fin 3)))
    (h : ∀ x : X, FundamentalGroup X x) (X' : Set (EuclideanSpace ℝ (Fin 3)))
    (h' : ∀ x : X', FundamentalGroup X' x)
    (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hX : IsSeifertLevel t X h) (hX' : IsSeifertLevel t X' h')
    (hN : HasPiecesOn N g (frontier X)) (hm : IsSeifertMatched X h X' h' g)
    (hnc : ¬ IsConnected (frontier X)) :
    let B := iteratedExp (c₂ + (1 + c₁)) (t + N + 10)
    ∃ (h₂ : ∀ x : X, FundamentalGroup X x) (h₂' : ∀ x : X', FundamentalGroup X' x)
      (β β' : Circle × ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
      (G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      IsSeifertLevel t X h₂ ∧ IsSeifertLevel t X' h₂' ∧ IsSeifertMatched X h₂ X' h₂' g ∧
      IsSeifertBand X h₂ β ∧ IsSeifertBand X' h₂' β' ∧
      (∀ p ∈ seifertBandBox 2, (p.2.1 = 0 ∨ p.2.1 = 1) → g (β p) = β' p) ∧
      (∀ p ∈ seifertBandBox 1, G (β p) = β' p) ∧
      IsPolyhedronWith B (seifertCut X β) ∧ IsPolyhedronWith B (seifertCut X' β') ∧
      HasPiecesOn B G (β '' seifertBandBox 1) := by
  set x := t + N + 10 with hx
  obtain ⟨h₂, h₂', d, d', P, P', σ, z, z', ρ, hX₂, hX₂', hm₂, hT, hT', hσ, hz, hz', hzz⟩ :=
    hclass t N X h X' h' g hX hX' hN hm hnc
  set B₁ := iteratedExp c₁ x with hB₁
  obtain ⟨β, β', G, hb, hb', hends, hG, hP, hP', hGB⟩ := hbands t B₁ X h₂ X' h₂' g d d' P P' σ z z'
    ρ hX₂ hX₂' hm₂ hT hT' hσ hz hz' hzz
  have hle : iteratedExp c₂ (B₁ + 10) ≤ iteratedExp (c₂ + (1 + c₁)) x := by
    rw [iteratedExp_add, add_comm 1 c₁]
    have := two_mul_iteratedExp_le c₁ (x := x) (by omega)
    have := self_le_iteratedExp c₁ x
    exact iteratedExp_mono_right c₂ (by omega)
  exact ⟨h₂, h₂', β, β', G, hX₂, hX₂', hm₂, hb, hb', hends, hG, hP.mono hle, hP'.mono hle,
    hGB.mono hle⟩

end LowDimensionalTopology.Tower
