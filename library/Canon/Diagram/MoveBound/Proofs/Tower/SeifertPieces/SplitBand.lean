/-
A band of the outer level of a split.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.SplitPieces
import Canon.Lemmas.LowDimensionalTopology.MoveBound.TowerArith

/-!
# A band of the outer level of a split

A level is matched with itself by the identity, so the outer level of a split has a band of
bounded size for a fibre chosen again.  That fibre is the old one or its inverse, and in the
second case the band is turned round along its circle.  As the orders have least common multiples,
what is left of the outer level is a solid torus.

## Main results

* `LowDimensionalTopology.Tower.IsSeifertLevel.isSeifertMatched_id`: a level matches itself.
* `LowDimensionalTopology.Tower.IsSeifertBand.turned`: a band turned round.
* `LowDimensionalTopology.Tower.IsSolidSplit.exists_bandCut`: **the band of the outer level**.

This file contains auxiliary lemmas only.
-/

open Set Topology Diagram
open Path.Homotopic.Quotient renaming mk → qmk
open FundamentalGroup (fromPath)

noncomputable section

namespace LowDimensionalTopology.Tower

variable {t : ℕ} {X : Set (EuclideanSpace ℝ (Fin 3))} {h h₂ : ∀ x : X, FundamentalGroup X x}

/-- A level matches itself by the identity. -/
theorem IsSeifertLevel.isSeifertMatched_id (hX : IsSeifertLevel t X h) :
    IsSeifertMatched X h X h id where
  continuousOn := continuousOn_id
  bijOn := bijOn_id _
  fibre := fun x x' hx hx' => by
    obtain rfl : x' = x := Subtype.ext hx'
    obtain ⟨l, hl, -, hlh⟩ := hX.isFibreClass.exists_loop x' hx
    exact ⟨l, l, fun s => ⟨hl s, rfl⟩, hlh, hlh⟩
  circle_pullback := fun F => ⟨F, fun x x' _ e => by rw [Subtype.ext e.symm]⟩
  circle_pushforward := fun F => ⟨F, fun x x' _ e => by rw [Subtype.ext e.symm]⟩
  orders := rfl

namespace IsSeifertBand

variable {β : Circle × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

/-- Turning the circle round changes no box. -/
theorem image_turned (S : Set (ℝ × ℝ)) :
    (fun p => β (p.1⁻¹, p.2)) '' (univ ×ˢ S) = β '' (univ ×ˢ S) := by
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(p.1⁻¹, p.2), ⟨trivial, hp.2⟩, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(p.1⁻¹, p.2), ⟨trivial, hp.2⟩, by simp⟩

/-- The cut along a band turned round. -/
theorem seifertCut_turned : seifertCut X (fun p => β (p.1⁻¹, p.2)) = seifertCut X β := by
  rw [seifertCut, seifertCut, image_turned]

/-- A band turned round is a band of the inverse class. -/
theorem turned (hb : IsSeifertBand X h β) (he : ∀ x, h₂ x = (h x)⁻¹) :
    IsSeifertBand X h₂ (fun p => β (p.1⁻¹, p.2)) := by
  have hbox : MapsTo (fun p : Circle × ℝ × ℝ => (p.1⁻¹, p.2)) (seifertBandBox 2)
      (seifertBandBox 2) := fun p hp => ⟨trivial, hp.2⟩
  refine ⟨hb.continuousOn.comp (by fun_prop) hbox,
    fun p hp q hq e => ?_, hb.mapsTo.comp hbox, fun p hp => hb.mem_frontier_iff _ (hbox hp), ?_,
    fun x hx => ?_, ?_, fun e he => ?_⟩
  · have := hb.injOn (hbox hp) (hbox hq) e
    simp only [Prod.mk.injEq, inv_inj] at this
    exact Prod.ext this.1 this.2
  · obtain ⟨O, hO, hOX⟩ := hb.exists_isOpen
    exact ⟨O, hO, hOX.trans (image_turned _).symm⟩
  · obtain ⟨l, hl, hlh⟩ := hb.core x (by simpa using hx)
    refine ⟨l.symm, fun s => ?_, ?_⟩
    · rw [Path.symm_apply, Function.comp_apply, hl, unitInterval.coe_symm_eq, mul_sub, mul_one,
        Circle.exp_sub, Circle.exp_two_pi, one_div]
    · rw [he, ← hlh, FundamentalGroup.inv_def, Path.Homotopic.Quotient.mk_symm]
  · simpa using hb.components_ne
  · obtain ⟨τ, hτ, hτi, hτr, hτe⟩ := hb.exists_chart e he
    refine ⟨fun q => τ (q.1⁻¹, q.2), hτ.comp (by fun_prop), fun p q e' => ?_, ?_,
      fun z s hs => hτe _ s hs⟩
    · have := hτi e'
      simp only [Prod.mk.injEq, inv_inj] at this
      exact Prod.ext this.1 this.2
    · simp only [inv_one]
      rw [← hτr]
      exact (Function.Surjective.range_comp (f := fun q : Circle × Circle => (q.1⁻¹, q.2))
        (fun q => ⟨(q.1⁻¹, q.2), by simp⟩) τ)

end IsSeifertBand

/-- **The band of the outer level.**  The outer level of a split has a band of bounded size for
its fibre, and the cut along it is a solid torus. -/
theorem IsSolidSplit.exists_bandCut {cB : ℕ}
    (hband : ∀ (t N : ℕ) (X : Set (EuclideanSpace ℝ (Fin 3)))
      (h : ∀ x : X, FundamentalGroup X x) (X' : Set (EuclideanSpace ℝ (Fin 3)))
      (h' : ∀ x : X', FundamentalGroup X' x)
      (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      IsSeifertLevel t X h → IsSeifertLevel t X' h' → HasPiecesOn N g (frontier X) →
      IsSeifertMatched X h X' h' g → ¬ IsConnected (frontier X) →
      let B := iteratedExp cB (t + N + 10)
      ∃ (h₂ : ∀ x : X, FundamentalGroup X x) (h₂' : ∀ x : X', FundamentalGroup X' x)
        (β β' : Circle × ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
        (G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
        IsSeifertLevel t X h₂ ∧ IsSeifertLevel t X' h₂' ∧ IsSeifertMatched X h₂ X' h₂' g ∧
        IsSeifertBand X h₂ β ∧ IsSeifertBand X' h₂' β' ∧
        (∀ p ∈ seifertBandBox 2, (p.2.1 = 0 ∨ p.2.1 = 1) → g (β p) = β' p) ∧
        (∀ p ∈ seifertBandBox 1, G (β p) = β' p) ∧
        IsPolyhedronWith B (seifertCut X β) ∧ IsPolyhedronWith B (seifertCut X' β') ∧
        HasPiecesOn B G (β '' seifertBandBox 1))
    {B : ℕ} {V C : Set (EuclideanSpace ℝ (Fin 3))} {hV : ∀ x : V, FundamentalGroup V x}
    {hC : ∀ x : C, FundamentalGroup C x} (hs : IsSolidSplit B X h V C hV hC)
    (hconn : IsConnected (frontier X))
    (hcomm : ∃ (x : C) (a b : FundamentalGroup C x), ¬ Commute a b)
    (hlcm : ∀ a ∈ fibreOrders hC, ∀ b ∈ fibreOrders hC, Nat.lcm a b ∈ fibreOrders hC) :
    ∃ β, IsSeifertBand C hC β ∧
      IsPolyhedronWith (iteratedExp (cB + 10) (B + 10)) (seifertCut C β) ∧
      Nonempty (seifertCut C β ≃ₜ Canon.SolidTorus) := by
  obtain ⟨eV⟩ := hs.solidTorus
  have hfrV := hs.level_left.isConnected_frontier_of_solidTorus eV
  have hC' := hs.level_right
  have hnc := hs.not_isConnected_frontier hconn
  obtain ⟨h₂, -, β, -, -, hC₂, -, -, hb, -, -, -, hP, -, -⟩ :=
    hband B 1 C hC C hC id hC' hC'
      ((hasPiecesOn_affine (AffineMap.id ℝ (EuclideanSpace ℝ (Fin 3))) _).congr fun _ _ => rfl)
      hC'.isSeifertMatched_id hnc
  have hsize : iteratedExp cB (B + 1 + 10) ≤ iteratedExp (cB + 10) (B + 10) := by
    rw [iteratedExp_add]
    refine iteratedExp_mono_right cB (le_trans ?_
      ((two_mul_iteratedExp_le 0 (x := B + 10) (by omega)).trans
        (iteratedExp_le_iteratedExp (show 0 + 1 ≤ 10 by norm_num) le_rfl)))
    rw [iteratedExp_zero]
    omega
  -- the fibre chosen again is the old one or its inverse
  obtain ⟨γ, hγ, hγP⟩ : ∃ γ, IsSeifertBand C hC γ ∧
      IsPolyhedronWith (iteratedExp (cB + 10) (B + 10)) (seifertCut C γ) := by
    rcases hC'.eq_or_eq_inv_of_not_commute hC₂ hnc hcomm with he | he
    · obtain rfl : h₂ = hC := funext he
      exact ⟨β, hb, hP.mono hsize⟩
    · exact ⟨_, hb.turned (h₂ := hC) fun x => by rw [he, inv_inv],
        by rw [IsSeifertBand.seifertCut_turned]; exact hP.mono hsize⟩
  exact ⟨γ, hγ, hγP, (hγ.nonempty_solidTorus_seifertCut hC' hγP
    (fun y hy => hγ.mem_ends_of_two hconn hfrV hs.frontier_right hy) hlcm).2⟩

end LowDimensionalTopology.Tower
