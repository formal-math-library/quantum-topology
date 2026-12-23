/-
Recognising a record of a picture.
-/
import Canon.Lemmas.BarNatan.ArcPicture.Invariance

/-!
# Recognising a record of a picture

The number of regions of a picture is known from its wiring diagram.  Hence a record whose regions
are assigned to regions of the picture, as the marked points, the base points and the closed arcs
require, is a record of the picture: the assignment is one-to-one and onto.

## Main results

* `BarNatan.ArcPicture.IsNumbering.of_mem_regions`
-/

open Set Metric Filter Topology Jordan

noncomputable section

namespace BarNatan.ArcPicture

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ} {P : ArcPicture ι ks k}
  {c c' : PlanarArcCode ι ks k} {L : Fin c.toArcDiagram.loops → Set ℂ} {R : Fin c.regions → Set ℂ}
  {L' : Fin c'.toArcDiagram.loops → Set ℂ} {R' : Fin c'.regions → Set ℂ}

/-- **A picture is recognised by its record.**  Let `P` be a picture with some record `c'`, and let
`R` assign regions of `P` to the regions of the record `c` as the marked points, the base points and
the closed arcs require.  Then all regions are assigned, each of them once. -/
theorem IsNumbering.of_mem_regions (h : P.IsNumbering c' L' R')
    (pair : ∀ x, ∃ A ∈ P.arcs, IsArc A (P.mark x) (P.mark (c.toArcDiagram.pair x)))
    (closed_arcs : BijOn L univ {A ∈ P.arcs | IsJordanCurve A}) (hR : ∀ r, R r ∈ P.regions)
    (region_outer : ∀ q, ∀ᶠ θ in 𝓝[>] P.angle (Sum.inl q),
      P.point none θ ∈ R (c.region (Sum.inl q)))
    (region_hole : ∀ y, ∀ᶠ θ in 𝓝[<] P.angle (Sum.inr y),
      P.point (some y.1) θ ∈ R (c.region (Sum.inr y)))
    (base : ∀ i, P.point i 0 ∈ R (c.base i))
    (sides : ∀ l, ∃ r r', c.sides l = s(r, r') ∧ R r ≠ R r' ∧ (L l ∩ closure (R r)).Nonempty ∧
      (L l ∩ closure (R r')).Nonempty) : P.IsNumbering c L R := by
  classical
  have hD : c'.toArcDiagram = c.toArcDiagram := by
    refine ArcDiagram.ext (fun x => ?_) ?_
    · obtain ⟨A, hA, h₁⟩ := h.pair x
      obtain ⟨A', hA', h₂⟩ := pair x
      exact partner_unique hA hA' h₁ h₂
    · have h₁ := h.closed_arcs.injOn.ncard_image
      have h₂ := closed_arcs.injOn.ncard_image
      rw [h.closed_arcs.image_eq, ncard_univ, Nat.card_fin] at h₁
      rw [closed_arcs.image_eq, ncard_univ, Nat.card_fin] at h₂
      exact h₁.symm.trans h₂
  have hn : c.regions = c'.regions := by
    have h₁ := c'.card_regions
    have h₂ := c.card_regions
    rw [hD] at h₁
    omega
  choose g hg using fun r => h.regions.surjOn (hR r)
  replace hg : ∀ r, R' (g r) = R r := fun r => (hg r).2
  have hreg : ∀ {r r' z}, z ∈ R r → z ∈ R' r' → r' = g r := fun {r r' z} hz hz' =>
    h.regions.injOn (mem_univ _) (mem_univ _) ((eq_of_mem_regions (h.regions.mapsTo (mem_univ _))
      (hR r) hz' hz).trans (hg r).symm)
  have hside : ∀ l, ∃ l' r r', L' l' = L l ∧ c.sides l = s(r, r') ∧ c'.sides l' = s(g r, g r') :=
    fun l => by
      obtain ⟨l', -, hl⟩ := h.closed_arcs.surjOn (closed_arcs.mapsTo (mem_univ l))
      obtain ⟨r, r', h₁, hne, h₂, h₃⟩ := sides l
      refine ⟨l', r, r', hl, h₁, (Sym2.mem_and_mem_iff fun e => hne ?_).1
        ⟨(h.sides _ _).2 (by rwa [hl, hg]), (h.sides _ _).2 (by rwa [hl, hg])⟩⟩
      rw [← hg, e, hg]
  have hregion : ∀ x, c'.region x = g (c.region x) := fun x => by
    rcases x with q | y
    · obtain ⟨θ, h₁, h₂⟩ := ((region_outer q).and (h.region_outer q)).exists
      exact hreg h₁ h₂
    · obtain ⟨θ, h₁, h₂⟩ := ((region_hole y).and (h.region_hole y)).exists
      exact hreg h₁ h₂
  have hsurj : Function.Surjective g := fun s => by
    have h₁ := c'.connected (fun s => decide (s ∈ range g))
      (fun x => by simp [hregion]) (fun l' => by
        obtain ⟨l, -, hl⟩ := closed_arcs.surjOn (h.closed_arcs.mapsTo (mem_univ l'))
        obtain ⟨l'', r, r', h₁, -, h₂⟩ := hside l
        obtain rfl := h.closed_arcs.injOn (mem_univ _) (mem_univ _) (h₁.trans hl)
        simp [h₂]) s (c'.base none)
    have h₂ : c'.base none ∈ range g := ⟨_, (hreg (base none) (h.base none)).symm⟩
    simpa [h₂] using h₁
  have hbij : Function.Bijective g := by
    rw [Fintype.bijective_iff_surjective_and_card]
    exact ⟨hsurj, by simp [hn]⟩
  refine ⟨pair, closed_arcs, ?_, region_outer, region_hole, base, fun l r => ?_⟩
  · rw [show R = R' ∘ g from funext fun r => (hg r).symm]
    exact h.regions.comp (bijOn_univ.2 hbij)
  · obtain ⟨l', r₁, r₂, hl, h₁, h₂⟩ := hside l
    rw [← hl, ← hg, ← h.sides, h₁, h₂, Sym2.mem_iff, Sym2.mem_iff, hbij.1.eq_iff, hbij.1.eq_iff]

end BarNatan.ArcPicture
