import Canon.Bridge.Proofs.CGP.Graph.WithoutAnnuli
import Canon.Lemmas.RibbonGraph.EvalLaws.Recolour

/-!
# Annuli with other colours

Annuli are attached to no coupon, so a closed diagram stays one when some of them get other
colours, and its normal forms stay normal forms, also of the diagram without those annuli.

## Main definitions and results

* `RibbonGraphB.Diagram.recolourAnnuli`: the diagram with new colours of the annuli `κ i`.
* `RibbonGraphB.Diagram.figure_recolourAnnuli`: its figure.
* `RibbonGraphB.Diagram.Realisation.recolourAnnuli`, `Realisation.withoutAnnuli`: the same
  reparametrisations and side vectors.
-/

open CategoryTheory MonoidalCategory Set Function
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A base of a coupon does not see the colours of annuli. -/
theorem baseColour_congr (Γ : RibbonGraphB) {col col' : Fin Γ.ribbons → C}
    (h : ∀ r, Γ.annular r = false → col' r = col r) (c : Fin Γ.coupons) (top : Bool) :
    Γ.baseColour col' c top = Γ.baseColour col c top := by
  unfold baseColour
  refine congrArg tensorList (List.map_congr_left fun b hb => ?_)
  have hb' : Γ.annular b.1 = false := Bool.eq_false_iff.2 fun ha =>
    Γ.annular_not_leg b.1 b.2 c top ha hb
  unfold legColour
  rw [h _ hb']

namespace Diagram

variable (D : Diagram (Boundary.empty : Boundary C) Boundary.empty) {n : ℕ}
  {κ : Fin n → Fin D.graph.ribbons}

/-- The colours with `V i` at the annulus `κ i`. -/
def annuliColours (κ : Fin n → Fin D.graph.ribbons) (V : Fin n → C) : Fin D.graph.ribbons → C :=
  Function.extend κ V D.colouring.ribbon

theorem annuliColours_apply (hκ : Function.Injective κ) (V : Fin n → C) (i : Fin n) :
    D.annuliColours κ V (κ i) = V i :=
  hκ.extend_apply _ _ i

theorem annuliColours_of_ne (V : Fin n → C) {r : Fin D.graph.ribbons} (hr : ∀ i, κ i ≠ r) :
    D.annuliColours κ V r = D.colouring.ribbon r :=
  Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => hr i hi

/-- The colours of the ribbons that are no annuli are kept. -/
theorem annuliColours_of_not_annular (hann : ∀ i, D.graph.annular (κ i) = true) (V : Fin n → C)
    (r : Fin D.graph.ribbons) (hr : D.graph.annular r = false) :
    D.annuliColours κ V r = D.colouring.ribbon r :=
  D.annuliColours_of_ne V fun i hi => Bool.noConfusion (hr.symm.trans (hi ▸ hann i))

/-- The colouring with `V i` at the annulus `κ i`. -/
def annuliColouring (hann : ∀ i, D.graph.annular (κ i) = true) (V : Fin n → C) :
    D.graph.Colouring C where
  ribbon := D.annuliColours κ V
  coupon c := eqToHom (D.graph.baseColour_congr (D.annuliColours_of_not_annular hann V) c false) ≫
    D.colouring.coupon c ≫
      eqToHom (D.graph.baseColour_congr (D.annuliColours_of_not_annular hann V) c true).symm

/-- **The diagram with other colours on annuli.** -/
def recolourAnnuli (hann : ∀ i, D.graph.annular (κ i) = true) (V : Fin n → C) :
    Diagram (Boundary.empty : Boundary C) Boundary.empty :=
  D.recolour (D.annuliColouring hann V)
    (fun top a ha => by cases top <;> simp [Boundary.empty] at ha)
    (fun top a ha => by cases top <;> simp [Boundary.empty] at ha)

/-- **Its figure**: the points of `κ i` get the colour `V i`, the others keep theirs. -/
theorem figure_recolourAnnuli (hκ : Function.Injective κ) (hann : ∀ i, D.graph.annular (κ i) = true)
    (V : Fin n → C) :
    (D.recolourAnnuli hann V).figure.2 = D.figure.2 ∧
      (D.recolourAnnuli hann V).figure.1 =
        {z | ∃ X : C, (z.1, z.2.1, z.2.2.1, X) ∈ D.figure.1 ∧
          ((∀ i, ∀ s ∈ Icc (0 : ℝ) 1, z.1 ≠ D.strand (κ i) s) ∧ z.2.2.2 = X ∨
            ∃ i, ∃ s ∈ Icc (0 : ℝ) 1, z.1 = D.strand (κ i) s ∧ z.2.2.2 = V i)} := by
  refine ⟨congrArg range (funext fun c => Prod.ext rfl (arrowMk_eqToHom_comp _ _ _)), ?_⟩
  refine Set.ext fun z => ⟨?_, ?_⟩
  · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
    refine ⟨D.colouring.ribbon r, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, ?_⟩
    by_cases h : ∃ i, κ i = r
    · obtain ⟨i, rfl⟩ := h
      exact Or.inr ⟨i, s, hs, rfl, D.annuliColours_apply hκ V i⟩
    · push Not at h
      refine Or.inl ⟨fun i t ht e => ?_, D.annuliColours_of_ne V h⟩
      exact h i (D.strand_injective _ _ _ _ hs ht e).1.symm
  · obtain ⟨p, T, ν, Y⟩ := z
    rintro ⟨X, ⟨r, s, hs, a, ha, b, hb, c, e⟩, hX⟩
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e
    refine ⟨r, s, hs, a, ha, b, hb, c, ?_⟩
    rcases hX with ⟨hne, hY⟩ | ⟨i, t, ht, hp, hY⟩
    · have h : ∀ i, κ i ≠ r := fun i hi => hne i s hs (hi ▸ rfl)
      exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl
        (hY.trans (D.annuliColours_of_ne V h).symm)))
    · obtain rfl := (D.strand_injective _ _ _ _ hs ht hp).1
      exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl
        (hY.trans (D.annuliColours_apply hκ V i).symm)))

namespace Realisation

variable {D}

/-- A normal form serves the diagram with other colours on annuli. -/
def recolourAnnuli (R : D.Realisation) (hann : ∀ i, D.graph.annular (κ i) = true)
    (V : Fin n → C) : (D.recolourAnnuli hann V).Realisation where
  g := R.g
  side := R.side
  isSquareShear := ⟨R.isSquareShear.contDiff, R.isSquareShear.side, R.isSquareShear.pos,
    R.isSquareShear.port, R.isSquareShear.slope⟩
  side_contDiff := R.side_contDiff
  side_periodic := R.side_periodic
  side_pos := R.side_pos
  side_leg := R.side_leg

variable {X : Finset (Fin D.graph.ribbons)}

/-- A leg of the diagram without annuli is a leg of the diagram at the same place. -/
theorem exists_leg_withoutAnnuli (hX : ∀ r ∈ X, D.graph.annular r = true)
    (ℓ : (D.withoutAnnuli hX).graph.Leg) :
    ∃ ℓ' : D.graph.Leg, ℓ'.coupon = ℓ.coupon ∧ ℓ'.top = ℓ.top ∧ portAt ℓ' = portAt ℓ ∧
      D.graph.legEnd ℓ' = D.graph.keptBase X ((D.withoutAnnuli hX).graph.legEnd ℓ) ∧
      D.legX ℓ' = (D.withoutAnnuli hX).legX ℓ := by
  obtain ⟨c, top, i⟩ := ℓ
  have hlen : (D.graph.legs c top).length = (keptLegs hX c top).length := by
    rw [← map_keptLegs hX c top, List.length_map]
  have hi : (i : ℕ) < (D.graph.legs c top).length := lt_of_lt_of_eq i.2 hlen.symm
  have hend : D.graph.legEnd ⟨c, top, ⟨i, hi⟩⟩ =
      D.graph.keptBase X ((D.withoutAnnuli hX).graph.legEnd ⟨c, top, i⟩) := by
    show (D.graph.legs c top)[(i : ℕ)] = D.graph.keptBase X ((keptLegs hX c top)[(i : ℕ)]'i.2)
    exact (List.getElem_of_eq (map_keptLegs hX c top).symm hi).trans (List.getElem_map _)
  refine ⟨⟨c, top, ⟨i, hi⟩⟩, rfl, rfl, ?_, hend, ?_⟩
  · unfold portAt
    simp only
    rw [hlen]
    rfl
  · have h1 := D.strand_legEnd ⟨c, top, ⟨i, hi⟩⟩
    have h2 := (D.withoutAnnuli hX).strand_legEnd ⟨c, top, i⟩
    rw [hend] at h1
    have h3 := (D.plaque_injective c c _ _ (D.legBase_mem_unitSquare _)
      ((D.withoutAnnuli hX).legBase_mem_unitSquare _) (h1.symm.trans h2)).2
    exact congrArg Prod.fst h3

/-- A normal form serves the diagram without annuli. -/
def withoutAnnuli (R : D.Realisation) (hX : ∀ r ∈ X, D.graph.annular r = true) :
    (D.withoutAnnuli hX).Realisation where
  g := R.g
  side i := R.side (D.graph.keptRibbon X i)
  isSquareShear :=
    { contDiff := R.isSquareShear.contDiff
      side := R.isSquareShear.side
      pos := R.isSquareShear.pos
      port := fun ℓ => by
        obtain ⟨ℓ', hc, -, hp, -, hx⟩ := exists_leg_withoutAnnuli hX ℓ
        rw [← hx, ← hp, ← R.isSquareShear.port ℓ', hc]
      slope := fun ℓ => by
        obtain ⟨ℓ', hc, -, hp, he, -⟩ := exists_leg_withoutAnnuli hX ℓ
        obtain ⟨a, ha⟩ := R.isSquareShear.slope ℓ'
        refine ⟨a, ?_⟩
        rw [he, hc, hp] at ha
        exact ha }
  side_contDiff _ := R.side_contDiff _
  side_periodic _ := R.side_periodic _
  side_pos _ := R.side_pos _
  side_leg ℓ := by
    obtain ⟨ℓ', hc, ht, hp, he, -⟩ := exists_leg_withoutAnnuli hX ℓ
    obtain ⟨a, ha, hs⟩ := R.side_leg ℓ'
    refine ⟨a, ha, ?_⟩
    rw [baseSide, legSign, he, hc, hp, ht] at hs
    exact hs

end Realisation

end Diagram

end RibbonGraphB

end
