/-
Steps between places chained through finitely many exceptional times.
-/
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Places
import Canon.Lemmas.FloerLinks.Picture.Existence

/-!
# Chains of steps between places

Tracked points may run along their components without passing marks.  Steps between places on
short intervals around every time, with ends off finitely many exceptional times, compose to the
step over the whole interval.

## Main results

* `FloerLinks.Sweep.IsCarriedBetween.slide`: the tracked points of a step run along.
* `FloerLinks.Sweep.isCarriedBetween_of_forall_near`: **steps near every time give a step.**
-/

noncomputable section

open GlFoam GlFoam.DrawnDiagram FoamCat FoamCat.DrawingCode Knot Set
open FloerLinks.LocalMaps FloerLinks.TraceMatching
open scoped Manifold ContDiff

namespace FloerLinks.Sweep

variable {N : ℕ} {k : Type} [CommRing k] {n : ℕ} {α P : Type*}
  {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- The points run along their components over no marked point. -/
def RunsFree (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (M : α → Fin n × ℝ)
    (τ τ' : P → Fin n × ℝ) : Prop :=
  ∀ p, (τ' p).1 = (τ p).1 ∧ ¬ IsDouble L (L (τ p).1 (τ p).2) ∧
    ¬ IsDouble L (L (τ p).1 (τ' p).2) ∧
    ∀ r ∈ uIcc (τ p).2 (τ' p).2, ∀ x, planeProj (L (M x).1 (M x).2) ≠ planeProj (L (τ p).1 r)

/-- **Placed points run along** without passing marks. -/
theorem IsPlacedAt.slide {a : SameLink.Drawing L} {m : α → Fin a.diagram.numCrossings}
    {π : P → a.diagram.Piece} {M : α → Fin n × ℝ} {τ τ' : P → Fin n × ℝ}
    (h : IsPlacedAt a m π M τ) (hrun : RunsFree L M τ τ') : IsPlacedAt a m π M τ' := by
  refine ⟨h.1, fun p => ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hrun p
  rw [h₁]
  exact (h.2 p).slide h₂ h₃ fun r hr x q hq => (h.1 x q hq) ▸ h₄ r hr x

/-- **The tracked points of a step run along** at both ends. -/
theorem IsCarriedBetween.slide {f : Link.Isotopy L L'} {M M' : α → Fin n × ℝ}
    {τ τ' σ σ' : P → Fin n × ℝ} (h : IsCarriedBetween N k f M M' σ σ')
    (hrun : RunsFree L M τ σ) (hrun' : RunsFree L' M' τ' σ') :
    IsCarriedBetween N k f M M' τ τ' :=
  fun _ _ _ _ _ _ ha hb => h (ha.slide hrun) (hb.slide hrun')

/-- A regular link has a drawing with marks at given double points and pieces at given others. -/
theorem exists_drawing_isPlacedAt
    (hreg : ∃ D : Diagram.PlaneDiagram n, D.IsProjectionOf L) {M : α → Fin n × ℝ}
    {τ : P → Fin n × ℝ} (hM : ∀ x, IsDouble L (L (M x).1 (M x).2))
    (hτ : ∀ p, ¬ IsDouble L (L (τ p).1 (τ p).2)) :
    ∃ (a : SameLink.Drawing L) (m : α → Fin a.diagram.numCrossings)
      (π : P → a.diagram.Piece), IsPlacedAt a m π M τ := by
  obtain ⟨D, hD⟩ := hreg
  obtain ⟨d, h, hu, ha, hd⟩ := Picture.exists_drawnLink_of_isProjectionOf hD
  exact ⟨⟨d, h, hu, ha, hd⟩, exists_isPlacedAt ⟨d, h, hu, ha, hd⟩ hM hτ⟩

variable {Q : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- **Steps near every time give a step.**  Around each time the pieces between times off a finite
set are steps between the places at their ends. -/
theorem isCarriedBetween_of_forall_near (hQ : Link.IsLinkFamily Q) {x y : ℝ} (hxy : x ≤ y)
    (E : Finset ℝ) (hxE : x ∉ E) (hyE : y ∉ E) {M : ℝ → α → Fin n × ℝ}
    {τ : ℝ → P → Fin n × ℝ}
    (hreg : ∀ u ∈ Icc x y, u ∉ E → ∃ D : Diagram.PlaneDiagram n, D.IsProjectionOf (Q u))
    (hdouble : ∀ u ∈ Icc x y, u ∉ E → ∀ e : α, IsDouble (Q u) (Q u (M u e).1 (M u e).2))
    (hfree : ∀ u ∈ Icc x y, u ∉ E → ∀ p : P, ¬ IsDouble (Q u) (Q u (τ u p).1 (τ u p).2))
    (hnear : ∀ u ∈ Icc x y, ∃ δ > 0, ∀ x' ∈ Icc x y, ∀ y' ∈ Icc x y, x' ∉ E → y' ∉ E →
      u - δ < x' → x' ≤ u → u ≤ y' → y' < u + δ →
      IsCarriedBetween N k (Link.Isotopy.alongTo hQ (rfl : Q x' = Q x') (rfl : Q y' = Q y'))
        (M x') (M y') (τ x') (τ y')) :
    IsCarriedBetween N k (Link.Isotopy.alongTo hQ (rfl : Q x = Q x) (rfl : Q y = Q y))
      (M x) (M y) (τ x) (τ y) := by
  let S : Set ℝ := {v | v ∈ Icc x y ∧ v ∉ E ∧ IsCarriedBetween N k
    (Link.Isotopy.alongTo hQ (rfl : Q x = Q x) (rfl : Q v = Q v)) (M x) (M v) (τ x) (τ v)}
  have hxI : x ∈ Icc x y := left_mem_Icc.2 hxy
  have hxS : x ∈ S := by
    obtain ⟨δ, hδ, h⟩ := hnear x hxI
    exact ⟨hxI, hxE, h x hxI x hxI hxE hxE (sub_lt_self x hδ) le_rfl le_rfl
      (lt_add_of_pos_right x hδ)⟩
  have hbdd : BddAbove S := ⟨y, fun v hv => hv.1.2⟩
  set s := sSup S
  have hsI : s ∈ Icc x y := ⟨le_csSup hbdd hxS, csSup_le ⟨x, hxS⟩ fun v hv => hv.1.2⟩
  obtain ⟨δ, hδ, h⟩ := hnear s hsI
  obtain ⟨v, hv, hvs⟩ := exists_lt_of_lt_csSup ⟨x, hxS⟩ (sub_lt_self s hδ)
  -- a good time at or beyond the supremum, and beyond it unless that is the last time
  obtain ⟨w, hwI, hwE, hsw, hws, hlast⟩ : ∃ w, w ∈ Icc x y ∧ w ∉ E ∧ s ≤ w ∧ w < s + δ ∧
      (w = s → s = y) := by
    rcases hsI.2.eq_or_lt with hy | hy
    · exact ⟨y, right_mem_Icc.2 hxy, hyE, hy.le, by linarith, fun _ => hy⟩
    obtain ⟨w, hw, hwE⟩ :=
      (Ioo_infinite (lt_min (lt_add_of_pos_right s hδ) hy)).exists_notMem_finset E
    exact ⟨w, ⟨hsI.1.trans hw.1.le, hw.2.le.trans (min_le_right _ _)⟩, hwE, hw.1.le,
      hw.2.trans_le (min_le_left _ _), fun e => absurd e hw.1.ne'⟩
  have hwS : w ∈ S := ⟨hwI, hwE, hv.2.2.alongTo_trans hQ
    (h v hv.1 w hwI hv.2.1 hwE hvs (le_csSup hbdd hv) hsw hws)
    (exists_drawing_isPlacedAt (hreg v hv.1 hv.2.1) (hdouble v hv.1 hv.2.1)
      (hfree v hv.1 hv.2.1))⟩
  have hws' : w = s := le_antisymm (le_csSup hbdd hwS) hsw
  rw [show y = w from (hlast hws').symm.trans hws'.symm]
  exact hwS.2.2

end FloerLinks.Sweep
