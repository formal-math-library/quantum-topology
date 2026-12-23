/-
Descending arcs whose ends do not interlace straighten to arcs without double points.
-/
import Canon.FoamCategories.Ball.Proofs.HeldLayered.RestingColumns
import Canon.FoamCategories.Ball.Proofs.RigidDescending
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.FinalArcs

/-!
# Straightenings

Descending arcs over a disc whose ends do not interlace are moved inside the disc to a radial
picture in which the inner slot of every leg is its outer slot, so that no two of its points lie
over one.  The surface traced by the motion, run backwards, is a column of the disc without
critical points; a small shift makes it fine and keeps it one.

## Main results

* `FloerLinks.LocalMaps.exists_column`: a motion inside the disc gives a fine column.
* `FloerLinks.LocalMaps.exists_straightMotion`: the motion to arcs without double points.
* `FloerLinks.LocalMaps.hasStraightenings`: **straightenings exist.**
-/

noncomputable section

open Set Filter Real Canon Canon.LinkCobordism
open scoped Topology ContDiff

namespace FloerLinks.LocalMaps

variable {L L₀ L₁ : Canon.Link} {c : ℝ × ℝ} {r r₁ : ℝ} {m : ℕ}

/-- The rim of descending arcs is crossed transversally, at no two points over one. -/
theorem rim_crossed (A : L.DescendingArcs c r m) (i : Fin L.numComponents) (s : ℝ)
    (h : ((L.shadow i s).1 - c.1) ^ 2 + ((L.shadow i s).2 - c.2) ^ 2 = r ^ 2) :
    L.radialSpeed c i s ≠ 0 ∧
      ∀ l u, L.shadow i s = L.shadow l u → L.curve i s = L.curve l u := by
  have hend : ∀ i s, L.sqDist c i s = r ^ 2 → ∃ j, A.comp j = i ∧ ∃ k : ℤ,
      s + k ∈ ({A.lo j, A.hi j} : Set ℝ) := fun i s hs => by
    obtain ⟨j, rfl, k, hk⟩ := A.cover i s (le_of_eq hs)
    refine ⟨j, rfl, k, ?_⟩
    by_contra hne
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
    have hlt := A.mem_open j _ ⟨hk.1.lt_of_ne' hne.1, hk.2.lt_of_ne hne.2⟩
    rw [L.shadow_add_int] at hlt
    exact (show _ < r ^ 2 from hlt).ne hs
  obtain ⟨j, rfl, k, hk⟩ := hend i s h
  refine ⟨?_, fun l u he => ?_⟩
  · have e : L.radialSpeed c (A.comp j) s = L.radialSpeed c (A.comp j) (s + k) := by
      simp only [Link.radialSpeed, L.shadow_add_int, L.deriv_shadow_add_int]
    rw [e]
    rcases hk with hk | hk <;> rw [hk]
    exacts [(A.speed_lo j).ne, (A.speed_hi j).ne']
  · obtain ⟨j', rfl, k', hk'⟩ := hend l u (by rw [Link.sqDist, ← he]; exact h)
    obtain ⟨rfl, hsu⟩ := A.rim_injective j j' _ hk _ hk'
      (by rw [L.shadow_add_int, L.shadow_add_int, he])
    rw [← L.curve_add_int (A.comp j) s k, hsu, L.curve_add_int]

/-- A motion inside a smaller disc of a drawn link that crosses the rim transversally, at no two
points over one, to a link in general position, gives a fine column without critical points that
ends at the drawn one. -/
theorem exists_column {X : Canon.DrawnDiagram} (hr : 0 < r)
    (hrim : ∀ i s, ((X.link.shadow i s).1 - c.1) ^ 2 + ((X.link.shadow i s).2 - c.2) ^ 2 = r ^ 2 →
      X.link.radialSpeed c i s ≠ 0 ∧
        ∀ l u, X.link.shadow i s = X.link.shadow l u → X.link.curve i s = X.link.curve l u)
    {F : CurveFamily} {e : Fin X.link.numComponents ≃ Fin F.numComponents}
    (hF : X.link.IsRestingMotion c r₁ F e) (hr₁ : 0 ≤ r₁) (hlt : r₁ < r)
    (hgen : (F.link (τ := 1) ⟨zero_le_one, le_rfl⟩).IsGeneric) :
    ∃ T : Canon.LinkCobordism (F.link (τ := 1) ⟨zero_le_one, le_rfl⟩) X.link,
      T.IsFine ∧ (∀ p ∈ T.carrier, ¬ T.IsCriticalPoint p) ∧ T.IsColumn c r 0 1 := by
  obtain ⟨D, hD⟩ := hgen.exists_isProjectionOf
  obtain ⟨W⟩ := hD.nonempty_drawing
  obtain ⟨T, -, hfine, hreg, hcol, -⟩ := exists_adaptedColumn hr hrim hF hr₁ hlt hgen W
  exact ⟨T, hfine, hreg, hcol⟩

/-- Descending arcs whose ends do not interlace have a motion inside the disc to arcs in which no
two points lie over one, of a link in general position. -/
theorem exists_straightMotion (hL : L.IsGeneric) (A : L.DescendingArcs c r m)
    (h : HasUnlinkedEnds A) :
    ∃ (r₁ : ℝ) (a b : Fin m → ℝ) (q : Fin m → ℝ → ℝ × ℝ) (F : CurveFamily)
      (eF : Fin L.numComponents ≃ Fin F.numComponents) (hF : A.IsShapeMotion r₁ a b q F eF),
      hF.finalLink.IsGeneric ∧ ∀ j j', ∀ s ∈ Icc (A.lo j) (A.hi j),
        ∀ u ∈ Icc (A.lo j') (A.hi j'),
          hF.finalLink.shadow (hF.finalArcs.comp j) s =
            hF.finalLink.shadow (hF.finalArcs.comp j') u → j = j' ∧ s = u := by
  obtain ⟨k, e, σ, he, hσ, hlink⟩ := h
  -- the angles of the ends
  obtain ⟨θ, hmono, hspan, hθ⟩ := he.2.2
  obtain ⟨α, hα⟩ : ∃ α, ∀ i, θ i ∈ Ioo α (α + 2 * π) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨0, fun i => i.elim0⟩
    refine ⟨(θ ⟨k - 1, by omega⟩ - 2 * π + θ ⟨0, hk⟩) / 2, fun i => ?_⟩
    have e₁ := hmono.monotone (show (⟨0, hk⟩ : Fin k) ≤ i from Nat.zero_le _)
    have e₂ := hmono.monotone (show i ≤ (⟨k - 1, by omega⟩ : Fin k) from
      Fin.mk_le_mk.2 (Nat.le_sub_one_of_lt i.isLt))
    constructor <;> linarith [hspan ⟨0, hk⟩ ⟨k - 1, by omega⟩]
  let ψ : Fin m × Bool → ℝ := fun x => θ (σ.symm x)
  have hψ : Function.Injective ψ := hmono.injective.comp σ.symm.injective
  have hangle : ∀ x, rayAngle c α (L.shadow (A.comp x.1) (A.endParam x)) = ψ x ∧
      IsOffRay c α (L.shadow (A.comp x.1) (A.endParam x)) := fun x => by
    obtain ⟨i, rfl⟩ := σ.surjective x
    have h : L.shadow (A.comp (σ i).1) (A.endParam (σ i)) = circlePlanePoint c r (θ i) := by
      have := hθ i
      rw [hσ i] at this
      exact this
    have := rayAngle_circlePlanePoint (c := c) A.radius_pos (hα i)
    rw [← h] at this
    exact ⟨this.2.trans (by simp [ψ]), this.1⟩
  have hψlink : Canon.Link.DescendingArcs.IsUnlinked ψ := fun j j' hne => by
    have hle : ∀ x y, ψ x ≤ ψ y ↔ ((σ.symm x : ℕ) : ℝ) ≤ ((σ.symm y : ℕ) : ℝ) := fun x y => by
      simp [ψ, hmono.le_iff_le]
    simpa only [mem_uIcc, hle] using hlink j j' hne
  -- the radial motion with equal slots
  obtain ⟨a, b, R, Θ, t, r₁, ρ₀, ρ₁, F, eF, hF, -, hshape, hradial⟩ :=
    A.exists_radialMotion (fun x => (hangle x).2) (fun _ => hα _)
      (fun x y h => by rwa [(hangle x).1, (hangle y).1]) (fun _ => hα _) hψ hψlink
  have hplain : ∀ j j', ∀ s ∈ Icc (A.lo j) (A.hi j), ∀ u ∈ Icc (A.lo j') (A.hi j'),
      radialCurve c R Θ j s = radialCurve c R Θ j' u → j = j' ∧ s = u := by
    intro j j' s hs u hu heq
    by_contra hne
    obtain ⟨-, -, hleg, hang⟩ := hshape.meeting hψ hs hu heq hne
    exact hleg (hψ (by simpa [legAngle] using hang))
  have hgen : hF.finalLink.IsGeneric := by
    refine hF.isGeneric_final hL (σ := σ) hshape hradial
      ⟨hψ.comp σ.injective, hψ.comp σ.injective, fun u _ i l i' l' hne _ hu _ =>
        absurd ((hψ.comp σ.injective) ?_) hne⟩
    simpa [LegTable.angle, legAngle, Canon.Link.DescendingArcs.legTable, ψ] using hu
  refine ⟨r₁, a, b, _, F, eF, hF, hgen, fun j j' s hs u hu heq => hplain j j' s hs u hu ?_⟩
  rw [← hradial j s hs, ← hradial j' u hu, ← hF.shadow_finalLink, ← hF.shadow_finalLink]
  exact heq

/-- **Descending arcs whose ends do not interlace straighten.** -/
theorem hasStraightenings : HasStraightenings := by
  intro X c r m A h
  obtain ⟨r₁, a, b, q, F, eF, hF, hgen, hplain⟩ := exists_straightMotion X.drawing.generic A h
  obtain ⟨D, hD⟩ := hgen.exists_isProjectionOf
  obtain ⟨T, hfine, hreg, hcol⟩ := exists_column A.radius_pos (rim_crossed A) hF.isRestingMotion
    hF.pos.le hF.lt hgen
  obtain ⟨V⟩ := hD.nonempty_drawing
  exact ⟨⟨hF.finalLink, D, V⟩, T, hF.finalArcs, hfine, hreg, hcol, hplain⟩

end FloerLinks.LocalMaps

end
