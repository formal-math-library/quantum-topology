/-
Straightened arcs and freed circles at rest outside the disc.
-/
import Canon.FoamCategories.Ball.Proofs.HeldLayered.CircledColumn
import Canon.FoamCategories.Ball.Proofs.HeldLayered.TwistedSlice

/-!
# Straightened slices

A slice with descending arcs over a disc, alone or beside a circle, is the last slice of a column
of the disc without critical points to whose cut all twins are adapted, and whose first slice has
the same ends and is straightened inside: arcs whose ends do not interlace have no two points over
one there, and a circle is simple in a smaller disc that no other component meets.

## Main results

* `FloerLinks.LocalMaps.exists_straightColumn`: **the column that straightens arcs.**
* `FloerLinks.LocalMaps.exists_freedColumn`: **the column that frees a circle.**
-/

noncomputable section

open Set Canon Canon.LinkCobordism

namespace FloerLinks.LocalMaps

variable {c : ℝ × ℝ} {r : ℝ} {m : ℕ}

/-- **The column that straightens arcs**, all twins adapted to its cut: its first slice agrees
with the last outside a smaller disc and has the ends of its arcs, and no two points of these lie
over one. -/
theorem exists_straightColumn {X : Canon.DrawnDiagram} (A : X.link.DescendingArcs c r m)
    (h : HasUnlinkedEnds A) :
    ∃ (X₀ : Canon.DrawnDiagram) (T : Canon.LinkCobordism X₀.link X.link)
      (K : T.ColumnCut c r 0 1 X₀.drawing X.drawing) (A₀ : X₀.link.DescendingArcs c r m),
      T.IsFine ∧ (∀ q ∈ T.carrier, ¬ T.IsCriticalPoint q) ∧ T.IsColumn c r 0 1 ∧
      (∃ r₀, 0 ≤ r₀ ∧ r₀ < r ∧ X₀.link.AgreesOn X.link (Canon.roundDisc c r₀)ᶜ) ∧
      (∀ {B₀ : Drawn X₀.link} {B : Drawn X.link} {o : ℝ × ℝ} {ρ : ℝ} {n : ℕ},
        IsTwin c r B₀ B o ρ n → SectionsAdapted K 0 1 B₀ B o ρ n) ∧
      A₀.dir = A.dir ∧
      (∀ x, X₀.link.curve (A₀.comp x.1) (A₀.endParam x) =
        X.link.curve (A.comp x.1) (A.endParam x)) ∧
      ∀ j j', ∀ s ∈ Icc (A₀.lo j) (A₀.hi j), ∀ u ∈ Icc (A₀.lo j') (A₀.hi j'),
        X₀.link.shadow (A₀.comp j) s = X₀.link.shadow (A₀.comp j') u → j = j' ∧ s = u := by
  obtain ⟨r₁, a, b, q, F, eF, hF, hgen, hplain⟩ := exists_straightMotion X.drawing.generic A h
  obtain ⟨D, hD⟩ := hgen.exists_isProjectionOf
  obtain ⟨W⟩ := hD.nonempty_drawing
  obtain ⟨T, K, hfine, hreg, hcol, hag, hK⟩ :=
    exists_adaptedColumn A.radius_pos (rim_crossed A) hF.isRestingMotion hF.pos.le hF.lt hgen W
  refine ⟨⟨hF.finalLink, D, W⟩, T, K, hF.finalArcs, hfine, hreg, hcol,
    ⟨r₁, hF.pos.le, hF.lt, hag⟩, @hK, rfl,
    fun x => ?_, hplain⟩
  have hs : X.link.shadow (A.comp x.1) (A.endParam x) ∉ Canon.openRoundDisc c r₁ := fun hm =>
    (show X.link.sqDist c _ _ < r ^ 2 from hF.openRoundDisc_subset hm).ne (A.sqDist_endParam x)
  obtain ⟨hp, hz⟩ := hF.final_eq hs
  ext l
  fin_cases l
  exacts [congrArg Prod.fst hp, congrArg Prod.snd hp, hz]

/-- **The column that frees a circle**, all twins adapted to its cut: its first slice agrees with
the last outside a smaller disc and has the ends of its arcs, with inner slots in the order `p`,
and the circle is simple in a smaller disc that no other component meets; if the order is that of
the ends, no two points of these arcs lie over one. -/
theorem exists_freedColumn {X : Canon.DrawnDiagram} (A : X.link.CircledArcs c r m) {k : ℕ}
    {e : Fin k → PictureEnd} (σ : Fin k ≃ Fin m × Bool)
    (he : (X.link.without A.circle).IsRimList c r e)
    (hσ : ∀ i, e i =
      ((X.link.without A.circle).curve (A.arcs.comp (σ i).1) (A.arcs.endParam (σ i)), (σ i).2))
    (p : Equiv.Perm (Fin k))
    (hlink : Canon.Link.DescendingArcs.IsUnlinked fun x => ((p (σ.symm x) : ℕ) : ℝ)) :
    ∃ (X₀ : Canon.DrawnDiagram) (T : Canon.LinkCobordism X₀.link X.link)
      (K : T.ColumnCut c r 0 1 X₀.drawing X.drawing) (A₀ : X₀.link.CircledArcs c r m) (ρ₀ : ℝ),
      T.IsFine ∧ (∀ q ∈ T.carrier, ¬ T.IsCriticalPoint q) ∧ T.IsColumn c r 0 1 ∧
      (∃ r₀, 0 ≤ r₀ ∧ r₀ < r ∧ X₀.link.AgreesOn X.link (Canon.roundDisc c r₀)ᶜ) ∧
      (∀ {B₀ : Drawn X₀.link} {B : Drawn X.link} {o : ℝ × ℝ} {ρ : ℝ} {n : ℕ},
        IsTwin c r B₀ B o ρ n → SectionsAdapted K 0 1 B₀ B o ρ n) ∧
      A₀.arcs.dir = A.arcs.dir ∧
      (X₀.link.without A₀.circle).IsRimList c r e ∧
      (∀ i, e i = ((X₀.link.without A₀.circle).curve (A₀.arcs.comp (σ i).1)
        (A₀.arcs.endParam (σ i)), (σ i).2)) ∧
      0 < ρ₀ ∧ ρ₀ < r ∧
      (∀ s, X₀.link.shadow A₀.circle s ∈ Canon.openRoundDisc c ρ₀) ∧
      (∀ s u, X₀.link.shadow A₀.circle s = X₀.link.shadow A₀.circle u → ∃ z : ℤ, u = s + z) ∧
      (∀ s, deriv (X₀.link.shadow A₀.circle) s ≠ 0) ∧
      (∀ i s, i ≠ A₀.circle → X₀.link.shadow i s ∉ Canon.roundDisc c ρ₀) ∧
      (p = 1 → ∀ j j', ∀ s ∈ Icc (A₀.arcs.lo j) (A₀.arcs.hi j),
        ∀ u ∈ Icc (A₀.arcs.lo j') (A₀.arcs.hi j'),
        (X₀.link.without A₀.circle).shadow (A₀.arcs.comp j) s =
          (X₀.link.without A₀.circle).shadow (A₀.arcs.comp j') u → j = j' ∧ s = u) := by
  obtain ⟨r₂, F, f, hF, hr₂, hlt, hgen, A₀, ρ₀, hρ₀, hρ₀r, hcircle, hout, hcomp, hlo, hhi, hdir,
    hsmall, hsimple, himm, hfree, hplain⟩ :=
      exists_circledMotion X.drawing.generic A σ he hσ p hlink
  obtain ⟨D, hD⟩ := hgen.exists_isProjectionOf
  obtain ⟨W⟩ := hD.nonempty_drawing
  obtain ⟨T, K, hfine, hreg, hcol, hag, hK⟩ :=
    exists_adaptedColumn A.radius_pos (rim_crossed_circled A) hF hr₂ hlt hgen W
  have hin : ∀ s, (F.link (τ := 1) ⟨zero_le_one, le_rfl⟩).sqDist c A₀.circle s ≠ r ^ 2 :=
    fun s => (A₀.mem_open s).ne
  refine ⟨⟨_, D, W⟩, T, K, A₀, ρ₀, hfine, hreg, hcol, ⟨r₂, hr₂, hlt, hag⟩, @hK, hdir, ?_,
    fun i => ?_, hρ₀, hρ₀r, hsmall, hsimple, himm, hfree, hplain⟩
  · exact (Canon.Link.isRimList_without_iff hin).2 (hag.symm.isRimList
      ((Canon.Link.isRimList_without_iff fun s => (A.mem_open s).ne).1 he) fun P hP hP₂ =>
        hP.2 (lt_of_le_of_lt (α := ℝ) hP₂ (pow_lt_pow_left₀ hlt hr₂ two_ne_zero)))
  · rw [hσ]
    refine Prod.ext ?_ rfl
    have hparam : A₀.arcs.endParam (σ i) = A.arcs.endParam (σ i) := by
      simp only [Canon.Link.DescendingArcs.endParam, hlo, hhi]
    have hs : X.link.shadow (X.link.withoutIndex A.circle (A.arcs.comp (σ i).1))
        (A.arcs.endParam (σ i)) ∉ Canon.openRoundDisc c r := fun hm =>
      (show (X.link.without A.circle).sqDist c _ _ < r ^ 2 from hm).ne
        (A.arcs.sqDist_endParam _)
    have h := hout _ _ hs
    rw [← hcomp, ← hparam] at h
    rw [← hparam]
    exact h.symm

end FloerLinks.LocalMaps

end
