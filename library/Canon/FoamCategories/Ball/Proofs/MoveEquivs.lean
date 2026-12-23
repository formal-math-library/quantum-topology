/-
Columns about moves have equivalences, from existence of some small ones.
-/
import Canon.FoamCategories.Ball.Proofs.LocalEquivs
import Canon.FoamCategories.Ball.Proofs.MoveGenerators
import Canon.Lemmas.FloerLinks.TangleMaps.RigidMoves
import Canon.Lemmas.FloerLinks.TangleMaps.RootPowers

/-!
# Equivalences of columns about moves

The map of a move and its inverse are tangle maps of opposite powers, so a column that differs by
a move in its disc has an equivalence.  If about each cusp, tangency and triple point some
arbitrarily small columns have equivalences, then every column over a time interval with no
other event has one: small columns over its time compose to one.

## Main definitions

* `FloerLinks.LocalMaps.HasSmallMoveEquivs`: some arbitrarily small columns about each move
  have equivalences.

## Main results

* `FloerLinks.LocalMaps.exists_isCutEquiv_of_hasStepShape`: **columns of moves have
  equivalences.**
* `FloerLinks.LocalMaps.exists_isCutEquiv_of_eventEquivs`: **columns with good events have
  equivalences.**
* `FloerLinks.LocalMaps.hasMoveEquivs_of_hasSmallMoveEquivs`: **all small columns about moves
  have equivalences.**
-/

noncomputable section

open CategoryTheory FoamCat Set Canon.LinkCobordism

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {L₀ L₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ}
  {X Y : Canon.DrawnDiagram}

/-- The inverse of a map with the power of degree zero has it too. -/
theorem IsPowerNormal.inverse {D D' : GlFoam.DrawnDiagram} {f : GradedChainMap N D D' 0}
    {g : GradedChainMap N D' D 0} (hD : D.IsUncoloured) (h : f.IsHomotopyInverse g)
    (hf : IsPowerNormal 0 f) : IsPowerNormal 0 g := by
  obtain ⟨p, hp, -, hb⟩ := hf
  exact ⟨-p, by omega, ((hb rfl).inverse h).isRootNormal hD, fun _ => (hb rfl).inverse h⟩

/-- **A column that differs by a move in its disc has an equivalence.** -/
theorem exists_isCutEquiv_of_hasStepShape (hM : MovePlacement.HasMoveMaps N)
    (hp : HasMovePowers N) (hC : HasComparisons N) (hP : HasTransport N)
    (hcol : T.IsColumn c r a b) (hX : T.IsSliceAt a X.link) (hY : T.IsSliceAt b Y.link)
    {K : T.ColumnCut c r a b X.drawing Y.drawing} (h : HasStepShape K) :
    ∃ φ, IsCutEquiv N K φ := by
  obtain ⟨A, B, o, ρ, f, hf, hAB⟩ := exists_reidemeisterMap_of_hasStepShape hM h
  obtain ⟨m, g, hfT, hgT, hinv⟩ := TangleMaps.exists_inverse_of_isReidemeisterMap hf
  have h0 : (0 : ℤ) = (1 - (N : ℤ)) * 0 := by ring
  obtain ⟨F, hF, hFp, eF⟩ := exists_recast h0 rfl hfT (hp hf)
  obtain ⟨G, hG, hGp, eG⟩ := exists_recast h0 rfl hgT ((hp hf).inverse A.uncoloured hinv)
  have hh := hAB m hfT.1
  set α := comparisonIso hC X.drawing.generic (drawn X) A
  set β := comparisonIso hC Y.drawing.generic (drawn Y) B
  have hα := isComparison_comparisonIso hC X.drawing.generic (drawn X) A
  have hβ := isComparison_comparisonIso hC Y.drawing.generic (drawn Y) B
  obtain ⟨e₁, e₂⟩ :=
    FoamKom.homMk_comp_of_isHomotopyInverse (X := A.kom N) (Y := B.kom N) hinv
  refine ⟨α.hom ≫ FoamKom.homMk f ≫ β.inv, (isLocalEquiv_ends hcol hX hY).1
    ⟨?_, β.hom ≫ FoamKom.homMk g ≫ α.inv, ?_, ?_, ?_⟩⟩
  · refine hP (K.start hcol hX) (K.finish hcol hY) hcol hX hh hF hFp hα hβ ?_
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, eF]
  · refine hP (K.finish hcol hY) (K.start hcol hX) hcol hX (SectionsAdapted.symm hh) hG hGp hβ hα ?_
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, eG]
  · simp only [Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% e₁, Iso.hom_inv_id]
  · simp only [Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% e₂, Iso.hom_inv_id]

variable (N) in
/-- About each cusp, tangency or triple point of a fine surface there are elementary columns as
small as desired all of whose pairs of cuts have equivalences. -/
def HasSmallMoveEquivs : Prop :=
  ∀ {L₀ L₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁} {t a₀ b₀ s : ℝ}
    {F : Canon.CurveFamily},
    T.IsFine → t ∈ Icc (0 : ℝ) 1 → ¬ T.IsGenericOver t univ → T.IsSliceFamily a₀ b₀ F →
    s ∈ Ioo (0 : ℝ) 1 → a₀ + s * (b₀ - a₀) = t →
    ((∃ x, F.IsCuspAt s x) ∨ (∃ x y, F.IsTangencyAt s x y) ∨
      ∃ x y z, F.IsTripleAt s x y z) →
    ∀ δ > 0, ∃ (x : ℝ × ℝ) (r a b : ℝ), r < δ ∧ t - δ < a ∧ a < t ∧ t < b ∧ b < t + δ ∧
      ¬ T.IsGenericOver t {x} ∧ T.IsElementaryColumn x r a b 0 ∧
      ∀ {X Y : Canon.DrawnDiagram}, T.IsSliceAt a X.link → T.IsSliceAt b Y.link →
        ∀ K : T.ColumnCut x r a b X.drawing Y.drawing, ∃ φ, IsCutEquiv N K φ

/-- The theory of equivalences on the time interval from `u` to `v`, with any morphism for columns
that leave it. -/
abbrev intervalTheory (N : ℕ) (u v : ℝ) : Canon.LinkCobordism.ColumnTheory (FoamKom N) where
  obj := obj N
  IsColumnMap {_ _ _ _ _ s t _ _} K _ φ := Icc s t ⊆ Icc u v → IsCutEquiv N K φ
  IsRelabelMap := rel N

/-- The theory of equivalences on an interval is lawful. -/
theorem isLawful_intervalTheory (h : (equivTheory N).IsLawful) (u v : ℝ) :
    (intervalTheory N u v).IsLawful where
  exists_relabel := h.exists_relabel
  relabel_unique := h.relabel_unique
  relabel_refl := h.relabel_refl
  relabel_comp := h.relabel_comp
  withMotion {_ _ _ _ _ _ _ _ _ _ _ _ _ d _} M hplane hspace hcircle hφ hI :=
    h.withMotion (d := d) M hplane hspace hcircle (hφ hI)
  exists_missed hcol hX hY hout hgen K :=
    let ⟨φ, hφ⟩ := h.exists_missed hcol hX hY hout hgen K
    ⟨φ, fun _ => hφ⟩

/-- **A column of a fine surface whose events have small columns with equivalences has
equivalences**: small columns over its times compose to one. -/
theorem exists_isCutEquiv_of_eventEquivs (hC : HasComparisons N) (hL : HasLocalComparisons N)
    (hA : HasAdaptedDrawings) (hT : HasTangleAlgebra N) (hR : HasMissedRigidity N)
    (hfine : T.IsFine) (hcol : T.IsColumn c r a b) (hX : T.IsSliceAt a X.link)
    (hY : T.IsSliceAt b Y.link)
    (hE : ∀ τ ∈ Icc a b, ¬ T.IsGenericOver τ univ → ∀ δ > 0, ∃ (x : ℝ × ℝ) (r' a' b' : ℝ),
      r' < δ ∧ τ - δ < a' ∧ a' < τ ∧ τ < b' ∧ b' < τ + δ ∧ ¬ T.IsGenericOver τ {x} ∧
        T.IsElementaryColumn x r' a' b' 0 ∧
        ∀ {X Y : Canon.DrawnDiagram}, T.IsSliceAt a' X.link → T.IsSliceAt b' Y.link →
          ∀ K : T.ColumnCut x r' a' b' X.drawing Y.drawing, ∃ φ, IsCutEquiv N K φ)
    (K : T.ColumnCut c r a b X.drawing Y.drawing) : ∃ φ, IsCutEquiv N K φ := by
  have hlaw := isLawfulData hC hL hA hasCarriers hR
  have hlc := isLocalClosed hC hL hA hT hasCarriers hR
  have hlawI := isLawful_intervalTheory (isLawful_equivTheory hC hL hlaw) a b
  have hev : ∀ τ ∈ Icc (0 : ℝ) 1, ¬ T.IsGenericOver τ univ →
      (intervalTheory N a b).HasColumnMaps T τ := by
    intro τ hτ hn δ hδ
    by_cases hτab : τ ∈ Icc a b
    · obtain ⟨x', r', a', b', h₁, h₂, h₃, h₄, h₅, hx, hel', hmaps⟩ := hE τ hτab hn δ hδ
      exact ⟨x', r', a', b', 0, h₁, h₂, h₃, h₄, h₅, hx, hel', fun hX' hY' K' =>
        (hmaps hX' hY' K').imp fun φ hφ _ => hφ⟩
    · obtain ⟨y, r', a', b', d, h₁, h₂, h₃, h₄, h₅, hy, hel'⟩ : ∃ (y : ℝ × ℝ) (r' a' b' : ℝ)
          (d : ℤ), r' < δ ∧ τ - δ < a' ∧ a' < τ ∧ τ < b' ∧ b' < τ + δ ∧
            ¬ T.IsGenericOver τ {y} ∧ T.IsElementaryColumn y r' a' b' d := by
        rcases hfine.event τ hτ hn with ⟨p, rfl, hp, -, -, hgen⟩ |
          ⟨a₁, b₁, F', s', hF', hs', hst', hkind'⟩
        · obtain ⟨r', a', b', d, h⟩ := hfine.exists_morseTangleColumn hp hgen hδ
          refine ⟨_, r', a', b', d, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun h' => ?_,
            h.2.2.2.2.2⟩
          exact ((Set.union_compl_self {Canon.shadowPoint p} ▸ h'.union hgen).1 p
            ⟨hp.1.1, rfl, trivial⟩).1 hp.1
        · obtain ⟨y, r', a', b', h₁, h₂, h₃, h₄, h₅, hy, hel', -⟩ :=
            hfine.exists_moveTangleColumn hτ hn hF' hs' hst' hkind' hδ
          exact ⟨y, r', a', b', 0, h₁, h₂, h₃, h₄, h₅, hy, hel'⟩
      exact ⟨y, r', a', b', d, h₁, h₂, h₃, h₄, h₅, hy, hel', fun _ _ _ =>
        ⟨FoamKom.homMk (zeroMap N _ _), fun hsub => absurd (hsub ⟨h₃.le, h₄.le⟩) hτab⟩⟩
  obtain ⟨δ, hδ, hinner⟩ := hcol.exists_small_inner hfine
  obtain ⟨φ, hφ⟩ := ColumnTheory.hasSmallValues_of_isFine hlawI hfine hev δ 0 hδ a b X Y
    hcol.lt.le (fun _ => hcol.subset) hX hY
  refine ⟨φ, (isLocalEquiv_ends hcol hX hY).1 ?_⟩
  exact K.discInduction (Θ := intervalTheory N a b) hlawI hcol hX hY
    (fun S S' f => IsLocalEquiv S S' f)
    (fun _ _ _ _ _ hst htu h h' => h.comp hlc hC hA hT hcol hX hst htu h')
    (fun S S' _ hM _ hg => isLocalEquiv_redraw hlaw hlc S S' hM hg)
    (fun S S' hcol' hgen K' hout _ hg => (hg (Icc_subset_Icc S.time_mem.1 S'.time_mem.2)).missed
      hC hL hA hR hcol hX S S' hcol' hgen K' hout)
    (fun S S' _ hel hin K' _ hg => (hg (Icc_subset_Icc S.time_mem.1 S'.time_mem.2)).shrink
      hlc hC hL hA hT hcol hX S S' hel.toIsColumn hin)
    (fun {c' r' s t} hP hr' has htb => hinner hP hr' has htb) hφ

/-- **If some small columns about moves have equivalences, all have.** -/
theorem hasMoveEquivs_of_hasSmallMoveEquivs (hC : HasComparisons N) (hL : HasLocalComparisons N)
    (hA : HasAdaptedDrawings) (hT : HasTangleAlgebra N) (hR : HasMissedRigidity N)
    (hS : HasSmallMoveEquivs N) : HasMoveEquivs N := by
  intro L₀ L₁ T t a₀ b₀ s F hfine ht hev hF hs hst hkind
  have hclosed : IsClosed ({τ ∈ Icc (0 : ℝ) 1 | ¬ T.IsGenericOver τ univ} \ {t}) :=
    (hfine.finite.subset sdiff_subset).isClosed
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hclosed.isOpen_compl t fun h => h.2 rfl
  refine ⟨η, hη, fun {x r a b} _ ha hat htb hb _ hel _ {X Y} hX hY K _ =>
    exists_isCutEquiv_of_eventEquivs hC hL hA hT hR hfine hel.toIsColumn hX hY
      (fun τ hτab hn δ hδ => ?_) K⟩
  obtain rfl : τ = t := by
    by_contra hne
    exact hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]
                    constructor <;> linarith [hτab.1, hτab.2])
      ⟨⟨hel.subset hτab, hn⟩, hne⟩
  exact hS hfine ht hev hF hs hst hkind δ hδ

end FloerLinks.LocalMaps

end
