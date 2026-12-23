/-
Two arcs of a side cut off by discs over the same region of the surface.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Proofs.CappedSphere
import Canon.Lemmas.FloerAnalysis.MOV.DiscEnds
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.ArcNormalChart
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.NormalChartExists

/-!
# Normal charts over a common shadow

Two straight knots cut off discs of one side of a surface, which run to the surface off curves
that cut the side into a ball.  If the knots meet the surface in the same points, their arcs in the
side have normal charts over the same parametrised plane of the surface.

## Main definitions and results

* `FloerAnalysis.MOV.IsArcDisc`: a disc between the surface and the arc of a knot in a side.
* `FloerAnalysis.MOV.exists_commonCharts`: the normal charts.
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

namespace FloerAnalysis.MOV

section Disc

variable {X : Type*} [TopologicalSpace X] {A F C R R' : Set X} {D D' : closedBall (0 : ℂ) 1 → X}

/-- The embedded disc `D` of the side `A` off the circles `C` is bounded by an arc of the surface
`F` and by all of the knot `R` in the side. -/
structure IsArcDisc (A F C R : Set X) (D : closedBall (0 : ℂ) 1 → X) : Prop where
  isEmbedding : IsEmbedding D
  range_subset : range D ⊆ A \ C
  mem_surface_iff : ∀ x, D x ∈ F ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im
  mem_knot_iff : ∀ x, D x ∈ R ↔ ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0
  inter_subset : R ∩ A ⊆ range D

namespace IsArcDisc

/-- The arc is the lower half of the rim. -/
theorem image_eq (h : IsArcDisc A F C R D) :
    D '' {x | ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0} = R ∩ A := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(h.mem_knot_iff x).2 hx, (h.range_subset (mem_range_self x)).1⟩
  · intro hy
    obtain ⟨x, rfl⟩ := h.inter_subset hy
    exact ⟨x, (h.mem_knot_iff x).1 hy.1, rfl⟩

/-- The knot meets the surface in the ends of the diameter. -/
theorem mem_inter_iff (h : IsArcDisc A F C R D) (x : closedBall (0 : ℂ) 1) :
    D x ∈ R ∩ F ↔ (x : ℂ) = -1 ∨ (x : ℂ) = 1 := by
  rw [Set.mem_inter_iff, h.mem_knot_iff, h.mem_surface_iff, ← norm_eq_one_and_im_eq_zero_iff]
  exact ⟨fun h => ⟨h.1.1, le_antisymm h.1.2 h.2.2⟩, fun h => ⟨⟨h.1, h.2.le⟩, h.1, h.2.ge⟩⟩

/-- Of two discs for knots which meet the surface in the same points one can be reflected, so that
the discs have the same corners. -/
theorem exists_sameCorners (h : IsArcDisc A F C R D) (h' : IsArcDisc A F C R' D') (hF : F ⊆ A)
    (hR : R ∩ F = R' ∩ F) :
    ∃ E, IsArcDisc A F C R' E ∧
      ∀ x : closedBall (0 : ℂ) 1, (x : ℂ) = -1 ∨ (x : ℂ) = 1 → E x = D x := by
  have hpair : R' ∩ F = {D' (discEnd (-1) (by simp)), D' (discEnd 1 (by simp))} := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, rfl⟩ := h'.inter_subset ⟨hy.1, hF hy.2⟩
      exact ((h'.mem_inter_iff x).1 hy).imp (fun e => congrArg D' (Subtype.ext e))
        fun e => congrArg D' (Subtype.ext e)
    · rintro (rfl | rfl)
      exacts [(h'.mem_inter_iff _).2 (.inl rfl), (h'.mem_inter_iff _).2 (.inr rfl)]
  obtain ⟨E, hE, hr, hy, hm, hp⟩ := exists_sameEnds h.isEmbedding.injective h'.isEmbedding
    fun x => by rw [← hpair, ← hR]; exact h.mem_inter_iff x
  refine ⟨E, ⟨hE, hr ▸ h'.range_subset, fun x => ?_, fun x => ?_, hr ▸ h'.inter_subset⟩, ?_⟩
  · obtain ⟨y, e, hn, hi⟩ := hy x
    rw [e, h'.mem_surface_iff, hn, hi]
  · obtain ⟨y, e, hn, hi⟩ := hy x
    rw [e, h'.mem_knot_iff, hn, hi]
  · rintro x (hx | hx)
    · rwa [show x = discEnd (-1) (by simp) from Subtype.ext hx]
    · rwa [show x = discEnd 1 (by simp) from Subtype.ext hx]

end IsArcDisc

end Disc

open Canon BorderedFloer.Gluing

variable {M : ClosedOrientedManifold 3} {S : Type} [TopologicalSpace S] [CompactSpace S]
  [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  {A : Set M.carrier} {u : S × ℝ → M.carrier} {ι : Type*} [Finite ι] {c : ι → Set M.carrier}
  {G : EuclideanSpace ℝ (Fin 3) → M.carrier}
  {d : ι × Bool → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}

/-- **Normal charts over a common shadow.** The arcs in a side of two straight knots, which meet the
surface in the same points and bound discs with arcs of the surface off curves which cut the side
into a ball, have normal charts over the same parametrised plane. -/
theorem exists_commonCharts (hu : Bridge.IsSideBicollar A u) (hcut : IsBallCut A (frontier A) c G d)
    (hcl : ∀ i, IsClosed (c i)) {K K' : Knot.Link (𝓡 3) M.carrier 1}
    (hc : ∀ i, BoundsOff A (range (K 0)) (c i)) {D D₀ : closedBall (0 : ℂ) 1 → M.carrier}
    (hD : IsArcDisc A (frontier A) (⋃ i, c i) (range (K 0)) D)
    (hD₀ : IsArcDisc A (frontier A) (⋃ i, c i) (range (K' 0)) D₀)
    (hKK' : range (K 0) ∩ frontier A = range (K' 0) ∩ frontier A)
    (hst : ∀ p, u (p, 0) ∈ range (K 0) → IsStraightAt u (range (K 0)) p)
    (hst' : ∀ p, u (p, 0) ∈ range (K' 0) → IsStraightAt u (range (K' 0)) p) :
    ∃ σ η η' ψ ψ', IsNormalChart u A σ η (range (K 0) ∩ A) ψ ∧
      IsNormalChart u A σ η' (range (K' 0) ∩ A) ψ' := by
  obtain ⟨D', hD', hcor⟩ := hD.exists_sameCorners hD₀ hu.isClosed.frontier_subset hKK'
  have hC : IsOpen (⋃ i, c i)ᶜ := (isClosed_iUnion_of_finite hcl).isOpen_compl
  obtain ⟨σ, η, α, J, hσ, hσi, hη, hα, hαi, hαd, hend, hαI, hJ, hJ0, hJ1, hJm, hJα, him, hcorD⟩ :=
    exists_arcHalfDisc hu (L := K) hD.isEmbedding (hD.range_subset.trans sdiff_subset)
      hD.mem_surface_iff hD.mem_knot_iff hst hC fun x hx => (hD.range_subset hx).2
  obtain ⟨σ', η', α', J', hσ', hσi', hη', hα', hαi', hαd', hend', hαI', hJ', hJ0', hJ1', hJm',
    hJα', him', hcorD'⟩ :=
    exists_arcHalfDisc hu (L := K') hD'.isEmbedding (hD'.range_subset.trans sdiff_subset)
      hD'.mem_surface_iff hD'.mem_knot_iff hst' hC fun x hx => (hD'.range_subset hx).2
  obtain ⟨ε', ψ', hN', -⟩ := exists_normalChart (Manifold.Orientation.ofOther M.orientation) hu hσ'
    hσi' hη' hα' hαi' (fun t _ => hαd' t) hend' hαI' hJ' hJ0' hJ1' (fun q hq => (hJm' hq).2) hJα'
    isOpen_univ (fun q _ => mem_univ _)
  -- the two shadows have the same ends
  set neg : closedBall (0 : ℂ) 1 := ⟨-1, by simp⟩
  set one : closedBall (0 : ℂ) 1 := ⟨1, by simp⟩
  have hinj : ∀ {p q : S}, u (p, 0) = u (q, 0) → p = q := fun {p q} h =>
    (Prod.ext_iff.1 (hu.injective h)).1
  have hm : σ !₂[-1, 0] = σ' !₂[-1, 0] := hinj (((hcorD neg).1 rfl).trans
    ((hcor neg (.inl rfl)).symm.trans ((hcorD' neg).1 rfl).symm))
  have hp : σ !₂[1, 0] = σ' !₂[1, 0] := hinj (((hcorD one).2 rfl).trans
    ((hcor one (.inr rfl)).symm.trans ((hcorD' one).2 rfl).symm))
  have h1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (-1 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by
    simp
  have hseg : Continuous fun x : ℝ => (!₂[x, 0] : EuclideanSpace ℝ (Fin 2)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)
  have hu0 : Continuous fun p : S => u (p, (0 : ℝ)) :=
    hu.isLocalDiffeomorph.contMDiff.continuous.comp (by fun_prop)
  have hsh : ∀ {τ : EuclideanSpace ℝ (Fin 2) → S} {J : ℝ × ℝ → M.carrier},
      (∀ s ∈ Icc (-1 : ℝ) 1, J (s, 1) = u (τ !₂[s, 0], 0)) →
      MapsTo J (Icc (-1) 1 ×ˢ Icc 0 1) ((⋃ i, c i)ᶜ ∩ A) →
      MapsTo (fun s : ℝ => u (τ !₂[s, 0], 0)) (Icc (-1) 1) (frontier A \ ⋃ i, c i) :=
    fun {τ J} hJ hJm s hs => ⟨by rw [hu.frontier_eq]; exact mem_range_self _, by
      show u (τ !₂[s, 0], 0) ∉ _
      rw [← hJ s hs]; exact (hJm ⟨hs, h1.2.2⟩).1⟩
  have hne : ∀ {τ : EuclideanSpace ℝ (Fin 2) → S}, Injective τ → ∀ {s t : ℝ}, s ≠ t →
      u (τ !₂[s, 0], 0) ≠ u (τ !₂[t, 0], 0) := fun {τ} hτ {s t} hst he => hst (by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) (hτ (hinj he)))
  obtain ⟨H, hH, hH0, hH1, hHA, hHK⟩ := hcut.exists_homotopy_arcs isClosed_frontier hc
    (a := fun s => u (σ !₂[s, 0], 0)) (b := fun s => u (σ' !₂[s, 0], 0))
    (hu0.comp (hσ.contMDiff.continuous.comp hseg)).continuousOn
    (hu0.comp (hσ'.contMDiff.continuous.comp hseg)).continuousOn
    (hsh (fun s hs => (hJ0 s hs).2) hJm) (hsh (fun s hs => (hJ0' s hs).2) hJm')
    ⟨by simp only [hm], by simp only [hp]⟩ (hne hσi (by norm_num))
    (fun s hs => ⟨hne hσi hs.1.ne', hne hσi hs.2.ne⟩)
    (fun s hs => by simp only [hm, hp]; exact ⟨hne hσi' hs.1.ne', hne hσi' hs.2.ne⟩)
    (by
      intro y hy
      obtain ⟨x, rfl⟩ := hD.inter_subset ⟨hy.1, hu.isClosed.frontier_subset hy.2⟩
      exact ((hD.mem_inter_iff x).1 hy).imp (fun hx => ((hcorD x).1 hx).symm)
        fun hx => ((hcorD x).2 hx).symm)
  -- the half disc followed by the homotopy of the shadows
  set T : ℝ × ℝ → M.carrier := fun q =>
    if q.2 ≤ 1 / 2 then J (q.1, 2 * q.2) else H (q.1, 2 * q.2 - 1)
  have hlow : ∀ q : ℝ × ℝ, q.2 ≤ 1 / 2 → T q = J (q.1, 2 * q.2) := fun q hq => if_pos hq
  have hhigh : ∀ q : ℝ × ℝ, q.1 ∈ Icc (-1 : ℝ) 1 → 1 / 2 ≤ q.2 → T q = H (q.1, 2 * q.2 - 1) :=
    fun q hq h => by
      rcases h.eq_or_lt with h | h
      · rw [hlow q h.ge, ← h, show 2 * (1 / 2 : ℝ) = 1 by norm_num, sub_self, (hJ0 _ hq).2,
          (hH0 _ hq).1]
      · exact if_neg h.not_ge
  have hα0 : α (-1) = u (σ !₂[-1, 0], 0) ∧ α 1 = u (σ !₂[1, 0], 0) := by
    simpa using hend 0 ⟨le_rfl, hη⟩
  rw [hD.image_eq] at him
  rw [hD'.image_eq] at him'
  have hTc : ContinuousOn T (Icc (-1) 1 ×ˢ Icc 0 1) := by
    rw [← Icc_union_Icc_eq_Icc (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num), prod_union]
    refine ((hJ.comp (Continuous.continuousOn (f := fun q : ℝ × ℝ => (q.1, 2 * q.2)) (by fun_prop))
      fun q hq => ⟨hq.1, by linarith [hq.2.1], by linarith [hq.2.2]⟩).congr
      fun q hq => hlow q hq.2.2).union_of_isClosed ((hH.comp (Continuous.continuousOn
        (f := fun q : ℝ × ℝ => (q.1, 2 * q.2 - 1)) (by fun_prop))
      fun q hq => ⟨hq.1, by linarith [hq.2.1], by linarith [hq.2.2]⟩).congr
      fun q hq => hhigh q hq.1 hq.2.1) (isClosed_Icc.prod isClosed_Icc)
      (isClosed_Icc.prod isClosed_Icc)
  obtain ⟨ε, ψ, hN, -⟩ := exists_normalChart (Manifold.Orientation.ofOther M.orientation) hu hσ'
    hσi' hη hα hαi (fun t _ => hαd t) (by rw [← hm, ← hp]; exact hend) hαI hTc
    (fun s hs => ⟨by rw [hlow (s, 0) (by norm_num), mul_zero, (hJ0 s hs).1], by
      rw [hhigh (s, 1) hs (by norm_num), show 2 * (1 : ℝ) - 1 = 1 by norm_num, (hH0 s hs).2]⟩)
    (fun t ht => by
      rcases le_total t (1 / 2) with h | h
      · rw [hlow (-1, t) h, hlow (1, t) h]
        exact hJ1 _ ⟨by linarith [ht.1], by linarith⟩
      · rw [hhigh (-1, t) h1.1 h, hhigh (1, t) h1.2.1 h, hα0.1, hα0.2]
        exact hH1 _)
    (fun q hq => by
      rcases le_total q.2 (1 / 2) with h | h
      · rw [hlow q h]
        have hmem : (q.1, 2 * q.2) ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
          ⟨hq.1, by linarith [hq.2.1], by linarith⟩
        exact (hJm hmem).2
      · rw [hhigh q hq.1 h]
        exact hHA _)
    (fun s hs t ht => by
      rcases le_total t (1 / 2) with h | h
      · rw [hlow (s, t) h]
        exact hJα s hs _ ⟨by linarith [ht.1], by linarith⟩
      · rw [hhigh (s, t) (Ioo_subset_Icc_self hs) h]
        exact fun hmem => hHK s hs _ (him.le hmem).1)
    isOpen_univ (fun q _ => mem_univ _)
  exact ⟨σ', ε, ε', ψ, ψ', him ▸ hN, him' ▸ hN'⟩

end FloerAnalysis.MOV
end
