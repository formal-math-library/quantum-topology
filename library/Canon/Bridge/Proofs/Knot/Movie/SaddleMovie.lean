import Canon.Bridge.Proofs.Knot.Movie.FlatSaddle
import Canon.Bridge.Proofs.Knot.Movie.MovedDrawing
import Canon.Bridge.Proofs.Knot.Movie.PlanarStretch
import Canon.Bridge.Proofs.Knot.Movie.SaddleWindowPiece
import Canon.Bridge.Proofs.Knot.Movie.StillPiece

/-!
# The movie of a flat saddle

A flat saddle is isotopic, relative to its ends, to a cobordism with a movie of a relabelling, a
saddle over a disc and a relabelling. In the coordinates of a vertical isotopy that is switched on
about the time of the saddle that cobordism rests off a region, the crossings stay at their places
off the region, and the disc lies over the moved region.

## Main results

* `Canon.LinkCobordism.IsPlanarIsotopyPiece.pulled_crossingPoint_eq`;
* `Canon.LinkCobordism.IsFlatSaddle.exists_movie`.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Canon

open LinkHomology

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

namespace LinkCobordism

variable {L₀ L₁ L L' K : Link} {T : LinkCobordism L₀ L₁} {A : Set (ℝ × ℝ)} {h : ℝ}
  {M : SpaceTime} {D D₀ E E' : LinkDiagram} {a b : ℝ} {P : VerticalIsotopy}
  {Φ : SpaceTime ≃ SpaceTime} {σ : ℝ → ℝ}

/-- Seen in moving coordinates in which a surface rests off a region and has over it one point
over each place, the crossings of an isotopy of the plane stay at their places, off the region. -/
theorem IsPlanarIsotopyPiece.pulled_crossingPoint_eq {V : E.Drawing L} {V' : E'.Drawing L'}
    {N : E.Relabelling E'} (hN : T.IsPlanarIsotopyPiece a b V V' N) (hΦ' : Continuous Φ.symm)
    (hσ : ∀ τ x, Φ (x, τ) = (P.toEquiv (σ τ) x, τ)) (V₀ : D₀.Drawing K)
    (hout : ∀ τ ∈ Icc a b, ∀ x : R3, Φ (x, τ) ∈ T.carrier → (x 0, x 1) ∉ A → x ∈ K.image)
    (hinj : ∀ τ ∈ Icc a b, ∀ x y : R3, Φ (x, τ) ∈ T.carrier → Φ (y, τ) ∈ T.carrier →
      (x 0, x 1) ∈ A → (x 0, x 1) = (y 0, y 1) → x = y)
    (k : Fin E.numCrossings) :
    P.symm.plane (σ b) (V'.crossingPoint (N.crossing k)) = P.symm.plane (σ a)
        (V.crossingPoint k) := by
  obtain ⟨γ, W, hW, -⟩ := hN
  obtain ⟨hc, hca, hcb⟩ := hW k
  have hback : ∀ τ y, Φ.symm (y, τ) = (P.symm.toEquiv (σ τ) y, τ) := fun τ y => by
    rw [Equiv.symm_apply_eq, hσ]
    exact Prod.ext ((P.toEquiv (σ τ)).apply_symm_apply y).symm rfl
  set c := fun τ => P.symm.plane (σ τ) ((W τ).crossingPoint k)
  have hmem : ∀ τ ∈ Icc a b, c τ ∈ range V₀.crossingPoint := fun τ hτ => by
    have himg : ∀ x ∈ ((γ.link τ).movedBy P.symm (σ τ)).image, Φ (x, τ) ∈ T.carrier := by
      intro x hx
      rw [Link.image_movedBy] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      rw [← hback, Equiv.apply_symm_apply]
      exact (γ.isSliceAt τ hτ).1.superset hy
    have := (V₀.crossingPoint_mem_range_of_outside (A := A) ((W τ).movedBy P.symm (σ τ))
      (fun x hx => hout τ hτ x (himg x hx))
      (fun x hx y hy => hinj τ hτ x y (himg x hx) (himg y hy)) k).2
    rwa [LinkDiagram.Drawing.crossingPoint_movedBy] at this
  have hcont : ContinuousOn c (Icc a b) := by
    have h1 : ContinuousOn (fun τ =>
        shadowPoint (Φ.symm (flatPoint 0 ((W τ).crossingPoint k), τ))) (Icc a b) :=
      ((show Continuous shadowPoint by unfold shadowPoint; fun_prop).comp hΦ').comp_continuousOn
        (((contDiff_flatPoint 0).continuous.comp_continuousOn hc).prodMk continuousOn_id)
    refine h1.congr fun τ _ => ?_
    simp only [c, hback]
    exact (congrArg (P.symm.plane (σ τ)) (Prod.ext (by simp) (by simp))).trans
      (P.symm.shadow_toEquiv _ _).symm
  rw [← hcb, ← hca]
  exact (not_nontrivial_iff.1 fun hn =>
      IsPreconnected.infinite_of_nontrivial (isPreconnected_Icc.image _ hcont) hn
        ((finite_range _).subset (image_subset_iff.2 hmem)))
    (mem_image_of_mem _ (right_mem_Icc.2 γ.le)) (mem_image_of_mem _ (left_mem_Icc.2 γ.le))

/-- A flat saddle is isotopic to a cobordism with a movie of a relabelling, a saddle over a disc
and a relabelling; in the coordinates of a vertical isotopy switched on in the middle it rests off
the set, the crossings stay at their places, and the disc lies over the moved set. -/
theorem IsFlatSaddle.exists_movie (hT : T.IsFlatSaddle A h M) (V₀ : D₀.Drawing L₀)
    (V₁ : D.Drawing L₁) :
    ∃ (T₂ : LinkCobordism L₀ L₁) (P : VerticalIsotopy) (Φ : SpaceTime ≃ SpaceTime) (σ : ℝ → ℝ)
      (a c : ℝ) (C : LinkDiagram) (band : C.SaddleBand) (L L' : Link) (V : C.Drawing L)
      (V' : (C.saddle band).Drawing L') (pre : D₀.Relabelling C)
      (post : (C.saddle band).Relabelling D) (centre : ℝ × ℝ) (radius : ℝ),
      T.IsIsotopicRelBoundary T₂ ∧ 0 < a ∧ a < c ∧ c < 1 ∧
      T₂.IsSliceAt a L ∧ T₂.IsSliceAt c L' ∧
      (MovieStep.relabel pre).IsSweptOut T₂ 0 a V₀ V ∧
      (MovieStep.saddle C band).IsSweptOut T₂ a c V V' ∧
      (MovieStep.relabel post).IsSweptOut T₂ c 1 V' V₁ ∧
      ContDiff ℝ ∞ Φ ∧ Continuous Φ.symm ∧
      (∀ τ x, Φ (x, τ) = (P.toEquiv (σ τ) x, τ)) ∧
      (∀ x, P.toEquiv (σ 0) x = x) ∧ (∀ x, P.toEquiv (σ 1) x = x) ∧ σ c = σ a ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, ∀ x : R3, (x 0, x 1) ∉ A →
        (Φ (x, τ) ∈ T₂.carrier ↔ x ∈ L₀.image)) ∧
      V.IsSaddleOver V' centre radius ∧
      roundDisc centre radius ⊆ P.plane (σ a) '' A ∧
      (∀ k, V.crossingPoint (pre.crossing k) = P.plane (σ a) (V₀.crossingPoint k)) ∧
      (∀ k, V'.crossingPoint k = P.plane (σ a) (V₁.crossingPoint (post.crossing k))) ∧
      ∀ k, V₀.crossingPoint k ∉ A := by
  classical
  obtain ⟨T₁, T₂, P, F, ε, r, w, g, hflat, hiso, hF, hv, hone, hcar, hwin, ha0, hc1, hgen, hsub⟩ :=
    hT.exists_window V₀ V₁
  have hε := hwin.eps_pos
  choose τs hτs using hv
  set σ : ℝ → ℝ := fun τ => if |τ - M.2| ≤ ε then 1 else τs τ with hσdef
  have hσ : ∀ τ x, F 1 (x, τ) = (P.toEquiv (σ τ) x, τ) := fun τ x => by
    by_cases hτ : |τ - M.2| ≤ ε
    · simpa [σ, hτ] using hone x τ hτ
    · simpa [σ, hτ] using hτs τ x
  have hend : ∀ τ : ℝ, τ ∉ Ioo (0 : ℝ) 1 → ∀ x, P.toEquiv (σ τ) x = x := fun τ hτ x =>
    (Prod.ext_iff.1 ((hσ τ x).symm.trans (hF.eq_self 1 (x, τ) hτ))).1
  have hplane : ∀ τ : ℝ, τ ∉ Ioo (0 : ℝ) 1 → ∀ v, P.symm.plane (σ τ) v = v := fun τ hτ v => by
    have e : P.plane (σ τ) v = v := by simp [VerticalIsotopy.plane, hend τ hτ]
    conv_lhs => rw [← e]
    exact P.plane_symm_plane _ v
  have hmid : σ (M.2 - ε) = 1 ∧ σ (M.2 + ε) = 1 := by
    constructor <;> simp [σ, abs_of_pos hε]
  have hrest : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x : R3, (x 0, x 1) ∉ A →
      (F 1 (x, τ) ∈ T₂.carrier ↔ x ∈ L₀.image) := fun τ hτ x hx => by
    rw [hcar, (F 1).injective.mem_set_image]
    exact hflat.outside τ hτ x hx
  have hinj : ∀ τ : ℝ, ∀ x y : R3, F 1 (x, τ) ∈ T₂.carrier → F 1 (y, τ) ∈ T₂.carrier →
      (x 0, x 1) ∈ A → (x 0, x 1) = (y 0, y 1) → x = y := fun τ x y hx hy => by
    rw [hcar, (F 1).injective.mem_set_image] at hx hy
    exact hflat.eq_of_shadow_eq hx hy
  have hF' : Continuous (F 1).symm := (contDiff_symm_apply_one hF.contDiff_symm).continuous
  have hI : ∀ τ ∈ Icc (M.2 - ε) (M.2 + ε), τ ∈ Icc (0 : ℝ) 1 := fun τ hτ =>
    ⟨ha0.le.trans hτ.1, hτ.2.trans hc1.le⟩
  have hne : M.2 - ε ≤ M.2 + ε := by linarith
  obtain ⟨C, L, hL, ⟨V⟩⟩ := T₂.exists_drawing_of_isGenericOver (hI _ (left_mem_Icc.2 hne))
    (hgen _ (hI _ (left_mem_Icc.2 hne)) (by linarith : M.2 - ε < M.2).ne)
  obtain ⟨C', L', hL', ⟨U⟩⟩ := T₂.exists_drawing_of_isGenericOver (hI _ (right_mem_Icc.2 hne))
    (hgen _ (hI _ (right_mem_Icc.2 hne)) (by linarith : M.2 < M.2 + ε).ne')
  obtain ⟨band, V', hover, hstep⟩ := hwin.exists_isSaddleOver hL hL' V U
  obtain ⟨pre, hpre⟩ := T₂.exists_isPlanarIsotopyPiece_of_isGenericOver ha0
    (Icc_subset_Icc_right (by linarith))
    (fun τ hτ => hgen τ ⟨hτ.1, by linarith [hτ.2]⟩ (by intro e; linarith [hτ.2]))
    V₀ V T₂.slice_zero hL
  obtain ⟨post, hpost⟩ := T₂.exists_isPlanarIsotopyPiece_of_isGenericOver hc1
    (Icc_subset_Icc_left (by linarith))
    (fun τ hτ => hgen τ ⟨by linarith [hτ.1], hτ.2⟩ (by intro e; linarith [hτ.1]))
    V' V₁ hL' T₂.slice_one
  have hin₁ : ∀ τ ∈ Icc (0 : ℝ) (M.2 - ε), τ ∈ Icc (0 : ℝ) 1 := fun τ hτ =>
    ⟨hτ.1, by linarith [hτ.2]⟩
  have hin₃ : ∀ τ ∈ Icc (M.2 + ε) (1 : ℝ), τ ∈ Icc (0 : ℝ) 1 := fun τ hτ =>
    ⟨by linarith [hτ.1], hτ.2⟩
  have hkept₁ : ∀ k, P.symm.plane 1 (V.crossingPoint (pre.crossing k)) = V₀.crossingPoint k :=
    fun k => by
      have := hpre.pulled_crossingPoint_eq hF' hσ V₀
        (fun τ hτ x hx hxA => (hrest τ (hin₁ τ hτ) x hxA).1 hx) (fun τ _ => hinj τ) k
      rwa [hmid.1, hplane 0 (by simp)] at this
  have hkept₃ : ∀ k, V₁.crossingPoint (post.crossing k) = P.symm.plane 1 (V'.crossingPoint k) :=
    fun k => by
      have := hpost.pulled_crossingPoint_eq hF' hσ V₀
        (fun τ hτ x hx hxA => (hrest τ (hin₃ τ hτ) x hxA).1 hx) (fun τ _ => hinj τ) k
      rwa [hmid.2, hplane 1 (by simp)] at this
  have hback : ∀ v, P.plane 1 (P.symm.plane 1 v) = v := P.symm.plane_symm_plane 1
  refine ⟨T₂, P, F 1, σ, M.2 - ε, M.2 + ε, C, band, L, L', V, V', pre, post, (0, 0), r, hiso, ha0,
    by linarith, hc1, hL, hL', hpre, hstep, hpost, contDiff_apply_one hF.contDiff, hF', hσ,
    hend 0 (by simp), hend 1 (by simp), hmid.2.trans hmid.1.symm, hrest, hover,
    by rw [hmid.1]; exact hsub, fun k => ?_, fun k => ?_, fun k => ?_⟩
  · rw [hmid.1, ← hkept₁, hback]
  · rw [hmid.1, hkept₃, hback]
  · exact (V₀.crossingPoint_mem_range_of_outside V₀
      (fun x hx hxA => (hflat.outside 0 (left_mem_Icc.2 zero_le_one) x hxA).1
        (T₁.slice_zero.1.superset hx))
      (fun x hx y hy => hflat.eq_of_shadow_eq (t := 0) (T₁.slice_zero.1.superset hx)
        (T₁.slice_zero.1.superset hy)) k).1

end LinkCobordism

end Canon

end
