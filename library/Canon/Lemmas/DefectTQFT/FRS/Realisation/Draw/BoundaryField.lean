/-
Contents of discs at boundary insertions.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.Absorb
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.BandPart
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.BoundarySetting
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.CollarMap
import Canon.Lemmas.DefectTQFT.FRS.SurfacePairs

/-!
# Contents at boundary insertions

A disc at a boundary insertion holds two rectangles in the coordinates at the point: the field,
across the lower part of the line of the module ribbons, and above it a vertex for the inner rays,
joined to the field by a piece of the line.  The ribbon of the insertion comes up the line of the
collar into the bottom of the field.

## Main results

* `DefectTQFT.FRS.nonempty_content_boundaryField`: these discs have contents.
-/

open CategoryTheory MonoidalCategory Set Metric Filter RibbonGraphB
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open Net (Plane Disc)

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}

omit [RightRigidCategory C] in
/-- A part of the boundary near an insertion has the labels of the two sides. -/
theorem exists_nhds_side_label (b : X.Bdry) :
    ∃ N ∈ 𝓝 (X.bdryPt b), ∃ v : TangentSpace (𝓡∂ 2) (X.bdryPt b),
      IsBoundaryPositive X.orientation (X.bdryPt b) v ∧
      (∀ b', X.bdryPt b' ∈ N → X.bdryPt b' = X.bdryPt b) ∧
      ∀ y : ↥((𝓡∂ 2).boundary X.carrier \ range X.bdryPt), y.1 ∈ N →
        (0 < (extChartAt (𝓡∂ 2) (X.bdryPt b) y.1 1 -
            extChartAt (𝓡∂ 2) (X.bdryPt b) (X.bdryPt b) 1) * tangentCoord v 1 →
          X.segmentLabel y = X.bdrySource b) ∧
        ((extChartAt (𝓡∂ 2) (X.bdryPt b) y.1 1 -
            extChartAt (𝓡∂ 2) (X.bdryPt b) (X.bdryPt b) 1) * tangentCoord v 1 < 0 →
          X.segmentLabel y = X.bdryTarget b) := by
  obtain ⟨s, hs0, hs⟩ := exists_sign_isBoundaryPositive X.orientation (X.bdryPt b)
  have hv : IsBoundaryPositive X.orientation (X.bdryPt b)
      (show TangentSpace (𝓡∂ 2) (X.bdryPt b) from EuclideanSpace.single 1 s) := by
    refine (hs _).2 ⟨by simp [tangentCoord], ?_⟩
    have : 0 < s * s := mul_self_pos.2 hs0
    simpa [tangentCoord] using this
  obtain ⟨O, hO, hlab⟩ := X.segmentLabel_near b _ hv
  refine ⟨O ∩ (range X.bdryPt \ {X.bdryPt b})ᶜ, inter_mem hO
    (((finite_range _).sdiff.isClosed.isOpen_compl).mem_nhds fun h => h.2 rfl), _, hv,
    fun b' hb' => by_contra fun hne => hb'.2 ⟨⟨b', rfl⟩, hne⟩, fun y hy => hlab y hy.1⟩

namespace IsBoundaryChart

variable {P : Model D} {G : Set X.carrier} {W : Disc X.carrier} {n : ℕ} {θ : Fin n → ℝ → ℝ}
  {Φ : Plane → X.carrier} {δ r M : ℝ} {up lo : Fin n} {γ : Fin n → ℝ → Plane} {g : ℝ → ℝ}

/-- **The line of the collar up to the coordinates at the point**: from depth `1 / 2` to the depth
`1 - τ`, where its place is `g τ`. -/
theorem exists_leg (hc : IsBoundaryChart P G W θ Φ δ r M up lo γ g)
    (hb : W.centrePt ∈ (𝓡∂ 2).boundary X.carrier) {τ : ℝ} (hτ : τ ∈ Ioo 0 δ) (hτ2 : τ < 1 / 2)
    (hbox : (!₂[τ, g τ] : Plane) ∈ chartBox δ) :
    ∃ f : ℝ → X.carrier, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ f (Icc 0 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) f (Icc 0 1) s 1 ≠ 0) ∧
      InjOn f (Icc 0 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, P.depth (f s) = 1 / 2 + s * (1 / 2 - τ)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, P.proj (f s) = W.centrePt) ∧
      f 1 = Φ !₂[τ, g τ] ∧
      (∃ c > (0 : ℝ), -outward true •
        (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) f (Icc 0 1) 1 1 : EuclideanSpace ℝ (Fin 2)) =
          c • drawDeriv Φ (chartBox δ) !₂[τ, g τ] !₂[1, derivWithin g (Icc 0 δ) τ]) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ chartBox δ, f s = Φ x →
        x 0 = 1 / 2 - s * (1 / 2 - τ) ∧ x 1 = g (x 0) := by
  obtain ⟨η, Ψ, hΨ⟩ := exists_isCollarMap X.orientation P.isCollar hb
  obtain ⟨hg0, hgs, hgd⟩ := hc.collar_smooth
  set κ := 1 / 2 - τ with hκ
  have hκ0 : 0 < κ := by linarith
  set T : ℝ → ℝ := fun s => 1 / 2 - s * κ with hT
  set c₀ : ℝ → Plane := fun s => !₂[1 / 2 + s * κ, 0] with hc₀
  set f : ℝ → X.carrier := fun s => Ψ (c₀ s) with hf
  have hTI : ∀ s ∈ Icc (0 : ℝ) 1, T s ∈ Icc τ (1 / 2) := fun s hs => by
    constructor <;> simp only [hT, hκ] <;> nlinarith [hs.1, hs.2, hτ.1]
  have hc₀box : MapsTo c₀ (Icc 0 1) (collarBox η) := fun s hs => by
    refine ⟨?_, by simp [hc₀, hΨ.pos]⟩
    have := hTI s hs
    simp [hc₀, hT] at this ⊢
    constructor <;> linarith [this.1, this.2, hτ.1]
  have hc₀c : ContDiff ℝ ∞ c₀ := by
    refine (contDiff_piLp 2).2 fun i => ?_
    fin_cases i <;> simp [hc₀] <;> fun_prop
  have hc₀d : ∀ s ∈ Icc (0 : ℝ) 1, derivWithin c₀ (Icc 0 1) s = !₂[κ, 0] := fun s hs => by
    refine HasDerivWithinAt.derivWithin ?_ (uniqueDiffOn_Icc zero_lt_one s hs)
    rw [hasDerivWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_euclidean]
    intro i
    fin_cases i
    · have := ((((hasDerivAt_id s).mul_const κ).const_add (1 / 2)).hasDerivWithinAt
        (s := Icc 0 1)).hasFDerivWithinAt
      refine (this.congr_fderiv ?_).congr (fun x _ => by simp [hc₀]) (by simp [hc₀])
      ext
      simp
    · refine ((hasFDerivWithinAt_const (𝕜 := ℝ) (E := ℝ) (0 : ℝ) s (Icc 0 1)).congr_fderiv
        ?_).congr (fun x _ => by simp [hc₀]) (by simp [hc₀])
      ext
      simp
  have hfs : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ f (Icc 0 1) :=
    hΨ.drawing.smooth.comp hc₀c.contDiffOn.contMDiffOn hc₀box
  have hfd : ∀ s ∈ Icc (0 : ℝ) 1, P.depth (f s) = 1 - T s := fun s hs => by
    rw [hf, hΨ.depth_eq _ (hc₀box hs)]
    simp [hc₀, hT]
    ring
  have hfp : ∀ s ∈ Icc (0 : ℝ) 1, P.proj (f s) = W.centrePt := fun s hs =>
    hΨ.proj_line _ (hc₀box hs) (by simp [hc₀])
  have hflt : ∀ s ∈ Icc (0 : ℝ) 1, P.depth (f s) < 1 := fun s hs => by
    rw [hfd s hs]
    linarith [(hTI s hs).1, hτ.1]
  have hfreg : ∀ s ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) f (Icc 0 1) s 1 ≠ 0 :=
    fun s hs e => by
    have h0 : derivWithin c₀ (Icc 0 1) s = 0 :=
      hΨ.drawing.injective_drawDeriv (hc₀box hs) (by
        rw [map_zero]
        exact (hΨ.drawing.mfderivWithin_comp hc₀c.contDiffOn hc₀box hs).symm.trans e)
    rw [hc₀d s hs] at h0
    exact hκ0.ne' (by simpa using congrArg (fun x : Plane => x 0) h0)
  have hfinj : InjOn f (Icc 0 1) := fun s hs s' hs' e => by
    have e' := congrArg P.depth e
    rw [hfd s hs, hfd s' hs'] at e'
    simpa [hT, hκ0.ne'] using e'
  -- in the coordinates at the point
  have hcurve : ∀ s ∈ Icc (0 : ℝ) 1, (!₂[T s, g (T s)] : Plane) ∈ chartBox δ →
      f s = Φ !₂[T s, g (T s)] := fun s hs hb' => by
    have hT0 : 0 ≤ T s := hτ.1.le.trans (hTI s hs).1
    have hd : P.depth (Φ !₂[T s, g (T s)]) = 1 - T s := by simp [hc.depth_eq _ hb']
    have hp : P.proj (Φ !₂[T s, g (T s)]) = W.centrePt :=
      (hc.collar _ hb' (by simpa using hT0)).2 (by simp)
    exact P.isCollar.2.2.2.2.injOn (hflt s hs).le (hd.le.trans (by linarith))
      (Prod.ext ((hfp s hs).trans hp.symm) ((hfd s hs).trans hd.symm))
  have hT1 : T 1 = τ := by simp [hT, hκ]
  have hend : f 1 = Φ !₂[τ, g τ] := by
    rw [hcurve 1 (right_mem_Icc.2 zero_le_one) (by rw [hT1]; exact hbox), hT1]
  have hvel : ∃ c > (0 : ℝ), -outward true •
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) f (Icc 0 1) 1 1 : EuclideanSpace ℝ (Fin 2)) =
        c • drawDeriv Φ (chartBox δ) !₂[τ, g τ] !₂[1, derivWithin g (Icc 0 δ) τ] := by
    refine ⟨κ, hκ0, ?_⟩
    set c₁ : ℝ → Plane := fun s => !₂[T s, g (T s)] with hc₁
    have hTd : HasDerivAt T (-κ) 1 :=
      (((hasDerivAt_id (1 : ℝ)).mul_const κ).const_sub (1 / 2)).congr_deriv (by ring)
    have hgd' : HasDerivAt g (derivWithin g (Icc 0 δ) τ) (T 1) := by
      rw [hT1]
      exact (hgs.differentiableOn (by simp) τ (Ioo_subset_Icc_self hτ)).hasDerivWithinAt
        |>.hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)
    have hc₁d : HasFDerivAt c₁ (ContinuousLinearMap.toSpanSingleton ℝ
        (!₂[-κ, derivWithin g (Icc 0 δ) τ * -κ] : Plane)) 1 := by
      rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
      intro i
      rw [hasFDerivWithinAt_univ]
      fin_cases i
      · refine (hTd.hasFDerivAt.congr_fderiv ?_).congr_of_eventuallyEq
          (Eventually.of_forall fun x => by simp [hc₁])
        ext
        simp
      · refine ((hgd'.comp 1 hTd).hasFDerivAt.congr_fderiv ?_).congr_of_eventuallyEq
          (Eventually.of_forall fun x => by simp [hc₁])
        ext
        simp
    have h1 : c₁ 1 = !₂[τ, g τ] := by simp [hc₁, hT1]
    have hev : ∀ᶠ s in 𝓝[Icc 0 1] (1 : ℝ), c₁ s ∈ chartBox δ := nhdsWithin_le_nhds
      (hc₁d.continuousAt.preimage_mem_nhds ((isOpen_chartBox δ).mem_nhds (h1.symm ▸ hbox)))
    set R : Set ℝ := {s | s ∈ Icc (0 : ℝ) 1 ∧ c₁ s ∈ chartBox δ}
    have hR : R ∈ 𝓝[Icc 0 1] (1 : ℝ) := inter_mem self_mem_nhdsWithin hev
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) R (1 : ℝ) :=
      ((uniqueDiffOn_Icc zero_lt_one 1 (right_mem_Icc.2 zero_le_one)).mono_nhds
        (nhdsWithin_le_iff.2 hR)).uniqueMDiffWithinAt
    have h2 := ((hc.drawing.hasMFDerivWithinAt (h1.symm ▸ hbox : c₁ 1 ∈ chartBox δ)).comp 1
      hc₁d.hasMFDerivAt.hasMFDerivWithinAt fun s (hs : s ∈ R) => hs.2).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun s (hs : s ∈ R) => hcurve s hs.1 hs.2)
      (hcurve 1 (right_mem_Icc.2 zero_le_one) (by rw [hT1]; exact hbox))
    have h3 := ((hfs 1 (right_mem_Icc.2 zero_le_one)).mdifferentiableWithinAt (n := ∞)
      (by simp)).hasMFDerivWithinAt.mono (show R ⊆ Icc 0 1 from fun s hs => hs.1)
    refine (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => -outward true • L 1)
      (hu.eq h3 h2)).trans ?_
    show -outward true • drawDeriv Φ (chartBox δ) (c₁ 1) (ContinuousLinearMap.toSpanSingleton ℝ
      (!₂[-κ, derivWithin g (Icc 0 δ) τ * -κ] : Plane) (1 : ℝ)) = _
    rw [h1, ContinuousLinearMap.toSpanSingleton_apply, one_smul, ← map_smul, ← map_smul]
    congr 1
    ext i
    fin_cases i <;> simp [outward]
    ring
  have hfx : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ chartBox δ, f s = Φ x →
      x 0 = T s ∧ x 1 = g (x 0) := fun s hs x hx e => by
    have hd := congrArg P.depth e
    rw [hfd s hs, hc.depth_eq _ hx] at hd
    have hx0 : x 0 = T s := by linarith
    exact ⟨hx0, (hc.collar x hx (hx0 ▸ hτ.1.le.trans (hTI s hs).1)).1 (e ▸ hfp s hs)⟩
  exact ⟨f, hfs, hfreg, hfinj, fun s hs => (hfd s hs).trans (by simp only [hT]; ring), hfp, hend,
    hvel, hfx⟩

end IsBoundaryChart

set_option maxHeartbeats 2000000 in
-- one long construction
/-- **The content of a boundary insertion.** -/
theorem nonempty_content_boundaryField (P : Model D) {G E : Set X.carrier} (t : X.Bulk → ℝ → ℝ)
    {ε : ℝ} {K₁ : Network X} (hK₁ : IsFringe P K₁ ε) (hG : (𝓡∂ 2).boundary X.carrier ⊆ G)
    {b : X.Bdry} {W : Disc X.carrier} {n : ℕ} {θ : Fin n → ℝ → ℝ} (h : Net.IsStar G W θ)
    (hc : W.centrePt = X.bdryPt b) (hqE : X.bdryPt b ∉ E)
    (hmarks : markSet X ∩ W.carrier ⊆ {X.bdryPt b})
    (hfar : ∀ b', Disjoint (P.push '' W.carrier) (P.ring b' (Iic ((P.zone b').radius + 2 * ε)))) :
    Nonempty (Content P G E t ε K₁ (X.bdryPt b) W θ) := by
  classical
  have hb : W.centrePt ∈ (𝓡∂ 2).boundary X.carrier := hc ▸ X.bdryPt_boundary b
  have hε := hK₁.pos
  have hsmall := hK₁.small
  have hqW : W.centrePt ∈ W.openPart := W.centrePt_mem_openPart
  obtain ⟨N, hN, v₀, hv₀, hNpt, hNlab⟩ := exists_nhds_side_label b
  obtain ⟨O, hO, hOp⟩ := hK₁.exists_nhds_push hb (fun b' => disjoint_left.1 (hfar b')
    (mem_image_of_mem _ (W.openPart_subset_carrier hqW))) (hc.symm ▸ hN)
  obtain ⟨Φ, δ, r, M, up, lo, γ, g, hBC, hΦO⟩ := exists_isBoundaryChart P hG h hb hO
  obtain ⟨h₀, hh₀, hcross⟩ := hBC.exists_crossing
  have hM := hBC.slope
  have hδ := hBC.pos
  obtain ⟨hg0, hgs, hgd⟩ := hBC.collar_smooth
  -- the line of the collar decreases
  have hgderiv : ∀ τ ∈ interior (Icc 0 δ), deriv g τ ≤ -1 := fun τ hτ => by
    rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hτ)]
    exact hgd τ (interior_subset hτ)
  have hganti : StrictAntiOn g (Icc 0 δ) := strictAntiOn_of_deriv_neg (convex_Icc 0 δ)
    hgs.continuousOn fun τ hτ => (hgderiv τ hτ).trans_lt neg_one_lt_zero
  -- the sizes
  set H := min (h₀ / 6) (min (δ / (6 * (M + 1))) (1 / 8)) with hHdef
  have hH : 0 < H := lt_min (by linarith) (lt_min (div_pos hδ (by linarith)) (by norm_num))
  have hH8 : H ≤ 1 / 8 := (min_le_right _ _).trans (min_le_right _ _)
  set L := 3 * (M + 1) * H with hLdef
  have hL : 0 < L := mul_pos (by linarith) hH
  have hHL : 3 * H ≤ L := by nlinarith
  have hLδ : L < δ := by
    have := (le_div_iff₀ (by linarith)).1
      ((min_le_right (h₀ / 6) _).trans (min_le_left (δ / (6 * (M + 1))) (1 / 8)))
    rw [← hHdef] at this
    nlinarith
  have hgH : g H ≤ -H := by
    have := (convex_Icc 0 δ).image_sub_le_mul_sub_of_deriv_le hgs.continuousOn
      ((hgs.differentiableOn (by simp)).mono interior_subset) hgderiv 0 (left_mem_Icc.2 hδ.le) H
      ⟨hH.le, by linarith⟩ hH.le
    rw [hg0] at this
    linarith
  obtain ⟨ts, hts, hgts⟩ := intermediate_value_Icc' hH.le
    (hgs.continuousOn.mono (Icc_subset_Icc_right (by linarith))) (show -H ∈ Icc (g H) (g 0) from
      ⟨hgH, by rw [hg0]; linarith⟩)
  have hts0 : 0 < ts := hts.1.lt_of_ne fun e => by rw [← e, hg0] at hgts; linarith
  have htsI : ts ∈ Ioo 0 δ := ⟨hts0, by linarith [hts.2]⟩
  -- the crossings
  obtain ⟨a, ha⟩ := hcross (fun j => if j = lo then H else 3 * H) fun j => by
    have : H ≤ h₀ / 6 := min_le_left _ _
    by_cases hj : j = lo <;> simp [hj] <;> constructor <;> linarith
  have hra : ∀ j, a j ∈ Icc 0 r := fun j => Ioo_subset_Icc_self (ha j).1
  have hinr : ∀ j, ∀ ρ ∈ Icc 0 (a j), ρ ∈ Icc 0 r := fun j ρ hρ =>
    ⟨hρ.1, hρ.2.trans (hra j).2⟩
  have hflat : ∀ j, ∀ ρ ∈ Icc 0 (a j), |γ j ρ 1| ≤ 3 * H ∧ |γ j ρ 0| ≤ M * (3 * H) :=
    fun j ρ hρ => by
    have h1 : |γ j ρ 1| ≤ 3 * H := by
      refine ((ha j).2.2.1 ρ hρ).trans ?_
      split_ifs <;> linarith
    exact ⟨h1, (hBC.abs_zero_le (hinr j ρ hρ) h1).1⟩
  have hbox : ∀ x : Plane, x 0 ∈ Icc (-L) L → x 1 ∈ Icc (-L) L → x ∈ chartBox δ :=
    fun x h0 h1 => ⟨⟨by linarith [h0.1], by linarith [h0.2]⟩, by linarith [h1.1],
      by linarith [h1.2]⟩
  have hγbox : ∀ j, ∀ ρ ∈ Icc 0 (a j), γ j ρ ∈ chartBox δ := fun j ρ hρ => by
    obtain ⟨h1, h2⟩ := hflat j ρ hρ
    rw [abs_le] at h1 h2
    exact hbox _ ⟨by nlinarith, by nlinarith⟩ ⟨by linarith, by linarith⟩
  set z : Fin n → Plane := fun j => γ j (a j) with hz
  have hzlo : z lo = !₂[0, -H] := by
    refine PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · simpa [hz] using (hBC.line lo (Or.inr rfl) _ (hra lo)).1
    · simpa [hz] using (ha lo).2.1
  have hzup : z up = !₂[0, 3 * H] := by
    refine PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · simpa [hz] using (hBC.line up (Or.inl rfl) _ (hra up)).1
    · simpa [hz, hBC.ne] using (ha up).2.1
  have hz1 : ∀ j, j ≠ lo → z j 1 = 3 * H := fun j hj => by simpa [hz, hj] using (ha j).2.1
  have hz0 : ∀ j, j ≠ up → j ≠ lo → z j 0 ∈ Ioo (-L) 0 := fun j h1 h2 => by
    obtain ⟨i1, i2, -⟩ := hBC.inner j h1 h2 _ ⟨(ha j).1.1, (ha j).1.2.le⟩
    rw [show γ j (a j) 1 = 3 * H from hz1 j h2] at i2
    exact ⟨by simp only [hz]; nlinarith, i1⟩
  have hzle : ∀ j, z j 0 ≤ 0 := fun j => by
    by_cases hj : j = up ∨ j = lo
    · exact ((hBC.line j hj _ (hra j)).1).le
    · exact (hz0 j (fun e => hj (Or.inl e)) fun e => hj (Or.inr e)).2.le
  set w : Fin n → Plane := fun j => derivWithin (γ j) (Icc 0 r) (a j) with hw
  have hzinj : ∀ i j, z i = z j → i = j := fun i j e => by
    have hi := ((hBC.ray i).2.2 _ (hra i)).1 (hγbox i _ (right_mem_Icc.2 (hra i).1))
    have hj := ((hBC.ray j).2.2 _ (hra j)).1 (hγbox j _ (right_mem_Icc.2 (hra j).1))
    rw [show γ i (a i) = γ j (a j) from e, hj] at hi
    exact (h.rayCurve_injective ⟨(ha j).1.1, (ha j).1.2.le.trans hBC.radius.2⟩
      ⟨(ha i).1.1.le, (ha i).1.2.le.trans hBC.radius.2⟩ (P.injective_push hi)).1.symm
  -- the rectangles
  set o₁ : Plane := !₂[-H, -H] with ho₁
  set u₁ : Plane := !₂[2 * H - -H, 0] with hu₁
  set v₁ : Plane := !₂[0, H - -H] with hv₁
  set o₂ : Plane := !₂[-L, 2 * H] with ho₂
  set u₂ : Plane := !₂[L - -L, 0] with hu₂
  set v₂ : Plane := !₂[0, 3 * H - 2 * H] with hv₂
  have hab₁ : -H < 2 * H := by linarith
  have hcd₂ : 2 * H < 3 * H := by linarith
  have himg₁ := image_rectangle hab₁ (neg_lt_self hH)
  have himg₂ := image_rectangle (neg_lt_self hL) hcd₂
  have hU₁ : MapsTo (affineSquare o₁ u₁ v₁) unitSquare (chartBox δ) := fun x hx => by
    obtain ⟨h0, h1⟩ := himg₁.le (mem_image_of_mem _ hx)
    exact hbox _ ⟨by linarith [h0.1], by linarith [h0.2]⟩ ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hU₂ : MapsTo (affineSquare o₂ u₂ v₂) unitSquare (chartBox δ) := fun x hx => by
    obtain ⟨h0, h1⟩ := himg₂.le (mem_image_of_mem _ hx)
    exact hbox _ h0 ⟨by linarith [h1.1], by linarith [h1.2]⟩
  set χ : ℝ → Plane := fun s => !₂[0, H + s * H] with hχ
  have hχc : ContDiff ℝ ∞ χ := by
    refine (contDiff_piLp 2).2 fun i => ?_
    fin_cases i <;> simp [hχ] <;> fun_prop
  have hχd : ∀ s ∈ Icc (0 : ℝ) 1, derivWithin χ (Icc 0 1) s = !₂[0, H] := fun s hs => by
    refine HasDerivWithinAt.derivWithin ?_ (uniqueDiffOn_Icc zero_lt_one s hs)
    rw [hasDerivWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_euclidean]
    intro i
    fin_cases i
    · refine ((hasFDerivWithinAt_const (𝕜 := ℝ) (E := ℝ) (0 : ℝ) s (Icc 0 1)).congr_fderiv
        ?_).congr (fun x _ => by simp [hχ]) (by simp [hχ])
      ext
      simp
    · have := ((((hasDerivAt_id s).mul_const H).const_add H).hasDerivWithinAt
        (s := Icc 0 1)).hasFDerivWithinAt
      refine (this.congr_fderiv ?_).congr (fun x _ => by simp [hχ]) (by simp [hχ])
      ext
      simp
  -- the place and direction of the ribbon of the insertion
  set zl : Plane := !₂[ts, -H] with hzl
  set wl : Plane := !₂[1, derivWithin g (Icc 0 δ) ts] with hwl
  -- the legs
  obtain ⟨inn, hinn, xs, hsort, hxs01, hfor⟩ := exists_perm_sorted
    (Finset.univ.filter fun j => j ≠ up ∧ j ≠ lo).toList (Finset.nodup_toList _)
    (fun j x => z j = affineSquare o₂ u₂ v₂ (x, 1))
    (fun j hj => by
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 (Finset.mem_toList.1 hj)).2
      obtain ⟨i1, i2⟩ := hz0 j h1 h2
      refine ⟨(z j 0 + L) / (L - -L), ⟨div_pos (by linarith) (by linarith),
        (div_lt_one (by linarith)).2 (by linarith)⟩, ?_⟩
      obtain ⟨e0, e1⟩ := affineSquare_rectangle (-L) L (2 * H) (3 * H)
        ((z j 0 + L) / (L - -L), 1)
      refine PiLp.ext (Fin.forall_fin_two.2 ⟨Eq.trans ?_ e0.symm, Eq.trans ?_ e1.symm⟩)
      · field_simp
        ring
      · rw [hz1 j h2]
        ring)
    fun i _ j _ x hi hj => hzinj i j (hi.trans hj.symm)
  have hinnmem : ∀ j, j ∈ inn ↔ j ≠ up ∧ j ≠ lo := fun j => by
    rw [hinn.mem_iff, Finset.mem_toList, Finset.mem_filter]
    simp
  have hinnd : inn.Nodup := hinn.nodup_iff.2 (Finset.nodup_toList _)
  have hxs2 : ∀ x ∈ xs, x < 1 / 2 := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    rw [List.forall₂_iff_get] at hfor
    have hi' : i < inn.length := hfor.1 ▸ hi
    have e := congrArg (fun y : Plane => y 0) (hfor.2 i hi' hi)
    obtain ⟨h1, h2⟩ := (hinnmem _).1 (List.get_mem inn ⟨i, hi'⟩)
    have := (hz0 _ h1 h2).2
    simp only [List.get_eq_getElem] at e this
    rw [e, (affineSquare_rectangle (-L) L (2 * H) (3 * H) _).1] at this
    nlinarith
  set yf : X.carrier := P.proj (Φ !₂[0, 5 / 2 * H]) with hyf
  -- points of the line
  have hline : ∀ u, |u| ≤ L → P.depth (Φ !₂[0, u]) = 1 ∧
      P.push (P.proj (Φ !₂[0, u])) = Φ !₂[0, u] := fun u hu => by
    have hb' : (!₂[0, u] : Plane) ∈ chartBox δ :=
      hbox _ ⟨by simpa using hL.le, by simpa using hL.le⟩ (by simpa using abs_le.1 hu)
    have hd : P.depth (Φ !₂[0, u]) = 1 := by simp [hBC.depth_eq _ hb']
    exact ⟨hd, (P.eq_push_proj hd).symm⟩
  have hlineN : ∀ u, |u| ≤ L → P.proj (Φ !₂[0, u]) ∈ N := fun u hu =>
    (hOp _ (hΦO (mem_image_of_mem _ (hbox _ ⟨by simpa using hL.le, by simpa using hL.le⟩
      (by simpa using abs_le.1 hu))))).2.2.2 _ (hline u hu).2
  have hside : ∀ u, |u| ≤ L → u ≠ 0 → ∀ y : ↥((𝓡∂ 2).boundary X.carrier \ range X.bdryPt),
      y.1 = P.proj (Φ !₂[0, u]) → (0 < u → X.segmentLabel y = X.bdryTarget b) ∧
        (u < 0 → X.segmentLabel y = X.bdrySource b) := fun u hu _ y hy => by
    have hb' : (!₂[0, u] : Plane) ∈ chartBox δ :=
      hbox _ ⟨by simpa using hL.le, by simpa using hL.le⟩ (by simpa using abs_le.1 hu)
    obtain ⟨-, hs⟩ := hBC.side u hb'
    have hs' := hs (show TangentSpace (𝓡∂ 2) W.centrePt from
      (show EuclideanSpace ℝ (Fin 2) from v₀)) (by rw [hc]; exact hv₀)
    have hl := hNlab y (hy ▸ hlineN u hu)
    simp only [hc] at hs'
    rw [hy] at hl
    exact ⟨fun h' => hl.2 (hs'.1 h'), fun h' => hl.1 (hs'.2 h')⟩
  have habs : |5 / 2 * H| ≤ L := by rw [abs_of_pos (by linarith)]; linarith
  have hyfb : yf ∈ (𝓡∂ 2).boundary X.carrier \ range X.bdryPt := by
    refine ⟨P.proj_mem_boundary (hline _ habs).1.le, ?_⟩
    rintro ⟨b', hb'⟩
    have e : P.proj (Φ !₂[0, 5 / 2 * H]) = W.centrePt := by
      rw [← hyf, ← hb', hNpt b' (hb' ▸ hlineN _ habs), hc]
    have := (hBC.side _ (hbox _ ⟨by simpa using hL.le, by simpa using hL.le⟩
      (by simpa using abs_le.1 habs))).1 e
    linarith
  set y₀ : ↥((𝓡∂ 2).boundary X.carrier \ range X.bdryPt) := ⟨yf, hyfb⟩ with hy₀
  have hy₀lab : X.segmentLabel y₀ = X.bdryTarget b :=
    (hside _ habs (by linarith) y₀ rfl).1 (by linarith)
  set Nt : C := (X.segmentLabel y₀).X with hNt
  set col : Fin n → C := fun j =>
    if j = up then Nt else if j = lo then (X.bdrySource b).X else A with hcol
  set z' : Fin (n + 1) → Plane := Fin.snoc z zl with hz'
  set w' : Fin (n + 1) → Plane := Fin.snoc w wl with hw'
  set out' : Fin (n + 1) → Bool := Fin.snoc (fun j => decide (j ≠ lo)) false with hout'
  set col' : Fin (n + 1) → C := Fin.snoc col (X.bdryColour b) with hcol'
  set topl : List (Unit ⊕ Fin (n + 1)) := inn.map fun j => Sum.inr j.castSucc with htopl
  have htoplmap : topl.map (Sum.elim (fun _ => Nt) col') = List.replicate inn.length A := by
    rw [List.eq_replicate_iff]
    refine ⟨by simp [htopl], fun c hc' => ?_⟩
    obtain ⟨_, hl, rfl⟩ := List.mem_map.1 hc'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hl
    simp [hcol', hcol, (hinnmem j).1 hj]
  have hzbox : ∀ j, z j ∈ chartBox δ := fun j => hγbox j _ (right_mem_Icc.2 (hra j).1)
  have hzlbox : zl ∈ chartBox δ :=
    hbox _ (by simp [hzl]; constructor <;> linarith [hts.2])
      (by simp [hzl]; constructor <;> linarith)
  set pp : PlanePart X (chartBox δ) 1 (n + 1) z' w' out' col' := {
    Coupon := Bool
    Inner := Unit
    colour := fun _ => Nt
    kind := fun c => if c then .boundaryVertex y₀ else .boundaryField b
    corner := fun c => if c then o₂ else o₁
    base := fun c => if c then u₂ else u₁
    height := fun c => if c then v₂ else v₁
    core := fun _ => χ
    legs := fun c s => if c then (if s then topl ++ [.inr up.castSucc] else [.inl ()])
      else (if s then [.inl ()] else [.inr lo.castSucc, .inr (Fin.last n)])
    morph := fun c => if c then Arrow.mk (boundaryFan A Nt inn.length)
      else (CouponKind.boundaryField b).morphism
    morph_left := fun c => by
      cases c
      · simp [hcol', hcol, hBC.ne.symm, CouponKind.morphism, RibbonGraphB.tensorList]
      · simp [RibbonGraphB.tensorList]
    morph_right := fun c => by
      cases c
      · simp [CouponKind.morphism, RibbonGraphB.tensorList, hNt, hy₀lab]
      · simp only [if_true, List.map_append, htoplmap]
        simp [hcol', hcol]
    positive := fun c => by
      cases c <;> simp [area, hu₁, hu₂, hv₁, hv₂] <;> nlinarith
    square_mem := fun c => by cases c <;> [exact hU₁; exact hU₂]
    square_disjoint := fun c c' hne => by
      have hd : Disjoint (affineSquare o₁ u₁ v₁ '' unitSquare)
          (affineSquare o₂ u₂ v₂ '' unitSquare) := by
        rw [himg₁, himg₂, disjoint_left]
        rintro x ⟨-, h1⟩ ⟨-, h2⟩
        linarith [h1.2, h2.1]
      cases c <;> cases c' <;> first | exact absurd rfl hne | exact hd | exact hd.symm
    core_smooth := fun _ => hχc.contDiffOn
    core_mem := fun _ s hs => hbox _ (by simp [hχ, hL.le])
      (by simp [hχ]; constructor <;> nlinarith [hs.1, hs.2])
    core_regular := fun _ s hs e => by
      have := congrArg (fun x : Plane => x 1) ((hχd s hs).symm.trans e)
      simp at this
      linarith
    core_injective := fun _ _ s _ s' _ e => by
      have := congrArg (fun x : Plane => x 1) e
      simp [hχ] at this
      exact ⟨rfl, this.resolve_right hH.ne'⟩
    core_square := fun r' c s hs q hq e => by
      have e1 := congrArg (fun x : Plane => x 1) e
      cases c
      · obtain ⟨-, h1⟩ := affineSquare_rectangle (-H) (2 * H) (-H) H q
        have e2 : H + s * H = -H + q.2 * (H - -H) :=
          Eq.trans (by simp [hχ]) (e1.trans h1)
        exact ⟨true, by simp, by simp [level]; nlinarith only [e2, hH, hs.1, hq.2.2],
          by simp [level]; nlinarith only [e2, hH, hs.1, hq.2.2]⟩
      · obtain ⟨-, h1⟩ := affineSquare_rectangle (-L) L (2 * H) (3 * H) q
        have e2 : H + s * H = 2 * H + q.2 * (3 * H - 2 * H) :=
          Eq.trans (by simp [hχ]) (e1.trans h1)
        exact ⟨false, by simp, by simp [level]; nlinarith only [e2, hH, hs.2, hq.2.1],
          by simp [level]; nlinarith only [e2, hH, hs.2, hq.2.1]⟩
    pt_mem := fun j => by
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa [hz'] using hzlbox
      · simpa [hz'] using hzbox i
    core_pt := fun _ j s hs => by
      refine Fin.lastCases ?_ (fun i => ?_) j <;> intro e <;>
        have e1 := congrArg (fun x : Plane => x 1) e
      · simp [hχ, hz', hzl] at e1
        nlinarith [hs.1]
      · simp [hχ, hz'] at e1
        by_cases hi : i = lo
        · simp [hi, hzlo] at e1
          nlinarith [hs.1]
        · rw [hz1 i hi] at e1
          nlinarith [hs.2]
    legs_nodup := fun c s => by
      cases c <;> cases s
      · simp [Fin.castSucc_ne_last]
      · simp
      · simp
      · simp only [if_true, List.nodup_append]
        refine ⟨hinnd.map (Sum.inr_injective.comp (Fin.castSucc_injective n)),
          List.nodup_singleton _, fun p hp p' hp' => ?_⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
        rw [List.mem_singleton.1 hp']
        exact fun e => ((hinnmem j).1 hj).1 (Fin.castSucc_injective n (Sum.inr_injective e))
    legs_unique := fun c c' s x hx hx' => by
      cases c <;> cases c' <;> cases s <;> first | rfl | skip
      all_goals simp [htopl] at hx hx'
      all_goals rcases x with x | x <;> simp at hx hx'
    legs_out := fun c s j hj => by
      cases c <;> cases s
      · simp at hj
        rcases hj with rfl | rfl <;> simp [hout']
      · simp at hj
      · simp at hj
      · simp [htopl, hinnmem] at hj
        rcases hj with ⟨i, ⟨-, hi⟩, rfl⟩ | rfl
        · simp [hout', hi]
        · simp [hout', hBC.ne]
    slot_leg := fun j => by
      refine Fin.lastCases ?_ (fun i => ?_) j
      · exact ⟨false, by simp [hout']⟩
      · by_cases hi : i = lo
        · exact ⟨false, by simp [hout', hi]⟩
        · refine ⟨true, ?_⟩
          by_cases hiu : i = up
          · simp [hout', hiu, hBC.ne]
          · simp [hout', hi, htopl, hinnmem, hiu]
    legs_attached := fun c s => by
      have hlev : ∀ top, level (!top) ∈ Icc (0 : ℝ) 1 := fun top => by cases top <;> simp [level]
      cases c <;> cases s
      · refine ⟨[1 / 3, (ts + H) / (2 * H - -H)], ?_, ?_, ?_⟩
        · simp only [List.sortedLT_iff_pairwise, List.pairwise_cons, List.mem_singleton,
            forall_eq, List.not_mem_nil, IsEmpty.forall_iff, implies_true, List.Pairwise.nil,
            and_true]
          rw [lt_div_iff₀ (by linarith)]
          linarith
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl
          · norm_num
          · exact ⟨div_pos (by linarith) (by linarith),
              (div_lt_one (by linarith)).2 (by linarith [hts.2])⟩
        · simp only [Bool.false_eq_true, if_false, List.forall₂_cons, List.Forall₂.nil, and_true,
            Sum.elim_inr, hz', hw', Fin.snoc_castSucc, Fin.snoc_last]
          obtain ⟨e0, e1⟩ := affineSquare_rectangle (-H) (2 * H) (-H) H (1 / 3, 0)
          obtain ⟨f0, f1⟩ := affineSquare_rectangle (-H) (2 * H) (-H) H
            ((ts + H) / (2 * H - -H), 0)
          refine ⟨⟨?_, leavesSide_rectangle hab₁ (neg_lt_self hH) (by
            simpa [outward, hw] using hBC.downwards _ (hra lo))⟩, ?_,
            leavesSide_rectangle hab₁ (neg_lt_self hH) (by
              simp [outward, hwl]
              linarith [hgd ts (Ioo_subset_Icc_self htsI)])⟩
          · rw [hzlo]
            refine PiLp.ext (Fin.forall_fin_two.2 ⟨Eq.trans ?_ e0.symm, Eq.trans ?_ e1.symm⟩) <;>
              simp
            ring
          · refine PiLp.ext (Fin.forall_fin_two.2 ⟨Eq.trans ?_ f0.symm, Eq.trans ?_ f1.symm⟩) <;>
              simp [hzl]
            field_simp
            ring
      · refine ⟨[1 / 3], by simp [List.sortedLT_iff_pairwise],
          fun p hp => List.mem_singleton.1 hp ▸ ⟨by norm_num, by norm_num⟩, ?_⟩
        simp only [Bool.false_eq_true, if_false, if_true, List.forall₂_cons, List.Forall₂.nil,
          and_true, Sum.elim_inl, hχd _ (hlev _)]
        obtain ⟨e0, e1⟩ := affineSquare_rectangle (-H) (2 * H) (-H) H (1 / 3, 1)
        refine ⟨?_, leavesSide_rectangle hab₁ (neg_lt_self hH) (by simp [outward, hH])⟩
        refine PiLp.ext (Fin.forall_fin_two.2 ⟨Eq.trans ?_ e0.symm, Eq.trans ?_ e1.symm⟩) <;>
          simp [level, hχ]
        ring
      · refine ⟨[1 / 2], by simp [List.sortedLT_iff_pairwise],
          fun p hp => List.mem_singleton.1 hp ▸ ⟨by norm_num, by norm_num⟩, ?_⟩
        simp only [Bool.false_eq_true, if_false, if_true, List.forall₂_cons, List.Forall₂.nil,
          and_true, Sum.elim_inl, hχd _ (hlev _)]
        obtain ⟨e0, e1⟩ := affineSquare_rectangle (-L) L (2 * H) (3 * H) (1 / 2, 0)
        refine ⟨?_, leavesSide_rectangle (neg_lt_self hL) hcd₂ (by simp [outward, hH])⟩
        refine PiLp.ext (Fin.forall_fin_two.2 ⟨Eq.trans ?_ e0.symm, Eq.trans ?_ e1.symm⟩) <;>
          simp [level, hχ] <;> ring
      · refine ⟨xs ++ [1 / 2], ?_, ?_, ?_⟩
        · rw [List.sortedLT_iff_pairwise, List.pairwise_append]
          exact ⟨List.sortedLT_iff_pairwise.1 hsort, List.pairwise_singleton _ _,
            fun p hp p' hp' => (List.mem_singleton.1 hp').symm ▸ hxs2 p hp⟩
        · intro p hp
          rcases List.mem_append.1 hp with hp | hp
          · exact hxs01 p hp
          · rw [List.mem_singleton.1 hp]
            norm_num
        · simp only [if_true, htopl]
          have hleave : ∀ i, i ≠ lo → LeavesSide u₂ v₂ true (w i) := fun i hi =>
            leavesSide_rectangle (neg_lt_self hL) hcd₂ (by
              simpa [outward, hw] using hBC.upwards i hi _ (hra i))
          refine List.rel_append ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
          · rw [List.forall₂_map_left_iff]
            rw [List.forall₂_iff_get] at hfor ⊢
            refine ⟨hfor.1, fun i hi hi' => ?_⟩
            have := hfor.2 i hi hi'
            simp only [List.get_eq_getElem, Sum.elim_inr, hz', hw', Fin.snoc_castSucc] at this ⊢
            exact ⟨this, hleave _ ((hinnmem _).1 (List.getElem_mem _)).2⟩
          · simp only [Sum.elim_inr, hz', hw', Fin.snoc_castSucc]
            refine ⟨?_, hleave up hBC.ne⟩
            obtain ⟨e0, e1⟩ := affineSquare_rectangle (-L) L (2 * H) (3 * H) (1 / 2, 1)
            rw [hzup]
            refine PiLp.ext (Fin.forall_fin_two.2 ⟨Eq.trans ?_ e0.symm, Eq.trans ?_ e1.symm⟩) <;>
              simp
            ring }
  have hppim : pp.image = affineSquare o₁ u₁ v₁ '' unitSquare ∪
      affineSquare o₂ u₂ v₂ '' unitSquare ∪ χ '' Icc 0 1 := by
    ext x
    simp only [PlanePart.image, PlanePart.square, mem_union, mem_iUnion, pp, Bool.exists_bool,
      Bool.false_eq_true, if_false, if_true, exists_const]
  -- what the part is in the coordinates
  have hppmem : ∀ x ∈ pp.image, x ∈ chartBox δ ∧ -H ≤ x 1 ∧ x 1 ≤ 3 * H := fun x hx => by
    refine ⟨pp.image_subset hx, ?_⟩
    rw [hppim] at hx
    rcases hx with (hx | hx) | ⟨s, hs, rfl⟩
    · obtain ⟨-, h1⟩ := himg₁.le hx
      exact ⟨h1.1, by linarith [h1.2]⟩
    · obtain ⟨-, h1⟩ := himg₂.le hx
      exact ⟨by linarith [h1.1], h1.2⟩
    · simp [hχ]
      constructor <;> nlinarith [hs.1, hs.2]
  have hlinemem : ∀ u ∈ Icc (-H) (3 * H), (!₂[0, u] : Plane) ∈ pp.image := fun u hu => by
    rw [hppim]
    rcases le_total u H with h1 | h1
    · exact Or.inl (Or.inl (himg₁.ge ⟨by simp [hH.le],
        by simp; exact ⟨hu.1, h1⟩⟩))
    rcases le_total u (2 * H) with h2 | h2
    · refine Or.inr ⟨(u - H) / H, ⟨div_nonneg (by linarith) hH.le,
        (div_le_one hH).2 (by linarith)⟩, ?_⟩
      simp only [hχ]
      rw [div_mul_cancel₀ _ hH.ne', add_sub_cancel]
    · exact Or.inl (Or.inr (himg₂.ge ⟨by simp [hL.le], by simp; exact ⟨h2, hu.2⟩⟩))
  have hsq : ∀ (c : pp.Coupon), ∀ x ∈ unitSquare, pp.square c x ∈ pp.image := fun c x hx =>
    Or.inl (mem_iUnion.2 ⟨c, mem_image_of_mem _ hx⟩)
  have hdeep : ∀ x ∈ pp.image, 1 / 2 + 2 * ε < P.depth (Φ x) ∧ Φ x ∉ closure (P.inside ε) ∧
      (∀ b', Φ x ∉ P.ring b' (Iic ((P.zone b').radius + 2 * ε))) ∧
      ∀ y, P.push y = Φ x → y ∈ N := fun x hx =>
    hOp _ (hΦO (mem_image_of_mem _ (pp.image_subset hx)))
  have hint : ∀ c : pp.Coupon, ∀ x ∈ unitSquare,
      Φ (pp.square c x) ∈ (𝓡∂ 2).interior X.carrier := fun c x hx => by
    rw [← ModelWithCorners.compl_boundary]
    intro hx'
    have h1 : P.depth (Φ (pp.square c x)) = 0 := (P.isCollar.1.eq_zero_iff _).2 hx'
    linarith [(hdeep _ (hsq c x hx)).1]
  set L₀ := pp.toLocalPart hBC.drawing (fun x hx p p' hpp => hBC.positive x hx p p'
    (by simpa using hpp)) hint with hL₀
  have himage₀ : L₀.image = Φ '' pp.image := PlanePart.image_toLocalPart pp _ _ _
  -- the ribbon of the insertion
  obtain ⟨f, hfs, hfreg, hfinj, hfd, hfp, hend, hvel, hfx⟩ := hBC.exists_leg hb htsI
    (by linarith [hts.2]) (show (!₂[ts, g ts] : Plane) ∈ chartBox δ by rw [hgts]; exact hzlbox)
  rw [hgts, ← hzl] at hend hvel
  rw [← hwl] at hvel
  set κ := 1 / 2 - ts with hκ
  have hκ0 : 0 < κ := by linarith [hts.2]
  have hflt : ∀ s ∈ Icc (0 : ℝ) 1, P.depth (f s) < 1 := fun s hs => by
    rw [hfd s hs]
    nlinarith [hs.1, hs.2]
  have hmeet : ∀ s ∈ Icc (0 : ℝ) 1, f s ∈ L₀.image → s = 1 := fun s hs hmem => by
    rw [himage₀] at hmem
    obtain ⟨x, hx, e⟩ := hmem
    obtain ⟨hxbox, hx1, -⟩ := hppmem x hx
    obtain ⟨hx0, hcol⟩ := hfx s hs x hxbox e.symm
    by_contra hne
    have hlt : ts < x 0 := by
      have : s < 1 := hs.2.lt_of_ne hne
      nlinarith
    have := hganti (Ioo_subset_Icc_self htsI) ⟨(hts0.trans hlt).le, hxbox.1.2.le⟩ hlt
    rw [hgts, ← hcol] at this
    linarith
  have hz'c : ∀ j : Fin n, z' j.castSucc = z j := fun j => Fin.snoc_castSucc ..
  have hpt : ∀ j : Fin n, Φ (z' j.castSucc) ≠ Φ (z' (Fin.last n)) := fun j e => by
    have e' := hBC.drawing.injOn (hz'c j ▸ hzbox j)
      (show z' (Fin.last n) ∈ chartBox δ by simpa [hz'] using hzlbox) e
    have h0 := congrArg (fun x : Plane => x 0) e'
    simp only [hz', Fin.snoc_castSucc, Fin.snoc_last] at h0
    have := hzle j
    simp [hzl] at h0
    linarith
  have hlast : out' (Fin.last n) = false := by simp [hout']
  have hend' : f 1 = Φ (z' (Fin.last n)) := by simpa [hz'] using hend
  have hvel' : ∃ c > (0 : ℝ), -outward true •
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) f (Icc 0 1) 1 1 : EuclideanSpace ℝ (Fin 2)) =
        c • drawDeriv Φ (chartBox δ) (z' (Fin.last n)) (w' (Fin.last n)) := by
    simpa [hz', hw'] using hvel
  set part := L₀.absorb f hfs hfreg hfinj hlast hend' hvel' hmeet hpt with hpart
  have himage : part.image = Φ '' pp.image ∪ f '' Icc 0 1 := by
    rw [← himage₀]
    exact LocalPart.image_absorb ..
  -- facts about the part
  have hptpush : ∀ j, Φ (z' j.castSucc) = P.push (W.rayCurve θ j (a j)) := fun j => by
    rw [hz'c]
    exact ((hBC.ray j).2.2 _ (hra j)).1 (hzbox j)
  have hbdry : ∀ j, W.rayCurve θ j (a j) ∈ (𝓡∂ 2).boundary X.carrier → j = up ∨ j = lo :=
    fun j => hBC.eq_up_or_lo ⟨(ha j).1.1, (ha j).1.2.le⟩
  have hinside : ∀ s ∈ Icc (0 : ℝ) 1, (f s ∈ P.inside ε ↔ P.depth (f s) < 1 / 2 + ε) :=
    fun s hs => by
    refine ⟨fun hin => hin.resolve_right fun hr => ?_, Or.inl⟩
    obtain ⟨b', hb'⟩ := mem_iUnion.1 hr
    have := hK₁.one_lt_depth_of_mem_ring (P.ring_mono Iio_subset_Iic_self hb')
    linarith [hflt s hs]
  have hf0 : f 0 ∈ P.inside ε := (hinside 0 (left_mem_Icc.2 zero_le_one)).2 (by
    rw [hfd 0 (left_mem_Icc.2 zero_le_one)]
    linarith)
  have hf1 : 1 / 2 + 2 * ε < P.depth (f 1) ∧ f 1 ∉ closure (P.inside ε) := by
    rw [hend]
    obtain ⟨h1, h2, -⟩ := hOp _ (hΦO (mem_image_of_mem _ hzlbox))
    exact ⟨h1, h2⟩
  have hpositive : ∀ x ∈ Icc (0 : ℝ) 1, ∀ v : TangentSpace (𝓡∂ 2) (Φ (χ x)),
      (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) P.depth (Φ (χ x)) v) < 0 →
      IsPositivePair X.orientation (Φ (χ x)) v
        (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (Φ ∘ χ) (Icc 0 1) x (1 : ℝ)) := fun x hx v hv => by
    rw [show (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (Φ ∘ χ) (Icc 0 1) x (1 : ℝ) :
      EuclideanSpace ℝ (Fin 2)) = _ from hBC.drawing.mfderivWithin_comp hχc.contDiffOn
        (pp.core_mem ()) hx, hχd x hx]
    exact hBC.positive_vertical (pp.core_mem () hx) (by simp) (by simpa using hH) v hv
  have hχline : ∀ x ∈ Icc (0 : ℝ) 1, |H + x * H| ≤ L ∧ 0 < H + x * H := fun x hx =>
    ⟨abs_le.2 ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩, by nlinarith [hx.1]⟩
  have hF₀ : part.legs false false = [.inr lo, .inl (.inr ())] := by
    show List.map LocalPart.absorbLeg [.inr lo.castSucc, .inr (Fin.last n)] = _
    simp [LocalPart.absorbLeg]
    rfl
  have hF₁ : part.legs false true = [.inl (.inl ())] := rfl
  have hV₀ : part.legs true false = [.inl (.inl ())] := rfl
  have hV₁ : part.legs true true = inn.map Sum.inr ++ [.inr up] := by
    show List.map LocalPart.absorbLeg (topl ++ [.inr up.castSucc]) = _
    simp [htopl, LocalPart.absorbLeg, Function.comp_def]
    rfl
  have hcolj : ∀ j, col' j.castSucc = col j := fun j => Fin.snoc_castSucc ..
  have hpiece : part.IsModuleRibbon P (.inl ()) := by
    refine ⟨⟨true, trivial, rfl⟩, fun x hx => ⟨(hline _ (hχline x hx).1).1, fun y hy => ?_,
      hpositive x hx⟩⟩
    show Nt = (X.segmentLabel y).X
    rw [(hside _ (hχline x hx).1 (hχline x hx).2.ne' y hy.symm).1 (hχline x hx).2, ← hy₀lab]
  have hlegr : part.IsLegRibbon P b (.inr ()) := by
    refine ⟨⟨false, rfl, ?_⟩, ?_, ?_, fun s hs s' hs' hss => ?_, fun s hs => ?_⟩
    · rw [hF₀]; rfl
    · show col' (Fin.last n) = X.bdryColour b
      simp [hcol']
    · show P.depth (f 0) = _
      rw [hfd 0 (left_mem_Icc.2 zero_le_one), zero_mul, add_zero]
    · show P.depth (f s) < P.depth (f s')
      rw [hfd s hs, hfd s' hs']
      nlinarith
    · exact ⟨hflt s hs, (hfp s hs).trans hc⟩
  refine ⟨{
    a := a
    pt := fun j => Φ (z' j.castSucc)
    vec := fun j => drawDeriv Φ (chartBox δ) (z' j.castSucc) (w' j.castSucc)
    out := fun j => out' j.castSucc
    col := fun j => col' j.castSucc
    part := part
    a_mem := fun j => ⟨(ha j).1.1, (ha j).1.2.trans_le hBC.radius.2⟩
    pt_eq := hptpush
    vec_eq := fun j => ⟨1, one_pos, by
      simp only [hz', hw', Fin.snoc_castSucc, one_smul]
      exact hBC.mfderivWithin_push_rayCurve (ha j).1 (hzbox j)⟩
    out_interior := ?_
    out_boundary := ?_
    image_subset := ?_
    meet := ?_
    connected := ?_
    covered := ?_
    coupon := ?_
    inner := ?_
    module_bottom := ?_
    leg_bottom := ?_
    module_slot := ?_
    field := ?_
    free := ?_
    inner_times := ?_
    fringe_eq := ?_
    fringe_same := ?_
    ring_lt := ?_
    cut := ?_ }⟩
  · intro j hj
    have hjl : ¬(j = up ∨ j = lo) := fun e => by
      rw [← ModelWithCorners.compl_boundary] at hj
      exact hj (hBC.line j e _ (hra j)).2
    rw [not_or] at hjl
    simp [hcol', hcol, hout', hjl.1, hjl.2, hqE]
  · intro j hj
    have hjl := hbdry j hj
    refine ⟨fun y hy => ?_, ?_⟩
    · have e : Φ (z j) = P.push y.1 := by rw [hy, ← hz'c]; exact hptpush j
      have hy' : y.1 = P.proj (Φ (z j)) := by rw [e, (P.push_boundary _ y.2.1).2]
      rcases hjl with rfl | rfl
      · rw [hzup] at hy'
        rw [(hside _ (by rw [abs_of_pos (by linarith)]; exact hHL) (by linarith) y hy').1
          (by linarith), ← hy₀lab]
        simp [hcol', hcol, hNt]
      · rw [hzlo] at hy'
        rw [(hside _ (by rw [abs_neg, abs_of_pos hH]; linarith) (by linarith) y hy').2
          (by linarith)]
        simp [hcol', hcol, hBC.ne.symm]
    · simp only [hw', hout', Fin.snoc_castSucc]
      rw [hz'c j]
      exact fun v hv => hBC.positive_line hjl (hra j) (hzbox j) v hv
  · rw [himage]
    rintro y (⟨x, hx, rfl⟩ | ⟨s, hs, rfl⟩)
    · refine ⟨P.openReach_subset_reach le_rfl _ (hBC.subset _ (pp.image_subset hx)),
        fun hzone => ?_⟩
      obtain ⟨b', hb'⟩ := mem_iUnion.1 hzone
      rw [P.openPart_eq_ring] at hb'
      exact (hdeep x hx).2.2.1 b'
        (P.ring_mono ((Iio_subset_Iio (by linarith)).trans Iio_subset_Iic_self) hb')
    · refine ⟨Or.inr ⟨?_, hflt s hs, (hfp s hs).symm ▸ hqW⟩,
        P.notMem_zones_of_depth_lt (hflt s hs)⟩
      rw [hfd s hs]
      nlinarith [hs.1]
  · intro y hy hyi
    rw [himage] at hyi
    rcases hyi with ⟨x, hx, e⟩ | ⟨s, hs, e⟩
    · obtain ⟨hxbox, hx1, hx3⟩ := hppmem x hx
      rcases hBC.near y hy (e ▸ mem_image_of_mem _ hxbox) with e' | ⟨j, ρ, hρ, e'⟩
      · exact Or.inl (e'.trans hc)
      refine Or.inr ⟨j, ρ, ⟨hρ.1, (ha j).2.2.2 ρ ⟨hρ.1.le, hρ.2⟩ ?_⟩, e'⟩
      have hρI : ρ ∈ Icc 0 r := ⟨hρ.1.le, hρ.2⟩
      have hxe := ((hBC.ray j).2.2 ρ hρI).2 x hxbox (e.trans (congrArg P.push e'))
      rw [← hxe]
      have h0 : γ j 0 1 = 0 := by simp [(hBC.ray j).1]
      by_cases hj : j = lo
      · have := ((hBC.strictMono j).2 hj).monotoneOn (left_mem_Icc.2 hBC.radius.1.le) hρI hρ.1.le
        simp only [h0, neg_zero] at this
        rw [← hxe] at this
        rw [if_pos hj, abs_le]
        constructor <;> linarith
      · have := ((hBC.strictMono j).1 hj).monotoneOn (left_mem_Icc.2 hBC.radius.1.le) hρI hρ.1.le
        simp only [h0] at this
        rw [← hxe] at this
        rw [if_neg hj, abs_le]
        constructor <;> linarith
    · exact absurd (e ▸ P.one_le_depth_push y) (not_le.2 (hflt s hs))
  · have hbx : ∀ p q' p' q'' : ℝ,
        IsPreconnected {x : Plane | x 0 ∈ Icc p q' ∧ x 1 ∈ Icc p' q''} := fun p q' p' q'' =>
      (((convex_Icc p q').linear_preimage (EuclideanSpace.proj (0 : Fin 2)).toLinearMap).inter
        ((convex_Icc p' q'').linear_preimage
          (EuclideanSpace.proj (1 : Fin 2)).toLinearMap)).isPreconnected
    set B := {x : Plane | x 0 ∈ Icc (-H) 0 ∧ x 1 ∈ Icc (-H) H} ∪ χ '' Icc 0 1 ∪
      {x : Plane | x 0 ∈ Icc (-L) 0 ∧ x 1 ∈ Icc (2 * H) (3 * H)} with hB
    have hBp : IsPreconnected B := by
      refine IsPreconnected.union (χ 1) (Or.inr (mem_image_of_mem _ (right_mem_Icc.2 zero_le_one)))
        (by simp [hχ, hL.le]; constructor <;> linarith) ?_ (hbx _ _ _ _)
      exact IsPreconnected.union (χ 0) (by simp [hχ, hH.le])
        (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one)) (hbx _ _ _ _)
        (isPreconnected_Icc.image _ hχc.continuous.continuousOn)
    have hBeq : B = pp.image ∩ {x | x 0 ≤ 0} := by
      rw [hB, hppim, himg₁, himg₂]
      ext x
      constructor
      · rintro ((⟨h0, h1⟩ | hx) | ⟨h0, h1⟩)
        · exact ⟨Or.inl (Or.inl ⟨⟨h0.1, by linarith [h0.2]⟩, h1⟩), h0.2⟩
        · refine ⟨Or.inr hx, ?_⟩
          obtain ⟨s, -, rfl⟩ := hx
          simp [hχ]
        · exact ⟨Or.inl (Or.inr ⟨⟨h0.1, by linarith [h0.2]⟩, h1⟩), h0.2⟩
      · rintro ⟨(⟨h0, h1⟩ | ⟨h0, h1⟩) | hx, hle⟩
        · exact Or.inl (Or.inl ⟨⟨h0.1, hle⟩, h1⟩)
        · exact Or.inr ⟨⟨h0.1, hle⟩, h1⟩
        · exact Or.inl (Or.inr hx)
    rw [himage, union_inter_distrib_right,
      show f '' Icc 0 1 ∩ {x | 1 ≤ P.depth x} = ∅ from ?_, union_empty,
      show Φ '' pp.image ∩ {x | 1 ≤ P.depth x} = Φ '' B from ?_]
    · exact hBp.image _ (hBC.drawing.smooth.continuousOn.mono
        (hBeq.le.trans (inter_subset_left.trans pp.image_subset)))
    · rw [hBeq]
      ext y
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hd⟩
        refine ⟨x, ⟨hx, ?_⟩, rfl⟩
        simp only [mem_ofPred_eq, hBC.depth_eq _ (pp.image_subset hx)] at hd
        exact show x 0 ≤ 0 by linarith
      · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
        refine ⟨mem_image_of_mem _ hx, ?_⟩
        show 1 ≤ P.depth _
        rw [hBC.depth_eq _ (pp.image_subset hx)]
        linarith [show x 0 ≤ 0 from hx0]
    · rw [eq_empty_iff_forall_notMem]
      rintro _ ⟨⟨s, hs, rfl⟩, hd⟩
      exact absurd (show 1 ≤ P.depth (f s) from hd) (not_le.2 (hflt s hs))
  · intro y hy hyb
    rw [himage]
    rcases exists_rayCurve_of_mem h (hG hyb) (W.openPart_subset_carrier hy) with
      e | ⟨j, ρ, hρ, e⟩
    · refine Or.inl (Or.inl ⟨!₂[0, 0], hlinemem 0 ⟨by linarith, by linarith⟩, ?_⟩)
      rw [e, ← hBC.zero]
      exact congrArg Φ (PiLp.ext (Fin.forall_fin_two.2 ⟨by simp, by simp⟩))
    rcases le_total ρ (a j) with hle | hle
    swap
    · exact Or.inr ⟨j, ρ, ⟨hle, hρ.2⟩, e⟩
    have hρa : ρ ∈ Icc 0 (a j) := ⟨hρ.1.le, hle⟩
    have hjl := hBC.eq_up_or_lo ⟨hρ.1, (hinr j ρ hρa).2⟩ (e ▸ hyb)
    refine Or.inl (Or.inl ⟨γ j ρ, ?_, ?_⟩)
    · have e0 := (hBC.line j hjl ρ (hinr j ρ hρa)).1
      rw [show γ j ρ = !₂[0, γ j ρ 1] from
        PiLp.ext (Fin.forall_fin_two.2 ⟨by simpa using e0, by simp⟩)]
      refine hlinemem _ ?_
      have h1 := (ha j).2.2.1 ρ hρa
      have h0 : γ j 0 1 = 0 := by simp [(hBC.ray j).1]
      by_cases hj : j = lo
      · rw [if_pos hj, abs_le] at h1
        exact ⟨h1.1, by linarith [h1.2]⟩
      · rw [if_neg hj, abs_le] at h1
        have := ((hBC.strictMono j).1 hj).monotoneOn (left_mem_Icc.2 hBC.radius.1.le)
          (hinr j ρ hρa) hρ.1.le
        simp only [h0] at this
        exact ⟨by linarith, h1.2⟩
    · rw [e]
      exact ((hBC.ray j).2.2 ρ (hinr j ρ hρa)).1 (hγbox j ρ hρa)
  · intro c
    refine ⟨?_, Or.inr ⟨?_, ?_⟩⟩
    · rw [disjoint_left]
      rintro _ ⟨x, hx, rfl⟩
      exact (hdeep _ (hsq c x hx)).2.1
    · rcases c with _ | _
      · refine Or.inr ⟨b, rfl, .inr lo, .inl (.inr ()), .inl (.inl ()), hF₀, hF₁, ?_, ?_, rfl⟩
        · show [col' lo.castSucc, col' (Fin.last n)] = _
          simp [CouponKind.bottom, hcol', hcol, hBC.ne.symm]
        · show [Nt] = _
          simp [CouponKind.top, hNt, hy₀lab]
      · refine Or.inl ⟨y₀, rfl, .inl (.inl ()), .inr up, inn.map Sum.inr, hV₀, hV₁, rfl, ?_, ?_, ?_⟩
        · show col' up.castSucc = _
          simp [hcolj, hcol, hNt]
        · intro p hp
          obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
          show col' j.castSucc = A
          simp [hcolj, hcol, (hinnmem j).1 hj]
        · exact congrArg (fun i => Arrow.mk (boundaryFan A Nt i))
            (List.length_map ..).symm
    · rcases c with _ | _
      · refine ⟨1 / 3, by norm_num, fun x hx => ?_, fun y hk => ?_, fun x hx => ?_⟩
        · have he : P.depth (part.plaque false x) = 1 - 3 * H * (x.1 - 1 / 3) := by
            show P.depth (Φ (affineSquare o₁ u₁ v₁ x)) = _
            rw [hBC.depth_eq _ (hU₁ hx), (affineSquare_rectangle _ _ _ _ x).1]
            ring
          rw [he]
          refine ⟨⟨fun e => ?_, fun e => ?_⟩, ⟨fun e => ?_, fun e => ?_⟩⟩
          · nlinarith
          · rw [e]; ring
          · nlinarith
          · nlinarith
        · exact nomatch hk
        · exact lt_of_lt_of_le' (hdeep _ (hsq false x hx)).1 (by linarith)
      · refine ⟨1 / 2, by norm_num, fun x hx => ?_, fun y hk => ?_, fun x hx => ?_⟩
        · have he : P.depth (part.plaque true x) = 1 - 2 * L * (x.1 - 1 / 2) := by
            show P.depth (Φ (affineSquare o₂ u₂ v₂ x)) = _
            rw [hBC.depth_eq _ (hU₂ hx), (affineSquare_rectangle _ _ _ _ x).1]
            ring
          rw [he]
          refine ⟨⟨fun e => ?_, fun e => ?_⟩, ⟨fun e => ?_, fun e => ?_⟩⟩
          · nlinarith
          · rw [e]; ring
          · nlinarith
          · nlinarith
        · have hy : y₀ = y := CouponKind.boundaryVertex.inj hk
          refine ⟨1 / 2, by norm_num, ?_⟩
          rw [← hy]
          show P.proj (Φ (affineSquare o₂ u₂ v₂ (1 / 2, 1 / 2))) = yf
          obtain ⟨e0, e1⟩ := affineSquare_rectangle (-L) L (2 * H) (3 * H) (1 / 2, 1 / 2)
          rw [show affineSquare o₂ u₂ v₂ (1 / 2, 1 / 2) = !₂[0, 5 / 2 * H] from
            PiLp.ext (Fin.forall_fin_two.2 ⟨e0.trans (by simp; ring), e1.trans (by simp; ring)⟩)]
        · exact lt_of_lt_of_le' (hdeep _ (hsq true x hx)).1 (by linarith)
  · rintro (⟨⟩ | ⟨⟩)
    · exact Or.inr (Or.inl hpiece)
    · exact Or.inr (Or.inr ⟨b, hlegr⟩)
  · intro c x _ hx
    rcases c with _ | _
    · rw [hF₀] at hx
      obtain rfl : Sum.inr lo = x := Option.some.inj hx
      exact (hBC.line lo (Or.inr rfl) _ (hra lo)).2
    · rw [hV₀] at hx
      obtain rfl : Sum.inl (.inl ()) = x := Option.some.inj hx
      exact hpiece
  · intro c b' x hk hx
    rcases c with _ | _
    · obtain rfl : b = b' := CouponKind.boundaryField.inj hk
      rw [hF₀] at hx
      exact ⟨.inr (), (Option.some.inj hx).symm, hlegr⟩
    · exact nomatch hk
  · intro j _ hj
    refine ⟨false, trivial, ?_⟩
    have : j = lo := by simpa [hout'] using hj
    rw [hF₀, this]
    rfl
  · intro b' hb'
    obtain rfl := X.bdryPt_injective hb'
    have h0 : (0 : Plane) ∈ affineSquare o₁ u₁ v₁ '' unitSquare := by
      rw [himg₁]
      exact ⟨by simp [hH.le], by simp [hH.le]⟩
    obtain ⟨x, hx, hx0⟩ := h0
    refine ⟨false, ⟨x, hx, ?_⟩, rfl, fun c hk => ?_, _, hlegr⟩
    · show Φ (affineSquare o₁ u₁ v₁ x) = _
      rw [hx0, hBC.zero, hc]
    · rcases c with _ | _
      · rfl
      · exact nomatch hk
  · rintro (⟨⟩ | ⟨⟩) (_ | _)
    · exact Or.inl ⟨false, List.mem_singleton_self _⟩
    · exact Or.inl ⟨true, List.mem_singleton_self _⟩
    · exact Or.inr hf0
    · refine Or.inl ⟨false, ?_⟩
      show _ ∈ part.legs false false
      rw [hF₀]
      exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
  · rintro (u₀ | ⟨⟩)
    · have hout : ∀ x ∈ Icc (0 : ℝ) 1, Φ (χ x) ∉ closure (P.inside ε) := fun x hx =>
        (hdeep _ (Or.inr (mem_iUnion.2 ⟨(), mem_image_of_mem _ hx⟩))).2.1
      have e : {s ∈ Icc (0 : ℝ) 1 | part.core (.inl u₀) s ∉ P.inside ε} = Icc 0 1 :=
        sep_eq_self_iff_mem_true.2 fun x hx hin => hout x hx (subset_closure hin)
      rw [e]
      exact ⟨ordConnected_Icc, ⟨0, by simp, 1, by simp, zero_ne_one⟩,
        fun h' => hout 0 (by simp) (frontier_subset_closure h'),
        fun h' => hout 1 (by simp) (frontier_subset_closure h')⟩
    · refine ⟨⟨fun s ⟨hs, hs'⟩ s' ⟨hs₁, hs₁'⟩ x hx => ?_⟩, ?_, fun h' => ?_,
        fun h' => hf1.2 (frontier_subset_closure h')⟩
      · have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hs.1.trans hx.1, hx.2.trans hs₁.2⟩
        refine ⟨hxI, fun hin => hs' ((hinside s hs).2 ?_)⟩
        have hin' := (hinside x hxI).1 hin
        rw [hfd x hxI] at hin'
        rw [hfd s hs]
        nlinarith [hx.1]
      · have hc' : ContinuousWithinAt f (Icc 0 1) 1 :=
          hfs.continuousOn 1 (right_mem_Icc.2 zero_le_one)
        have hev := hc'.preimage_mem_nhdsWithin
          (isClosed_closure.isOpen_compl.mem_nhds (show f 1 ∈ (closure (P.inside ε))ᶜ from hf1.2))
        obtain ⟨l, hl, hlsub⟩ := (mem_nhdsLE_iff_exists_Icc_subset).1
          (show f ⁻¹' (closure (P.inside ε))ᶜ ∈ 𝓝[≤] (1 : ℝ) by
            rw [← nhdsWithin_Icc_eq_nhdsLE zero_lt_one]; exact hev)
        have hl' : max l (1 / 2) < 1 := max_lt hl (by norm_num)
        refine ⟨max l (1 / 2), ⟨⟨le_max_of_le_right (by norm_num), hl'.le⟩, fun hin =>
          hlsub ⟨le_max_left _ _, hl'.le⟩ (subset_closure hin)⟩, 1, ⟨right_mem_Icc.2 zero_le_one,
          fun hin => hf1.2 (subset_closure hin)⟩, hl'.ne⟩
      · exact ((P.isOpen_inside ε).inter_frontier_eq.le ⟨hf0, h'⟩).elim
  · intro y hy hyr
    obtain ⟨hyd, hyd1, hyW⟩ := P.collarRing_reach hK₁ hfar hy hyr
    rw [himage]
    constructor
    · rintro (⟨x, hx, rfl⟩ | ⟨s, hs, rfl⟩)
      · linarith [(hdeep x hx).1]
      · exact hK₁.line b _ ⟨(hflt s hs).le, (hfp s hs).trans hc⟩ hy.2.1 hyd
    · intro htr
      obtain ⟨b', hb'⟩ := hK₁.band y htr hy.2.1 hyd
      have hq' : P.proj y = W.centrePt := by
        rw [hc, hb', mem_singleton_iff.1 (hmarks ⟨Or.inr ⟨b', rfl⟩, hb' ▸ hyW⟩)]
      refine Or.inr ⟨(P.depth y - 1 / 2) / κ, ?_, ?_⟩
      · refine ⟨div_nonneg (by linarith [hy.2.1]) hκ0.le, (div_le_one hκ0).2 ?_⟩
        have := hf1.1
        rw [hfd 1 (right_mem_Icc.2 zero_le_one), one_mul] at this
        linarith
      · have hs : (P.depth y - 1 / 2) / κ ∈ Icc (0 : ℝ) 1 := by
          refine ⟨div_nonneg (by linarith [hy.2.1]) hκ0.le, (div_le_one hκ0).2 ?_⟩
          have := hf1.1
          rw [hfd 1 (right_mem_Icc.2 zero_le_one), one_mul] at this
          linarith
        refine P.isCollar.2.2.2.2.injOn (hflt _ hs).le hyd1.le
          (Prod.ext ((hfp _ hs).trans hq'.symm) ((hfd _ hs).trans ?_))
        rw [div_mul_cancel₀ _ hκ0.ne']
        ring
  · rintro (⟨⟩ | ⟨⟩) s hs hfr
    · exfalso
      obtain ⟨h1, -, h3, -⟩ := hdeep _ (Or.inr (mem_iUnion.2 ⟨(), mem_image_of_mem χ hs⟩))
      rcases hfr with hfr | hfr
      · linarith [show P.depth (Φ (χ s)) < _ from hfr.2]
      · obtain ⟨b', hb'⟩ := mem_iUnion.1 hfr
        exact h3 b' (P.ring_mono (fun x hx => le_of_lt hx.2) hb')
    · have hband : 1 / 2 < P.depth (f s) ∧ P.depth (f s) < 1 / 2 + 2 * ε := by
        rcases hfr with hfr | hfr
        · exact hfr
        · obtain ⟨b', hb'⟩ := mem_iUnion.1 hfr
          have := (hK₁.deep b' (P.ring_mono (fun x hx => le_of_lt hx.2) hb')).1
          exact absurd (show 1 < P.depth (f s) from this) (not_lt.2 (hflt s hs).le)
      have hd : derivWithin (fun s => P.depth (f s)) (Icc 0 1) s = κ := by
        rw [derivWithin_congr (f := fun s => 1 / 2 + s * κ)
          (fun x hx => hfd x hx) (hfd s hs)]
        exact (((((hasDerivAt_id s).mul_const κ).const_add (1 / 2)).congr_deriv
          (one_mul κ)).hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)
      obtain ⟨r₁, s₁, hs₁, hcol₁, hsame⟩ := hK₁.sameAt_of_band (b := b) hfs hs
        (fun x hx => (hfp x hx).trans hc) (hd ▸ hκ0) hband.1 hband.2
      refine ⟨r₁, s₁, hs₁, ?_, hsame⟩
      show col' (Fin.last n) = _
      rw [← hcol₁]
      simp [hcol']
  all_goals
    intro b' hb'
    have hi := X.bulkPt_interior b'
    rw [← hb', ← ModelWithCorners.compl_boundary] at hi
    exact absurd (X.bdryPt_boundary b) hi

end DefectTQFT.FRS

end
