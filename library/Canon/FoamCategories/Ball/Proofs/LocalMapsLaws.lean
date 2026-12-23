/-
The local maps of columns are lawful and closed.
-/
import Canon.FoamCategories.Ball.Proofs.LocalMapsInputs
import Canon.Lemmas.FloerLinks.TangleMaps.RootPowers
import Canon.Lemmas.FoamCategories.Lasagna.Insertion
import Canon.Lemmas.FoamCategories.Lasagna.IdentityEvent
import Canon.Lemmas.FoamCategories.Reidemeister.LoopFoams

/-!
# The laws of local maps

Comparisons are moved along by homeomorphisms of the plane that carry one picture to another, and
two paths of such homeomorphisms carry a picture to drawings compared by the identity.  So over a
missed column the transport of the chosen drawing is local, and the only local morphism.

## Main results

* `FloerLinks.LocalMaps.isLawfulData`: the local maps are lawful data.
* `FloerLinks.LocalMaps.isLocalClosed`: the local maps between sections are closed.
-/

noncomputable section

open CategoryTheory FoamCat Set Canon.LinkCobordism Filter Topology

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- The inverses of a continuous family of homeomorphisms of the plane are a continuous family. -/
theorem continuous_symm_family {G : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hG : Continuous fun p : ℝ × (ℝ × ℝ) => G p.1 p.2) :
    Continuous fun p : ℝ × (ℝ × ℝ) => (G p.1).symm p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨τ₀, y₀⟩
  set x₀ := (G τ₀).symm y₀ with hx₀
  refine Metric.continuousAt_iff'.2 fun ε hε => ?_
  have hne : ∀ z ∈ Metric.sphere x₀ ε, G τ₀ z ≠ y₀ := fun z hz h => by
    rw [hx₀, ← h, Homeomorph.symm_apply_apply, Metric.mem_sphere, dist_self] at hz
    exact hε.ne hz
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
    ((((isCompact_sphere x₀ ε).image (G τ₀).continuous).isClosed.isOpen_compl).mem_nhds
      (show y₀ ∉ G τ₀ '' Metric.sphere x₀ ε by rintro ⟨z, hz, h⟩; exact hne z hz h))
  have hsphere : ∀ᶠ τ in 𝓝 τ₀, ∀ z ∈ Metric.sphere x₀ ε, δ / 2 < dist (G τ z) y₀ :=
    (isCompact_sphere x₀ ε).eventually_forall_of_forall_eventually fun z hz =>
      (hG.dist continuous_const).continuousAt.preimage_mem_nhds (Ioi_mem_nhds
        ((half_lt_self hδ).trans_le (le_of_not_gt fun h =>
          hball (Metric.mem_ball.2 h) ⟨z, hz, rfl⟩)))
  have hcentre : ∀ᶠ τ in 𝓝 τ₀, dist (G τ x₀) y₀ < δ / 2 :=
    ((hG.comp (continuous_id.prodMk continuous_const)).dist continuous_const).continuousAt
      |>.preimage_mem_nhds (Iio_mem_nhds (by simp [half_pos hδ]))
  filter_upwards [(hsphere.and hcentre).prod_inl_nhds y₀,
    (Metric.ball_mem_nhds y₀ (half_pos hδ) |> fun h =>
      (continuous_snd.continuousAt (x := (τ₀, y₀))).preimage_mem_nhds h)] with p hp hy
  obtain ⟨hs, hc⟩ := hp
  have hS : _root_.IsPreconnected ((G p.1).symm '' Metric.ball y₀ (δ / 2)) :=
    (convex_ball y₀ (δ / 2)).isPreconnected.image _ (G p.1).symm.continuous.continuousOn
  have hsub : (G p.1).symm '' Metric.ball y₀ (δ / 2) ⊆ Metric.ball x₀ ε :=
    IsPreconnected.subset_left_of_subset_union (v := (Metric.closedBall x₀ ε)ᶜ) Metric.isOpen_ball
    Metric.isClosed_closedBall.isOpen_compl
    (Set.disjoint_left.2 fun z h h' => h' (Metric.ball_subset_closedBall h))
    (by
      rintro _ ⟨y, hy', rfl⟩
      rcases lt_trichotomy (dist ((G p.1).symm y) x₀) ε with h | h | h
      · exact .inl h
      · have := hs _ h
        rw [Homeomorph.apply_symm_apply] at this
        exact absurd (Metric.mem_ball.1 hy') (not_lt.2 this.le)
      · exact .inr (fun h' => (not_lt.2 (Metric.mem_closedBall.1 h')) h))
    ⟨x₀, ⟨G p.1 x₀, hc, Homeomorph.symm_apply_apply _ _⟩, Metric.mem_ball_self hε⟩ hS
  exact hsub ⟨p.2, hy, rfl⟩

section Curves

variable {L L' : Canon.Link}

variable {N : ℕ}

/-- Comparisons stay when the curves are read with other parameters. -/
theorem IsComparison.congr (h : SameCurves L L') (hL' : L'.IsGeneric) {A B : Drawn L}
    {φ : A.kom N ⟶ B.kom N} (hφ : IsComparison A B φ) :
    IsComparison (A.congr h hL') (B.congr h hL') φ := by
  induction hφ with
  | @step A B ψ σ F H hF hH hdraw h0 h1 =>
    exact .step (A := A.congr h hL') (B := B.congr h hL') H hF hH
      (fun t ht => h.draws hL' (hdraw t ht)) h0 h1
  | refl A => exact .refl _
  | trans _ _ ih ih' => exact ih.trans ih'

/-- A drawing carried by a homeomorphism of the plane. -/
def Drawn.carry (A : Drawn L) {G : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hG : Carries L L' G) : Drawn L' where
  diagram := A.diagram
  uncoloured := A.uncoloured
  apart := A.apart
  chart := A.chart.trans G
  draws := (hG _ _).1 A.draws

/-- Comparisons are carried along. -/
theorem IsComparison.carry {G : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hG : Carries L L' G) {A B : Drawn L}
    {φ : A.kom N ⟶ B.kom N} (hφ : IsComparison A B φ) :
    IsComparison (A.carry hG) (B.carry hG) φ := by
  induction hφ with
  | @step A B ψ σ F H hF hH hdraw h0 h1 =>
    exact .step (A := A.carry hG) (B := B.carry hG) (fun t => (H t).trans G) hF
      (G.continuous.comp hH) (fun t ht => (hG _ _).1 (hdraw t ht))
      (fun x hx => congrArg G (h0 hx)) fun x hx => congrArg G (h1 hx)
  | refl A => exact .refl _
  | trans _ _ ih ih' => exact ih.trans ih'

/-- Drawings of one diagram joined by a path of charts are compared by the identity. -/
theorem isComparison_of_path (A : Drawn L) (h' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ))
    (hd' : Draws A.diagram (Knot.Link.ofPeriodOne L (Equiv.refl _)) h')
    (H : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (hH : Continuous fun p : ℝ × (ℝ × ℝ) => H p.1 p.2)
    (hdraw : ∀ t ∈ Icc (0 : ℝ) 1,
      Draws A.diagram (Knot.Link.ofPeriodOne L (Equiv.refl _)) (H t))
    (h0 : ∀ x, H 0 x = A.chart x) (h1 : ∀ x, H 1 x = h' x) :
    IsComparison (N := N) A ⟨A.diagram, A.uncoloured, A.apart, h', hd'⟩
      (𝟙 (A.kom N)) := by
  obtain ⟨F, hF, hid⟩ := exists_isotopyMap_refl (N := N) A.uncoloured
  have key := IsComparison.step (A := A)
    (B := (⟨A.diagram, A.uncoloured, A.apart, h', hd'⟩ : Drawn L)) H hF hH hdraw
    (fun x _ => h0 x) (fun x _ => h1 x)
  have e : FoamKom.homMk (X := A.kom N) (Y := A.kom N) F = 𝟙 (A.kom N) :=
    (FoamKom.homMk_eq_iff.2 (FoamKom.isHomotopic_of_eq rfl fun i => by rw [hid i]; rfl)).trans
      (FoamKom.homMk_identity _)
  exact e ▸ key

end Curves

section Transport

variable {N : ℕ} {L₀ L₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁} {s t : ℝ}

/-- Two carrying paths give one comparison to a drawing at the last time. -/
theorem comparison_eq_of_paths (hC : HasComparisons N) {L M : Canon.Link} (hst : s ≤ t)
    {G G' : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hG : IsCarryingPath T s t L G)
    (hG' : IsCarryingPath T s t L G') (hM : T.IsSliceAt t M) (hgen : M.IsGeneric) (A : Drawn L)
    {B : Drawn M} {φ ψ : A.kom N ⟶ B.kom N}
    (hφ : IsComparison (A.carry (hG.carries t (right_mem_Icc.2 hst) M hM hgen)) B φ)
    (hψ : IsComparison (A.carry (hG'.carries t (right_mem_Icc.2 hst) M hM hgen)) B ψ) :
    φ = ψ := by
  set τ : ℝ → ℝ := fun u => t - u * (t - s) with hτ
  have hτc : Continuous τ := by simp only [hτ]; fun_prop
  have hτm : ∀ u ∈ Icc (0 : ℝ) 1, τ u ∈ Icc s t := fun u hu => by
    simp only [hτ]
    constructor <;> nlinarith [hu.1, hu.2]
  let H : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := fun u =>
    (A.chart.trans (G (τ u))).trans ((G' (τ u)).symm.trans (G' t))
  have hH : Continuous fun p : ℝ × (ℝ × ℝ) => H p.1 p.2 := by
    show Continuous fun p : ℝ × (ℝ × ℝ) => G' t ((G' (τ p.1)).symm (G (τ p.1) (A.chart p.2)))
    exact (G' t).continuous.comp ((continuous_symm_family hG'.continuous).comp
      ((hτc.comp continuous_fst).prodMk (hG.continuous.comp
        ((hτc.comp continuous_fst).prodMk (A.chart.continuous.comp continuous_snd)))))
  have hdraw : ∀ u ∈ Icc (0 : ℝ) 1, Draws A.diagram
      (Knot.Link.ofPeriodOne M (Equiv.refl _)) (H u) := fun u hu => by
    obtain ⟨L', hL', hgL'⟩ := hG.exists_slice _ (hτm u hu)
    have h₁ := (hG.carries _ (hτm u hu) L' hL' hgL' _ _).1 A.draws
    have h₂ : Draws A.diagram (Knot.Link.ofPeriodOne L (Equiv.refl _))
        ((A.chart.trans (G (τ u))).trans (G' (τ u)).symm) := by
      refine (hG'.carries _ (hτm u hu) L' hL' hgL' _ _).2 ?_
      convert h₁ using 1
      ext x <;> simp
    exact (hG'.carries t (right_mem_Icc.2 hst) M hM hgen _ _).1 h₂
  have h0 : ∀ x, H 0 x = G t (A.chart x) := fun x => by simp [H, hτ]
  have h1 : ∀ x, H 1 x = G' t (A.chart x) := fun x => by
    have e : (G' s).symm (A.chart x) = A.chart x :=
      (G' s).symm_apply_eq.2 (hG'.apply_start _).symm
    simp [H, hτ, hG.apply_start, e]
  have hloop := isComparison_of_path (N := N)
    (A.carry (hG.carries t (right_mem_Icc.2 hst) M hM hgen))
    (A.chart.trans (G' t))
    (A.carry (hG'.carries t (right_mem_Icc.2 hst) M hM hgen)).draws H hH hdraw h0 h1
  have h := hloop.trans hψ
  exact (hC.unique hgen hφ h).trans (Category.id_comp ψ)

end Transport

section Powers

variable {N : ℕ} {D D' D'' : GlFoam.DrawnDiagram} {d d' : ℤ}

/-- Powers add when one of two factors has degree zero. -/
theorem IsPowerNormal.compose (hD' : D'.IsUncoloured) (hD'' : D''.IsUncoloured) {e e' : ℤ}
    (he : e = 0 ∨ e' = 0) {f : GradedChainMap N D D' d} {g : GradedChainMap N D' D'' d'}
    (hf : IsPowerNormal e f) (hg : IsPowerNormal e' g) :
    IsPowerNormal (e + e') (FoamKom.compose f g) := by
  obtain ⟨p, hp, hfn, hfb⟩ := hf
  obtain ⟨q, hq, hgn, hgb⟩ := hg
  refine ⟨p + q, by omega, ?_, fun h => ?_⟩
  · rcases he with rfl | rfl
    · exact (hfb rfl).compose_isRootNormal hD' hD'' hgn
    · exact hfn.compose_isRootBalanced hD' hD'' (hgb rfl)
  · have : e = 0 ∧ e' = 0 := by omega
    exact (hfb this.1).compose hD' (hgb this.2)

end Powers

section Laws

variable {N : ℕ} {L₀ L₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ}
  {X Y W W' : Canon.DrawnDiagram} {K : T.ColumnCut c r a b X.drawing Y.drawing} {s t : ℝ}

/-- The degree of a tangle map may be rewritten. -/
theorem exists_recast {D D' : GlFoam.DrawnDiagram} {U : Set (ℝ × ℝ)} {m : ℕ} {d₀ d e₀ e : ℤ}
    (hd : d₀ = d) (he : e₀ = e) {f : GradedChainMap N D D' d₀}
    (hT : TangleMaps.IsTangleMap U m f) (hP : IsPowerNormal e₀ f) :
    ∃ f' : GradedChainMap N D D' d, TangleMaps.IsTangleMap U m f' ∧ IsPowerNormal e f' ∧
      FoamKom.homMk (X := (⟨D⟩ : FoamKom N)) (Y := ⟨D'⟩) f' =
        FoamKom.homMk (X := (⟨D⟩ : FoamKom N)) (Y := ⟨D'⟩) f := by
  subst hd he
  exact ⟨f, hT, hP, rfl⟩

/-- The transport along a carrying path that moves the marks of the column. -/
theorem locS_transport (hC : HasComparisons N) (hL : HasLocalComparisons N)
    (S : K.Section s W) (S' : K.Section t W') {G : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hG : Carries W.link W'.link (G t))
    (hdisc : G t '' Canon.roundDisc c r = Canon.roundDisc c r)
    (hend : ∀ i j, G t (planeProj (K.holeAt s i j).1) = planeProj (K.holeAt t i j).1)
    (hcirc : ∀ q, G t '' (planeProj '' K.circleAt s q) = planeProj '' K.circleAt t q)
    {φ : obj N W ⟶ obj N W'} (hφ : IsComparison ((drawn W).carry hG) (drawn W') φ) :
    locS N S S' 0 φ := by
  intro A B o ρ m h
  have h' : SectionsAdapted K t t (A.carry hG) B o ρ m := by
    refine ⟨h.radius_pos, h.agree, h.rim, h.rim', ?_, h.chart_disc', fun i => ?_, fun q => ?_⟩
    · show (fun x => G t (A.chart x)) '' Canon.roundDisc o ρ = _
      rw [← image_image (G t) A.chart, h.chart_disc, hdisc]
    · show B.chart (A.chart.symm ((G t).symm (planeProj (K.holeAt t i.1 i.2).1))) = _
      rw [show (G t).symm (planeProj (K.holeAt t i.1 i.2).1) = planeProj (K.holeAt s i.1 i.2).1
        from (G t).symm_apply_eq.2 (hend i.1 i.2).symm]
      exact h.end_eq i
    · show B.chart '' ((A.chart.symm ∘ (G t).symm) '' (planeProj '' K.circleAt t q)) = _
      have e : (G t).symm '' (planeProj '' K.circleAt t q) = planeProj '' K.circleAt s q := by
        rw [← hcirc]
        exact (G t).toEquiv.symm_image_image _
      rw [image_comp, e]
      exact h.circle_eq q
  obtain ⟨f, hf, hp, hcmp⟩ := hL S' h'
  obtain ⟨α, hα⟩ := hC.exists_comparison W.drawing.generic (drawn W) A
  obtain ⟨β, hβ⟩ := hC.exists_comparison W'.drawing.generic (drawn W') B
  exact ⟨f, α, β, hf, hp, hα, hβ,
    hC.unique W'.drawing.generic (hφ.trans hβ) ((hα.carry hG).trans hcmp)⟩

/-- Over a missed column in general position there is only one local morphism of degree zero. -/
theorem loc_unique_missed (hC : HasComparisons N) (hA : HasAdaptedDrawings)
    (hR : HasMissedRigidity N) (hcol : T.IsColumn c r a b) (hX : T.IsSliceAt a X.link)
    (hY : T.IsSliceAt b Y.link)
    (hout : ∀ p ∈ T.carrier, p.2 ∈ Icc a b → Canon.shadowPoint p ∉ Canon.roundDisc c r)
    (hgen : ∀ τ ∈ Icc a b, T.IsGenericOver τ univ) {φ ψ : obj N X ⟶ obj N Y}
    (hφ : loc N K 0 φ) (hψ : loc N K 0 ψ) : φ = ψ := by
  obtain ⟨A, B, o, ρ, m, h⟩ := hA.exists_pair hcol hX hY K
  obtain ⟨f, α, β, hf, ⟨p, hp, hfn, -⟩, hα, hβ, e⟩ := (locS_ends hcol hX hY).2 hφ A B o ρ m h
  obtain ⟨g, α', β', hg, ⟨q, hq, hgn, -⟩, hα', hβ', e'⟩ :=
    (locS_ends hcol hX hY).2 hψ A B o ρ m h
  obtain rfl := hC.unique X.drawing.generic hα hα'
  obtain rfl := hC.unique Y.drawing.generic hβ hβ'
  obtain rfl : p = q := by omega
  have hfg : FoamKom.homMk (X := A.kom N) (Y := B.kom N) f = FoamKom.homMk g :=
    FoamKom.homMk_eq_iff.2 (hR hcol hX hY hout hgen h A.diagram B.diagram m h.agree
      (sameInside_refl _ _ _) (sameInside_refl _ _ _)
      p f g hf hg hfn hgn)
  let i := comparisonIso hC Y.drawing.generic (drawn Y) B
  have hi : β = i.hom :=
    hC.unique Y.drawing.generic hβ (isComparison_comparisonIso hC Y.drawing.generic _ _)
  rw [← Iso.cancel_iso_hom_right φ ψ i, ← hi, e, e', hfg]

/-- **The local maps are lawful data.** -/
theorem isLawfulData (hC : HasComparisons N) (hL : HasLocalComparisons N)
    (hA : HasAdaptedDrawings) (hG : HasCarriers) (hR : HasMissedRigidity N) :
    ColumnRule.IsLawfulData (obj N) (loc N) (rel N) where
  exists_relabel {X Y} M := by
    by_cases h : IsRedrawing X Y M
    · obtain ⟨φ, hφ⟩ := hC.exists_comparison Y.drawing.generic
        ((drawn X).congr h.exists_reparam Y.drawing.generic) (drawn Y)
      exact ⟨φ, .inl ⟨h, hφ⟩⟩
    · exact ⟨_, .inr ⟨h, rfl⟩⟩
  relabel_unique {X Y M φ ψ} hφ hψ := by
    rcases hφ with ⟨h, hφ⟩ | ⟨h, rfl⟩ <;> rcases hψ with ⟨h', hψ⟩ | ⟨h', rfl⟩
    exacts [hC.unique Y.drawing.generic hφ hψ, absurd h h', absurd h' h, rfl]
  relabel_refl {X M φ} hc hk hφ := by
    obtain ⟨h, hφ⟩ | ⟨h, -⟩ := hφ
    exacts [hC.unique X.drawing.generic hφ (IsComparison.refl (drawn X)),
      absurd (isRedrawing_self M hc hk) h]
  relabel_comp {X Y Z M N' P φ ψ} hM hN hc hk hφ hψ := by
    obtain ⟨h, hφ⟩ | ⟨h, -⟩ := hφ
    swap
    · exact absurd hM h
    obtain ⟨h', hψ⟩ | ⟨h', -⟩ := hψ
    swap
    · exact absurd hN h'
    exact .inl ⟨hM.trans hN hc hk, (hφ.congr h'.exists_reparam Z.drawing.generic).trans hψ⟩
  loc_withMotion := loc_withMotion
  exists_missed {L₀ L₁ T c r a b X Y} hcol hX hY hout hgen K := by
    obtain ⟨G, hG, hdisc, hend, hcirc⟩ :=
      hG hcol hX (K.start hcol hX) (K.finish hcol hY) hcol.lt.le hgen
    have hc := hG.carries b (right_mem_Icc.2 hcol.lt.le) Y.link hY Y.drawing.generic
    obtain ⟨φ, hφ⟩ := hC.exists_comparison Y.drawing.generic ((drawn X).carry hc) (drawn Y)
    have hloc : loc N K 0 φ := (locS_ends hcol hX hY).1
      (locS_transport hC hL _ _ hc hdisc hend hcirc hφ)
    exact ⟨φ, hloc, fun ψ hψ => loc_unique_missed hC hA hR hcol hX hY hout hgen hψ hloc⟩

/-- **The local maps between sections are closed.** -/
theorem isLocalClosed (hC : HasComparisons N) (hL : HasLocalComparisons N)
    (hA : HasAdaptedDrawings) (hT : HasTangleAlgebra N) (hG : HasCarriers)
    (hR : HasMissedRigidity N) :
    ColumnRule.IsLocalClosed (obj N) (loc N) (locS N) (rel N) where
  comp {L₀ L₁ T c r a b X Y K s t u W W' W'' S S' S'' e e' φ ψ} hcol hX hst htu he hφ hψ := by
    intro A C o ρ m h
    obtain ⟨B, h₁, h₂⟩ := hA.exists_middle S S' S'' hcol hX hst htu h
    obtain ⟨f, α, β, hf, hp, hα, hβ, ef⟩ := hφ A B o ρ m h₁
    obtain ⟨g, β', γ, hg, hq, hβ', hγ, eg⟩ := hψ B C o ρ m h₂
    obtain rfl := hC.unique W'.drawing.generic hβ hβ'
    obtain ⟨F, hF, hFp, eF⟩ := exists_recast
      (show (1 - (N : ℤ)) * e + (1 - (N : ℤ)) * e' = (1 - (N : ℤ)) * (e + e') by ring) rfl
      (hT.compose h₁.rim' hf hg) (hp.compose B.uncoloured C.uncoloured he hq)
    refine ⟨F, α, γ, hF, hFp, hα, hγ, ?_⟩
    rw [eF, FoamKom.homMk_compose (Y := B.kom N), Category.assoc, eg, ← Category.assoc, ef,
      Category.assoc]
  redraw {L₀ L₁ T c r a b X Y K t W W'} S S' {M} hM g hg := by
    intro A B o ρ m h
    obtain ⟨hM, hg⟩ | ⟨hM', -⟩ := hg
    swap
    · exact absurd hM hM'
    obtain ⟨f, hf, hp, hcmp⟩ := hL S'
      (A := A.congr hM.exists_reparam W'.drawing.generic) (B := B)
      (⟨h.radius_pos, h.agree, h.rim, h.rim', h.chart_disc, h.chart_disc', h.end_eq, h.circle_eq⟩)
    obtain ⟨α, hα⟩ := hC.exists_comparison W.drawing.generic (drawn W) A
    obtain ⟨β, hβ⟩ := hC.exists_comparison W'.drawing.generic (drawn W') B
    exact ⟨f, α, β, hf, hp, hα, hβ, hC.unique W'.drawing.generic (hg.trans hβ)
      ((hα.congr hM.exists_reparam W'.drawing.generic).trans hcmp)⟩
  missed {L₀ L₁ T c c' r r' a b s t X Y W W' K} S S' hcol hX hcol' hgen K' hout g hg := by
    obtain ⟨G', hG', hdisc', hend', hcirc'⟩ := hG hcol' S.isSliceAt
      (K'.start hcol' S.isSliceAt) (K'.finish hcol' S'.isSliceAt) hcol'.lt.le hgen
    obtain ⟨G, hG, hdisc, hend, hcirc⟩ := hG hcol hX S S' hcol'.lt.le hgen
    have hc := hG.carries t (right_mem_Icc.2 hcol'.lt.le) _ S'.isSliceAt W'.drawing.generic
    have hc' := hG'.carries t (right_mem_Icc.2 hcol'.lt.le) _ S'.isSliceAt W'.drawing.generic
    obtain ⟨φ, hφ⟩ := hC.exists_comparison W'.drawing.generic ((drawn W).carry hc') (drawn W')
    obtain rfl : g = φ := loc_unique_missed hC hA hR hcol' S.isSliceAt S'.isSliceAt hout hgen hg
      ((locS_ends hcol' S.isSliceAt S'.isSliceAt).1
        (locS_transport hC hL _ _ hc' hdisc' hend' hcirc' hφ))
    obtain ⟨ψ, hψ⟩ := hC.exists_comparison W'.drawing.generic ((drawn W).carry hc) (drawn W')
    obtain rfl := comparison_eq_of_paths hC hcol'.lt.le hG hG' S'.isSliceAt W'.drawing.generic
      (drawn W) hψ hφ
    exact locS_transport hC hL S S' hc hdisc hend hcirc hψ
  shrink {L₀ L₁ T c c' r r' a b s t d X Y W W' K} S S' hcol hX hcol' hin K' g hg := by
    intro A B o ρ m h
    obtain ⟨A₁, B₁, o', ρ', m', hsub, hm, h', h₁, h₂, h₃⟩ :=
      hA.exists_inner S S' hcol hX hcol' hin K' h
    obtain ⟨f, α, β, hf, hp, hα, hβ, ef⟩ :=
      (locS_ends hcol' S.isSliceAt S'.isSliceAt).2 hg A₁ B₁ o' ρ' m' h'
    obtain ⟨u, hu, hup, hcu⟩ := hL S h₁
    obtain ⟨v, hv, hvp, hcv⟩ := hL S' h₃
    have hf' := hT.enlarge hsub hm h₂.agree hf
    obtain ⟨F, hF, hFp, eF⟩ := exists_recast
      (show (1 - (N : ℤ)) * 0 + (1 - (N : ℤ)) * d + (1 - (N : ℤ)) * 0 = (1 - (N : ℤ)) * d by ring)
      (show 0 + d + 0 = d by ring) (hT.compose h₂.rim' (hT.compose h₂.rim hu hf') hv)
      ((hup.compose A₁.uncoloured B₁.uncoloured (.inl rfl) hp).compose B₁.uncoloured B.uncoloured
        (.inr rfl) hvp)
    obtain ⟨α', hα'⟩ := hC.exists_comparison W.drawing.generic (drawn W) A
    refine ⟨F, α', β ≫ FoamKom.homMk v, hF, hFp, hα', hβ.trans hcv, ?_⟩
    rw [eF, FoamKom.homMk_compose (Y := B₁.kom N), FoamKom.homMk_compose (Y := A₁.kom N),
      ← Category.assoc, ef, hC.unique W.drawing.generic hα (hα'.trans hcu)]
    simp only [Category.assoc]
  ends {_ _ _ _ _ _ _ _ _ _} hcol hX hY {_ _} h := (locS_ends hcol hX hY).1 h

end Laws

end FloerLinks.LocalMaps

end
