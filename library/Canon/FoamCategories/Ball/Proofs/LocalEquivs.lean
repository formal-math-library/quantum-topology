/-
Surfaces without critical points act by equivalences that are local both ways.
-/
import Canon.FoamCategories.Ball.Proofs.LocalMapsCarriers
import Canon.FoamCategories.Ball.Proofs.LocalRigidity

/-!
# Local equivalences

A pair of cuts has an equivalence when a local morphism of degree zero has an inverse that is local
with the two cuts exchanged.  Missed columns have them, and once small columns about cusps,
tangencies and triple points have them, so has every stretch of a fine surface without critical
points, by composition.  Over a column the composites are local both ways, though uniqueness of
local morphisms is nowhere used.

## Main definitions

* `FloerLinks.LocalMaps.IsCutEquiv`: a local morphism with a local inverse.
* `FloerLinks.LocalMaps.equivTheory`: the column theory of these.
* `FloerLinks.LocalMaps.HasMoveEquivs`: small columns about moves have them.

## Main results

* `FloerLinks.LocalMaps.hasSmallValues_equivTheory`: values of surfaces without critical points.
* `FloerLinks.LocalMaps.exists_isLocalEquiv_of_isColumn`: **over a column they are local both
  ways.**
-/

noncomputable section

open CategoryTheory FoamCat Set Canon.LinkCobordism

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {L₀ L₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ}
  {X Y W W' W'' : Canon.DrawnDiagram} {K : T.ColumnCut c r a b X.drawing Y.drawing} {s t u : ℝ}

/-- A local morphism of degree zero of a pair of cuts with an inverse that is local with the cuts
exchanged. -/
def IsCutEquiv (N : ℕ) (K : T.ColumnCut c r a b X.drawing Y.drawing)
    (φ : obj N X ⟶ obj N Y) : Prop :=
  loc N K 0 φ ∧ ∃ ψ : obj N Y ⟶ obj N X,
    IsLocalBetween Y X c r (fun x : Σ i, Fin (K.numEnds i) => K.motion.spaceMap (K.hole x.1 x.2).1)
      (fun x => (K.hole x.1 x.2).1) (fun j => K.motion.spaceMap '' K.circle j) K.circle 0 ψ ∧
    φ ≫ ψ = 𝟙 _ ∧ ψ ≫ φ = 𝟙 _

/-- Between the two ends these are the local equivalences. -/
theorem isLocalEquiv_ends (hcol : T.IsColumn c r a b) (hX : T.IsSliceAt a X.link)
    (hY : T.IsSliceAt b Y.link) {φ : obj N X ⟶ obj N Y} :
    IsLocalEquiv (K.start hcol hX) (K.finish hcol hY) φ ↔ IsCutEquiv N K φ := by
  have hq : K.circleAt b = fun j => K.motion.spaceMap '' K.circle j :=
    funext fun j => congrArg (· '' K.circle j) K.motion.spaceAt_end
  simp only [IsLocalEquiv, IsCutEquiv, locS, loc, ColumnCut.circleAt_start, hq, ColumnCut.holeAt,
    Prod.map_fst, ColumnMotion.spaceAt_start, id_eq, ColumnMotion.spaceAt_end]

/-- An equivalence of a pair of cuts is an isomorphism. -/
theorem IsCutEquiv.isIso {φ : obj N X ⟶ obj N Y} (h : IsCutEquiv N K φ) : IsIso φ := by
  obtain ⟨-, ψ, -, h₁, h₂⟩ := h
  exact ⟨⟨ψ, h₁, h₂⟩⟩

variable {S : K.Section s W} {S' : K.Section t W'} {S'' : K.Section u W''}

/-- Morphisms local backwards in time compose. -/
theorem locS_comp_rev (hC : HasComparisons N) (hA : HasAdaptedDrawings) (hT : HasTangleAlgebra N)
    (hcol : T.IsColumn c r a b) (hX : T.IsSliceAt a X.link) (hst : s ≤ t) (htu : t ≤ u)
    {φ : obj N W'' ⟶ obj N W'} {ψ : obj N W' ⟶ obj N W} (hφ : locS N S'' S' 0 φ)
    (hψ : locS N S' S 0 ψ) : locS N S'' S 0 (φ ≫ ψ) := by
  intro C A o ρ m h
  obtain ⟨B, h₁, h₂⟩ := hA.exists_middle S S' S'' hcol hX hst htu (SectionsAdapted.symm h)
  obtain ⟨f, α, β, hf, hp, hα, hβ, ef⟩ := hφ C B o ρ m h₂.symm
  obtain ⟨g, β', γ, hg, hq, hβ', hγ, eg⟩ := hψ B A o ρ m h₁.symm
  obtain rfl := hC.unique W'.drawing.generic hβ hβ'
  obtain ⟨F, hF, hFp, eF⟩ := exists_recast
    (show (1 - (N : ℤ)) * 0 + (1 - (N : ℤ)) * 0 = (1 - (N : ℤ)) * 0 by ring) (zero_add 0)
    (hT.compose h₂.rim hf hg) (hp.compose B.uncoloured A.uncoloured (.inl rfl) hq)
  refine ⟨F, α, γ, hF, hFp, hα, hγ, ?_⟩
  rw [eF, FoamKom.homMk_compose (Y := B.kom N), Category.assoc, eg, ← Category.assoc, ef,
    Category.assoc]

/-- Local equivalences compose. -/
theorem IsLocalEquiv.comp (hlc : ColumnRule.IsLocalClosed (obj N) (loc N) (locS N) (rel N))
    (hC : HasComparisons N) (hA : HasAdaptedDrawings) (hT : HasTangleAlgebra N)
    (hcol : T.IsColumn c r a b) (hX : T.IsSliceAt a X.link) (hst : s ≤ t) (htu : t ≤ u)
    {φ : obj N W ⟶ obj N W'} {φ' : obj N W' ⟶ obj N W''} (h : IsLocalEquiv S S' φ)
    (h' : IsLocalEquiv S' S'' φ') : IsLocalEquiv S S'' (φ ≫ φ') := by
  obtain ⟨hφ, ψ, hψ, e₁, e₂⟩ := h
  obtain ⟨hφ', ψ', hψ', e₁', e₂'⟩ := h'
  refine ⟨?_, ψ' ≫ ψ, locS_comp_rev hC hA hT hcol hX hst htu hψ' hψ, ?_, ?_⟩
  · simpa using hlc.comp hcol hX hst htu (.inl rfl) hφ hφ'
  · rw [Category.assoc, reassoc_of% e₁', e₁]
  · rw [Category.assoc, reassoc_of% e₂, e₂']

/-- A change of drawing is a local equivalence. -/
theorem isLocalEquiv_redraw (hlaw : ColumnRule.IsLawfulData (obj N) (loc N) (rel N))
    (hlc : ColumnRule.IsLocalClosed (obj N) (loc N) (locS N) (rel N)) (S : K.Section t W)
    (S' : K.Section t W') {M : W.diagram.Relabelling W'.diagram} (hM : IsRedrawing W W' M)
    {φ : obj N W ⟶ obj N W'} (hφ : rel N M φ) : IsLocalEquiv S S' φ := by
  obtain ⟨M', hM'⟩ := exists_redrawing S'.isSliceAt S.isSliceAt
  obtain ⟨ψ, hψ⟩ := hlaw.exists_relabel M'
  refine ⟨hlc.redraw S S' hM hφ, ψ, hlc.redraw S' S hM' hψ, ?_, ?_⟩
  · exact hlaw.relabel_refl (M := relabellingComp M M')
      (congrArg (fun P => P.crossing) ((hM.trans hM' (fun _ => rfl) fun _ => rfl).relabelling_unique
        (isRedrawing_self ⟨Equiv.refl _, Equiv.refl _, fun _ => rfl, fun x => by simp⟩ rfl rfl)))
      (congrArg (fun P => P.circle) ((hM.trans hM' (fun _ => rfl) fun _ => rfl).relabelling_unique
        (isRedrawing_self ⟨Equiv.refl _, Equiv.refl _, fun _ => rfl, fun x => by simp⟩ rfl rfl)))
      (hlaw.relabel_comp hM hM' (fun _ => rfl) (fun _ => rfl) hφ hψ)
  · exact hlaw.relabel_refl (M := relabellingComp M' M)
      (congrArg (fun P => P.crossing) ((hM'.trans hM (fun _ => rfl) fun _ => rfl).relabelling_unique
        (isRedrawing_self ⟨Equiv.refl _, Equiv.refl _, fun _ => rfl, fun x => by simp⟩ rfl rfl)))
      (congrArg (fun P => P.circle) ((hM'.trans hM (fun _ => rfl) fun _ => rfl).relabelling_unique
        (isRedrawing_self ⟨Equiv.refl _, Equiv.refl _, fun _ => rfl, fun x => by simp⟩ rfl rfl)))
      (hlaw.relabel_comp hM' hM (fun _ => rfl) (fun _ => rfl) hψ hφ)

/-- The inverse of a homeomorphism that carries drawings carries them back. -/
theorem Carries.symm {L L' : Canon.Link} {G : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (h : Carries L L' G) :
    Carries L' L G.symm := fun D f => by
  have e : (f.trans G.symm).trans G = f := Homeomorph.ext fun x => G.apply_symm_apply (f x)
  have := h D (f.trans G.symm)
  rw [e] at this
  exact this.symm

/-- The comparisons of a drawing are those of the same diagram drawn by an equal chart. -/
theorem isComparison_of_chart_eq {L : Canon.Link} {A B : Drawn L} {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    {hd : Draws A.diagram (Knot.Link.ofPeriodOne L (Equiv.refl _)) h} (e : h = A.chart)
    {φ : A.kom N ⟶ B.kom N}
    (hφ : IsComparison { A with chart := h, draws := hd } B φ) : IsComparison A B φ := by
  subst e
  exact hφ

/-- The transport of a picture in general position has the transport back as inverse. -/
theorem isLocalEquiv_transport (hC : HasComparisons N) (hL : HasLocalComparisons N)
    (S : K.Section s W) (S' : K.Section t W') {G : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hG : Carries W.link W'.link (G t))
    (hdisc : G t '' Canon.roundDisc c r = Canon.roundDisc c r)
    (hend : ∀ i j, G t (planeProj (K.holeAt s i j).1) = planeProj (K.holeAt t i j).1)
    (hcirc : ∀ q, G t '' (planeProj '' K.circleAt s q) = planeProj '' K.circleAt t q)
    {φ : obj N W ⟶ obj N W'} (hφ : IsComparison ((drawn W).carry hG) (drawn W') φ) :
    IsLocalEquiv S S' φ := by
  obtain ⟨ψ, hψ⟩ :=
    hC.exists_comparison W.drawing.generic ((drawn W').carry hG.symm) (drawn W)
  have back : ∀ A : Set (ℝ × ℝ), (G t).symm '' (G t '' A) = A := fun A =>
    (G t).toEquiv.symm_image_image A
  refine ⟨locS_transport hC hL S S' hG hdisc hend hcirc hφ, ψ,
    locS_transport hC hL S' S (G := fun _ => (G t).symm) hG.symm
      (by rw [← hdisc, back, hdisc]) (fun i j => (G t).symm_apply_eq.2 (hend i j).symm)
      (fun q => by rw [← hcirc, back]) hψ, ?_, ?_⟩
  · exact hC.unique W.drawing.generic
      ((isComparison_of_chart_eq (Homeomorph.ext fun x => (G t).symm_apply_apply _)
        (hφ.carry hG.symm)).trans hψ) (.refl _)
  · exact hC.unique W'.drawing.generic
      ((isComparison_of_chart_eq (Homeomorph.ext fun x => (G t).apply_symm_apply _)
        (hψ.carry hG)).trans hφ) (.refl _)

variable (N) in
/-- The column theory of equivalences of cuts. -/
abbrev equivTheory : Canon.LinkCobordism.ColumnTheory (FoamKom N) where
  obj := obj N
  IsColumnMap K _ φ := IsCutEquiv N K φ
  IsRelabelMap := rel N

/-- The theory of equivalences is lawful. -/
theorem isLawful_equivTheory (hC : HasComparisons N) (hL : HasLocalComparisons N)
    (hlaw : ColumnRule.IsLawfulData (obj N) (loc N) (rel N)) : (equivTheory N).IsLawful where
  exists_relabel := hlaw.exists_relabel
  relabel_unique := hlaw.relabel_unique
  relabel_refl := hlaw.relabel_refl
  relabel_comp := hlaw.relabel_comp
  withMotion {_ _ _ _ T S c r a b X Y K d φ} M hplane hspace hcircle h := by
    refine ⟨(loc_withMotion M hplane hspace hcircle).2 h.1, ?_⟩
    show ∃ ψ, IsLocalBetween Y X c r
      (fun x : Σ i, Fin (K.numEnds i) => M.spaceMap (K.hole x.1 x.2).1)
      (fun x => (K.hole x.1 x.2).1)
      (fun j => M.spaceMap '' K.circle j) K.circle 0 ψ ∧ φ ≫ ψ = 𝟙 _ ∧ ψ ≫ φ = 𝟙 _
    simp only [hspace, hcircle]
    exact h.2
  exists_missed {L₀ L₁ T c r a b X Y} hcol hX hY _ hgen K := by
    obtain ⟨G, hG, hdisc, hend, hcirc⟩ :=
      hasCarriers hcol hX (K.start hcol hX) (K.finish hcol hY) hcol.lt.le hgen
    have hc := hG.carries b (right_mem_Icc.2 hcol.lt.le) Y.link hY Y.drawing.generic
    obtain ⟨φ, hφ⟩ := hC.exists_comparison Y.drawing.generic ((drawn X).carry hc) (drawn Y)
    exact ⟨φ, (isLocalEquiv_ends hcol hX hY).1
      (isLocalEquiv_transport hC hL _ _ hc hdisc hend hcirc hφ)⟩

variable (N) in
/-- The small columns about a cusp, tangency or triple point of a fine surface have
equivalences. -/
def HasMoveEquivs : Prop :=
  ∀ {L₀ L₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁} {t a₀ b₀ s : ℝ}
    {F : Canon.CurveFamily},
    T.IsFine → t ∈ Icc (0 : ℝ) 1 → ¬ T.IsGenericOver t univ → T.IsSliceFamily a₀ b₀ F →
    s ∈ Ioo (0 : ℝ) 1 → a₀ + s * (b₀ - a₀) = t →
    ((∃ x, F.IsCuspAt s x) ∨ (∃ x y, F.IsTangencyAt s x y) ∨
      ∃ x y z, F.IsTripleAt s x y z) →
    ∃ δ₀ > 0, ∀ {x : ℝ × ℝ} {r a b : ℝ}, r < δ₀ → t - δ₀ < a → a < t → t < b → b < t + δ₀ →
      ¬ T.IsGenericOver t {x} → T.IsElementaryColumn x r a b 0 → T.IsIsotopyWindow x r a b →
      ∀ {X Y : Canon.DrawnDiagram}, T.IsSliceAt a X.link → T.IsSliceAt b Y.link →
        ∀ K : T.ColumnCut x r a b X.drawing Y.drawing,
          (K.tangle K.discHole).MoveEquiv (K.tangle' K.discHole) →
            ∃ φ, IsCutEquiv N K φ

/-- **Fine surfaces without critical points have values by equivalences of small columns.** -/
theorem hasSmallValues_equivTheory (hC : HasComparisons N) (hL : HasLocalComparisons N)
    (hlaw : ColumnRule.IsLawfulData (obj N) (loc N) (rel N)) (hM : HasMoveEquivs N) (hT : T.IsFine)
    (hreg : ∀ p ∈ T.carrier, ¬ T.IsCriticalPoint p) : (equivTheory N).HasSmallValues T :=
  ColumnTheory.hasSmallValues_of_isFine (isLawful_equivTheory hC hL hlaw) hT
    fun t ht hev δ hδ => by
    rcases hT.event t ht hev with ⟨p, -, hp, -⟩ | ⟨a₀, b₀, F, s, hF, hs, hst, hkind⟩
    · exact absurd hp.1 (hreg p hp.1.1)
    · obtain ⟨δ₂, hδ₂, hmaps⟩ := hM hT ht hev hF hs hst hkind
      obtain ⟨x, r, a, b, hr, h₁, h₂, h₃, h₄, hx, hel, hwin, hmoves⟩ :=
        hT.exists_moveTangleColumn ht hev hF hs hst hkind (lt_min hδ hδ₂)
      have l₀ := min_le_left δ δ₂
      have l₂ := min_le_right δ δ₂
      exact ⟨x, r, a, b, 0, by linarith, by linarith, h₂, h₃, by linarith, hx, hel,
        fun {X Y} hX hY K => hmaps (by linarith) (by linarith) h₂ h₃ (by linarith) hx hel hwin hX hY
          K (hmoves hX hY K)⟩

/-- What is local backwards over a disc inside is local backwards over the disc of the column. -/
theorem locS_shrink_rev (hC : HasComparisons N) (hL : HasLocalComparisons N)
    (hA : HasAdaptedDrawings) (hT : HasTangleAlgebra N) (hcol : T.IsColumn c r a b)
    (hX : T.IsSliceAt a X.link) (S : K.Section s W) (S' : K.Section t W') {c' : ℝ × ℝ} {r' : ℝ}
    (hcol' : T.IsColumn c' r' s t) (hin : Canon.roundDisc c' r' ⊆ Canon.openRoundDisc c r)
    (K' : T.ColumnCut c' r' s t W.drawing W'.drawing) {ψ : obj N W' ⟶ obj N W}
    (hψ : locS N (K'.finish hcol' S'.isSliceAt) (K'.start hcol' S.isSliceAt) 0 ψ) :
    locS N S' S 0 ψ := by
  intro B A o ρ m h
  obtain ⟨A₁, B₁, o', ρ', m', hsub, hm, h', h₁, h₂, h₃⟩ :=
    hA.exists_inner S S' hcol hX hcol' hin K' (SectionsAdapted.symm h)
  obtain ⟨f, β, α, hf, hp, hβ, hα, ef⟩ := hψ B₁ A₁ o' ρ' m' h'.symm
  obtain ⟨u, hu, hup, hcu⟩ := hL S' h₃.symm
  obtain ⟨v, hv, hvp, hcv⟩ := hL S h₁.symm
  have hf' := hT.enlarge hsub hm h₂.agree.symm hf
  obtain ⟨F, hF, hFp, eF⟩ := exists_recast
    (show (1 - (N : ℤ)) * 0 + (1 - (N : ℤ)) * 0 + (1 - (N : ℤ)) * 0 = (1 - (N : ℤ)) * 0 by ring)
    (show (0 : ℤ) + 0 + 0 = 0 by ring) (hT.compose h₂.rim (hT.compose h₂.rim' hu hf') hv)
    ((hup.compose B₁.uncoloured A₁.uncoloured (.inl rfl) hp).compose A₁.uncoloured A.uncoloured
      (.inr rfl) hvp)
  obtain ⟨β', hβ'⟩ := hC.exists_comparison W'.drawing.generic (drawn W') B
  refine ⟨F, β', α ≫ FoamKom.homMk v, hF, hFp, hβ', hα.trans hcv, ?_⟩
  rw [eF, FoamKom.homMk_compose (Y := A₁.kom N), FoamKom.homMk_compose (Y := B₁.kom N),
    ← Category.assoc, ef, hC.unique W'.drawing.generic hβ (hβ'.trans hcu)]
  simp only [Category.assoc]

/-- An equivalence over a disc inside is one over the disc of the column. -/
theorem IsCutEquiv.shrink (hlc : ColumnRule.IsLocalClosed (obj N) (loc N) (locS N) (rel N))
    (hC : HasComparisons N) (hL : HasLocalComparisons N) (hA : HasAdaptedDrawings)
    (hT : HasTangleAlgebra N) (hcol : T.IsColumn c r a b) (hX : T.IsSliceAt a X.link)
    (S : K.Section s W) (S' : K.Section t W') {c' : ℝ × ℝ} {r' : ℝ}
    (hcol' : T.IsColumn c' r' s t) (hin : Canon.roundDisc c' r' ⊆ Canon.openRoundDisc c r)
    {K' : T.ColumnCut c' r' s t W.drawing W'.drawing} {φ : obj N W ⟶ obj N W'}
    (h : IsCutEquiv N K' φ) : IsLocalEquiv S S' φ := by
  obtain ⟨-, ψ, hψ, e⟩ := (isLocalEquiv_ends hcol' S.isSliceAt S'.isSliceAt).2 h
  exact ⟨hlc.shrink S S' hcol hX hcol' hin K' h.1, ψ,
    locS_shrink_rev hC hL hA hT hcol hX S S' hcol' hin K' hψ, e⟩

/-- An equivalence of a missed column is local both ways in the column. -/
theorem IsCutEquiv.missed (hC : HasComparisons N) (hL : HasLocalComparisons N)
    (hA : HasAdaptedDrawings) (hR : HasMissedRigidity N)
    (hcol : T.IsColumn c r a b) (hX : T.IsSliceAt a X.link)
    (S : K.Section s W) (S' : K.Section t W') {c' : ℝ × ℝ} {r' : ℝ}
    (hcol' : T.IsColumn c' r' s t) (hgen : ∀ τ ∈ Icc s t, T.IsGenericOver τ univ)
    (K' : T.ColumnCut c' r' s t W.drawing W'.drawing)
    (hout : ∀ p ∈ T.carrier, p.2 ∈ Icc s t → Canon.shadowPoint p ∉ Canon.roundDisc c' r')
    {φ : obj N W ⟶ obj N W'} (h : IsCutEquiv N K' φ) : IsLocalEquiv S S' φ := by
  obtain ⟨G', hG', hdisc', hend', hcirc'⟩ := hasCarriers hcol' S.isSliceAt
    (K'.start hcol' S.isSliceAt) (K'.finish hcol' S'.isSliceAt) hcol'.lt.le hgen
  obtain ⟨G, hG, hdisc, hend, hcirc⟩ := hasCarriers hcol hX S S' hcol'.lt.le hgen
  have hc := hG.carries t (right_mem_Icc.2 hcol'.lt.le) _ S'.isSliceAt W'.drawing.generic
  have hc' := hG'.carries t (right_mem_Icc.2 hcol'.lt.le) _ S'.isSliceAt W'.drawing.generic
  obtain ⟨g, hg⟩ := hC.exists_comparison W'.drawing.generic ((drawn W).carry hc') (drawn W')
  obtain rfl : φ = g := loc_unique_missed hC hA hR hcol' S.isSliceAt S'.isSliceAt hout hgen h.1
    ((locS_ends hcol' S.isSliceAt S'.isSliceAt).1
      (locS_transport hC hL _ _ hc' hdisc' hend' hcirc' hg))
  obtain ⟨g', hg'⟩ := hC.exists_comparison W'.drawing.generic ((drawn W).carry hc) (drawn W')
  obtain rfl := comparison_eq_of_paths hC hcol'.lt.le hG hG' S'.isSliceAt W'.drawing.generic
    (drawn W) hg' hg
  exact isLocalEquiv_transport hC hL S S' hc hdisc hend hcirc hg'

/-- **Over a column without critical points values by equivalences of small columns are local both
ways.** -/
theorem exists_isLocalEquiv_of_isColumn (hC : HasComparisons N) (hL : HasLocalComparisons N)
    (hA : HasAdaptedDrawings) (hT : HasTangleAlgebra N) (hR : HasMissedRigidity N)
    (hfine : T.IsFine) (hcol : T.IsColumn c r a b) (hX : T.IsSliceAt a X.link)
    (hY : T.IsSliceAt b Y.link) (K : T.ColumnCut c r a b X.drawing Y.drawing) :
    ∃ δ > 0, ∀ φ, (equivTheory N).HasValueWithin T (T.IsSmallColumn δ 0) a X b Y φ →
      IsLocalEquiv (K.start hcol hX) (K.finish hcol hY) φ := by
  have hlaw := isLawfulData hC hL hA hasCarriers hR
  have hlc := isLocalClosed hC hL hA hT hasCarriers hR
  obtain ⟨δ, hδ, hinner⟩ := hcol.exists_small_inner hfine
  exact ⟨δ, hδ, fun φ hφ => K.discInduction (Θ := equivTheory N) (isLawful_equivTheory hC hL hlaw)
    hcol hX hY (fun S S' f => IsLocalEquiv S S' f)
    (fun _ _ _ _ _ hst htu h h' => h.comp hlc hC hA hT hcol hX hst htu h')
    (fun S S' _ hM _ hg => isLocalEquiv_redraw hlaw hlc S S' hM hg)
    (fun S S' hcol' hgen K' hout _ hg => hg.missed hC hL hA hR hcol hX S S' hcol' hgen K' hout)
    (fun S S' _ hel hin K' _ hg =>
      IsCutEquiv.shrink hlc hC hL hA hT hcol hX S S' hel.toIsColumn hin hg)
    (fun {c' r' s t} hP hr' has htb => hinner hP hr' has htb) hφ⟩

end FloerLinks.LocalMaps

end
