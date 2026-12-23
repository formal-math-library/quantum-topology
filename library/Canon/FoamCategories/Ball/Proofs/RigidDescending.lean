/-
Rigidity of descending slices over a disc, from insertions, straightenings and crossingless slices.
-/
import Canon.FoamCategories.Ball.Proofs.LocalEquivs
import Canon.FoamCategories.Ball.Proofs.RigidSlices
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.RadialExists

/-!
# Rigidity of descending slices

A descending tangle over a disc is isotopic, by an isotopy that does nothing over the disc, to one
that over a larger disc still descends and has ends that do not interlace: its legs are twisted
in layers of height just outside.  Over the larger disc such a tangle straightens to one without
crossings.  A straightening carries rigidity by its local equivalence, the larger disc gives it to
the smaller by enlargement, and the isotopy carries it back by columns apart from the disc.

## Main definitions

* `FloerLinks.LocalMaps.HasUnlinkedEnds`: arcs whose ends do not interlace.
* `FloerLinks.LocalMaps.HasInsertions`, `HasStraightenings`, `HasNestedDrawings`: topology.
* `FloerLinks.LocalMaps.HasCrossinglessRigidity`: arcs without crossings are rigid.

## Main results

* `FloerLinks.LocalMaps.IsRigidSlice.of_larger`, `IsRigidSlice.of_localEquiv`: the two steps.
* `FloerLinks.LocalMaps.IsRigidSlice.of_isotopy_apart`: rigidity passes isotopies apart.
* `FloerLinks.LocalMaps.isRigidSlice_of_descendingArcs`: **descending slices are rigid.**
-/

noncomputable section

open CategoryTheory FoamCat Set Canon.LinkCobordism

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- The ends of the arcs, in their order on the rim, do not interlace. -/
def HasUnlinkedEnds {L : Canon.Link} {c : ℝ × ℝ} {r : ℝ} {m : ℕ}
    (A : L.DescendingArcs c r m) : Prop :=
  ∃ (k : ℕ) (e : Fin k → Canon.PictureEnd) (σ : Fin k ≃ Fin m × Bool), L.IsRimList c r e ∧
    (∀ i, e i = (L.curve (A.comp (σ i).1) (A.endParam (σ i)), (σ i).2)) ∧
    Canon.Link.DescendingArcs.IsUnlinked fun x => ((σ.symm x : ℕ) : ℝ)

/-- Descending arcs over a disc are reached, by a fine surface without critical points that is in
general position over the closed disc and crosses its rim transversally at no two points over one
at all times, from arcs that descend over both the disc and a larger one, with ends on the rim of
the larger that do not interlace. -/
def HasInsertions : Prop :=
  ∀ {X : Canon.DrawnDiagram} {c : ℝ × ℝ} {r : ℝ} {m : ℕ}, X.link.DescendingArcs c r m →
    ∃ (X' : Canon.DrawnDiagram) (T : Canon.LinkCobordism X'.link X.link) (r₁ : ℝ)
      (A' : X'.link.DescendingArcs c r₁ m),
      r < r₁ ∧ T.IsFine ∧ (∀ p ∈ T.carrier, ¬ T.IsCriticalPoint p) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, T.IsGenericOver τ (Canon.roundDisc c r)) ∧
      (∀ p ∈ T.carrier, p.2 ∈ Icc (0 : ℝ) 1 → (p.1 0 - c.1) ^ 2 + (p.1 1 - c.2) ^ 2 = r ^ 2 →
        ∀ v ∈ Canon.tangentSpan T.carrier p, v.2 = 0 →
          (p.1 0 - c.1) * v.1 0 + (p.1 1 - c.2) * v.1 1 = 0 → v = 0) ∧
      (∀ p ∈ T.carrier, ∀ q ∈ T.carrier, p.2 ∈ Icc (0 : ℝ) 1 →
        (p.1 0 - c.1) ^ 2 + (p.1 1 - c.2) ^ 2 = r ^ 2 → p.2 = q.2 →
          Canon.shadowPoint p = Canon.shadowPoint q → p = q) ∧
      Nonempty (X'.link.DescendingArcs c r m) ∧ HasUnlinkedEnds A'

/-- Descending arcs whose ends do not interlace are the last slice of a column of their disc
without critical points whose first slice has arcs without double points there. -/
def HasStraightenings : Prop :=
  ∀ {X : Canon.DrawnDiagram} {c : ℝ × ℝ} {r : ℝ} {m : ℕ} (A : X.link.DescendingArcs c r m),
    HasUnlinkedEnds A →
    ∃ (X₀ : Canon.DrawnDiagram) (T : Canon.LinkCobordism X₀.link X.link)
      (A₀ : X₀.link.DescendingArcs c r m),
      T.IsFine ∧ (∀ p ∈ T.carrier, ¬ T.IsCriticalPoint p) ∧ T.IsColumn c r 0 1 ∧
      ∀ j j', ∀ s ∈ Icc (A₀.lo j) (A₀.hi j), ∀ u ∈ Icc (A₀.lo j') (A₀.hi j'),
        X₀.link.shadow (A₀.comp j) s = X₀.link.shadow (A₀.comp j') u → j = j' ∧ s = u

/-- Arcs without double points over a disc make the slice rigid there. -/
def HasCrossinglessRigidity (N : ℕ) : Prop :=
  ∀ {X : Canon.DrawnDiagram} {c : ℝ × ℝ} {r : ℝ} {m : ℕ} (A : X.link.DescendingArcs c r m),
    (∀ j j', ∀ s ∈ Icc (A.lo j) (A.hi j), ∀ u ∈ Icc (A.lo j') (A.hi j'),
      X.link.shadow (A.comp j) s = X.link.shadow (A.comp j') u → j = j' ∧ s = u) →
    IsRigidSlice N X c r

/-- A slice with arcs over two concentric discs has one drawing adapted to both. -/
def HasNestedDrawings : Prop :=
  ∀ {X : Canon.DrawnDiagram} {c : ℝ × ℝ} {r r₁ : ℝ} {m : ℕ}, r < r₁ →
    X.link.DescendingArcs c r m → X.link.DescendingArcs c r₁ m →
    ∃ (A : Drawn X.link) (o o₁ : ℝ × ℝ) (ρ ρ₁ : ℝ) (n n₁ : ℕ),
      IsSelfAdapted c r A o ρ n ∧ IsSelfAdapted c r₁ A o₁ ρ₁ n₁ ∧
      Canon.roundDisc o ρ ⊆ Canon.roundDisc o₁ ρ₁ ∧ n₁ ≤ n

variable {N : ℕ} {L₀ L₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r r₁ a b : ℝ}
  {X Y W W' : Canon.DrawnDiagram}

/-- **Rigidity passes to a smaller disc.** -/
theorem IsRigidSlice.of_larger (hC : HasComparisons N) (hP : HasSelfTransport N)
    (hT : HasTangleAlgebra N)
    (hcr : Adapted.CrossesRim (Knot.Link.ofPeriodOne W.link (Equiv.refl _)) c r)
    {A : Drawn W.link} {o o₁ : ℝ × ℝ} {ρ ρ₁ : ℝ} {n n₁ : ℕ}
        (hA : IsSelfAdapted c r A o ρ n) (hA₁ : IsSelfAdapted c r₁ A o₁ ρ₁ n₁)
    (hsub : Canon.roundDisc o ρ ⊆ Canon.roundDisc o₁ ρ₁) (hn : n₁ ≤ n)
    (h : IsRigidSlice N W c r₁) : IsRigidSlice N W c r :=
  IsRigidSlice.of_isRigidAt hC hP hcr hA fun p f g hf hg hfp hgp =>
    h A o₁ ρ₁ n₁ hA₁ p f g (hT.enlarge hsub hn hA₁.agree hf) (hT.enlarge hsub hn hA₁.agree hg)
      hfp hgp

/-- A tangle map of a degree written in another way. -/
theorem exists_isTangleMap_of_eq {D D' : GlFoam.DrawnDiagram} {U : Set (ℝ × ℝ)} {n : ℕ}
    {d d' : ℤ} (e : d = d') {f : GradedChainMap N D D' d} (hf : TangleMaps.IsTangleMap U n f) :
    ∃ g : GradedChainMap N D D' d', TangleMaps.IsTangleMap U n g ∧ FoamKom.IsHomotopic g f := by
  subst e
  exact ⟨f, hf, .refl f⟩

/-- **A local equivalence over the disc carries rigidity.** -/
theorem IsRigidSlice.of_localEquiv (hC : HasComparisons N) (hP : HasSelfTransport N)
    (hT : HasTangleAlgebra N) (hA : HasAdaptedDrawings) (hcol : T.IsColumn c r a b)
    (hX : T.IsSliceAt a X.link) (hY : T.IsSliceAt b Y.link)
    {K : T.ColumnCut c r a b X.drawing Y.drawing} {φ : obj N X ⟶ obj N Y}
    (hφ : IsLocalEquiv (K.start hcol hX) (K.finish hcol hY) φ) (h : IsRigidSlice N X c r) :
    IsRigidSlice N Y c r := by
  obtain ⟨A, B, o, ρ, n, hAB⟩ := hA.exists_pair hcol hX hY K
  have hAA : IsSelfAdapted c r A o ρ n := ⟨hAB.radius_pos, hAB.agree.trans hAB.agree.symm,
    hAB.rim, hAB.rim, hAB.chart_disc, hAB.chart_disc, fun i => i.elim, fun i => i.elim⟩
  have hBB : IsSelfAdapted c r B o ρ n := ⟨hAB.radius_pos, hAB.agree.symm.trans hAB.agree,
    hAB.rim', hAB.rim', hAB.chart_disc', hAB.chart_disc', fun i => i.elim, fun i => i.elim⟩
  obtain ⟨hloc, ψ, hψ, hφψ, hψφ⟩ := hφ
  obtain ⟨f, α, β, hf, ⟨p, -, -, hp⟩, hα, hβ, ef⟩ := hloc A B o ρ n hAB
  obtain ⟨g, β', α', hg, ⟨q, -, -, hq⟩, hβ', hα', eg⟩ := hψ B A o ρ n (SectionsAdapted.symm hAB)
  obtain rfl := hC.unique X.drawing.generic hα hα'
  obtain rfl := hC.unique Y.drawing.generic hβ hβ'
  obtain ⟨f₀, hf₀, hfh⟩ := exists_isTangleMap_of_eq (mul_zero _) hf
  obtain ⟨g₀, hg₀, hgh⟩ := exists_isTangleMap_of_eq (mul_zero _) hg
  -- the two maps are inverse in the drawings
  have hα₀ : IsIso α := by
    rw [hC.unique X.drawing.generic hα
      (isComparison_comparisonIso hC X.drawing.generic (drawn X) A)]
    infer_instance
  have hβ₀ : IsIso β := by
    rw [hC.unique Y.drawing.generic hβ
      (isComparison_comparisonIso hC Y.drawing.generic (drawn Y) B)]
    infer_instance
  have e₁ : FoamKom.homMk (X := A.kom N) (Y := B.kom N) f₀ ≫ FoamKom.homMk g₀ = 𝟙 _ := by
    rw [(FoamKom.homMk_eq_iff (X := A.kom N) (Y := B.kom N)).2 hfh,
      (FoamKom.homMk_eq_iff (X := B.kom N) (Y := A.kom N)).2 hgh, ← cancel_epi α, ← Category.assoc,
      ← ef, Category.assoc, ← eg, reassoc_of% hφψ, Category.comp_id]
  have e₂ : FoamKom.homMk (X := B.kom N) (Y := A.kom N) g₀ ≫ FoamKom.homMk f₀ = 𝟙 _ := by
    rw [(FoamKom.homMk_eq_iff (X := A.kom N) (Y := B.kom N)).2 hfh,
      (FoamKom.homMk_eq_iff (X := B.kom N) (Y := A.kom N)).2 hgh, ← cancel_epi β, ← Category.assoc,
      ← eg, Category.assoc, ← ef, reassoc_of% hψφ, Category.comp_id]
  refine IsRigidSlice.of_isRigidAt hC hP
    (Adapted.crossesRim_slice hcol (right_mem_Icc.2 hcol.lt.le) hY) hBB ?_
  refine TangleMaps.Carries.isRigidAt B.uncoloured B.uncoloured A.uncoloured ?_ (h A o ρ n hAA)
  refine ⟨p, q, f₀, g₀, SplitEpi.epi ⟨FoamKom.homMk g₀, e₂⟩, SplitMono.mono ⟨FoamKom.homMk f₀, e₂⟩,
    TangleMaps.IsRootBalanced.of_isHomotopic_of_eq hfh (hp rfl),
    TangleMaps.IsRootBalanced.of_isHomotopic_of_eq hgh (hq rfl), fun k hk => ?_⟩
  obtain ⟨k', hk', hkh⟩ := exists_isTangleMap_of_eq
    (show (0 : ℤ) + (1 - (N : ℤ)) * 0 + 0 = (1 - (N : ℤ)) * 0 by ring)
    (hT.compose hAB.rim' (hT.compose hAB.rim' hf₀ hk) hg₀)
  exact ⟨k', hk', hkh⟩

/-- Small columns of a surface in general position over a closed disc are apart from it. -/
theorem exists_small_apart (hT : T.IsFine) (hr : 0 < r)
    (hgen : ∀ τ ∈ Icc (0 : ℝ) 1, T.IsGenericOver τ (Canon.roundDisc c r)) :
    ∃ δ > 0, ∃ R, ∀ {x : ℝ × ℝ} {r' s t : ℝ}, T.IsSmallColumn δ R x r' s t → 0 < r' →
      Icc s t ⊆ Icc 0 1 → Disjoint (Canon.roundDisc c r) (Canon.roundDisc x r') := by
  let S := {τ ∈ Icc (0 : ℝ) 1 | ¬ T.IsGenericOver τ univ}
  have hplace : ∀ τ : S, ∃ x, T.IsGenericOver τ {x}ᶜ ∧ ¬ T.IsGenericOver τ {x} := fun τ =>
    let ⟨_, x, hx, hx', _⟩ := hT.exists_eventPlace τ.2.1 τ.2.2
    ⟨x, hx, hx'⟩
  choose x hx hx' using hplace
  have : Finite S := hT.finite.to_subtype
  have hsub : range x ⊆ (Canon.roundDisc c r)ᶜ := by
    rintro _ ⟨τ, rfl⟩ hin
    exact hx' τ ((hgen τ τ.2.1).mono (singleton_subset_iff.2 hin))
  obtain ⟨δ, hδ, hthick⟩ := (finite_range x).isCompact.exists_cthickening_subset_open
    (isClosed_le (((continuous_fst.sub continuous_const).pow 2).add
      ((continuous_snd.sub continuous_const).pow 2)) continuous_const).isOpen_compl hsub
  have hdist : ∀ {p z : ℝ × ℝ} {ρ : ℝ}, 0 < ρ → p ∈ Canon.roundDisc z ρ → dist p z ≤ ρ :=
    fun {p z ρ} hρ hp => by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_le (abs_le_of_sq_le_sq (le_trans (le_add_of_nonneg_right (sq_nonneg _)) hp) hρ.le)
        (abs_le_of_sq_le_sq (le_trans (le_add_of_nonneg_left (sq_nonneg _)) hp) hρ.le)
  refine ⟨δ, hδ, ‖c‖ + r + δ, fun {z r' s t} hsmall hr' hI =>
    Set.disjoint_left.2 fun p hp hp' => ?_⟩
  obtain ⟨hlt, -, ⟨τ, hτ, hbad⟩ | ⟨hfar, -⟩⟩ := hsmall
  · let σ : S := ⟨τ, hI (Ioo_subset_Icc_self hτ), fun hg => hbad (hg.mono (subset_univ _))⟩
    have hz : z = x σ := by
      by_contra hne
      exact hbad ((hx σ).mono (singleton_subset_iff.2 hne))
    exact hthick (Metric.mem_cthickening_of_dist_le p z δ _ ⟨σ, hz.symm⟩
      ((hdist hr' hp').trans hlt.le)) hp
  · have h₁ := dist_triangle z p c
    rw [dist_comm z p, dist_eq_norm z c] at h₁
    linarith [norm_le_norm_add_norm_sub' z c, hdist hr hp, hdist hr' hp']

/-- **Rigidity passes an isotopy apart from the disc.** -/
theorem IsRigidSlice.of_isotopy_apart (hC : HasComparisons N) (hP : HasSelfTransport N)
    (hI : TangleMaps.HasInterchange N) (hR : HasRenumberEquivs N) (hD : HasApartDrawings)
    (hL : HasLocalComparisons N) (hlaw : ColumnRule.IsLawfulData (obj N) (loc N) (rel N))
    (hM : HasMoveEquivs N) {S : Canon.LinkCobordism X.link Y.link} (hfine : S.IsFine)
    (hreg : ∀ p ∈ S.carrier, ¬ S.IsCriticalPoint p) (hr : 0 < r)
    (hgen : ∀ τ ∈ Icc (0 : ℝ) 1, S.IsGenericOver τ (Canon.roundDisc c r))
    (htrans : ∀ p ∈ S.carrier, p.2 ∈ Icc (0 : ℝ) 1 →
      (p.1 0 - c.1) ^ 2 + (p.1 1 - c.2) ^ 2 = r ^ 2 →
      ∀ v ∈ Canon.tangentSpan S.carrier p, v.2 = 0 →
        (p.1 0 - c.1) * v.1 0 + (p.1 1 - c.2) * v.1 1 = 0 → v = 0)
    (hinj : ∀ p ∈ S.carrier, ∀ q ∈ S.carrier, p.2 ∈ Icc (0 : ℝ) 1 →
      (p.1 0 - c.1) ^ 2 + (p.1 1 - c.2) ^ 2 = r ^ 2 → p.2 = q.2 →
        Canon.shadowPoint p = Canon.shadowPoint q → p = q)
    (h : IsRigidSlice N X c r) : IsRigidSlice N Y c r := by
  obtain ⟨δ, hδ, R, hapart⟩ := exists_small_apart hfine hr hgen
  obtain ⟨φ, hφ⟩ := hasSmallValues_equivTheory hC hL hlaw hM hfine hreg δ R hδ 0 1 X Y zero_le_one
    (fun _ => le_rfl) S.slice_zero S.slice_one
  suffices key : ∀ {l m : ℝ} {V W : Canon.DrawnDiagram}
      {φ : (equivTheory N).obj V ⟶ (equivTheory N).obj W},
      (equivTheory N).HasValueWithin S (S.IsSmallColumn δ R) l V m W φ → IsRigidSlice N V c r →
        IsRigidSlice N W c r from key hφ h
  intro l m V W φ hv hV
  induction hv with
  | refl _ => exact hV
  | @step t u _ V' W' _ init x r' d column hP' hs K g hg ih =>
    have := hg.isIso
    have hsub := column.subset
    exact IsRigidSlice.of_apart hC hP hI hR hD column.toIsColumn init.isSliceAt_right hs hr
      (hapart hP' column.radius_pos hsub) (fun τ hτ => hgen τ (hsub hτ))
      (fun p hp hpt => htrans p hp (hsub hpt)) (fun p hp q hq hpt => hinj p hp q hq (hsub hpt))
      K hg.1 (ih hV)
  | @redraw t _ V' W' _ init M hM hs g hg ih =>
    intro A o ρ n hA
    obtain ⟨M', hM'⟩ := exists_redrawing hs init.isSliceAt_right
    exact ih hV (A.congr hM'.exists_reparam V'.drawing.generic) o ρ n
      ⟨hA.radius_pos, hA.agree, hA.rim, hA.rim', hA.chart_disc, hA.chart_disc', fun i => i.elim,
        fun i => i.elim⟩

/-- **A slice is rigid over a disc in which it is descending arcs.** -/
theorem isRigidSlice_of_descendingArcs (hC : HasComparisons N) (hL : HasLocalComparisons N)
    (hA : HasAdaptedDrawings) (hT : HasTangleAlgebra N) (hR : HasMissedRigidity N)
    (hP : HasSelfTransport N) (hI : TangleMaps.HasInterchange N) (hN : HasRenumberEquivs N)
    (hD : HasApartDrawings) (hM : HasMoveEquivs N) (hins : HasInsertions) (hS : HasStraightenings)
    (hX : HasNestedDrawings) (hcl : HasCrossinglessRigidity N) {m : ℕ}
    (arcs : W.link.DescendingArcs c r m) : IsRigidSlice N W c r := by
  obtain ⟨W₁, S, r₁, A₁, hlt, hfine, hreg, hgen, htrans, hinj, ⟨B₁⟩, hlink⟩ := hins arcs
  obtain ⟨W₀, S₀, A₀, hfine₀, hreg₀, hcol, hplain⟩ := hS A₁ hlink
  have hlaw := isLawfulData hC hL hA hasCarriers hR
  refine IsRigidSlice.of_isotopy_apart hC hP hI hN hD hL hlaw hM hfine hreg arcs.radius_pos hgen
    htrans hinj ?_
  obtain ⟨A, o, o₁, ρ, ρ₁, n, n₁, hAr, hAr₁, hsub, hn⟩ := hX hlt B₁ A₁
  refine IsRigidSlice.of_larger hC hP hT (Adapted.crossesRim_of_rim arcs.radius_pos htrans hinj
    (left_mem_Icc.2 zero_le_one) S.slice_zero) hAr hAr₁ hsub hn ?_
  obtain ⟨K⟩ := hcol.exists_columnCut S₀.slice_zero S₀.slice_one W₀.drawing W₁.drawing
  obtain ⟨δ, hδ, hloc⟩ := exists_isLocalEquiv_of_isColumn hC hL hA hT hR hfine₀ hcol S₀.slice_zero
    S₀.slice_one K
  obtain ⟨φ, hφ⟩ := hasSmallValues_equivTheory hC hL hlaw hM hfine₀ hreg₀ δ 0 hδ 0 1 W₀ W₁
    zero_le_one (fun _ => le_rfl) S₀.slice_zero S₀.slice_one
  exact IsRigidSlice.of_localEquiv hC hP hT hA hcol S₀.slice_zero S₀.slice_one (hloc φ hφ)
    (hcl A₀ hplain)

end FloerLinks.LocalMaps

end
