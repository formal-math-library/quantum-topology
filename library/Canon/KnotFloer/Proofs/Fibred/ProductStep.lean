/-
The germs pass back along a product sheet.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.Chains.Descent
import Canon.KnotFloer.Proofs.Fibred.ChildGerms
import Canon.KnotFloer.Proofs.Fibred.CutGermChildren
import Canon.KnotFloer.Proofs.Fibred.ProductSheet
import Canon.KnotFloer.Proofs.Fibred.SlabSlide
import Canon.KnotFloer.Proofs.Fibred.TubeFacts
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.TautNeg
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.StageInduction

/-!
# The germs along a product sheet

If the germ of the rounded cuts is onto in a piece less a sheet and the germ of `R₋` is onto in the
open sheet, the germ of `R₋` is onto in the piece: it is onto in itself with a tube of the sheet,
and that set meets the piece less the sheet in a set that is onto there, as the bottom of the slab
is.  So the property of having onto germs passes back along product sheets from their children.

## Main results

* `FarFloer.FibredDetection.isGroupoidOnto_sideGerm_of_tube`
* `FarFloer.FibredDetection.eventually_isGroupoidOnto_sideGerm`
* `FarFloer.FibredDetection.isGermOnto_of_isGroupoidEquiv_children`
* `FarFloer.FibredDetection.isGermOnto_of_productSheet`
-/

noncomputable section

open Set Filter Topology Function Canon Canon.Sutured Canon.Sutured.Piece
open scoped Manifold ContDiff unitInterval

namespace FarFloer.FibredDetection

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {P : Piece N} {φ : N → ℂ}

/-- A path in the union of two open sets from outside the second into it stays in the first until
it has reached both. -/
private theorem exists_joinedIn_inter {X : Type*} [TopologicalSpace X] {S U : Set X}
    (hS : IsOpen S) (hU : IsOpen U) {x b : X} (p : Path x b) (hp : ∀ t, p t ∈ S ∪ U) (hx : x ∉ U)
    (hb : b ∈ U) : ∃ y ∈ S ∩ U, JoinedIn S x y := by
  by_contra! hno
  set D : Set I := {t | ∀ r ≤ t, p r ∉ U}
  have hjoin : ∀ t, (∀ r ≤ t, p r ∈ S) → JoinedIn S x (p t) := fun t ht =>
    ⟨(p.subpath 0 t).cast p.source.symm rfl, fun w => ht _
      (by
        show (((Icc.convexComb 0 t w : I)) : ℝ) ≤ t
        simp only [Icc.coe_convexComb, Icc.coe_zero, mul_zero, zero_add]
        exact mul_le_of_le_one_left t.2.1 w.2.2)⟩
  have hclosed : IsClosed D := by
    refine isClosed_iff_clusterPt.2 fun t ht r hr => ?_
    have htc : t ∈ closure D := mem_closure_iff_clusterPt.2 ht
    rcases hr.eq_or_lt with rfl | hlt
    · have hsub : D ⊆ {r | p r ∉ U} := fun r (hr : ∀ r' ≤ r, p r' ∉ U) => hr r le_rfl
      exact closure_minimal hsub (hU.preimage p.continuous).isClosed_compl htc
    · obtain ⟨w, hw, hwD⟩ := mem_closure_iff.1 htc (Ioi r) isOpen_Ioi hlt
      exact hwD r (le_of_lt hw)
  have hopen : IsOpen D := by
    refine isOpen_iff_mem_nhds.2 fun t ht => ?_
    have hSt : ∀ r ≤ t, p r ∈ S := fun r hr => (hp r).resolve_right (ht r hr)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hS.preimage p.continuous) t (hSt t le_rfl)
    refine mem_of_superset (Metric.ball_mem_nhds t hr) fun v hv q hq hqU => ?_
    have hin : ∀ w ≤ q, p w ∈ S := fun w hw => by
      rcases le_total w t with h | h
      · exact hSt w h
      refine hball ?_
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hv ⊢
      have h1 : (w : ℝ) ≤ v := hw.trans hq
      rw [abs_of_nonneg (sub_nonneg.2 (show (t : ℝ) ≤ w from h))]
      linarith [le_abs_self ((v : ℝ) - t)]
    exact hno (p q) ⟨hin q le_rfl, hqU⟩ (hjoin q hin)
  have h0 : (0 : I) ∈ D := fun r hr => by
    rwa [le_antisymm hr r.2.1, p.source]
  exact (IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, h0⟩).superset (mem_univ 1) 1 le_rfl
    (by simpa using hb)

/-- **The step along a sheet.**  For small `η` and `a` the germ of `R₋` is onto in the open piece
if it is onto in the open sheet, the sheet is one in its tube, germ by germ, and the germ of the
rounded cuts is onto in the piece less the sheet. -/
theorem isGroupoidOnto_sideGerm_of_tube (hφ : P.IsSheet φ) :
    ∃ e > (0 : ℝ), ∀ η ∈ Ioc 0 e, ∀ a ∈ Ioc 0 e,
      (∀ δ₀ > (0 : ℝ), ∃ δ ∈ Ioc 0 δ₀, IsGroupoidOnto (cutGerm P φ δ) (cutInterior P φ)) →
      IsGroupoidOnto (openSheet P φ ∩ sideGerm P.height P.sign η) (openSheet P φ) →
      IsGroupoidOnto (openSheet P φ) (openTube P φ a) →
      IsGroupoidOnto (openSheet P φ ∩ sideGerm P.height P.sign η)
        (openTube P φ a ∩ sideGerm P.height P.sign η) →
      IsGroupoidOnto (openTube P φ a ∩ ({x | (φ x).im < 0} ∪ sideGerm P.height P.sign η))
        (openTube P φ a) →
      IsGroupoidOnto (sideGerm P.height P.sign η) {x | 0 < P.height x} := by
  obtain ⟨e, he, hslide⟩ := exists_slide_into_cutGerm hφ
  refine ⟨e, he, fun η hη a ha hcut hC hCT hTU hT1 => ?_⟩
  set U := sideGerm P.height P.sign η
  set T := openTube P φ a with hT
  set M := cutInterior P φ
  set W := slabBottom P φ η a
  have hre : Continuous fun x => (φ x).re :=
    Complex.continuous_re.comp hφ.contMDiff.continuous
  have him : Continuous fun x => (φ x).im :=
    Complex.continuous_im.comp hφ.contMDiff.continuous
  have hUo : IsOpen U := isOpen_sideGerm P.continuous_height P.continuous_sign η
  have hTo : IsOpen T := (isOpen_lt continuous_const P.continuous_height).inter
    ((isOpen_lt continuous_const hre).inter (isOpen_lt him.abs continuous_const))
  have hMo : IsOpen M := isOpen_cutInterior hφ
  have hCT' : openSheet P φ ⊆ T := hCT.subset
  -- the germ in itself with the tube
  have hY : IsGroupoidOnto U (U ∪ T) := by
    refine IsGroupoidOnto.union subset_union_left hUo hTo (by rw [inter_self]; exact .refl U) ?_
      fun x hx => ⟨x, hx.1, Path.refl x, fun _ => hx⟩
    have h := ((hC.trans hCT).of_between (B := T ∩ U) (fun x hx => ⟨hCT' hx.1, hx.2⟩)
      inter_subset_left hTU.joined)
    rwa [inter_comm] at h
  -- the bottom of the slab in the piece less the sheet
  have hW : IsGroupoidOnto W M := by
    obtain ⟨δ₀, hδ₀, hsub⟩ := exists_cutGerm_subset hφ hη.1 ha.1
    obtain ⟨δ, hδ, hδW⟩ := hcut δ₀ hδ₀
    refine hδW.of_between (hsub δ hδ) (slabBottom_subset_cutInterior η a) fun x hx => ?_
    obtain ⟨F, hF, h0, hW, h1⟩ :=
      hslide η hη a ha δ hδ.1 {x} isCompact_singleton (singleton_subset_iff.2 hx)
    exact ⟨_, h1 x rfl,
      { toFun := fun u : I => F (u, x)
        continuous_toFun := hF.comp_continuous (by fun_prop) fun u => ⟨u.2, rfl⟩
        source' := h0 x rfl
        target' := rfl }, fun u => hW u u.2 x rfl⟩
  -- the points below the sheet are joined to the bottom of the slab
  have hlow : IsOpen (T ∩ {x | (φ x).im < 0}) := hTo.inter (isOpen_lt him continuous_const)
  have hYM : IsGroupoidOnto ((U ∪ T) ∩ M) M := by
    refine hW.of_between (fun x hx => ⟨?_, hx.2⟩) inter_subset_right fun x hx => ?_
    · rcases hx.1 with h | h
      · exact Or.inr ⟨h.1, h.2.1, by rw [abs_of_pos h.2.2.1]; exact h.2.2.2⟩
      · exact Or.inl h
    by_cases hxU : x ∈ U
    · exact ⟨x, ⟨Or.inr hxU, hx.2⟩, Path.refl x, fun _ => hx⟩
    have hxT : x ∈ T := hx.1.resolve_left hxU
    rcases le_or_gt (φ x).im 0 with hle | hpos
    swap
    · exact ⟨x, ⟨Or.inl ⟨hxT.1, hxT.2.1, hpos, (le_abs_self _).trans_lt hxT.2.2⟩, hx.2⟩,
        Path.refl x, fun _ => hx⟩
    have hlt : (φ x).im < 0 := hle.lt_of_ne fun h =>
      hx.2.2 (hφ.eq_one_of_im_eq_zero hxT.1.le h hxT.2.1.le)
    obtain ⟨c, hc, γ, hγ⟩ := hCT.joined x hxT
    obtain ⟨b, hb, γ', hγ'⟩ := hC.joined c hc
    have hbU : b ∈ T ∩ ({y | (φ y).im < 0} ∪ U) := ⟨hCT' hb.1, Or.inr hb.2⟩
    obtain ⟨q, hq, -⟩ := hT1.onto ⟨hxT, Or.inl hlt⟩ hbU (γ.trans γ')
      (Path.trans_mem hγ fun t => hCT' (hγ' t))
    obtain ⟨y, ⟨hyS, hyU⟩, hxy⟩ := exists_joinedIn_inter hlow hUo q
      (fun t => (hq t).2.imp (fun h => ⟨(hq t).1, h⟩) id) hxU hb.2
    have hne : ∀ {z}, z ∈ T ∩ {w | (φ w).im < 0} → z ∈ M := fun {z} hz =>
      ⟨hz.1.1, fun h => (show (φ z).im < 0 from hz.2).ne (by simp [h])⟩
    exact ⟨y, ⟨Or.inr hyU, hne hyS⟩, hxy.somePath,
      fun t => ⟨Or.inr (hxy.somePath_mem t).1, hne (hxy.somePath_mem t)⟩⟩
  refine hY.trans ?_
  have hcover : {x | 0 < P.height x} = (U ∪ T) ∪ M := by
    ext x
    refine ⟨fun hx => ?_, ?_⟩
    · by_cases h : φ x = 1
      · exact Or.inl (Or.inr (hCT' ⟨hx, h⟩))
      · exact Or.inr ⟨hx, h⟩
    · rintro ((h | h) | h) <;> exact h.1
  rw [hcover]
  exact IsGroupoidOnto.union subset_union_left (hUo.union hTo) hMo
    (by rw [inter_self]; exact .refl _) hYM fun x hx => ⟨x, hx.1, Path.refl x, fun _ => hx⟩

/-- **The germ of `R₋` along a sheet.**  It is onto in the open piece for all small widths if it
is onto in the open sheet and those of the children of one width are equivalences into the open
children. -/
theorem eventually_isGroupoidOnto_sideGerm {ε : ℝ} (hs : P.IsSheet φ)
    (hε : P.IsAdmissibleWidth φ ε)
    (hC : ∀ᶠ η in 𝓝[>] (0 : ℝ),
      IsGroupoidOnto (openSheet P φ ∩ sideGerm P.height P.sign η) (openSheet P φ))
    (H : ∀ P', P.IsChildOfWidth φ ε P' → ∀ᶠ η in 𝓝[>] (0 : ℝ),
      IsGroupoidEquiv (sideGerm P'.height P'.sign η) {x | 0 < P'.height x}) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ),
      IsGroupoidOnto (sideGerm P.height P.sign η) {x | 0 < P.height x} := by
  obtain ⟨e, he, hstep⟩ := isGroupoidOnto_sideGerm_of_tube hs
  obtain ⟨e₁, he₁, htube⟩ := exists_isGroupoidEquiv_openSheet_openTube hs
  obtain ⟨e₂, he₂, hhalf⟩ := exists_isGroupoidEquiv_half_openTube hs
  set a := min e (min e₁ e₂)
  have ha : 0 < a := lt_min he (lt_min he₁ he₂)
  have ha₁ : a ≤ e₁ := (min_le_right _ _).trans (min_le_left _ _)
  have ha₂ : a ≤ e₂ := (min_le_right _ _).trans (min_le_right _ _)
  filter_upwards [hC, Ioc_mem_nhdsGT ha] with η hC hη
  obtain ⟨h1, h2⟩ := htube a ⟨ha, ha₁⟩
  exact hstep η ⟨hη.1, hη.2.trans (min_le_left _ _)⟩ a ⟨ha, min_le_left _ _⟩
    (fun δ₀ hδ₀ => by
      obtain ⟨δ, hδ, h⟩ := exists_isGroupoidEquiv_cutGerm hs hε H hδ₀
      exact ⟨δ, hδ, h.toIsGroupoidOnto⟩)
    hC h1.toIsGroupoidOnto (h2 η (hη.2.trans ha₁) _ (.inl rfl)).toIsGroupoidOnto
    (hhalf a ⟨ha, ha₂⟩ η (hη.2.trans ha₂) _ (.inl rfl)).1.toIsGroupoidOnto

/-- **A product sheet passes the property back.**  The germs of both parts of the edge are onto if
both germs of each child of one width are equivalences into the open child. -/
theorem isGermOnto_of_isGroupoidEquiv_children {ε : ℝ} (hp : IsProductSheet P φ)
    (hε : P.IsAdmissibleWidth φ ε)
    (H : ∀ P', P.IsChildOfWidth φ ε P' → ∀ᶠ η in 𝓝[>] (0 : ℝ),
      IsGroupoidEquiv (sideGerm P'.height P'.sign η) {x | 0 < P'.height x} ∧
        IsGroupoidEquiv (sideGerm P'.height (-P'.sign) η) {x | 0 < P'.height x}) :
    IsGermOnto P.height P.sign := by
  have hs : P.IsSheet φ := hp.2.elim (fun h => h.1) fun h => h.1
  have hC := eventually_isGroupoidOnto_openSheet hp
  have h₁ := eventually_isGroupoidOnto_sideGerm hs hε (hC.mono fun _ h => h.1) fun P' hP' =>
    (H P' hP').mono fun _ h => h.1
  have hopen : openSheet P.neg (starRingEnd ℂ ∘ φ) = openSheet P φ :=
    Set.ext fun x => and_congr Iff.rfl (by
      rw [comp_apply, ← map_one (starRingEnd ℂ), (starRingEnd ℂ).injective.eq_iff, map_one])
  have h₂ := eventually_isGroupoidOnto_sideGerm (P := P.neg) hs.neg (hε.neg hs)
    (by rw [hopen]; exact hC.mono fun _ h => h.2) fun P' hP' => by
      have hc := hP'.neg hs.neg
      rw [P.neg_neg, conj_conj_comp] at hc
      filter_upwards [H _ hc] with η hη
      have he : -P'.neg.sign = P'.sign := funext fun x => _root_.neg_neg (P'.sign x)
      rw [← he]
      exact hη.2
  exact h₁.and h₂

/-- **The step of a product sheet.**  In the three-sphere a taut piece with connected edge, a
suture and nothing to fill has its germs onto if the children of one width of a product sheet do:
these are taut with sutures, so their germs are equivalences. -/
theorem isGermOnto_of_productSheet {P : Piece SphereThree} {φ : SphereThree → ℂ} {ε : ℝ}
    (ht : P.IsTaut) (hE : IsConnected P.edge) (hs : P.sutures.Nonempty) (hf : P.filled = ∅)
    (hg : IsGoodSheet P φ) (hp : IsProductSheet P φ) (hε : P.IsAdmissibleWidth φ ε)
    (H : ∀ P', P.IsChildOfWidth φ ε P' → IsGermOnto P'.height P'.sign) :
    IsGermOnto P.height P.sign :=
  have hN := isOrientableManifold_of_manifoldOrientation (ManifoldOrientation.sphere 3)
  have hc := hg.isCutting ht hE hs
  isGermOnto_of_isGroupoidEquiv_children hp hε fun P' hP' =>
    eventually_isGroupoidEquiv_sideGerms hN (hc.2.2.2.1 P' ⟨ε, hP'⟩) (hc.2.2.2.2.1 P' ⟨ε, hP'⟩)
      (IsChild.filled_eq_empty ⟨ε, hP'⟩ hf) (H P' hP')

end FarFloer.FibredDetection
