/-
Divisions of stems.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Agreement.Resize
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Subdivide.Insert
import Canon.Lemmas.DefectTQFT.FRS.Net.FiniteStraight
import Canon.Lemmas.DefectTQFT.FRS.Net.Stem

/-!
# Divisions of stems

In a disc around a vertex which holds no other point of the division the inside of a smaller disc
is replaced by a stem.  The division extends to the stem by points in the open disc, none of them
in a still smaller one.

## Main results

* `DefectTQFT.FRS.IsDivision.exists_stem`: the division of the stem.
* `DefectTQFT.FRS.IsDivision.exists_reach_star`: outside such a disc each point of the net is
  joined to the division.
-/

open Set Filter Metric Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace DefectTQFT.FRS.IsDivision

open Net

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [T2Space X] [IsManifold (𝓡∂ 2) ∞ X] [CompactSpace X]
  {M G V E : Set X} (hdiv : IsDivision M G V E) (hG : IsNet G) {W : Disc X}
  (hone : (V ∪ E) ∩ W.carrier ⊆ {W.centrePt}) (hc : W.centrePt ∈ V)
include hdiv hG hone hc

/-- **The division of a stem** in a disc around a vertex off the boundary. -/
theorem exists_stem (hoff : W.radius < W.centre 0) {r r₁ u : ℝ} (hr₁ : 0 < r₁) (h1r : r₁ < r)
    (hrR : r < W.radius) (hcut : CutsCleanly ∅ G (W.shrink r (hr₁.trans h1r) hrR.le))
    (hu : W.coord.symm (polar W.centre r u) ∉ G) :
    ∃ V₁ E₁, IsDivision M ((W.shrink r (hr₁.trans h1r) hrR.le).stem u G) V₁ E₁ ∧
      (∀ q ∉ W.openPart, (q ∈ V₁ ↔ q ∈ V) ∧ (q ∈ E₁ ↔ q ∈ E)) ∧
      (V₁ ∪ E₁) ∩ (W.shrink r₁ hr₁ (h1r.trans hrR).le).carrier ⊆ {W.centrePt} ∧
      W.centrePt ∈ V₁ := by
  classical
  set U := W.shrink r (hr₁.trans h1r) hrR.le with hU
  set U₁ := W.shrink r₁ hr₁ (h1r.trans hrR).le with hU₁
  have hUoff : U.radius < U.centre 0 := hrR.trans hoff
  set G₁ := U.stem u G with hG₁
  have hnet : IsNet G₁ := isNet_stem hG hUoff hcut hu
  obtain ⟨F, hF, hFG, hFs, -, -⟩ := hnet.exists_finite_straight
  set j := W.coord.symm (polar W.centre r u) with hj
  obtain ⟨hjs, hjr⟩ := Disc.polar_mem_spoke_inter_rim (U := U) (u := u) hUoff
  have hUW : U.carrier ⊆ W.openPart := fun x hx =>
    ⟨hx.1, mem_ball.2 ((mem_closedBall.1 hx.2).trans_lt hrR)⟩
  have hUc : U.centrePt = W.centrePt := rfl
  have hcU : W.centrePt ∈ U.openPart := hUc ▸ U.centrePt_mem_openPart
  have hsep : ∀ q ∈ V ∪ E, q ≠ W.centrePt → q ∉ W.carrier := fun q hq hne h => hne (hone ⟨hq, h⟩)
  set N := F ∩ U.rim ∪ G ∩ U.rim ∪ {j} with hN
  have hNr : N ⊆ U.rim := union_subset (union_subset inter_subset_right inter_subset_right)
    (singleton_subset_iff.2 hjr)
  have hNfin : N.Finite :=
    ((hF.subset inter_subset_left).union hcut.finite).union (finite_singleton j)
  have hVG₁ : ∀ q ∈ V ∪ E, q ∈ G₁ := fun q hq => by
    rcases eq_or_ne q W.centrePt with rfl | hne
    · exact Or.inr (hUc ▸ Disc.centrePt_mem_spoke)
    · exact Or.inl (Or.inl ⟨hq.elim (fun h => hdiv.subset h) fun h => hdiv.subset' h,
        fun h => hsep q hq hne (W.openPart_subset_carrier (hUW (U.openPart_subset_carrier h)))⟩)
  have hEout : ∀ e ∈ E, e ∉ W.carrier := fun e he => hsep e (Or.inr he) fun h =>
    disjoint_left.1 hdiv.disjoint hc (h ▸ he)
  have hrimW : ∀ {y}, y ∈ U.rim → y ∈ W.openPart ∧ y ∉ U₁.carrier := fun {y} hy =>
    ⟨hUW (U.rim_subset_carrier hy), fun h => by
      have h1 : dist (W.coord y) W.centre ≤ r₁ := mem_closedBall.1 h.2
      have h2 : dist (W.coord y) W.centre = r := mem_sphere.1 hy.2
      linarith⟩
  set V₁ := V ∪ N with hV₁
  set L := G₁ \ V₁ with hL
  -- outside the smaller disc the stem is the net
  have hout : ∀ {y}, y ∉ U.carrier → (y ∈ L ↔ y ∈ G \ V) := fun {y} hy =>
    ⟨fun h => ⟨((Disc.stem_sdiff hUoff).le ⟨h.1, hy⟩).1, fun h' => h.2 (Or.inl h')⟩,
      fun h => ⟨Or.inl (Or.inl ⟨h.1, fun h' => hy (U.openPart_subset_carrier h')⟩),
        fun h' => h'.elim h.2 fun h' => hy (U.rim_subset_carrier (hNr h'))⟩⟩
  have hstraight : ∀ x ∈ L, ∃ (E' : Disc X) (t : ℝ),
      E'.centrePt = x ∧ IsStar G₁ E' ![fun _ => t, fun _ => t + π] := fun x hx => by
    by_cases hxo : x ∈ U.openPart
    · have hd : dist (U.coord x) U.centre < U.radius := mem_ball.1 hxo.2
      set r' := (dist (U.coord x) U.centre + U.radius) / 2 with hr'
      have hr'0 : 0 < r' := by
        linarith [dist_nonneg (x := U.coord x) (y := U.centre), U.radius_pos]
      have hlt : r' < U.radius := by linarith
      refine (Disc.isStar_stem (u := u) (G := G) hUoff hr'0 hlt).exists_straight
        hnet.boundary_subset ⟨hx.1, hxo.1, mem_ball.2 (show dist (U.coord x) U.centre < r' by
          linarith)⟩ fun he => hx.2 (Or.inl ?_)
      have : x = U.centrePt := by
        rw [← U.coord.left_inv (by rw [U.coord_source]; exact hxo.1 : x ∈ U.coord.source)]
        exact congrArg U.coord.symm he
      exact this ▸ hUc ▸ hc
    by_cases hxr : x ∈ U.rim
    · exact hFs x ⟨hx.1, fun h => hx.2 (Or.inr (Or.inl (Or.inl ⟨h, hxr⟩)))⟩
    have hxc : x ∉ U.carrier := fun h => (U.openPart_union_rim.symm ▸ h).elim hxo hxr
    obtain ⟨E', t, rfl, hE'⟩ := hdiv.straight x ((hout hxc).1 hx)
    obtain ⟨r', hr', hle, hsub⟩ :=
      E'.exists_shrink_subset (U.isClosed_carrier.isOpen_compl.mem_nhds hxc)
    have h' := hE'.shrink hr' hle
    refine ⟨E'.shrink r' hr' hle, t, rfl, h'.pos, h'.continuous, h'.smooth, h'.separated, ?_⟩
    rw [show G₁ ∩ (E'.shrink r' hr' hle).carrier = G ∩ (E'.shrink r' hr' hle).carrier from
      Set.ext fun y => and_congr_left fun hy =>
        ⟨fun h => ((Disc.stem_sdiff hUoff).le ⟨h, hsub r' hr' hle le_rfl hy⟩).1,
          fun h => Or.inl (Or.inl ⟨h, fun h'' =>
            hsub r' hr' hle le_rfl hy (U.openPart_subset_carrier h'')⟩)⟩]
    exact h'.image_eq
  have hmeet : ∀ x ∈ G₁, (connectedComponentIn G₁ x ∩ V₁).Nonempty := fun x hx => by
    have hT : ∀ y ∈ U.rim ∪ U.spoke u, W.centrePt ∈ connectedComponentIn G₁ y := fun y hy =>
      (Disc.isPreconnected_rim_union_spoke hUoff).subset_connectedComponentIn hy
        (union_subset (fun z hz => Or.inl (Or.inr hz)) fun z hz => Or.inr hz)
        (Or.inr (hUc ▸ Disc.centrePt_mem_spoke))
    rcases hx with (⟨hxG, hxo⟩ | hxr) | hxs
    · set A := connectedComponentIn G x with hA
      obtain ⟨v, hvA, hvV⟩ := hdiv.component_inter_vertices hG hxG
      have hAG : A ⊆ G := connectedComponentIn_subset _ _
      by_cases hAU : (A ∩ U.openPart).Nonempty
      · obtain ⟨z, hz⟩ := hAU
        have hAc : IsCompact A := by
          rw [hA, connectedComponentIn_eq_image hxG]
          exact (hG.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _
            isClosed_connectedComponent).isCompact
        obtain ⟨p, hp, hpU⟩ := Net.exists_mem_connectedComponentIn_sdiff hAc
          isPreconnected_connectedComponentIn U.isOpen_openPart U.isClosed_carrier
          U.openPart_subset_carrier ⟨mem_connectedComponentIn hxG, hxo⟩ hz
        have hpr : p ∈ U.rim := (U.openPart_union_rim.symm ▸ hpU).resolve_left
          (connectedComponentIn_subset _ _ hp).2
        have hxp : p ∈ connectedComponentIn G₁ x := connectedComponentIn_mono _
          (fun w hw => show w ∈ G₁ from Or.inl (Or.inl ⟨hAG hw.1, hw.2⟩)) hp
        exact ⟨W.centrePt, connectedComponentIn_eq hxp ▸ hT p (Or.inl hpr), Or.inl hc⟩
      · refine ⟨v, isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn hxG) (fun w hw => Or.inl (Or.inl ⟨hAG hw, fun h => ?_⟩)) hvA,
          Or.inl hvV⟩
        exact hAU ⟨w, hw, h⟩
    · exact ⟨W.centrePt, hT x (Or.inl hxr), Or.inl hc⟩
    · exact ⟨W.centrePt, hT x (Or.inr hxs), Or.inl hc⟩
  -- the part of an edge stays outside
  have hside : ∀ x ∈ L, x ∉ U.carrier → connectedComponentIn L x ⊆ U.carrierᶜ := fun x hx hxc => by
    intro y hy hyU
    obtain ⟨z, hz, hz1, hz2⟩ := isPreconnected_connectedComponentIn (U.openPart ∪ Gᶜ) U.carrierᶜ
      (U.isOpen_openPart.union hG.isClosed.isOpen_compl) U.isClosed_carrier.isOpen_compl
      (fun w hw => by
        have hwL := connectedComponentIn_subset _ _ hw
        by_cases hwc : w ∈ U.carrier
        · rcases U.openPart_union_rim.symm ▸ hwc with h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr fun hwG => hwL.2 (Or.inr (Or.inl (Or.inr ⟨hwG, h⟩))))
        · exact Or.inr hwc)
      ⟨y, hy, by
        rcases U.openPart_union_rim.symm ▸ hyU with h | h
        · exact Or.inl h
        · exact Or.inr fun hyG => (connectedComponentIn_subset _ _ hy).2
            (Or.inr (Or.inl (Or.inr ⟨hyG, h⟩)))⟩
      ⟨x, mem_connectedComponentIn hx, hxc⟩
    exact hz1.elim (fun h => hz2 (U.openPart_subset_carrier h))
      fun h => h ((hout hz2).1 (connectedComponentIn_subset _ _ hz)).1
  have hsame : ∀ x ∈ L, x ∉ U.carrier → connectedComponentIn L x ⊆ G \ V := fun x hx hxc y hy =>
    (hout (hside x hx hxc hy)).1 (connectedComponentIn_subset _ _ hy)
  have hedge : ∀ x ∈ L, (E ∩ connectedComponentIn L x).Subsingleton := fun x hx a ha b hb => by
    have hac : a ∉ U.carrier := fun h => hEout a ha.1 (W.openPart_subset_carrier (hUW h))
    have haL := connectedComponentIn_subset _ _ ha.2
    have haV := (hout hac).1 haL
    obtain ⟨e₀, he₀⟩ := hdiv.exists_edge hG haV (hdiv.edge_interior a ha.1)
    have hb' : b ∈ connectedComponentIn (G \ V) a :=
      isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn haL) (hsame a haL hac) (connectedComponentIn_eq ha.2 ▸ hb.2)
    exact (mem_singleton_iff.1 (he₀ ▸ ⟨ha.1, mem_connectedComponentIn haV⟩ :
        a ∈ ({e₀} : Set X))).trans
      (mem_singleton_iff.1 (he₀ ▸ ⟨hb.1, hb'⟩ : b ∈ ({e₀} : Set X))).symm
  have hmiss : ∀ x ∈ L, x ∈ (𝓡∂ 2).interior X → connectedComponentIn L x ∩ E = ∅ →
      (connectedComponentIn L x \ (W.openPartᶜ ∪ U₁.carrier)).Nonempty := fun x hx hxi h0 => by
    -- a part without an old edge comes into the ring
    set C := connectedComponentIn L x with hC
    by_cases hCU : (C ∩ U.carrier).Nonempty
    · obtain ⟨y, hy, hyU⟩ := hCU
      have hyL := connectedComponentIn_subset _ _ hy
      rcases U.openPart_union_rim.symm ▸ hyU with hyo | hyr
      · obtain ⟨-, s, hs, he⟩ :=
          (Disc.mem_spoke_iff hUoff).1 (Disc.stem_inter_openPart.le ⟨hyL.1, hyo⟩).1
        have hsr : s < r := by
          have := mem_ball.1 hyo.2
          rwa [he, dist_polar, abs_of_nonneg hs.1] at this
        have hs0 : 0 < s := hs.1.lt_of_ne fun h => hyL.2 (Or.inl ?_)
        · set f : ℝ → X := fun σ => U.coord.symm (polar U.centre σ u) with hf
          have hfd : ∀ σ ∈ Ioo 0 r, f σ ∈ U.openPart ∧ dist (U.coord (f σ)) U.centre = σ :=
            fun σ hσ => by
            have hd : dist (polar U.centre σ u) U.centre = σ := by
              rw [dist_polar, abs_of_pos hσ.1]
            obtain ⟨h1, h2⟩ := U.symm_mem hUoff (mem_closedBall.2 (hd.trans_le hσ.2.le))
            have h3 : dist (U.coord (f σ)) U.centre = σ := by rw [hf]; simp only; rw [h2, hd]
            exact ⟨⟨h1, show dist (U.coord (f σ)) U.centre < r from h3.trans_lt hσ.2⟩, h3⟩
          have hsubL : f '' Ioo 0 r ⊆ L := by
            rintro _ ⟨σ, hσ, rfl⟩
            obtain ⟨ho, hd⟩ := hfd σ hσ
            refine ⟨Or.inr ⟨_, ⟨σ, ⟨hσ.1.le, hσ.2.le⟩, rfl⟩, rfl⟩, fun h => h.elim (fun h => ?_)
              fun h => (mem_ball.1 ho.2).ne (mem_sphere.1 (hNr h).2)⟩
            have := hone ⟨Or.inl h, W.openPart_subset_carrier (hUW (U.openPart_subset_carrier ho))⟩
            rw [mem_singleton_iff.1 this, ← hUc, U.coord_centrePt, dist_self] at hd
            exact hσ.1.ne hd
          have hpre : IsPreconnected (f '' Ioo 0 r) :=
            isPreconnected_Ioo.image f (U.continuousOn_symm_polar hUoff continuous_id
              continuous_const fun σ hσ => (abs_of_pos hσ.1).trans_le hσ.2.le)
          have hyf : y = f s := by
            rw [hf]
            simp only
            rw [← he, U.coord.left_inv (by rw [U.coord_source]; exact hyo.1)]
          set σ := (r₁ + r) / 2 with hσdef
          have hσ : σ ∈ Ioo 0 r := ⟨by linarith, by linarith⟩
          refine ⟨f σ, show f σ ∈ connectedComponentIn L x from connectedComponentIn_eq hy ▸ hpre.subset_connectedComponentIn
            ⟨s, ⟨hs0, hsr⟩, hyf.symm⟩ hsubL ⟨σ, hσ, rfl⟩, ?_⟩
          rintro (h | h)
          · exact h (hUW (U.openPart_subset_carrier (hfd σ hσ).1))
          · have : dist (U.coord (f σ)) U.centre ≤ r₁ := mem_closedBall.1 h.2
            rw [(hfd σ hσ).2] at this
            linarith
        · have : y = U.centrePt := by
            rw [← U.coord.left_inv (by rw [U.coord_source]; exact hyo.1 : y ∈ U.coord.source), he,
              ← h, polar_zero]
            rfl
          exact this ▸ hUc ▸ hc
      · exact ⟨y, hy, fun h => h.elim (fun h => h (hrimW hyr).1) (hrimW hyr).2⟩
    have hCout : C ⊆ U.carrierᶜ := fun y hy h => hCU ⟨y, hy, h⟩
    by_cases hCW : (C ∩ W.openPart).Nonempty
    · obtain ⟨y, hy, hyW⟩ := hCW
      refine ⟨y, hy, fun h => h.elim (fun h => h hyW) fun h => hCout hy ⟨h.1, ?_⟩⟩
      exact closedBall_subset_closedBall h1r.le h.2
    -- else it is a whole part of the net
    exfalso
    have hxc : x ∉ U.carrier := hCout (mem_connectedComponentIn hx)
    have hxV := (hout hxc).1 hx
    obtain ⟨e, he⟩ := hdiv.exists_edge hG hxV hxi
    have heC : e ∈ E ∩ connectedComponentIn (G \ V) x := he ▸ rfl
    refine (h0.le ⟨?_, heC.1⟩ : e ∈ (∅ : Set X))
    by_contra heC'
    set O := interior {y | y ∈ G \ V → y ∈ C} with hO
    have hCO : C ⊆ O := fun y hy => by
      have hyV := (hout (hCout hy)).1 (connectedComponentIn_subset _ _ hy)
      obtain ⟨E', t, rfl, hE'⟩ := hdiv.straight y hyV
      obtain ⟨r', hr', hle, hsub⟩ := E'.exists_shrink_subset
        (inter_mem (U.isClosed_carrier.isOpen_compl.mem_nhds (hCout hy))
          (hdiv.finite.isClosed.isOpen_compl.mem_nhds hyV.2))
      set E'' := E'.shrink r' hr' hle
      have hcon := (hE'.shrink hr' hle).isConnected_inter_carrier.isPreconnected
      refine mem_interior_iff_mem_nhds.2 (mem_of_superset
        (E''.isOpen_openPart.mem_nhds E''.centrePt_mem_openPart) fun z hz hzG => ?_)
      rw [hC, connectedComponentIn_eq hy]
      exact hcon.subset_connectedComponentIn
        ⟨hyV.1, E''.openPart_subset_carrier E''.centrePt_mem_openPart⟩
        (fun w hw => (hout (hsub r' hr' hle le_rfl hw.2).1).2
          ⟨hw.1, (hsub r' hr' hle le_rfl hw.2).2⟩) ⟨hzG.1, E''.openPart_subset_carrier hz⟩
    have hclosed : ∀ y ∈ connectedComponentIn (G \ V) x, y ∈ closure C → y ∈ C := fun y hy hyC => by
      have hyW : y ∉ W.openPart := fun h => by
        obtain ⟨z, hzW, hzC⟩ := mem_closure_iff.1 hyC _ W.isOpen_openPart h
        exact hCW ⟨z, hzC, hzW⟩
      have hyL : y ∈ L := (hout fun h => hyW (hUW h)).2 (connectedComponentIn_subset _ _ hy)
      exact (isPreconnected_connectedComponentIn.subset_closure (t := insert y C)
        (subset_insert _ _) (insert_subset hyC subset_closure)).subset_connectedComponentIn
          (mem_insert_of_mem _ (mem_connectedComponentIn hx))
          (insert_subset hyL (connectedComponentIn_subset _ _)) (mem_insert _ _)
    obtain ⟨z, hz, hz1, hz2⟩ := isPreconnected_connectedComponentIn O (closure C)ᶜ isOpen_interior
      isClosed_closure.isOpen_compl
      (fun y hy => (em (y ∈ closure C)).imp (fun h => hCO (hclosed y hy h)) id)
      ⟨x, mem_connectedComponentIn hxV, hCO (mem_connectedComponentIn hx)⟩
      ⟨e, heC.2, fun h => heC' (hclosed e heC.2 h)⟩
    exact hz2 (subset_closure (interior_subset hz1 (connectedComponentIn_subset _ _ hz)))
  obtain ⟨E₁, hE₁, hdiv₁, hnew⟩ := exists_isDivision_of_pick hnet (V := V₁) (E₀ := E)
    (Q := W.openPartᶜ ∪ U₁.carrier) (hdiv.marks.trans subset_union_left) (hdiv.finite.union hNfin)
    (union_subset (fun q hq => hVG₁ q (Or.inl hq)) fun q hq => Or.inl (Or.inr (hNr hq)))
    hstraight (fun x hx => (hdiv.circle x hx).mono (inter_subset_inter_right _ subset_union_left))
    hmeet hdiv.finite'
    (fun e he => ⟨⟨hVG₁ e (Or.inr he), fun h => h.elim (disjoint_right.1 hdiv.disjoint he)
      fun h => hEout e he (W.openPart_subset_carrier (hUW (U.rim_subset_carrier (hNr h))))⟩,
      hdiv.edge_interior e he⟩)
    hedge hmiss
  refine ⟨V₁, E₁, hdiv₁, fun q hq => ⟨⟨fun h => h.resolve_right fun h' =>
    hq (hrimW (hNr h')).1, Or.inl⟩, ⟨fun h => ?_, fun h => hE₁ h⟩⟩, fun q hq => ?_, Or.inl hc⟩
  · by_contra hE
    exact disjoint_left.1 hnew ⟨h, hE⟩ (Or.inl hq)
  · have hqW : q ∈ W.carrier := ⟨hq.2.1, closedBall_subset_closedBall (h1r.trans hrR).le hq.2.2⟩
    rcases hq.1 with (h | h) | h
    · exact hone ⟨Or.inl h, hqW⟩
    · exact absurd hq.2 (hrimW (hNr h)).2
    · by_cases hE : q ∈ E
      · exact absurd hqW (hEout q hE)
      · exact absurd (Or.inr hq.2) (disjoint_left.1 hnew ⟨h, hE⟩)

/-- **Outside the open disc each point of the net is joined to the division.** -/
theorem exists_reach_star (hoff : W.radius < W.centre 0) {n : ℕ} {θ : Fin n → ℝ → ℝ}
    (hW : IsStar G W θ) {x : X} (hx : x ∈ G) (hxW : x ∉ W.openPart) :
    ∃ S, IsCompact S ∧ IsPreconnected S ∧ x ∈ S ∧ S ⊆ G \ W.openPart ∧
      (S ∩ (V ∪ E)).Nonempty := by
  by_cases hxV : x ∈ V
  · exact ⟨{x}, isCompact_singleton, isPreconnected_singleton, rfl,
      singleton_subset_iff.2 ⟨hx, hxW⟩, x, rfl, Or.inl hxV⟩
  obtain ⟨γ, hγ, hγ0, -, hr⟩ := hdiv.exists_arc hG ⟨hx, hxV⟩
  obtain ⟨s, hs, rfl⟩ := hr.symm.le (mem_connectedComponentIn (F := G \ V) ⟨hx, hxV⟩)
  have hno : ∀ u ∈ Ioo (0 : ℝ) 1, γ u ∈ G \ V := fun u hu =>
    connectedComponentIn_subset _ _ (hr ▸ mem_image_of_mem γ hu)
  have hS : ∀ a b : ℝ, 0 ≤ a → b ≤ 1 → a ≤ s → s ≤ b → (γ a ∈ V ∪ E ∨ γ b ∈ V ∪ E) →
      (∀ u ∈ Icc a b, γ u ∉ W.openPart) → (∀ u ∈ Icc a b, γ u ∈ G) →
      ∃ S, IsCompact S ∧ IsPreconnected S ∧ γ s ∈ S ∧ S ⊆ G \ W.openPart ∧
        (S ∩ (V ∪ E)).Nonempty := fun a b ha hb has hsb hV hW' hG' => by
    have hc := hγ.smooth.continuousOn.mono (Icc_subset_Icc ha hb)
    refine ⟨γ '' Icc a b, isCompact_Icc.image_of_continuousOn hc, isPreconnected_Icc.image γ hc,
      ⟨s, ⟨has, hsb⟩, rfl⟩, ?_, ?_⟩
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨hG' u hu, hW' u hu⟩
    · rcases hV with h | h
      exacts [⟨_, ⟨a, left_mem_Icc.2 (has.trans hsb), rfl⟩, h⟩,
        ⟨_, ⟨b, right_mem_Icc.2 (has.trans hsb), rfl⟩, h⟩]
  have hWi : ∀ {y}, y ∈ W.carrier → y ∈ (𝓡∂ 2).interior X := fun {y} hy => by
    rw [← ModelWithCorners.compl_boundary]
    exact W.not_isBoundaryPoint hoff hy
  by_cases hsi : γ s ∈ (𝓡∂ 2).interior X
  swap
  · -- along the boundary
    have hout : ∀ u ∈ Ioo (0 : ℝ) 1, γ u ∉ (𝓡∂ 2).interior X := fun u hu hui => hsi <| by
      refine segment_subset_interior hdiv.straight hui ?_
      rw [← connectedComponentIn_eq (hr ▸ mem_image_of_mem γ hu)]
      exact mem_connectedComponentIn ⟨hx, hxV⟩
    have hcl : ∀ u ∈ Icc 0 s, γ u ∉ (𝓡∂ 2).interior X := fun u hu hui => by
      have hc : ContinuousWithinAt γ (Icc 0 1) u :=
        hγ.smooth.continuousOn u ⟨hu.1, hu.2.trans hs.2.le⟩
      rcases hu.1.eq_or_lt with rfl | h0
      · have hev : ∀ᶠ w in 𝓝[Icc 0 1] (0 : ℝ), γ w ∈ (𝓡∂ 2).interior X :=
          hc.eventually_mem ((ModelWithCorners.isOpen_interior (I := 𝓡∂ 2) (n := ∞)
            (by simp)).mem_nhds hui)
        have : (𝓝[Ioo 0 1] (0 : ℝ)).NeBot := left_nhdsWithin_Ioo_neBot zero_lt_one
        obtain ⟨w, hw, hw'⟩ := ((hev.filter_mono (nhdsWithin_mono _ Ioo_subset_Icc_self)).and
          eventually_mem_nhdsWithin).exists
        exact hout w hw' hw
      · exact hout u ⟨h0, hu.2.trans_lt hs.2⟩ hui
    exact hS 0 s le_rfl hs.2.le hs.1.le le_rfl (Or.inl (Or.inl hγ0))
      (fun u hu h => hcl u hu (hWi (W.openPart_subset_carrier h))) fun u hu => by
        rcases hu.1.eq_or_lt with rfl | h0
        exacts [hdiv.subset hγ0, (hno u ⟨h0, hu.2.trans_lt hs.2⟩).1]
  -- to the edge of the segment
  obtain ⟨e₀, he₀⟩ := hdiv.exists_edge hG ⟨hx, hxV⟩ hsi
  have heE : e₀ ∈ E ∩ connectedComponentIn (G \ V) (γ s) := he₀ ▸ rfl
  obtain ⟨t, ht, rfl⟩ := hr.symm.le heE.2
  have htW : γ t ∉ W.openPart := fun h => (hno t ht).2
    (mem_singleton_iff.1 (hone ⟨Or.inr heE.1, W.openPart_subset_carrier h⟩) ▸ hc)
  have hI : ∀ u ∈ Icc (min s t) (max s t), u ∈ Ioo (0 : ℝ) 1 := fun u hu =>
    ⟨(lt_min hs.1 ht.1).trans_le hu.1, hu.2.trans_lt (max_lt hs.2 ht.2)⟩
  refine hS (min s t) (max s t) (lt_min hs.1 ht.1).le (max_lt hs.2 ht.2).le (min_le_left _ _)
    (le_max_left _ _) ((le_total s t).elim (fun h => Or.inr (by rw [max_eq_right h]; exact Or.inr heE.1))
      fun h => Or.inl (by rw [min_eq_right h]; exact Or.inr heE.1))
    (fun u hu huW => ?_) fun u hu => (hno u (hI u hu)).1
  have hne : ∀ w ∈ ({min s t, max s t} : Set ℝ), γ w ∉ W.openPart := fun w hw => by
    rcases le_total s t with h | h <;> simp [h] at hw <;> rcases hw with rfl | rfl <;> assumption
  have huI : u ∈ Ioo (min s t) (max s t) :=
    ⟨hu.1.lt_of_ne fun h => hne _ (Or.inl rfl) (h ▸ huW),
      hu.2.lt_of_ne fun h => hne _ (Or.inr rfl) (h ▸ huW)⟩
  -- the part of the ray from the centre to that point
  have hcne : W.coord (γ u) ≠ W.centre := fun e => (hno u (hI u hu)).2 <| by
    have : γ u = W.centrePt := by
      rw [← W.coord.left_inv (by rw [W.coord_source]; exact huW.1 : γ u ∈ W.coord.source), e]
      rfl
    exact this ▸ hc
  obtain ⟨j, ρ, hρ, heq⟩ := mem_iUnion.1 ((mem_insert_iff.1
    ((hW.mem_iff (W.openPart_subset_carrier huW)).1 (hno u (hI u hu)).1)).resolve_left hcne)
  have hρ0 : 0 < ρ := hρ.1.lt_of_ne fun h => hcne (by rw [← heq, ← h]; exact polar_zero _ _)
  have hρR : ρ < W.radius := by
    have := mem_ball.1 huW.2
    rwa [← heq, dist_polar, abs_of_pos hρ0] at this
  set f : ℝ → X := fun σ => W.coord.symm (polar W.centre σ (θ j σ)) with hf
  have hfc : ContinuousOn f (Icc 0 ρ) :=
    W.continuousOn_symm_polar hoff continuous_id (hW.continuous j)
      fun σ hσ => (abs_of_nonneg hσ.1).trans_le (hσ.2.trans hρR.le)
  have hfm : ∀ σ ∈ Ioc 0 ρ, f σ ∈ G ∧ f σ ∈ W.openPart ∧ f σ ∉ V := fun σ hσ => by
    have hd : dist (polar W.centre σ (θ j σ)) W.centre = σ := by rw [dist_polar, abs_of_pos hσ.1]
    obtain ⟨h1, h2⟩ := W.symm_mem hoff (mem_closedBall.2 (hd.trans_le (hσ.2.trans hρR.le)))
    have hm : dist (W.coord (f σ)) W.centre = σ := by rw [hf]; simp only; rw [h2, hd]
    have ho : f σ ∈ W.openPart := ⟨h1, mem_ball.2 (hm.trans_lt (hσ.2.trans_lt hρR))⟩
    refine ⟨(hW.mem_iff (W.openPart_subset_carrier ho)).2 ?_, ho, fun hV => ?_⟩
    · exact mem_insert_of_mem _ (mem_iUnion.2 ⟨j, σ, ⟨hσ.1.le, hσ.2.trans hρR.le⟩, h2.symm⟩)
    · rw [mem_singleton_iff.1 (hone ⟨Or.inl hV, W.openPart_subset_carrier ho⟩), W.coord_centrePt,
        dist_self] at hm
      exact hσ.1.ne hm
  have hfu : f ρ = γ u := by
    rw [hf]
    show W.coord.symm (polar W.centre ρ (θ j ρ)) = γ u
    have heq' : polar W.centre ρ (θ j ρ) = W.coord (γ u) := heq
    rw [heq', W.coord.left_inv (by rw [W.coord_source]; exact huW.1)]
  have hpre : IsPreconnected (f '' Ioc 0 ρ) :=
    isPreconnected_Ioc.image f (hfc.mono Ioc_subset_Icc_self)
  have hfun : γ u ∈ f '' Ioc 0 ρ := ⟨ρ, ⟨hρ0, le_rfl⟩, hfu⟩
  have hsub : f '' Ioc 0 ρ ⊆ γ '' Ioo 0 1 := by
    rw [hr, connectedComponentIn_eq (hr ▸ mem_image_of_mem γ (hI u hu))]
    exact hpre.subset_connectedComponentIn hfun
      (image_subset_iff.2 fun σ hσ => ⟨(hfm σ hσ).1, (hfm σ hσ).2.2⟩)
  have hno' : ∀ w ∈ ({min s t, max s t} : Set ℝ), γ w ∉ f '' Ioc 0 ρ := fun w hw ⟨σ, hσ, e⟩ =>
    hne w hw (e ▸ (hfm σ hσ).2.1)
  have hin : f '' Ioc 0 ρ ⊆ γ '' Icc (min s t) (max s t) :=
    (hγ.subset_image_Ioo hpre hsub (lt_min hs.1 ht.1).le (max_lt hs.2 ht.2).le
      (hno' _ (Or.inl rfl)) (hno' _ (Or.inr rfl)) huI hfun).trans (image_mono Ioo_subset_Icc_self)
  have h0 : f 0 ∈ closure (f '' Ioc 0 ρ) := by
    refine ((hfc 0 (left_mem_Icc.2 hρ0.le)).mono Ioc_subset_Icc_self).mem_closure_image ?_
    rw [closure_Ioc hρ0.ne]
    exact left_mem_Icc.2 hρ0.le
  obtain ⟨w, hw, hwe⟩ := closure_minimal hin (isCompact_Icc.image_of_continuousOn
    (hγ.smooth.continuousOn.mono (Icc_subset_Icc (lt_min hs.1 ht.1).le
      (max_lt hs.2 ht.2).le))).isClosed h0
  refine (hno w (hI w hw)).2 (hwe ▸ ?_)
  show W.coord.symm (polar W.centre 0 (θ j 0)) ∈ V
  rw [polar_zero]
  exact hc

end DefectTQFT.FRS.IsDivision

end
