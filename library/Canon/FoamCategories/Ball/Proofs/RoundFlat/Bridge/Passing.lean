/-
Flat maps carried to other drawings of the same links.
-/
import Canon.Lemmas.FurtherProofs.OuterPassing.Proofs.Core
import Canon.Lemmas.FloerLinks.TangleMaps.Enlarge.Sandwich
import Canon.Lemmas.FloerLinks.TraceMatching.Proofs.Unique

/-!
# Flat maps in other drawings

The map of pieces in a disc, between drawings of two links, is carried along the comparisons to
every pair of drawings that is changed alike outside the disc in which the pieces are realised:
the trace maps that follow the free arcs are inverse degree by degree, so the composite has the
pieces for components.  A diagram whose crossings are outside a disc meets it in plain points
only.

## Main results

* `FloerLinks.TraceMatching.compose_toFun_eq_id`: the trace maps there and back.
* `FloerLinks.OuterPassing.IsRedrawn.exists_isLocalMapWith`: **the carried map.**
* `FloerLinks.EventValues.inter_webSupport_resolution`: the points in the disc.
* `FloerLinks.EventValues.isLocalMapWith_sandwichTerm`: flat maps as maps of one piece.
-/

noncomputable section

open Set GlFoam FoamCat

namespace FloerLinks.TraceMatching

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

open FloerLinks.LocalMaps

variable {N : ℕ} {A B : DrawnDiagram} {ψ χ : PlaneIsotopy}
  {σ : Fin A.numCrossings ≃ Fin B.numCrossings} {τ : Fin B.numCrossings ≃ Fin A.numCrossings}
  {F : GradedChainMap N A B 0} {G : GradedChainMap N B A 0}

/-- The components of a map that is the identity in every degree. -/
theorem component_of_toFun_eq_id {d : ℤ} {f : GradedChainMap N A A d}
    (hf : ∀ i, f.toFun i = LinearMap.id) (r : A.State) :
    f.component r r = LinearMap.id ∧ ∀ r', r' ≠ r → f.component r r' = 0 := by
  classical
  refine ⟨LinearMap.ext fun x => ?_, fun r' hr => ?_⟩
  · rw [← toFun_single f ⟨r, rfl⟩ ⟨r, rfl⟩ x, hf]
    simp only [LinearMap.id_coe, id_eq]
    exact Pi.single_eq_same
      (M := fun s : {s : A.State // A.stateDegree s = A.stateDegree r} =>
        StateSpace N ℤ (A.resolution s.1)) ⟨r, rfl⟩ x
  · by_cases hd : A.stateDegree r' = A.stateDegree r
    · refine LinearMap.ext fun x => ?_
      refine (toFun_single f ⟨r, rfl⟩ ⟨r', hd⟩ x).symm.trans ?_
      rw [hf]
      simp only [LinearMap.id_coe, id_eq, LinearMap.zero_apply]
      have hne : (⟨r', hd⟩ : {s : A.State // A.stateDegree s = A.stateDegree r}) ≠ ⟨r, rfl⟩ :=
        fun e => hr (congrArg Subtype.val e)
      rw [Pi.single_eq_of_ne hne]
    · exact Sweep.component_eq_zero f hd

/-- A composite after a trace map has one term in every component. -/
theorem component_compose_of_isTraceMap {C : DrawnDiagram} (hF : IsTraceMap ψ σ F) {d : ℤ}
    (g : GradedChainMap N B C d) {r : A.State} {r₁ : B.State}
    (hr : ∀ c, (r c : ℕ) = r₁ (σ c)) (r'' : C.State) :
    (FoamKom.compose F g).component r r'' = (g.component r₁ r'').comp (F.component r r₁) := by
  classical
  rw [Sweep.component_of_comp F g (FoamKom.compose F g) (fun _ => rfl), Sweep.matrixComp]
  refine Finset.sum_eq_single r₁ (fun b _ hb => ?_) (by simp)
  rw [hF.component_eq_zero r b ?_, LinearMap.comp_zero]
  by_contra! hc
  exact hb (funext fun d => by
    obtain ⟨c, rfl⟩ := σ.surjective d
    exact Fin.ext ((hc c).symm.trans (hr c)))

/-- **Trace maps there and back are inverse in every degree**, if every plain point returns to
its free arc. -/
theorem compose_toFun_eq_id (hA : CrossingsApart A) (hF : IsTraceMap ψ σ F)
    (hG : IsTraceMap χ τ G)
    (h : ∀ x ∈ plainSupport A, ∀ y ∈ plainSupport A, χ.toFun 1 (ψ.toFun 1 x) = y →
      JoinedIn (freeSupport A) x y) (i : ℤ) : (FoamKom.compose F G).toFun i = LinearMap.id := by
  classical
  obtain ⟨I, hI, hid⟩ := exists_isotopyMap_refl (N := N) hF.uncoloured
  have hI' := isTraceMap_of_isTracingMap hI
  obtain ⟨ω, hω, H, hH, -⟩ := hF.trans hG
  have hlike : FollowsAlike A ω PlaneIsotopy.refl := fun x hx y hy e =>
    h x hx y hy (by rw [← hω]; exact e)
  have hστ := renumbering_eq hA hH hI' hlike
  rw [← hid]
  refine Sweep.component_ext (fun r r'' => ?_) i
  obtain ⟨r₁, hr₁⟩ := OuterPassing.exists_state hF.uncoloured hF.uncoloured' σ r
  rw [component_compose_of_isTraceMap hF G hr₁]
  by_cases hrr : ∀ c, (r c : ℕ) = r'' (σ.trans τ c)
  · obtain ⟨W, hW, eF⟩ := hF.component_eq r r₁ hr₁
    obtain ⟨W', hW', eG⟩ := hG.component_eq r₁ r'' fun d => by
      obtain ⟨c, rfl⟩ := σ.surjective d
      exact (hr₁ c).symm.trans (hrr c)
    obtain ⟨V, hV, -⟩ := hH.component_eq r r'' hrr
    obtain ⟨J, hJ, eI⟩ := hI'.component_eq r r'' fun c =>
      (hrr c).trans (congrArg (fun d => (r'' d : ℕ)) (Equiv.congr_fun hστ c))
    have hrefl : IsTraceMap ω (Equiv.refl _) H := hστ ▸ hH
    have hends := sameEnds_of_respects (N := N) hA hrefl.uncoloured hV hJ
      (respects_of_traces hrefl hI' hlike hV hJ)
    have hstack : StateSpace.foamMap N ℤ (W.stack W') = StateSpace.foamMap N ℤ J :=
      foamMap_eq (isTraceFoam_stack hW hW') hJ
        ⟨fun p hp => (concat_one ψ χ p).trans ((hω p).symm.trans (hends.vertex p hp)),
          fun γ hγ e => by
            obtain ⟨p, p', a, b, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hends.segment γ hγ e
            exact ⟨p, p', a, b, h₁, h₂, h₃, h₄,
              by rwa [concat_one, ← hω], h₆, h₇⟩⟩
    rw [eF, eG, eI, ← hστ, renumberSign_trans σ τ hr₁, ← hstack, foamMap_stack]
    exact zsmul_comp_zsmul _ _ _ _
  · rw [(component_of_toFun_eq_id hid r).2 r'' ?_, hG.component_eq_zero r₁ r'' ?_,
      LinearMap.zero_comp]
    · push Not at hrr
      obtain ⟨c, hc⟩ := hrr
      exact ⟨σ c, by rwa [← hr₁]⟩
    · rintro rfl
      exact hrr fun c => (congrArg (fun d => (r'' d : ℕ)) (Equiv.congr_fun hστ c)).symm

/-- **The followers of two comparisons back and forth are inverse in every degree.** -/
theorem compose_follower_eq_id {L : Canon.Link} {A B : Drawn L}
    {σ : Fin A.diagram.numCrossings ≃ Fin B.diagram.numCrossings}
    {τ : Fin B.diagram.numCrossings ≃ Fin A.diagram.numCrossings}
    {F : GradedChainMap N A.diagram B.diagram 0} {G : GradedChainMap N B.diagram A.diagram 0}
    (hF : IsTraceMap ψ σ F) (hψ : Follows A B ψ) (hG : IsTraceMap χ τ G)
    (hχ : Follows B A χ) (i : ℤ) : (FoamKom.compose F G).toFun i = LinearMap.id := by
  refine compose_toFun_eq_id A.apart hF hG (fun x hx y hy e => ?_) i
  have h₂ := hχ _ (hF.plain.subset (mem_image_of_mem _ hx))
  rw [← image_freeSupport_eq A.draws B.draws, e] at h₂
  have h₃ := ((hψ x hx).trans h₂).map A.chart.symm.continuous
  rwa [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply, ← image_comp,
    Homeomorph.symm_comp_self, image_id] at h₃

end FloerLinks.TraceMatching

namespace FloerLinks.OuterPassing

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

open FloerLinks.TraceMatching

variable {N : ℕ} {D D' D₁ D₁' : DrawnDiagram} {U : Set (ℝ × ℝ)} {m m₁ : ℕ}
  {g g' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {ω ω' : PlaneIsotopy}
  {σ : Fin D.numCrossings ≃ Fin D₁.numCrossings} {σ' : Fin D'.numCrossings ≃ Fin D₁'.numCrossings}
  {F : GradedChainMap N D D₁ 0} {F' : GradedChainMap N D' D₁' 0}

/-- Off the state of the upper end the composite with the inverse trace map vanishes. -/
theorem IsRedrawn.term_eq_zero (h : IsRedrawn U m m₁ g g' ω ω' σ σ')
    (hF : IsTraceMap ω σ F) (hF' : IsTraceMap ω' σ' F') {G' : GradedChainMap N D₁' D' 0}
    (hinv : ∀ i, (FoamKom.compose F' G').toFun i = LinearMap.id) {d : ℤ}
    {tf : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)} {f₁ : GradedChainMap N D₁ D₁' d}
    (hf₁ : IsLocalMapWith U m₁ tf f₁)
    (hreal : ∀ (r : D.State) (r' : D'.State), SameOuter D D' m r r' →
      ∀ k, ∃ W : FoamBetween (D.resolution r) (D'.resolution r'),
        LocalTerm.IsRealizedBy ((tf (innerState D m r) (innerState D' m r')).get k) U W)
    {r : D.State} {r' : D'.State} {r₁ : D₁.State} {r₁' b : D₁'.State}
    (hr : ∀ c, (r c : ℕ) = r₁ (σ c)) (hr' : ∀ c, (r' c : ℕ) = r₁' (σ' c)) (hb : b ≠ r₁') :
    (G'.component b r').comp ((FoamKom.compose F f₁).component r b) = 0 := by
  obtain ⟨a, ha'⟩ := exists_state hF'.uncoloured' hF'.uncoloured σ'.symm b
  have ha : ∀ c, (a c : ℕ) = b (σ' c) := fun c => by
    rw [ha' (σ' c), Equiv.symm_apply_apply]
  rw [component_compose_of_isTraceMap hF f₁ hr]
  by_cases hs : SameOuter D D' m r a
  · choose W hW using hreal r a hs
    rw [← h.component_passage_of_pieces hF hF' hf₁ hr ha hs hW, ← LinearMap.comp_assoc,
      ← component_compose_of_isTraceMap hF' G' ha, (component_of_toFun_eq_id hinv a).2 r',
      LinearMap.zero_comp]
    rintro rfl
    exact hb (funext fun d => by
      obtain ⟨c, rfl⟩ := σ'.surjective d
      exact Fin.ext ((ha c).symm.trans (hr' c)))
  · rw [(hf₁ r₁ b).1 fun hs₁ => hs ((h.sameOuter_iff hr ha).2 hs₁), LinearMap.zero_comp,
      LinearMap.comp_zero]

/-- **The carried map.**  Where the pieces of a map are realised between the diagrams redrawn
alike, and the upper trace map has an inverse, they make a chain map there. -/
theorem IsRedrawn.exists_isLocalMapWith (h : IsRedrawn U m m₁ g g' ω ω' σ σ')
    (hF : IsTraceMap ω σ F) (hF' : IsTraceMap ω' σ' F') {G' : GradedChainMap N D₁' D' 0}
    (hinv : ∀ i, (FoamKom.compose F' G').toFun i = LinearMap.id) {d : ℤ}
    {tf : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)} {f₁ : GradedChainMap N D₁ D₁' d}
    (hf₁ : IsLocalMapWith U m₁ tf f₁)
    (hreal : ∀ (r : D.State) (r' : D'.State), SameOuter D D' m r r' →
      ∀ k, ∃ W : FoamBetween (D.resolution r) (D'.resolution r'),
        LocalTerm.IsRealizedBy ((tf (innerState D m r) (innerState D' m r')).get k) U W) :
    ∃ f : GradedChainMap N D D' d, IsLocalMapWith U m tf f := by
  classical
  let f : GradedChainMap N D D' d :=
    { toFun := (FoamKom.compose (FoamKom.compose F f₁) G').toFun
      comm := (FoamKom.compose (FoamKom.compose F f₁) G').comm
      shifts := fun i j x hx => by
        simpa using (FoamKom.compose (FoamKom.compose F f₁) G').shifts i j x hx }
  have hcomp : f.component = Sweep.matrixComp G'.component (FoamKom.compose F f₁).component :=
    Sweep.component_of_comp _ _ f fun _ => rfl
  refine ⟨f, fun r r' => ?_⟩
  obtain ⟨r₁, hr⟩ := exists_state hF.uncoloured hF.uncoloured' σ r
  obtain ⟨r₁', hr'⟩ := exists_state hF'.uncoloured hF'.uncoloured' σ' r'
  -- only the state of the upper end contributes
  have hf : f.component r r' =
      (G'.component r₁' r').comp ((f₁.component r₁ r₁').comp (F.component r r₁)) := by
    rw [hcomp, ← component_compose_of_isTraceMap hF f₁ hr, Sweep.matrixComp]
    exact Finset.sum_eq_single r₁'
      (fun b _ hb => h.term_eq_zero hF hF' hinv hf₁ hreal hr hr' hb) (by simp)
  refine ⟨fun hno => ?_, fun hs => ?_⟩
  · rw [hf, (hf₁ r₁ r₁').1 fun hs₁ => hno ((h.sameOuter_iff hr hr').2 hs₁), LinearMap.zero_comp,
      LinearMap.comp_zero]
  · choose W hW using hreal r r' hs
    refine ⟨W, hW, ?_⟩
    rw [hf, ← h.component_passage_of_pieces hF hF' hf₁ hr hr' hs hW, ← LinearMap.comp_assoc,
      ← component_compose_of_isTraceMap hF' G' hr', (component_of_toFun_eq_id hinv r').1,
      LinearMap.id_comp]

end FloerLinks.OuterPassing

namespace FloerLinks.EventValues

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

open FloerLinks.TraceMatching

variable {N m : ℕ} {D D' : DrawnDiagram} {U : Set (ℝ × ℝ)}

/-- The open strands of a crossing are interior to its quadrilateral. -/
theorem openSegment_subset_interior_hull {c : Fin D.numCrossings} {e : Fin D.numEdges}
    (he : e = D.overEdge c ∨ e = D.underEdge c) :
    openSegment ℝ (D.tail e) (D.head e) ⊆ interior (convexHull ℝ (FoamCat.corners D c)) := by
  intro q hq
  set S := convexHull ℝ (FoamCat.corners D c) with hS
  by_contra hqi
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point (convex_convexHull ℝ _).interior
    isOpen_interior hqi
  have hg : D.node c 4 ∈ interior S := node_mem_interior c le_rfl
  have hle : ∀ y ∈ S, f y ≤ f q := fun y hy => by
    have : closure (interior S) ⊆ {y | f y ≤ f q} :=
      closure_minimal (fun y hy => (hf y hy).le) (isClosed_le f.continuous continuous_const)
    refine this ?_
    rw [(convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior ⟨_, hg⟩]
    exact subset_closure hy
  have hcorner : ∀ y ∈ FoamCat.corners D c, f y ≤ f q := fun y hy =>
    hle y (subset_convexHull ℝ _ hy)
  -- a linear form largest inside an open segment is constant on it
  have hflat : ∀ a b p : ℝ × ℝ, f a ≤ f q → f b ≤ f q → f p = f q → p ∈ openSegment ℝ a b →
      f a = f q ∧ f b = f q := by
    rintro a b _ ha hb hp ⟨s, t, hs, ht, hst, rfl⟩
    simp only [map_add, map_smul, smul_eq_mul] at hp
    have e : s * f q + t * f q = f q := by rw [← add_mul, hst, one_mul]
    constructor
    · refine le_antisymm ha (not_lt.1 fun h => ?_)
      linarith [mul_lt_mul_of_pos_left h hs, mul_le_mul_of_nonneg_left hb ht.le]
    · refine le_antisymm hb (not_lt.1 fun h => ?_)
      linarith [mul_lt_mul_of_pos_left h ht, mul_le_mul_of_nonneg_left ha hs.le]
  obtain ⟨x, hxo, hxu⟩ := (D.crosses c).2
  have key : ∀ e₁ e₂ : Fin D.numEdges, FoamCat.corners D c =
      {D.tail e₁, D.head e₁, D.tail e₂, D.head e₂} →
      q ∈ openSegment ℝ (D.tail e₁) (D.head e₁) → x ∈ openSegment ℝ (D.tail e₁) (D.head e₁) →
      x ∈ openSegment ℝ (D.tail e₂) (D.head e₂) → False := by
    intro e₁ e₂ hc hq hx₁ hx₂
    obtain ⟨ha, hb⟩ := hflat _ _ q (hcorner _ (by rw [hc]; simp)) (hcorner _ (by rw [hc]; simp))
      rfl hq
    have hxq : f x = f q := by
      obtain ⟨s, t, -, -, hst, rfl⟩ := hx₁
      simp only [map_add, map_smul, smul_eq_mul, ha, hb]
      rw [← add_mul, hst, one_mul]
    obtain ⟨ha', hb'⟩ := hflat _ _ x (hcorner _ (by rw [hc]; simp)) (hcorner _ (by rw [hc]; simp))
      hxq hx₂
    refine (hf _ hg).ne (convexHull_min (t := {y | f y = f q}) ?_
      (convex_hyperplane f.toLinearMap.isLinear _) (interior_subset hg))
    rw [hc]
    rintro y (rfl | rfl | rfl | rfl) <;> assumption
  rcases he with rfl | rfl
  · exact key _ (D.underEdge c) rfl hq hxo hxu
  · refine key _ (D.overEdge c) ?_ hq hxu hxo
    unfold FoamCat.corners
    ext y
    simp only [mem_insert_iff, mem_singleton_iff]
    tauto

/-- A diagram with its crossings outside a disc meets it in plain points only. -/
theorem inter_diagramSupport (hU : Convex ℝ U) (hint : (interior U).Nonempty)
    (hD : CrossingsApart D) (hfit : FitsDisc D U D.numCrossings) :
    U ∩ diagramSupport D = U ∩ plainSupport D := by
  refine Subset.antisymm (fun q ⟨hqU, hq⟩ => ⟨hqU, ?_⟩) (inter_subset_inter_right _ ?_)
  swap
  · exact iUnion₂_subset fun e _ => subset_iUnion (fun e => segment ℝ (D.tail e) (D.head e)) e
  obtain ⟨e, he⟩ := mem_iUnion.1 hq
  by_cases hp : D.IsPlain e
  · exact mem_iUnion₂.2 ⟨e, hp, he⟩
  obtain ⟨c, hc⟩ : ∃ c, e = D.overEdge c ∨ e = D.underEdge c := by
    simp only [DrawnDiagram.IsPlain, not_forall, not_and_or, not_not] at hp
    exact hp.imp fun c h => h.imp Eq.symm Eq.symm
  obtain ⟨htail, hhead⟩ := tail_head_mem_plainSupport hD hc
  rcases eq_or_ne q (D.tail e) with rfl | h₁
  · exact htail
  rcases eq_or_ne q (D.head e) with rfl | h₂
  · exact hhead
  exact absurd hqU (notMem_of_mem_interior hU hint (hfit.2.2.1 c c.isLt)
    (openSegment_subset_interior_hull hc
      (mem_openSegment_of_ne_left_right h₁.symm h₂.symm he)))

/-- So does each of its resolutions, in the same points. -/
theorem inter_webSupport_resolution (hU : Convex ℝ U) (hint : (interior U).Nonempty)
    (hD : CrossingsApart D) (hfit : FitsDisc D U D.numCrossings) (r : D.State) :
    U ∩ webSupport (D.resolution r) = U ∩ plainSupport D := by
  refine Subset.antisymm (fun q ⟨hqU, hq⟩ => ⟨hqU, ?_⟩)
    (inter_subset_inter_right _ fun q hq => mem_webSupport_resolution_iff.2 (.inl hq))
  rcases mem_webSupport_resolution_iff.1 hq with h | ⟨c, h⟩
  · exact h
  obtain ⟨i, -, hi⟩ := mem_iUnion₂.1 h
  have hout := hfit.2.2.1 c c.isLt
  have hhull : Convex ℝ (convexHull ℝ (FoamCat.corners D c)) := convex_convexHull ℝ _
  -- an end of every rail is interior
  have hinner : ∀ k : Fin 8, D.node c k ∈ U → k < 4 := fun k hk => by
    by_contra h'
    exact notMem_of_mem_interior hU hint hout (node_mem_interior c (not_lt.1 h')) hk
  rcases eq_or_ne q (D.node c (ladderSource i)) with rfl | h₁
  · exact node_mem_plainSupport hD (hinner _ hqU)
  rcases eq_or_ne q (D.node c (ladderTarget i)) with rfl | h₂
  · exact node_mem_plainSupport hD (hinner _ hqU)
  have hopen := mem_openSegment_of_ne_left_right h₁.symm h₂.symm hi
  refine absurd hqU (notMem_of_mem_interior hU hint hout ?_)
  have hi' : 4 ≤ ladderSource i ∨ 4 ≤ ladderTarget i := by fin_cases i <;> decide
  rcases hi' with h' | h'
  · exact hhull.openSegment_interior_self_subset_interior (node_mem_interior c h')
      (D.node_mem_hull c _) hopen
  · exact hhull.openSegment_self_interior_subset_interior (D.node_mem_hull c _)
      (node_mem_interior c h') hopen

/-- Without crossings in a disc all resolutions of two diagrams that are one inside it have the
same segments there. -/
theorem innerSegments_eq_of_sameInside {E E' : DrawnDiagram} {n n' : ℕ} (hU : Convex ℝ U)
    (hint : (interior U).Nonempty) (hE : E.IsUncoloured) (hE' : E'.IsUncoloured)
    (hs : SameInside E E' U n n') (hf : FitsDisc E U n) (hf' : FitsDisc E' U n')
    (hn : E.numCrossings = n) (hn' : E'.numCrossings = n') (r : E.State) (r' : E'.State) :
    innerSegments U (E.resolution r) = innerSegments U (E'.resolution r') :=
  innerSegments_resolution_congr hU hint hE hE' hs hf hf' r r' fun i => by
    simp [innerState, hn, hn']

/-- The sum of a family indexed by a list of one piece. -/
theorem sum_single {R M : Type*} [AddCommMonoid M] {a : R} (f : Fin [a].length → M) :
    ∑ k, f k = f ⟨0, Nat.one_pos⟩ :=
  Finset.sum_eq_single _ (fun b _ hb => absurd (Fin.ext (by
    have := b.isLt; simp at this ⊢)) hb) (by simp)

/-- A flat map is the map of the one piece between two products, in any resolutions. -/
theorem isLocalMapWith_sandwichTerm {T : LocalTerm N} {d : ℤ} {F : GradedChainMap N D D' d}
    (hF : IsFlatMap U T F) (r₀ : D.State) (r₀' : D'.State) :
    IsLocalMapWith U D.numCrossings (fun _ _ =>
      [TangleMaps.sandwichTerm U (D.resolution r₀) (D'.resolution r₀') T]) F := by
  obtain ⟨m, hA, hm, hm', hc, hd, -, hcomp⟩ := hF
  subst hm
  obtain ⟨hU, -, hint, hu, hu', hfit, hfit', -, -⟩ := id hA
  have hrefl : ∀ (E : DrawnDiagram) (n : ℕ), SameInside E E U n n := fun E n =>
    ⟨rfl, rfl, fun c c' _ e => by
      obtain rfl : c = c' := Fin.ext (by omega)
      exact ⟨rfl, rfl, rfl, rfl⟩⟩
  refine fun r r' => ⟨(hcomp r r').1, fun hs => ?_⟩
  obtain ⟨V, hV, e⟩ := (hcomp r r').2 hs
  have hclear : ∀ {E : DrawnDiagram} {n : ℕ}, FitsDisc E U n → ∀ s,
      IsClearOutside U (E.resolution s) := fun hE s =>
    isClearOutside_resolution hU.convex hint hE (hasClearSegments_of_strictConvex hU hE) s
  have hT : TangleMaps.sandwichTerm U (D.resolution r₀) (D'.resolution r₀') T =
      TangleMaps.sandwichTerm U (D.resolution r) (D'.resolution r') T :=
    TangleMaps.sandwichTerm_congr (hclear hfit r₀) (hclear hfit r) (hclear hfit' r₀')
      (hclear hfit' r')
      (innerSegments_eq_of_sameInside hU.convex hint hu hu (hrefl _ _) hfit hfit rfl rfl r₀ r)
      (innerSegments_eq_of_sameInside hU.convex hint hu' hu' (hrefl _ _) hfit' hfit' hm' hm'
        r₀' r') T
  refine ⟨fun _ => TangleMaps.sandwichFoam V, fun k => ?_, ?_⟩
  · obtain rfl : k = ⟨0, Nat.one_pos⟩ := Fin.ext (by have := k.isLt; simp at this ⊢)
    show LocalTerm.IsRealizedBy (TangleMaps.sandwichTerm U _ _ T) U _
    rw [hT]
    exact TangleMaps.isRealizedBy_sandwich hU.convex (hclear hfit r) (hclear hfit' r')
      (outerSegments_resolution_congr hA r r' hs) hV fun a ha => by rw [hd] at ha; simp at ha
  · rw [e, sum_single]
    simp only [List.get_eq_getElem, List.getElem_cons_zero, TangleMaps.sandwichTerm_coeff, hc,
      one_smul, TangleMaps.foamMap_sandwich]

/-- A map of one piece of coefficient one without dots is flat. -/
theorem isFlatMap_of_single {T : LocalTerm N} {d : ℤ} {F : GradedChainMap N D D' d}
    (hA : AgreeOutside D D' U m) (hm : D.numCrossings = m) (hm' : D'.numCrossings = m)
    (hc : T.coeff = 1) (hd : T.dots = []) (hone : ∀ p ∈ T.pieces, p.2 = 1)
    (hF : IsLocalMapWith U m (fun _ _ => [T]) F) : IsFlatMap U T F := by
  refine ⟨m, hA, hm, hm', hc, hd, hone, fun r r' => ⟨(hF r r').1, fun hs => ?_⟩⟩
  obtain ⟨V, hV, e⟩ := (hF r r').2 hs
  refine ⟨V ⟨0, Nat.one_pos⟩, hV ⟨0, Nat.one_pos⟩, e.trans ?_⟩
  rw [sum_single]
  simp only [List.get_eq_getElem, List.getElem_cons_zero, hc, one_smul]

end FloerLinks.EventValues

end
