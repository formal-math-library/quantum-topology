/-
The nerve of a piece from its graph of essential curves.
-/
import Canon.Lemmas.BordismPresentation.Markings.Nerve.Inputs
import Canon.Lemmas.BordismPresentation.Markings.Nerve.Lift
import Canon.Lemmas.BordismPresentation.Markings.PieceType.Essential

/-!
# The nerve of a piece

Pointed curves of a piece are adjacent in the nerve when their curves are compatible, whatever
the points: compatible families occur in markings.  So the nerve consists of copies of the
essential curves of the piece, adjacent when these are disjoint and not parallel.  The markings
with a given curve join any two curves compatible with it, and homeomorphisms supported near a
band carry this over to parallel pairs; hence the nerve inherits connectedness and null loops from
the graph of all disjoint pairs.

## Main results

* `BordismPresentation.Markings.hasNerve`: what the induction asks of the nerves.
-/

open scoped Manifold ContDiff
open Set Surface SimpleGraph SimpleGraph.Walk Topology

noncomputable section

namespace BordismPresentation.Markings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {X : ESurface I S} {M N : Marking X} {U : Set S} {g n : ℕ}

/-- Parallelism of essential curves of `U`, read in the surface. -/
def Parallel (U : Set S) (C D : {C : Set U // IsEssentialCurve C}) : Prop :=
  IsParallelIn U (Subtype.val '' C.1) (Subtype.val '' D.1)

omit [ChartedSpace H S] in
/-- Parallelism is symmetric. -/
theorem Parallel.symm (C D : {C : Set U // IsEssentialCurve C}) (h : Parallel U C D) :
    Parallel U D C :=
  IsParallelIn.symm h

/-- The essential curves of `U`, adjacent when disjoint and not parallel. -/
abbrev compatGraph (U : Set S) : SimpleGraph {C : Set U // IsEssentialCurve C} :=
  FlagWalks.thin (CurveComplex.literalGraph ↥U) (Parallel U) Parallel.symm

omit [ChartedSpace H S] in
/-- Adjacent curves are the compatible ones. -/
theorem compatGraph_adj {C D : {C : Set U // IsEssentialCurve C}} :
    (compatGraph U).Adj C D ↔ Compat U (Subtype.val '' C.1) (Subtype.val '' D.1) := by
  refine ⟨fun h => ⟨(disjoint_image_iff Subtype.val_injective).2 h.1.2, h.2⟩, fun h => ⟨?_, h.2⟩⟩
  exact CurveComplex.literalGraph_adj_of_disjoint ((disjoint_image_iff Subtype.val_injective).1 h.1)

/-- An inner curve as an essential curve of the subspace. -/
def IsInnerCurve.vertex {c : Set S} (h : IsInnerCurve U c) : {C : Set U // IsEssentialCurve C} :=
  ⟨Subtype.val ⁻¹' c, h.2⟩

/-- A homeomorphism keeping `U` on the compatibility graph. -/
def compatMap (e : S ≃ₜ S) (he : e '' U = U) : compatGraph U →g compatGraph U where
  toFun C := ⟨restrictHomeo e he '' C.1, C.2.image _⟩
  map_rel' {C D} h := by
    have := (compatGraph_adj.1 h).image e he
    rw [← image_restrictHomeo e he, ← image_restrictHomeo e he] at this
    exact compatGraph_adj.2 this

omit [ChartedSpace H S] in
/-- A homeomorphism fixing a curve keeps its vertex. -/
theorem compatMap_eq (e : S ≃ₜ S) (he : e '' U = U) {C : {C : Set U // IsEssentialCurve C}}
    (h : ∀ x ∈ Subtype.val '' C.1, e x = x) : compatMap e he C = C := by
  refine Subtype.ext (Subtype.val_injective.image_injective ?_)
  show Subtype.val '' (restrictHomeo e he '' C.1) = _
  rw [image_restrictHomeo, image_eq_of_forall_eq h]

/-- **Two curves of one marking are compatible.** -/
theorem compat_of_mem_inner (hU : N.IsAdapted U) {c d : Set S}
    (hc : c ∈ inner N U) (hd : d ∈ inner N U) (hne : c ≠ d) : Compat U c d := by
  refine ⟨N.pairwise_disjoint hc.1 hd.1 hne, fun hP => ?_⟩
  have := X.t2Space
  obtain ⟨φ, hφ⟩ := hP
  set D : Set (Set S) := outer N U ∪ {c, d}
  have hsub : openStrip φ ⊆ U := (image_subset_range _ _).trans hφ.range_subset
  have hB := hφ.isOfType_band
  have := hB.connectedSpace
  have hBc : IsConnected (openStrip φ) := isConnected_iff_connectedSpace.2 this
  have hBD : openStrip φ ⊆ region I D := fun x hx => mem_region.2
    ⟨notMem_boundary_of_isAdapted hU (hsub hx), by
      rintro s (hs | rfl | rfl) hxs
      · exact disjoint_left.1 ((curve_subset_or_disjoint hU hs.1).resolve_left hs.2) hxs (hsub hx)
      · exact disjoint_left.1 hφ.disjoint_openStrip hx (.inl hxs)
      · exact disjoint_left.1 hφ.disjoint_openStrip hx (.inr hxs)⟩
  obtain ⟨x, hx⟩ := hBc.nonempty
  have heq : connectedComponentIn (region I D) x = openStrip φ := by
    refine Subset.antisymm ?_ (hBc.isPreconnected.subset_connectedComponentIn hx hBD)
    have hsplit : ∀ y ∈ connectedComponentIn (region I D) x,
        y ∈ openStrip φ ∨ y ∈ (closedStrip φ)ᶜ := fun y hy => by
      by_cases hyb : y ∈ closedStrip φ
      · refine .inl ((hφ.closedStrip_eq.subset hyb).resolve_right ?_)
        rintro (hyc | hyd)
        exacts [(mem_region.1 (connectedComponentIn_subset _ _ hy)).2 c (.inr (.inl rfl)) hyc,
          (mem_region.1 (connectedComponentIn_subset _ _ hy)).2 d (.inr (.inr rfl)) hyd]
      · exact .inr hyb
    rcases isPreconnected_connectedComponentIn.subset_or_subset hφ.isOpen_openStrip
        hφ.isCompact_closedStrip.isClosed.isOpen_compl
        (disjoint_left.2 fun y hy hy' => hy' (hφ.closedStrip_eq.symm.subset (.inl hy))) hsplit
      with k | k
    · exact k
    · exact absurd (hφ.closedStrip_eq.symm.subset (.inl hx))
        (k (mem_connectedComponentIn (hBD hx)))
  have hA : N.IsAdapted (openStrip φ) :=
    ⟨D, union_subset (fun _ hs => hs.1) (by rintro _ (rfl | rfl); exacts [hc.1, hd.1]),
      x, hBD hx, heq.symm⟩
  exact absurd (three_le_of_isOfType hA hB) (by norm_num)

/-- A pointed curve has an inner curve. -/
theorem isInnerCurve_pointedCurve (q : PointedCurve U M) :
    IsInnerCurve U q.1.1 :=
  q.2.elim fun N hN => ⟨hN.2.1, isEssentialCurve_of_mem_inner N.2.2.1 ⟨hN.1, hN.2.1⟩⟩

section

variable (hC : HasCompletion X) (hU : M.IsAdapted U)
include hC hU

/-- Pointed curves are adjacent when their curves are compatible. -/
theorem curveNerve_adj_iff {q r : PointedCurve U M} :
    (curveNerve U M).Adj q r ↔ Compat U q.1.1 r.1.1 := by
  constructor
  · intro h
    obtain ⟨N, hq, hr⟩ := exists_carries_of_adj h
    refine compat_of_mem_inner N.2.2.1 ⟨hq.1, hq.2.1⟩ ⟨hr.1, hr.2.1⟩ fun e => h.ne ?_
    exact Subtype.ext (Prod.ext e ((N.1.existsUnique_point _ hq.1).unique
      ⟨hq.2.2.2, hq.2.2.1⟩ ⟨hr.2.2.2, e ▸ hr.2.2.1⟩))
  · intro h
    obtain ⟨N₁, hq⟩ := q.2
    obtain ⟨N₂, hr⟩ := r.2
    obtain ⟨N, hN⟩ := hC U M hU {q.1, r.1} ((finite_singleton _).insert _) (by
        rintro s (rfl | rfl)
        exacts [⟨isInnerCurve_pointedCurve q, hq.2.2.1⟩,
          ⟨isInnerCurve_pointedCurve r, hr.2.2.1⟩])
      (pairwise_pair.2 fun _ => ⟨h, h.symm⟩)
    refine (fromRel_adj _ _ _).2 ⟨fun e => ?_, .inl ⟨N, hN _ (.inl rfl), hN _ (.inr rfl)⟩⟩
    subst e
    exact disjoint_left.1 h.1 hq.2.2.1 hq.2.2.1

/-- Closed paths of three pointed curves are cells of the nerve. -/
theorem triangleCells_subset_nerveCells (q : PointedCurve U M) :
    FlagWalks.triangleCells (curveNerve U M) q ⊆ nerveCells U M q := by
  intro w hw
  match w, hw with
  | @Walk.cons _ _ _ r _ e1 (@Walk.cons _ _ _ s _ e2 (.cons e3 .nil)), _ =>
    obtain ⟨N, hN⟩ := hC U M hU {q.1, r.1, s.1} (((finite_singleton _).insert _).insert _) (by
        rintro t (rfl | rfl | rfl)
        exacts [⟨isInnerCurve_pointedCurve q, q.2.elim fun _ h => h.2.2.1⟩,
          ⟨isInnerCurve_pointedCurve r, r.2.elim fun _ h => h.2.2.1⟩,
          ⟨isInnerCurve_pointedCurve s, s.2.elim fun _ h => h.2.2.1⟩]) (by
        have h1 := (curveNerve_adj_iff hC hU).1 e1
        have h2 := (curveNerve_adj_iff hC hU).1 e2
        have h3 := (curveNerve_adj_iff hC hU).1 e3
        rintro a (rfl | rfl | rfl) b (rfl | rfl | rfl) hab
        all_goals first
          | exact absurd rfl hab
          | assumption
          | exact h1.symm
          | exact h2.symm
          | exact h3.symm)
    refine ⟨N, fun t ht => ?_⟩
    simp only [support_cons, support_nil, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    exacts [hN _ (.inl rfl), hN _ (.inr (.inl rfl)), hN _ (.inr (.inr rfl)), hN _ (.inl rfl)]
  | .nil, hw => simp [FlagWalks.triangleCells] at hw
  | .cons _ .nil, hw => simp [FlagWalks.triangleCells] at hw
  | .cons _ (.cons _ .nil), hw => simp [FlagWalks.triangleCells] at hw
  | .cons _ (.cons _ (.cons _ (.cons _ _))), hw => simp [FlagWalks.triangleCells] at hw

/-- A compatible family lies in a marking with at least as many curves as the piece has. -/
theorem exists_marking {Q : Set (Set S)} (hQ : Q.Finite) (hin : ∀ c ∈ Q, IsInnerCurve U c)
    (hpair : Q.Pairwise (Compat U)) :
    ∃ N : Rel U M, Q ⊆ inner N.1 U := by
  choose p hp using fun c : Q => (hin _ c.2).isSimpleClosedCurve.isConnected.nonempty
  have := hQ.to_subtype
  obtain ⟨N, hN⟩ := hC U M hU (range fun c : Q => (c.1, p c)) (finite_range _) (by
      rintro _ ⟨c, rfl⟩
      exact ⟨hin _ c.2, hp c⟩) (by
      rintro _ ⟨c, rfl⟩ _ ⟨d, rfl⟩ hne
      exact hpair c.2 d.2 fun e => hne (by rw [Subtype.ext e]))
  exact ⟨N, fun c hc => ⟨(hN _ ⟨⟨c, hc⟩, rfl⟩).1, (hin c hc).1⟩⟩

variable (hP : IsPieceCount X)
include hP

/-- A compatible family which is too small has another curve compatible with all of it. -/
theorem exists_compat_forall {Q : Set (Set S)} (hQ : Q.Finite) (hin : ∀ c ∈ Q, IsInnerCurve U c)
    (hpair : Q.Pairwise (Compat U)) (hk : Q.ncard < (inner M U).ncard) :
    ∃ C : {C : Set U // IsEssentialCurve C}, ∀ c ∈ Q, Compat U c (Subtype.val '' C.1) := by
  obtain ⟨N, hN⟩ := exists_marking hC hU hQ hin hpair
  obtain ⟨d, hd, hdQ⟩ : ∃ d ∈ inner N.1 U, d ∉ Q := by
    by_contra hno
    push Not at hno
    have h := Set.ncard_le_ncard (s := inner N.1 U) hno hQ
    have := hP.ncard_eq M N.1 U N.2
    omega
  have hd' : IsInnerCurve U d :=
      ⟨hd.2, isEssentialCurve_of_mem_inner N.2.2.1 hd⟩
  refine ⟨hd'.vertex, fun c hc => ?_⟩
  show Compat U c (Subtype.val '' (Subtype.val ⁻¹' d))
  rw [image_val_preimage hd'.1]
  exact compat_of_mem_inner N.2.2.1 (hN hc) hd fun e => hdQ (e ▸ hc)

/-- Parallel pairs have common neighbours. -/
theorem hasParallelLinks (hk : 2 ≤ (inner M U).ncard) :
    FlagWalks.HasParallelLinks (CurveComplex.literalGraph ↥U) (Parallel U) Parallel.symm := by
  have hnbr : ∀ C, ∃ Y, (compatGraph U).Adj C Y := fun C => by
    obtain ⟨Y, hY⟩ := exists_compat_forall hC hU hP (Q := {Subtype.val '' C.1})
      (finite_singleton _) (fun c hc => hc ▸ isInnerCurve_image_val C.2) (pairwise_singleton _ _)
      (by rw [ncard_singleton]; omega)
    exact ⟨Y, compatGraph_adj.2 (hY _ rfl)⟩
  refine ⟨hnbr, fun C D _ hP' => ?_⟩
  obtain ⟨Y, hY⟩ := hnbr C
  have := X.t2Space
  obtain ⟨y, hy, h1, h2⟩ := exists_compat_of_isParallelIn hP' (isInnerCurve_image_val Y.2)
    (compatGraph_adj.1 hY)
  rw [← image_val_preimage hy.1] at h1 h2
  exact ⟨hy.vertex, compatGraph_adj.2 h1, compatGraph_adj.2 h2.symm⟩

omit hC hU in
/-- Along markings with a given curve, the other curves are joined by compatible ones. -/
theorem exists_walk_link (hk : 3 ≤ (inner M U).ncard) {C : {C : Set U // IsEssentialCurve C}}
    {u v : Rel U M} (p : (relGraph U M).Walk u v)
    (hp : ∀ x ∈ p.support, Subtype.val '' C.1 ∈ inner x.1 U)
    {Y Y' : {C : Set U // IsEssentialCurve C}} (hY : Subtype.val '' Y.1 ∈ inner u.1 U)
    (hYC : Y ≠ C) (hY' : Subtype.val '' Y'.1 ∈ inner v.1 U) (hY'C : Y' ≠ C) :
    ∃ w : (compatGraph U).Walk Y Y', ∀ Z ∈ w.support, (compatGraph U).Adj C Z := by
  have hadj : ∀ {x : Rel U M} {A B : {C : Set U // IsEssentialCurve C}},
      Subtype.val '' A.1 ∈ inner x.1 U → Subtype.val '' B.1 ∈ inner x.1 U → A ≠ B →
      (compatGraph U).Adj A B := fun {x A B} hA hB hne =>
    compatGraph_adj.2 (compat_of_mem_inner x.2.2.1 hA hB fun e =>
      hne (Subtype.ext (Subtype.val_injective.image_injective e)))
  induction p generalizing Y with
  | @nil u =>
    rcases eq_or_ne Y Y' with rfl | hne
    · exact ⟨.nil, fun Z hZ => by
        obtain rfl := List.mem_singleton.1 hZ
        exact hadj (hp u (by simp)) hY hYC.symm⟩
    · refine ⟨.cons (hadj hY hY' hne) .nil, fun Z hZ => ?_⟩
      simp only [support_cons, support_nil, List.mem_cons, List.not_mem_nil, or_false] at hZ
      rcases hZ with rfl | rfl
      exacts [hadj (hp u (by simp)) hY hYC.symm, hadj (hp u (by simp)) hY' hY'C.symm]
  | @cons u v w e p ih =>
    obtain ⟨V, -, hVm, hV⟩ := e.2
    obtain ⟨c, hc, hcV, hcC⟩ : ∃ c ∈ inner u.1 U, ¬ c ⊆ V ∧ c ≠ Subtype.val '' C.1 := by
      by_contra hno
      push Not at hno
      have h1 := Set.ncard_le_ncard (s := inner u.1 U)
        (t := insert (Subtype.val '' C.1) (inner u.1 V))
        (fun c hc => or_iff_not_imp_right.2 fun hcV => hno c hc fun hs => hcV ⟨hc.1, hs⟩)
        ((finite_inner _ _).insert _)
      have h2 := Set.ncard_insert_le (Subtype.val '' C.1) (inner u.1 V)
      have h3 := (hP.movePiece_iff _ _ hV.1).1 hVm
      have h4 := hP.ncard_eq M u.1 U u.2
      omega
    have hci : IsInnerCurve U c :=
      ⟨hc.2, isEssentialCurve_of_mem_inner u.2.2.1 hc⟩
    have himg : Subtype.val '' hci.vertex.1 = c := image_val_preimage hci.1
    have hne : hci.vertex ≠ C := fun h => hcC (by rw [← himg, h])
    have hu : Subtype.val '' hci.vertex.1 ∈ inner u.1 U := himg.symm ▸ hc
    have hv : Subtype.val '' hci.vertex.1 ∈ inner v.1 U :=
      himg.symm ▸ ⟨((Set.ext_iff.1 hV.2.2.1 c).1 ⟨hc.1, hcV⟩).1, hc.2⟩
    obtain ⟨w', hw'⟩ := ih (fun x hx => hp x (List.mem_cons_of_mem _ hx)) hv hne hY'
    have hCY := hadj (hp u (by simp)) hY hYC.symm
    rcases eq_or_ne Y hci.vertex with rfl | hne'
    · exact ⟨w', hw'⟩
    · refine ⟨.cons (hadj hY hu hne') w', fun Z hZ => ?_⟩
      rcases List.mem_cons.1 (by simpa using hZ) with rfl | hZ'
      exacts [hCY, hw' Z hZ']

variable (hS : IsOfType S g n 0) (hbelow : SimpleBelow X (inner M U).ncard)
include hS hbelow

/-- **The links are connected**, and common links of parallel pairs too. -/
theorem hasConnectedLinks (hk : 3 ≤ (inner M U).ncard) :
    FlagWalks.HasConnectedLinks (CurveComplex.literalGraph ↥U) (Parallel U) Parallel.symm := by
  have := X.t2Space
  have hin : ∀ C : {C : Set U // IsEssentialCurve C}, IsInnerCurve U (Subtype.val '' C.1) :=
    fun C => isInnerCurve_image_val C.2
  have hlink : ∀ C Y Y', (compatGraph U).Adj C Y → (compatGraph U).Adj C Y' →
      ∃ w : (compatGraph U).Walk Y Y', ∀ Z ∈ w.support, (compatGraph U).Adj C Z := by
    intro C Y Y' hY hY'
    obtain ⟨s, hs⟩ := (hin C).isSimpleClosedCurve.isConnected.nonempty
    have hpair : ∀ {A}, (compatGraph U).Adj C A → ∃ N : Rel U M,
        Carries U N.1 (Subtype.val '' C.1, s) ∧ Subtype.val '' A.1 ∈ inner N.1 U := by
      intro A hA
      obtain ⟨t, ht⟩ := (hin A).isSimpleClosedCurve.isConnected.nonempty
      obtain ⟨N, hN⟩ := hC U M hU {(Subtype.val '' C.1, s), (Subtype.val '' A.1, t)}
        ((finite_singleton _).insert _) (by rintro _ (rfl | rfl); exacts [⟨hin C, hs⟩, ⟨hin A, ht⟩])
        (pairwise_pair.2 fun _ => ⟨compatGraph_adj.1 hA, (compatGraph_adj.1 hA).symm⟩)
      have h := hN _ (.inr rfl)
      exact ⟨N, hN _ (.inl rfl), h.1, h.2.1⟩
    obtain ⟨a, ha, ha'⟩ := hpair hY
    obtain ⟨b, hb, hb'⟩ := hpair hY'
    obtain ⟨p, hp⟩ := exists_walk_carries hP hS rfl hbelow
      (Q := {(Subtype.val '' C.1, s)}) ⟨_, rfl⟩ (a := a) (fun q hq => (show q = _ from hq) ▸ ha)
      (b := b) fun q hq => (show q = _ from hq) ▸ hb
    exact exists_walk_link hP hk p
      (fun x hx => ⟨(hp x hx _ rfl).1, (hp x hx _ rfl).2.1⟩) ha' hY.ne.symm hb' hY'.ne.symm
  refine { toHasParallelLinks := hasParallelLinks hC hU hP (by omega), exists_third := ?_,
           link := hlink, common_link := ?_, triangle := ?_ }
  · intro C D h
    have h' := compatGraph_adj.1 h
    obtain ⟨Y, hY⟩ := exists_compat_forall hC hU hP
      (Q := {Subtype.val '' C.1, Subtype.val '' D.1}) ((finite_singleton _).insert _)
      (by rintro c (rfl | rfl) <;> exact hin _) (pairwise_pair.2 fun _ => ⟨h', h'.symm⟩)
      (lt_of_le_of_lt (ncard_insert_le _ _) (by rw [ncard_singleton]; omega))
    exact ⟨Y, compatGraph_adj.2 (hY _ (.inl rfl)), compatGraph_adj.2 (hY _ (.inr rfl)).symm⟩
  · intro C D _ hPar Y Y' hY hYD hY' hY'D
    obtain ⟨w, hw⟩ := hlink C Y Y' hY hY'
    obtain ⟨φ, hφ⟩ := hPar
    have hoff : ∀ {A}, (compatGraph U).Adj C A → (compatGraph U).Adj A D →
        Disjoint (Subtype.val '' A.1) (closedStrip φ) := fun hA hAD =>
      hφ.disjoint_closedStrip (hin _) (compatGraph_adj.1 hA) (compatGraph_adj.1 hAD).1
    obtain ⟨e, he, hec, hefix, hoff'⟩ := hφ.exists_push
      (Z := Subtype.val '' Y.1 ∪ Subtype.val '' Y'.1)
      (z := ⋃ A ∈ {A | A ∈ w.support}, Subtype.val '' A.1)
      ((hin Y).isSimpleClosedCurve.isCompact.isClosed.union
        (hin Y').isSimpleClosedCurve.isCompact.isClosed)
      ((hoff hY hYD).union_left (hoff hY' hY'D))
      (w.support.finite_toSet.isCompact_biUnion fun A _ => (hin A).isSimpleClosedCurve.isCompact)
      (disjoint_iUnion₂_left.2 fun A hA => (compatGraph_adj.1 (hw A hA)).1.symm)
    refine ⟨(w.map (compatMap e he)).copy
      (compatMap_eq e he fun x hx => hefix x (mem_union_left _ hx))
      (compatMap_eq e he fun x hx => hefix x (mem_union_right _ hx)), fun Z hZ => ?_⟩
    obtain ⟨A, hA, rfl⟩ : ∃ A ∈ w.support, compatMap e he A = Z := by
      rw [support_copy] at hZ
      rw [Walk.support_map] at hZ
      exact List.mem_map.1 hZ
    have hCA : (compatGraph U).Adj C (compatMap e he A) := by
      have := (compatMap e he).map_adj (hw A hA)
      rwa [compatMap_eq e he hec] at this
    refine ⟨hCA, compatGraph_adj.2 (compat_of_isParallelIn ⟨φ, hφ⟩ (hin _)
      (compatGraph_adj.1 hCA) ?_).symm⟩
    show Disjoint (Subtype.val '' (restrictHomeo e he '' A.1)) _
    rw [image_restrictHomeo]
    exact (hoff'.mono_left (image_mono
      (subset_biUnion_of_mem (s := {A | A ∈ w.support}) (show A ∈ {A | A ∈ w.support} from
        hA)))).mono_right
        hφ.subset_closedStrip.2
  · intro C D F hCD hDF hFC hPD hPF
    obtain ⟨Y, hY⟩ := (hasParallelLinks hC hU hP (by omega)).exists_nbr C
    have hdis : ∀ {A B}, (CurveComplex.literalGraph ↥U).Adj A B →
        Disjoint (Subtype.val '' A.1) (Subtype.val '' B.1) :=
      fun h => (disjoint_image_iff Subtype.val_injective).2 h.2
    obtain ⟨y, hy, h1, h2, h3⟩ := exists_compat_triple (hin D) (hin F) hPD hPF (hdis hCD)
      (hdis hFC).symm (hdis hDF) (hin Y) (compatGraph_adj.1 hY)
    rw [← image_val_preimage hy.1] at h1 h2 h3
    exact ⟨hy.vertex, compatGraph_adj.2 h1, compatGraph_adj.2 h2, compatGraph_adj.2 h3⟩

end

/-- **The nerves of the pieces**, given completion and the curve complexes. -/
theorem hasNerve (hS : IsOfType S g n 0) (hP : IsPieceCount X) (hC : HasCompletion X)
    (hK : HasCurveComplex X) : HasNerve X := by
  intro U M hU hbelow
  have hex : ∀ C : {C : Set U // IsEssentialCurve C}, ∃ p, ∃ N : Rel U M,
      Carries U N.1 (Subtype.val '' C.1, p) := fun C => by
    have hc := isInnerCurve_image_val C.2
    obtain ⟨p, hp⟩ := hc.isSimpleClosedCurve.isConnected.nonempty
    obtain ⟨N, hN⟩ := hC U M hU {(Subtype.val '' C.1, p)} (finite_singleton _)
      (by rintro _ rfl; exact ⟨hc, hp⟩) (pairwise_singleton _ _)
    exact ⟨p, N, hN _ rfl⟩
  choose p hp using hex
  let π : PointedCurve U M → {C : Set U // IsEssentialCurve C} := fun q =>
    (isInnerCurve_pointedCurve q).vertex
  let σ : {C : Set U // IsEssentialCurve C} → PointedCurve U M := fun C =>
    ⟨(Subtype.val '' C.1, p C), hp C⟩
  have hB : FlagWalks.IsBlowUp (curveNerve U M) (compatGraph U) π σ := by
    refine ⟨fun q r => ?_, fun C => Subtype.ext (preimage_image_eq C.1 Subtype.val_injective)⟩
    rw [curveNerve_adj_iff hC hU, compatGraph_adj]
    show _ ↔ Compat U (Subtype.val '' (Subtype.val ⁻¹' q.1.1))
      (Subtype.val '' (Subtype.val ⁻¹' r.1.1))
    rw [image_val_preimage (isInnerCurve_pointedCurve q).1,
      image_val_preimage (isInnerCurve_pointedCurve r).1]
  refine ⟨fun hk => FlagWalks.blowUp_connected hB (hasParallelLinks hC hU hP hk)
    ((hK U M hU).1 hk), fun hk q w => ?_⟩
  exact (FlagWalks.blowUp_walkHomotopic_nil hB (hasConnectedLinks hC hU hP hS hbelow hk)
    ((hK U M hU).2 hk) w).mono (triangleCells_subset_nerveCells hC hU)

end BordismPresentation.Markings
