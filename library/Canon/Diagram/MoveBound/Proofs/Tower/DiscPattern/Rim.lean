/-
The rim of a cut piece read as a closed polygon in its part of the boundary.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.Polygon
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.Tour
import Canon.Lemmas.NormalSurfaces.Knottedness.Components
import Canon.Other.Proofs.Lemmas.Manifold.PL.RimPush

/-!
# The disc of a cut piece with an essential rim

Let the rim of a simply connected piece lie in a part of the boundary that meets each polygon in
a convex set, and only polygons of lakes, and be essential there.  The arcs of the tour are the
boundary of a disc in the pattern of the piece, and the straight polygon through their ends is
essential, as it is homotopic to the rim polygon by polygon.

## Main results

* `LowDimensionalTopology.Tower.IsPlacedCut.exists_rimParam`: the rim followed by the tour.
* `LowDimensionalTopology.Tower.IsPlacedCut.exists_rimPattern`: the disc.
-/

open Set Real Canon NormalSurfaces.Knottedness PatternedComplex StateCircles Function

noncomputable section

namespace LowDimensionalTopology.Tower.IsPlacedCut

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : PatternedComplex} {pos : Fin Q.size → E} {K : Geometry.SimplicialComplex ℝ E}
  {h : E → ℝ} {D R : Set E} {B : Fin Q.size → Prop} (C : IsPlacedCut Q pos K h D)
  {τ a : Finset E} {d : Fin Q.size} {p : Point C.count}
  (hcap : ∀ d, Q.kind d = .cap → C.count d = 0)
  (hrim : D ∩ plBoundary 3 K.space ⊆ R)
  (hB : ∀ d, Q.kind d ≠ .glued → (Tower.facet Q pos d ∩ R).Nonempty → Q.kind d = .lake ∧ B d)
  {Y : Type*} [TopologicalSpace Y] (ρ : C(R, Y))

include C

/-- The cell of a rim link is in the rim. -/
theorem zeroCell_subset_rim (hτ : τ ∈ C.rimLinks) :
    zeroCell K h τ ⊆ D ∩ plBoundary 3 K.space :=
  C.inter_plBoundary_eq ▸ subset_biUnion_of_mem (u := fun τ => zeroCell K h τ) hτ

include hrim in
/-- A link off the glued regions puts its nodes in the given part. -/
theorem zeroPoint_mem_inter (hτ : τ ∈ C.links (Tower.facet Q pos d)) (hk : Q.kind d ≠ .glued)
    (ha : a ∈ C.piece.faces) (haτ : a ⊆ τ) :
    zeroPoint K h a ∈ Tower.facet Q pos d ∩ R :=
  ⟨mem_facet_of_subset ((Finset.coe_subset.2 haτ).trans (C.mem_links.1 hτ).2.2)
      (C.zeroPoint_spec ha).1,
    hrim (C.zeroCell_subset_rim (C.mem_rimLinks_of_facet hτ hk)
      (zeroCell_mono haτ (C.zeroPoint_spec ha).2.1))⟩

include hrim in
/-- A point off the glued regions is in the given part. -/
theorem node_zero_mem_inter (p : Point C.count) (hk : Q.kind p.1 ≠ .glued) :
    zeroPoint K h (C.node p) ∈ Tower.facet Q pos p.1 ∩ R := by
  obtain ⟨τ, hτ, hpτ, -⟩ := C.exists_link_at p
  exact C.zeroPoint_mem_inter hrim (C.mem_arcLinks.1 hτ).1 hk
    (C.mem_nodes.1 (C.node_spec p).1).1 hpτ

include hrim hB in
/-- The caps are not met. -/
theorem count_eq_zero_of_cap : ∀ d, Q.kind d = .cap → C.count d = 0 := fun d hd => by
  by_contra hne
  have hk : Q.kind d ≠ .glued := by rw [hd]; decide
  have := (hB d hk ⟨_, C.node_zero_mem_inter hrim ⟨d, ⟨0, Nat.pos_of_ne_zero hne⟩⟩ hk⟩).1
  rw [hd] at this
  exact absurd this (by decide)

include hrim hB in
/-- A rim that is not null-homotopic in the given part passes a point of a lake. -/
theorem exists_lakePoint (hconv : ∀ d, Q.kind d = .lake → Convex ℝ (Tower.facet Q pos d ∩ R))
    (hconn : IsPreconnected (D ∩ plBoundary 3 K.space))
    (hne : (D ∩ plBoundary 3 K.space).Nonempty)
    (hess : ¬ (ρ.comp (⟨inclusion hrim, continuous_inclusion hrim⟩ :
      C(↥(D ∩ plBoundary 3 K.space), R))).Nullhomotopic) :
    ∃ p : Point C.count, Q.kind p.1 = .lake := by
  classical
  by_contra! hno
  obtain ⟨y, hy⟩ := hne
  obtain ⟨τ₀, hτ₀, hy₀⟩ := mem_iUnion₂.1 (C.inter_plBoundary_eq.subset hy)
  obtain ⟨d, hk, hd⟩ := C.exists_facet_of_mem_rimLinks hτ₀
  have hyd : y ∈ Tower.facet Q pos d ∩ R :=
    ⟨convexHull_min (C.mem_links.1 hd).2.2 (convex_convexHull ℝ _) hy₀.1, hrim hy⟩
  have hlake := (hB d hk ⟨y, hyd⟩).1
  have hall : ∀ τ ∈ C.rimLinks, τ ∈ C.links (Tower.facet Q pos d) := by
    refine C.rimLinks_induction hconn (fun τ hτ u hu a ha ha₂ haτ hau hτA => ?_) hτ₀ hd
    have haA := C.mem_nodes_of_link hτA haτ ha₂ (C.piece.mem_faces.1 ha).2.1
    have hr : ¬ IsRimNode Q pos d a := fun hr => by
      obtain ⟨p, hp, -⟩ := C.exists_point haA hr
      exact hno p ((Q.kind_eq_of_sameRegion hp).trans hlake)
    have hlA : ∀ σ ∈ (C.links (Tower.facet Q pos d)).filter (a ⊆ ·),
        σ ∈ C.rimLinks.filter (a ⊆ ·) := fun σ hσ => Finset.mem_filter.2
      ⟨C.mem_rimLinks_of_facet (Finset.mem_filter.1 hσ).1 hk, (Finset.mem_filter.1 hσ).2⟩
    have heq := Finset.eq_of_subset_of_card_le hlA (by
      rw [C.card_linksAt_inner haA hr, C.card_rimLinks_at hτ haτ ha₂ (C.piece.mem_faces.1 ha).2.1])
    exact (Finset.mem_filter.1 (heq ▸ Finset.mem_filter.2 ⟨hu, hau⟩ :
      u ∈ (C.links (Tower.facet Q pos d)).filter (a ⊆ ·))).1
  refine hess ⟨ρ ⟨y, hrim hy⟩, (ContinuousMap.Homotopic.refl ρ).comp
    (homotopic_of_segment _ (ContinuousMap.const _ ⟨y, hrim hy⟩) fun z =>
      ((hconv d hlake).segment_subset ?_ hyd).trans inter_subset_right)⟩
  obtain ⟨u, hu, hzu⟩ := mem_iUnion₂.1 (C.inter_plBoundary_eq.subset z.2)
  exact ⟨convexHull_min (C.mem_links.1 (hall u hu)).2.2 (convex_convexHull ℝ _) hzu.1, hrim z.2⟩

include hcap in
/-- Along the arc the tour comes to the mate. -/
theorem node_tour (hp : Q.kind p.1 = .lake) : C.node (C.tour p) = C.node (C.arcFun p) :=
  (C.mate_spec hcap ((C.kind_arcFun p).trans hp)).2.2.1

include hcap in
/-- The tour meets a crossed edge once in each round. -/
theorem mod_eq_of_node_eq (hp : Q.kind p.1 = .lake) {i k : ℕ}
    (he : C.node (C.tour^[i] p) = C.node (C.tour^[k] p)) :
    i % minimalPeriod C.tour p = k % minimalPeriod C.tour p := by
  have hN := C.minimalPeriod_tour_pos hcap p
  have hk := C.kind_iterate_tour hcap hp
  set N := minimalPeriod C.tour p
  refine iterate_injOn_Iio_minimalPeriod (f := C.tour) (x := p) (Nat.mod_lt i hN)
    (Nat.mod_lt k hN) ?_
  show C.tour^[i % N] p = C.tour^[k % N] p
  rw [iterate_mod_minimalPeriod_eq, iterate_mod_minimalPeriod_eq]
  refine ((C.eq_or_eq_mate hcap (hk i) (hk k) he.symm).resolve_right fun e => ?_).symm
  refine C.iterate_tour_ne_arcFun_iterate hcap hp k (i + (N - 1)) (e.trans ?_)
  have h1 : C.tour (C.tour^[i + (N - 1)] p) = C.tour^[i] p := by
    rw [← iterate_succ_apply' C.tour, Nat.succ_eq_add_one,
      show i + (N - 1) + 1 = i + N by omega, iterate_add_apply, iterate_minimalPeriod]
  rw [← h1]
  exact C.mate_involutive hcap _

include hcap in
/-- The tour passes an arc once in each round. -/
theorem mod_eq_of_mem_arcLinks (hp : Q.kind p.1 = .lake) {i k : ℕ}
    (hi : τ ∈ C.arcLinks (C.tour^[i] p)) (hk' : τ ∈ C.arcLinks (C.tour^[k] p)) :
    i % minimalPeriod C.tour p = k % minimalPeriod C.tour p := by
  have hk : Q.kind (C.tour^[i] p).1 = .lake := C.kind_iterate_tour hcap hp i
  refine C.mod_eq_of_node_eq hcap hp (congrArg C.node ?_).symm
  rcases (C.eq_cases_of_mem_arcLinks hi hk').2 with (e | e) | e | e
  · exact e
  · exact absurd e (C.iterate_tour_ne_arcFun_iterate hcap hp k i)
  · rwa [C.reversePoint_glue_eq_self (by rw [hk]; decide)] at e
  · rw [C.reversePoint_glue_eq_self (by rw [C.kind_arcFun, hk]; decide)] at e
    exact absurd e (C.iterate_tour_ne_arcFun_iterate hcap hp k i)

include hcap in
/-- **The rim is followed by the tour**, each arc in one turn's equal share. -/
theorem exists_rimParam (hconn : IsPreconnected (D ∩ plBoundary 3 K.space))
    (hp : Q.kind p.1 = .lake) :
    ∃ ψ : C(↥(D ∩ plBoundary 3 K.space), Circle), ∀ y, ∃ i : ℕ, ∃ t ∈ Icc (0 : ℝ) 1,
      ψ y = Circle.exp (2 * π * ((i + t) / minimalPeriod C.tour p)) ∧
        (y : E) ∈ Tower.facet Q pos (C.tour^[i] p).1 := by
  classical
  set N := minimalPeriod C.tour p
  have hN : 0 < N := C.minimalPeriod_tour_pos hcap p
  have hk : ∀ i, Q.kind (C.tour^[i] p).1 = .lake := C.kind_iterate_tour hcap hp
  let T : ℝ → Circle := fun s => Circle.exp (2 * π * (s / N))
  have hT : ∀ {i j : ℕ}, i % N = j % N → T i = T j := fun {i j} e => by
    have h1 := circleExp_turn_congr hN i 0
    have h2 := circleExp_turn_congr hN j 0
    rw [e] at h1
    simpa [T] using h1.trans h2.symm
  have hnext : ∀ i, C.node (C.tour^[i + 1] p) = C.node (C.arcFun (C.tour^[i] p)) := fun i => by
    rw [iterate_succ_apply']
    exact C.node_tour hcap (hk i)
  -- the values at the nodes
  let W : Finset E → Circle := fun a =>
    if ha : ∃ k : ℕ, C.node (C.tour^[k] p) = a then T ha.choose
    else if ha : ∃ k : ℕ, ∃ v ∈ C.arcLinks (C.tour^[k] p), a ⊆ v then T ha.choose else 1
  have hWk : ∀ k : ℕ, W (C.node (C.tour^[k] p)) = T k := fun k => by
    have hex : ∃ k' : ℕ, C.node (C.tour^[k'] p) = C.node (C.tour^[k] p) := ⟨k, rfl⟩
    simp only [W, dif_pos hex]
    exact hT (C.mod_eq_of_node_eq hcap hp hex.choose_spec)
  let c : ℕ → Finset E → ℕ := fun i a =>
    if a = C.node (C.arcFun (C.tour^[i] p)) then 1 else 0
  have hW : ∀ i, ∀ u ∈ C.arcLinks (C.tour^[i] p), ∀ a ∈ C.nodes
      (Tower.facet Q pos (C.tour^[i] p).1), a ⊆ u → T (i + c i a : ℕ) = W a := by
    intro i u hu a ha hau
    by_cases hend : a = C.node (C.arcFun (C.tour^[i] p))
    · simp only [c, if_pos hend]
      rw [hend, ← hnext, hWk]
    simp only [c, if_neg hend, Nat.add_zero]
    obtain ⟨hua, b, hb, hbu, hj⟩ := C.mem_arcLinks.1 hu
    have hpa := hj.trans (C.joined_of_link hua hbu hau hb ha)
    set A := Tower.facet Q pos (C.tour^[i] p).1
    have hrimNode : IsRimNode Q pos (C.tour^[i] p).1 a → a = C.node (C.tour^[i] p) := fun hr => by
      obtain ⟨z, hz, rfl⟩ := C.exists_point ha hr
      by_cases hzi : z = C.tour^[i] p
      · rw [hzi]
      · exact absurd (congrArg C.node (C.eq_arcFun hz hzi hpa)) hend
    by_cases hr : IsRimNode Q pos (C.tour^[i] p).1 a
    · rw [hrimNode hr, hWk]
    obtain ⟨haP, ha₂, -⟩ := C.mem_nodes.1 ha
    have hnoK : ¬ ∃ k : ℕ, C.node (C.tour^[k] p) = a := by
      rintro ⟨k, rfl⟩
      have hin := C.mem_interior_of_not_rim ha hr
      have hkk : zeroPoint K h (C.node (C.tour^[k] p)) ∈
          Tower.facet Q pos (C.tour^[k] p).1 :=
        mem_facet_of_subset (C.mem_nodes.1 (C.node_mem _ (Equiv.Perm.SameCycle.refl _ _))).2.2
          (C.zeroPoint_spec haP).1
      rcases C.placed.region_of_mem_inner _ _ ⟨_, hin, hkk⟩ with hs | ⟨hg, -⟩
      · exact hr (C.isRimNode_node _ hs)
      · rw [hk] at hg
        exact absurd hg (by decide)
    have hex : ∃ k : ℕ, ∃ v ∈ C.arcLinks (C.tour^[k] p), a ⊆ v := ⟨i, u, hu, hau⟩
    obtain ⟨v, hv, hav⟩ := hex.choose_spec
    simp only [W, dif_neg hnoK, dif_pos hex]
    refine hT (C.mod_eq_of_mem_arcLinks hcap hp ?_ hv)
    have heq := Finset.eq_of_subset_of_card_le
      (fun σ hσ => Finset.mem_filter.2 ⟨C.mem_rimLinks_of_facet (Finset.mem_filter.1 hσ).1
        (by rw [hk]; decide), (Finset.mem_filter.1 hσ).2⟩ :
          (C.links A).filter (a ⊆ ·) ⊆ C.rimLinks.filter (a ⊆ ·))
      (by rw [C.card_linksAt_inner ha hr, C.card_rimLinks_at
        (C.arcLinks_subset_rimLinks (hk i) hu) hau ha₂ (C.piece.mem_faces.1 haP).2.1])
    exact C.mem_arcLinks.2 ⟨(Finset.mem_filter.1 (heq ▸ Finset.mem_filter.2
      ⟨C.arcLinks_subset_rimLinks (hk _) hv, hav⟩ : v ∈ (C.links A).filter (a ⊆ ·))).1,
      a, ha, hav, hpa⟩
  -- the time on each link
  have hlink : ∀ u ∈ C.rimLinks, ∃ (i : ℕ) (L : E → ℝ), Continuous L ∧
      (∀ y ∈ zeroCell K h u, L y ∈ Icc (i : ℝ) (i + 1) ∧
        y ∈ Tower.facet Q pos (C.tour^[i] p).1) ∧
      ∀ a ∈ C.piece.faces, a.card = 2 → a ⊆ u → T (L (zeroPoint K h a)) = W a := by
    intro u hu
    obtain ⟨i, hi⟩ := C.exists_tour_mem_arcLinks hcap hconn hp u hu
    obtain ⟨hua, -⟩ := C.mem_arcLinks.1 hi
    obtain ⟨huP, hu3, huA⟩ := C.mem_links.1 hua
    obtain ⟨a, b, hab, hau, hbu, ha, hb, hall⟩ := C.exists_nodes_of_link hua
    obtain ⟨haP, ha₂, -⟩ := C.mem_nodes.1 ha
    obtain ⟨hbP, hb₂, -⟩ := C.mem_nodes.1 hb
    obtain ⟨f, hf⟩ := SeparatingDual.exists_eq_one (R := ℝ)
      (sub_ne_zero.2 fun e => hab (C.eq_of_zeroPoint_eq haP hbP e.symm) :
        zeroPoint K h b - zeroPoint K h a ≠ 0)
    refine ⟨i, fun y => i + c i a + f (y - zeroPoint K h a) * ((c i b : ℝ) - c i a),
      by fun_prop, fun y hy => ⟨?_, convexHull_min huA (convex_convexHull ℝ _) hy.1⟩,
      fun e he he₂ heu => ?_⟩
    · obtain ⟨r, s, hr, hs, hrs, rfl⟩ :=
        C.zeroCell_subset_segment huP hu3 haP hbP ha₂ hb₂ hau hbu hab hy
      have hfy : f (r • zeroPoint K h a + s • zeroPoint K h b - zeroPoint K h a) = s := by
        rw [show r • zeroPoint K h a + s • zeroPoint K h b - zeroPoint K h a =
          s • (zeroPoint K h b - zeroPoint K h a) by rw [← sub_eq_of_eq_add' hrs.symm]; module,
          map_smul, hf, smul_eq_mul, mul_one]
      have h01 : ∀ x, (c i x : ℝ) = 0 ∨ (c i x : ℝ) = 1 := fun x => by
        simp only [c]; split_ifs <;> simp
      beta_reduce
      rw [hfy]
      rcases h01 a with e₁ | e₁ <;> rcases h01 b with e₂ | e₂ <;> rw [e₁, e₂] <;>
        constructor <;> nlinarith
    · rcases hall e (C.mem_nodes_of_link hua heu he₂ (C.piece.mem_faces.1 he).2.1) heu
        with rfl | rfl
      · rw [← hW i u hi e ha hau]
        simp
      · rw [← hW i u hi e hb hbu]
        simp [hf]
  choose idx L hLc hLy hLn using hlink
  let G : E → Circle := fun y =>
    if hy : ∃ u ∈ C.rimLinks, y ∈ zeroCell K h u then T (L hy.choose hy.choose_spec.1 y) else 1
  have hG : ∀ u (hu : u ∈ C.rimLinks), ∀ y ∈ zeroCell K h u, G y = T (L u hu y) := by
    intro u hu y hy
    have hex : ∃ u ∈ C.rimLinks, y ∈ zeroCell K h u := ⟨u, hu, hy⟩
    simp only [G, dif_pos hex]
    obtain ⟨h1, h2⟩ := hex.choose_spec
    rcases C.eq_or_exists_node h1 hu h2 hy with e | ⟨a, ha, ha₂, hav, hau, rfl⟩
    · simp only [e]
    · rw [hLn _ h1 a ha ha₂ hav, hLn _ hu a ha ha₂ hau]
  have hTc : Continuous T := by fun_prop
  have hGc : ContinuousOn G (⋃ u : C.rimLinks, zeroCell K h u.1) :=
    (locallyFinite_of_finite fun u : C.rimLinks => zeroCell K h u.1).continuousOn_iUnion
      (fun u => isClosed_zeroCell C.piece.finite
        (C.piece.mem_faces.1 (C.mem_rimLinks.1 u.2).1).1)
      fun u => (hTc.comp (hLc u.1 u.2)).continuousOn.congr fun y hy => hG u.1 u.2 y hy
  have hsub : D ∩ plBoundary 3 K.space ⊆ ⋃ u : C.rimLinks, zeroCell K h u.1 := fun y hy => by
    obtain ⟨u, hu, hyu⟩ := mem_iUnion₂.1 (C.inter_plBoundary_eq.subset hy)
    exact mem_iUnion.2 ⟨⟨u, hu⟩, hyu⟩
  refine ⟨⟨_, continuousOn_iff_continuous_domRestrict.1 (hGc.mono hsub)⟩, fun y => ?_⟩
  obtain ⟨u, hu, hyu⟩ := mem_iUnion₂.1 (C.inter_plBoundary_eq.subset y.2)
  obtain ⟨hI, hA⟩ := hLy u hu y hyu
  refine ⟨idx u hu, L u hu y - idx u hu, ⟨by linarith [hI.1], by linarith [hI.2]⟩, ?_, hA⟩
  show G y = _
  rw [hG u hu y hyu, add_sub_cancel]

include hrim hB in
/-- **The disc of a cut piece with an essential rim.** -/
theorem exists_rimPattern [SimplyConnectedSpace D] [LocallyPathConnectedSpace D]
    (hconv : ∀ d, Q.kind d = .lake → Convex ℝ (Tower.facet Q pos d ∩ R))
    (hconn : IsPreconnected (D ∩ plBoundary 3 K.space))
    (hne : (D ∩ plBoundary 3 K.space).Nonempty)
    (hess : ¬ (ρ.comp (⟨inclusion hrim, continuous_inclusion hrim⟩ :
      C(↥(D ∩ plBoundary 3 K.space), R))).Nullhomotopic) :
    ∃ (P : Q.Pattern) (x : Point P.count → E) (n : ℕ) (r : ℕ → Point P.count) (g : C(Circle, R)),
      P.IsDisc ∧ 0 < n ∧ (∀ d, P.count d ≤ C.count d) ∧
      (∀ p : Point P.count,
        x p ∈ openEdge Q pos p.1 ∧ x (P.flipPoint p) = x p ∧ x (P.gluePoint p) = x p) ∧
      (∀ p : Point P.count, Q.kind p.1 = .lake → B p.1) ∧
      (∀ i, r (i + n) = r i ∧ Q.kind (r i).1 = .lake ∧ x (r (i + 1)) = x (P.arc (r i)) ∧
        r (i + 1) ≠ P.arc (r i) ∧ circleSetoid P.flipPoint P.gluePoint (P.arc (r i)) (r (i + 1))) ∧
      (∀ p : Point P.count, Q.kind p.1 = .lake → ∃ i, p = r i ∨ p = P.arc (r i)) ∧
      (∀ i : ℕ, ∀ t ∈ Icc (0 : ℝ) 1, (g (Circle.exp (2 * π * ((i + t) / n))) : E) =
        (1 - t) • x (r i) + t • x (P.arc (r i))) ∧
      ¬ (ρ.comp g).Nullhomotopic := by
  classical
  have hcap := C.count_eq_zero_of_cap hrim hB
  obtain ⟨p₀, hp₀⟩ := C.exists_lakePoint hrim hB ρ hconv hconn hne hess
  set n := minimalPeriod C.tour p₀
  have hn : 0 < n := C.minimalPeriod_tour_pos hcap p₀
  have hk : ∀ i, Q.kind (C.tour^[i] p₀).1 = .lake := C.kind_iterate_tour hcap hp₀
  set P := C.pattern hcap
  set keep : Point C.count → Prop := fun q =>
    Relation.EqvGen (fun x y => y = P.arc x ∨ y = P.flipPoint x ∨ y = P.gluePoint x) p₀ q
  have hpart : P.IsPartition keep := Pattern.isPartition_component (P := P) p₀
  have hkeep : ∀ i, keep (C.tour^[i] p₀) := fun i => by
    induction i with
    | zero => exact .refl _
    | succ i ih =>
      rw [iterate_succ_apply']
      exact (iff_of_eq (circleSetoid_le (r := Setoid.ker keep)
        (fun z => propext (hpart.flip z).symm) (fun z => propext (hpart.glue z).symm)
        (C.mate_spec hcap ((C.kind_arcFun _).trans (hk i))).2.2.2)).1 ((hpart.arc _).2 ih)
  choose r hr using fun i => Pattern.exists_oldPoint keep (hkeep i)
  let x : Point (Pattern.part hpart).count → E := fun q =>
    zeroPoint K h (C.node (Pattern.oldPoint keep q))
  have hrk : ∀ i, Q.kind (r i).1 = .lake := fun i =>
    (congrArg (fun z : Point C.count => Q.kind z.1) (hr i)).trans (hk i)
  have harc : ∀ i, Pattern.oldPoint keep ((Pattern.part hpart).arc (r i)) =
      C.arcFun (C.tour^[i] p₀) := fun i =>
    (Pattern.oldPoint_partArc hpart (r i)).trans (congrArg C.arcFun (hr i))
  have hnext : ∀ i, x (r (i + 1)) = x ((Pattern.part hpart).arc (r i)) := fun i => by
    simp only [x]
    rw [hr, harc, iterate_succ_apply', C.node_tour hcap (hk i)]
  have hmemR : ∀ i, x (r i) ∈ Tower.facet Q pos (C.tour^[i] p₀).1 ∩ R ∧
      x (r (i + 1)) ∈ Tower.facet Q pos (C.tour^[i] p₀).1 ∩ R := fun i => by
    refine ⟨?_, ?_⟩
    · simp only [x, hr]
      exact C.node_zero_mem_inter hrim _ (by rw [hk]; decide)
    · rw [hnext]
      simp only [x, harc]
      rw [facet_congr (C.arcFun_spec (C.tour^[i] p₀)).1]
      exact C.node_zero_mem_inter hrim _ (by rw [C.kind_arcFun, hk]; decide)
  have hper : ∀ i, r (i + n) = r i := fun i => Pattern.oldPoint_injective keep (by
    rw [hr, hr, iterate_add_apply, iterate_minimalPeriod])
  have hmate : ∀ i, r (i + 1) ≠ (Pattern.part hpart).arc (r i) ∧ circleSetoid
      (Pattern.part hpart).flipPoint (Pattern.part hpart).gluePoint
        ((Pattern.part hpart).arc (r i)) (r (i + 1)) := fun i => by
    set T := Pattern.part hpart
    set z := T.arc (r i)
    have hz : Q.kind z.1 = .lake := (congrArg (fun w : Point C.count => Q.kind w.1) (harc i)).trans
      ((C.kind_arcFun _).trans (hk i))
    obtain ⟨y, ⟨hyz, hy, hc⟩, -⟩ := existsUnique_other_fixed T.flipPoint_flipPoint
      T.flipPoint_ne T.gluePoint_gluePoint (x := z) (T.gluePoint_eq_self (by rw [hz]; decide))
    have hy' : Q.kind y.1 = .lake := C.kind_eq_lake hcap (q := Pattern.oldPoint keep y) fun hk' =>
      (Q.glue_ne_iff y.1).2 hk' ((fst_reversePoint _ _ _).symm.trans (congrArg Sigma.fst hy))
    have hnode : C.node (Pattern.oldPoint keep y) = C.node (Pattern.oldPoint keep z) :=
      (circleSetoid_le (r := Setoid.ker fun w => C.node (Pattern.oldPoint keep w))
        (fun w => ((congrArg C.node (Pattern.oldPoint_flipPoint hpart w)).trans
          (C.node_flip _)).symm)
        (fun w => ((congrArg C.node (Pattern.oldPoint_gluePoint hpart w)).trans
          (C.node_glue _)).symm) hc).symm
    rcases C.eq_or_eq_mate hcap ((C.kind_arcFun _).trans (hk i)) hy'
        (hnode.trans (congrArg C.node (harc i))) with e | e
    · exact absurd (Pattern.oldPoint_injective keep (e.trans (harc i).symm)) hyz
    · have hyr : y = r (i + 1) := Pattern.oldPoint_injective keep (e.trans (by
        rw [hr, iterate_succ_apply']
        rfl))
      exact ⟨fun e' => hyz (hyr.trans e'), hyr ▸ hc⟩
  obtain ⟨g, hg⟩ := exists_polygonLoop (R := R) hn (A := fun i => x (r i))
    (fun i => congrArg x (hper i))
    fun i => ((hconv _ (hk i)).segment_subset (hmemR i).1 (hmemR i).2).trans inter_subset_right
  refine ⟨Pattern.part hpart, x, n, r, g,
    ((C.isExact_pattern hcap).part hpart).isDisc (Pattern.isConnected_component (P := P) p₀)
      ⟨r 0, hrk 0⟩, hn,
    fun d => (Finset.card_le_univ (Pattern.keptNumbers keep d)).trans (Fintype.card_fin _).le,
    fun q => ⟨?_, ?_, ?_⟩,
    fun q hq => have hne' : Q.kind q.1 ≠ .glued := by rw [hq]; decide
      (hB q.1 hne' ⟨_, C.node_zero_mem_inter hrim (Pattern.oldPoint keep q) hne'⟩).2,
    fun i => ⟨hper i, hrk i, hnext i, hmate i⟩, fun q hq => ?_,
    fun i t ht => by rw [hg i t ht, hnext], fun hnull => ?_⟩
  · exact C.zeroPoint_mem_openEdge (C.node_spec (Pattern.oldPoint keep q)).1
  · exact congrArg (zeroPoint K h) ((congrArg C.node (Pattern.oldPoint_flipPoint hpart q)).trans
      (C.node_flip _))
  · exact congrArg (zeroPoint K h) ((congrArg C.node (Pattern.oldPoint_gluePoint hpart q)).trans
      (C.node_glue _))
  · obtain ⟨i, e | e⟩ := C.exists_tour_eq hcap hconn hp₀ (q := Pattern.oldPoint keep q) hq
    · exact ⟨i, .inl (Pattern.oldPoint_injective keep (e.trans (hr i).symm))⟩
    · exact ⟨i, .inr (Pattern.oldPoint_injective keep (e.trans (harc i).symm))⟩
  obtain ⟨ψ, hψ⟩ := C.exists_rimParam hcap hconn hp₀
  obtain ⟨y₀, hy₀⟩ := hnull.comp_left ψ
  refine hess ⟨y₀, ((ContinuousMap.Homotopic.refl ρ).comp
    (homotopic_of_segment _ (g.comp ψ) fun y => ?_)).trans hy₀⟩
  obtain ⟨i, t, ht, he, hyA⟩ := hψ y
  refine ((hconv _ (hk i)).segment_subset ⟨hyA, hrim y.2⟩ ⟨?_, (g.comp ψ y).2⟩).trans
    inter_subset_right
  show (g (ψ y) : E) ∈ _
  rw [he, hg i t ht]
  exact (convex_convexHull ℝ _).segment_subset (hmemR i).1.1 (hmemR i).2.1
    ⟨_, _, by linarith [ht.2], ht.1, sub_add_cancel _ _, rfl⟩

end LowDimensionalTopology.Tower.IsPlacedCut
