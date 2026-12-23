/-
An arc in normal position runs through the faces from one side to another side.
-/
import Canon.Bridge.Proofs.MullerSkein.Bracelet.Homotopic.ArcCusps
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.ArcPartition

/-!
# The crossings of an arc in normal position

A simple path between points of edges that lies in each face along disjoint face arcs meets the
edges at finitely many times.  Between two successive ones it is one face arc, from its side to
another side, so it runs through the faces side by side and meets each edge as often as the edge
occurs in its list of sides.

## Main definitions

* `Export.IsNormalArc`: a simple path lying in each face along face arcs.

## Main results

* `Export.IsNormalArc.exists_crossesAlong`
-/

noncomputable section

open Set Filter Function
open scoped Topology

namespace Export

open Canon Canon.Skein

variable {S : Canon.MarkedSurface} (T : Canon.IdealTriangulation S)

/-- A simple path in the surface less the marked points with both ends on edges, which lies in
each face along disjoint face arcs. -/
structure IsNormalArc (γ : ℝ → S.carrier) : Prop where
  continuousOn : ContinuousOn γ (Icc 0 1)
  injOn : InjOn γ (Icc 0 1)
  notMem_marked : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∉ S.marked
  end_mem : γ 0 ∈ T.skeleton ∧ γ 1 ∈ T.skeleton
  exists_faceArcs : ∀ f, ∃ (N : ℕ) (u : Fin N → ℝ → EuclideanPlane), (∀ i, IsFaceArc (u i)) ∧
    Pairwise (Disjoint on fun i => u i '' Icc 0 1) ∧
    stdTriangle ∩ T.face f ⁻¹' (γ '' Icc 0 1) = ⋃ i, u i '' Icc 0 1

namespace IsNormalArc

variable {T} {γ : ℝ → S.carrier} {N : Fin T.numFaces → ℕ}
  {u : ∀ f, Fin (N f) → ℝ → EuclideanPlane}

/-- A point of the arc on the skeleton is the image of an end of a face arc. -/
lemma exists_end (h : IsNormalArc T γ) (hu : ∀ f k, IsFaceArc (u f k))
    (hcov : ∀ f, stdTriangle ∩ T.face f ⁻¹' (γ '' Icc 0 1) = ⋃ k, u f k '' Icc 0 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hs : γ t ∈ T.skeleton) :
    ∃ (f : Fin T.numFaces) (k : Fin (N f)) (b : Bool), T.face f (u f k (endTime b)) = γ t := by
  obtain ⟨e, he⟩ := mem_iUnion.1 (hs.resolve_left (h.notMem_marked t ht))
  obtain ⟨⟨f, m⟩, rfl⟩ := T.exists_side_eq e
  obtain ⟨z, hz, hzt⟩ := (T.face_side f m).surjOn he
  obtain ⟨l, s, hsI, rfl⟩ := mem_iUnion.1 ((hcov f).subset
    ⟨stdTriangleSide_subset m hz, show T.face f z ∈ γ '' Icc 0 1 from hzt ▸ mem_image_of_mem γ ht⟩)
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hsI with rfl | rfl | hs'
  · exact ⟨f, l, false, hzt⟩
  · exact ⟨f, l, true, hzt⟩
  · exact absurd ((hu f l).mapsTo hs') (stdTriangleSide_subset_boundary m hz).2

/-- The arc meets the skeleton finitely often. -/
lemma finite_crossings (h : IsNormalArc T γ) :
    {t | t ∈ Icc (0 : ℝ) 1 ∧ γ t ∈ T.skeleton}.Finite := by
  choose N u hu _ hcov using h.exists_faceArcs
  refine Set.Finite.of_finite_image ?_ (h.injOn.mono fun t ht => ht.1)
  refine (finite_range fun p : (Σ f, Fin (N f)) × Bool =>
    T.face p.1.1 (u p.1.1 p.1.2 (endTime p.2))).subset ?_
  rintro _ ⟨t, ⟨ht, hts⟩, rfl⟩
  obtain ⟨f, k, b, hk⟩ := h.exists_end hu hcov ht hts
  exact ⟨(⟨f, k⟩, b), hk⟩

/-- Between two successive crossings the arc is one face arc from a side to another side. -/
lemma exists_piece (h : IsNormalArc T γ) (hu : ∀ f k, IsFaceArc (u f k))
    (hd : ∀ f, Pairwise (Disjoint on fun k => u f k '' Icc 0 1))
    (hcov : ∀ f, stdTriangle ∩ T.face f ⁻¹' (γ '' Icc 0 1) = ⋃ k, u f k '' Icc 0 1) {a b : ℝ}
    (hab : a < b) (hI : Icc a b ⊆ Icc (0 : ℝ) 1) (ha : γ a ∈ T.skeleton) (hb : γ b ∈ T.skeleton)
    (hfree : ∀ x ∈ Ioo a b, γ x ∉ T.skeleton) :
    ∃ (f : Fin T.numFaces) (k : Fin (N f)) (m m' : Fin 3) (e : Bool),
      T.TurnsAcross γ a b (f, m) (f, m') ∧
      γ '' Icc a b = (fun s => T.face f (u f k s)) '' Icc 0 1 ∧
      u f k (endTime e) ∈ stdTriangleSide m ∧ T.face f (u f k (endTime e)) = γ a ∧
      u f k (endTime !e) ∈ stdTriangleSide m' ∧ T.face f (u f k (endTime !e)) = γ b := by
  have hγ : ContinuousOn γ (Icc a b) := h.continuousOn.mono hI
  have hpre : IsPreconnected (γ '' Ioo a b) :=
    isPreconnected_Ioo.image _ (hγ.mono Ioo_subset_Icc_self)
  obtain ⟨f, hin⟩ := T.exists_subset_openFace hpre ((nonempty_Ioo.2 hab).image _)
    (disjoint_left.2 fun y ⟨x, hx, e⟩ hy => hfree x hx (e ▸ hy))
  set q : Fin (N f) → ℝ → S.carrier := fun k s => T.face f (u f k s) with hqdef
  have hq : ∀ k, ContinuousOn (q k) (Icc 0 1) := fun k =>
    (T.face_continuousOn f).comp (hu f k).continuousOn (hu f k).mapsTo_stdTriangle
  have hQc : ∀ k, IsClosed (q k '' Icc 0 1) := fun k =>
    (isCompact_Icc.image_of_continuousOn (hq k)).isClosed
  have hQ : ∀ y ∈ γ '' Ioo a b, ∃ k, y ∈ q k '' Icc 0 1 := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := hin hy
    obtain ⟨k, s, hs, e⟩ := mem_iUnion.1 ((hcov f).subset ⟨stdTriangleInterior_subset hz,
      show T.face f z ∈ γ '' Icc 0 1 from
        image_mono (Ioo_subset_Icc_self.trans hI) hy⟩)
    exact ⟨k, s, hs, congrArg (T.face f) e⟩
  obtain ⟨x₀, hx₀⟩ := nonempty_Ioo.2 hab
  obtain ⟨k, hk⟩ := hQ _ (mem_image_of_mem γ hx₀)
  have hall : γ '' Ioo a b ⊆ q k '' Icc 0 1 := by
    intro y hy
    by_contra hne
    obtain ⟨k', hk'⟩ := hQ y hy
    obtain ⟨v, hv, hvk, hvo⟩ := isPreconnected_closed_iff.1 hpre (q k '' Icc 0 1)
      (⋃ l : {l // l ≠ k}, q l '' Icc 0 1) (hQc k) (isClosed_iUnion_of_finite fun l => hQc l)
      (fun v hv => by
        obtain ⟨l, hl⟩ := hQ v hv
        by_cases h : l = k
        exacts [.inl (h ▸ hl), .inr (mem_iUnion.2 ⟨⟨l, h⟩, hl⟩)])
      ⟨_, mem_image_of_mem γ hx₀, hk⟩
      ⟨y, hy, mem_iUnion.2 ⟨⟨k', fun e => hne (e ▸ hk')⟩, hk'⟩⟩
    obtain ⟨⟨l, hl⟩, s₂, hs₂, e₂⟩ := mem_iUnion.1 hvo
    obtain ⟨z, hz, rfl⟩ := hin hv
    obtain ⟨s₁, hs₁, e₁⟩ := hvk
    obtain ⟨-, rfl⟩ := T.eq_of_face_eq_interior ((hu f k).mapsTo_stdTriangle hs₁) hz e₁
    obtain ⟨-, e₂'⟩ := T.eq_of_face_eq_interior ((hu f l).mapsTo_stdTriangle hs₂) hz e₂
    exact (hd f hl).notMem_of_mem_left ⟨s₂, hs₂, e₂'⟩ (mem_image_of_mem _ hs₁)
  have hclos : MapsTo γ (Icc a b) (q k '' Icc 0 1) := by
    rw [← closure_Ioo hab.ne]
    exact fun x hx => (closure_minimal hall (hQc k))
      ((hγ.mono (closure_Ioo hab.ne).subset).image_closure (mem_image_of_mem γ hx))
  -- the ends of the piece are the two ends of the face arc
  have hint : ∀ s ∈ Ioo (0 : ℝ) 1, q k s ∉ T.skeleton := fun s hs =>
    (T.disjoint_openFace_skeleton f).notMem_of_mem_left (mem_image_of_mem _ ((hu f k).mapsTo hs))
  have hend : ∀ x ∈ Icc a b, γ x ∈ T.skeleton → ∃ e : Bool, q k (endTime e) = γ x := by
    intro x hx hxs
    obtain ⟨s, hs, e⟩ := hclos hx
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | h'
    exacts [⟨false, e⟩, ⟨true, e⟩, absurd (e ▸ hxs) (hint s h')]
  obtain ⟨e, hea⟩ := hend a (left_mem_Icc.2 hab.le) ha
  obtain ⟨e', heb⟩ := hend b (right_mem_Icc.2 hab.le) hb
  have hne : γ a ≠ γ b := fun E =>
    hab.ne (h.injOn (hI (left_mem_Icc.2 hab.le)) (hI (right_mem_Icc.2 hab.le)) E)
  obtain rfl : e' = !e := Bool.eq_not_iff.2 fun E => hne (by rw [← hea, ← heb, E])
  have hqi : InjOn (q k) (Icc 0 1) := by
    intro s hs r hr E
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hr with hr' | hr' | hr'
    rotate_left 2
    · exact (hu f k).injOn hs hr (T.eq_of_face_eq_interior ((hu f k).mapsTo_stdTriangle hs)
        ((hu f k).mapsTo hr') E).2
    all_goals
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with hs' | hs' | hs'
      rotate_left 2
      · exact (hu f k).injOn hs hr (T.eq_of_face_eq_interior ((hu f k).mapsTo_stdTriangle hr)
          ((hu f k).mapsTo hs') E.symm).2.symm
      all_goals
        first
          | exact hs'.trans hr'.symm
          | (refine absurd ?_ hne
             rw [← hea, ← heb]
             subst hs' hr'
             cases e <;> simp only [endTime, Bool.not_false, Bool.not_true, cond_true, cond_false]
             exacts [by first | exact E | exact E.symm, by first | exact E | exact E.symm])
  -- the time along the face arc
  set θ : ℝ → ℝ := fun x => invFunOn (q k) (Icc 0 1) (γ x)
  have hθc : ContinuousOn θ (Icc a b) :=
    (continuousOn_invFunOn isCompact_Icc (hq k) hqi).comp hγ hclos
  have hθI : MapsTo θ (Icc a b) (Icc 0 1) := fun x hx => invFunOn_mem (hclos hx)
  have hθe : ∀ x ∈ Icc a b, q k (θ x) = γ x := fun x hx => invFunOn_eq (hclos hx)
  have hθa : θ a = endTime e := hqi (hθI (left_mem_Icc.2 hab.le)) (endTime_mem e)
    ((hθe a (left_mem_Icc.2 hab.le)).trans hea.symm)
  have hθb : θ b = endTime !e := hqi (hθI (right_mem_Icc.2 hab.le)) (endTime_mem !e)
    ((hθe b (right_mem_Icc.2 hab.le)).trans heb.symm)
  have hθo : MapsTo θ (Ioo a b) (Ioo 0 1) := fun x hx => by
    have hx' := Ioo_subset_Icc_self hx
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (hθI hx') with h' | h' | h'
    rotate_left 2
    · exact h'
    all_goals
      obtain ⟨l, l', -, h0, h1⟩ := (hu f k).exists_sides
      refine absurd ?_ (hfree x hx)
      rw [← hθe x hx', h']
      first
        | exact .inr (mem_iUnion.2 ⟨_, (T.face_side f l).mapsTo h0⟩)
        | exact .inr (mem_iUnion.2 ⟨_, (T.face_side f l').mapsTo h1⟩)
  obtain ⟨l, l', hll, h0, h1⟩ := (hu f k).exists_sides
  set m : Bool → Fin 3 := fun d => bif d then l' else l
  have hmd : ∀ d, u f k (endTime d) ∈ stdTriangleSide (m d) := fun d => by cases d <;> assumption
  have hsec : ∀ p ∈ Icc a b, ∀ (F : Filter ℝ) (d : Bool), F ≤ 𝓝[Ioo a b] p → θ p = endTime d →
      ∀ᶠ x in F, γ x ∈ T.face f '' stdTriangleSector (m d) := fun p hp F d hF hd => by
    have hlim : Tendsto θ (𝓝[Ioo a b] p) (𝓝[Ioo 0 1] endTime d) :=
      tendsto_nhdsWithin_iff.2 ⟨hd ▸ (hθc p hp).mono_left
        (nhdsWithin_mono _ Ioo_subset_Icc_self), eventually_mem_nhdsWithin.mono hθo⟩
    filter_upwards [(hlim.mono_left hF).eventually
      ((hu f k).eventually_mem_sector (endTime_mem d) (hmd d)),
      hF eventually_mem_nhdsWithin] with x hx hxI
    exact ⟨_, hx, hθe x (Ioo_subset_Icc_self hxI)⟩
  refine ⟨f, k, m e, m (!e), e, ⟨hab, rfl, fun E => ?_, ?_, ?_,
    fun x hx => hin (mem_image_of_mem _ hx),
    hsec a (left_mem_Icc.2 hab.le) _ e (nhdsWithin_Ioo_eq_nhdsGT hab).ge hθa,
    hsec b (right_mem_Icc.2 hab.le) _ (!e) (nhdsWithin_Ioo_eq_nhdsLT hab).ge hθb⟩,
    Subset.antisymm (image_subset_iff.2 hclos) ?_, hmd e, hea, hmd (!e), heb⟩
  · have := congrArg Prod.snd E
    cases e <;> simp [m] at this
    exacts [hll this, hll this.symm]
  · exact hea ▸ (T.face_side f _).mapsTo (hmd e)
  · exact heb ▸ (T.face_side f _).mapsTo (hmd !e)
  · rintro _ ⟨y, hy, rfl⟩
    have hy' : y ∈ uIcc (θ a) (θ b) := by
      rw [hθa, hθb]
      cases e <;> simpa [endTime, uIcc_comm] using hy
    obtain ⟨x, hx, rfl⟩ := intermediate_value_uIcc (f := θ)
      ((uIcc_of_le hab.le).symm ▸ hθc) hy'
    rw [uIcc_of_le hab.le] at hx
    exact ⟨x, hx, (hθe x hx).symm⟩

/-- **An arc in normal position runs through the faces side by side.** -/
theorem exists_crossesAlong (h : IsNormalArc T γ) :
    ∃ s H t, T.CrossesAlong γ (fun _ => 1) 0 s H 1 t := by
  choose N u hu hd hcov using h.exists_faceArcs
  suffices key : ∀ (n : ℕ) (a : ℝ), a ∈ Ico (0 : ℝ) 1 → γ a ∈ T.skeleton →
      {x | (x ∈ Icc (0 : ℝ) 1 ∧ γ x ∈ T.skeleton) ∧ a < x ∧ x < 1}.ncard = n →
      ∃ s H t, T.CrossesAlong γ (fun _ => 1) a s H 1 t ∧
        ∃ (b : ℝ) (k : Fin (N s.1)) (d : Bool), a < b ∧ b ≤ 1 ∧
          γ '' Icc a b = (fun r => T.face s.1 (u s.1 k r)) '' Icc 0 1 ∧
          u s.1 k (endTime d) ∈ stdTriangleSide s.2 ∧ T.face s.1 (u s.1 k (endTime d)) = γ a by
    obtain ⟨s, H, t, hc, -⟩ := key _ 0 ⟨le_rfl, one_pos⟩ h.end_mem.1 rfl
    exact ⟨s, H, t, hc⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a ha has hn
  set P := {x | (x ∈ Icc (0 : ℝ) 1 ∧ γ x ∈ T.skeleton) ∧ a < x ∧ x < 1} with hP
  have hPf : P.Finite := h.finite_crossings.subset fun x hx => hx.1
  rcases P.eq_empty_or_nonempty with hP0 | hP0
  · obtain ⟨f, k, m, m', d, hr, himg, h0, h0', -⟩ := h.exists_piece hu hd hcov ha.2
      (Icc_subset_Icc_left ha.1) has h.end_mem.2 fun x hx hxs =>
        (hP0.subset ⟨⟨⟨ha.1.trans hx.1.le, hx.2.le⟩, hxs⟩, hx⟩ : x ∈ (∅ : Set ℝ))
    exact ⟨_, [], _, .last hr Nat.one_pos, 1, k, d, ha.2, le_rfl, himg, h0, h0'⟩
  obtain ⟨b, ⟨⟨hbI, hbs⟩, hab, hb1⟩, hbmin⟩ := Set.exists_min_image P id hPf hP0
  obtain ⟨f, k, m, m', d, hr, himg, h0, h0', h1, h1'⟩ := h.exists_piece hu hd hcov hab
    (Icc_subset_Icc ha.1 hb1.le) has hbs fun x hx hxs =>
      not_le.2 hx.2 (hbmin x ⟨⟨⟨ha.1.trans hx.1.le, hx.2.le.trans hbI.2⟩, hxs⟩, hx.1,
        hx.2.trans hb1⟩)
  have hsub : {x | (x ∈ Icc (0 : ℝ) 1 ∧ γ x ∈ T.skeleton) ∧ b < x ∧ x < 1} ⊂ P :=
    ⟨fun x hx => ⟨hx.1, hab.trans hx.2.1, hx.2.2⟩,
      fun hrev => lt_irrefl b (hrev ⟨⟨hbI, hbs⟩, hab, hb1⟩).2.1⟩
  obtain ⟨s', H, t, hc, b', k', d', hbb, hb'1, himg', h2, h2'⟩ :=
    ih _ (hn ▸ ncard_lt_ncard hsub hPf) b ⟨ha.1.trans hab.le, hb1⟩ hbs rfl
  refine ⟨_, _, _, .cross hr Nat.one_pos (by_contra fun hne => ?_) ?_ hc,
    b, k, d, hab, hb1.le, himg, h0, h0'⟩
  · exact (T.edge_disjoint hne).notMem_of_mem_left hc.ends_mem.1 hr.right_mem
  · rintro rfl
    have hz := (T.face_side f m').injOn h2 h1 (h2'.trans h1'.symm)
    obtain rfl : k' = k := by
      by_contra hne
      exact (hd f hne).notMem_of_mem_left (mem_image_of_mem _ (endTime_mem _))
        (by rw [hz]; exact mem_image_of_mem _ (endTime_mem _))
    obtain ⟨y, hy, e⟩ := (himg'.trans himg.symm).subset
      (mem_image_of_mem γ (right_mem_Icc.2 hbb.le))
    have := h.injOn ⟨ha.1.trans hy.1, hy.2.trans hbI.2⟩
      ⟨ha.1.trans (hab.trans hbb).le, hb'1⟩ e
    linarith [hy.2]

/-- The arc meets an edge as often as the edge occurs among its sides. -/
theorem ncard_inter_inner (h : IsNormalArc T γ) {c : Fin T.numFaces × Fin 3 → ℕ}
    {s t : Fin T.numFaces × Fin 3} {H : List (Fin T.numFaces × Fin 3)}
    (hc : T.CrossesAlong γ c 0 s H 1 t) (i : Fin T.numEdges) :
    (γ '' Icc 0 1 ∩ (T.edge i).inner).ncard =
      (T.side s.1 s.2 :: H.map (fun p => T.side p.1 p.2) ++ [T.side t.1 t.2]).count i := by
  rw [← hc.ncard_times i, ← (h.injOn.mono fun x hx => hx.1 :
    InjOn γ {x | x ∈ Icc (0 : ℝ) 1 ∧ γ x ∈ (T.edge i).inner}).ncard_image]
  exact congrArg Set.ncard (Set.ext fun x =>
    ⟨fun ⟨⟨y, hy, e⟩, hx⟩ => ⟨y, ⟨hy, e ▸ hx⟩, e⟩, fun ⟨y, ⟨hy, hye⟩, e⟩ =>
      ⟨⟨y, hy, e⟩, e ▸ hye⟩⟩)

end IsNormalArc

end Export

end
