/-
Filling a puncture in the curve graph.
-/
import Canon.Bridge.Proofs.Surface.CurveGraph.DisjointMembers
import Canon.Lemmas.Geometry.Hyperbolic.Graph.CentredIso
import Canon.Lemmas.Skein.Centre.PeripheralCentral
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Stabilise.Complements

/-!
# The curve graph of a closed surface from that of a once-punctured one

Filling the puncture sends essential curves to essential curves and adjacent classes to equal or
adjacent ones.  Conversely finitely many classes of the closed surface have members of which
the adjacent ones are disjoint, and a point off all of them may be taken as the puncture, so
geodesic triangles lift to geodesic triangles of the same lengths.  So centred hyperbolicity
passes from once-punctured surfaces to closed ones, with the same constant.

## Main results

* `Surface.IsPuncturedSurface.curveGraph_isCentredHyperbolic_of_punctured`: the passage.
-/

noncomputable section

open Set Function Topology Metric
open scoped Manifold ContDiff

namespace Surface

variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]

/-- A class is determined by one of its members. -/
theorem EssentialCurveClass.eq_of_mem {a b : EssentialCurveClass S} {C : Set S} (ha : C ∈ a)
    (hb : C ∈ b) : a = b := by
  obtain ⟨_, rfl⟩ := ha
  obtain ⟨_, rfl⟩ := hb
  rfl

/-- The class of the image of a curve under a homeomorphism of two surfaces. -/
def EssentialCurveClass.congrFun (e : S ≃ₜ T) (a : EssentialCurveClass S) :
    EssentialCurveClass T :=
  EssentialCurveClass.mk (e '' a.exists_mk.choose) (a.exists_mk.choose_spec.fst.image e)

/-- The image of a member is a member of the image class. -/
theorem EssentialCurveClass.mem_congrFun (e : S ≃ₜ T) {a : EssentialCurveClass S} {C : Set S}
    (hC : C ∈ a) : e '' C ∈ EssentialCurveClass.congrFun e a :=
  EssentialCurveClass.mem_of_isotopicB
    (show e '' a.exists_mk.choose ∈ EssentialCurveClass.congrFun e a from ⟨_, rfl⟩)
    (hC.1.image e) ((EssentialCurveClass.isotopicB_of_mem
      (show a.exists_mk.choose ∈ a from a.exists_mk.choose_spec) hC).image e)

/-- Returning along the inverse homeomorphism gives the class back. -/
theorem EssentialCurveClass.congrFun_symm (e : S ≃ₜ T) (a : EssentialCurveClass S) :
    EssentialCurveClass.congrFun e.symm (EssentialCurveClass.congrFun e a) = a := by
  obtain ⟨C, hC, rfl⟩ := a.exists_mk
  refine EssentialCurveClass.eq_of_mem ?_ (⟨hC, rfl⟩ : C ∈ EssentialCurveClass.mk C hC)
  have := EssentialCurveClass.mem_congrFun e.symm
    (EssentialCurveClass.mem_congrFun e (⟨hC, rfl⟩ : C ∈ EssentialCurveClass.mk C hC))
  simpa [image_image] using this

/-- Homeomorphic surfaces have isomorphic curve graphs. -/
def curveGraphCongr (e : S ≃ₜ T) : curveGraph S ≃g curveGraph T where
  toFun := EssentialCurveClass.congrFun e
  invFun := EssentialCurveClass.congrFun e.symm
  left_inv := EssentialCurveClass.congrFun_symm e
  right_inv a := by simpa using EssentialCurveClass.congrFun_symm e.symm a
  map_rel_iff' := by
    intro a b
    change (curveGraph T).Adj (EssentialCurveClass.congrFun e a)
      (EssentialCurveClass.congrFun e b) ↔ _
    refine ⟨fun ⟨hne, C, D, hC, hD, h⟩ => ⟨fun hab => hne (by rw [hab]), e.symm '' C, e.symm '' D,
      ?_, ?_, h.image e.symm.injective.injOn (subset_univ _) (subset_univ _)⟩,
      fun ⟨hne, C, D, hC, hD, h⟩ => ⟨fun hab => hne (by
        have := congrArg (EssentialCurveClass.congrFun e.symm) hab
        simpa [EssentialCurveClass.congrFun_symm] using this), e '' C, e '' D,
        EssentialCurveClass.mem_congrFun e hC, EssentialCurveClass.mem_congrFun e hD,
        h.image e.injective.injOn (subset_univ _) (subset_univ _)⟩⟩
    · simpa [EssentialCurveClass.congrFun_symm] using EssentialCurveClass.mem_congrFun e.symm hC
    · simpa [EssentialCurveClass.congrFun_symm] using EssentialCurveClass.mem_congrFun e.symm hD

/-- An embedding carries isotopic subsets to isotopic subsets. -/
theorem IsotopicB.image_of_isEmbedding {C D : Set S} (h : IsotopicB C D) {e : S → T}
    (he : IsEmbedding e) : IsotopicB (e '' C) (e '' D) := by
  obtain ⟨F, hF, hemb, h0, rfl⟩ := h
  set φ : C ≃ₜ e '' C := (he.comp IsEmbedding.subtypeVal).toHomeomorph.trans
    (Homeomorph.setCongr (by rw [range_comp, Subtype.range_coe]))
  have hφ : ∀ x : C, (φ x : T) = e x := fun x => rfl
  refine ⟨fun q => e (F (q.1, φ.symm q.2)), he.continuous.comp (by fun_prop), fun t =>
    he.comp ((hemb t).comp φ.symm.isEmbedding), fun y => ?_, ?_⟩
  · show e (F (0, φ.symm y)) = y
    rw [h0, ← hφ, φ.apply_symm_apply]
  · ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, ⟨_, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨φ x, by simp⟩

variable [CompactSpace S] [T2Space S] {p : S}

/-- An essential curve of the surface punctured at a point is essential in the surface. -/
theorem IsEssentialCurve.image_val {C : Set ↥({p}ᶜ : Set S)} (hC : IsEssentialCurve C) :
    IsEssentialCurve (Subtype.val '' C) := by
  refine ⟨hC.1.image IsEmbedding.subtypeVal, fun hD => ?_,
    not_isPeripheralLoop_of_compactSpace _⟩
  obtain ⟨f, hf, hfC⟩ := hD
  by_cases hp : p ∈ range f
  swap
  · exact hC.2.1 (boundsDisk_subtype_iff.2 ⟨f, hf, hfC, subset_compl_singleton_iff.2 hp⟩)
  -- a disc about the puncture, read from it, is a once-punctured disc
  obtain ⟨z₀, hz₀⟩ := hp
  have hz₀1 : ‖(z₀ : ℂ)‖ < 1 := by
    refine (mem_closedBall_zero_iff.1 z₀.2).lt_of_ne fun h => ?_
    obtain ⟨x, -, hx⟩ := hfC.subset ⟨z₀, h, rfl⟩
    exact x.2 (hx.trans hz₀)
  have hneg : ‖-(z₀ : ℂ)‖ < 1 := by rwa [norm_neg]
  let m : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := fun z =>
    ⟨PuncturedDisc.moebius z₀ z, mem_closedBall_zero_iff.2
      (PuncturedDisc.norm_moebius_le_one hz₀1 (mem_closedBall_zero_iff.1 z.2))⟩
  have hmc : Continuous m :=
    ((PuncturedDisc.continuousOn_moebius hz₀1).comp_continuous continuous_subtype_val
      fun z => z.2).subtype_mk _
  have hmi : Injective m := fun z w h => Subtype.ext <| by
    have := congrArg (fun y : closedBall (0 : ℂ) 1 => PuncturedDisc.moebius (-(z₀ : ℂ)) y) h
    simpa [m, PuncturedDisc.moebius_neg_moebius hz₀1 (mem_closedBall_zero_iff.1 z.2),
      PuncturedDisc.moebius_neg_moebius hz₀1 (mem_closedBall_zero_iff.1 w.2)] using this
  have hms : ∀ y, ∃ z, m z = y := fun y =>
    ⟨⟨PuncturedDisc.moebius (-(z₀ : ℂ)) y, mem_closedBall_zero_iff.2
      (PuncturedDisc.norm_moebius_le_one hneg (mem_closedBall_zero_iff.1 y.2))⟩, Subtype.ext <| by
      simpa using PuncturedDisc.moebius_neg_moebius hneg (mem_closedBall_zero_iff.1 y.2)⟩
  have hm0 : ∀ z, f (m z) = p ↔ (z : ℂ) = 0 := fun z => by
    rw [← hz₀, hf.injective.eq_iff, Subtype.ext_iff]
    exact PuncturedDisc.moebius_eq_iff hz₀1 (mem_closedBall_zero_iff.1 z.2)
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  let h : ↥(closedBall (0 : ℂ) 1 \ {0}) → ↥({p}ᶜ : Set S) := fun z =>
    ⟨f (m ⟨z, z.2.1⟩), fun e => z.2.2 ((hm0 _).1 e)⟩
  refine hC.2.2 ⟨h, ⟨?_, ?_⟩, ?_⟩
  · have hincl : IsEmbedding fun z : ↥(closedBall (0 : ℂ) 1 \ {0}) =>
        (⟨z, z.2.1⟩ : closedBall (0 : ℂ) 1) := IsEmbedding.inclusion sdiff_subset
    have hall := hf.comp (((hmc.isClosedEmbedding hmi).isEmbedding).comp hincl)
    exact IsEmbedding.of_comp (hall.continuous.subtype_mk _) continuous_subtype_val hall
  · have hr : range h = Subtype.val ⁻¹' range f := by
      refine Subset.antisymm (range_subset_iff.2 fun z => ⟨_, rfl⟩) fun y ⟨u, hu⟩ => ?_
      obtain ⟨z, rfl⟩ := hms u
      exact ⟨⟨z, z.2, fun e => y.2 (hu.symm.trans ((hm0 z).2 e))⟩, Subtype.ext hu⟩
    rw [hr]
    exact (isCompact_range hf.continuous).isClosed.preimage continuous_subtype_val
  · apply Subtype.val_injective.image_injective
    rw [← hfC, image_image]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨_, (PuncturedDisc.norm_moebius_eq_one_iff hz₀1 (mem_closedBall_zero_iff.1 z.2.1)).2 hz,
        rfl⟩
    · rintro _ ⟨u, hu, rfl⟩
      obtain ⟨z, rfl⟩ := hms u
      have hz : ‖(z : ℂ)‖ = 1 :=
        (PuncturedDisc.norm_moebius_eq_one_iff hz₀1 (mem_closedBall_zero_iff.1 z.2)).1 hu
      exact ⟨⟨z, z.2, fun e => by
          rw [mem_singleton_iff.1 e, norm_zero] at hz
          exact zero_ne_one hz⟩,
        hz, rfl⟩

/-- An essential curve of the surface that misses the point is essential in the surface punctured
there. -/
theorem IsEssentialCurve.preimage_val {D : Set S} (hD : IsEssentialCurve D) (hp : p ∉ D) :
    IsEssentialCurve (Subtype.val ⁻¹' D : Set ↥({p}ᶜ : Set S)) := by
  have himg : Subtype.val '' (Subtype.val ⁻¹' D : Set ↥({p}ᶜ : Set S)) = D := by
    rw [Subtype.image_preimage_coe, inter_eq_right]
    exact subset_compl_singleton_iff.2 hp
  refine ⟨?_, fun h => hD.2.1 (himg ▸ h.image IsEmbedding.subtypeVal), fun h => hD.2.1 ?_⟩
  · obtain ⟨γ, hγ, rfl⟩ := hD.1
    refine ⟨fun z => ⟨γ z, fun e => hp ⟨z, e⟩⟩,
      IsEmbedding.of_comp (hγ.continuous.subtype_mk _) continuous_subtype_val hγ, ?_⟩
    ext y
    exact ⟨fun ⟨z, hz⟩ => ⟨z, congrArg Subtype.val hz⟩, fun ⟨z, hz⟩ => ⟨z, Subtype.ext hz⟩⟩
  · obtain ⟨v, -, -, f, hf, hfC, -⟩ := h.exists_isPeripheralLoopAround
      isOpen_compl_singleton.isOpenEmbedding_subtypeVal
      (by rw [Subtype.range_coe, compl_compl]; exact finite_singleton p)
    exact ⟨f, hf, hfC.trans himg⟩

/-- The class in the surface of a class of the surface punctured at a point. -/
def EssentialCurveClass.fill (a : EssentialCurveClass ↥({p}ᶜ : Set S)) : EssentialCurveClass S :=
  EssentialCurveClass.mk (Subtype.val '' a.exists_mk.choose)
    a.exists_mk.choose_spec.fst.image_val

/-- A member of a class of the punctured surface is a member of the class filled in. -/
theorem EssentialCurveClass.mem_fill {a : EssentialCurveClass ↥({p}ᶜ : Set S)}
    {C : Set ↥({p}ᶜ : Set S)} (hC : C ∈ a) : Subtype.val '' C ∈ a.fill :=
  EssentialCurveClass.mem_of_isotopicB
    (show Subtype.val '' a.exists_mk.choose ∈ a.fill from ⟨_, rfl⟩) hC.1.image_val
    ((EssentialCurveClass.isotopicB_of_mem
      (show a.exists_mk.choose ∈ a from a.exists_mk.choose_spec) hC).image_of_isEmbedding
        IsEmbedding.subtypeVal)

/-- A walk of the punctured surface gives one no longer in the surface. -/
theorem exists_walk_fill {a b : EssentialCurveClass ↥({p}ᶜ : Set S)}
    (w : (curveGraph ↥({p}ᶜ : Set S)).Walk a b) :
    ∃ w' : (curveGraph S).Walk a.fill b.fill, w'.length ≤ w.length := by
  induction w with
  | nil => exact ⟨.nil, le_rfl⟩
  | @cons u v b huv w ih =>
    obtain ⟨w', hw'⟩ := ih
    by_cases he : u.fill = v.fill
    · exact ⟨w'.copy he.symm rfl, by simp; omega⟩
    obtain ⟨-, C, D, hC, hD, hCD⟩ := id huv
    have hadj : (curveGraph S).Adj u.fill v.fill :=
      ⟨he, _, _, EssentialCurveClass.mem_fill hC, EssentialCurveClass.mem_fill hD,
        hCD.image Subtype.val_injective.injOn (subset_univ _) (subset_univ _)⟩
    exact ⟨.cons hadj w', by simp only [SimpleGraph.Walk.length_cons]; omega⟩

variable {g : ℕ}

/-- The standard surface without one point is a once-punctured surface. -/
theorem isPuncturedSurface_compl_singleton (p : standard g) :
    IsPuncturedSurface (Subtype.val : ↥({p}ᶜ : Set (standard g)) → standard g) g 1 :=
  ⟨isOfType_standard_iff.2 rfl, isOpen_compl_singleton.isOpenEmbedding_subtypeVal,
    by simp, by simp⟩

/-- Finitely many classes of the standard closed surface lift to classes of the surface punctured
at some point, adjacent ones to adjacent ones. -/
theorem exists_puncture_lift [CompactSpace (standard g)]
    (V : Finset (EssentialCurveClass (standard g))) :
    ∃ (p : standard g) (L : V → EssentialCurveClass ↥({p}ᶜ : Set (standard g))),
      (∀ a, (L a).fill = a.1) ∧
        ∀ a b : V, (curveGraph (standard g)).Adj a.1 b.1 →
          (curveGraph ↥({p}ᶜ : Set (standard g))).Adj (L a) (L b) := by
  have : ConnectedSpace (standard g) := (isOfType_standard_iff.2 rfl).connectedSpace
  obtain ⟨c, hc, hdis⟩ := exists_disjoint_members V
  obtain ⟨p, hp⟩ := Canon.exists_notMem_iUnion_range fun a : V => c a.1
  let L : V → EssentialCurveClass ↥({p}ᶜ : Set (standard g)) := fun a =>
    EssentialCurveClass.mk _ ((hc a.1).1.preimage_val (hp a))
  have hL : ∀ a : V, (Subtype.val ⁻¹' (c a.1).range : Set ↥({p}ᶜ : Set (standard g))) ∈ L a :=
    fun a => ⟨_, rfl⟩
  have hfill : ∀ a : V, (L a).fill = a.1 := fun a => by
    refine EssentialCurveClass.eq_of_mem (EssentialCurveClass.mem_fill (hL a)) ?_
    rw [Subtype.image_preimage_coe, inter_eq_right.2 (subset_compl_singleton_iff.2 (hp a))]
    exact hc a.1
  refine ⟨p, L, fun a => hfill a, fun a b hab => ⟨fun e => hab.1 ?_, _, _, hL a, hL b,
    (hdis _ a.2 _ b.2 hab).preimage _⟩⟩
  rw [← hfill a, ← hfill b, e]

/-- A walk through the lifted classes lifts to a walk of the same length. -/
theorem exists_walk_lift [CompactSpace (standard g)] {V : Finset (EssentialCurveClass (standard g))}
    {p : standard g} {L : V → EssentialCurveClass ↥({p}ᶜ : Set (standard g))}
    (hL : ∀ a b : V, (curveGraph (standard g)).Adj a.1 b.1 →
      (curveGraph ↥({p}ᶜ : Set (standard g))).Adj (L a) (L b)) :
    ∀ {x y : EssentialCurveClass (standard g)} (w : (curveGraph (standard g)).Walk x y)
      (hx : x ∈ V) (hy : y ∈ V), (∀ v ∈ w.support, v ∈ V) →
      ∃ w' : (curveGraph ↥({p}ᶜ : Set (standard g))).Walk (L ⟨x, hx⟩) (L ⟨y, hy⟩),
        w'.length = w.length ∧ ∀ v ∈ w'.support, ∃ a : V, a.1 ∈ w.support ∧ L a = v
  | x, _, .nil, hx, _, _ => ⟨.nil, rfl, fun v hv => ⟨⟨x, hx⟩, by simp, by simp_all⟩⟩
  | x, y, .cons (v := z) hxz w, hx, hy, hw => by
    have hz : z ∈ V := hw z (by simp)
    obtain ⟨w', hlen, hsupp⟩ := exists_walk_lift hL w hz hy fun v hv => hw v (by simp [hv])
    refine ⟨.cons (hL ⟨x, hx⟩ ⟨z, hz⟩ hxz) w', by simp [hlen], fun v hv => ?_⟩
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact ⟨⟨x, hx⟩, by simp, rfl⟩
    · obtain ⟨a, ha, rfl⟩ := hsupp v hv
      exact ⟨a, by simp [ha], rfl⟩

/-- The curve graph of the standard closed surface is centred hyperbolic with a constant for
which those of the once-punctured standard surfaces are. -/
theorem curveGraph_standard_isCentredHyperbolic {k : ℝ}
    (h : ∀ p : standard g, (curveGraph ↥({p}ᶜ : Set (standard g))).IsCentredHyperbolic k) :
    (curveGraph (standard g)).IsCentredHyperbolic k := by
  classical
  have : CompactSpace (standard g) := (isOfType_standard_iff.2 rfl).compactSpace
  have : ConnectedSpace (standard g) := (isOfType_standard_iff.2 rfl).connectedSpace
  have hnonempty : Nonempty (EssentialCurveClass (standard g)) :=
    (h (Classical.arbitrary _)).1.nonempty.map EssentialCurveClass.fill
  have hreach : ∀ x y, (curveGraph (standard g)).Reachable x y := fun x y => by
    obtain ⟨p, L, hfill, -⟩ := exists_puncture_lift (g := g) {x, y}
    obtain ⟨w⟩ := (h p).1 (L ⟨x, by simp⟩) (L ⟨y, by simp⟩)
    obtain ⟨w', -⟩ := exists_walk_fill w
    exact ⟨w'.copy (hfill _) (hfill _)⟩
  refine ⟨⟨hreach⟩, fun x y z a b c ha hb hc => ?_⟩
  set V := (a.support ++ b.support ++ c.support).toFinset
  obtain ⟨p, L, hfill, hL⟩ := exists_puncture_lift V
  have hmem : ∀ v, v ∈ a.support ∨ v ∈ b.support ∨ v ∈ c.support → v ∈ V := fun v hv => by
    simp [V, hv]
  have hx : x ∈ V := hmem x (.inl a.start_mem_support)
  have hy : y ∈ V := hmem y (.inr (.inl b.start_mem_support))
  have hz : z ∈ V := hmem z (.inr (.inr c.start_mem_support))
  have hdist : ∀ u v, (curveGraph (standard g)).dist u.fill v.fill ≤
      (curveGraph ↥({p}ᶜ : Set (standard g))).dist u v := fun u v => by
    obtain ⟨w, hw⟩ := (h p).1.exists_walk_length_eq_dist u v
    obtain ⟨w', hw'⟩ := exists_walk_fill w
    exact (SimpleGraph.dist_le w').trans (hw ▸ hw')
  have hgeo : ∀ {u v : V} (w : (curveGraph ↥({p}ᶜ : Set (standard g))).Walk (L u) (L v)),
      w.length = (curveGraph (standard g)).dist u.1 v.1 →
      w.length = (curveGraph ↥({p}ᶜ : Set (standard g))).dist (L u) (L v) := fun {u v} w hw =>
    le_antisymm (by
      have := hdist (L u) (L v)
      rw [hfill, hfill] at this
      omega) (SimpleGraph.dist_le w)
  obtain ⟨a', ha', sa⟩ := exists_walk_lift hL a hx hy fun v hv => hmem v (.inl hv)
  obtain ⟨b', hb', sb⟩ := exists_walk_lift hL b hy hz fun v hv => hmem v (.inr (.inl hv))
  obtain ⟨c', hc', sc⟩ := exists_walk_lift hL c hz hx fun v hv => hmem v (.inr (.inr hv))
  obtain ⟨o, hoa, hob, hoc⟩ := (h p).2 _ _ _ a' b' c' (hgeo a' (ha'.trans ha))
    (hgeo b' (hb'.trans hb)) (hgeo c' (hc'.trans hc))
  have key : ∀ {u v : EssentialCurveClass (standard g)} {w : (curveGraph (standard g)).Walk u v}
      {u' v' : EssentialCurveClass ↥({p}ᶜ : Set (standard g))}
      {w' : (curveGraph ↥({p}ᶜ : Set (standard g))).Walk u' v'},
      (∀ t ∈ w'.support, ∃ s : V, s.1 ∈ w.support ∧ L s = t) →
      (∃ t ∈ w'.support, ((curveGraph ↥({p}ᶜ : Set (standard g))).dist o t : ℝ) ≤ k) →
      ∃ t ∈ w.support, ((curveGraph (standard g)).dist o.fill t : ℝ) ≤ k := by
    rintro u v w u' v' w' hs ⟨t, ht, hot⟩
    obtain ⟨s, hsw, rfl⟩ := hs t ht
    refine ⟨s.1, hsw, le_trans ?_ hot⟩
    rw [← hfill s]
    exact_mod_cast hdist o (L s)
  exact ⟨o.fill, key sa hoa, key sb hob, key sc hoc⟩

/-- The curve graph of a closed surface is centred hyperbolic with any constant with which those
of the once-punctured surfaces of its genus are. -/
theorem IsPuncturedSurface.curveGraph_isCentredHyperbolic_of_punctured {R Rbar : Type*}
    [TopologicalSpace R] [TopologicalSpace Rbar] {ι : R → Rbar} {k : ℝ}
    (hR : IsPuncturedSurface ι g 0)
    (h : ∀ (R' : Type) [TopologicalSpace R'] (ι' : R' → standard g),
      IsPuncturedSurface ι' g 1 → (curveGraph R').IsCentredHyperbolic k) :
    (curveGraph R).IsCentredHyperbolic k := by
  obtain ⟨hbar, hι, hfin, hcard⟩ := hR
  obtain ⟨e⟩ := hbar.nonempty_homeomorph_standard
  have hsurj : range ι = univ := compl_empty_iff.1 ((ncard_eq_zero hfin).1 hcard)
  let i : R ≃ₜ Rbar := hι.toHomeomorph.trans ((Homeomorph.setCongr hsurj).trans
    (Homeomorph.Set.univ Rbar))
  exact SimpleGraph.IsCentredHyperbolic.of_iso
    (curveGraph_standard_isCentredHyperbolic fun p => h _ _ (isPuncturedSurface_compl_singleton p))
    (curveGraphCongr (i.trans e)).symm

end Surface
