import Canon.CobordismSingularities.Structured.Proofs.Excision.DecodeMembers
import Canon.CobordismSingularities.Structured.Proofs.Excision.DecodeNested

/-!
# The widths of the collars of decoded graphs and identifications

The graphs of a smooth family of structured configurations and the identifications of the walls
read from its walls have, below continuous positive widths in the radial coordinates, the collars
and the agreement at corners of a tuple of bordisms with structured singularities, if the links
are those of a singularity datum.

## Main results

* `CobordismSingularities.Structured.Excision.isLinkRead_of_isLinkFibre`: fibres read links.
* `CobordismSingularities.Structured.Excision.exists_width_familyGraph`: the collars.
* `CobordismSingularities.Structured.Excision.exists_width_familyWalls`: the agreement at corners.
-/

open Bundle Set Filter HigherBord Canon
open CobordismSingularities.Excision (placeCoord mem_boxFamily_of_mem_part timeBox)
open CobordismSingularities.Collar (sliceTime)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n k l m : ℕ} {K : Fin n → ℕ}

/-- A continuous positive width, where near every point some positive width serves and every
smaller width serves too. -/
theorem exists_continuousOn_width {S : Set ((Fin n → ℝ) × ExtSimplex l)}
    {Φ : (Fin n → ℝ) × ExtSimplex l → ℝ → Prop} (hmono : ∀ p c c', c' ≤ c → Φ p c → Φ p c')
    (h : ∀ p ∈ S, ∃ c > 0, ∀ᶠ p' in 𝓝 p, Φ p' c) :
    ∃ ε : (Fin n → ℝ) × ExtSimplex l → ℝ, ContinuousOn ε S ∧
      (∀ p ∈ S, 0 < ε p) ∧ ∀ p ∈ S, Φ p (ε p) := by
  obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local_const
    (t := fun p : S ↦ {c | 0 < c ∧ Φ p c})
    (fun p ↦ convex_iff_ordConnected.2 ⟨fun a ha b hb c hc ↦
      ⟨ha.1.trans_le hc.1, hmono _ b c hc.2 hb.2⟩⟩)
    fun p ↦ by
      obtain ⟨c, hc, hev⟩ := h p p.2
      exact ⟨c, ((continuous_subtype_val.tendsto p).eventually hev).mono fun _ h ↦ ⟨hc, h⟩⟩
  classical
  let ε : (Fin n → ℝ) × ExtSimplex l → ℝ := fun p ↦ if h : p ∈ S then g ⟨p, h⟩ else 0
  have hε : ∀ p : S, ε p = g p := fun p ↦ dif_pos p.2
  exact ⟨ε, continuousOn_iff_continuous_domRestrict.2 (g.continuous.congr fun p ↦ (hε p).symm),
    fun p hp ↦ (hε ⟨p, hp⟩) ▸ (hg _).1, fun p hp ↦
      (hε ⟨p, hp⟩) ▸ (hg ⟨p, hp⟩).2⟩

variable {X : StructuredShape n k}

/-- **Fibres read links.**  A vector of a link is a combination of the vectors of a representative
over its point, with the same combination of the frame. -/
theorem isLinkRead_of_isLinkFibre {i : Fin k} (hX : ∀ α, X.IsLinkFibre i α)
    (j : Fin ((i : ℕ) + 1)) : IsLinkRead X i j := by
  intro f zE hE hp
  obtain ⟨v, hv⟩ := Extend.mk_repr_symm_repr (α := f) hp
  let z : (X.truncate i i.isLt.le).Graph j 0 :=
    (((zE.1.1.1, (sliceTime n i, ExtSimplex.vertex 0)),
      (zE.1.1.2, linkDirection n i zE.1.2.1 v)), zE.2)
  have hz : z ∈ X.frameCylinder i f j := by
    refine ⟨Collar.sliceTime_mem_box i _, fun d hd ↦ if_neg hd.ne, _, v, rfl, ?_⟩
    show ((zE.1.1, (zE.1.2.1, _)), zE.2) ∈ X.link i j
    rw [← hv]
    exact hE
  obtain ⟨rL, hrL⟩ := exists_mem_fibreLink (hX f) hz
  obtain ⟨r, σ, -, hσ⟩ := (hX f).1 j
  obtain ⟨w, hw, hsum⟩ := ((isVecAt_of_mem_fibreLink hrL).mem_iff (hσ 0).2.2 _ _).1 hz
  let b : Fin (n - (j : ℕ)) → ℝ := fun q ↦ rL.frame.basis.repr w q
  refine ⟨rL, hrL, b, v, (congrArg Prod.fst hsum).symm,
    (congrArg Prod.snd hsum).symm, hv, ?_⟩
  refine Eq.trans hw ?_
  exact congrArg (TotalSpace.mk _) (rL.frame.basis.sum_repr w).symm

/-- The identification of a wall inside the links has one value. -/
theorem eq_of_mem_linkWall {i : Fin k} (hB : X.IsLinkBundle i) {i' : Fin (i : ℕ)}
    {j : Fin ((i' : ℕ) + 1)} :
    ∀ w ∈ X.linkWall i i' j, ∀ w' ∈ X.linkWall i i' j, w.1 = w'.1 → w.2 = w'.2 := by
  obtain ⟨F, hF, -⟩ := hB.2.1 i' j
  intro w hw w' hw' he
  rw [hF] at hw hw'
  obtain ⟨q, -, rfl⟩ := hw
  obtain ⟨q', -, rfl⟩ := hw'
  exact congrArg F he

/-- The wall inside a link has radial coordinate zero. -/
theorem linkWall_radial_eq_zero {i : Fin k} (hX : ∀ α, X.IsLinkFibre i α) {i' : Fin (i : ℕ)}
    {j : Fin ((i' : ℕ) + 1)} : ∀ w ∈ X.linkWall i i' j, w.2.1 (radialCoord i i') = 0 := by
  intro w hw
  obtain ⟨α, hα⟩ := Extend.exists_frame (i := i) (X.bundle i.succ) w.1.1.1
  let w₀ : WallGraph n 0 :=
    (((((w.1.1.2.1, (sliceTime n i, ExtSimplex.vertex 0))), (w.1.1.2.2, 0)), w.1.2), w.2)
  have hw₀ : w₀ ∈ X.frameWalls i α i' j := by
    refine ⟨Collar.sliceTime_mem_box i _, fun d hd ↦ ⟨if_neg hd.ne, rfl⟩, ?_⟩
    rw [hα]
    exact hw
  obtain ⟨ι, hW, -, -, hproj, -⟩ := (hX α).2.2.1 i' j (0 : Fin 1)
  obtain ⟨p, hp, he⟩ := (Set.ext_iff.1 hW _).1 hw₀
  rw [show w.2 = ι p from (congrArg Prod.snd he).symm]
  exact (hproj p hp).2.2.1

/-- Every combination of the directions of the box is in the span of a representative over a
point of a link. -/
theorem single_box_mem_span {i : Fin k} (hin : (i : ℕ) < n) (hX : ∀ α, X.IsLinkFibre i α)
    (f : (ofShape X).Frame i.succ) {j : Fin ((i : ℕ) + 1)} {e : ℕ → ℝ}
    {r : StratumRep (ofShape X) (j.castLE (Nat.succ_le_succ i.isLt.le))}
    (h : (e, r) ∈ (ofShape X).link i f j) (a : Fin n → ℝ)
    (ha : ∀ d : Fin n, (d : ℕ) < i → a d = 0) :
    ((0, a) : Canon.Bordism.Ambient n) ∈ Submodule.span ℝ (range r.vec) := by
  obtain ⟨R, P, hP⟩ := exists_linkPiece_frameCylinder hin (hX f) j
  have hM := isLinkDouble_pieceSet hin (hX f) hP
  obtain ⟨x, hx, -, he⟩ := (hM.exists_link_iff e).1 ⟨r, h⟩
  exact (hM.mem_span_iff e r h x hx he _).2
    ⟨⟨0, Submodule.zero_mem _, funext fun p ↦ by simp [extendZero]⟩, ha⟩

variable {v : ExtSimplex l → ConfigMember (ofShape X) m K} {q : StablePBordTuple n n m K l}
  {β : Fin m}

/-- The walls of a representative of a member are zero on the radial vector. -/
theorem wall_radial_of_memberRep (hk : k ≤ n) (hv : IsConfigFamily v) {i : Fin k}
    {s : TotalInf n l} {r : StratumRep (ofShape X) i.succ} (hr : memberRep v i.succ β s r) :
    ∀ (j : ℕ) e pt V (a : Fin n → ℝ), (∀ d : Fin n, (d : ℕ) ≠ i → a d = 0) →
      ((e, (0, a)), (pt, V)) ∈ r.walls j → V = 0 :=
  ((hv.member _).walls β _ ((memberRep_iff hk hv).1 hr).2.1 _ ((memberRep_iff hk hv).1 hr).2.2
    i r rfl).2

/-- **The collars.**  Below a continuous positive width in the radial coordinate the graph of the
stratum `j` is the product of that of the stratum `i + 1` with the cones on the links, along the
identification read from the walls. -/
theorem exists_width_familyGraph (hk : k ≤ n) {i : Fin k} (hX : ∀ α, X.IsLinkFibre i α)
    (hv : IsConfigFamily v) (hq : q.toFamily.member = fun s ↦ (v s).base)
    (j : Fin ((i : ℕ) + 1)) (β : Fin m) :
    ∃ ε : (Fin n → ℝ) × ExtSimplex l → ℝ, ContinuousOn ε (boxFamily q.1.1) ∧
      (∀ p ∈ boxFamily q.1.1, 0 < ε p) ∧
      X.IsCollared i j ε (familyGraph v i.succ β)
        (familyGraph v (j.castLE (Nat.succ_le_succ i.isLt.le)) β)
        (decodeWall X i j (memberRep v i.succ β)) := by
  have hbox : ∀ p ∈ boxFamily q.1.1, p.1 ∈ timeBox (v p.2).base := fun p hp ↦ by
    rw [← show q.toFamily.member p.2 = (v p.2).base from congrFun hq p.2]
    exact hp
  obtain ⟨ε, hεc, hε, hgood⟩ := exists_continuousOn_width
    (Φ := fun p c ↦ IsCollarAt (v p.2) β i p.1 c) (fun _ _ _ hle h ↦ h.mono hle)
    fun p hp ↦ hv.collar β i p (hbox p hp)
  refine ⟨ε, hεc, hε, fun z hz ↦ ?_⟩
  have h := isWallData_memberRep (β := β) hk hX hv hq j
  refine h.mem_coneGraph_iff (i.isLt.trans_le hk) (isLinkRead_of_isLinkFibre hX j)
    (fun s r hr ↦ wall_radial_of_memberRep hk hv hr _)
    (Rj := memberRep v (j.castLE (Nat.succ_le_succ i.isLt.le)) β) (fun _ ↦ Iff.rfl) fun r'' ↦ ?_
  obtain ⟨⟨⟨y, t, s⟩, vec⟩, val⟩ := z
  have hin : ∀ {y' : ℕ → ℝ} {u : ConfigValue (ofShape X)},
      ((y', t), u) ∈ memberStrata (v s) β → (t, s) ∈ boxFamily q.1.1 := fun hu ↦
    mem_boxFamily_of_mem_part hq (((hv.member s).mem_memberStrata_iff hk).1 hu).2.1
  let u : ConfigValue (ofShape X) := mkValue (j.castLE (Nat.succ_le_succ i.isLt.le)) r''
  have hcol : (t, s) ∈ boxFamily q.1.1 →
      (((y, t), u) ∈ memberStrata (v s) β ↔ ((y, t), u) ∈ coneAt i (memberStrata (v s) β)) :=
    fun hb ↦ hgood _ hb ((y, t), u) rfl (Nat.lt_succ_iff.1 j.2) hz
  constructor
  · intro hr''
    obtain ⟨⟨⟨yS, tS⟩, w⟩, hS, r, hw, a, ha, j', e, rL, hrL, pt, r', hover, h1, h2⟩ :=
      (hcol (hin hr'')).1 hr''
    obtain rfl : j' = j :=
      Fin.ext (congrArg (fun u : ConfigValue (ofShape X) ↦ (u.1 : ℕ)) h2).symm
    obtain rfl : t = tS := congrArg Prod.snd h1
    refine ⟨(yS, t, s), r, ?_, a, ha, e, rL, hrL, pt, r', hover,
      Prod.ext (congrArg Prod.fst h1 :) rfl, h2⟩
    show ((yS, t), mkValue i.succ r) ∈ memberStrata (v s) β
    exact hw ▸ hS
  · rintro ⟨⟨yS, tS, sS⟩, r, hr, a, ha, e, rL, hrL, pt, r', hover, h1, h2⟩
    obtain ⟨rfl, rfl⟩ : t = tS ∧ s = sS :=
      ⟨congrArg (fun x ↦ x.2.1) h1, congrArg (fun x ↦ x.2.2) h1⟩
    exact (hcol (hin hr)).2 ⟨((yS, t), mkValue i.succ r), hr, r, rfl, a, ha, j, e, rL, hrL, pt,
      r', hover, Prod.ext (congrArg Prod.fst h1 :) rfl, h2⟩

/-- **Agreement at corners.**  Below a continuous positive width the identifications of the walls
read from the walls agree with those inside the links. -/
theorem exists_width_familyWalls (hk : k ≤ n) (hX : ∀ i α, X.IsLinkFibre i α)
    (hB : ∀ i, X.IsLinkBundle i) (hv : IsConfigFamily v)
    (hq : q.toFamily.member = fun s ↦ (v s).base) (i : Fin k) (i' : Fin (i : ℕ))
    (j : Fin ((i' : ℕ) + 1)) (β : Fin m) :
    ∃ ε : (Fin n → ℝ) × ExtSimplex l → ℝ, ContinuousOn ε (boxFamily q.1.1) ∧
      (∀ p ∈ boxFamily q.1.1, 0 < ε p) ∧
      X.IsNested i i' j ε (familyGraph v i.succ β)
        (decodeWall X i (j.castLE (Nat.succ_le_succ i'.isLt.le)) (memberRep v i.succ β))
        (decodeWall X i i'.succ (memberRep v i.succ β))
        (decodeWall X (i'.castLE i.isLt.le) j
          (memberRep v (i'.castLE i.isLt.le).succ β)) := by
  have hbox : ∀ p ∈ boxFamily q.1.1, p.1 ∈ timeBox (v p.2).base := fun p hp ↦ by
    rw [← show q.toFamily.member p.2 = (v p.2).base from congrFun hq p.2]
    exact hp
  obtain ⟨ε, hεc, hε, hgood⟩ := exists_continuousOn_width
    (Φ := fun p c ↦ IsCollarAt (v p.2) β i p.1 c ∧ IsTranslatedAt (v p.2) β i i' p.1 c)
    (fun _ _ _ hle h ↦ ⟨h.1.mono hle, h.2.mono hle⟩) fun p hp ↦ by
      obtain ⟨c, hc, h⟩ := hv.collar β i p (hbox p hp)
      obtain ⟨c', hc', h'⟩ := hv.translated β i i' p (hbox p hp)
      exact ⟨min c c', lt_min hc hc', (h.and h').mono fun _ hh ↦
        ⟨hh.1.mono (min_le_left _ _), hh.2.mono (min_le_right _ _)⟩⟩
  refine ⟨ε, hεc, hε, fun zS hS eS heS y e' p p' a a' b b' ha haε ha' ha'ε hb hy hp hp' ↦ ?_⟩
  have hin : (i : ℕ) < n := i.isLt.trans_le hk
  have hii' := isWallData_memberRep (β := β) hk (hX i) hv hq i'.succ
  obtain ⟨r₀, hr₀, -⟩ := id hS
  have hts : zS.1.1.2 ∈ boxFamily q.1.1 :=
    mem_boxFamily_of_mem_part hq ((memberRep_iff hk hv).1 hr₀).2.1
  refine IsWallData.mem_nested (c := ε zS.1.1.2) (a := a)
    (isWallData_memberRep hk (hX i) hv hq _) hii'
    (isWallData_memberRep hk (hX _) hv hq j) hin (isLinkRead_of_isLinkFibre (hX i) _)
    (fun s r hr ↦ wall_radial_of_memberRep hk hv hr)
    (fun f e r'' h ↦ single_box_mem_span hin (hX i) f h)
    (eq_of_mem_linkWall (hB i)) (linkWall_radial_eq_zero (hX i))
    hS heS hb (fun r rL pt r' hr hrL hover ↦ ?_) (fun r hr ↦ ?_) ha' ha'ε hy hp hp'
  · obtain ⟨hpos, hmem, -⟩ := (memberRep_iff hk hv).1 hr
    refine ((hgood _ hts).1 ((pt + (Pi.single (radialCoord k i) a + zS.1.1.1), zS.1.1.2.1),
      mkValue (i'.castLE i.isLt.le).succ r') rfl
      (Nat.succ_le_of_lt i'.isLt) ?_).2
      ⟨_, hr, r, rfl, a, ha, i'.succ, _, rL, hrL, pt, r', hover, rfl, rfl⟩
    have hpt : pt (radialCoord k i) = 0 :=
      ((hii'.walls _ _ hr).support _ _ hover.offset _
        fun ⟨d, hd⟩ ↦ linkCoord_ne_radialCoord i.isLt d hd).1
    have hyS : zS.1.1.1 (radialCoord k i) = 0 := by
      refine (hii'.support _ _ hr _ ?_).1
      have := i.isLt
      unfold radialCoord
      rintro (h' | ⟨h', -⟩) <;> omega
    show (pt + (Pi.single (radialCoord k i) a + zS.1.1.1) : ℕ → ℝ) (radialCoord k i) < _
    simpa [hpt, hyS] using haε
  · obtain ⟨-, hmem, hval⟩ := (memberRep_iff hk hv).1 hr
    exact (hgood _ hts).2 _ hmem rfl r hval

end CobordismSingularities.Structured.Excision
