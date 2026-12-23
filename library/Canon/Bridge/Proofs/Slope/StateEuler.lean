import Canon.Bridge.Proofs.Topology.CoverEuler
import Canon.Other.Proofs.Lemmas.Knot.StateSurface.SurfaceCover

/-!
# The Euler characteristic of the surface of an adequate state

The open surface of the all-`A` state deformation retracts, circle by circle, to the discs below
the circles, and its pieces meet in the middles of the bands. Hence its Euler characteristic is
the number of circles less the number of crossings.

## Main results

* `Canon.StateSurface.Crossings.hasEulerChar_covering`
* `Canon.StateSurface.Crossings.hasEulerChar_openStateSurface`
-/

noncomputable section

open Set Topology

namespace Canon.StateSurface

/-- A subset of a subspace is homeomorphic to its intersection with the subspace. -/
def preimageHomeomorphInter {α : Type*} [TopologicalSpace α] (O A : Set α) :
    (Subtype.val ⁻¹' A : Set O) ≃ₜ ↥(A ∩ O) where
  toFun q := ⟨q.1.1, q.2, q.1.2⟩
  invFun q := ⟨⟨q.1, q.2.2⟩, q.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

namespace Crossings

variable {D : LinkDiagram} {L : Link} (X : Crossings D L) (hfree : ∀ i, ∃ x, X.comp x = i)
  (hne : ∀ c, X.stateCircle (cornerSlot c true) ≠ X.stateCircle (cornerSlot c false))

/-- A point of a piece is in a band or in the cells of the circle. -/
theorem mem_bands_or_wallFloor {x : Fin D.numCrossings × Fin 4} {q : (ℝ × ℝ) × ℝ}
    (hq : q ∈ X.pieceSet x) : q ∈ (⋃ c, X.bandPoint c '' band) ∪ X.wallFloor x := by
  rcases hq with h | ⟨c, σ, -, w, hw, rfl⟩
  exacts [Or.inr h, Or.inl (mem_iUnion.2 ⟨c, w, hw.1, rfl⟩)]

include hne in
/-- Sliding a point of a piece along its band stays in the piece and off the link, starts at the
point and ends in the cells of the circle. -/
theorem slide_mem {x : Fin D.numCrossings × Fin 4} {q : (ℝ × ℝ) × ℝ}
    (hq : q ∈ X.pieceSet x ∩ X.openStateSurface) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    X.slide x (q, t) ∈ X.pieceSet x ∩ X.openStateSurface ∧ X.slide x (q, 0) = q ∧
      X.slide x (q, 1) ∈ X.wallFloor x := by
  classical
  obtain ⟨h | ⟨c, σ, he, w, hw, rfl⟩, hq⟩ := hq
  · simp only [X.slide_wallFloor hne h]
    exact ⟨⟨Or.inl h, hq⟩, trivial, h⟩
  have hone := (bandSlide_mem hw (t := 1) ⟨zero_le_one, le_rfl⟩).1.1
  obtain ⟨hm, harc, htop⟩ := bandSlide_mem hw ht
  have hz : |w.2| < 1 := X.abs_lt_one_of_bandPoint hw.1 hq
  have hd := X.depth_le x
  simp only [X.slide_bandPoint x c hw.1, X.side_eq_decide hne he]
  refine ⟨⟨Or.inr ⟨c, σ, he, _, hm, rfl⟩, X.bandPoint_mem_openStateSurface hm.1 hz⟩,
    by rw [bandSlide_zero σ hw.1], Or.inl ⟨?_, ?_, ?_⟩⟩
  · refine (X.square_mem_stateCircle_iff c (mem_openSquare_of_mem_band hone) x).2 ?_
    cases σ
    exacts [Or.inr ⟨harc, he.symm⟩, Or.inl ⟨harc, he.symm⟩]
  · show X.depth x ≤ w.2
    linarith [(abs_lt.1 hz).1]
  · exact (X.isBelowEdge_square_iff
      (mem_outerSquare_of_norm_le (abs_add_abs_le_of_mem_band hone)) harc).2 htop.ge

/-- Lowering a point of the cells of a circle to the depth of its disc stays in the cells and
off the link. -/
theorem lower_mem {x : Fin D.numCrossings × Fin 4} {q : (ℝ × ℝ) × ℝ} (hq : q ∈ X.wallFloor x)
    (ho : q ∈ X.openStateSurface) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((q.1, (1 - t) * q.2 + t * X.depth x) : (ℝ × ℝ) × ℝ) ∈
      X.pieceSet x ∩ X.openStateSurface := by
  obtain ⟨hc, hd, hb⟩ | ⟨hc, hd⟩ := hq
  · have hle : (1 - t) * q.2 + t * X.depth x ≤ q.2 := by nlinarith [ht.1]
    have hge : X.depth x ≤ (1 - t) * q.2 + t * X.depth x := by nlinarith [ht.2]
    have hb' : X.IsBelowEdge q.1 ((1 - t) * q.2 + t * X.depth x) := by
      rcases hb with ⟨i, s, e, hn, hz⟩ | ⟨c, σ, u, hu, hu1, e, hz⟩
      · exact Or.inl ⟨i, s, e, hn, hle.trans hz⟩
      · exact Or.inr ⟨c, σ, u, hu, hu1, e, hle.trans hz⟩
    refine ⟨Or.inl (Or.inl ⟨hc, hge, hb'⟩), Or.inr (mem_iUnion.2 ⟨x, Or.inl ⟨hc, hge, hb'⟩⟩),
      fun hlink => ?_⟩
    -- a point under the edge that is on the link is on the edge itself
    obtain ⟨i, s, e, hz⟩ := planeHeight_mem_image_iff.1 hlink
    have hzq : q.2 ≤ L.curve i s 2 := X.le_height_of_isBelowEdge (e ▸ hb)
    exact ho.2 (planeHeight_mem_image_iff.2 ⟨i, s, e, le_antisymm (hz.trans_le hle) hzq⟩)
  · have hd : q.2 = X.depth x := hd
    rw [show (1 - t) * q.2 + t * X.depth x = q.2 by rw [hd]; ring]
    exact ⟨Or.inl (Or.inr ⟨hc, hd⟩), ho⟩

/-- The disc of a circle is in the piece of the circle and off the link. -/
theorem stateFloor_subset (x : Fin D.numCrossings × Fin 4) :
    X.stateFloor x ⊆ X.pieceSet x ∩ X.openStateSurface := fun q hq =>
  ⟨Or.inl (Or.inr hq), Or.inr (mem_iUnion.2 ⟨x, Or.inr hq⟩), fun hlink => by
    obtain ⟨i, s, -, hz⟩ := planeHeight_mem_image_iff.1 hlink
    linarith [(abs_le.1 (X.abs_height_le i s)).1, X.depth_le x,
      show q.2 = X.depth x from hq.2]⟩

include hfree hne in
/-- A piece of the open surface is contractible: it deforms onto the disc of its circle. -/
theorem contractibleSpace_piece (x : Fin D.numCrossings × Fin 4) :
    ContractibleSpace (Subtype.val ⁻¹' X.pieceSet x : Set X.openStateSurface) := by
  let P := X.pieceSet x ∩ X.openStateSurface
  have hsl := X.continuousOn_slide hfree hne x
  have hsl' : ∀ {A : Type} [TopologicalSpace A] (g : A → P) (s : A → ℝ), Continuous g →
      Continuous s → Continuous fun a => X.slide x ((g a).1, s a) := fun g s hg hs =>
    hsl.comp_continuous ((continuous_subtype_val.comp hg).prodMk hs)
      fun a => ⟨X.mem_bands_or_wallFloor (g a).2.1, mem_univ _⟩
  have hcl : ∀ q ∈ X.wallFloor x, q.1 ∈ closure (X.stateDisc x) := by
    rintro q (⟨hc, -, -⟩ | ⟨hc, -⟩)
    · rw [X.closure_stateDisc hfree x]
      exact Or.inr hc
    · exact hc
  let e : closure (X.stateDisc x) ≃ₜ X.stateFloor x :=
    { toFun := fun p => ⟨(p.1, X.depth x), p.2, rfl⟩
      invFun := fun q => ⟨q.1.1, q.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun q => Subtype.ext (Prod.ext rfl q.2.2.symm) }
  have := X.contractibleSpace_closure_stateDisc hfree x
  have : ContractibleSpace (X.stateFloor x) := e.symm.contractibleSpace
  let ι : C(X.stateFloor x, P) := ⟨fun q => ⟨q.1, X.stateFloor_subset x q.2⟩, by fun_prop⟩
  let r : C(P, X.stateFloor x) := (e : C(closure (X.stateDisc x), X.stateFloor x)).comp
    ⟨fun q => ⟨(X.slide x (q.1, 1)).1,
        hcl _ (X.slide_mem hne q.2 ⟨zero_le_one, le_rfl⟩).2.2⟩,
      (hsl' id (fun _ => 1) continuous_id continuous_const).fst.subtype_mk _⟩
  have hslide : ∀ (q : P), X.slide x (q.1, 1) ∈ X.wallFloor x ∧
      X.slide x (q.1, 1) ∈ X.openStateSurface := fun q =>
    ⟨(X.slide_mem hne q.2 ⟨zero_le_one, le_rfl⟩).2.2,
      (X.slide_mem hne q.2 ⟨zero_le_one, le_rfl⟩).1.2⟩
  let H₁ : C(unitInterval × P, P) :=
    ⟨fun a => ⟨X.slide x (a.2.1, a.1), (X.slide_mem hne a.2.2 a.1.2).1⟩,
      (hsl' (fun a : unitInterval × P => a.2) (fun a => (a.1 : ℝ)) continuous_snd
        (continuous_subtype_val.comp continuous_fst)).subtype_mk _⟩
  let H₂ : C(unitInterval × P, P) :=
    ⟨fun a => ⟨((X.slide x (a.2.1, 1)).1,
        (1 - (a.1 : ℝ)) * (X.slide x (a.2.1, 1)).2 + a.1 * X.depth x),
        X.lower_mem (hslide a.2).1 (hslide a.2).2 a.1.2⟩,
      (by
        have := hsl' (fun a : unitInterval × P => a.2) (fun _ => 1) continuous_snd
          continuous_const
        fun_prop : Continuous fun a : unitInterval × P => ((X.slide x (a.2.1, 1)).1,
          (1 - (a.1 : ℝ)) * (X.slide x (a.2.1, 1)).2 + a.1 * X.depth x)).subtype_mk _⟩
  have hid : (ι.comp r).Homotopic (ContinuousMap.id P) := by
    let f : C(P, P) := H₁.comp ((ContinuousMap.const P 1).prodMk (ContinuousMap.id P))
    refine (ContinuousMap.Homotopic.trans (g := f) ?_ ?_).symm
    · exact ⟨⟨H₁, fun q => Subtype.ext (X.slide_mem hne q.2 ⟨le_rfl, zero_le_one⟩).2.1,
        fun q => rfl⟩⟩
    · exact ⟨⟨H₂, fun q => Subtype.ext (by simp [H₂, H₁, f]),
        fun q => Subtype.ext (Prod.ext rfl (by simp [H₂, ι, r, e]))⟩⟩
  have hri : r.comp ι = ContinuousMap.id _ := ContinuousMap.ext fun q => Subtype.ext <| by
    show ((X.slide x (q.1, 1)).1, X.depth x) = q.1
    rw [X.slide_wallFloor hne (Or.inr q.2) 1]
    exact Prod.ext rfl q.2.2.symm
  have hP : ContractibleSpace P :=
    (⟨r, ι, hid, hri ▸ ContinuousMap.Homotopic.refl _⟩ :
      ContinuousMap.HomotopyEquiv P (X.stateFloor x)).contractibleSpace
  exact (preimageHomeomorphInter X.openStateSurface (X.pieceSet x)).contractibleSpace

/-- The middle of a band in its two coordinates. -/
def gateModel (a : ℝ × ℝ) : (ℝ × ℝ) × ℝ :=
  ((a.1 * (1 + a.2) / 2, a.1 * (1 - a.2) / 2), a.2)

/-- The middle of a band is the image of an open rectangle. -/
theorem gateSet_eq_image (c : Fin D.numCrossings) :
    X.gateSet c = (X.bandPoint c ∘ gateModel) '' (Ioo (-(1 / 2)) (1 / 2) ×ˢ Ioo (-1) 1) := by
  rw [image_comp, gateSet]
  refine congrArg _ (Set.ext fun w => ⟨fun ⟨⟨_, _, hp⟩, hs, hz⟩ => ?_, ?_⟩)
  · exact ⟨(w.1.1 + w.1.2, w.2), ⟨abs_lt.1 hs, abs_lt.1 hz⟩, Prod.ext
      (Prod.ext (by simp only [gateModel]; linarith) (by simp only [gateModel]; linarith)) rfl⟩
  · rintro ⟨⟨s, z⟩, ⟨hs, hz⟩, rfl⟩
    have e : s * (1 + z) / 2 + s * (1 - z) / 2 = s := by ring
    have := abs_lt.2 hs
    simp only [gateModel, band, mem_ofPred_eq, e]
    exact ⟨⟨by linarith, (abs_lt.2 hz).le, by ring⟩, this, abs_lt.2 hz⟩

/-- The middle of a band is contractible. -/
theorem contractibleSpace_gate (c : Fin D.numCrossings) :
    ContractibleSpace (Subtype.val ⁻¹' X.gateSet c : Set X.openStateSurface) := by
  let R : Set (ℝ × ℝ) := Icc (-(1 / 2)) (1 / 2) ×ˢ Icc (-1) 1
  have : CompactSpace R := isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  have hband : ∀ a ∈ R, gateModel a ∈ band := by
    rintro ⟨s, z⟩ ⟨hs, hz⟩
    have e : s * (1 + z) / 2 + s * (1 - z) / 2 = s := by ring
    simp only [gateModel, band, mem_ofPred_eq, e]
    exact ⟨(abs_le.2 hs).trans (by norm_num), abs_le.2 hz, by ring⟩
  have hc : Continuous (X.bandPoint c ∘ gateModel) :=
    ((X.continuous_square c).prodMap continuous_id).comp (by unfold gateModel; fun_prop)
  let g : R → (ℝ × ℝ) × ℝ := fun a => X.bandPoint c (gateModel a)
  have hg : IsClosedEmbedding g := Continuous.isClosedEmbedding
    (hc.comp continuous_subtype_val) fun a b hab => by
      obtain ⟨-, h⟩ := X.bandPoint_inj (hband _ b.2) (hband _ a.2) hab
      simp only [gateModel, Prod.mk.injEq] at h
      exact Subtype.ext (Prod.ext (by linarith [h.1.1, h.1.2]) h.2)
  let O : Set (ℝ × ℝ) := Ioo (-(1 / 2)) (1 / 2) ×ˢ Ioo (-1) 1
  have hOR : O ⊆ R := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have : ContractibleSpace O := ((convex_Ioo _ _).prod (convex_Ioo _ _)).contractibleSpace
    ⟨(0, 0), ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  have himg : g '' (Subtype.val ⁻¹' O) = X.gateSet c ∩ X.openStateSurface := by
    rw [inter_eq_left.2 ((X.gateSet_subset c true).trans inter_subset_left), X.gateSet_eq_image c]
    ext q
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a.1, ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, hOR ha⟩, ha, rfl⟩
  exact ((preimageHomeomorphInter _ _).trans ((Homeomorph.setCongr himg.symm).trans
    ((hg.isEmbedding.homeomorphImage _).symm.trans (preimageSubsetHomeomorph hOR)))).contractibleSpace

include hfree in
/-- The middle of a band is open in the open surface. -/
theorem isOpen_gate (c : Fin D.numCrossings) :
    IsOpen (Subtype.val ⁻¹' X.gateSet c : Set X.openStateSurface) := by
  let K : Set ((ℝ × ℝ) × ℝ) := (⋃ d ∈ {d | d ≠ c}, X.bandPoint d '' band) ∪
    (⋃ x, X.wallFloor x) ∪ X.bandPoint c '' (band ∩ {w | 1 / 2 ≤ |w.1.1 + w.1.2|})
  have hcont : ∀ d, Continuous (X.bandPoint d) := fun d =>
    (X.continuous_square d).prodMap continuous_id
  have hK : IsClosed K := by
    refine (((Set.toFinite _).isClosed_biUnion fun d _ =>
      (isCompact_band.image (hcont d)).isClosed).union ?_).union ?_
    · exact isClosed_iUnion_of_finite fun x => (X.isCompact_wallFloor hfree x).isClosed
    · exact ((isCompact_band.inter_right (isClosed_le continuous_const (by fun_prop))).image
        (hcont c)).isClosed
  convert hK.isOpen_compl.preimage continuous_subtype_val using 1
  ext ⟨q, hq⟩
  simp only [mem_preimage, mem_compl_iff]
  constructor
  · rintro ⟨w, ⟨hw, hs, -⟩, rfl⟩ ((h | h) | h)
    · obtain ⟨d, hd, v, hv, e⟩ := mem_iUnion₂.1 h
      exact hd (X.bandPoint_inj hw hv e).1
    · obtain ⟨x, hx⟩ := mem_iUnion.1 h
      obtain ⟨σ, -, he, -⟩ := X.stateBand_inter_wallFloor hw hx
      have := abs_lt.1 hs
      cases σ <;> simp only [side, if_true, Bool.false_eq_true, if_false] at he <;> linarith
    · obtain ⟨v, ⟨hv, hv'⟩, e⟩ := h
      obtain ⟨-, rfl⟩ := X.bandPoint_inj hw hv e
      exact absurd hs (not_lt.2 hv')
  · intro h
    rcases hq.1 with hb | hy
    · obtain ⟨d, w, hw, rfl⟩ := mem_iUnion.1 hb
      obtain rfl : d = c := by
        by_contra hd
        exact h (Or.inl (Or.inl (mem_iUnion₂.2 ⟨d, hd, w, hw, rfl⟩)))
      refine ⟨w, ⟨hw, lt_of_not_ge fun hle => ?_, X.abs_lt_one_of_bandPoint hw hq⟩, rfl⟩
      exact h (Or.inr ⟨w, ⟨hw, hle⟩, rfl⟩)
    · obtain ⟨x, hx⟩ := mem_iUnion.1 hy
      exact absurd (Or.inl (Or.inr (mem_iUnion.2 ⟨x, hx⟩))) h

include hfree in
/-- A covering with `k` sheets of the open surface of an adequate code has `k` times the number
of circles less the number of crossings as its Euler characteristic. -/
theorem hasEulerChar_covering (hA : D.toUnorientedDiagram.IsAAdequate) {E : Type}
    [TopologicalSpace E] {p : E → X.openStateSurface} (hp : IsCoveringMap p) {k : ℕ}
    (hk : ∀ q, Nat.card (p ⁻¹' {q}) = k) (hk0 : k ≠ 0) :
    HasEulerChar E (k * ((D.stateCircles ∅ : ℤ) - D.numCrossings)) := by
  classical
  let : Fintype (Vertex D) := Fintype.ofFinite _
  have hf0 : D.numFreeCircles = 0 := by
    rw [X.free, Nat.card_eq_zero]
    exact Or.inl ⟨fun ⟨i, hi⟩ => (hfree i).elim fun x hx => hi x hx⟩
  have hcirc : D.stateCircles ∅ = Fintype.card (Vertex D) := by
    rw [← Nat.card_eq_fintype_card]
    refine (D.toUnorientedDiagram.stateCircles_eq ∅).trans ?_
    simp [hf0]
  have hne' := X.stateCircle_cornerSlot_ne hfree hA
  let C := X.surfaceCover hfree hA
  have := IsCoveringMap.hasEulerChar_of_graphCover hp hk hk0 (piece := C.piece) (gate := C.gate)
    (src := C.src) (tgt := C.tgt) C.isOpen_piece (X.isOpen_gate hfree)
    (fun v => X.contractibleSpace_piece hfree hne' v.out) X.contractibleSpace_gate
    C.exists_mem_piece
    (fun c h => hne' c ((X.stateCircle_eq_iff_stateSetoid hfree).2 (Quotient.exact h)))
    C.gate_subset
    (fun c d hcd => disjoint_left.2 fun q hc hd => by
      obtain ⟨v, hv, e⟩ := hc
      obtain ⟨w, hw, e'⟩ := hd
      exact hcd (X.bandPoint_inj hv.1 hw.1 (e'.trans e.symm)).1.symm)
    C.exists_gate
  simpa [hcirc] using this

include hfree in
/-- The Euler characteristic of the open surface of an adequate code is the number of circles
less the number of crossings. -/
theorem hasEulerChar_openStateSurface (hA : D.toUnorientedDiagram.IsAAdequate) :
    HasEulerChar X.openStateSurface ((D.stateCircles ∅ : ℤ) - D.numCrossings) := by
  have hid : IsCoveringMap (id : X.openStateSurface → X.openStateSurface) :=
    isCoveringMap_iff_isCoveringMapOn_univ.2
      (IsClosedMap.id.isCoveringMapOn_of_isLocalHomeomorphOn (fun x _ => finite_singleton x)
        fun x _ => ⟨OpenPartialHomeomorph.refl _, mem_univ x, rfl⟩)
  simpa using X.hasEulerChar_covering hfree hA hid (k := 1) (fun q => by simp) one_ne_zero

end Crossings

end Canon.StateSurface

end
