/-
Straightening a band with one special point in a frame round part of a diagram.
-/
import Canon.FoamCategories.Ball.Proofs.LocalComparisons.FrameCorner
import Canon.Lemmas.FloerLinks.SameLink.Strips

/-!
# One special point to a band of a frame

A band of a frame that holds a single special point is crossed by plain pieces of the diagram and
holds the star of this point.  The plain pieces are straightened, then the star is put in place.
What the diagram has at the same levels outside the frame is left alone.

## Main results

* `FloerLinks.InnerMoves.exists_moves_strip`: a band is straightened.
-/

open Set Filter Topology AffineMap GlFoam FoamCat

namespace FloerLinks.InnerMoves

open SameLink

/-- The part of a segment in a band. -/
def framedPiece (D : DrawnDiagram) (ε a b M : ℝ) (e : Fin D.numEdges) : Set (ℝ × ℝ) :=
  segment ℝ (D.tail e) (D.head e) ∩ closedRegion (band ε a b M)

variable {D : DrawnDiagram} {ε A M a b : ℝ} {T : Finset ℝ} {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {z : ℝ × ℝ}
  {e e' : Fin D.numEdges}

/-- A segment that meets a band of the frame at levels between its sides has all of its points at
these levels in the band. -/
theorem IsFramed.framedPiece_eq (F : IsFramed D ε A M) (ha : -A ≤ a) (hb : b ≤ A)
    (hne : (framedPiece D ε a b M e).Nonempty) :
    framedPiece D ε a b M e = segment ℝ (D.tail e) (D.head e) ∩ {x | tilt ε x ∈ Icc a b} := by
  refine Subset.antisymm (fun x hx => ⟨hx.1, (mem_closedRegion_band.1 hx.2).1⟩) ?_
  set P := segment ℝ (D.tail e) (D.head e) ∩ {x | tilt ε x ∈ Icc a b}
  have hconv : Convex ℝ P :=
    (convex_segment _ _).inter ((convex_Icc a b).linear_preimage (tilt ε))
  have hint := (hconv.isPreconnected.image Prod.snd continuous_snd.continuousOn).ordConnected
  obtain ⟨x₀, hx₀, hx₀K⟩ := hne
  obtain ⟨ht₀, hy₀⟩ := mem_closedRegion_band.1 hx₀K
  have hrim : ∀ y, (y = -M ∨ y = M) → y ∉ Prod.snd '' P := by
    rintro y hy ⟨w, hw, rfl⟩
    have h' := F.height w (mem_iUnion.2 ⟨e, hw.1⟩) (mem_closedRegion_band.2
      ⟨Icc_subset_Icc ha hb hw.2, by
        rcases hy with h | h <;> rw [h] <;> constructor <;> linarith [F.M_pos]⟩)
    rcases hy with h | h <;> rw [h] at h'
    exacts [lt_irrefl _ h'.1, lt_irrefl _ h'.2]
  intro x hx
  refine ⟨hx.1, mem_closedRegion_band.2 ⟨hx.2, not_lt.1 fun h => ?_, not_lt.1 fun h => ?_⟩⟩
  · exact hrim (-M) (Or.inl rfl) (hint.out (mem_image_of_mem _ hx)
      (mem_image_of_mem _ (show x₀ ∈ P from ⟨hx₀, ht₀⟩)) ⟨h.le, hy₀.1⟩)
  · exact hrim M (Or.inr rfl) (hint.out
      (mem_image_of_mem _ (show x₀ ∈ P from ⟨hx₀, ht₀⟩)) (mem_image_of_mem _ hx) ⟨hy₀.2, h.le⟩)

/-- The setting of a band between levels of a frame. -/
structure IsFramedBand (D : DrawnDiagram) (ε A M a b : ℝ) (T : Finset ℝ) : Prop where
  /-- The frame is round part of the diagram. -/
  framed : IsFramed D ε A M
  /-- The levels lie in the frame. -/
  levels : ∀ t ∈ T, t ∈ Ioo (-A) A
  /-- The lower side is a level. -/
  left_mem : a ∈ insert (-A) (insert A T)
  /-- The upper side is a level. -/
  right_mem : b ∈ insert (-A) (insert A T)
  /-- The lower side lies in the frame. -/
  left_le : -A ≤ a
  /-- The upper side lies in the frame. -/
  right_le : b ≤ A
  /-- The sides are apart. -/
  lt : a < b
  /-- No level is inside. -/
  gap : ∀ t ∈ T, t ∉ Ioo a b

/-- The setting of a band with one special point in it. -/
structure IsFramedStrip (D : DrawnDiagram) (ε A M a b : ℝ) (T : Finset ℝ) (z : ℝ × ℝ) :
    Prop extends IsFramedBand D ε A M a b T where
  /-- The point is special. -/
  special : z ∈ specialPoints D
  /-- The point is inside. -/
  inside : z ∈ openRegion (band ε a b M)
  /-- It is the only special point in the band. -/
  only : ∀ x ∈ specialPoints D, x ∈ closedRegion (band ε a b M) → x = z

namespace IsFramedBand

variable (S : IsFramedBand D ε A M a b T)
include S

/-- A point of a piece has a height between the edges. -/
theorem height {x : ℝ × ℝ} (hx : x ∈ diagramSupport D) (hxK : x ∈ closedRegion (band ε a b M)) :
    x.2 ∈ Ioo (-M) M :=
  S.framed.height x hx (mem_closedRegion_band.2
    ⟨Icc_subset_Icc S.left_le S.right_le (mem_closedRegion_band.1 hxK).1,
      (mem_closedRegion_band.1 hxK).2⟩)

/-- A point of the diagram at a side of the band is fixed. -/
theorem fixed (hh : IsGridMap D ε A M T h) {x : ℝ × ℝ} (hx : x ∈ diagramSupport D)
    (hxK : x ∈ closedRegion (band ε a b M)) (hxt : tilt ε x = a ∨ tilt ε x = b) : h x = x := by
  obtain ⟨hxab, hx2⟩ := mem_closedRegion_band.1 hxK
  have hxF : x ∈ closedRegion (band ε (-A) A M) :=
    mem_closedRegion_band.2 ⟨Icc_subset_Icc S.left_le S.right_le hxab, hx2⟩
  have key : ∀ t ∈ insert (-A) (insert A T), tilt ε x = t → h x = x := fun t ht htx => by
    rcases Finset.mem_insert.1 ht with rfl | ht
    · exact hh.fixed x hxF fun h' => (mem_openRegion_band.1 h').1.1.ne' htx
    rcases Finset.mem_insert.1 ht with rfl | ht
    · exact hh.fixed x hxF fun h' => (mem_openRegion_band.1 h').1.2.ne htx
    · exact hh.mark t ht x hx htx
  rcases hxt with hxt | hxt
  exacts [key a S.left_mem hxt, key b S.right_mem hxt]

/-- A crossing off the band is sent off it with its over branch. -/
theorem eventually_notMem (hh : IsGridMap D ε A M T h) {c : Fin D.numCrossings} {s : ℝ}
    (hc : point D (D.overEdge c) s ∉ closedRegion (band ε a b M)) :
    ∀ᶠ r in 𝓝 s, h (point D (D.overEdge c) r) ∉ openRegion (band ε a b M) := by
  filter_upwards [lineMap_continuous.continuousAt.preimage_mem_nhds
    ((isClosed_closedRegion _).isOpen_compl.mem_nhds hc)] with r hr h'
  exact hr (openRegion_subset_closedRegion (hh.mem_band_of_apply_mem S.framed.M_pos S.framed.A_pos
    S.left_mem S.right_mem S.left_le S.right_le h'))

/-- A point of a segment that meets the band is in it when its level is. -/
theorem mem_band (hne : (framedPiece D ε a b M e).Nonempty) {x : ℝ × ℝ}
    (hx : x ∈ segment ℝ (D.tail e) (D.head e)) (hxt : tilt ε x ∈ Icc a b) :
    x ∈ closedRegion (band ε a b M) :=
  ((S.framed.framedPiece_eq S.left_le S.right_le hne).symm ▸ ⟨hx, hxt⟩ :
    x ∈ framedPiece D ε a b M e).2

/-- An edge that meets the band and has no end at its levels spans it. -/
theorem spans (hne : (framedPiece D ε a b M e).Nonempty)
    (h1 : tilt ε (D.tail e) ∉ Icc a b) (h2 : tilt ε (D.head e) ∉ Icc a b) :
    a ∈ uIcc (tilt ε (D.tail e)) (tilt ε (D.head e)) ∧
      b ∈ uIcc (tilt ε (D.tail e)) (tilt ε (D.head e)) := by
  obtain ⟨x, hx, hxK⟩ := id hne
  have hxI := (mem_closedRegion_band.1 hxK).1
  obtain ⟨s, hs, rfl⟩ := mem_segment_iff.1 hx
  rw [tilt_point] at hxI
  have hab := S.lt
  rw [mem_Icc, not_and_or, not_le, not_le] at h1 h2
  simp only [mem_uIcc]
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · rcases le_total (tilt ε (D.tail e)) (tilt ε (D.head e)) with h | h <;>
      nlinarith [hs.1, hs.2, hxI.1]
  · exact ⟨Or.inl ⟨h1.le, by linarith⟩, Or.inl ⟨by linarith, h2.le⟩⟩
  · exact ⟨Or.inr ⟨h2.le, by linarith⟩, Or.inr ⟨by linarith, h1.le⟩⟩
  · rcases le_total (tilt ε (D.tail e)) (tilt ε (D.head e)) with h | h <;>
      nlinarith [hs.1, hs.2, hxI.2]

/-- A spanning piece in the band is a chord of it, with fixed ends. -/
theorem chord (hh : IsGridMap D ε A M T h) (hne : (framedPiece D ε a b M e).Nonempty)
    (ha : a ∈ uIcc (tilt ε (D.tail e)) (tilt ε (D.head e)))
    (hb : b ∈ uIcc (tilt ε (D.tail e)) (tilt ε (D.head e))) :
    segment ℝ (levelPoint D ε e a) (levelPoint D ε e b) = framedPiece D ε a b M e ∧
      IsChord (band ε a b M) (levelPoint D ε e a, levelPoint D ε e b) ∧
      h (levelPoint D ε e a) = levelPoint D ε e a ∧
      h (levelPoint D ε e b) = levelPoint D ε e b := by
  have hinj := S.framed.injOn
  have hab := S.lt
  have hseg : segment ℝ (levelPoint D ε e a) (levelPoint D ε e b) = framedPiece D ε a b M e :=
    (segment_levelPoint hinj hab.le ha hb).trans
      (S.framed.framedPiece_eq S.left_le S.right_le hne).symm
  have hta := tilt_levelPoint hinj e a
  have htb := tilt_levelPoint hinj e b
  obtain ⟨hsa, haK⟩ :=
    (hseg ▸ left_mem_segment ℝ _ _ : levelPoint D ε e a ∈ framedPiece D ε a b M e)
  obtain ⟨hsb, hbK⟩ :=
    (hseg ▸ right_mem_segment ℝ _ _ : levelPoint D ε e b ∈ framedPiece D ε a b M e)
  have hmemA : levelPoint D ε e a ∈ diagramSupport D := mem_iUnion.2 ⟨e, hsa⟩
  have hmemB : levelPoint D ε e b ∈ diagramSupport D := mem_iUnion.2 ⟨e, hsb⟩
  have h2a := S.height hmemA haK
  have h2b := S.height hmemB hbK
  have hao : levelPoint D ε e a ∉ openRegion (band ε a b M) := fun h' => by
    have := (mem_openRegion_band.1 h').1.1
    rw [hta] at this
    exact lt_irrefl _ this
  have hbo : levelPoint D ε e b ∉ openRegion (band ε a b M) := fun h' => by
    have := (mem_openRegion_band.1 h').1.2
    rw [htb] at this
    exact lt_irrefl _ this
  refine ⟨hseg, ⟨fun h' => hab.ne ((hta.symm.trans (congrArg _ h')).trans htb), haK, hao, hbK, hbo,
    openSegment_subset_openRegion haK hbK fun ℓ hℓ => ?_⟩, S.fixed hh hmemA haK (Or.inl hta),
    S.fixed hh hmemB hbK (Or.inr htb)⟩
  simp only [band, List.mem_cons, List.not_mem_nil, or_false] at hℓ
  rcases hℓ with rfl | rfl | rfl | rfl <;>
    simp [hta, htb, hab, neg_lt_iff_pos_add.1 h2a.1, h2a.2, -tilt_apply]

end IsFramedBand

namespace IsFramedStrip

variable (S : IsFramedStrip D ε A M a b T z)
include S

/-- The level of the point is between the sides. -/
theorem tilt_mem : tilt ε z ∈ Ioo a b :=
  (mem_openRegion_band.1 S.inside).1

/-- A common point of two pieces is the special point. -/
theorem eq_of_mem_pieces (hne : e ≠ e') {x : ℝ × ℝ} (hx : x ∈ framedPiece D ε a b M e)
    (hx' : x ∈ segment ℝ (D.tail e') (D.head e')) : x = z :=
  S.only x (mem_specialPoints_of_mem_segments hne hx.1 hx') hx.2

/-- An edge that meets the band away from the special point spans it. -/
theorem spans (hends : D.tail e ≠ z ∧ D.head e ≠ z) (hne : (framedPiece D ε a b M e).Nonempty) :
    a ∈ uIcc (tilt ε (D.tail e)) (tilt ε (D.head e)) ∧
      b ∈ uIcc (tilt ε (D.tail e)) (tilt ε (D.head e)) :=
  S.toIsFramedBand.spans hne
    (fun h => hends.1 (S.only _ (tail_mem_specialPoints e)
      (S.mem_band hne (left_mem_segment ℝ _ _) h)))
    fun h => hends.2 (S.only _ (head_mem_specialPoints e)
      (S.mem_band hne (right_mem_segment ℝ _ _) h))

/-- A ray from the special point ends on a side of the band. -/
theorem ray (hh : IsGridMap D ε A M T h) (hend : D.tail e = z ∨ D.head e = z) :
    ∃ p c, (c = a ∨ c = b) ∧ tilt ε p = c ∧ p ∈ segment ℝ (D.tail e) (D.head e) ∧ h p = p ∧
      segment ℝ p z = framedPiece D ε a b M e := by
  have hinj := S.framed.injOn
  have hzseg : z ∈ segment ℝ (D.tail e) (D.head e) := by
    rcases hend with h1 | h1 <;> rw [← h1]
    exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
  have hne : (framedPiece D ε a b M e).Nonempty :=
    ⟨z, hzseg, openRegion_subset_closedRegion S.inside⟩
  obtain ⟨w, hw, hwe, hwz, hu⟩ : ∃ w ∈ specialPoints D, w ∈ segment ℝ (D.tail e) (D.head e) ∧
      w ≠ z ∧ uIcc (tilt ε (D.tail e)) (tilt ε (D.head e)) = uIcc (tilt ε w) (tilt ε z) := by
    rcases hend with h1 | h1
    · exact ⟨D.head e, head_mem_specialPoints e, right_mem_segment ℝ _ _,
        h1 ▸ (D.tail_ne_head e).symm, by rw [h1, uIcc_comm]⟩
    · exact ⟨D.tail e, tail_mem_specialPoints e, left_mem_segment ℝ _ _, h1 ▸ D.tail_ne_head e,
        by rw [h1]⟩
  have hout : tilt ε w ∉ Icc a b := fun h' => hwz (S.only w hw (S.mem_band hne hwe h'))
  rw [mem_Icc, not_and_or, not_le, not_le] at hout
  have hzlp : levelPoint D ε e (tilt ε z) = z := by
    obtain ⟨s, -, hsz⟩ := mem_segment_iff.1 hzseg
    rw [← hsz]
    exact levelPoint_eq hinj rfl
  have hlevel : ∀ x ∈ segment ℝ (D.tail e) (D.head e),
      tilt ε x ∈ uIcc (tilt ε w) (tilt ε z) := fun x hx => by
    rw [← hu, ← segment_eq_uIcc]
    have := mem_image_of_mem (tilt ε).toAffineMap hx
    rwa [image_segment] at this
  have hzI := S.tilt_mem
  have hslab := S.framed.framedPiece_eq S.left_le S.right_le hne
  have hz' : tilt ε z ∈ uIcc (tilt ε (D.tail e)) (tilt ε (D.head e)) := hu ▸ right_mem_uIcc
  have hfix : ∀ c, (c = a ∨ c = b) → c ∈ uIcc (tilt ε (D.tail e)) (tilt ε (D.head e)) →
      h (levelPoint D ε e c) = levelPoint D ε e c := fun c hc hc' => by
    have hmem := levelPoint_mem_segment hinj hc'
    have ht := tilt_levelPoint hinj e c
    refine S.fixed hh (mem_iUnion.2 ⟨e, hmem⟩) (S.mem_band hne hmem ?_)
      (hc.imp ht.trans ht.trans)
    rw [ht]
    rcases hc with rfl | rfl
    exacts [left_mem_Icc.2 (hzI.1.trans hzI.2).le, right_mem_Icc.2 (hzI.1.trans hzI.2).le]
  rcases hout with hlt | hgt
  · have ha : a ∈ uIcc (tilt ε (D.tail e)) (tilt ε (D.head e)) := by
      rw [hu, mem_uIcc]; exact Or.inl ⟨hlt.le, hzI.1.le⟩
    refine ⟨levelPoint D ε e a, a, Or.inl rfl, tilt_levelPoint hinj e a,
      levelPoint_mem_segment hinj ha, hfix a (Or.inl rfl) ha, ?_⟩
    nth_rewrite 1 [← hzlp]
    rw [segment_levelPoint hinj hzI.1.le ha hz', hslab]
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Icc]
    refine ⟨fun h' => ⟨h'.1, h'.2.1, h'.2.2.trans hzI.2.le⟩, fun h' => ⟨h'.1, h'.2.1, ?_⟩⟩
    have := hlevel x h'.1
    rw [uIcc_of_le (hlt.le.trans hzI.1.le)] at this
    exact this.2
  · have hb : b ∈ uIcc (tilt ε (D.tail e)) (tilt ε (D.head e)) := by
      rw [hu, mem_uIcc]; exact Or.inr ⟨hzI.2.le, hgt.le⟩
    refine ⟨levelPoint D ε e b, b, Or.inr rfl, tilt_levelPoint hinj e b,
      levelPoint_mem_segment hinj hb, hfix b (Or.inr rfl) hb, ?_⟩
    rw [segment_symm]
    nth_rewrite 1 [← hzlp]
    rw [segment_levelPoint hinj hzI.2.le hz' hb, hslab]
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Icc]
    refine ⟨fun h' => ⟨h'.1, hzI.1.le.trans h'.2.1, h'.2.2⟩, fun h' => ⟨h'.1, ?_, h'.2.2⟩⟩
    have := hlevel x h'.1
    rw [uIcc_of_ge (hzI.2.le.trans hgt.le)] at this
    exact this.1

/-- The crossing at the special point, if there is one. -/
theorem crossing_eq {c c' : Fin D.numCrossings} {s s' : ℝ} (hx : CrossesAt D c' s s')
    (hI : point D (D.overEdge c') s ∈ closedRegion (band ε a b M)) :
    point D (D.overEdge c') s = z ∧
      (point D (D.overEdge c) (overParam D c) = z → c' = c) := by
  obtain ⟨rfl, -⟩ := eq_params_of_crossesAt hx
  have hz := S.only _ (crossing_mem_specialPoints c') hI
  refine ⟨hz, fun hc => ?_⟩
  rcases edge_eq_of_mem_crossing hc (hz ▸ mem_segment_iff.2
      ⟨_, Ioo_subset_Icc_self (overParam_mem c'), rfl⟩) with h | h
  · exact Sum.inl.inj (D.crossing_injective (a₁ := Sum.inl c') (a₂ := Sum.inl c) h)
  · exact absurd (D.crossing_injective (a₁ := Sum.inl c') (a₂ := Sum.inr c) h) (by simp)

end IsFramedStrip

/-- A band with one special point is straightened, the pieces of the diagram in it onto
themselves and the special point into place. -/
theorem exists_moves_strip (F : IsFramed D ε A M) (hT : ∀ t ∈ T, t ∈ Ioo (-A) A)
    (hh : IsGridMap D ε A M T h) (ha : a ∈ insert (-A) (insert A T))
    (hb : b ∈ insert (-A) (insert A T)) (ha' : -A ≤ a) (hb' : b ≤ A)
    (hgap : ∀ t ∈ T, t ∉ Ioo a b) (hz : z ∈ specialPoints D)
    (hzO : z ∈ openRegion (band ε a b M))
    (honly : ∀ x ∈ specialPoints D, x ∈ closedRegion (band ε a b M) → x = z) :
    ∃ h', IsGridMap D ε A M T h' ∧ Moves D (openRegion (band ε a b M)) h h' ∧
      (∀ x ∈ diagramSupport D, h x ∉ openRegion (band ε a b M) → h' x = h x) ∧ h' z = z ∧
      ∀ e, h' '' framedPiece D ε a b M e = framedPiece D ε a b M e := by
  classical
  have hM := F.M_pos
  have hA := F.A_pos
  have hinj := F.injOn
  have S : IsFramedStrip D ε A M a b T z :=
    ⟨⟨F, hT, ha, hb, ha', hb', (mem_openRegion_band.1 hzO).1.1.trans
      (mem_openRegion_band.1 hzO).1.2, hgap⟩, hz, hzO, honly⟩
  have hzab := S.tilt_mem
  have hab := hzab.1.trans hzab.2
  have hB := hh.mapsTo_band hM hA ha hb ha' hb'
  have hBK := isCompact_band ε a b M
  have hzD : z ∈ diagramSupport D := by
    rcases mem_specialPoints.1 hz with ⟨e, rfl⟩ | ⟨c, rfl⟩
    · exact mem_iUnion.2 ⟨e, left_mem_segment ℝ _ _⟩
    · exact mem_iUnion.2
        ⟨D.overEdge c, mem_segment_iff.2 ⟨_, Ioo_subset_Icc_self (overParam_mem c), rfl⟩⟩
  have hzK := openRegion_subset_closedRegion hzO
  have hpieceK : ∀ e, framedPiece D ε a b M e ⊆ closedRegion (band ε a b M) := fun e x hx => hx.2
  -- the plain pieces
  let E := (Finset.univ : Finset (Fin D.numEdges)).filter fun e =>
    z ∉ segment ℝ (D.tail e) (D.head e) ∧ (framedPiece D ε a b M e).Nonempty
  let C := E.image fun e => (levelPoint D ε e a, levelPoint D ε e b)
  have hE : ∀ e ∈ E, segment ℝ (levelPoint D ε e a) (levelPoint D ε e b) = framedPiece D ε a b M e ∧
      IsChord (band ε a b M) (levelPoint D ε e a, levelPoint D ε e b) ∧
      h (levelPoint D ε e a) = levelPoint D ε e a ∧
      h (levelPoint D ε e b) = levelPoint D ε e b := fun e he => by
    obtain ⟨hze, hne⟩ := (Finset.mem_filter.1 he).2
    obtain ⟨h1, h2⟩ := S.spans ⟨fun h' => hze (h' ▸ left_mem_segment ℝ _ _),
      fun h' => hze (h' ▸ right_mem_segment ℝ _ _)⟩ hne
    exact S.chord hh hne h1 h2
  have hEdisj : ∀ e ∈ E, ∀ e', e ≠ e' →
      Disjoint (framedPiece D ε a b M e) (segment ℝ (D.tail e') (D.head e')) :=
    fun e he e' hne => disjoint_left.2 fun x hx hx' =>
      (Finset.mem_filter.1 he).2.1 (S.eq_of_mem_pieces hne hx hx' ▸ hx.1)
  obtain ⟨h₁, hm₁, hC₁⟩ := exists_moves_chords (D := D) hBK C h hh.adapted hB
    (fun s hs => by
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hs
      obtain ⟨h1, h2, h3, h4⟩ := hE e he
      exact ⟨h2, h3, h4, fun x hx => mem_iUnion.2 ⟨e, (h1 ▸ hx : x ∈ framedPiece D ε a b M e).1⟩⟩)
    (fun s hs s' hs' hne => by
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hs
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 hs'
      rw [(hE e he).1, (hE e' he').1]
      exact (hEdisj e he e' fun h' => hne (by rw [h'])).mono_right inter_subset_left)
    (fun c s s' hx => by
      by_cases hI : point D (D.overEdge c) s ∈ closedRegion (band ε a b M)
      · obtain ⟨hcz, -⟩ := S.crossing_eq (c := c) hx hI
        refine Or.inr ⟨hcz ▸ hB hzO, fun s₀ hs₀ h' => ?_⟩
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hs₀
        rw [(hE e he).1, hcz] at h'
        exact (Finset.mem_filter.1 he).2.1 h'.1
      · exact Or.inl (S.eventually_notMem hh hI))
  have hh₁ : IsGridMap D ε A M T h₁ := hh.of_moves hM hA hgap ha' hb' subset_rfl hm₁.1
    (hm₁.eventually_eq hBK openRegion_subset_closedRegion hh.far) (fun x _ => hm₁.2 x)
  -- what the star has to provide
  suffices hstar : ∃ h', IsGridMap D ε A M T h' ∧ Moves D (openRegion (band ε a b M)) h₁ h' ∧
      (∀ x ∈ diagramSupport D, h₁ x ∉ openRegion (band ε a b M) → h' x = h₁ x) ∧
      (∀ s ∈ C, h' '' segment ℝ s.1 s.2 = segment ℝ s.1 s.2) ∧ h' z = z ∧
      ∀ e, z ∈ segment ℝ (D.tail e) (D.head e) →
        h' '' framedPiece D ε a b M e = framedPiece D ε a b M e by
    obtain ⟨h', hg, hm', hk, hCs, hz', hst⟩ := hstar
    refine ⟨h', hg, hm₁.1.trans hm', fun x hx hxo => ?_, hz', fun e => ?_⟩
    · have h1 := hm₁.2 x hxo
      rw [hk x hx (by rwa [h1]), h1]
    by_cases hze : z ∈ segment ℝ (D.tail e) (D.head e)
    · exact hst e hze
    rcases (framedPiece D ε a b M e).eq_empty_or_nonempty with hem | hne
    · rw [hem, image_empty]
    have he : e ∈ E := Finset.mem_filter.2 ⟨Finset.mem_univ e, hze, hne⟩
    rw [← (hE e he).1]
    exact hCs _ (Finset.mem_image_of_mem _ he)
  have hCchord : ∀ s ∈ C, IsChord (band ε a b M) s ∧
      h₁ '' segment ℝ s.1 s.2 = segment ℝ s.1 s.2 := fun s hs => by
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hs
    exact ⟨(hE e he).2.1, hC₁ _ hs⟩
  have hoffC : ∀ e, z ∈ segment ℝ (D.tail e) (D.head e) → ∀ s ∈ C,
      Disjoint (framedPiece D ε a b M e) (segment ℝ s.1 s.2) := fun e hze s hs => by
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 hs
    rw [(hE e' he').1]
    exact ((hEdisj e' he' e fun h' => (Finset.mem_filter.1 he').2.1 (h' ▸ hze)).mono_right
      inter_subset_left).symm
  by_cases hcr : ∃ c, point D (D.overEdge c) (overParam D c) = z
  · -- a crossing
    obtain ⟨c, hc⟩ := hcr
    have hzo : z ∈ segment ℝ (D.tail (D.overEdge c)) (D.head (D.overEdge c)) :=
      mem_segment_iff.2 ⟨_, Ioo_subset_Icc_self (overParam_mem c), hc⟩
    have hzu : z ∈ segment ℝ (D.tail (D.underEdge c)) (D.head (D.underEdge c)) :=
      mem_segment_iff.2
        ⟨_, Ioo_subset_Icc_self (underParam_mem c), (point_overParam c).symm.trans hc⟩
    have hends : ∀ e, ∀ r ∈ Ioo (0 : ℝ) 1, point D e r = z → D.tail e ≠ z ∧ D.head e ≠ z :=
      fun e r hr hrz => ⟨fun h' => hr.1.ne'
        (point_injective e (hrz.trans (h'.symm.trans (point_zero e).symm))),
        fun h' => hr.2.ne (point_injective e (hrz.trans (h'.symm.trans (point_one e).symm)))⟩
    obtain ⟨hoa, hob⟩ := S.spans (hends _ _ (overParam_mem c) hc) ⟨z, hzo, hzK⟩
    obtain ⟨hua, hub⟩ := S.spans (hends _ _ (underParam_mem c) ((point_overParam c).symm.trans hc))
      ⟨z, hzu, hzK⟩
    obtain ⟨hoseg, hochord, hop₁, hop₂⟩ := S.chord hh₁ ⟨z, hzo, hzK⟩ hoa hob
    obtain ⟨huseg, huchord, huq₁, huq₂⟩ := S.chord hh₁ ⟨z, hzu, hzK⟩ hua hub
    set p₁ := levelPoint D ε (D.overEdge c) a
    set p₂ := levelPoint D ε (D.overEdge c) b
    set q₁ := levelPoint D ε (D.underEdge c) a
    set q₂ := levelPoint D ε (D.underEdge c) b
    have hzO' : z ∈ segment ℝ p₁ p₂ := hoseg ▸ ⟨hzo, hzK⟩
    have hzU : z ∈ segment ℝ q₁ q₂ := huseg ▸ ⟨hzu, hzK⟩
    let P := sidesRegion (band ε a b M) C p₁
    have hpC : ∀ s ∈ C, p₁ ∉ segment ℝ s.1 s.2 := fun s hs =>
      (hoseg ▸ hoffC _ hzo s hs : Disjoint (segment ℝ p₁ p₂) _).notMem_of_mem_left
        (left_mem_segment ℝ _ _)
    have hpos : ∀ s ∈ C, ∀ x ∈ segment ℝ p₁ p₂ ∪ segment ℝ q₁ q₂, 0 < sideOf s p₁ x :=
      fun s hs x hx => (hCchord s hs).1.sideOf_pos
        ((convex_segment p₁ p₂).isPreconnected.union z hzO' hzU
          (convex_segment q₁ q₂).isPreconnected)
        (union_subset (hoseg ▸ hpieceK _) (huseg ▸ hpieceK _))
        (disjoint_union_left.2 ⟨hoseg ▸ hoffC _ hzo s hs, huseg ▸ hoffC _ hzu s hs⟩)
        (Or.inl (left_mem_segment ℝ _ _)) hx
    have hmemK : ∀ x ∈ segment ℝ p₁ p₂ ∪ segment ℝ q₁ q₂, x ∈ closedRegion P := fun x hx =>
      mem_closedRegion_sides.2
        ⟨union_subset (hoseg ▸ hpieceK _) (huseg ▸ hpieceK _) hx, fun s hs => (hpos s hs x hx).le⟩
    have hPB : openRegion P ⊆ openRegion (band ε a b M) := fun x hx =>
      (mem_openRegion_sides.1 hx).1
    obtain ⟨hpne, -, hp₁o, -, hp₂o, hopen⟩ := id hochord
    obtain ⟨hqne, -, hq₁o, -, hq₂o, -⟩ := id huchord
    have hchordP : IsChord P (p₁, p₂) :=
      ⟨hpne, hmemK _ (Or.inl (left_mem_segment ℝ _ _)), fun h' => hp₁o (hPB h'),
        hmemK _ (Or.inl (right_mem_segment ℝ _ _)), fun h' => hp₂o (hPB h'),
        fun x hx => mem_openRegion_sides.2
          ⟨hopen hx, fun s hs => hpos s hs x (Or.inl (openSegment_subset_segment ℝ _ _ hx))⟩⟩
    have hzne : ∀ t, tilt ε z = t → t ≠ a ∧ t ≠ b := fun t ht =>
      ⟨fun h' => hzab.1.ne' (ht.trans h'), fun h' => hzab.2.ne (ht.trans h')⟩
    have hzopen : z ∈ openSegment ℝ p₁ p₂ := mem_openSegment_of_ne_left_right
      (fun h' => (hzne _ rfl).1 (h' ▸ tilt_levelPoint hinj _ _))
      (fun h' => (hzne _ rfl).2 (h' ▸ tilt_levelPoint hinj _ _)) hzO'
    have hne : D.overEdge c ≠ D.underEdge c := fun h' => by
      simpa using D.crossing_injective (a₁ := Sum.inl c) (a₂ := Sum.inr c) h'
    have hqline : ∀ q, q ∈ segment ℝ q₁ q₂ → q ∈ closedRegion (band ε a b M) → q ≠ z →
        acrossLine p₁ p₂ q ≠ 0 := fun q hq hqK hqz h0 => hqz
      (S.eq_of_mem_pieces hne (hoseg ▸ hochord.mem_segment hqK h0) (huseg ▸ hq).1)
    have hq1z : q₁ ≠ z := fun h' => (hzne _ rfl).1 (h' ▸ tilt_levelPoint hinj _ _)
    have hside : acrossLine p₁ p₂ q₁ * acrossLine p₁ p₂ q₂ < 0 := by
      have h1 := hqline q₁ (left_mem_segment ℝ _ _) huchord.2.1 hq1z
      have hz0 : acrossLine p₁ p₂ z = 0 := by
        have hz' := hzO'
        rw [segment_eq_image_lineMap] at hz'
        obtain ⟨r, -, hr⟩ := hz'
        rw [← hr, acrossLine_lineMap]
      have hzU' := hzU
      rw [segment_eq_image_lineMap] at hzU'
      obtain ⟨t, ⟨ht0, ht1⟩, htz⟩ := hzU'
      rw [← htz, apply_lineMap, lineMap_apply_ring'] at hz0
      rcases ht0.eq_or_lt with rfl | ht0'
      · exact absurd (by rwa [lineMap_apply_zero] at htz) hq1z
      rcases ht1.eq_or_lt with rfl | ht1'
      · exact absurd ((lineMap_apply_one q₁ q₂).symm.trans htz)
          (fun h' => (hzne _ rfl).2 (h' ▸ tilt_levelPoint hinj _ _))
      have h3 : t * (acrossLine p₁ p₂ q₁ * acrossLine p₁ p₂ q₂) =
          -(1 - t) * (acrossLine p₁ p₂ q₁ * acrossLine p₁ p₂ q₁) := by
        linear_combination acrossLine p₁ p₂ q₁ * hz0
      nlinarith [mul_self_pos.2 h1, mul_pos (sub_pos.2 ht1') (mul_self_pos.2 h1)]
    have hsubD : ∀ e, framedPiece D ε a b M e ⊆ diagramSupport D := fun e x hx =>
      mem_iUnion.2 ⟨e, hx.1⟩
    have hsub : segment ℝ p₁ p₂ ∪ segment ℝ q₁ z ∪ segment ℝ q₂ z ⊆ diagramSupport D := by
      refine union_subset (union_subset (hoseg ▸ hsubD _) ?_) ?_
      · exact ((convex_segment q₁ q₂).segment_subset (left_mem_segment ℝ _ _) hzU).trans
          (huseg ▸ hsubD _)
      · exact ((convex_segment q₁ q₂).segment_subset (right_mem_segment ℝ _ _) hzU).trans
          (huseg ▸ hsubD _)
    obtain ⟨h₂, hm₂, hz₂, hp₂', hq₁', hq₂'⟩ := exists_moves_crossing (D := D) (P := P)
      (hBK.of_isClosed_subset (isClosed_closedRegion P) fun x hx =>
        (mem_closedRegion_sides.1 hx).1) hh₁.adapted
      (mapsTo_sidesRegion (hh₁.mapsTo_band hM hA ha hb ha' hb') hCchord hochord.2.1 hop₁ hpC)
      hchordP hzopen (hmemK _ (Or.inr (left_mem_segment ℝ _ _))) (fun h' => hq₁o (hPB h'))
      (hmemK _ (Or.inr (right_mem_segment ℝ _ _))) (fun h' => hq₂o (hPB h')) hside hop₁ hop₂ huq₁
      huq₂ hsub fun c' s s' hx => by
      by_cases hI : point D (D.overEdge c') s ∈ closedRegion (band ε a b M)
      · obtain ⟨hcz, heq⟩ := S.crossing_eq (c := c) hx hI
        obtain rfl := heq hc
        refine Or.inr ⟨hcz, ?_⟩
        obtain ⟨rfl, -⟩ := eq_params_of_crossesAt hx
        filter_upwards [lineMap_continuous.continuousAt.preimage_mem_nhds
            ((isOpen_openRegion (band ε a b M)).mem_nhds (by
              rw [show lineMap (D.tail (D.overEdge c')) (D.head (D.overEdge c')) (overParam D c') =
                z from hcz]
              exact hzO)),
          Ioo_mem_nhds (overParam_mem c').1 (overParam_mem c').2] with r hr hr'
        rw [hoseg]
        exact ⟨mem_segment_iff.2 ⟨r, Ioo_subset_Icc_self hr', rfl⟩,
          openRegion_subset_closedRegion hr⟩
      · exact Or.inl ((S.eventually_notMem hh₁ hI).mono fun r hr h' => hr (hPB h'))
    refine ⟨h₂, hh₁.of_moves hM hA hgap ha' hb' hPB hm₂.1 (hm₂.eventually_eq hBK
      (hPB.trans openRegion_subset_closedRegion) hh₁.far) (fun x _ => hm₂.2 x), hm₂.1.mono hPB,
      fun x _ hxo => hm₂.2 x fun h' => hxo (hPB h'), fun s hs => ?_, hz₂, fun e he => ?_⟩
    · exact hm₂.image_eq (hCchord s hs).2 (disjoint_left.2 fun x hx h' =>
        ((mem_openRegion_sides.1 h').2 s hs).ne' (sideOf_eq_zero hx))
    rcases edge_eq_of_mem_crossing hc he with rfl | rfl
    · rw [← hoseg, hp₂']
    · rw [← huseg]
      have hzU' := hzU
      rw [segment_eq_image_lineMap] at hzU'
      obtain ⟨t, ht, htz⟩ := hzU'
      rw [← segment_union_lineMap q₁ q₂ ht, htz, image_union, hq₁', segment_symm ℝ z q₂, hq₂']
  -- a corner
  push Not at hcr
  obtain ⟨eo, ho⟩ : ∃ eo, D.tail eo = z :=
    (mem_specialPoints.1 hz).resolve_right fun ⟨c, hc⟩ => hcr c hc
  obtain ⟨ei, hi, -⟩ := D.existsUnique_prev eo
  rw [ho] at hi
  obtain ⟨p, co, hco, hpt, hpe, hhp, hpseg⟩ := S.ray hh₁ (Or.inl ho)
  obtain ⟨q, ci, hci, hqt, hqe, hhq, hqseg⟩ := S.ray hh₁ (Or.inr hi)
  have hne : eo ≠ ei := fun h' => D.tail_ne_head eo (ho.trans (h' ▸ hi.symm))
  have hzeo : z ∈ segment ℝ (D.tail eo) (D.head eo) := ho ▸ left_mem_segment ℝ _ _
  have hzei : z ∈ segment ℝ (D.tail ei) (D.head ei) := hi ▸ right_mem_segment ℝ _ _
  have hsubD : segment ℝ p z ∪ segment ℝ q z ⊆ diagramSupport D := union_subset
    (fun x hx => mem_iUnion.2 ⟨eo, (hpseg ▸ hx : x ∈ framedPiece D ε a b M eo).1⟩)
    (fun x hx => mem_iUnion.2 ⟨ei, (hqseg ▸ hx : x ∈ framedPiece D ε a b M ei).1⟩)
  have hmeet : segment ℝ p z ∩ segment ℝ q z = {z} := Subset.antisymm
    (fun x hx => S.eq_of_mem_pieces hne (hpseg ▸ hx.1 : x ∈ framedPiece D ε a b M eo)
      (hqseg ▸ hx.2 : x ∈ framedPiece D ε a b M ei).1)
    (singleton_subset_iff.2 ⟨right_mem_segment ℝ _ _, right_mem_segment ℝ _ _⟩)
  have hcz : ∀ t, t = a ∨ t = b → t ≠ tilt ε z := fun t ht => by
    rcases ht with rfl | rfl
    exacts [hzab.1.ne, hzab.2.ne']
  have hpq : p ≠ q := fun h' => hcz co hco <| by
    have : p ∈ segment ℝ p z ∩ segment ℝ q z :=
      ⟨left_mem_segment ℝ _ _, h' ▸ left_mem_segment ℝ _ _⟩
    rw [hmeet, mem_singleton_iff] at this
    rw [← hpt, this]
  have hoffS : ∀ s ∈ C, Disjoint (segment ℝ p z ∪ segment ℝ q z) (segment ℝ s.1 s.2) := fun s hs =>
    disjoint_union_left.2 ⟨hpseg ▸ hoffC _ hzeo s hs, hqseg ▸ hoffC _ hzei s hs⟩
  have hstar : ∀ e, z ∈ segment ℝ (D.tail e) (D.head e) →
      framedPiece D ε a b M e = segment ℝ p z ∨ framedPiece D ε a b M e = segment ℝ q z :=
      fun e he => by
    rcases edge_eq_of_mem ho hi he with rfl | rfl
    exacts [Or.inl hpseg.symm, Or.inr hqseg.symm]
  have hpS := hsubD (Or.inl (left_mem_segment ℝ p z))
  have hqS := hsubD (Or.inr (left_mem_segment ℝ q z))
  have hnoc : ∀ c' s s', CrossesAt D c' s s' →
      point D (D.overEdge c') s ∉ closedRegion (band ε a b M) := fun c' s s' hx hI => by
    obtain ⟨hz', -⟩ := S.crossing_eq (c := c') hx hI
    obtain ⟨rfl, -⟩ := eq_params_of_crossesAt hx
    exact hcr c' hz'
  by_cases hsame : co = ci
  · -- both rays to one side
    subst hsame
    obtain ⟨d, hcd⟩ : ∃ d, co = a ∧ d = b ∨ co = b ∧ d = a := by
      rcases hco with rfl | rfl
      exacts [⟨b, Or.inl ⟨rfl, rfl⟩⟩, ⟨a, Or.inr ⟨rfl, rfl⟩⟩]
    have hC' : ∀ s ∈ C, IsChord (band ε a b M) s ∧ tilt ε s.1 = a ∧ tilt ε s.2 = b ∧
        h₁ '' segment ℝ s.1 s.2 = segment ℝ s.1 s.2 ∧
        segment ℝ s.1 s.2 ⊆ diagramSupport D := fun s hs => by
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hs
      exact ⟨(hE e he).2.1, tilt_levelPoint hinj e a, tilt_levelPoint hinj e b, hC₁ _ hs,
        fun x hx => mem_iUnion.2 ⟨e, ((hE e he).1 ▸ hx : x ∈ framedPiece D ε a b M e).1⟩⟩
    have hdisjC : ∀ s ∈ C, ∀ s' ∈ C, s ≠ s' →
        Disjoint (segment ℝ s.1 s.2) (segment ℝ s'.1 s'.2) := fun s hs s' hs' hne => by
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hs
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 hs'
      rw [(hE e he).1, (hE e' he').1]
      exact (hEdisj e he e' fun h' => hne (by rw [h'])).mono_right inter_subset_left
    obtain ⟨h₂, hg, hmv, hk, hCs, hz₂, hp', hq'⟩ := exists_moves_sameSide hM hA hh₁ ha hb ha' hb'
      hgap hC' hdisjC hcd F hT (union_subset (hpseg ▸ hpieceK _) (hqseg ▸ hpieceK _))
      hpt hqt hzab hpq hhp hhq hsubD hmeet hoffS
      (fun x ⟨hxD, hxK⟩ => by
        obtain ⟨e, he⟩ := mem_iUnion.1 hxD
        have hx : x ∈ framedPiece D ε a b M e := ⟨he, hxK⟩
        by_cases hze : z ∈ segment ℝ (D.tail e) (D.head e)
        · rcases hstar e hze with h' | h'
          exacts [Or.inl (Or.inr (h' ▸ hx)), Or.inr (h' ▸ hx)]
        · have heE : e ∈ E := Finset.mem_filter.2 ⟨Finset.mem_univ e, hze, ⟨x, hx⟩⟩
          exact Or.inl (Or.inl (mem_iUnion₂.2
            ⟨_, Finset.mem_image_of_mem _ heE, (hE e heE).1.symm ▸ hx⟩)))
      (fun x hx hxz => by
        have key : ∀ (e : Fin D.numEdges) (u : ℝ × ℝ),
            segment ℝ u z = framedPiece D ε a b M e → tilt ε u ≠ tilt ε z → x ∈ segment ℝ u z →
            ∀ᶠ y in 𝓝 x, y ∈ diagramSupport D ↔ det2 (z - u) (y - x) = 0 :=
          fun e u hseg hu hxu => by
          have hxe : x ∈ framedPiece D ε a b M e := hseg ▸ hxu
          have hns : x ∉ specialPoints D := fun h' => hxz (congrArg _ (honly x h' hxe.2))
          obtain ⟨r₀, -, hr₀⟩ := mem_segment_iff.1
            (hseg ▸ left_mem_segment ℝ u z : u ∈ framedPiece D ε a b M e).1
          obtain ⟨r₁, -, hr₁⟩ := mem_segment_iff.1
            (hseg ▸ right_mem_segment ℝ u z : z ∈ framedPiece D ε a b M e).1
          have hr : r₁ - r₀ ≠ 0 := fun h' => hu (by rw [← hr₀, ← hr₁, sub_eq_zero.1 h'])
          filter_upwards [eventually_mem_diagramSupport_iff hxe.1 hns] with y hy
          rw [hy, show z - u = (r₁ - r₀) • (D.head e - D.tail e) by
            rw [← hr₀, ← hr₁, point_eq, point_eq]; module]
          simp only [det2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          constructor
          · intro h0; linear_combination (r₁ - r₀) * h0
          · intro h0; exact mul_left_cancel₀ hr (by linear_combination h0)
        rcases hx with hx | hx
        · exact ⟨z - p, key eo p hpseg (hpt ▸ hcz _ hco) hx, Or.inl ⟨hx, rfl⟩⟩
        · exact ⟨z - q, key ei q hqseg (hqt ▸ hcz _ hco) hx, Or.inr ⟨hx, rfl⟩⟩)
      (fun c' s s' hx => ⟨S.eventually_notMem hh₁ (hnoc c' s s' hx),
        hnoc c' s s' hx⟩)
    refine ⟨h₂, hg, hmv, hk, hCs, hz₂, fun e he => ?_⟩
    rcases hstar e he with h' | h' <;> rw [h']
    exacts [hp', hq']
  -- one ray to each side
  let P := sidesRegion (band ε a b M) C p
  have hpC : ∀ s ∈ C, p ∉ segment ℝ s.1 s.2 := fun s hs =>
    (hoffS s hs).notMem_of_mem_left (Or.inl (left_mem_segment ℝ _ _))
  have hKu : segment ℝ p z ∪ segment ℝ q z ⊆ closedRegion (band ε a b M) :=
    union_subset (hpseg ▸ hpieceK _) (hqseg ▸ hpieceK _)
  have hpos : ∀ s ∈ C, ∀ x ∈ segment ℝ p z ∪ segment ℝ q z, 0 < sideOf s p x := fun s hs x hx =>
    (hCchord s hs).1.sideOf_pos
      ((convex_segment p z).isPreconnected.union z (right_mem_segment ℝ _ _)
        (right_mem_segment ℝ _ _) (convex_segment q z).isPreconnected)
      hKu (hoffS s hs) (Or.inl (left_mem_segment ℝ _ _)) hx
  have hmemK : ∀ x ∈ segment ℝ p z ∪ segment ℝ q z, x ∈ closedRegion P := fun x hx =>
    mem_closedRegion_sides.2 ⟨hKu hx, fun s hs => (hpos s hs x hx).le⟩
  have hPB : openRegion P ⊆ openRegion (band ε a b M) := fun x hx =>
    (mem_openRegion_sides.1 hx).1
  have hside : ∀ u t, tilt ε u = t → t = a ∨ t = b → u ∉ openRegion P := fun u t hu ht h' => by
    have hI := (mem_openRegion_band.1 (hPB h')).1
    rw [hu] at hI
    rcases ht with rfl | rfl
    exacts [lt_irrefl _ hI.1, lt_irrefl _ hI.2]
  have hopen : openSegment ℝ p q ⊆ openRegion P := by
    refine openSegment_subset_openRegion (hmemK _ (Or.inl (left_mem_segment ℝ _ _)))
      (hmemK _ (Or.inr (left_mem_segment ℝ _ _))) fun ℓ hℓ => ?_
    simp only [P, sidesRegion, List.mem_append, List.mem_map, Finset.mem_toList] at hℓ
    rcases hℓ with ⟨s, hs, rfl⟩ | hℓ
    · exact Or.inl (hpos s hs p (Or.inl (left_mem_segment ℝ _ _)))
    have h2 := S.height hpS (hKu (Or.inl (left_mem_segment ℝ _ _)))
    simp only [band, List.mem_cons, List.not_mem_nil, or_false] at hℓ
    rcases hℓ with rfl | rfl | rfl | rfl <;> rcases hco with rfl | rfl <;>
      rcases hci with rfl | rfl <;>
      first
        | exact absurd rfl hsame
        | simp [hpt, hqt, hab, neg_lt_iff_pos_add.1 h2.1, h2.2, -tilt_apply]
  obtain ⟨h₂, hm₂, hz₂, hp', hq'⟩ := exists_moves_bend (D := D) (P := P)
    (hBK.of_isClosed_subset (isClosed_closedRegion P) fun x hx =>
      (mem_closedRegion_sides.1 hx).1) hh₁.adapted
    (mapsTo_sidesRegion (hh₁.mapsTo_band hM hA ha hb ha' hb') hCchord
      (hKu (Or.inl (left_mem_segment ℝ _ _))) hhp hpC)
    (hmemK _ (Or.inl (left_mem_segment ℝ _ _))) (hside p co hpt hco)
    (hmemK _ (Or.inr (left_mem_segment ℝ _ _))) (hside q ci hqt hci)
    (mem_openRegion_sides.2 ⟨hzO, fun s hs => hpos s hs z (Or.inl (right_mem_segment ℝ _ _))⟩)
    hopen hhp hhq hsubD hmeet fun c' s s' hx =>
      (S.eventually_notMem hh₁ (hnoc c' s s' hx)).mono fun r hr h' => hr (hPB h')
  refine ⟨h₂, hh₁.of_moves hM hA hgap ha' hb' hPB hm₂.1 (hm₂.eventually_eq hBK
    (hPB.trans openRegion_subset_closedRegion) hh₁.far) (fun x _ => hm₂.2 x), hm₂.1.mono hPB,
    fun x _ hxo => hm₂.2 x fun h' => hxo (hPB h'), fun s hs => ?_, hz₂, fun e he => ?_⟩
  · exact hm₂.image_eq (hCchord s hs).2 (disjoint_left.2 fun x hx h' =>
      ((mem_openRegion_sides.1 h').2 s hs).ne' (sideOf_eq_zero hx))
  · rcases hstar e he with h' | h' <;> rw [h']
    exacts [hp', hq']

end FloerLinks.InnerMoves
