/-
A continued diagram along the link, on the chart that collapses the broken lines.
-/
import Canon.FoamCategories.Ball.Proofs.Transport.EnlargedArcs
import Canon.Lemmas.FloerLinks.Adapted.RunsSides
import Canon.Lemmas.FloerLinks.TraceMatching.FreeArcs

/-!
# Continued diagrams along a link

If the segments of a diagram in a small disc run along a link, the continued diagram runs along it
in the large disc on the chart that takes the stretched segments back.  Its free points there are
those of the stretched segments that are no crossing points.

## Main results

* `FloerLinks.Enlarging.Stretches.exists_runsAlong`: the continued diagram runs along.
* `FloerLinks.Enlarging.Stretches.mem_freeSupport`: its free points.
-/

open Set GlFoam FoamCat
open AffineMap (lineMap)
open FloerLinks.Adapted
open FloerLinks.Enlarging.Joins (ends segment_ends)
open FloerLinks.TraceMatching (freeSupport)
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.Enlarging

/-- A crossing point is no end of a segment. -/
theorem crossPoint_ne_end {D : DrawnDiagram} {x : Fin D.numCrossings} {p : ℝ × ℝ}
    (hp : Placement.IsCrossPoint D x p) (e : Fin D.numEdges) : p ≠ D.tail e ∧ p ≠ D.head e := by
  obtain ⟨q, hq, h₁, h₂, h₃, h₄⟩ := Placement.exists_crossPoint x
  obtain rfl := Placement.crossPoint_unique hp hq
  by_cases ho : e = D.overEdge x
  · exact ho ▸ ⟨h₁, h₂⟩
  by_cases hu : e = D.underEdge x
  · exact hu ▸ ⟨h₃, h₄⟩
  refine ⟨fun h => ?_, fun h => ?_⟩ <;>
    rcases (D.quad_edge x e ho hu ⟨(convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ (mem_insert _ _))
      (subset_convexHull ℝ _ (mem_insert_of_mem _ (mem_insert _ _))) hp.1, by
        first
          | exact h ▸ left_mem_segment ℝ _ _
          | exact h ▸ right_mem_segment ℝ _ _⟩).1 with r | r | r | r
  exacts [h₁ r, h₂ r, h₃ r, h₄ r, h₁ r, h₂ r, h₃ r, h₄ r]

variable {ι : Type} {R P E : DrawnDiagram} {U₀ U : Set (ℝ × ℝ)} {m₀ m n : ℕ}
  {v : ι → ℕ → ℝ × ℝ} {fwd : ι → Bool} {F : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}

namespace Stretches

variable (hs : Stretches R P U₀ U m₀ m n v fwd F) (hin : SameInside R E U₀ m₀ m)
  (hring : {x | ∃ e, InDisc E U e ∧ ¬InDisc E U₀ e ∧ x = (E.tail e, E.head e)} =
    range (Joins.ends (n := n) v fwd))
include hs hin hring

/-- Each segment in the large disc lies on a stretched segment in its direction, and on its own
one if it is in the small disc. -/
theorem exists_source {e : Fin E.numEdges} (he : InDisc E U e) :
    ∃ f, InDisc R U₀ f ∧
      segment ℝ (E.tail e) (E.head e) ⊆ F '' segment ℝ (R.tail f) (R.head f) ∧
      stretchParam (R.tail f) (R.head f) F (E.tail e) <
        stretchParam (R.tail f) (R.head f) F (E.head e) ∧
      (InDisc E U₀ e → R.tail f = E.tail e ∧ R.head f = E.head e) := by
  by_cases he₀ : InDisc E U₀ e
  · obtain ⟨f, hf, hx⟩ := hin.1.symm.subset ⟨e, he₀, rfl⟩
    obtain ⟨ht, hh⟩ := Prod.mk.inj hx
    rw [ht, hh]
    exact ⟨f, hf, hs.segment_subset_image hf, hs.core_order hf, fun _ => ⟨rfl, rfl⟩⟩
  · obtain ⟨a, ha⟩ := hring.subset ⟨e, he, he₀, rfl⟩
    obtain ⟨ht, hh⟩ : (ends v fwd a).1 = E.tail e ∧ (ends v fwd a).2 = E.head e :=
      ⟨congrArg Prod.fst ha, congrArg Prod.snd ha⟩
    obtain ⟨f, hf, hend⟩ : ∃ f, InDisc R U₀ f ∧ (v a.1 0 = R.tail f ∨ v a.1 0 = R.head f) := by
      cases hi : fwd a.1
      · obtain ⟨f, hf, hv⟩ := hs.inner_start a.1 hi
        exact ⟨f, hf, .inl hv.symm⟩
      · obtain ⟨f, hf, hv⟩ := hs.inner_end a.1 hi
        exact ⟨f, hf, .inr hv.symm⟩
    obtain ⟨hsub, hlt⟩ := hs.ring_order hf hend
    rw [ht, hh] at hsub hlt
    exact ⟨f, hf, hsub, hlt, fun h => absurd h he₀⟩

/-- A vertex in the large disc is no crossing point of the small one. -/
theorem crossPoint_ne_vertex
    {e : Fin E.numEdges} (he : InDisc E U e) {x : Fin R.numCrossings} (hx : m₀ ≤ (x : ℕ))
    {p : ℝ × ℝ} (hp : Placement.IsCrossPoint R x p) : p ≠ E.tail e ∧ p ≠ E.head e := by
  by_cases he₀ : InDisc E U₀ e
  · obtain ⟨f, -, hef⟩ := hin.1.symm.subset ⟨e, he₀, rfl⟩
    obtain ⟨ht, hh⟩ := Prod.mk.inj hef
    exact ht.symm ▸ hh.symm ▸ crossPoint_ne_end hp f
  · obtain ⟨a, ha⟩ := hring.subset ⟨e, he, he₀, rfl⟩
    have hsub : segment ℝ (ends v fwd a).1 (ends v fwd a).2 ⊆ arcFrom v n a.1 0 := by
      rw [segment_ends]
      exact segment_subset_arcFrom (Nat.zero_le _) a.2.2
    rw [ha] at hsub
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact hs.crossPoint_notMem_arcFrom hx hp a.1 0 (h ▸ hsub (left_mem_segment ℝ _ _))
    · exact hs.crossPoint_notMem_arcFrom hx hp a.1 0 (h ▸ hsub (right_mem_segment ℝ _ _))

omit hin in
/-- A point of a broken line lies on a segment in the large disc. -/
theorem exists_segment_of_mem_arcFrom {i : ι} {w : ℝ × ℝ} (hw : w ∈ arcFrom v n i 0) :
    ∃ e, InDisc E U e ∧ w ∈ segment ℝ (E.tail e) (E.head e) := by
  obtain ⟨l, hl, hwl⟩ : ∃ l, l < n ∧ w ∈ segment ℝ (v i l) (v i (l + 1)) := by
    rcases mem_insert_iff.1 hw with rfl | hw
    · refine ⟨n - 1, by have := hs.pos; omega, ?_⟩
      rw [Nat.sub_add_cancel hs.pos]
      exact right_mem_segment ℝ _ _
    · obtain ⟨l, hl, hw⟩ := mem_iUnion₂.1 hw
      exact ⟨l, hl.2, hw⟩
  obtain ⟨e, he, -, hee⟩ := hring.symm.subset ⟨(i, ⟨l, hl⟩), rfl⟩
  refine ⟨e, he, ?_⟩
  have h := segment_ends (v := v) (fwd := fwd) (i, (⟨l, hl⟩ : Fin n))
  rw [show ends v fwd (i, (⟨l, hl⟩ : Fin n)) = (E.tail e, E.head e) from hee] at h
  exact h.symm.subset hwl

/-- **The free points.**  A point of a stretched segment that is no crossing point of the small
disc is a free point of the continued diagram. -/
theorem mem_freeSupport (hfit : FitsDisc E U m) (hFU : F '' U₀ = U)
    (hend : ∀ e, ¬InDisc E U e → ∀ x ∈ segment ℝ (E.tail e) (E.head e), x ∈ U →
      x ∈ ({E.tail e, E.head e} : Set (ℝ × ℝ)))
    {f : Fin R.numEdges} (hf : InDisc R U₀ f) {w : ℝ × ℝ}
    (hw : w ∈ F '' segment ℝ (R.tail f) (R.head f))
    (hno : ∀ x : Fin R.numCrossings, m₀ ≤ (x : ℕ) → ¬Placement.IsCrossPoint R x w) :
    w ∈ freeSupport E := by
  have hwU : w ∈ U := hFU ▸ image_mono (hs.convex₀.convex.segment_subset hf.1 hf.2) hw
  obtain ⟨e, he, hwe⟩ : ∃ e, InDisc E U e ∧ w ∈ segment ℝ (E.tail e) (E.head e) := by
    rw [hs.image_eq f hf] at hw
    rcases hw with hw | hw
    · obtain ⟨e, he, hfe⟩ := hin.1.subset ⟨f, hf, rfl⟩
      obtain ⟨ht, hh⟩ := Prod.mk.inj hfe
      exact ⟨e, ⟨interior_subset (hs.subset he.1), interior_subset (hs.subset he.2)⟩,
        ht ▸ hh ▸ hw⟩
    · obtain ⟨i, -, hwi⟩ := mem_iUnion₂.1 hw
      exact hs.exists_segment_of_mem_arcFrom hring hwi
  refine ⟨mem_iUnion.2 ⟨e, hwe⟩, fun x hx => ?_⟩
  rcases lt_or_ge (x : ℕ) m with hlt | hle
  · have hxo : ¬InDisc E U (E.overEdge x) := fun h =>
      hull_inter_ne_empty hs.convex (.inl rfl) h (hfit.2.2.1 x hlt)
    obtain ⟨q, hq, h₁, h₂, -⟩ := Placement.exists_crossPoint x
    obtain rfl := Placement.crossPoint_unique hx hq
    rcases hend _ hxo w hx.1 hwU with h | h
    exacts [h₁ h, h₂ h]
  · have h0 := hs.fit₀.1
    have hnum := hin.2.1
    obtain ⟨a, b, a', b'⟩ := hin.2.2 ⟨m₀ + (x - m), by omega⟩ x (Nat.le_add_right _ _) (by
      show m₀ + (x - m) + m = x + m₀
      omega)
    refine hno ⟨m₀ + (x - m), by omega⟩ (Nat.le_add_right _ _) ⟨?_, ?_⟩
    · rw [a, b]
      exact hx.1
    · rw [a', b']
      exact hx.2

variable {N : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) N}
  {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {c : ℝ × ℝ} {r : ℝ} {comp : Fin R.numEdges → Fin N}
  {u : Fin R.numEdges → ℝ → ℝ}

omit hin hring in
/-- Where two segments meet off the crossing points of the small disc the link is at one point. -/
theorem lift_eq (hrun : RunsAlong R (InDisc R U₀) L h (roundDisc c r) comp u)
    {f f' : Fin R.numEdges} (hf : InDisc R U₀ f) (hf' : InDisc R U₀ f') {s s' : ℝ}
    (hsI : s ∈ Icc (0 : ℝ) 1) (hsI' : s' ∈ Icc (0 : ℝ) 1)
    (he : lineMap (R.tail f) (R.head f) s = lineMap (R.tail f') (R.head f') s')
    (hno : ∀ x : Fin R.numCrossings, m₀ ≤ (x : ℕ) →
      ¬Placement.IsCrossPoint R x (lineMap (R.tail f) (R.head f) s)) :
    L (comp f) (u f s) = L (comp f') (u f' s') := by
  rcases eq_or_ne f f' with rfl | hne
  · rw [AffineMap.lineMap_injective ℝ (R.tail_ne_head f) he]
  have hm : ∀ g, ∀ a ∈ Icc (0 : ℝ) 1, lineMap (R.tail g) (R.head g) a ∈
      segment ℝ (R.tail g) (R.head g) := fun g a ha =>
    segment_eq_image_lineMap ℝ (R.tail g) (R.head g) ▸ mem_image_of_mem _ ha
  have hp := hm f s hsI
  have hp' : lineMap (R.tail f) (R.head f) s ∈ segment ℝ (R.tail f') (R.head f') :=
    he ▸ hm f' s' hsI'
  obtain ⟨h₁, h₂⟩ := R.meet f f' hne (fun x => ⟨fun hx => hno x
      ((inDisc_over_iff hs.convex₀ hs.fit₀ x).1 (hx.1 ▸ hf)) ⟨hx.1 ▸ hp, hx.2 ▸ hp'⟩,
    fun hx => hno x ((inDisc_over_iff hs.convex₀ hs.fit₀ x).1 (hx.1 ▸ hf'))
      ⟨hx.1 ▸ hp', hx.2 ▸ hp⟩⟩) ⟨hp, hp'⟩
  have key : ∀ g (a : ℝ), (lineMap (R.tail g) (R.head g) a = R.tail g → a = 0) ∧
      (lineMap (R.tail g) (R.head g) a = R.head g → a = 1) := fun g a =>
    ⟨fun e => AffineMap.lineMap_injective ℝ (R.tail_ne_head g)
      (by rw [e, AffineMap.lineMap_apply_zero]),
    fun e => AffineMap.lineMap_injective ℝ (R.tail_ne_head g)
      (by rw [e, AffineMap.lineMap_apply_one])⟩
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact absurd (R.tail_injective (h₁.symm.trans h₂)) hne
  · rw [(key f s).1 h₁, (key f' s').2 (he.symm.trans h₂)]
    exact hrun.2.1 f' f hf' hf (h₁.symm.trans h₂)
  · rw [(key f s).2 h₁, (key f' s').1 (he.symm.trans h₂)]
    exact (hrun.2.1 f f' hf hf' (h₂.symm.trans h₁)).symm
  · exact absurd (R.head_injective (h₁.symm.trans h₂)) hne

/-- **The continued diagram runs along the link.** -/
theorem exists_runsAlong [Nonempty (Fin N)] (hfit : FitsDisc E U m) (hfit₀ : FitsDisc E U₀ m)
    (hrun : RunsAlong R (InDisc R U₀) L h (roundDisc c r) comp u) :
    ∃ ci ui, RunsAlong E (InDisc E U) L (F.symm.trans h) (roundDisc c r) ci ui := by
  rcases isEmpty_or_nonempty {e // InDisc E U e} with hemp | hne
  · -- then there is no segment in the small disc either
    have hnone : ∀ e, ¬InDisc E U e := fun e he => hemp.false ⟨e, he⟩
    refine ⟨fun _ => Classical.arbitrary _, fun _ => id, fun e he => absurd he (hnone e),
      fun e _ he => absurd he (hnone e), fun i θ hθ => ?_, fun x hx => absurd hx (hnone _)⟩
    obtain ⟨f, hf, -⟩ := hrun.2.2.1 i θ hθ
    obtain ⟨e, he, -⟩ := hin.1.subset ⟨f, hf, rfl⟩
    exact absurd ⟨interior_subset (hs.subset he.1), interior_subset (hs.subset he.2)⟩ (hnone e)
  obtain ⟨⟨e₁, he₁⟩⟩ := hne
  obtain ⟨f₁, -⟩ := hs.exists_source hin hring he₁
  -- for each segment the stretched one it lies on
  obtain ⟨src, hsrc⟩ : ∃ src : Fin E.numEdges → Fin R.numEdges, ∀ e, InDisc E U e →
      InDisc R U₀ (src e) ∧
      segment ℝ (E.tail e) (E.head e) ⊆ F '' segment ℝ (R.tail (src e)) (R.head (src e)) ∧
      stretchParam (R.tail (src e)) (R.head (src e)) F (E.tail e) <
        stretchParam (R.tail (src e)) (R.head (src e)) F (E.head e) ∧
      (InDisc E U₀ e → R.tail (src e) = E.tail e ∧ R.head (src e) = E.head e) := by
    classical
    exact ⟨fun e => if he : InDisc E U e then (hs.exists_source hin hring he).choose else f₁,
      fun e he => by
        simp only [dif_pos he]
        exact (hs.exists_source hin hring he).choose_spec⟩
  set par : Fin E.numEdges → ℝ → ℝ := fun e s =>
    stretchParam (R.tail (src e)) (R.head (src e)) F (lineMap (E.tail e) (E.head e) s) with hpar
  have hparI : ∀ e, InDisc E U e → ∀ s ∈ Icc (0 : ℝ) 1,
      lineMap (R.tail (src e)) (R.head (src e)) (par e s) =
        F.symm (lineMap (E.tail e) (E.head e) s) ∧ par e s ∈ Icc (0 : ℝ) 1 := fun e he s hsI =>
    lineMap_stretchParam (R.tail_ne_head _) ((hsrc e he).2.1
      (segment_eq_image_lineMap ℝ (E.tail e) (E.head e) ▸ mem_image_of_mem _ hsI))
  -- the parameter of a segment at a point of it
  have hat : ∀ e, InDisc E U e → ∀ w ∈ segment ℝ (E.tail e) (E.head e), ∃ s ∈ Icc (0 : ℝ) 1,
      lineMap (E.tail e) (E.head e) s = w := fun e _ w hw => by
    rw [segment_eq_image_lineMap] at hw
    exact hw
  have h0 := left_mem_Icc.2 (zero_le_one' ℝ)
  have h1 := right_mem_Icc.2 (zero_le_one' ℝ)
  refine ⟨fun e => comp (src e), fun e s => u (src e) (par e s), fun e he => ?_,
    fun e e' he he' hee => ?_, fun i θ hθ => ?_, fun x ho hu s hsI s' hsI' hss => ?_⟩
  · obtain ⟨hf, hsub, hlt, -⟩ := hsrc e he
    obtain ⟨hmono, hmaps⟩ := strictMonoOn_stretchParam (R.tail_ne_head _) hsub hlt
    obtain ⟨huc, hum, hup⟩ := hrun.1 _ hf
    refine ⟨huc.comp ((continuous_stretchParam _ _ F).comp
      AffineMap.lineMap_continuous).continuousOn hmaps, hum.comp hmono hmaps, fun s hsI => ?_⟩
    rw [hup _ (hparI e he s hsI).2, (hparI e he s hsI).1]
    rfl
  · have hw : lineMap (R.tail (src e')) (R.head (src e')) (par e' 0) =
        lineMap (R.tail (src e)) (R.head (src e)) (par e 1) := by
      rw [(hparI e' he' 0 h0).1, (hparI e he 1 h1).1, AffineMap.lineMap_apply_zero,
        AffineMap.lineMap_apply_one, hee]
    refine hs.lift_eq hrun (hsrc e' he').1 (hsrc e he).1 (hparI e' he' 0 h0).2 (hparI e he 1 h1).2
      hw fun x hx hp => ?_
    rw [hw, (hparI e he 1 h1).1, AffineMap.lineMap_apply_one] at hp
    have hfix := (F.symm_apply_eq).1 (rfl : F.symm (E.head e) = _)
    rw [hs.cross_fixed x hx _ hp] at hfix
    exact (hs.crossPoint_ne_vertex hin hring he hx (hfix ▸ hp)).2 rfl
  · obtain ⟨g, hg, t, ht, hLi⟩ := hrun.2.2.1 i θ hθ
    set y := lineMap (R.tail g) (R.head g) t
    have hy : y ∈ segment ℝ (R.tail g) (R.head g) :=
      segment_eq_image_lineMap ℝ (R.tail g) (R.head g) ▸ mem_image_of_mem _ ht
    have hFy := mem_image_of_mem F hy
    rw [hs.image_eq g hg] at hFy
    rcases hFy with hFy | hFy
    · -- on the segment itself
      obtain ⟨e, he₀, hge⟩ := hin.1.subset ⟨g, hg, rfl⟩
      obtain ⟨hgt, hgh⟩ := Prod.mk.inj hge
      have he : InDisc E U e :=
        ⟨interior_subset (hs.subset he₀.1), interior_subset (hs.subset he₀.2)⟩
      have hsg : src e = g := R.tail_injective (((hsrc e he).2.2.2 he₀).1.trans hgt.symm)
      obtain ⟨s, hsI, hsw⟩ := hat e he (F y) (hgt ▸ hgh ▸ hFy)
      refine ⟨e, he, s, hsI, hLi.trans ?_⟩
      have hv := (hparI e he s hsI).1
      rw [hsw, F.symm_apply_apply, hsg] at hv
      show L (comp g) (u g t) = L (comp (src e)) (u (src e) (par e s))
      rw [hsg, AffineMap.lineMap_injective ℝ (R.tail_ne_head g) hv]
    · obtain ⟨j, -, hFj⟩ := mem_iUnion₂.1 hFy
      obtain ⟨e, he, hwe⟩ := hs.exists_segment_of_mem_arcFrom hring hFj
      obtain ⟨s, hsI, hsw⟩ := hat e he (F y) hwe
      refine ⟨e, he, s, hsI, hLi.trans (hs.lift_eq hrun hg (hsrc e he).1 ht (hparI e he s hsI).2
        ?_ fun x hx hp => ?_)⟩
      · rw [(hparI e he s hsI).1, hsw, F.symm_apply_apply]
      · exact hs.crossPoint_notMem_arcFrom hx hp j 0 ((hs.cross_fixed x hx _ hp) ▸ hFj)
  · have hm : m ≤ (x : ℕ) := (inDisc_over_iff hs.convex hfit x).1 ho
    obtain ⟨ho₀, hu₀⟩ := hfit₀.2.2.2 x hm
    have h0' := hs.fit₀.1
    have hnum := hin.2.1
    set x' : Fin R.numCrossings := ⟨m₀ + (x - m), by omega⟩
    obtain ⟨a, b, a', b'⟩ := hin.2.2 x' x (Nat.le_add_right _ _) (by
      show m₀ + (x - m) + m = x + m₀
      omega)
    have hxo : src (E.overEdge x) = R.overEdge x' :=
      R.tail_injective (((hsrc _ ho).2.2.2 ho₀).1.trans a.symm)
    have hxu : src (E.underEdge x) = R.underEdge x' :=
      R.tail_injective (((hsrc _ hu).2.2.2 hu₀).1.trans a'.symm)
    rw [← a, ← b, ← a', ← b'] at hss
    have hp : Placement.IsCrossPoint R x' (lineMap (R.tail (R.overEdge x'))
        (R.head (R.overEdge x')) s) :=
      ⟨segment_eq_image_lineMap ℝ (R.tail (R.overEdge x')) (R.head (R.overEdge x')) ▸
          mem_image_of_mem _ hsI,
        hss ▸ segment_eq_image_lineMap ℝ (R.tail (R.underEdge x')) (R.head (R.underEdge x')) ▸
          mem_image_of_mem _ hsI'⟩
    have hFp := (F.symm_apply_eq).2 (hs.cross_fixed x' (Nat.le_add_right _ _) _ hp).symm
    have hso : par (E.overEdge x) s = s := by
      rw [hpar]
      dsimp only
      rw [hxo, ← a, ← b, stretchParam, hFp, RoundMoves.segParam_lineMap (R.tail_ne_head _)]
    have hsu : par (E.underEdge x) s' = s' := by
      rw [hpar]
      dsimp only
      rw [hxu, ← a', ← b', ← hss, stretchParam, hFp, hss,
        RoundMoves.segParam_lineMap (R.tail_ne_head _)]
    show L (comp (src (E.underEdge x))) (u _ (par (E.underEdge x) s')) 2 <
      L (comp (src (E.overEdge x))) (u _ (par (E.overEdge x) s)) 2
    rw [hso, hsu, hxo, hxu]
    exact hrun.2.2.2 x' (hs.fit₀.2.2.2 x' (Nat.le_add_right _ _)).1
      (hs.fit₀.2.2.2 x' (Nat.le_add_right _ _)).2 s hsI s' hsI' hss

end Stretches

end FloerLinks.Enlarging

end
