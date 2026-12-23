/-
Points of a link as places of pieces of a drawing.
-/
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Placed
import Canon.Lemmas.FoamCategories.Lasagna.DrawingCode.DoublePoints

/-!
# Places along a strand

A point of a link has a free image exactly when it is no double point, and from a free point a
free arc leads to a plain segment.  A tracked piece placed at one point of a component is placed
at every point to which the component runs without passing over a marked crossing.

## Main results

* `FloerLinks.Sweep.exists_isPlacedAt`: marks at double points and pieces at the others.
* `FloerLinks.Sweep.IsPiecePlace.slide`: a place moves along its component.
-/

noncomputable section

open GlFoam GlFoam.DrawnDiagram FoamCat FoamCat.DrawingCode Knot Set Filter
open FloerLinks.LocalMaps FloerLinks.TraceMatching
open scoped Manifold ContDiff Topology

namespace FloerLinks.Sweep

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {α P : Type*} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {a : SameLink.Drawing L} {m : α → Fin a.diagram.numCrossings}

/-- **The free points of a drawing** lie under the points of the link that are not double. -/
theorem planeProj_mem_image_freeSupport (a : SameLink.Drawing L) {i : Fin n} {r : ℝ} :
    planeProj (L i r) ∈ a.chart '' freeSupport a.diagram ↔ ¬ IsDouble L (L i r) := by
  obtain ⟨comp, u, H⟩ := exists_isTracing a.draws
  constructor
  · rintro ⟨z, hz, he⟩ ⟨hx, y, hy, hne, hxy⟩
    obtain ⟨c, hc⟩ := Placement.exists_crossPoint_of_double a.draws hx hy hne.symm hxy.symm
    rw [← he, Homeomorph.symm_apply_apply] at hc
    exact hz.2 c hc
  · intro hnd
    obtain ⟨e, s, hs, he⟩ := H.cover i r
    refine ⟨_, ⟨mem_iUnion.2 ⟨e, ?_⟩, fun c hc => hnd ?_⟩, (he ▸ H.proj e s hs).symm⟩
    · rw [segment_eq_image_lineMap]
      exact ⟨s, hs, rfl⟩
    · obtain ⟨x, hx, y, hy, hxy, ex, ey⟩ := Placement.isDouble_crossPoint a.draws hc
      rw [← H.proj e s hs, ← he] at ex ey
      refine ⟨mem_iUnion.2 ⟨i, r, rfl⟩, ?_⟩
      by_cases hxi : x = L i r
      · exact ⟨y, hy, hxi ▸ hxy.symm, ey⟩
      · exact ⟨x, hx, hxi, ex⟩

/-- A point of a crossing segment away from its crossing leads over free points to the end on its
side. -/
theorem joinedIn_end {D : DrawnDiagram} (hA : CrossingsApart D) {c : Fin D.numCrossings}
    {f : Fin D.numEdges} (hf : f = D.overEdge c ∨ f = D.underEdge c) {s t₀ : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1)
    (ht₀ : Placement.IsCrossPoint D c (AffineMap.lineMap (D.tail f) (D.head f) t₀)) :
    (s < t₀ → JoinedIn (freeSupport D) (D.tail f) (AffineMap.lineMap (D.tail f) (D.head f) s)) ∧
    (t₀ < s → JoinedIn (freeSupport D) (D.head f)
      (AffineMap.lineMap (D.tail f) (D.head f) s)) := by
  have hfree : ∀ z ∈ Icc (0 : ℝ) 1, z ≠ t₀ →
      AffineMap.lineMap (D.tail f) (D.head f) z ∈ freeSupport D := by
    refine fun z hz hne => ⟨mem_iUnion.2 ⟨f, ?_⟩, fun d hd => hne ?_⟩
    · rw [segment_eq_image_lineMap]
      exact ⟨z, hz, rfl⟩
    obtain rfl := crossing_eq_of_mem hA (f := D.overEdge d) (f' := f) (.inl rfl) hf hd.1
      (by rw [segment_eq_image_lineMap]; exact ⟨z, hz, rfl⟩)
    exact AffineMap.lineMap_injective ℝ (D.tail_ne_head f) (Placement.crossPoint_unique hd ht₀)
  let l : ℝ → ℝ × ℝ := fun z => AffineMap.lineMap (D.tail f) (D.head f) z
  constructor <;> intro hlt
  · refine JoinedIn.ofLine (f := fun z => l (z * s))
      (AffineMap.lineMap_continuous.comp (continuous_id.mul continuous_const)).continuousOn
      (by simp [l]) (by simp [l]) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hfree _ ⟨mul_nonneg hz.1 hs.1, (mul_le_of_le_one_left hs.1 hz.2).trans hs.2⟩
      (((mul_le_of_le_one_left hs.1 hz.2).trans_lt hlt).ne)
  · refine JoinedIn.ofLine (f := fun z => l ((1 - z) + z * s))
      (AffineMap.lineMap_continuous.comp (by fun_prop)).continuousOn
      (by simp [l]) (by simp [l]) ?_
    rintro _ ⟨z, hz, rfl⟩
    have h₁ : s ≤ (1 - z) + z * s := by nlinarith [hz.1, hz.2, hs.2]
    exact hfree _ ⟨hs.1.trans h₁, by nlinarith [hz.1, hs.2]⟩ (hlt.trans_le h₁).ne'

/-- **From a free point a free arc leads to a plain segment.** -/
theorem exists_isPlain_joinedIn {D : DrawnDiagram} (hA : CrossingsApart D) {z : ℝ × ℝ}
    (hz : z ∈ freeSupport D) : ∃ e, D.IsPlain e ∧
      ∃ y ∈ segment ℝ (D.tail e) (D.head e), JoinedIn (freeSupport D) y z := by
  obtain ⟨t, ht⟩ := exists_crossParam hA
  obtain ⟨f, hf⟩ := mem_iUnion.1 hz.1
  by_cases hp : D.IsPlain f
  · exact ⟨f, hp, z, hf, JoinedIn.refl hz⟩
  obtain ⟨c, hc⟩ := exists_crossing_of_not_isPlain hp
  rw [segment_eq_image_lineMap] at hf
  obtain ⟨s, hs, rfl⟩ := hf
  rcases lt_trichotomy s (t f) with h | h | h
  · obtain ⟨g, hg, -⟩ := D.existsUnique_prev f
    exact ⟨g, (hA g f hg.symm).resolve_right hp, D.tail f, hg ▸ right_mem_segment ℝ _ _,
      (joinedIn_end hA hc hs (ht c f hc).2).1 h⟩
  · exact (hz.2 c (h ▸ (ht c f hc).2)).elim
  · obtain ⟨g, hg, -⟩ := D.existsUnique_next f
    exact ⟨g, (hA f g hg).resolve_left hp, D.head f, hg ▸ left_mem_segment ℝ _ _,
      (joinedIn_end hA hc hs (ht c f hc).2).2 h⟩

/-- **Marks at double points and pieces at the other points are placed** on every drawing. -/
theorem exists_isPlacedAt (a : SameLink.Drawing L) {M : α → Fin n × ℝ} {τ : P → Fin n × ℝ}
    (hM : ∀ x, IsDouble L (L (M x).1 (M x).2))
    (hτ : ∀ p, ¬ IsDouble L (L (τ p).1 (τ p).2)) :
    ∃ (m : α → Fin a.diagram.numCrossings) (π : P → a.diagram.Piece),
      IsPlacedAt a m π M τ := by
  have hc : ∀ x, ∃ c, Placement.IsCrossPoint a.diagram c
      (a.chart.symm (planeProj (L (M x).1 (M x).2))) := fun x => by
    obtain ⟨hx, y, hy, hne, hxy⟩ := hM x
    exact Placement.exists_crossPoint_of_double a.draws hx hy hne.symm hxy.symm
  choose m hm using hc
  have he : ∀ p, ∃ e, a.diagram.IsPlain e ∧ ∃ z ∈ segment ℝ (a.diagram.tail e) (a.diagram.head e),
      JoinedIn (a.chart '' freeSupport a.diagram) (a.chart z)
        (planeProj (L (τ p).1 (τ p).2)) := fun p => by
    obtain ⟨z, hz, hzx⟩ := (planeProj_mem_image_freeSupport a).2 (hτ p)
    obtain ⟨e, he, y, hy, hyz⟩ := exists_isPlain_joinedIn a.apart hz
    exact ⟨e, he, y, hy, hzx ▸ hyz.map a.chart.continuous⟩
  choose e he hjoin using he
  refine ⟨m, fun p => .inl (e p), fun x q hq => ?_, fun p => ⟨e p, he p, .refl _, hjoin p⟩⟩
  rw [Placement.crossPoint_unique hq (hm x), Homeomorph.apply_symm_apply]

/-- Pieces on one free arc are joined by passages. -/
theorem eqvGen_of_joinedIn {e e' : Fin a.diagram.numEdges} (he : a.diagram.IsPlain e)
    (he' : a.diagram.IsPlain e') {z z' : ℝ × ℝ}
    (hz : z ∈ segment ℝ (a.diagram.tail e) (a.diagram.head e))
    (hz' : z' ∈ segment ℝ (a.diagram.tail e') (a.diagram.head e'))
    (h : JoinedIn (freeSupport a.diagram) z z') :
    Relation.EqvGen (IsPassage m) (.inl e) (.inl e') :=
  Quot.eqvGen_exact <| apply_eq_of_joinedIn a.apart
    (fun g => Quot.mk (IsPassage m) (.inl g : a.diagram.Piece))
    (fun g _ hg hg' h => Quot.sound (IsPassage.meet
      (isThinPiece_of_isPlain a.uncoloured hg) (isThinPiece_of_isPlain a.uncoloured hg')
      (e := g) rfl h)) he he' hz hz' h

/-- **Passages lead across a crossing that is not marked.** -/
theorem eqvGen_across {x : Fin a.diagram.numCrossings × Bool} (hx : ∀ y, m y ≠ x.1)
    {g g' : Fin a.diagram.numEdges} (hg : a.diagram.IsPlain g) (hg' : a.diagram.IsPlain g')
    (h : a.diagram.tail (a.diagram.strand x) = a.diagram.head g)
    (h' : a.diagram.tail g' = a.diagram.head (a.diagram.strand x)) :
    Relation.EqvGen (IsPassage m) (.inl g) (.inl g') := by
  obtain ⟨c, l⟩ := x
  have thin := fun {f} (hf : a.diagram.IsPlain f) => isThinPiece_of_isPlain a.uncoloured hf
  cases l
  · have h0 : IsThinPiece a.diagram (.inr (c, 1)) := fun r => a.uncoloured _
    have h1 : IsThinPiece a.diagram (.inr (c, 7)) := fun r => a.uncoloured _
    exact .trans _ _ _ (.rel _ _ (.meet (thin hg) h0 (e := g) rfl h))
      (.trans _ _ _ (.rel _ _ (.right hx))
        (.rel _ _ (.meet h1 (thin hg') (e := a.diagram.strand (c, false)) rfl h')))
  · have h0 : IsThinPiece a.diagram (.inr (c, 0)) := fun r => a.uncoloured _
    have h1 : IsThinPiece a.diagram (.inr (c, 6)) := fun r => a.uncoloured _
    exact .trans _ _ _ (.rel _ _ (.meet (thin hg) h0 (e := g) rfl h))
      (.trans _ _ _ (.rel _ _ (.left hx))
        (.rel _ _ (.meet h1 (thin hg') (e := a.diagram.strand (c, true)) rfl h')))

/-- A place is that of every point on its free arc. -/
theorem IsPiecePlace.congr {q : a.diagram.Piece} {x y : ℝ × ℝ} (h : IsPiecePlace a m q x)
    (hxy : JoinedIn (a.chart '' freeSupport a.diagram) x y) : IsPiecePlace a m q y := by
  obtain ⟨e, he, hq, z, hz, hzx⟩ := h
  exact ⟨e, he, hq, z, hz, hzx.trans hxy⟩

/-- A place moves to a plain segment joined to its own by passages. -/
theorem IsPiecePlace.move {q : a.diagram.Piece} {x y : ℝ × ℝ} (h : IsPiecePlace a m q x)
    {g g' : Fin a.diagram.numEdges} (hg : a.diagram.IsPlain g) (hg' : a.diagram.IsPlain g')
    (hgg : Relation.EqvGen (IsPassage m) (.inl g) (.inl g')) {w w' : ℝ × ℝ}
    (hw : w ∈ segment ℝ (a.diagram.tail g) (a.diagram.head g))
    (hw' : w' ∈ segment ℝ (a.diagram.tail g') (a.diagram.head g'))
    (hx : JoinedIn (a.chart '' freeSupport a.diagram) (a.chart w) x)
    (hy : JoinedIn (a.chart '' freeSupport a.diagram) (a.chart w') y) : IsPiecePlace a m q y := by
  obtain ⟨e, he, hq, z, hz, hzx⟩ := h
  obtain ⟨γ, hγ⟩ := hzx.trans hx.symm
  have hzw : JoinedIn (freeSupport a.diagram) z w :=
    ⟨(γ.map a.chart.symm.continuous).cast (a.chart.symm_apply_apply _).symm
      (a.chart.symm_apply_apply _).symm, fun t => by
        obtain ⟨v, hv, hvt⟩ := hγ t
        show a.chart.symm (γ t) ∈ freeSupport a.diagram
        rwa [← hvt, Homeomorph.symm_apply_apply]⟩
  exact ⟨g', hg', .trans _ _ _ hq (.trans _ _ _ (eqvGen_of_joinedIn he hg hz hw hzw) hgg),
    w', hw', hy⟩

/-- Near each parameter the others are no double points, and the places agree there, where the
crossing over the parameter is not marked. -/
theorem exists_radius_place (a : SameLink.Drawing L) (m : α → Fin a.diagram.numCrossings)
    (q : a.diagram.Piece) (i : Fin n) (r : ℝ)
    (hr : ∀ y p, Placement.IsCrossPoint a.diagram (m y) p → a.chart p ≠ planeProj (L i r)) :
    ∃ δ > 0, (∀ v, |v - r| < δ → v ≠ r → ¬ IsDouble L (L i v)) ∧
      ∀ v v', |v - r| < δ → |v' - r| < δ → ¬ IsDouble L (L i v) → ¬ IsDouble L (L i v') →
        IsPiecePlace a m q (planeProj (L i v)) → IsPiecePlace a m q (planeProj (L i v')) := by
  obtain ⟨comp, u, H⟩ := exists_isTracing a.draws
  have hc : Continuous fun v => planeProj (L i v) := by
    have := (L.contMDiff i).continuous
    simp only [planeProj]
    fun_prop
  by_cases hd : IsDouble L (L i r)
  swap
  · -- the double points are closed
    have hopen : IsOpen {v | ¬ IsDouble L (L i v)} := by
      have hset : {v | IsDouble L (L i v)} = (fun v => planeProj (L i v)) ⁻¹'
          (a.chart '' {p | ∃ c, Placement.IsCrossPoint a.diagram c p}) := by
        ext v
        constructor
        · rintro ⟨hx, y, hy, hne, hxy⟩
          exact ⟨_, Placement.exists_crossPoint_of_double a.draws hx hy hne.symm hxy.symm,
            a.chart.apply_symm_apply _⟩
        · rintro ⟨p, ⟨c, hp⟩, hpv⟩
          by_contra hnd
          obtain ⟨z, hz, hzv⟩ := (planeProj_mem_image_freeSupport a).2 hnd
          exact hz.2 c (a.chart.injective (hzv.trans hpv.symm) ▸ hp)
      have hclosed : IsClosed {v | IsDouble L (L i v)} := by
        rw [hset]
        refine IsClosed.preimage hc (a.chart.isClosed_image.2 ?_)
        rw [show {p | ∃ c, Placement.IsCrossPoint a.diagram c p} =
          ⋃ c, {p | Placement.IsCrossPoint a.diagram c p} by ext; simp]
        refine isClosed_iUnion_of_finite fun c => ?_
        exact (Set.Subsingleton.finite fun p hp q hq =>
          Placement.crossPoint_unique hp hq).isClosed
      exact hclosed.isOpen_compl
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen r hd
    refine ⟨δ, hδ, fun v hv _ => hball (by rwa [Metric.mem_ball, Real.dist_eq]),
      fun v v' hv hv' _ _ h => h.congr ?_⟩
    refine JoinedIn.ofLine (f := fun z => planeProj (L i (AffineMap.lineMap v v' z)))
      (hc.comp AffineMap.lineMap_continuous).continuousOn (by simp) (by simp) ?_
    rintro _ ⟨z, hz, rfl⟩
    refine (planeProj_mem_image_freeSupport a).2 (hball ((convex_ball r δ).segment_subset
      (show v ∈ Metric.ball r δ by rwa [Metric.mem_ball, Real.dist_eq])
      (show v' ∈ Metric.ball r δ by rwa [Metric.mem_ball, Real.dist_eq]) ?_))
    exact segment_eq_image_lineMap ℝ v v' ▸ mem_image_of_mem _ hz
  -- at a double point the strand of its crossing covers the nearby parameters
  obtain ⟨x, hx⟩ := H.exists_eq_strandPoint hd
  set f := a.diagram.strand x
  set ρ := H.crossParam x
  have hρ := H.crossParam_mem x
  have hρI := Ioo_subset_Icc_self hρ
  have h0 : u f 0 < u f ρ := H.strictMonoOn f (left_mem_Icc.2 zero_le_one) hρI hρ.1
  have h1 : u f ρ < u f 1 := H.strictMonoOn f hρI (right_mem_Icc.2 zero_le_one) hρ.2
  obtain ⟨hi, k, hk⟩ := L.injective hx.symm
  have hline : ∀ v, |v - r| < min (u f ρ - u f 0) (u f 1 - u f ρ) →
      ∃ s ∈ Icc (0 : ℝ) 1, L i v = L (comp f) (u f s) ∧ (v < r → s < ρ) ∧ (r < v → ρ < s) ∧
        (v = r ↔ s = ρ) := by
    intro v hv
    obtain ⟨hv0, hv1⟩ := abs_lt.1 hv
    obtain ⟨s, hs, hsv⟩ := H.exists_param f (left_mem_Icc.2 zero_le_one)
      (right_mem_Icc.2 zero_le_one) zero_le_one (r := v - r + u f ρ)
      ⟨by linarith [min_le_left (u f ρ - u f 0) (u f 1 - u f ρ)],
        by linarith [min_le_right (u f ρ - u f 0) (u f 1 - u f ρ)]⟩
    refine ⟨s, hs, ?_, fun h => (H.strictMonoOn f).lt_iff_lt hs hρI |>.1 (by linarith),
      fun h => (H.strictMonoOn f).lt_iff_lt hρI hs |>.1 (by linarith),
      fun h => (H.strictMonoOn f).injOn hs hρI (by linarith), fun h => by subst h; linarith⟩
    subst hi
    rw [hsv, show v = v - r + u f ρ + k * (2 * Real.pi) by linarith,
      show v - r + u f ρ + k * (2 * Real.pi) - r + u f ρ = v - r + u f ρ by linarith]
    exact (L.periodic _).int_mul k _
  refine ⟨_, lt_min (sub_pos.2 h0) (sub_pos.2 h1), fun v hv hne hdv => ?_,
    fun v v' hv hv' hdv hdv' h => ?_⟩
  · obtain ⟨s, hs, hLv, -, -, hiff⟩ := hline v hv
    exact hne (hiff.2 (H.eq_crossParam x hs (hLv ▸ hdv)))
  have hstrand : f = a.diagram.overEdge x.1 ∨ f = a.diagram.underEdge x.1 := by
    obtain ⟨c, l⟩ := x
    rcases a.diagram.strands c with ⟨-, hl, hr'⟩ | ⟨-, hl, hr'⟩ <;> cases l <;>
      simp [f, DrawnDiagram.strand, hl, hr']
  obtain ⟨p, hp, -⟩ := Placement.exists_crossPoint x.1
  have hpr : a.chart p = planeProj (L i r) := hx ▸ (H.planeProj_strandPoint x hp).symm
  have hρp : Placement.IsCrossPoint a.diagram x.1
      (AffineMap.lineMap (a.diagram.tail f) (a.diagram.head f) ρ) := by
    have e := H.proj f ρ hρI
    have e' : planeProj (L (comp f) (u f ρ)) = a.chart p := (H.planeProj_strandPoint x hp)
    rwa [← a.chart.injective (e'.symm.trans e)]
  obtain ⟨g, hg, -⟩ := a.diagram.existsUnique_prev f
  obtain ⟨g', hg', -⟩ := a.diagram.existsUnique_next f
  have hgp := (a.apart g f hg.symm).resolve_right (a.diagram.not_isPlain_strand x)
  have hgp' := (a.apart f g' hg').resolve_left (a.diagram.not_isPlain_strand x)
  have hx' : ∀ y, m y ≠ x.1 := fun y e => hr y p (e ▸ hp) hpr
  -- a point near the crossing is placed at the segment before or after it
  have hside : ∀ w, |w - r| < min (u f ρ - u f 0) (u f 1 - u f ρ) → ¬ IsDouble L (L i w) →
      ∃ e z, a.diagram.IsPlain e ∧ Relation.EqvGen (IsPassage m) (.inl g) (.inl e) ∧
        z ∈ segment ℝ (a.diagram.tail e) (a.diagram.head e) ∧
        JoinedIn (a.chart '' freeSupport a.diagram) (a.chart z) (planeProj (L i w)) := by
    intro w hw hdw
    obtain ⟨s, hs, hLw, hlt, hgt, -⟩ := hline w hw
    rw [hLw, H.proj f s hs]
    have hne : w ≠ r := fun e => hdw (e ▸ hd)
    rcases hne.lt_or_gt with h' | h'
    · exact ⟨g, _, hgp, .refl _, hg ▸ right_mem_segment ℝ _ _,
        ((joinedIn_end a.apart hstrand hs hρp).1 (hlt h')).map a.chart.continuous⟩
    · exact ⟨g', _, hgp', eqvGen_across hx' hgp hgp' hg.symm hg',
        hg' ▸ left_mem_segment ℝ _ _,
        ((joinedIn_end a.apart hstrand hs hρp).2 (hgt h')).map a.chart.continuous⟩
  obtain ⟨e, z, he, hge, hz, hzv⟩ := hside v hv hdv
  obtain ⟨e', z', he', hge', hz', hzv'⟩ := hside v' hv' hdv'
  exact h.move he he' (.trans _ _ _ (.symm _ _ hge) hge') hz hz' hzv hzv'

/-- **A place moves along its component**, marked crossings avoided. -/
theorem IsPiecePlace.slide {q : a.diagram.Piece} {i : Fin n} {s t : ℝ}
    (h : IsPiecePlace a m q (planeProj (L i s))) (hs : ¬ IsDouble L (L i s))
    (ht : ¬ IsDouble L (L i t))
    (hrun : ∀ r ∈ uIcc s t, ∀ y p, Placement.IsCrossPoint a.diagram (m y) p →
      a.chart p ≠ planeProj (L i r)) :
    IsPiecePlace a m q (planeProj (L i t)) := by
  classical
  have hloc := fun r : uIcc s t => exists_radius_place a m q i r (hrun r r.2)
  choose δ hδ hnd hsame using hloc
  let good : uIcc s t → Prop := fun r => ∀ v : ℝ, |v - (r : ℝ)| < δ r → ¬ IsDouble L (L i v) →
    IsPiecePlace a m q (planeProj (L i v))
  have key : ∀ r r' : uIcc s t, |(r' : ℝ) - r| < δ r → (good r ↔ good r') := by
    intro r r' hrr
    obtain ⟨v, hvr, hvr', hne, hne'⟩ : ∃ v : ℝ, |v - (r : ℝ)| < δ r ∧ |v - (r' : ℝ)| < δ r' ∧
        v ≠ r ∧ v ≠ r' := by
      have h₁ : ∀ᶠ v : ℝ in 𝓝 (r' : ℝ), |v - (r : ℝ)| < δ r ∧ |v - (r' : ℝ)| < δ r' :=
        (((continuous_id.sub (continuous_const (y := (r : ℝ)))).abs.tendsto
          (r' : ℝ)).eventually_lt_const hrr).and
          (((continuous_id.sub (continuous_const (y := (r' : ℝ)))).abs.tendsto
            (r' : ℝ)).eventually_lt_const (by simpa using hδ r'))
      have h₂ : ∀ᶠ v in 𝓝[≠] (r' : ℝ), v ≠ (r : ℝ) ∧ v ≠ r' := by
        refine (Filter.Eventually.and ?_ self_mem_nhdsWithin)
        rcases eq_or_ne (r : ℝ) r' with e | e
        · exact e ▸ self_mem_nhdsWithin
        · exact eventually_ne_nhdsWithin e.symm
      obtain ⟨v, ⟨a₁, a₂⟩, a₃, a₄⟩ := ((h₁.filter_mono nhdsWithin_le_nhds).and h₂).exists
      exact ⟨v, a₁, a₂, a₃, a₄⟩
    have hv := hnd r v hvr hne
    exact ⟨fun hg w hw hdw => hsame r' v w hvr' hw hv hdw (hg v hvr hv),
      fun hg w hw hdw => hsame r v w hvr hw hv hdw (hg v hvr' hv)⟩
  have hconst : IsLocallyConstant fun r => decide (good r) :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun r => by
      have : ∀ᶠ r' in 𝓝 r, |((r' : uIcc s t) : ℝ) - r| < δ r :=
        ((continuous_subtype_val.sub continuous_const).abs.tendsto r).eventually_lt_const
          (by simpa using hδ r)
      filter_upwards [this] with r' hr'
      exact decide_eq_decide.2 (key r r' hr').symm
  have : PreconnectedSpace (uIcc s t) := Subtype.preconnectedSpace isPreconnected_uIcc
  have hst := hconst.apply_eq_of_preconnectedSpace ⟨s, left_mem_uIcc⟩ ⟨t, right_mem_uIcc⟩
  have hgs : good ⟨s, left_mem_uIcc⟩ := fun v hv hdv =>
    hsame ⟨s, left_mem_uIcc⟩ s v (by simpa using hδ ⟨s, left_mem_uIcc⟩) hv hs hdv h
  exact (decide_eq_decide.1 hst).1 hgs t (by simpa using hδ ⟨t, right_mem_uIcc⟩) ht

end FloerLinks.Sweep
