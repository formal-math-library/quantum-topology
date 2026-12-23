/-
Straightenings inside a frame round a given centre.
-/
import Canon.FoamCategories.Ball.Proofs.LocalComparisons.FrameStraightening
import Canon.Lemmas.FloerLinks.SameLink.Reposition

/-!
# Straightenings inside a frame round a centre

Diagrams are shifted so that the centre of the frame is at the origin, straightened there, and
shifted back.

## Main results

* `FloerLinks.InnerMoves.exists_straightening_at`: the motion.
-/

open Set Filter Topology AffineMap GlFoam FoamCat

noncomputable section

namespace FloerLinks.InnerMoves

open SameLink

variable {D D' : DrawnDiagram} {o : ℝ × ℝ}

/-- Shifted segments. -/
theorem image_sub_segment (o a b : ℝ × ℝ) :
    (· - o) '' segment ℝ a b = segment ℝ (a - o) (b - o) :=
  image_segment ℝ (AffineMap.id ℝ (ℝ × ℝ) - AffineMap.const ℝ (ℝ × ℝ) o) a b

/-- The shifted corners are in position. -/
theorem isPosition_shift (D : DrawnDiagram) (o : ℝ × ℝ) :
    IsPosition D fun e => D.tail e - o := by
  have h := isPosition_tail D
  have hinj : Function.Injective fun x : ℝ × ℝ => x - o := sub_left_injective
  have hseg : ∀ e, movedSegment D (fun e => D.tail e - o) e =
      (· - o) '' movedSegment D D.tail e := fun e => (image_sub_segment o _ _).symm
  have hcor : ∀ c, movedCorners D (fun e => D.tail e - o) c =
      (· - o) '' movedCorners D D.tail c := fun c => by
    simp only [movedCorners, image_insert_eq, image_singleton]
  have hhull : ∀ c, convexHull ℝ (movedCorners D (fun e => D.tail e - o) c) =
      (· - o) '' convexHull ℝ (movedCorners D D.tail c) := fun c => by
    rw [hcor]
    exact ((AffineMap.id ℝ (ℝ × ℝ) - AffineMap.const ℝ (ℝ × ℝ) o).image_convexHull _).symm
  refine ⟨hinj.comp h.injective, fun c => ?_, fun e e' hne hc => ?_, fun c e h₁ h₂ => ?_,
    fun c c' hne => ?_⟩
  · obtain ⟨h₁, h₂⟩ := h.crosses c
    simp only [sub_sub_sub_cancel_right]
    refine ⟨h₁, ?_⟩
    obtain ⟨z, hz, hz'⟩ := h₂
    refine ⟨z - o, ?_, ?_⟩ <;>
      rw [← mem_openSegment_translate ℝ o] <;> simpa only [add_sub_cancel]
  · rw [hseg, hseg, ← image_inter hinj]
    refine (image_mono (h.meet e e' hne hc)).trans (subset_of_eq ?_)
    simp only [image_inter hinj, image_insert_eq, image_singleton]
  · rw [hhull, hseg, hcor, ← image_inter hinj]
    refine (image_mono (h.quad_edge c e h₁ h₂)).trans (subset_of_eq ?_)
    simp only [image_inter hinj, image_insert_eq, image_singleton]
  · rw [hhull, hhull, hcor, hcor, ← image_inter hinj, ← image_inter hinj]
    exact image_mono (h.quad_quad c c' hne)

/-- Points of shifted segments. -/
theorem lineMap_sub (a b : ℝ × ℝ) (r : ℝ) :
    lineMap (a - o) (b - o) r = lineMap a b r - o := by
  simp only [lineMap_apply_module']
  abel_nf

/-- The shifted pushes. -/
theorem isPush_comp_sub {d : ℝ × ℝ → ℝ × ℝ} (hd : IsPush d) (o : ℝ × ℝ) :
    IsPush fun x => d (x - o) := by
  obtain ⟨hpl, K, hK, hL⟩ := hd
  refine ⟨fun a b => ?_, K, hK, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  · obtain ⟨S, hS⟩ := hpl (a - o) (b - o)
    refine ⟨S, fun x y hxy hz s hs => ?_⟩
    simpa only [lineMap_sub] using hS x y hxy hz s hs
  · simpa only [dist_sub_right] using hL.dist_le_mul (x - o) (y - o)

/-- The motion of shifted pushes. -/
theorem motion_map_sub (l : List (ℝ × ℝ → ℝ × ℝ)) (o x : ℝ × ℝ) :
    motion (l.map fun d y => d (y - o)) x = motion l (x - o) + o := by
  induction l generalizing x with
  | nil => simp
  | cons d l ih => rw [List.map_cons, motion_cons, motion_cons, ih, add_sub_right_comm]

/-- The support of a shifted diagram. -/
theorem diagramSupport_shift (D : DrawnDiagram) (o : ℝ × ℝ) :
    diagramSupport (reposition D _ (isPosition_shift D o)) = (· - o) '' diagramSupport D := by
  unfold diagramSupport
  rw [image_iUnion]
  refine iUnion_congr fun (e : Fin D.numEdges) => ?_
  rw [image_sub_segment]
  show segment ℝ (D.tail e - o) (D.tail (D.succEdge e) - o) = _
  rw [D.tail_succEdge]

/-- Points of a shifted diagram. -/
theorem point_shift (D : DrawnDiagram) (o : ℝ × ℝ) (e : Fin D.numEdges) (r : ℝ) :
    point (reposition D _ (isPosition_shift D o)) e r = point D e r - o := by
  show lineMap (D.tail e - o) (D.tail (D.succEdge e) - o) r = lineMap (D.tail e) (D.head e) r - o
  rw [D.tail_succEdge, lineMap_sub]

/-- **Straightening round a centre.**  A homeomorphism that is the identity off the inside of a
frame at `o` and carries one diagram onto another, crossings included, is straightened by a motion
that stands still off the inside of the frame. -/
theorem exists_straightening_at {ε A M : ℝ} (hA : 0 < A) (hM : 0 < M)
    (hheight : ∀ x ∈ diagramSupport D, x - o ∈ closedRegion (band ε (-A) A M) →
      (x - o).2 ∈ Ioo (-M) M)
    (hspecial : ∀ z ∈ specialPoints D, z - o ∈ closedRegion (band ε (-A) A M) →
      z - o ∈ openRegion (band ε (-A) A M))
    (hinj : InjOn (tilt ε) (specialPoints D)) (g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ))
    (hg : ∀ x, x - o ∉ openRegion (band ε (-A) A M) → g x = x)
    (himage : g '' diagramSupport D = diagramSupport D')
    {σ : Fin D.numCrossings ≃ Fin D'.numCrossings} (hσ : MatchesCrossings D D' g σ) :
    ∃ l : List (ℝ × ℝ → ℝ × ℝ), (∀ d ∈ l, IsPush d) ∧
      (∀ j, ∀ x, x - o ∉ openRegion (band ε (-A) A M) → motion (l.take j) x = x) ∧
      (∀ j c s s', CrossesAt D' c s s' → IsStraightAt (motion (l.take j))
        (D'.tail (D'.overEdge c)) (D'.head (D'.overEdge c)) s) ∧
      ∀ e, motion l (g (D.tail e)) = D.tail e ∧
        (motion l ∘ g) '' segment ℝ (D.tail e) (D.head e) =
          segment ℝ (D.tail e) (D.head e) := by
  set D₁ := reposition D _ (isPosition_shift D o) with hD₁
  set D₁' := reposition D' _ (isPosition_shift D' o) with hD₁'
  set g₁ := (Homeomorph.addRight o).trans (g.trans (Homeomorph.addRight (-o))) with hg₁
  have hg₁x : ∀ x, g₁ (x - o) = g x - o := fun x => by simp [g₁, sub_eq_add_neg]
  have hsp : ∀ z ∈ specialPoints D₁, ∃ w ∈ specialPoints D, z = w - o := fun z hz => by
    rcases mem_specialPoints.1 hz with ⟨e, rfl⟩ | ⟨c, rfl⟩
    · exact ⟨_, tail_mem_specialPoints (D := D) e, rfl⟩
    · refine ⟨point D (D.overEdge c) (overParam D c), crossing_mem_specialPoints (D := D) c, ?_⟩
      have h := point_shift D o (D.overEdge c) (overParam D₁ c)
      refine h.trans (congrArg (· - o) ?_)
      have hx : CrossesAt D c (overParam D₁ c) (underParam D₁ c) := by
        have h' : point D₁ (D.overEdge c) (overParam D₁ c) =
            point D₁ (D.underEdge c) (underParam D₁ c) := point_overParam c
        rw [point_shift, point_shift] at h'
        exact sub_left_injective h'
      rw [(eq_params_of_crossesAt hx).1]
  have F : IsFramed D₁ ε A M := by
    refine ⟨hM, hA, fun x hx hxK => ?_, fun z hz hzK => ?_, fun z hz z' hz' he => ?_⟩
    · rw [diagramSupport_shift] at hx
      obtain ⟨w, hw, rfl⟩ := hx
      exact hheight w hw hxK
    · obtain ⟨w, hw, rfl⟩ := hsp z hz
      exact hspecial w hw hzK
    · obtain ⟨w, hw, rfl⟩ := hsp z hz
      obtain ⟨w', hw', rfl⟩ := hsp z' hz'
      rw [map_sub, map_sub] at he
      rw [hinj hw hw' (sub_left_injective he)]
  have hoff : ∀ x, x ∉ openRegion (band ε (-A) A M) → g₁ x = x := fun x hx => by
    rw [show x = (x + o) - o from (add_sub_cancel_right x o).symm, hg₁x,
      hg (x + o) (by rwa [add_sub_cancel_right])]
  have himage₁ : g₁ '' diagramSupport D₁ = diagramSupport D₁' := by
    rw [diagramSupport_shift, diagramSupport_shift, ← himage, image_image, image_image]
    exact image_congr fun x _ => hg₁x x
  have hσ₁ : MatchesCrossings D₁ D₁' g₁ σ := by
    intro c s s' hx
    have hx' : CrossesAt D c s s' := by
      have h' : point D₁ (D.overEdge c) s = point D₁ (D.underEdge c) s' := hx
      rw [point_shift, point_shift] at h'
      exact sub_left_injective h'
    have hseg : ∀ e : Fin D'.numEdges, segment ℝ (D₁'.tail e) (D₁'.head e) =
        (· - o) '' segment ℝ (D'.tail e) (D'.head e) := fun e => by
      show segment ℝ (D'.tail e - o) (D'.tail (D'.succEdge e) - o) = _
      rw [D'.tail_succEdge, image_sub_segment]
    have hpt : ∀ r, g₁ (lineMap (D₁.tail (D₁.overEdge c)) (D₁.head (D₁.overEdge c)) r) =
        g (lineMap (D.tail (D.overEdge c)) (D.head (D.overEdge c)) r) - o := fun r =>
      (congrArg g₁ (point_shift D o (D.overEdge c) r)).trans (hg₁x _)
    obtain ⟨hu, ho⟩ := hσ c s s' hx'
    refine ⟨?_, ho.mono fun r hr => ?_⟩
    · rw [hpt]
      exact hseg _ ▸ mem_image_of_mem _ hu
    · rw [hpt]
      exact hseg _ ▸ mem_image_of_mem _ hr
  obtain ⟨l, hl, hfix, hstr, hkeep⟩ := F.exists_straightening hoff himage₁ hσ₁
  have htake : ∀ j, (l.map fun d y => d (y - o)).take j =
      (l.take j).map fun d y => d (y - o) := fun j => List.map_take.symm
  refine ⟨l.map fun d y => d (y - o), fun d hd => ?_, fun j x hx => ?_,
    fun j c s s' hx => ?_, fun e => ?_⟩
  · obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hd
    exact isPush_comp_sub (hl d' hd') o
  · rw [htake, motion_map_sub, hfix j _ hx, sub_add_cancel]
  · have hx₁ : CrossesAt D₁' c s s' := by
      show point D₁' (D'.overEdge c) s = point D₁' (D'.underEdge c) s'
      rw [point_shift, point_shift]
      exact congrArg (· - o) hx
    obtain ⟨v, hv⟩ := hstr j c s s' hx₁
    refine ⟨v, hv.mono fun r hr => ?_⟩
    have hpt : ∀ r, lineMap (D₁'.tail (D₁'.overEdge c)) (D₁'.head (D₁'.overEdge c)) r =
        lineMap (D'.tail (D'.overEdge c)) (D'.head (D'.overEdge c)) r - o :=
      point_shift D' o (D'.overEdge c)
    rw [hpt, hpt] at hr
    rw [htake, motion_map_sub, motion_map_sub, hr]
    abel_nf
  · obtain ⟨h₁, h₂⟩ := hkeep e
    change motion l (g₁ (D.tail e - o)) = D.tail e - o at h₁
    change (motion l ∘ g₁) '' segment ℝ (D.tail e - o) (D.tail (D.succEdge e) - o) =
      segment ℝ (D.tail e - o) (D.tail (D.succEdge e) - o) at h₂
    rw [hg₁x] at h₁
    rw [D.tail_succEdge, ← image_sub_segment, image_image] at h₂
    refine ⟨by rw [motion_map_sub, h₁, sub_add_cancel], ?_⟩
    have h₃ := congrArg (fun X => (· + o) '' X) h₂
    simp only [image_image, Function.comp_apply, hg₁x, sub_add_cancel, image_id'] at h₃
    exact (image_congr fun x _ => motion_map_sub l o (g x)).trans h₃

end FloerLinks.InnerMoves
