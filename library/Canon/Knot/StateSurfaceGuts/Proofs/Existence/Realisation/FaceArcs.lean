/-
The intervals of the members of a region on the rim of a face.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.CellPoints
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.Shape
import Canon.Lemmas.SkeinStructure.Guts.ChordPairs

/-!
# Members on the rim of a face

On the rim of a face the intervals of the members of a region through that face are disjoint
arcs, one for each member.  Two of their ends are adjacent when a connected part of the rim
joins them and meets the arcs nowhere else.

## Main definitions

* `SkeinStructure.Guts.DiscSystem.Member`, `SkeinStructure.Guts.DiscSystem.IsFaceChart`.
* `SkeinStructure.Guts.DiscSystem.memberArc`, `SkeinStructure.Guts.DiscSystem.IsMemberEnd`,
  `SkeinStructure.Guts.DiscSystem.IsGapEnd`, `SkeinStructure.Guts.DiscSystem.Adjacent`.
* `SkeinStructure.Guts.DiscSystem.regionRim`, `SkeinStructure.Guts.DiscSystem.faceHull`: the part
  of the rim that a region takes, and the part of the disc that it spans.

## Main results

* `SkeinStructure.Guts.DiscSystem.exists_memberPath`: the intervals are arcs with their ends.
* `SkeinStructure.Guts.DiscSystem.disjoint_memberArc`: they are disjoint.
-/

open Set Metric Topology
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}
variable {φ : ℂ → X} {F : Set X} {Φ : Set (Set X)} {t : ℝ}

variable (D) in
/-- A member of a region: a side with the cell that has the faces of the region there. -/
abbrev Member (Φ : Set (Set X)) :=
  {p : (Fin m × Bool) × Set (Σ i, Fin (D.sides i)) //
    p.2 ∈ D.cellsOn p.1.1 ∧ D.cellFaces p.1.2 p.2 = Φ}

variable (D) in
/-- The properties of the chart of a face. -/
structure IsFaceChart (φ : ℂ → X) (F : Set X) : Prop where
  continuousOn : ContinuousOn φ (closedBall 0 1)
  injOn : InjOn φ (closedBall 0 1)
  image_eq : φ '' closedBall 0 1 = F
  ne_side : ∀ v ∈ ball (0 : ℂ) 1, ∀ i b z, φ v ≠ D.side i b z
  exists_circle : ∀ i b z, D.side i b z ∈ F → ∃ u : Circle, φ u = D.side i b z
  notMem_parabolic : ∀ v ∈ ball (0 : ℂ) 1, φ v ∉ parabolic P

variable (D) in
/-- The points of the rim on the interval of a member. -/
def memberArc (φ : ℂ → X) (p : D.Member Φ) (t : ℝ) : Set Circle :=
  {u | ∃ x ∈ p.1.2, ∃ r : ℝ, |r| ≤ 1 ∧ φ u = D.side x.1 p.1.1.2 (D.cellPoint p.1.2 x t r)}

variable (D) in
/-- An end of the interval of a member on the rim. -/
def IsMemberEnd (φ : ℂ → X) (p : D.Member Φ) (t : ℝ) (u : Circle) : Prop :=
  ∃ x ∈ p.1.2, ∃ r : ℝ, (r = 1 ∨ r = -1) ∧ φ u = D.side x.1 p.1.1.2 (D.cellPoint p.1.2 x t r)

variable (D) in
/-- An end of the chord of a gap of the region, on the rim. -/
def IsGapEnd (φ : ℂ → X) (Φ : Set (Set X)) (t : ℝ) (u : Circle) : Prop :=
  ∃ (q : D.gaps) (e : Bool), D.gapRegion q = Φ ∧ φ u = D.gapSide q t (endPoint e)

variable (D) in
/-- Two ends are adjacent when a connected part of the rim joins them and meets the intervals
nowhere else. -/
def Adjacent (φ : ℂ → X) (Φ : Set (Set X)) (t : ℝ) (a b : Circle) : Prop :=
  a ≠ b ∧ (∃ p : D.Member Φ, D.IsMemberEnd φ p t a) ∧ (∃ p : D.Member Φ, D.IsMemberEnd φ p t b) ∧
    ∃ S : Set Circle, IsPreconnected S ∧ a ∈ S ∧ b ∈ S ∧
      ∀ p : D.Member Φ, S ∩ D.memberArc φ p t ⊆ {a, b}

variable (D) in
/-- The points of the rim that a region takes at the parameter `0`: those in the sections of its
members, and those of the rectangles over the gaps that they hold. -/
def regionRim (φ : ℂ → X) (Φ : Set (Set X)) : Set Circle :=
  {u | φ u ∈ D.memberSet Φ ∨ φ u ∈ parabolic P ∧
    (connectedComponentIn (parabolic P ∩ D.cut) (φ u) ∩ D.memberSet Φ).Nonempty}

variable (D) in
/-- The part of the disc on the inner side of the chords of the gaps of a region. -/
def faceHull (φ : ℂ → X) (Φ : Set (Set X)) : Set ℂ :=
  closedBall 0 1 ∩ {z | ∀ α β : ℝ, α < β → β < α + 2 * π →
    D.Adjacent φ Φ 0 (Circle.exp α) (Circle.exp β) → D.IsGapEnd φ Φ 0 (Circle.exp α) →
    (∀ p : D.Member Φ, Disjoint (Circle.exp '' Ioo α β) (D.memberArc φ p 0)) →
    0 ≤ chordMap (Circle.exp α) (Circle.exp β) z}

/-- Adjacency is symmetric. -/
theorem Adjacent.symm {a b : Circle} (h : D.Adjacent φ Φ t a b) : D.Adjacent φ Φ t b a := by
  obtain ⟨hne, ha, hb, S, hS, haS, hbS, hsub⟩ := h
  exact ⟨hne.symm, hb, ha, S, hS, hbS, haS, fun p => pair_comm a b ▸ hsub p⟩

/-- The chart of a face exists. -/
theorem exists_isFaceChart (hX : IsPared P) (hP : Manifold3.IsIncompressiblePair P)
    (hD : D.IsPrime) (hΦ : Φ ∈ D.regions) (hF : F ∈ Φ) : ∃ φ, D.IsFaceChart φ F := by
  obtain ⟨w, V, hV, rfl⟩ := hΦ
  obtain ⟨x, -, rfl⟩ := hF
  obtain ⟨φ, h1, h2, h3, h4, h5, h6⟩ := exists_rimFaceChart hX hP hD x.1 w.2 x.2
  exact ⟨φ, h1, h2, h3, h4, h5, h6⟩

/-- The chart of a face is one-to-one on the circle. -/
theorem IsFaceChart.eq_of_eq (hφ : D.IsFaceChart φ F) {u v : Circle} (h : φ u = φ v) : u = v :=
  Circle.ext (hφ.injOn (mem_closedBall_zero_iff.2 (Circle.norm_coe u).le)
    (mem_closedBall_zero_iff.2 (Circle.norm_coe v).le) h)

/-- The points of the rim are in the face. -/
theorem IsFaceChart.mem (hφ : D.IsFaceChart φ F) (u : Circle) : φ u ∈ F :=
  hφ.image_eq ▸ mem_image_of_mem φ (mem_closedBall_zero_iff.2 (Circle.norm_coe u).le)

/-- Every member has one edge in a face of its region. -/
theorem exists_memberEdge (hD : D.IsPrime) (p : D.Member Φ) (hF : F ∈ Φ) :
    ∃ x ∈ p.1.2, x.1 = p.1.1.1 ∧ D.edgeFace x.1 p.1.1.2 x.2 = F ∧
      ∀ y ∈ p.1.2, D.edgeFace y.1 p.1.1.2 y.2 = F → y = x := by
  obtain ⟨⟨⟨i, b⟩, V⟩, hV, rfl⟩ := p
  obtain ⟨⟨j, f⟩, hx, rfl⟩ := hF
  obtain rfl : j = i := hV.2 _ hx
  refine ⟨_, hx, rfl, rfl, fun y hy he => ?_⟩
  obtain ⟨j', g⟩ := y
  obtain rfl : j' = j := hV.2 _ hy
  obtain rfl := hD.edgeFace_injective j' b he
  rfl

/-- A point of an interval in the face is on the edge of the member there. -/
theorem edgeFace_eq_of_chart_eq (hD : D.IsPrime) (hφ : D.IsFaceChart φ F) (hF : F ∈ Φ)
    (p : D.Member Φ) (ht : |t| ≤ 1) {x : Σ i, Fin (D.sides i)} (hx : x ∈ p.1.2) {r : ℝ}
    (hr : |r| ≤ 1) {u : Circle} (h : φ u = D.side x.1 p.1.1.2 (D.cellPoint p.1.2 x t r)) :
    D.edgeFace x.1 p.1.1.2 x.2 = F := by
  obtain ⟨y, -, -, rfl, -⟩ := exists_memberEdge hD p hF
  exact edgeFace_eq_of_mem (side_cellPoint_mem hD p.2.1.1 hx _ ht hr) (h ▸ hφ.mem u)

/-- The points of the interval of a member in the face are on the rim. -/
theorem exists_chart_eq (hD : D.IsPrime) (hφ : D.IsFaceChart φ F) (p : D.Member Φ) (ht : |t| ≤ 1)
    {x : Σ i, Fin (D.sides i)} (hx : x ∈ p.1.2) (hxF : D.edgeFace x.1 p.1.1.2 x.2 = F) {r : ℝ}
    (hr : |r| ≤ 1) : ∃ u : Circle, φ u = D.side x.1 p.1.1.2 (D.cellPoint p.1.2 x t r) :=
  hφ.exists_circle _ _ _ (hxF ▸ side_cellPoint_mem hD p.2.1.1 hx _ ht hr)

/-- **The interval of a member is an arc of the rim with the ends of the interval as its
ends.** -/
theorem exists_memberPath (hX : IsPared P) (hD : D.IsPrime) (hφ : D.IsFaceChart φ F) (hF : F ∈ Φ)
    (p : D.Member Φ) (ht : |t| ≤ 1) :
    ∃ γ : C(I, Circle), Function.Injective γ ∧ D.memberArc φ p t = range γ ∧
      ∀ u, D.IsMemberEnd φ p t u ↔ u = γ 0 ∨ u = γ 1 := by
  obtain ⟨x, hx, -, hxF, huniq⟩ := exists_memberEdge hD p hF
  have hr : ∀ s : I, |2 * (s : ℝ) - 1| ≤ 1 := fun s =>
    abs_le.2 ⟨by linarith [s.2.1], by linarith [s.2.2]⟩
  choose γ hγ using fun s => exists_chart_eq hD hφ p ht hx hxF (hr s)
  have hemb : IsEmbedding fun u : Circle => φ u := by
    have hc : Continuous fun u : Circle => φ u := hφ.continuousOn.comp_continuous
      continuous_subtype_val fun u => mem_closedBall_zero_iff.2 (Circle.norm_coe u).le
    have := hX.t2Space
    exact (hc.isClosedEmbedding fun u v => hφ.eq_of_eq).isEmbedding
  have hcont : Continuous γ := by
    refine hemb.isInducing.continuous_iff.2 ?_
    rw [show (fun u : Circle => φ u) ∘ γ =
      fun s : I => D.side x.1 p.1.1.2 (D.cellPoint p.1.2 x t (2 * (s : ℝ) - 1)) from funext hγ]
    refine (continuous_side _ _).comp (Continuous.subtype_mk ?_ _)
    simp only [rimAt]
    fun_prop
  have hpick : ∀ u : Circle, ∀ y ∈ p.1.2, ∀ r, |r| ≤ 1 →
      φ u = D.side y.1 p.1.1.2 (D.cellPoint p.1.2 y t r) → ∀ s : I, (s : ℝ) = (r + 1) / 2 →
      u = γ s := by
    intro u y hy r hr' h s hs
    obtain rfl := huniq y hy (edgeFace_eq_of_chart_eq hD hφ hF p ht hy hr' h)
    refine hφ.eq_of_eq (h.trans ((congrArg (fun r => D.side y.1 p.1.1.2 (D.cellPoint p.1.2 y t r))
      ?_).trans (hγ s).symm))
    rw [hs]
    ring
  refine ⟨⟨γ, hcont⟩, fun s s' h => ?_, ?_, fun u => ⟨?_, ?_⟩⟩
  · have := (cellPoint_inj hD p.2.1.1 hx hx ht (hr s) (hr s')
      (side_inj ((hγ s).symm.trans ((congrArg (fun u : Circle => φ u) h).trans (hγ s')))).2).2
    exact Subtype.ext (by linarith)
  · ext u
    refine ⟨?_, ?_⟩
    · rintro ⟨y, hy, r, hr', h⟩
      obtain ⟨hr₁, hr₂⟩ := abs_le.1 hr'
      exact ⟨⟨(r + 1) / 2, by constructor <;> linarith⟩, (hpick u y hy r hr' h _ rfl).symm⟩
    · rintro ⟨s, rfl⟩
      exact ⟨x, hx, _, hr s, hγ s⟩
  · rintro ⟨y, hy, r, rfl | rfl, h⟩
    · exact Or.inr (hpick u y hy 1 (by simp) h 1 (by norm_num))
    · exact Or.inl (hpick u y hy (-1) (by simp) h 0 (by norm_num))
  · rintro (rfl | rfl)
    · exact ⟨x, hx, -1, Or.inr rfl, by simpa using hγ 0⟩
    · exact ⟨x, hx, 1, Or.inl rfl, by norm_num [hγ 1]⟩

/-- A member end is on the interval of its member. -/
theorem IsMemberEnd.mem {p : D.Member Φ} {u : Circle} (h : D.IsMemberEnd φ p t u) :
    u ∈ D.memberArc φ p t := by
  obtain ⟨x, hx, r, hr, h⟩ := h
  exact ⟨x, hx, r, by rcases hr with rfl | rfl <;> simp, h⟩

/-- **The intervals of two members are disjoint.** -/
theorem disjoint_memberArc (hD : D.IsPrime) {p p' : D.Member Φ} (hne : p ≠ p') {t' : ℝ} :
    Disjoint (D.memberArc φ p t) (D.memberArc φ p' t') := by
  refine disjoint_left.2 fun u hu hu' => hne ?_
  obtain ⟨⟨w, V⟩, hV, hΦ⟩ := p
  obtain ⟨⟨w', V'⟩, hV', hΦ'⟩ := p'
  obtain ⟨x, hx, r, -, h⟩ := hu
  obtain ⟨x', hx', r', -, h'⟩ := hu'
  obtain ⟨he, -⟩ := side_inj (h.symm.trans h')
  obtain rfl : w = w' := by
    rw [hV.2 x hx, hV'.2 x' hx'] at he
    exact he
  obtain rfl := eq_of_cellFaces_eq hD hV hV' (hΦ.trans hΦ'.symm)
  rfl

/-- An end of the chord of a gap is an end of the interval of its member. -/
theorem IsGapEnd.isMemberEnd (hD : D.IsPrime) {u : Circle} (h : D.IsGapEnd φ Φ t u) :
    ∃ p : D.Member Φ, D.IsMemberEnd φ p t u := by
  obtain ⟨q, e, rfl, h⟩ := h
  refine ⟨⟨(q.1.1, q.1.2.1), q.2.1, rfl⟩, ?_⟩
  cases e
  · refine ⟨q.1.2.2, q.2.2.1, 1, Or.inl rfl, ?_⟩
    simpa [gapSide, endPoint, gapPoint_zero, q.2.1.2 _ q.2.2.1] using h
  · refine ⟨_, (cellNext_spec hD q.2.1.1 q.1.2.2).1, -1, Or.inr rfl, ?_⟩
    simpa [gapSide, endPoint, gapPoint_one hD, q.2.1.2 _ (cellNext_spec hD q.2.1.1 _).1] using h

end SkeinStructure.Guts.DiscSystem

end
