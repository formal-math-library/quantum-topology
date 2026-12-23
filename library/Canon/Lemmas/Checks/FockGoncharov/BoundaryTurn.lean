import Canon.Lemmas.Checks.FockGoncharov.BoundaryRotation
import Canon.Lemmas.FockGoncharov.MovedSystem
import Canon.Lemmas.Surface.CornerCycle

/-!
# Surfaces turn near their boundary

On a compact surface with an ideal triangulation there is a motion that takes each special point
along a boundary interval to the next one and fixes the punctures.  So the rotation image of a
framed local system is, up to isomorphism, its image under a homeomorphism of the surface.

## Main statements

* `Checks.BoundaryRotation.exists_isotopy_extending`: isotopies of the boundary extend.
* `Checks.BoundaryRotation.exists_boundaryTurn`: the boundary turns along its intervals.
* `Checks.BoundaryRotation.exists_isRotation`: the surface turns near its boundary.
* `Checks.BoundaryRotation.exists_homeomorph`: its effect on all framed local systems.
-/

open Checks.BoundaryPush FockGoncharov GarsideBaxter.DonaldsonThomas Set Surface TopManifold
  Topology
open scoped unitInterval

noncomputable section

namespace Checks.BoundaryRotation

universe u v

/-- **An isotopy of the boundary extends** to the manifold, off a given set of interior points. -/
theorem exists_isotopy_extending {n : ℕ} [NeZero n] {X : Type*} [TopologicalSpace X]
    [CompactSpace X] (hX : IsTopologicalManifold n X) (R : C(boundary n X × I, boundary n X))
    (h0 : ∀ y, R (y, 0) = y) (hR : ∀ t, Function.Bijective fun y => R (y, t)) {Q : Set X}
    (hQ : IsClosed Q) (hQb : Disjoint Q (boundary n X)) :
    ∃ H : C(X × I, X), (∀ x, H (x, 0) = x) ∧ (∀ t, Function.Bijective fun x => H (x, t)) ∧
      (∀ (y : boundary n X) t, H (y, t) = R (y, t)) ∧ ∀ x ∈ Q, ∀ t, H (x, t) = x := by
  classical
  have : T2Space X := hX.t2Space
  have hY : IsClosed (boundary n X) :=
    isClosed_boundary_of_forall_exists_chart fun x => hX.exists_halfSpace_chart x
  obtain ⟨e, he, heQ⟩ := exists_homeomorph_underGraph_fixing hX (f := fun _ => -1) continuous_const
    (fun _ => by norm_num) hQ fun y hy => (disjoint_left.1 hQb hy.1 hy.2).elim
  -- the segments over the boundary turn with a speed that is their depth
  let N := underGraph (boundary n X) fun _ => (-1 : ℝ)
  let τ : ℝ × I → I := fun p => projIcc 0 1 zero_le_one (-p.1 * p.2)
  have hτ : Continuous τ := continuous_projIcc.comp (by fun_prop)
  have hτ0 : ∀ s, τ (0, s) = 0 := fun s => by simp [τ]
  let S : N × I → N := fun z => if h : z.1.1.1 ∈ boundary n X then
      ⟨(R (⟨z.1.1.1, h⟩, τ (z.1.1.2, z.2)), z.1.1.2), z.1.2.imp_right fun h' =>
        ⟨Subtype.prop _, h'.2⟩⟩ else z.1
  have hSY : ∀ (z : N) s (h : z.1.1 ∈ boundary n X), (S (z, s)).1 =
      ((R (⟨z.1.1, h⟩, τ (z.1.2, s)) : X), z.1.2) := fun z s h => congrArg Subtype.val (dif_pos h)
  have hS0 : ∀ (z : N) s, z.1.2 = 0 → S (z, s) = z := fun z s hz => by
    by_cases h : z.1.1 ∈ boundary n X
    · refine Subtype.ext ((hSY z s h).trans (Prod.ext ?_ rfl))
      rw [hz, hτ0, h0]
    · exact dif_neg h
  have hSc : Continuous S := by
    have hcov : ({z : N × I | z.1.1.2 = 0} ∪ {z : N × I | z.1.1.1 ∈ boundary n X}) = univ :=
      eq_univ_of_forall fun z => z.1.2.imp id fun h => h.1
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed (continuous_fst.continuousOn.congr fun z hz => hS0 _ _ hz)
      ?_ (isClosed_eq (by fun_prop) continuous_const) (hY.preimage (by fun_prop))
    refine continuousOn_iff_continuous_domRestrict.2 (continuous_induced_rng.2 ?_)
    have hc : Continuous fun z : {z : N × I | z.1.1.1 ∈ boundary n X} =>
        ((R (⟨z.1.1.1.1, z.2⟩, τ (z.1.1.1.2, z.1.2)) : X), z.1.1.1.2) := by fun_prop
    exact hc.congr fun z => (hSY _ _ z.2).symm
  have hSb : ∀ s, Function.Bijective fun z => S (z, s) := fun s => by
    have hh : ∀ z, (S (z, s)).1.2 = z.1.2 := fun z => by
      by_cases h : z.1.1 ∈ boundary n X
      · rw [hSY z s h]
      · rw [hS0 z s (z.2.resolve_right fun h' => h h'.1)]
    refine ⟨fun z z' hz => ?_, fun w => ?_⟩
    · have h2 : z.1.2 = z'.1.2 := by rw [← hh z, ← hh z']; exact congrArg (fun w : N => w.1.2) hz
      by_cases hz0 : z.1.2 = 0
      · exact (hS0 z s hz0).symm.trans (hz.trans (hS0 z' s (h2 ▸ hz0)))
      · have h := (z.2.resolve_left hz0).1
        have h' := (z'.2.resolve_left (h2 ▸ hz0)).1
        have h1 := congrArg (fun w : N => w.1.1) hz
        simp only [hSY z s h, hSY z' s h', ← h2] at h1
        exact Subtype.ext (Prod.ext (congrArg Subtype.val ((hR _).1 (Subtype.ext h1))) h2)
    · by_cases hw0 : w.1.2 = 0
      · exact ⟨w, hS0 w s hw0⟩
      · have h := w.2.resolve_left hw0
        obtain ⟨y, hy⟩ := (hR (τ (w.1.2, s))).2 ⟨w.1.1, h.1⟩
        refine ⟨⟨(y, w.1.2), .inr ⟨y.2, h.2⟩⟩, Subtype.ext ((hSY _ s y.2).trans (Prod.ext ?_ rfl))⟩
        exact congrArg Subtype.val hy
  refine ⟨⟨fun p => e (S (e.symm p.1, p.2)), by fun_prop⟩, fun x => ?_, fun t =>
    e.bijective.comp ((hSb t).comp e.symm.bijective), fun y t => ?_, fun x hx t => ?_⟩
  · have hz : ∀ z, S (z, 0) = z := fun z => by
      by_cases h : z.1.1 ∈ boundary n X
      · refine Subtype.ext ((hSY z 0 h).trans (Prod.ext ?_ rfl))
        rw [show τ (z.1.2, 0) = 0 by simp [τ], h0]
      · exact hS0 z 0 (z.2.resolve_right fun h' => h h'.1)
    exact (congrArg e (hz _)).trans (e.apply_symm_apply x)
  · have hlow : ∀ y : boundary n X, ((y : X), (-1 : ℝ)) ∈ N := fun y =>
      .inr ⟨y.2, le_rfl, by norm_num⟩
    have hy : ∀ y : boundary n X, e ⟨(y, -1), hlow y⟩ = y := fun y => he ⟨(y, -1), hlow y⟩ y.2 rfl
    have ht : τ (-1, t) = t := by simp [τ]
    show e (S (e.symm y, t)) = _
    rw [show e.symm (y : X) = ⟨(y, -1), hlow y⟩ from e.symm_apply_eq.2 (hy y).symm, ← hy (R (y, t))]
    refine congrArg e (Subtype.ext ((hSY _ t y.2).trans ?_))
    rw [ht]
  · show e (S (e.symm x, t)) = x
    rw [e.symm_apply_eq.2 (heQ x hx).symm, hS0 _ t rfl, heQ x hx]

/-- Chains in which every member has one successor have one end. -/
theorem eq_of_eqvGen {α : Type*} {r s : α → α → Prop} (hr : ∀ {a b b'}, r a b → r a b' → b = b')
    (hs : ∀ a b, s a b → r a b ∨ r b a) {a b : α} (h : Relation.EqvGen s a b) (ha : ∀ c, ¬ r a c)
    (hb : ∀ c, ¬ r b c) : a = b := by
  have he : Equivalence (Relation.Join (Relation.ReflTransGen r)) :=
    Relation.equivalence_join_reflTransGen fun a b c hb hc =>
      ⟨b, .refl, (hr hb hc) ▸ .refl⟩
  obtain ⟨c, hac, hbc⟩ : Relation.Join (Relation.ReflTransGen r) a b :=
    he.eqvGen_iff.1 (h.mono fun x y hxy => (hs x y hxy).elim (fun h => ⟨y, .single h, .refl⟩)
      fun h => ⟨x, .refl, .single h⟩)
  rw [← (Relation.reflTransGen_iff_eq ha).1 hac, (Relation.reflTransGen_iff_eq hb).1 hbc]

variable {M : Type u} [TopologicalSpace M] {P : Finset M} {F E : Type*} [CompactSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] {T : IdealTriangulation ↥((P : Set M)ᶜ) F E}

/-- Boundary intervals with the same start are equal. -/
theorem eq_of_start {q q' : F × Fin 3} (hq : T.IsBoundaryEdge (T.side q.1 q.2))
    (hq' : T.IsBoundaryEdge (T.side q'.1 q'.2)) (h : cornerPoint T q = cornerPoint T q') :
    q = q' := by
  have hv := vertex_eq_of_cornerTendsto (tendsto_cornerPoint T q.1 q.2)
    (h ▸ tendsto_cornerPoint T q'.1 q'.2)
  exact eq_of_eqvGen (r := CornerGlued T.side) T.cornerGlued_left_unique (fun _ _ => .inl)
    (Quot.eqvGen_exact hv) (fun c hc => hc.1 (hq.unique rfl hc.2.symm))
    fun c hc => hc.1 (hq'.unique rfl hc.2.symm)

/-- Boundary intervals with the same end are equal. -/
theorem eq_of_end {q q' : F × Fin 3} (hq : T.IsBoundaryEdge (T.side q.1 q.2))
    (hq' : T.IsBoundaryEdge (T.side q'.1 q'.2))
    (h : cornerPoint T (q.1, q.2 + 1) = cornerPoint T (q'.1, q'.2 + 1)) : q = q' := by
  have h' := tendsto_cornerPoint T q'.1 (q'.2 + 1)
  rw [← h] at h'
  have hv := vertex_eq_of_cornerTendsto (tendsto_cornerPoint T q.1 (q.2 + 1)) h'
  have e : ∀ k : Fin 3, k + 1 + 2 = k := by decide
  have := eq_of_eqvGen (r := fun a b => CornerGlued T.side b a) T.cornerGlued_right_unique
    (fun _ _ => .inr) (Quot.eqvGen_exact hv)
    (fun c hc => hc.1 (hq.unique (by simpa only [e] using hc.2) (by simp only [e])))
    fun c hc => hc.1 (hq'.unique (by simpa only [e] using hc.2) (by simp only [e]))
  exact Prod.ext (Prod.mk.inj this).1 (add_right_cancel (Prod.mk.inj this).2)

omit [CompactSpace M] in
/-- The points of a face on the boundary are those of its boundary intervals. -/
theorem faceMap_mem_boundary_iff {f : F} {x : idealTriangle} :
    (T.faceMap f x : M) ∈ boundary 2 M ↔
      ∃ k, (x : Fin 3 → ℝ) (k + 2) = 0 ∧ T.IsBoundaryEdge (T.side f k) := by
  have : Fact (SideLeTwo T.side) := ⟨T.sideLeTwo⟩
  rw [boundary_eq_modelBoundary]
  refine (IdealRealization.apply_mem_boundary_iff (isOpenEmbedding_toHomeomorph T) _).trans
    ((IdealRealization.mk_mem_boundary_iff f x).trans (exists_congr fun k => and_congr_right'
      ⟨fun h => ⟨(f, k), rfl, h⟩, fun h q hq => h.unique hq rfl⟩))

variable (T) in
/-- The boundary intervals. -/
abbrev Interval := {q : F × Fin 3 // T.IsBoundaryEdge (T.side q.1 q.2)}

/-- The point of a boundary interval with its ends at a parameter. -/
abbrev point (q : Interval T) (x : ℝ) : M := closedSide T q.1.1 q.1.2 x

/-- A boundary interval lies, with its ends, on the boundary of the surface. -/
theorem point_mem_boundary (q : Interval T) (x : ℝ) : point q x ∈ boundary 2 M := by
  rcases le_or_gt x 0 with h0 | h0
  · rw [point, closedSide_of_nonpos T _ _ h0]
    exact (cornerPoint_mem_boundary q.2).1
  rcases le_or_gt 1 x with h1 | h1
  · rw [point, closedSide_of_one_le T _ _ h1]
    exact (cornerPoint_mem_boundary q.2).2
  · rw [point, closedSide_of_mem T _ _ ⟨h0, h1⟩]
    exact faceMap_mem_boundary_iff.2 ⟨q.1.2, sideAt_add_two _ _, q.2⟩

/-- Every boundary point lies on a boundary interval, its end left out. -/
theorem exists_point_eq {y : M} (hy : y ∈ boundary 2 M) :
    ∃ (q : Interval T) (x : ℝ), x ∈ Ico (0 : ℝ) 1 ∧ point q x = y := by
  by_cases hP : y ∈ P
  · obtain ⟨f, k, hb, h⟩ := exists_boundaryEdge_start (T := T) (p := ⟨y, hP⟩) hy
    exact ⟨⟨(f, k), hb⟩, 0, by simp, by rw [point, closedSide_of_nonpos T _ _ le_rfl, h]⟩
  · obtain ⟨f, x, h⟩ := T.exists_faceMap_eq ⟨y, hP⟩
    obtain rfl : (T.faceMap f x : M) = y := congrArg Subtype.val h
    obtain ⟨k, hk, hb⟩ := faceMap_mem_boundary_iff.1 hy
    have hlt := idealTriangle_lt_one x.2
    have h0 : 0 < (x : Fin 3 → ℝ) (k + 1) := by linarith [idealTriangle_sum x.2 k, hlt k]
    refine ⟨⟨(f, k), hb⟩, (x : Fin 3 → ℝ) (k + 1), ⟨h0.le, hlt _⟩, ?_⟩
    rw [point, closedSide_of_mem T _ _ ⟨h0, hlt _⟩]
    congr 2
    exact Subtype.ext (eq_sideAt x.2 hk).symm

/-- It does so for one interval and one parameter only. -/
theorem point_injective {q q' : Interval T} {x x' : ℝ} (hx : x ∈ Ico (0 : ℝ) 1)
    (hx' : x' ∈ Ico (0 : ℝ) 1) (h : point q x = point q' x') : q = q' ∧ x = x' := by
  have hP : ∀ {q : Interval T} {x}, x ∈ Ico (0 : ℝ) 1 → (point q x ∈ P ↔ x = 0) := by
    intro q x hx
    rcases hx.1.eq_or_lt with rfl | h0
    · rw [point, closedSide_of_nonpos T _ _ le_rfl]
      exact iff_of_true (Subtype.prop _) rfl
    · rw [point, closedSide_of_mem T _ _ ⟨h0, hx.2⟩]
      exact iff_of_false (fun h => (T.faceMap _ _).2 h) h0.ne'
  rcases hx.1.eq_or_lt with rfl | h0
  · obtain rfl : x' = 0 := (hP hx').1 (h ▸ (hP hx).2 rfl)
    rw [point, point, closedSide_of_nonpos T _ _ le_rfl, closedSide_of_nonpos T _ _ le_rfl] at h
    exact ⟨Subtype.ext (eq_of_start q.2 q'.2 (Subtype.ext h)), rfl⟩
  · have h0' : 0 < x' := hx'.1.lt_of_ne fun e => h0.ne' ((hP hx).1 (h ▸ (hP hx').2 e.symm))
    rw [point, point, closedSide_of_mem T _ _ ⟨h0, hx.2⟩, closedSide_of_mem T _ _ ⟨h0', hx'.2⟩] at h
    rcases T.faceMap_eq_faceMap_iff.1 (Subtype.ext h) with ⟨hf, he⟩ | hg
    · have he : sideAt q.1.2 x = sideAt q'.1.2 x' := congrArg Subtype.val he
      have hk : q.1.2 = q'.1.2 := side_unique (sideAt_mem _ h0 hx.2) (sideAt_add_two _ _)
        ((congrFun he _).trans (sideAt_add_two _ _))
      have hx := congrFun he (q.1.2 + 1)
      rw [hk, sideAt_add_one, ← hk, sideAt_add_one] at hx
      exact ⟨Subtype.ext (Prod.ext hf hk), hx⟩
    · obtain ⟨k, l, hne, hs, hk, -⟩ := hg
      obtain rfl : k = q.1.2 := side_unique (sideAt_mem _ h0 hx.2) hk (sideAt_add_two _ _)
      exact absurd (q.2.unique rfl hs.symm) hne

/-- Each boundary interval follows another one. -/
theorem exists_perm : ∃ τ : Equiv.Perm (Interval T), ∀ q, point (τ q) 1 = point q 0 := by
  have := T.finite_faces
  let S := {p : P // (p : M) ∈ boundary 2 M}
  let s : Interval T → S := fun q => ⟨cornerPoint T q.1, (cornerPoint_mem_boundary q.2).1⟩
  let e : Interval T → S := fun q => ⟨cornerPoint T (q.1.1, q.1.2 + 1),
    (cornerPoint_mem_boundary q.2).2⟩
  have hs : Function.Bijective s := ⟨fun q q' h => Subtype.ext <|
    eq_of_start q.2 q'.2 (congrArg Subtype.val h), fun p => by
      obtain ⟨f, k, hb, h⟩ := exists_boundaryEdge_start (T := T) p.2
      exact ⟨⟨(f, k), hb⟩, Subtype.ext h⟩⟩
  have he : Function.Injective e := fun q q' h => Subtype.ext <|
    eq_of_end q.2 q'.2 (congrArg Subtype.val h)
  let ρ : Equiv.Perm (Interval T) := Equiv.ofBijective ((Equiv.ofBijective s hs).symm ∘ e)
    (Finite.injective_iff_bijective.1 ((Equiv.injective _).comp he))
  have hρ : ∀ q, s (ρ q) = e q := fun q => (Equiv.ofBijective s hs).apply_symm_apply (e q)
  refine ⟨ρ.symm, fun q => ?_⟩
  have h := hρ (ρ.symm q)
  rw [Equiv.apply_symm_apply] at h
  rw [point, closedSide_of_one_le T _ _ le_rfl, point, closedSide_of_nonpos T _ _ le_rfl]
  exact congrArg (fun p : S => (p.1 : M)) h.symm

/-- **The boundary turns** along its intervals: each end moves along its interval to the start. -/
theorem exists_boundaryTurn : ∃ R : C(boundary 2 M × I, boundary 2 M), (∀ y, R (y, 0) = y) ∧
    (∀ t, Function.Bijective fun y => R (y, t)) ∧
      ∀ (q : Interval T) (t : I), R (⟨point q 1, point_mem_boundary q 1⟩, t) =
        ⟨point q (1 - t), point_mem_boundary q _⟩ := by
  classical
  obtain ⟨τ, hτ⟩ := exists_perm (T := T)
  have := T.finite_faces
  let _ : TopologicalSpace (Interval T) := ⊥
  have : DiscreteTopology (Interval T) := ⟨rfl⟩
  -- the motion of the starts and of the inner points of the intervals
  let Γ : Interval T → ℝ → boundary 2 M := fun q x =>
    if 0 ≤ x then ⟨point q x, point_mem_boundary q x⟩
    else ⟨point (τ q) (x + 1), point_mem_boundary _ _⟩
  have hΓ : ∀ q, Continuous (Γ q) := fun q => by
    refine Continuous.if_le ?_ ?_ continuous_const continuous_id fun x hx => ?_
    · exact (continuous_closedSide T _ _).subtype_mk _
    · exact ((continuous_closedSide T _ _).comp (by fun_prop)).subtype_mk _
    · refine Subtype.ext ?_
      show point q x = point (τ q) (x + 1)
      obtain rfl : (0 : ℝ) = x := hx
      rw [zero_add, hτ]
  choose q x hx hqx using fun y : boundary 2 M => exists_point_eq (T := T) y.2
  let R : boundary 2 M × I → boundary 2 M := fun p => Γ (q p.1) (x p.1 - p.2)
  have hpos : ∀ {q x}, 0 ≤ x → (Γ q x : M) = point q x := fun h => congrArg Subtype.val (if_pos h)
  have hneg : ∀ {q x}, x < 0 → (Γ q x : M) = point (τ q) (x + 1) := fun h =>
    congrArg Subtype.val (if_neg h.not_ge)
  have hR : ∀ q' (x' : I) t, R (⟨point q' x', point_mem_boundary _ _⟩, t) = Γ q' (x' - t) := by
    intro q' x' t
    set y : boundary 2 M := ⟨point q' x', point_mem_boundary _ _⟩
    rcases x'.2.2.lt_or_eq with h1 | h1
    · obtain ⟨h, h'⟩ := point_injective (hx y) ⟨x'.2.1, h1⟩ (hqx y)
      show Γ (q y) (x y - t) = _
      rw [h, h']
    · have hy : point (q y) (x y) = point (τ.symm q') 0 := by
        rw [hqx, ← hτ, τ.apply_symm_apply, ← h1]
      obtain ⟨h, h'⟩ := point_injective (hx y) (by simp) hy
      refine Subtype.ext ?_
      show (Γ (q y) (x y - t) : M) = _
      rw [h, h', hpos (by linarith [t.2.2] : (0 : ℝ) ≤ x' - t), h1]
      rcases t.2.1.eq_or_lt with h0 | h0
      · rw [← h0, hpos (by norm_num), sub_zero, sub_zero, ← hτ, τ.apply_symm_apply]
      · rw [hneg (by linarith), τ.apply_symm_apply]
        congr 1
        ring
  have hc : Continuous R := by
    let p : Interval T × (I × I) → boundary 2 M × I := fun z =>
      (⟨point z.1 z.2.1, point_mem_boundary _ _⟩, z.2.2)
    have hp : Continuous p := continuous_prod_of_discrete_left.2 fun q => by
      have h : Continuous fun z : I × I => point q (z.1 : ℝ) :=
        (continuous_closedSide T _ _).comp (continuous_subtype_val.comp continuous_fst)
      exact (h.subtype_mk fun z => point_mem_boundary q z.1).prodMk continuous_snd
    have hs : Function.Surjective p := fun z =>
      ⟨(q z.1, ⟨x z.1, (hx _).1, (hx _).2.le⟩, z.2), Prod.ext (Subtype.ext (hqx _)) rfl⟩
    refine (hp.isClosedMap.isQuotientMap hp hs).continuous_iff.2
      (continuous_prod_of_discrete_left.2 fun q => ?_)
    have hm : Continuous fun z : I × I => (z.1 : ℝ) - z.2 := by fun_prop
    have h : (fun z : I × I => (R ∘ p) (q, z)) = fun z => Γ q (z.1 - z.2) :=
      funext fun z => hR q z.1 z.2
    exact h ▸ (hΓ q).comp hm
  refine ⟨⟨R, hc⟩, fun y => Subtype.ext ?_, fun t => ⟨fun y y' h => Subtype.ext ?_, fun z => ?_⟩,
    fun q t => ?_⟩
  · show (Γ (q y) (x y - (0 : ℝ)) : M) = y
    rw [sub_zero, hpos (hx y).1, hqx]
  · have h : (Γ (q y) (x y - t) : M) = Γ (q y') (x y' - t) := congrArg Subtype.val h
    rw [← hqx y, ← hqx y']
    have ht := t.2
    have h1 := hx y
    have h2 := hx y'
    rcases le_or_gt (t : ℝ) (x y) with h3 | h3 <;> rcases le_or_gt (t : ℝ) (x y') with h4 | h4
    · rw [hpos (sub_nonneg.2 h3), hpos (sub_nonneg.2 h4)] at h
      obtain ⟨e, e'⟩ := point_injective ⟨sub_nonneg.2 h3, by linarith [ht.1, h1.2]⟩
        ⟨sub_nonneg.2 h4, by linarith [ht.1, h2.2]⟩ h
      rw [e, sub_left_injective e']
    · rw [hpos (sub_nonneg.2 h3), hneg (sub_neg.2 h4)] at h
      obtain ⟨-, e'⟩ := point_injective ⟨sub_nonneg.2 h3, by linarith [ht.1, h1.2]⟩
        ⟨by linarith [ht.2, h2.1], by linarith⟩ h
      linarith [h1.2, h2.1]
    · rw [hneg (sub_neg.2 h3), hpos (sub_nonneg.2 h4)] at h
      obtain ⟨-, e'⟩ := point_injective ⟨by linarith [ht.2, h1.1], by linarith⟩
        ⟨sub_nonneg.2 h4, by linarith [ht.1, h2.2]⟩ h
      linarith [h1.1, h2.2]
    · rw [hneg (sub_neg.2 h3), hneg (sub_neg.2 h4)] at h
      obtain ⟨e, e'⟩ := point_injective ⟨by linarith [ht.2, h1.1], by linarith⟩
        ⟨by linarith [ht.2, h2.1], by linarith⟩ h
      rw [τ.injective e, show x y = x y' by linarith]
  · have ht := t.2
    have h1 := hx z
    rcases le_or_gt (x z + t) 1 with h2 | h2
    · refine ⟨_, (hR (q z) ⟨x z + t, add_nonneg h1.1 ht.1, h2⟩ t).trans (Subtype.ext ?_)⟩
      rw [add_sub_cancel_right, hpos h1.1, hqx]
    · refine ⟨_, (hR (τ.symm (q z)) ⟨x z + t - 1, by linarith, by linarith [h1.2, ht.2]⟩ t).trans
        (Subtype.ext ?_)⟩
      rw [hneg (by linarith [h1.2]), τ.apply_symm_apply, ← hqx z]
      congr 1
      ring
  · refine (hR q 1 t).trans (Subtype.ext ?_)
    exact hpos (sub_nonneg.2 t.2.2)

variable (T)

/-- **A surface turns near its boundary**: there is an isotopy that moves each special point to the
next one. -/
theorem exists_isRotation : ∃ H : C(M × I, M), IsRotation T H := by
  have hM : IsTopologicalManifold 2 M := isTopologicalManifold_of_compactSpace fun x =>
    ⟨chartAt (EuclideanHalfSpace 2) x, mem_chart_source _ x⟩
  obtain ⟨R, hR0, hRb, hR⟩ := exists_boundaryTurn (T := T)
  obtain ⟨H, hH0, hHb, hH, hHQ⟩ := exists_isotopy_extending hM R hR0 hRb
    (P.finite_toSet.subset fun _ h => h.1 : (punctures P).Finite).isClosed
    (disjoint_left.2 fun _ h => h.2)
  refine ⟨H, hH0, hHb, hHQ, fun f k hb => ⟨⟨fun t => 1 - t, by fun_prop⟩, by simp, by simp,
    fun t => ?_⟩⟩
  have h := hH ⟨point (T := T) ⟨(f, k), hb⟩ 1, point_mem_boundary _ 1⟩ t
  rw [hR] at h
  rwa [← closedSide_of_one_le T f k le_rfl]

/-- **The rotation is the effect of a homeomorphism**: one motion of the surface carries every
framed local system to exactly those that are isomorphic to its rotation images. -/
theorem exists_homeomorph : ∃ (H : C(M × I, M)) (h : M ≃ₜ M) (hP : ∀ x, h x ∈ P ↔ x ∈ P),
    IsRotation T H ∧ (∀ x, H (x, 1) = h x) ∧ ∀ {K : Type v} [Field K] {m : ℕ}
      {L N : FramedLocalSystem K m P}, (L.pushforward h hP).IsIsomorphic N ↔
        ∃ L', IsRotationImage T L L' ∧ L'.IsIsomorphic N := by
  classical
  obtain ⟨H, hH⟩ := exists_isRotation T
  let h : M ≃ₜ M := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (hH.bijective 1)) (by fun_prop : Continuous fun x => H (x, 1))
  have hmem : ∀ x ∈ P, h x ∈ P := fun x hx => by
    by_cases hb : x ∈ boundary 2 M
    · obtain ⟨τ, hτ⟩ := exists_perm (T := T)
      obtain ⟨f, k, hb, hp⟩ := exists_boundaryEdge_start (T := T) (p := ⟨x, hx⟩) hb
      let q := τ ⟨(f, k), hb⟩
      have hq : (cornerPoint T (q.1.1, q.1.2 + 1) : M) = x := by
        rw [← closedSide_of_one_le T _ _ le_rfl]
        exact (hτ ⟨(f, k), hb⟩).trans ((closedSide_of_nonpos T f k le_rfl).trans
          (congrArg Subtype.val hp))
      obtain ⟨u, -, hu, hH⟩ := hH.exists_track q.1.1 q.1.2 q.2
      show H (x, 1) ∈ P
      rw [← hq, hH, hu, closedSide_of_nonpos T _ _ le_rfl]
      exact Subtype.prop _
    · rwa [show h x = x from hH.apply_puncture x ⟨hx, hb⟩ 1]
  have himage : P.image h = P := Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.2 hmem) (Finset.card_image_of_injective P h.injective).ge
  refine ⟨H, h, fun x => ⟨fun hx => ?_, hmem x⟩, hH, fun _ => rfl, fun {K _ m L N} =>
    ⟨fun hN => ?_, fun ⟨L', hL, hN⟩ => (isIsomorphic_pushforward hH (fun _ => rfl) _ hL).trans hN⟩⟩
  · obtain ⟨p, hp, hpx⟩ := Finset.mem_image.1 (himage.ge hx)
    rwa [← h.injective hpx]
  · obtain ⟨L', hL⟩ := exists_isRotationImage T L
    exact ⟨L', hL, (isIsomorphic_pushforward hH (fun _ => rfl) _ hL).symm.trans hN⟩

end Checks.BoundaryRotation
