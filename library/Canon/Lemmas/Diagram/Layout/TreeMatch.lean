/-
Making two layouts of one frame agree near the nodes and along the forest.
-/
import Canon.Lemmas.Analysis.ArcPush
import Canon.Lemmas.Diagram.Layout.GermMatch

/-!
# Matching the forests

Two projections of a frame whose forest is one differ near the prohibited parameters by the end of
an isotopy of the plane: the nodes and their germs are matched one at a time; then, arc by arc in
the order of the forest, the arc is shrunk into what agrees at its root end and the second branch at
its leaf is turned onto its aim.  So a layout is joined to one that agrees with any other layout of
the frame at the prohibited parameters.

## Main results

* `Diagram.Layout.exists_nodeMatch`: the germs at the nodes.
* `Diagram.Layout.IsProjection.exists_isotopy_match`: the forests.
* `Diagram.Layout.exists_treeMatch`: the statement for layouts.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace Diagram.Layout

variable {k : ℕ} {F : Frame k} {η : ℝ} {p q : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)}

/-- Near the parameter the two families of curves agree. -/
def Agree (p q : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)) (x : CirclePoint k) : Prop :=
  p x.1 =ᶠ[𝓝 x.2] q x.1

/-- Agreement near a parameter depends only on the point of the circles. -/
theorem Agree.congr (hp : IsProjection F η p) (hq : IsProjection F η q) {x y : CirclePoint k}
    (h : SamePoint x y) (hy : Agree p q y) : Agree p q x := by
  obtain ⟨hc, n, hn⟩ := h
  have ht : Tendsto (fun s : ℝ => s - n * (2 * Real.pi)) (𝓝 x.2) (𝓝 y.2) :=
    (continuous_id.sub continuous_const).tendsto' _ _ (by simp; linarith)
  filter_upwards [ht.eventually hy] with s hs
  rw [hc, ← ((hp.periodic _).int_mul n).sub_eq, ← ((hq.periodic _).int_mul n).sub_eq]
  exact hs

/-- Curves that agree still agree after a map that fixes what they agree on. -/
theorem Agree.comp_fixed {x : CirclePoint k} (hp : Continuous (p x.1)) (h : Agree p q x)
    {T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT : ∀ᶠ v in 𝓝 (p x.1 x.2), T v = v) : Agree (fun i t => T (p i t)) q x :=
  ((hp.continuousAt.eventually hT).and h).mono fun _ hs => hs.1.trans hs.2

/-- The curves of a projection are continuous. -/
theorem IsProjection.continuous (h : IsProjection F η p) (i : Fin k) : Continuous (p i) :=
  (h.contDiff i).continuous

/-- A projection takes one value at each node. -/
theorem IsProjection.sameNode_apply_eq (h : IsProjection F η p) {x y : CirclePoint k}
    (hxy : F.SameNode x y) : p x.1 x.2 = p y.1 y.2 := by
  rcases hxy with hxy | ⟨c, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · exact hxy.apply_eq h.periodic
  · rw [h1.apply_eq h.periodic, h2.apply_eq h.periodic, h.meet c]
  · rw [h1.apply_eq h.periodic, h2.apply_eq h.periodic, h.meet c]

/-- Two projections of a frame turn alike at a crossing. -/
theorem IsProjection.pair_sign (hp : IsProjection F η p) (hq : IsProjection F η q)
    {x y : CirclePoint k} (h : F.IsPair x y) :
    0 < planeDet (deriv (p x.1) x.2) (deriv (p y.1) y.2) *
      planeDet (deriv (q x.1) x.2) (deriv (q y.1) y.2) := by
  have key : ∀ c, 0 < planeDet (deriv (p (F.over c).1) (F.over c).2)
      (deriv (p (F.under c).1) (F.under c).2) * planeDet (deriv (q (F.over c).1) (F.over c).2)
      (deriv (q (F.under c).1) (F.under c).2) := fun c => by
    obtain ⟨h1, h2⟩ := hp.sign c
    obtain ⟨h3, h4⟩ := hq.sign c
    rcases lt_or_gt_of_ne h1 with h5 | h5 <;> rcases lt_or_gt_of_ne h3 with h6 | h6
    · exact mul_pos_of_neg_of_neg h5 h6
    · exact absurd (h2.1 (h4.2 h6)) (not_lt.2 h5.le)
    · exact absurd (h4.1 (h2.2 h5)) (not_lt.2 h6.le)
    · exact mul_pos h5 h6
  have hd : ∀ {f : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)}, IsProjection F η f →
      ∀ {u v : CirclePoint k}, SamePoint u v → deriv (f u.1) u.2 = deriv (f v.1) v.2 :=
    fun hf _ _ huv => SamePoint.apply_eq (f := fun i => deriv _)
      (fun i => periodic_deriv (hf.periodic i)) huv
  obtain ⟨c, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h <;> rw [hd hp h1, hd hp h2, hd hq h1, hd hq h2]
  · exact key c
  · calc (0 : ℝ) < _ := key c
      _ = _ := by simp only [planeDet]; ring

/-- **Matching the nodes.**  The germs at all nodes are matched by an isotopy of the plane. -/
theorem exists_nodeMatch (hp : IsProjection F η p) (hq : IsProjection F η q) :
    ∃ (C : Set (EuclideanSpace ℝ (Fin 2)))
      (φ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      CompactFamily.IsIsotopy C φ ∧
        ∀ x, F.IsNode x → Agree (fun i t => φ 1 (p i t)) q x := by
  classical
  suffices h : ∀ s : Finset F.Arc, ∃ (C : Set (EuclideanSpace ℝ (Fin 2)))
      (φ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      CompactFamily.IsIsotopy C φ ∧ ∀ x, ∀ e ∈ s, F.SameNode x (F.endPoint e false) →
        Agree (fun i t => φ 1 (p i t)) q x by
    obtain ⟨C, φ, hφ, h⟩ := h Finset.univ
    exact ⟨C, φ, hφ, fun x ⟨e, he⟩ => h x e (Finset.mem_univ e) (Or.inl he)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, _, CompactFamily.isIsotopy_id, fun x e he => by simp at he⟩
  | insert e s _ ih =>
    obtain ⟨C, φ, hφ, hA⟩ := ih
    by_cases hold : ∃ e' ∈ s, F.SameNode (F.endPoint e false) (F.endPoint e' false)
    · obtain ⟨e', he', hee⟩ := hold
      refine ⟨C, φ, hφ, fun x f hf hx => ?_⟩
      rcases Finset.mem_insert.1 hf with rfl | hf
      · exact hA x e' he' (hx.trans hee)
      · exact hA x f hf hx
    push Not at hold
    set p₀ : Fin k → ℝ → EuclideanSpace ℝ (Fin 2) := fun i t => φ 1 (p i t)
    have hp₀ : IsProjection F η p₀ := hp.comp_isotopy hφ 1
    set X := F.endPoint e false with hX
    have hXn : F.IsNode X := Frame.isNode_endPoint_false e
    have hXη := hXn.prohibited hp.margin.1.le
    set D : Set (EuclideanSpace ℝ (Fin 2)) :=
      (fun e' => q (F.endPoint e' false).1 (F.endPoint e' false).2) '' (s : Set F.Arc) with hD
    have hDf : D.Finite := s.finite_toSet.image _
    have hDp : ∀ x, ∀ e' ∈ s, F.SameNode x (F.endPoint e' false) → p₀ x.1 x.2 ∈ D :=
      fun x e' he' hx =>
        ⟨e', he', (hq.sameNode_apply_eq hx).symm.trans (hA x e' he' hx).self_of_nhds.symm⟩
    have hout : ∀ {f : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)}, IsProjection F η f →
        (∀ e' ∈ s, f (F.endPoint e' false).1 (F.endPoint e' false).2 =
          q (F.endPoint e' false).1 (F.endPoint e' false).2) → f X.1 X.2 ∉ D := by
      rintro f hf hfe ⟨e', he', h⟩
      exact hold e' he' (hf.unique X _ hXη (h.symm.trans (hfe e' he').symm))
    obtain ⟨C₁, φ₁, hφ₁, hC₁, hmove⟩ := CompactFamily.exists_isIsotopy_carry
      (E := EuclideanSpace ℝ (Fin 2))
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) hDf
      (hout hp₀ fun e' he' => (hA _ e' he' (Frame.SameNode.refl _)).self_of_nhds)
      (hout hq fun _ _ => rfl)
    set p₁ : Fin k → ℝ → EuclideanSpace ℝ (Fin 2) := fun i t => φ₁ 1 (p₀ i t)
    have hp₁ : IsProjection F η p₁ := hp₀.comp_isotopy hφ₁ 1
    have hO : Dᶜ ∈ 𝓝 (p₁ X.1 X.2) := by
      show Dᶜ ∈ 𝓝 (φ₁ 1 (p₀ X.1 X.2))
      rw [hmove]
      exact hDf.isClosed.isOpen_compl.mem_nhds (hout hq fun _ _ => rfl)
    obtain ⟨C₂, φ₂, hφ₂, hC₂, hXA, hYA⟩ : ∃ (C₂ : Set (EuclideanSpace ℝ (Fin 2)))
        (φ₂ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
        CompactFamily.IsIsotopy C₂ φ₂ ∧ C₂ ⊆ Dᶜ ∧ Agree (fun i t => φ₂ 1 (p₁ i t)) q X ∧
          ∀ y, F.IsPair X y → Agree (fun i t => φ₂ 1 (p₁ i t)) q y := by
      by_cases hpair : ∃ y, F.IsPair X y
      · obtain ⟨y, hy⟩ := hpair
        obtain ⟨C₂, φ₂, hφ₂, hC₂, ha, hb⟩ := exists_crossMatch (hp₁.contDiff X.1)
          (hp₁.contDiff y.1) (hq.contDiff X.1) (hq.contDiff y.1)
          (hp₁.sameNode_apply_eq (Or.inr hy)) (hq.sameNode_apply_eq (Or.inr hy)) hmove
          (hp₁.pair_sign hq hy) hO
        exact ⟨C₂, φ₂, hφ₂, hC₂, ha, fun y' hy' =>
          Agree.congr (hp₁.comp_isotopy hφ₂ 1) hq (hy'.unique hy) hb⟩
      · obtain ⟨C₂, φ₂, hφ₂, hC₂, ha⟩ := exists_curveMatch (hp₁.contDiff X.1) (hq.contDiff X.1)
          hmove (hp₁.immersed X hXη) (hq.immersed X hXη) hO
        exact ⟨C₂, φ₂, hφ₂, hC₂, ha, fun y' hy' => absurd ⟨y', hy'⟩ hpair⟩
    refine ⟨_, _, hφ₂.comp (hφ₁.comp hφ), fun x f hf hx => ?_⟩
    rcases Finset.mem_insert.1 hf with rfl | hf
    · rcases hx with hx | hx
      · exact Agree.congr (hp₁.comp_isotopy hφ₂ 1) hq hx hXA
      · exact hYA x hx.symm
    · have hxD := hDp x f hf hx
      have h1 : ∀ᶠ v in 𝓝 (p₀ x.1 x.2), φ₁ 1 v = v :=
        hφ₁.eventually_eq_self 1 fun h => hC₁ h hxD
      refine ((hA x f hf hx).comp_fixed (hp₀.continuous _) h1).comp_fixed (hp₁.continuous _) ?_
      show ∀ᶠ v in 𝓝 (φ₁ 1 (p₀ x.1 x.2)), φ₂ 1 v = v
      rw [h1.self_of_nhds]
      exact hφ₂.eventually_eq_self 1 fun h => hC₂ h hxD

/-- The parameter at the distance `t` from the end of the arc opposite to the one chosen by
`last`. -/
def arcParam (F : Frame k) (e : F.Arc) (last : Bool) (t : ℝ) : ℝ :=
  if last then F.start e + t else F.stop e - t

/-- The distance of a parameter from the end of the arc opposite to the one chosen by `last`. -/
def arcDist (F : Frame k) (e : F.Arc) (last : Bool) (s : ℝ) : ℝ :=
  if last then s - F.start e else F.stop e - s

/-- The parameter at the distance of a parameter is that parameter. -/
theorem arcParam_arcDist (e : F.Arc) (v : Bool) (s : ℝ) :
    arcParam F e v (arcDist F e v s) = s := by
  cases v <;> simp [arcParam, arcDist]

/-- The distance of the parameter at distance `t` is `t`. -/
theorem arcDist_arcParam (e : F.Arc) (v : Bool) (t : ℝ) :
    arcDist F e v (arcParam F e v t) = t := by
  cases v <;> simp [arcParam, arcDist]

/-- The distance from an end of an arc is continuous. -/
theorem continuous_arcDist (e : F.Arc) (v : Bool) : Continuous (arcDist F e v) := by
  cases v <;> unfold arcDist <;> simp only [if_true, Bool.false_eq_true, if_false] <;> fun_prop

/-- The parameter at a given distance depends smoothly on the distance. -/
theorem contDiff_arcParam (e : F.Arc) (v : Bool) : ContDiff ℝ ∞ (arcParam F e v) := by
  cases v <;> unfold arcParam <;> simp only [if_true, Bool.false_eq_true, if_false] <;> fun_prop

/-- Reading a curve by distance multiplies its velocity by the sign of the direction. -/
theorem deriv_comp_arcParam (e : F.Arc) (v : Bool) (f : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    deriv (fun s => f (arcParam F e v s)) t =
      (if v then (1 : ℝ) else -1) • deriv f (arcParam F e v t) := by
  cases v <;> simp [arcParam, deriv_comp_const_add, deriv_comp_const_sub]

/-- Distances along an arc are differences of parameters up to sign. -/
theorem abs_arcParam_sub (e : F.Arc) (v : Bool) (t u : ℝ) :
    |arcParam F e v t - arcParam F e v u| = |t - u| := by
  cases v <;> simp [arcParam, abs_sub_comm]

/-- Distance zero is the end opposite to the chosen one. -/
theorem arcParam_zero (e : F.Arc) (v : Bool) :
    (F.comp e, arcParam F e v 0) = F.endPoint e (!v) := by
  cases v <;> simp [arcParam, Frame.endPoint]

/-- The whole length of the arc reaches the chosen end. -/
theorem arcParam_length (e : F.Arc) (v : Bool) :
    (F.comp e, arcParam F e v (F.stop e - F.start e)) = F.endPoint e v := by
  cases v <;> simp [arcParam, Frame.endPoint]

/-- A distance strictly between zero and the length gives a point inside the arc. -/
theorem inArc_arcParam (e : F.Arc) (v : Bool) {t : ℝ} (h0 : 0 < t)
    (h1 : t < F.stop e - F.start e) : F.InArc e (F.comp e, arcParam F e v t) := by
  refine ⟨rfl, 0, ?_⟩
  cases v <;> simp [arcParam] <;> constructor <;> linarith

/-- Beyond the chosen end of an arc its parameters run into the neighbouring arc. -/
theorem inGerm_arcParam {e e' : F.Arc} {v : Bool}
    (he' : SamePoint (F.endPoint e v) (F.endPoint e' (!v))) (hη : F.IsMargin η) {t : ℝ}
    (h0 : F.stop e - F.start e < t) (h1 : t ≤ F.stop e - F.start e + η) :
    F.InArc e' (F.comp e, arcParam F e v t) ∧ F.InGerm η e' (F.comp e, arcParam F e v t) := by
  obtain ⟨hc, n, hn⟩ := he'
  have hlen := hη.2 e'
  have hpos := hη.1
  cases v
  · simp only [Frame.endPoint, Bool.not_false, if_true, Bool.false_eq_true, if_false] at hc hn
    refine ⟨⟨hc, -n, ?_⟩, Or.inr ⟨hc, -n, ?_⟩⟩ <;>
      simp [arcParam] <;> constructor <;> linarith
  · simp only [Frame.endPoint, Bool.not_true, if_true, Bool.false_eq_true, if_false] at hc hn
    refine ⟨⟨hc, -n, ?_⟩, Or.inl ⟨hc, -n, ?_⟩⟩ <;>
      simp [arcParam] <;> constructor <;> linarith

/-- A point of a closed arc is at a distance up to the length of the arc from either end. -/
theorem exists_arcParam {e : F.Arc} (v : Bool) {x : CirclePoint k}
    (h : F.OnStretch e (F.start e) (F.stop e) x) :
    ∃ t ∈ Icc 0 (F.stop e - F.start e), SamePoint x (F.comp e, arcParam F e v t) := by
  obtain ⟨hc, n, h1, h2⟩ := h
  refine ⟨arcDist F e v (x.2 + n * (2 * Real.pi)), ?_, hc, -n, ?_⟩
  · cases v <;> simp [arcDist] <;> constructor <;> linarith
  · rw [arcParam_arcDist]
    push_cast
    ring

/-- The parameters of the first `j` arcs of the forest and of the nodes that are no leaf of a
later arc. -/
def Built (F : Frame k) {m : ℕ} (l : Fin m ↪ F.Arc) (leaf : Fin m → Bool) (j : ℕ)
    (x : CirclePoint k) : Prop :=
  (F.IsNode x ∧ ∀ a : Fin m, j ≤ a → ¬ F.SameNode x (F.endPoint (l a) (leaf a))) ∨
    ∃ a : Fin m, (a : ℕ) < j ∧ F.OnStretch (l a) (F.start (l a)) (F.stop (l a)) x

/-- The image of the built parameters is closed. -/
theorem isClosed_image_built (hp : IsProjection F η p) {m : ℕ} (l : Fin m ↪ F.Arc)
    (leaf : Fin m → Bool) (j : ℕ) :
    IsClosed ((fun x : CirclePoint k => p x.1 x.2) '' {x | Built F l leaf j x}) := by
  have h : (fun x : CirclePoint k => p x.1 x.2) '' {x | Built F l leaf j x} =
      ((fun e => p (F.endPoint e false).1 (F.endPoint e false).2) ''
          {e | ∀ a : Fin m, j ≤ a →
            ¬ F.SameNode (F.endPoint e false) (F.endPoint (l a) (leaf a))}) ∪
        ⋃ a ∈ {a : Fin m | (a : ℕ) < j},
          p (F.comp (l a)) '' Icc (F.start (l a)) (F.stop (l a)) := by
    apply Subset.antisymm
    · rintro _ ⟨x, ⟨⟨e, he⟩, hne⟩ | ⟨a, ha, hc, n, hn⟩, rfl⟩
      · exact Or.inl ⟨e, fun a ha h => hne a ha (Frame.SameNode.trans (Or.inl he) h),
          (he.apply_eq hp.periodic).symm⟩
      · refine Or.inr (mem_biUnion (show a ∈ {a : Fin m | (a : ℕ) < j} from ha) ⟨_, hn, ?_⟩)
        rw [← hc]
        exact (hp.periodic x.1).int_mul n x.2
    · rintro _ (⟨e, he, rfl⟩ | hv)
      · exact ⟨_, Or.inl ⟨Frame.isNode_endPoint_false e, he⟩, rfl⟩
      · obtain ⟨a, ha, t, ht, rfl⟩ := mem_iUnion₂.1 hv
        exact ⟨(F.comp (l a), t), Or.inr ⟨a, ha, rfl, 0, by simpa using ht⟩, rfl⟩
  rw [h]
  exact ((Set.toFinite _).image _).isClosed.union ((Set.toFinite _).isClosed_biUnion fun a _ =>
    (isCompact_Icc.image (hp.continuous _)).isClosed)

variable {m : ℕ} {l : Fin m ↪ F.Arc} {leaf : Fin m → Bool}

/-- **An arc of the forest and a bit beyond its leaf**, read from its root: the root is built,
the rest misses what is built, and the whole is embedded. -/
theorem IsProjection.treeArc_spec (hp : IsProjection F η p) (htree : ∀ a, l a ∈ F.tree)
    (hloop : ∀ a, ¬ F.SameNode (F.endPoint (l a) (leaf a)) (F.endPoint (l a) (!leaf a)))
    (horder : ∀ a b, b < a → ∀ v, ¬ F.SameNode (F.endPoint (l a) (leaf a)) (F.endPoint (l b) v))
    (j : Fin m) :
    Built F l leaf j (F.comp (l j), arcParam F (l j) (leaf j) 0) ∧
    (∀ t, 0 < t → t ≤ F.stop (l j) - F.start (l j) + η → ∀ y, Built F l leaf j y →
      p (F.comp (l j)) (arcParam F (l j) (leaf j) t) ≠ p y.1 y.2) ∧
    InjOn (fun t => p (F.comp (l j)) (arcParam F (l j) (leaf j) t))
      (Icc 0 (F.stop (l j) - F.start (l j) + η)) ∧
    ∀ t ∈ Icc 0 (F.stop (l j) - F.start (l j) + η),
      deriv (fun s => p (F.comp (l j)) (arcParam F (l j) (leaf j) s)) t ≠ 0 := by
  set e := l j with he
  set v := leaf j with hv
  set L := F.stop e - F.start e with hLdef
  set i₀ := F.comp e
  set τ := arcParam F e v with hτ
  have hη := hp.margin.1
  have hηL : 2 * η < L := hp.margin.2 e
  have hL2 : L ≤ 2 * Real.pi := by linarith [F.stop_le e]
  -- the points of the arc and of its neighbour beyond the leaf
  set xt : ℝ → CirclePoint k := fun t => (i₀, τ t) with hxt
  have hx0 : xt 0 = F.endPoint e (!v) := arcParam_zero e v
  have hxL : xt L = F.endPoint e v := arcParam_length e v
  have hin : ∀ t, 0 < t → t < L → F.InArc e (xt t) := fun t => inArc_arcParam e v
  obtain ⟨e', he'⟩ : ∃ e', SamePoint (F.endPoint e v) (F.endPoint e' (!v)) := by
    rcases Bool.eq_false_or_eq_true v with hb | hb <;> rw [hb]
    · exact Frame.isNode_endPoint e true
    · exact Frame.exists_endPoint_true (Frame.isNode_endPoint _ _)
  have hleaf : F.IsNode (xt L) := hxL ▸ Frame.isNode_endPoint _ _
  have hroot : F.IsNode (xt 0) := hx0 ▸ Frame.isNode_endPoint _ _
  have hnext : ∀ t, L < t → t ≤ L + η → F.InArc e' (xt t) ∧ F.InGerm η e' (xt t) :=
    fun t h0 h1 => inGerm_arcParam he' hp.margin h0 h1
  have hee' : e' ≠ e := fun hh => by
    rw [hh] at he'
    exact hloop j (Or.inl he')
  have hprev : ∀ a : Fin m, (a : ℕ) < j → e ≠ l a ∧ e' ≠ l a := fun a ha =>
    ⟨fun hh => (Nat.ne_of_lt ha) (congrArg Fin.val (l.injective hh).symm),
      fun hh => horder j a ha (!v) (Or.inl (hh ▸ he'))⟩
  have hclass : ∀ t, 0 < t → t ≤ L + η →
      (∃ f, F.InArc f (xt t) ∧ (f = e ∧ t < L ∨ f = e' ∧ L < t)) ∨ t = L := fun t h0 h1 => by
    rcases lt_trichotomy t L with ht | ht | ht
    · exact Or.inl ⟨e, hin t h0 ht, Or.inl ⟨rfl, ht⟩⟩
    · exact Or.inr ht
    · exact Or.inl ⟨e', (hnext t ht h1).1, Or.inr ⟨rfl, ht⟩⟩
  have hproh : ∀ t, 0 ≤ t → t ≤ L + η → F.Prohibited η (xt t) := fun t h0 h1 => by
    rcases h0.eq_or_lt with rfl | h0
    · exact hroot.prohibited hη.le
    rcases lt_trichotomy t L with ht | rfl | ht
    · exact (hin t h0 ht).prohibited (htree j)
    · exact hleaf.prohibited hη.le
    · exact Or.inl ⟨e', (hnext t ht h1).2⟩
  -- what is built misses the arc, the leaf and a bit beyond
  have hmiss : ∀ {f : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)}, IsProjection F η f →
      ∀ t, 0 < t → t ≤ L + η → ∀ y, Built F l leaf j y → f i₀ (τ t) ≠ f y.1 y.2 := by
    intro f hf t h0 h1 y hy heq
    have hsame : F.SameNode (xt t) y := hf.unique (xt t) y (hproh t h0.le h1) heq
    rcases hclass t h0 h1 with ⟨g, hg, hge⟩ | rfl
    · have hng : ¬ F.IsNode (xt t) := fun hn => hn.not_inArc g hg
      have hgy : F.InArc g y := hg.congr (hsame.resolve_right fun hp' => hng hp'.isNode).symm
      rcases hy with ⟨hn, -⟩ | ⟨a, ha, hy⟩
      · exact hn.not_inArc g hgy
      rcases Frame.onStretch_cases hy with hy | ⟨w, hy⟩
      · have hga := hgy.unique hy
        rcases hge with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact (hprev a ha).1 hga
        · exact (hprev a ha).2 hga
      · exact ((Frame.isNode_endPoint _ _).congr hy).not_inArc g hgy
    · rw [hxL] at hsame
      rcases hy with ⟨-, hn⟩ | ⟨a, ha, hy⟩
      · exact hn j le_rfl hsame.symm
      rcases Frame.onStretch_cases hy with hy | ⟨w, hy⟩
      · exact (hsame.symm.isNode (Frame.isNode_endPoint _ _)).not_inArc _ hy
      · exact horder j a ha w (hsame.trans (Or.inl hy))
  have hrootB : Built F l leaf j (xt 0) := by
    refine Or.inl ⟨hroot, fun a ha hh => ?_⟩
    rw [hx0] at hh
    rcases ha.eq_or_lt with ha | ha
    · obtain rfl : j = a := Fin.ext ha
      exact hloop j hh.symm
    · exact horder a j ha (!v) hh.symm
  have hinj : ∀ {f : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)}, IsProjection F η f →
      InjOn (fun t => f i₀ (τ t)) (Icc 0 (L + η)) := by
    intro f hf t ht u hu heq
    rcases ht.1.eq_or_lt with rfl | ht0
    · rcases hu.1.eq_or_lt with rfl | hu0
      · rfl
      · exact absurd heq.symm (hmiss hf u hu0 hu.2 _ hrootB)
    rcases hu.1.eq_or_lt with rfl | hu0
    · exact absurd heq (hmiss hf t ht0 ht.2 _ hrootB)
    have hsame : F.SameNode (xt t) (xt u) := hf.unique (xt t) (xt u) (hproh t ht.1 ht.2) heq
    rcases hclass t ht0 ht.2 with ⟨g, hg, hge⟩ | rfl
    · have hng : ¬ F.IsNode (xt t) := fun hn => hn.not_inArc g hg
      have hsp : SamePoint (xt t) (xt u) := hsame.resolve_right fun hp' => hng hp'.isNode
      rcases hclass u hu0 hu.2 with ⟨g', hg', hge'⟩ | rfl
      · have hgg := (hg.congr hsp.symm).unique hg'
        obtain ⟨-, n, hn⟩ := hsp
        have hd : |t - u| < 2 * Real.pi := by
          rcases hge with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;> rcases hge' with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
          · exact abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
          · exact absurd hgg.symm hee'
          · exact absurd hgg hee'
          · exact abs_sub_lt_iff.2 ⟨by linarith [ht.2], by linarith [hu.2]⟩
        have hd' : |(n : ℝ)| * (2 * Real.pi) = |t - u| := by
          rw [← abs_of_pos (show (0 : ℝ) < 2 * Real.pi by positivity), ← abs_mul, ← hn]
          exact abs_arcParam_sub e v t u
        have hn0 : n = 0 := by
          have h1 : |(n : ℝ)| < 1 := by nlinarith [Real.pi_pos]
          rw [← Int.cast_abs] at h1
          have h2 : |n| < 1 := by exact_mod_cast h1
          rw [abs_lt] at h2
          omega
        rw [hn0, Int.cast_zero, abs_zero, zero_mul] at hd'
        linarith [abs_eq_zero.1 hd'.symm]
      · exact absurd hg ((hleaf.congr hsp).not_inArc g)
    · rcases hclass u hu0 hu.2 with ⟨g', hg', -⟩ | rfl
      · exact absurd hg' ((hsame.symm.isNode hleaf).not_inArc g')
      · rfl
  have hτd : ∀ {f : ℝ → EuclideanSpace ℝ (Fin 2)} (t : ℝ),
      deriv (fun s => f (τ s)) t = (if v then (1 : ℝ) else -1) • deriv f (τ t) := fun {f} t =>
    deriv_comp_arcParam e v f t
  have hτc : ContDiff ℝ ∞ τ := contDiff_arcParam e v
  have hne : ∀ {f : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)}, IsProjection F η f →
      ∀ t ∈ Icc 0 (L + η), deriv (fun s => f i₀ (τ s)) t ≠ 0 := fun hf t ht => by
    rw [hτd, ne_eq, smul_eq_zero, not_or]
    exact ⟨by split_ifs <;> norm_num, hf.immersed (xt t) (hproh t ht.1 ht.2)⟩
  exact ⟨hrootB, hmiss hp, hinj hp, hne hp⟩

/-- **Matching one arc of the forest.** -/
theorem exists_treeMatch_step (hp : IsProjection F η p) (hq : IsProjection F η q)
    (htree : ∀ a, l a ∈ F.tree)
    (hloop : ∀ a, ¬ F.SameNode (F.endPoint (l a) (leaf a)) (F.endPoint (l a) (!leaf a)))
    (horder : ∀ a b, b < a → ∀ v, ¬ F.SameNode (F.endPoint (l a) (leaf a)) (F.endPoint (l b) v))
    (j : Fin m) (h : ∀ x, Built F l leaf j x → Agree p q x) :
    ∃ (C : Set (EuclideanSpace ℝ (Fin 2)))
      (φ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      CompactFamily.IsIsotopy C φ ∧
        ∀ x, Built F l leaf ((j : ℕ) + 1) x → Agree (fun i t => φ 1 (p i t)) q x := by
  set e := l j with he
  set v := leaf j with hv
  set L := F.stop e - F.start e with hLdef
  set i₀ := F.comp e
  set τ := arcParam F e v with hτ
  have hη := hp.margin.1
  have hηL : 2 * η < L := hp.margin.2 e
  -- the points of the arc and of its neighbour beyond the leaf
  set xt : ℝ → CirclePoint k := fun t => (i₀, τ t) with hxt
  have hxL : xt L = F.endPoint e v := arcParam_length e v
  obtain ⟨hrootB, -, -, -⟩ := hp.treeArc_spec htree hloop horder j
  have hmiss : ∀ {f : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)}, IsProjection F η f →
      ∀ t, 0 < t → t ≤ L + η → ∀ y, Built F l leaf j y → f i₀ (τ t) ≠ f y.1 y.2 :=
    fun hf => (hf.treeArc_spec htree hloop horder j).2.1
  have hinj : ∀ {f : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)}, IsProjection F η f →
      InjOn (fun t => f i₀ (τ t)) (Icc 0 (L + η)) :=
    fun hf => (hf.treeArc_spec htree hloop horder j).2.2.1
  have hτd : ∀ {f : ℝ → EuclideanSpace ℝ (Fin 2)} (t : ℝ),
      deriv (fun s => f (τ s)) t = (if v then (1 : ℝ) else -1) • deriv f (τ t) := fun {f} t =>
    deriv_comp_arcParam e v f t
  have hτc : ContDiff ℝ ∞ τ := contDiff_arcParam e v
  have hne : ∀ {f : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)}, IsProjection F η f →
      ∀ t ∈ Icc 0 (L + η), deriv (fun s => f i₀ (τ s)) t ≠ 0 :=
    fun hf => (hf.treeArc_spec htree hloop horder j).2.2.2
  -- both arcs are shrunk into what agrees at the root
  obtain ⟨ρ₁, hρ₁, hρ₁e⟩ := Metric.eventually_nhds_iff.1
    ((hτc.continuous.continuousAt (x := 0)).eventually (h _ hrootB))
  set ρ := min ρ₁ η with hρdef
  have hρ : 0 < ρ := lt_min hρ₁ hη
  have hρη : ρ ≤ η := min_le_right _ _
  have hρe : ∀ t ∈ Icc 0 (ρ / 2), p i₀ (τ t) = q i₀ (τ t) := fun t ht =>
    hρ₁e (show dist t 0 < ρ₁ by
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg ht.1]
      linarith [ht.2, min_le_left ρ₁ η])
  obtain ⟨θ, -, hθd, hθfix, hθe, -, hθ⟩ := ArcPush.exists_shrink
    (E := EuclideanSpace ℝ (Fin 2)) (A := 0) (B := L + ρ / 2) (a := ρ / 4) (b := L + ρ / 3)
    (m := ρ / 2) (e := L + ρ / 4) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have hsub : Icc 0 (L + ρ / 2) ⊆ Icc 0 (L + η) := Icc_subset_Icc le_rfl (by linarith)
  have hshrink : ∀ {f : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)}, IsProjection F η f →
      ∃ (C : Set (EuclideanSpace ℝ (Fin 2)))
        (φ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
        CompactFamily.IsIsotopy C φ ∧ (∀ y, Built F l leaf j y → f y.1 y.2 ∉ C) ∧
          ∀ t ∈ Icc 0 (L + ρ / 2), φ 1 (f i₀ (τ t)) = f i₀ (τ (θ t)) := fun {f} hf => by
    obtain ⟨C, φ, hCU, hφ, hφe⟩ := hθ (fun t => f i₀ (τ t))
      ((fun x : CirclePoint k => f x.1 x.2) '' {x | Built F l leaf j x})ᶜ
      ((hf.contDiff _).comp hτc) ((hinj hf).mono hsub) (fun t ht => hne hf t (hsub ht))
      (isClosed_image_built hf l leaf j).isOpen_compl (by
        rintro _ ⟨t, ht, rfl⟩ ⟨y, hy, hyt⟩
        exact hmiss hf t (by linarith [ht.1]) (by linarith [ht.2]) y hy hyt.symm)
    exact ⟨C, φ, hφ, fun y hy hC => hCU hC ⟨y, hy, rfl⟩, hφe⟩
  obtain ⟨Cp, φp, hφp, hCp, hep⟩ := hshrink hp
  obtain ⟨Cq, φq, hφq, hCq, heq⟩ := hshrink hq
  have hiso := hφq.inverse.comp hφp
  set p₁ : Fin k → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun i t => Function.invFun (φq 1) (φp 1 (p i t)) with hp₁def
  have hp₁ : IsProjection F η p₁ := hp.comp_isotopy hiso 1
  have hold₁ : ∀ y, Built F l leaf j y → Agree p₁ q y := fun y hy => by
    refine (h y hy).comp_fixed (T := fun u => Function.invFun (φq 1) (φp 1 u))
      (hp.continuous _) ?_
    refine hiso.eventually_eq_self 1 ?_
    rintro (hC | hC)
    · exact hCq y hy ((h y hy).self_of_nhds ▸ hC)
    · exact hCp y hy hC
  have heq₁ : ∀ t ∈ Icc 0 (L + ρ / 4), p₁ i₀ (τ t) = q i₀ (τ t) := fun t ht => by
    have htI : t ∈ Icc 0 (L + ρ / 2) := ⟨ht.1, by linarith [ht.2]⟩
    have hmono := (strictMono_of_deriv_pos hθd).monotone
    have hθt : θ t ∈ Icc 0 (ρ / 2) := by
      refine ⟨?_, ?_⟩
      · have h1 : θ 0 ≤ θ t := hmono ht.1
        rwa [hθfix 0 fun h' => by linarith [h'.1]] at h1
      · exact hθe ▸ hmono ht.2
    show Function.invFun (φq 1) (φp 1 (p i₀ (τ t))) = q i₀ (τ t)
    rw [hep t htI, hρe _ hθt, ← heq t htI]
    exact Function.leftInverse_invFun (hφq.bijective 1).1 _
  have harc₁ : ∀ t ∈ Ioc 0 L, Agree p₁ q (xt t) := fun t ht => by
    have hev : ∀ᶠ u in 𝓝 t, p₁ i₀ (τ u) = q i₀ (τ u) := by
      filter_upwards [Ioo_mem_nhds ht.1 (show t < L + ρ / 4 by linarith [ht.2])] with u hu
      exact heq₁ u (Ioo_subset_Icc_self hu)
    filter_upwards [((continuous_arcDist e v).tendsto' (τ t) t
      (arcDist_arcParam e v t)).eventually hev] with s hs
    rw [show τ (arcDist F e v s) = s from arcParam_arcDist e v s] at hs
    exact hs
  have hLmem : L ∈ Ioc 0 L := ⟨by linarith, le_rfl⟩
  -- the second branch at the leaf
  obtain ⟨C₂, φ₂, hφ₂, hS, harcfix, hpairfix⟩ :
      ∃ (C₂ : Set (EuclideanSpace ℝ (Fin 2)))
        (φ₂ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
        CompactFamily.IsIsotopy C₂ φ₂ ∧
        (∀ y, Built F l leaf j y → ∀ᶠ u in 𝓝 (p₁ y.1 y.2), φ₂ 1 u = u) ∧
        (∀ t ∈ Ioc 0 L, Agree (fun i s => φ₂ 1 (p₁ i s)) q (xt t)) ∧
        ∀ y, F.IsPair (xt L) y → Agree (fun i s => φ₂ 1 (p₁ i s)) q y := by
    by_cases hpair : ∃ y, F.IsPair (xt L) y
    swap
    · exact ⟨∅, _, CompactFamily.isIsotopy_id, fun y _ => Eventually.of_forall fun u => rfl,
        harc₁, fun y hy => absurd ⟨y, hy⟩ hpair⟩
    obtain ⟨y, hy⟩ := hpair
    have hd₁ : deriv (p₁ i₀) (τ L) = deriv (q i₀) (τ L) :=
      Filter.EventuallyEq.deriv_eq (harc₁ L hLmem)
    have hdet : 0 < planeDet (deriv (fun t => q i₀ (τ t)) L) (deriv (p₁ y.1) y.2) *
        planeDet (deriv (fun t => q i₀ (τ t)) L) (deriv (q y.1) y.2) := by
      have h1 := hp₁.pair_sign hq hy
      simp only [hxt, hd₁] at h1
      rw [hτd]
      calc (0 : ℝ) < _ := h1
        _ = _ := by
          cases v <;>
            simp only [planeDet, PiLp.smul_apply, smul_eq_mul, if_true, Bool.false_eq_true,
              if_false] <;> ring
    have haB : q i₀ (τ L) = q y.1 y.2 := hq.sameNode_apply_eq (x := xt L) (Or.inr hy)
    have hab : q i₀ (τ L) = p₁ y.1 y.2 :=
      (harc₁ L hLmem).self_of_nhds.symm.trans (hp₁.sameNode_apply_eq (x := xt L) (Or.inr hy))
    obtain ⟨δ, hδ, hbr⟩ := exists_branchMatch (a := fun t => q i₀ (τ t)) (s₀ := L)
      ((hq.contDiff i₀).comp hτc) (hp₁.contDiff y.1) (hq.contDiff y.1) hab haB hdet
    set d := min (δ / 2) (L / 2)
    have hd0 : 0 < d := lt_min (by linarith) (by linarith)
    have hdδ : d ≤ δ / 2 := min_le_left _ _
    have hdL : d ≤ L / 2 := min_le_right _ _
    set S := (fun x : CirclePoint k => q x.1 x.2) '' {x | Built F l leaf j x} ∪
      (fun t => q i₀ (τ t)) '' Icc 0 (L - d)
    have hSc : IsClosed S := (isClosed_image_built hq l leaf j).union
      (isCompact_Icc.image ((hq.continuous _).comp hτc.continuous)).isClosed
    have hNS : q i₀ (τ L) ∉ S := by
      rintro (⟨z, hz, hzL⟩ | ⟨t, ht, htL⟩)
      · exact hmiss hq L (by linarith) (by linarith) z hz hzL.symm
      · have := hinj hq ⟨ht.1, by linarith [ht.2]⟩ ⟨by linarith, by linarith⟩ htL
        linarith [ht.2]
    obtain ⟨C₂, φ₂, hφ₂, hfix, hfa, hfb⟩ := hbr S hSc hNS
    refine ⟨C₂, φ₂, hφ₂, fun z hz => ?_, fun t ht => ?_, fun z hz => ?_⟩
    · rw [(hold₁ z hz).self_of_nhds]
      exact hfix _ (Or.inl ⟨z, hz, rfl⟩)
    · rcases le_or_gt t (L - d) with htd | htd
      · refine (harc₁ t ht).comp_fixed (hp₁.continuous _) ?_
        rw [(harc₁ t ht).self_of_nhds]
        exact hfix _ (Or.inr ⟨t, ⟨ht.1.le, htd⟩, rfl⟩)
      · filter_upwards [harc₁ t ht, ((continuous_arcDist e v).tendsto' (τ t) t
          (arcDist_arcParam e v t)).eventually
          (Metric.ball_mem_nhds t (show 0 < δ / 2 by linarith))] with s hs hgs
        rw [Real.dist_eq, abs_sub_lt_iff] at hgs
        have hfs := hfa (arcDist F e v s) (abs_sub_lt_iff.2 ⟨by linarith [ht.2], by linarith⟩)
        rw [show τ (arcDist F e v s) = s from arcParam_arcDist e v s] at hfs
        show φ₂ 1 (p₁ i₀ s) = q i₀ s
        rw [hs]
        exact hfs
    · exact Agree.congr (hp₁.comp_isotopy hφ₂ 1) hq (hz.unique hy) hfb
  refine ⟨_, _, hφ₂.comp hiso, fun x hx => ?_⟩
  have hp₂ : IsProjection F η fun i t => φ₂ 1 (p₁ i t) := hp₁.comp_isotopy hφ₂ 1
  have hold₂ : ∀ y, Built F l leaf j y → Agree (fun i t => φ₂ 1 (p₁ i t)) q y := fun y hy =>
    (hold₁ y hy).comp_fixed (hp₁.continuous _) (hS y hy)
  show Agree (fun i t => φ₂ 1 (p₁ i t)) q x
  rcases hx with ⟨hn, hna⟩ | ⟨a, ha, hst⟩
  · by_cases hxl : F.SameNode x (F.endPoint e v)
    · rw [← hxL] at hxl
      rcases hxl with hxl | hxl
      · exact Agree.congr hp₂ hq hxl (harcfix L hLmem)
      · exact hpairfix x hxl.symm
    · refine hold₂ x (Or.inl ⟨hn, fun b hb => ?_⟩)
      rcases hb.eq_or_lt with hb | hb
      · obtain rfl : j = b := Fin.ext hb
        exact hxl
      · exact hna b hb
  · rcases (Nat.lt_succ_iff.1 ha).eq_or_lt with ha | ha
    swap
    · exact hold₂ x (Or.inr ⟨a, ha, hst⟩)
    obtain rfl : a = j := Fin.ext ha
    obtain ⟨t, ht, hsp⟩ := exists_arcParam v hst
    refine Agree.congr hp₂ hq hsp ?_
    rcases ht.1.eq_or_lt with h0 | h0
    · rw [← h0]
      exact hold₂ _ hrootB
    · exact harcfix t ⟨h0, ht.2⟩

/-- **Matching the forests.**  Two projections of a frame whose forest is one differ at the
prohibited parameters, for a smaller margin, by the end of an isotopy of the plane. -/
theorem IsProjection.exists_isotopy_match (hp : IsProjection F η p) (hq : IsProjection F η q)
    (hF : F.IsForest) :
    ∃ (η' : ℝ) (C : Set (EuclideanSpace ℝ (Fin 2)))
      (φ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      0 < η' ∧ η' ≤ η ∧ CompactFamily.IsIsotopy C φ ∧
        ∀ x, F.Prohibited η' x → φ 1 (p x.1 x.2) = q x.1 x.2 := by
  obtain ⟨m, l, leaf, hmem, hloop, horder⟩ := hF
  have htree : ∀ a, l a ∈ F.tree := fun a => (hmem _).2 ⟨a, rfl⟩
  have key : ∀ j ≤ m, ∃ (C : Set (EuclideanSpace ℝ (Fin 2)))
      (φ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      CompactFamily.IsIsotopy C φ ∧
        ∀ x, Built F l leaf j x → Agree (fun i t => φ 1 (p i t)) q x := by
    intro j
    induction j with
    | zero =>
      intro _
      obtain ⟨C, φ, hφ, h⟩ := exists_nodeMatch hp hq
      refine ⟨C, φ, hφ, fun x hx => ?_⟩
      rcases hx with ⟨hn, -⟩ | ⟨a, ha, -⟩
      · exact h x hn
      · exact absurd ha (Nat.not_lt_zero _)
    | succ j ih =>
      intro hj
      obtain ⟨C, φ, hφ, h⟩ := ih (Nat.le_of_succ_le hj)
      obtain ⟨C', ψ, hψ, h'⟩ :=
        exists_treeMatch_step (hp.comp_isotopy hφ 1) hq htree hloop horder ⟨j, hj⟩ h
      exact ⟨_, _, hψ.comp hφ, h'⟩
  obtain ⟨C, φ, hφ, h⟩ := key m le_rfl
  have hnode : ∀ e v, Agree (fun i t => φ 1 (p i t)) q (F.endPoint e v) := fun e v =>
    h _ (Or.inl ⟨Frame.isNode_endPoint e v, fun a ha => absurd a.2 (not_lt.2 ha)⟩)
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x : F.Arc × Bool, ∀ s,
      |s - (F.endPoint x.1 x.2).2| ≤ r →
        φ 1 (p (F.comp x.1) s) = q (F.comp x.1) s := by
    rw [eventually_all]
    intro x
    obtain ⟨d, hd, hds⟩ := Metric.eventually_nhds_iff.1 (hnode x.1 x.2)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hd)] with r hr s hs
    exact hds (y := s) (by rw [Real.dist_eq]; exact lt_of_le_of_lt hs hr)
  obtain ⟨η', hη', h0, hle⟩ := (hev.and (Ioc_mem_nhdsGT hp.margin.1)).exists
  refine ⟨η', C, φ, h0, hle, hφ, fun x hx => ?_⟩
  have hper : ∀ (n : ℤ) {f : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)}, IsProjection F η f →
      f x.1 (x.2 + n * (2 * Real.pi)) = f x.1 x.2 := fun n f hf =>
    (hf.periodic x.1).int_mul n x.2
  rcases hx with ⟨e, he⟩ | ⟨e, he, hst⟩
  · rcases he with ⟨hc, n, hn⟩ | ⟨hc, n, hn⟩
    · rw [← hper n hp, ← hper n hq, hc]
      refine hη' (e, false) _ (abs_le.2 ?_)
      simp only [Frame.endPoint, Bool.false_eq_true, if_false]
      constructor <;> linarith [hn.1, hn.2]
    · rw [← hper n hp, ← hper n hq, hc]
      refine hη' (e, true) _ (abs_le.2 ?_)
      simp only [Frame.endPoint, if_true]
      constructor <;> linarith [hn.1, hn.2]
  · obtain ⟨a, rfl⟩ := (hmem e).1 he
    exact (h x (Or.inr ⟨a, a.2, hst⟩)).self_of_nhds

/-- **Matching two layouts.**  A layout of a frame whose forest is one is joined, with its
heights, to a layout that agrees with a given one at the prohibited parameters. -/
theorem exists_treeMatch {η₁ η₂ : ℝ} {rank rank' : F.Arc → ℕ} {z w : Fin k → ℝ → ℝ}
    (hp : IsLayout F η₁ rank p z) (hq : IsLayout F η₂ rank' q w) (hF : F.IsForest) :
    ∃ (η : ℝ) (p' : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)), 0 < η ∧ η ≤ η₁ ∧ η ≤ η₂ ∧
      IsLayout F η rank p' z ∧ IsLayout F η rank' q w ∧ SpatiallyJoined p z p' z ∧
        ∀ x, F.Prohibited η x → p' x.1 x.2 = q x.1 x.2 := by
  have h0 : 0 < min η₁ η₂ := lt_min hp.margin.1 hq.margin.1
  have hp' := hp.mono h0 (min_le_left _ _)
  have hq' := hq.mono h0 (min_le_right _ _)
  obtain ⟨η, C, φ, hη, hle, hφ, he⟩ := hp'.toIsProjection.exists_isotopy_match hq'.toIsProjection hF
  exact ⟨η, _, hη, hle.trans (min_le_left _ _), hle.trans (min_le_right _ _),
    (hp'.comp_isotopy hφ 1).mono hη hle, hq'.mono hη hle, hp'.spatiallyJoined_comp_isotopy hφ, he⟩

end Diagram.Layout
