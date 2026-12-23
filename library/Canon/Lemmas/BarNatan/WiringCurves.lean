/-
Wiring diagrams as compact one-manifolds.
-/
import Canon.BarNatan.ArcDiagram
import Canon.Lemmas.ComplementaryLemmas.OneManifoldBoundary

/-!
# Wiring diagrams as compact one-manifolds

A wiring diagram is a compact one-manifold whose boundary points are the marked points, up to
homeomorphism.  In combinatorial terms it is the pairing of the marked points by the arcs together
with the number of the closed circles.  An orientation of the one-manifold directs the arcs.

## Main definitions

* `BarNatan.ArcDiagram.StartsAt`: an arc of an oriented one-manifold starts at a point.
* `BarNatan.ArcDiagram.IsWiringOf`: the wiring diagram of a one-manifold.

## Main results

* `BarNatan.ArcDiagram.existsUnique_isWiringOf`: every compact one-manifold has exactly one wiring
  diagram.
* `BarNatan.ArcDiagram.isOrientedBy_iff_exists_isWiringOf`: a wiring diagram is oriented by strings
  exactly when it is that of an oriented one-manifold whose arcs start where the strings say.
* `BarNatan.ArcDiagram.IsWiringOf.exists_diffeomorph`: this one-manifold is unique up to a
  diffeomorphism.
-/

open Checks.OneManifold CompactOrientedCurve Function Set
open scoped Manifold ContDiff

noncomputable section

namespace BarNatan.ArcDiagram

section Curves

variable {X Y : CompactOrientedCurve}

/-- The interval is connected. -/
instance connectedSpace_interval : ConnectedSpace interval.carrier :=
  Subtype.connectedSpace (isConnected_Icc zero_le_one)

/-- The circle is connected. -/
instance connectedSpace_circle : ConnectedSpace CompactOrientedCurve.circle.carrier :=
  have h : Surjective circlePoint := fun y => (exists_circlePoint y).imp fun _ h => h.2
  h.connectedSpace isLocalDiffeomorph_circlePoint.contMDiff.continuous

/-- A connected open and closed part is a component. -/
theorem range_eq_of_isPart [ConnectedSpace Y.carrier] {f : Y.carrier → X.carrier}
    (hf : IsPart Y X f) (y : Y.carrier) : range f = connectedComponent (f y) := by
  have hc : Continuous f := hf.isLocalDiffeomorph.contMDiff.continuous
  refine Subset.antisymm ((isPreconnected_range hc).subset_connectedComponent ⟨y, rfl⟩) ?_
  exact IsClopen.connectedComponent_subset
    ⟨(isCompact_range hc).isClosed, hf.isLocalDiffeomorph.isOpen_range⟩ ⟨y, rfl⟩

/-- The boundary points on an interval are its end points. -/
theorem isBoundaryPoint_iff_of_isPart {f : Icc (0 : ℝ) 1 → X.carrier} (hf : IsPart interval X f)
    (t : Icc (0 : ℝ) 1) : (𝓡∂ 1).IsBoundaryPoint (f t) ↔ t = 0 ∨ t = 1 :=
  (((hf.isLocalDiffeomorph t).isBoundaryPoint_iff (by simp)).symm.trans
    isBoundaryPoint_interval_iff).trans
    (or_congr (Subtype.ext_iff (a1 := t) (a2 := 0)).symm (Subtype.ext_iff (a1 := t) (a2 := 1)).symm)

/-- An arc of the oriented one-manifold `X`, run through in its direction, starts at the point
`p`. -/
def StartsAt (X : CompactOrientedCurve) (p : X.carrier) : Prop :=
  ∃ f : Icc (0 : ℝ) 1 → X.carrier, IsPart interval X f ∧ f 0 = p

/-- In the charts of the one-manifold, which carry the interior to positive numbers, an arc starts
with the orientation of the line and ends with the opposite one. -/
theorem orientation_eq_of_isPart {f : Icc (0 : ℝ) 1 → X.carrier} (hf : IsPart interval X f)
    {t : Icc (0 : ℝ) 1} (ht : (𝓡∂ 1).IsBoundaryPoint t) :
    @Eq (_root_.Orientation ℝ (EuclideanSpace ℝ (Fin 1)) _) (X.orientation.toFun (f t))
      (if (t : ℝ) < 1 then Manifold.Orientation.line else -Manifold.Orientation.line) := by
  have hl : IsLocalDiffeomorph (𝓡∂ 1) (𝓡∂ 1) ∞ (M := Icc (0 : ℝ) 1) f := hf.isLocalDiffeomorph
  have ho : (Manifold.Orientation.icc 0 1).Preserves X.orientation f := hf.preserves
  obtain ⟨A, hA, h⟩ := ho t
  obtain ⟨v, hv⟩ := Manifold.exists_isOutwardPointing ht
  have hw := hv.map_mfderiv ((hl t).mdifferentiableAt (by simp))
    ((hl t).bijective_mfderiv (by simp)) (((hl t).isBoundaryPoint_iff (by simp)).1 ht)
  rw [← hA] at hw
  exact h.symm.trans ((_root_.Orientation.reindex_finCongr_rfl _ _).trans
    (ComplementaryLemmas.OneManifoldBoundary.map_eq_self_of_neg A
      ((Manifold.isOutwardPointing_iff_apply_zero_neg t v).1 hv).2
      ((Manifold.isOutwardPointing_iff_apply_zero_neg (f t) (A v)).1 hw).2 _))

/-- No arc starts where another one ends. -/
theorem not_startsAt_one {f : Icc (0 : ℝ) 1 → X.carrier} (hf : IsPart interval X f) :
    ¬StartsAt X (f 1) := fun ⟨g, hg, h⟩ => by
  have h0 := orientation_eq_of_isPart hg (t := 0) (isBoundaryPoint_interval_iff.2 (.inl rfl))
  have h1 := orientation_eq_of_isPart hf (t := 1) (isBoundaryPoint_interval_iff.2 (.inr rfl))
  rw [h, h1] at h0
  simp at h0
  exact Module.Ray.ne_neg_self _ h0.symm

/-- An arc starts or ends at every boundary point. -/
theorem exists_isPart_of_isBoundaryPoint {p : X.carrier} (hp : (𝓡∂ 1).IsBoundaryPoint p) :
    ∃ f : Icc (0 : ℝ) 1 → X.carrier, IsPart interval X f ∧ (f 0 = p ∨ f 1 = p) := by
  rcases exists_isPart X (ConnectedComponents.mk p) with ⟨f, hf, hr⟩ | ⟨f, hf, hr⟩
  · obtain ⟨t, rfl⟩ : p ∈ range f := hr ▸ rfl
    refine ⟨f, hf, ?_⟩
    rcases (isBoundaryPoint_iff_of_isPart hf t).1 hp with rfl | rfl
    exacts [.inl rfl, .inr rfl]
  · obtain ⟨t, rfl⟩ : p ∈ range f := hr ▸ rfl
    exact absurd (((hf.isLocalDiffeomorph t).isBoundaryPoint_iff (by simp)).2 hp)
      (not_isBoundaryPoint_circle t)

/-- One-manifolds with as many intervals and circles are diffeomorphic, compatibly with the
orientations and the components. -/
theorem exists_diffeomorph_of_areComponents {a c : ℕ} {α : Fin a → Icc (0 : ℝ) 1 → X.carrier}
    {β : Fin c → CompactOrientedCurve.circle.carrier → X.carrier}
    {α' : Fin a → Icc (0 : ℝ) 1 → Y.carrier}
    {β' : Fin c → CompactOrientedCurve.circle.carrier → Y.carrier} (H : AreComponents X α β)
    (H' : AreComponents Y α' β') :
    ∃ φ : X.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Y.carrier, X.orientation.Preserves Y.orientation φ ∧
      ∀ i t, φ (α i t) = α' i t := by
  have key : ∀ {X Y : CompactOrientedCurve} {α : Fin a → Icc (0 : ℝ) 1 → X.carrier}
      {β : Fin c → CompactOrientedCurve.circle.carrier → X.carrier}
      {α' : Fin a → Icc (0 : ℝ) 1 → Y.carrier}
      {β' : Fin c → CompactOrientedCurve.circle.carrier → Y.carrier} (H : AreComponents X α β)
      (H' : AreComponents Y α' β') (φ : X.carrier → Y.carrier) (hα : ∀ i, φ ∘ α i = α' i)
      (hβ : ∀ j, φ ∘ β j = β' j), ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ φ :=
    fun {X Y α β α' β'} H H' φ hα hβ x => by
    obtain ⟨⟨i, t⟩ | ⟨j, t⟩, rfl⟩ := H.bijective.surjective x
    · refine contMDiffAt_of_comp (p := α i) ((H.arc_isPart i).isLocalDiffeomorph t) ?_
      rw [hα i]
      exact (H'.arc_isPart i).isLocalDiffeomorph.contMDiff t
    · refine contMDiffAt_of_comp (p := β j) ((H.circle_isPart j).isLocalDiffeomorph t) ?_
      rw [hβ j]
      exact (H'.circle_isPart j).isLocalDiffeomorph.contMDiff t
  let e := Equiv.ofBijective _ H.bijective
  let e' := Equiv.ofBijective _ H'.bijective
  let φ : X.carrier ≃ Y.carrier := e.symm.trans e'
  have hα : ∀ i t, φ (α i t) = α' i t := fun i t => congrArg e' (e.symm_apply_apply (.inl (i, t)))
  have hβ : ∀ j t, φ (β j t) = β' j t := fun j t => congrArg e' (e.symm_apply_apply (.inr (j, t)))
  have hφ := key H H' φ (fun i => funext (hα i)) fun j => funext (hβ j)
  have hφ' := key H' H φ.symm (fun i => funext fun t => φ.symm_apply_eq.2 (hα i t).symm)
    fun j => funext fun t => φ.symm_apply_eq.2 (hβ j t).symm
  refine ⟨⟨φ, hφ, hφ'⟩, fun x => ?_, hα⟩
  have hd : MDifferentiable (𝓡∂ 1) (𝓡∂ 1) φ := hφ.mdifferentiable (by simp)
  obtain ⟨⟨i, t⟩ | ⟨j, t⟩, rfl⟩ := H.bijective.surjective x
  · refine ((H.arc_isPart i).preserves t).of_comp_right ?_ (hd _)
      ((H.arc_isPart i).isLocalDiffeomorph.mdifferentiable (by simp) t)
    have hc : φ ∘ α i = α' i := funext (hα i)
    exact hc ▸ (H'.arc_isPart i).preserves t
  · refine ((H.circle_isPart j).preserves t).of_comp_right ?_ (hd _)
      ((H.circle_isPart j).isLocalDiffeomorph.mdifferentiable (by simp) t)
    have hc : φ ∘ β j = β' j := funext (hβ j)
    exact hc ▸ (H'.circle_isPart j).preserves t

end Curves

variable {ι : Type*} {ks : ι → ℕ} {k : ℕ} {D : ArcDiagram ι ks k} {X : CompactOrientedCurve}
  {b : ArcEnd ι ks k → X.carrier}

/-- The wiring diagram `D` is that of the compact one-manifold `X`, whose boundary points are named
by the marked points: marked points joined by an arc of `D` are the boundary points of one
component, and the closed circles of `D` are as many as the components without boundary points.
The orientation of `X` plays no part. -/
structure IsWiringOf (D : ArcDiagram ι ks k) (X : CompactOrientedCurve)
    (b : ArcEnd ι ks k → X.carrier) : Prop where
  injective : Injective b
  range_eq : range b = (𝓡∂ 1).boundary X.carrier
  pair : ∀ x, connectedComponent (b (D.pair x)) = connectedComponent (b x)
  loops : D.loops = Nat.card {c : ConnectedComponents X.carrier //
    ∀ x, ConnectedComponents.mk (b x) ≠ c}

/-- **Every compact one-manifold has exactly one wiring diagram**, when its boundary points are
named by the marked points. -/
theorem existsUnique_isWiringOf (hb : Injective b) (hr : range b = (𝓡∂ 1).boundary X.carrier) :
    ∃! D : ArcDiagram ι ks k, D.IsWiringOf X b := by
  have key : ∀ x, ∃ y, y ≠ x ∧ connectedComponent (b y) = connectedComponent (b x) ∧
      ∀ z, z ≠ x → connectedComponent (b z) = connectedComponent (b x) → z = y := fun x => by
    obtain ⟨f, hf, hx⟩ := exists_isPart_of_isBoundaryPoint (hr.subset ⟨x, rfl⟩)
    have hc : ∀ t : Icc (0 : ℝ) 1, range f = connectedComponent (f t) := range_eq_of_isPart hf
    obtain ⟨s, t, hst, hs, ht, h⟩ : ∃ s t : Icc (0 : ℝ) 1, s ≠ t ∧ f s = b x ∧
        (𝓡∂ 1).IsBoundaryPoint (f t) ∧ ∀ u, (𝓡∂ 1).IsBoundaryPoint (f u) → u = s ∨ u = t := by
      have h0 := (isBoundaryPoint_iff_of_isPart hf 0).2 (.inl rfl)
      have h1 := (isBoundaryPoint_iff_of_isPart hf 1).2 (.inr rfl)
      have h := fun u => (isBoundaryPoint_iff_of_isPart hf u).1
      rcases hx with hx | hx
      · exact ⟨0, 1, zero_ne_one, hx, h1, h⟩
      · exact ⟨1, 0, zero_ne_one.symm, hx, h0, fun u hu => (h u hu).symm⟩
    obtain ⟨y, hy⟩ := hr.superset ht
    refine ⟨y, fun hyx => hst (hf.injective ?_), ?_, fun z hz hzx => ?_⟩
    · rw [hs, ← hy, hyx]
    · rw [hy, ← hc t, hc s, hs]
    · obtain ⟨u, hu⟩ : b z ∈ range f := by
        rw [hc s, hs, ← hzx]
        exact mem_connectedComponent
      rcases h u (hu ▸ hr.subset ⟨z, rfl⟩) with rfl | rfl
      exacts [absurd (hb (hu.symm.trans hs)) hz, hb (hu.symm.trans hy.symm)]
  choose p hp hpc hpu using key
  refine ⟨⟨p, fun x => (hpu (p x) x (hp x).symm (hpc x).symm).symm, hp, _⟩, ⟨hb, hr, hpc, rfl⟩,
    fun D h => ?_⟩
  have h1 : D.pair = p := funext fun x => hpu x _ (D.pair_ne x) (h.pair x)
  have h2 := h.loops
  clear h
  cases D
  subst h1 h2
  rfl

/-- An arc of the one-manifold with an end at a marked point has its other end at the paired marked
point. -/
theorem IsWiringOf.eq_pair (h : D.IsWiringOf X b) {f : Icc (0 : ℝ) 1 → X.carrier}
    (hf : IsPart interval X f) {x : ArcEnd ι ks k} :
    (f 0 = b x → f 1 = b (D.pair x)) ∧ (f 1 = b x → f 0 = b (D.pair x)) := by
  have key : ∀ t, f t = b x → f 0 = b (D.pair x) ∨ f 1 = b (D.pair x) := fun t ht => by
    have hr : range f = connectedComponent (f t) := range_eq_of_isPart hf t
    obtain ⟨t', ht'⟩ : b (D.pair x) ∈ range f := by
      rw [hr, ht, ← h.pair]
      exact mem_connectedComponent
    have hb : (𝓡∂ 1).IsBoundaryPoint (f t') := ht' ▸ h.range_eq.subset ⟨_, rfl⟩
    rcases (isBoundaryPoint_iff_of_isPart hf t').1 hb with rfl | rfl
    exacts [.inl ht', .inr ht']
  have hne := D.pair_ne x
  exact ⟨fun h0 => (key 0 h0).resolve_left fun h1 => hne (h.injective (h1.symm.trans h0)),
    fun h0 => (key 1 h0).resolve_right fun h1 => hne (h.injective (h1.symm.trans h0))⟩

/-- Each arc starts at exactly one of its two ends. -/
theorem IsWiringOf.startsAt_pair_iff (h : D.IsWiringOf X b) (x : ArcEnd ι ks k) :
    StartsAt X (b (D.pair x)) ↔ ¬StartsAt X (b x) := by
  constructor
  · rintro ⟨f, hf, h0⟩ hx
    have := (h.eq_pair hf).1 h0
    rw [D.pair_pair] at this
    exact not_startsAt_one hf (this ▸ hx)
  · intro hx
    obtain ⟨f, hf, h0 | h1⟩ := exists_isPart_of_isBoundaryPoint (h.range_eq.subset ⟨x, rfl⟩)
    · exact absurd ⟨f, hf, h0⟩ hx
    · exact ⟨f, hf, (h.eq_pair hf).2 h1⟩

/-- Every wiring diagram with directed arcs is that of an oriented one-manifold whose arcs have
these directions. -/
theorem exists_isWiringOf [Finite ι] (D : ArcDiagram ι ks k) (σ : ArcEnd ι ks k → Bool)
    (hσ : ∀ x, σ (D.pair x) = !σ x) :
    ∃ (X : CompactOrientedCurve) (b : ArcEnd ι ks k → X.carrier), D.IsWiringOf X b ∧
      ∀ x, σ x ↔ StartsAt X (b x) := by
  let S := {x // σ x}
  let e : S ≃ Fin (Nat.card S) := Finite.equivFin S
  obtain ⟨X, α, β, H⟩ := exists_areComponents_of_numbers (Nat.card S) D.loops
  have hp : ∀ x, ¬σ x → σ (D.pair x) := fun x h => by simp [hσ, h]
  let b : ArcEnd ι ks k → X.carrier := fun x =>
    if h : σ x then α (e ⟨x, h⟩) (0 : Icc (0 : ℝ) 1)
    else α (e ⟨D.pair x, hp x h⟩) (1 : Icc (0 : ℝ) 1)
  have b0 : ∀ s : S, b s = α (e s) (0 : Icc (0 : ℝ) 1) := fun s => dif_pos s.2
  have b1 : ∀ s : S, b (D.pair s) = α (e s) (1 : Icc (0 : ℝ) 1) := fun s => by
    have h : ¬σ (D.pair s) := by simp [hσ, s.2]
    refine (dif_neg h).trans ?_
    congr 2
    exact Subtype.ext (D.pair_pair s)
  have hc : ∀ x : ArcEnd ι ks k, (∃ s : S, x = s) ∨ ∃ s : S, x = D.pair s := fun x => by
    by_cases h : σ x
    · exact .inl ⟨⟨x, h⟩, rfl⟩
    · exact .inr ⟨⟨D.pair x, hp x h⟩, (D.pair_pair x).symm⟩
  have hr : ∀ i t, range (α i) = connectedComponent (α i t) := fun i t =>
    range_eq_of_isPart (H.arc_isPart i) t
  have hr' : ∀ j t, range (β j) = connectedComponent (β j t) := fun j t =>
    range_eq_of_isPart (H.circle_isPart j) t
  refine ⟨X, b, ⟨fun x y hxy => ?_, ?_, fun x => ?_, ?_⟩, fun x => ?_⟩
  · rcases hc x with ⟨s, rfl⟩ | ⟨s, rfl⟩ <;> rcases hc y with ⟨s', rfl⟩ | ⟨s', rfl⟩
    · rw [b0, b0] at hxy
      rw [e.injective (H.arc_injective hxy).1]
    · rw [b0, b1] at hxy
      exact absurd (H.arc_injective hxy).2 (zero_ne_one (α := Icc (0 : ℝ) 1))
    · rw [b1, b0] at hxy
      exact absurd (H.arc_injective hxy).2 (zero_ne_one (α := Icc (0 : ℝ) 1)).symm
    · rw [b1, b1] at hxy
      rw [e.injective (H.arc_injective hxy).1]
  · refine Subset.antisymm ?_ fun p hpb => ?_
    · rintro _ ⟨x, rfl⟩
      rcases hc x with ⟨s, rfl⟩ | ⟨s, rfl⟩
      · rw [b0]
        exact (isBoundaryPoint_iff_of_isPart (H.arc_isPart _) 0).2 (.inl rfl)
      · rw [b1]
        exact (isBoundaryPoint_iff_of_isPart (H.arc_isPart _) 1).2 (.inr rfl)
    · obtain ⟨⟨i, t⟩ | ⟨j, t⟩, rfl⟩ := H.bijective.surjective p
      · rcases (isBoundaryPoint_iff_of_isPart (H.arc_isPart i) t).1 hpb with rfl | rfl
        · exact ⟨e.symm i, by rw [b0, e.apply_symm_apply]; rfl⟩
        · exact ⟨D.pair (e.symm i), by rw [b1, e.apply_symm_apply]; rfl⟩
      · exact absurd hpb (H.not_isBoundaryPoint_circle j t)
  · rcases hc x with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · rw [b0, b1]
      exact (hr _ _).symm.trans (hr _ _)
    · rw [D.pair_pair, b0, b1]
      exact (hr _ _).symm.trans (hr _ _)
  · let y₀ : CompactOrientedCurve.circle.carrier := circlePoint 0
    have hb : ∀ x, ∃ i t, b x = α i t := fun x => by
      rcases hc x with ⟨s, rfl⟩ | ⟨s, rfl⟩
      exacts [⟨_, _, b0 s⟩, ⟨_, _, b1 s⟩]
    let g : Fin D.loops → {c : ConnectedComponents X.carrier //
        ∀ x, ConnectedComponents.mk (b x) ≠ c} := fun j =>
      ⟨ConnectedComponents.mk (β j y₀), fun x hx => by
        obtain ⟨i, t, ht⟩ := hb x
        have h : β j y₀ ∈ range (α i) := by
          rw [hr i t, ← ht, ConnectedComponents.coe_eq_coe.1 hx]
          exact mem_connectedComponent
        obtain ⟨t', ht'⟩ := h
        exact H.arc_ne_circle i t' j y₀ ht'⟩
    refine (Nat.card_fin _).symm.trans (Nat.card_eq_of_bijective g ⟨fun j j' hj => ?_, ?_⟩)
    · have h : β j' y₀ ∈ range (β j) := by
        rw [hr' j y₀, ConnectedComponents.coe_eq_coe.1 (congrArg Subtype.val hj)]
        exact mem_connectedComponent
      obtain ⟨t, ht⟩ := h
      exact (H.circle_injective ht).1
    · rintro ⟨c, hcb⟩
      obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
      obtain ⟨⟨i, t⟩ | ⟨j, t⟩, rfl⟩ := H.bijective.surjective p
      · refine absurd ?_ (hcb (e.symm i))
        rw [b0, e.apply_symm_apply]
        exact ConnectedComponents.coe_eq_coe.2 ((hr _ _).symm.trans (hr _ _))
      · exact ⟨j, Subtype.ext (ConnectedComponents.coe_eq_coe.2 ((hr' _ _).symm.trans (hr' _ _)))⟩
  · rcases hc x with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · exact iff_of_true s.2 ⟨α (e s), H.arc_isPart _, (b0 s).symm⟩
    · refine iff_of_false (by simp [hσ, s.2]) ?_
      rw [b1]
      exact not_startsAt_one (H.arc_isPart _)

/-- The components of a one-manifold, the intervals being named by the marked points at which they
start. -/
theorem IsWiringOf.exists_areComponents (h : D.IsWiringOf X b) {a : ℕ}
    (e : {x // StartsAt X (b x)} ≃ Fin a) :
    ∃ (α : Fin a → Icc (0 : ℝ) 1 → X.carrier)
      (β : Fin D.loops → CompactOrientedCurve.circle.carrier → X.carrier), AreComponents X α β ∧
        ∀ s, α (e s) 0 = b s ∧ α (e s) 1 = b (D.pair s) := by
  have : LocallyConnectedSpace X.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 1) X.carrier
  choose f hf h0 using fun s : {x // StartsAt X (b x)} => s.2
  have h1 : ∀ s, f s 1 = b (D.pair s) := fun s => (h.eq_pair (hf s)).1 (h0 s)
  have hr : ∀ s (t : Icc (0 : ℝ) 1), range (f s) = connectedComponent (f s t) := fun s t =>
    range_eq_of_isPart (hf s) t
  let C := {c : ConnectedComponents X.carrier // ∀ x, ConnectedComponents.mk (b x) ≠ c}
  let eC : C ≃ Fin D.loops := Finite.equivFinOfCardEq h.loops.symm
  have hC : ∀ c : C, ∃ g, IsPart CompactOrientedCurve.circle X g ∧
      range g = ConnectedComponents.mk ⁻¹' {c.1} := fun c => by
    refine (exists_isPart X c.1).resolve_left fun ⟨g, hg, hgr⟩ => ?_
    obtain ⟨x, hx⟩ : g (0 : Icc (0 : ℝ) 1) ∈ range b :=
      h.range_eq.superset ((isBoundaryPoint_iff_of_isPart hg 0).2 (.inl rfl))
    refine c.2 x ?_
    rw [hx]
    exact hgr.subset ⟨_, rfl⟩
  choose g hg hgr using hC
  have hgc : ∀ c t, ConnectedComponents.mk (g c t) = c.1 := fun c t => (hgr c).subset ⟨t, rfl⟩
  have hfc : ∀ s t, ConnectedComponents.mk (f s t) = ConnectedComponents.mk (b s) := fun s t =>
    ConnectedComponents.coe_eq_coe.2 (((hr s t).symm.trans (hr s 0)).trans (by rw [h0]))
  refine ⟨fun i => f (e.symm i), fun j => g (eC.symm j), ⟨fun i => hf _, fun j => hg _, ?_, ?_⟩,
    fun s => ?_⟩
  · refine Injective.sumElim (fun ⟨i, t⟩ ⟨i', t'⟩ hi => ?_) (fun ⟨j, t⟩ ⟨j', t'⟩ hj => ?_)
      fun ⟨i, t⟩ ⟨j, t'⟩ hij => ?_
    · have hs : e.symm i = e.symm i' := by
        have hb : b (e.symm i') ∈ range (f (e.symm i)) := by
          rw [hr _ 0, ← ConnectedComponents.coe_eq_coe', hfc, ← hfc (e.symm i') t', ← hfc _ t]
          exact congrArg ConnectedComponents.mk hi.symm
        obtain ⟨u, hu⟩ := hb
        have hub : (𝓡∂ 1).IsBoundaryPoint (f (e.symm i) u) := hu ▸ h.range_eq.subset ⟨_, rfl⟩
        rcases (isBoundaryPoint_iff_of_isPart (hf _) u).1 hub with rfl | rfl
        · exact Subtype.ext (h.injective ((h0 _).symm.trans hu))
        · exact absurd (hu ▸ (e.symm i').2) (not_startsAt_one (hf _))
      obtain rfl := e.symm.injective hs
      exact congrArg (Prod.mk i) ((hf _).injective hi)
    · obtain rfl : j = j' := eC.symm.injective (Subtype.ext
        ((hgc _ t).symm.trans ((congrArg ConnectedComponents.mk hj).trans (hgc _ t'))))
      exact congrArg (Prod.mk j) ((hg _).injective hj)
    · exact (eC.symm j).2 _ ((hfc _ t).symm.trans
        ((congrArg ConnectedComponents.mk hij).trans (hgc _ t')))
  · intro x
    by_cases hx : ∀ y, ConnectedComponents.mk (b y) ≠ ConnectedComponents.mk x
    · obtain ⟨t, ht⟩ := (hgr ⟨_, hx⟩).superset rfl
      exact ⟨.inr (eC ⟨_, hx⟩, t), by simpa using ht⟩
    · push Not at hx
      obtain ⟨y, hy⟩ := hx
      obtain ⟨s, hs⟩ : ∃ s : {x // StartsAt X (b x)},
          ConnectedComponents.mk (b s) = ConnectedComponents.mk x := by
        by_cases hst : StartsAt X (b y)
        · exact ⟨⟨y, hst⟩, hy⟩
        · exact ⟨⟨D.pair y, (h.startsAt_pair_iff y).2 hst⟩,
            (ConnectedComponents.coe_eq_coe.2 (h.pair y)).trans hy⟩
      obtain ⟨t, ht⟩ : x ∈ range (f s) := by
        rw [hr s 0, ← ConnectedComponents.coe_eq_coe', hfc, hs]
      exact ⟨.inl (e s, t), by simpa using ht⟩
  · simp [h0, h1]

/-- **An oriented wiring diagram is an oriented compact one-manifold up to diffeomorphism**: two
one-manifolds with the same wiring diagram whose arcs start at the same marked points are
diffeomorphic, compatibly with the orientations and the marked points. -/
theorem IsWiringOf.exists_diffeomorph [Finite ι] {Y : CompactOrientedCurve}
    {b' : ArcEnd ι ks k → Y.carrier} (h : D.IsWiringOf X b) (h' : D.IsWiringOf Y b')
    (hs : ∀ x, StartsAt X (b x) ↔ StartsAt Y (b' x)) :
    ∃ φ : X.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Y.carrier, X.orientation.Preserves Y.orientation φ ∧
      ∀ x, φ (b x) = b' x := by
  let e := Finite.equivFin {x // StartsAt X (b x)}
  obtain ⟨α, β, H, hα⟩ := h.exists_areComponents e
  obtain ⟨α', β', H', hα'⟩ :=
    h'.exists_areComponents ((Equiv.subtypeEquivRight hs).symm.trans e)
  obtain ⟨φ, hφ, hφα⟩ := exists_diffeomorph_of_areComponents H H'
  refine ⟨φ, hφ, fun x => ?_⟩
  by_cases hx : StartsAt X (b x)
  · have h1 := (hα ⟨x, hx⟩).1
    have h2 := (hα' ⟨x, (hs x).1 hx⟩).1
    exact (congrArg φ h1.symm).trans ((hφα _ _).trans h2)
  · have hx' := (h.startsAt_pair_iff x).2 hx
    have h1 := (hα ⟨D.pair x, hx'⟩).2
    have h2 := (hα' ⟨D.pair x, (hs _).1 hx'⟩).2
    rw [D.pair_pair] at h1 h2
    exact (congrArg φ h1.symm).trans ((hφα _ _).trans h2)

/-- **A wiring diagram is oriented by strings exactly when it is the wiring diagram of an oriented
compact one-manifold whose arcs start where the strings say.** -/
theorem isOrientedBy_iff_exists_isWiringOf [Finite ι] (ss : ι → List Bool) (s : List Bool)
    (D : ArcDiagram ι (fun i => (ss i).length) s.length) :
    D.IsOrientedBy ss s ↔ ∃ (X : CompactOrientedCurve) (b : _ → X.carrier), D.IsWiringOf X b ∧
      ∀ x, isStart ss s x ↔ StartsAt X (b x) := by
  refine ⟨fun h => exists_isWiringOf D _ h, fun ⟨X, b, h, hs⟩ x => ?_⟩
  have h1 : isStart ss s (D.pair x) ↔ ¬isStart ss s x := by
    rw [hs, hs, h.startsAt_pair_iff]
  cases hx : isStart ss s x <;> simp [hx] at h1 ⊢ <;> exact h1

end BarNatan.ArcDiagram

end
