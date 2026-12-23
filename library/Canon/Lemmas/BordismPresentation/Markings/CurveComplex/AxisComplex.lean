/-
The flag complex of the graph of simple axes is simply connected.
-/
import Canon.Lemmas.BordismPresentation.Markings.CompatibleTriples
import Canon.Lemmas.BordismPresentation.Markings.CurveComplex.ArcGraph
import Canon.Lemmas.Surface.CurveGraph.AxisGraphHyperbolic

/-!
# The complex of simple axes

The axes avoided by two compatible arcs form a cone.  So an arc gives an axis and a compatible pair
a walk of length two, and a walk of arcs which avoid one axis is carried to a walk through that
axis.  In particular a triangle of arcs with a common axis is carried to a null loop.  So loops of
axes come from loops of arcs and are null.

## Main results

* `BordismPresentation.AxisComplex.isSimplyConnectedWith`: for `3 g + n ≥ 6`, `n > 0`, the flag
  complex of the graph of simple axes is simply connected.
-/

open scoped MatrixGroups
open FareySet FareySet.Modular Surface SimpleGraph

namespace BordismPresentation.AxisComplex

open FlagWalks CurveComplex

variable {Γ : Subgroup SL(2, ℤ)}

/-- The choices from which loops of arcs give loops of axes. -/
structure Retraction (Γ : Subgroup SL(2, ℤ)) where
  /-- The class of an arc. -/
  point : ArcOrbit Cusp (deckGroup Γ) → AxisClass Γ
  /-- The class of a compatible pair. -/
  mid : ArcOrbit Cusp (deckGroup Γ) → ArcOrbit Cusp (deckGroup Γ) → AxisClass Γ
  /-- The arc avoids its class, which is near all others it avoids. -/
  point_spec : ∀ a, ArcAvoids a (point a) ∧ ∀ d, ArcAvoids a d → Near (axisGraph Γ) (point a) d
  /-- A pair avoids its class, which is near all others both avoid. -/
  mid_spec : ∀ a b, ArcOrbit.Compatible a b → ArcAvoids a (mid a b) ∧ ArcAvoids b (mid a b) ∧
    ∀ d, ArcAvoids a d → ArcAvoids b d → Near (axisGraph Γ) (mid a b) d

namespace Retraction

variable (R : Retraction Γ)

/-- The class of an arc is near every class it avoids. -/
theorem near_point {a : ArcOrbit Cusp (deckGroup Γ)} {d : AxisClass Γ} (h : ArcAvoids a d) :
    Near (axisGraph Γ) (R.point a) d :=
  (R.point_spec a).2 d h

/-- The class of a pair is near the classes of both arcs. -/
theorem near_point_mid {a b : ArcOrbit Cusp (deckGroup Γ)} (h : ArcOrbit.Compatible a b) :
    Near (axisGraph Γ) (R.point a) (R.mid a b) ∧ Near (axisGraph Γ) (R.mid a b) (R.point b) :=
  ⟨R.near_point (R.mid_spec a b h).1, (R.near_point (R.mid_spec a b h).2.1).symm⟩

/-- The walk of two steps over a compatible pair. -/
noncomputable def edgeWalk (a b : ArcOrbit Cusp (deckGroup Γ)) (h : ArcOrbit.Compatible a b) :
    (axisGraph Γ).Walk (R.point a) (R.point b) :=
  (stepWalk (R.near_point_mid h).1).append (stepWalk (R.near_point_mid h).2)

/-- The walk over a pair passes through any class both avoid. -/
theorem edgeWalk_through {a b : ArcOrbit Cusp (deckGroup Γ)} (h : ArcOrbit.Compatible a b)
    {d : AxisClass Γ} (ha : ArcAvoids a d) (hb : ArcAvoids b d) :
    WalkHomotopic (triangleCells (axisGraph Γ)) (R.edgeWalk a b h)
      ((stepWalk (R.near_point ha)).append (stepWalk (R.near_point hb).symm)) := by
  obtain ⟨h1, h2⟩ := R.near_point_mid h
  have hm : Near (axisGraph Γ) (R.mid a b) d := (R.mid_spec a b h).2.2 d ha hb
  have k1 := ((stepWalk_comp hm (R.near_point hb).symm h2).symm).append_left (stepWalk h1)
  refine k1.trans ?_
  rw [Walk.append_assoc]
  exact (stepWalk_comp h1 hm (R.near_point ha)).append_right _

/-- The walk over a pair and the walk back are null. -/
theorem edgeWalk_back {a b : ArcOrbit Cusp (deckGroup Γ)} (h : ArcOrbit.Compatible a b)
    (h' : ArcOrbit.Compatible b a) :
    WalkHomotopic (triangleCells (axisGraph Γ)) ((R.edgeWalk a b h).append (R.edgeWalk b a h'))
      .nil := by
  obtain ⟨ha, hb, -⟩ := R.mid_spec a b h
  refine ((R.edgeWalk_through h ha hb).append (R.edgeWalk_through h' hb ha)).trans ?_
  have k1 := (stepWalk_back (R.near_point hb).symm (R.near_point hb)).append_right
    (stepWalk (R.near_point ha).symm)
  rw [Walk.nil_append] at k1
  have k2 := k1.append_left (stepWalk (R.near_point ha))
  simp only [← Walk.append_assoc] at k2 ⊢
  exact k2.trans (stepWalk_back _ _)

end Retraction

variable (h : IsModularSurfaceGroup Γ) {g n : ℕ}
  (hidx : Γ.index = 6 * (2 * g + n - 2)) (hn : 0 < n) (hgn : 6 ≤ 3 * g + n)
  (horbits : Nat.card (CuspOrbit Cusp (deckGroup Γ)) = n)

include h hidx hn hgn in
/-- The choices exist. -/
theorem nonempty_retraction : Nonempty (Retraction Γ) := by
  have := h.isFareyAction
  choose pt h1 h2 h3 using fun a =>
    exists_axis_of_compatible h hidx hn hgn (ArcOrbit.compatible_self a)
  classical
  have hmid : ∀ a b : ArcOrbit Cusp (deckGroup Γ), ∃ c, ArcOrbit.Compatible a b →
      ArcAvoids a c ∧ ArcAvoids b c ∧
        ∀ d, ArcAvoids a d → ArcAvoids b d → Near (axisGraph Γ) c d := fun a b => by
    by_cases hab : ArcOrbit.Compatible a b
    · obtain ⟨c, hc⟩ := exists_axis_of_compatible h hidx hn hgn hab
      exact ⟨c, fun _ => hc⟩
    · exact ⟨pt a, fun k => absurd k hab⟩
  choose md hmd using hmid
  exact ⟨⟨pt, md, fun a => ⟨h1 a, fun d hd => h3 a d hd hd⟩, hmd⟩⟩

/-- The walk of axes under a walk of arcs. -/
noncomputable def Retraction.image [IsFareyAction (deckGroup Γ) Cusp] (R : Retraction Γ)
    {a b : ArcOrbit Cusp (deckGroup Γ)} (q : (arcGraph (deckGroup Γ) Cusp).Walk a b) :
    (axisGraph Γ).Walk (R.point a) (R.point b) :=
  mapWalk R.point (fun x y hxy => R.edgeWalk x y (ArcComplex.compatible_of_near (.inr hxy))) q

/-- A walk of arcs avoiding one class is carried to the walk through it. -/
theorem Retraction.image_through [IsFareyAction (deckGroup Γ) Cusp] (R : Retraction Γ)
    {d : AxisClass Γ} : ∀ {a b : ArcOrbit Cusp (deckGroup Γ)}
      (q : (arcGraph (deckGroup Γ) Cusp).Walk a b), (∀ x ∈ q.support, ArcAvoids x d) →
      ∀ (ha : ArcAvoids a d) (hb : ArcAvoids b d),
      WalkHomotopic (triangleCells (axisGraph Γ)) (R.image q)
        ((stepWalk (R.near_point ha)).append (stepWalk (R.near_point hb).symm))
  | _, _, .nil, _, ha, _ => (stepWalk_back _ _).symm
  | _, _, @Walk.cons _ _ a b c hxy q, hq, ha, hc => by
    have hb : ArcAvoids b d := hq b (List.mem_cons_of_mem _ q.start_mem_support)
    refine ((R.edgeWalk_through _ ha hb).append
      (image_through R q (fun x hx => hq x (List.mem_cons_of_mem _ hx)) hb hc)).trans ?_
    have k1 := (stepWalk_back (R.near_point hb).symm (R.near_point hb)).append_right
      (stepWalk (R.near_point hc).symm)
    rw [Walk.nil_append] at k1
    have k2 := k1.append_left (stepWalk (R.near_point ha))
    simp only [← Walk.append_assoc] at k2 ⊢
    exact k2

include h in
/-- Two arcs avoiding a class are joined by arcs avoiding it. -/
theorem exists_walk_avoiding {d : AxisClass Γ} {a b : ArcOrbit Cusp (deckGroup Γ)}
    (ha : ArcAvoids a d) (hb : ArcAvoids b d) :
    ∃ q : (arcGraph (deckGroup Γ) Cusp).Walk a b, ∀ x ∈ q.support, ArcAvoids x d := by
  have := h.isFareyAction
  exact ArcComplex.exists_walk_avoiding (modularPlacement Γ) isInnerPair_cusp
    (fun s t _ _ => h.finite_cr_smul s t) {x | ArcAvoids x d}
    (fun _ hx _ hy _ hf => arcAvoids_of_mem_unicornSet _ hx hy hf) ha hb

include h in
/-- Every walk of axes comes from a walk of arcs. -/
theorem exists_image [IsFareyAction (deckGroup Γ) Cusp] (R : Retraction Γ) :
    ∀ {u w : AxisClass Γ} (p : (axisGraph Γ).Walk u w) {a b : ArcOrbit Cusp (deckGroup Γ)}
      (ha : ArcAvoids a u) (hb : ArcAvoids b w),
      ∃ q : (arcGraph (deckGroup Γ) Cusp).Walk a b,
        WalkHomotopic (triangleCells (axisGraph Γ)) (R.image q)
          (((stepWalk (R.near_point ha)).append p).append (stepWalk (R.near_point hb).symm))
  | _, _, .nil, a, b, ha, hb => by
    obtain ⟨q, hq⟩ := exists_walk_avoiding h ha hb
    refine ⟨q, ?_⟩
    rw [Walk.append_nil]
    exact R.image_through q hq ha hb
  | _, _, @Walk.cons _ _ u x w hux p, a, b, ha, hb => by
    obtain ⟨k, hku, hkx⟩ := exists_arcAvoids_of_adj h hux
    obtain ⟨q₁, hq₁⟩ := exists_walk_avoiding h ha hku
    obtain ⟨q₂, hq₂⟩ := exists_image R p hkx hb
    refine ⟨q₁.append q₂, ?_⟩
    have e : R.image (q₁.append q₂) = (R.image q₁).append (R.image q₂) := mapWalk_append _ _ _ _
    rw [e, cons_eq_stepWalk hux (.inr hux)]
    refine ((R.image_through q₁ hq₁ ha hku).append hq₂).trans ?_
    have k1 := ((stepWalk_comp (R.near_point hku).symm (R.near_point hkx) (.inr hux)).append_right
      (p.append (stepWalk (R.near_point hb).symm))).append_left (stepWalk (R.near_point ha))
    simp only [← Walk.append_assoc] at k1 ⊢
    exact k1

include h hidx hn hgn horbits in
/-- **The complex of simple axes is simply connected** on a surface of genus `g` with `n`
punctures, `n > 0` and `3 g + n ≥ 6`. -/
theorem isSimplyConnectedWith :
    (axisGraph Γ).IsSimplyConnectedWith (triangleCells (axisGraph Γ)) := by
  have := h.isFareyAction
  obtain ⟨R⟩ := nonempty_retraction h hidx hn hgn
  obtain ⟨q₀, -⟩ := exists_arcAvoids_all (S := (∅ : Set (AxisClass Γ))) (s := (infty, ofRat 0)) h
    Development.infty_ne_ofRat_zero fun c hc => hc.elim
  have : Nonempty (ArcOrbit Cusp (deckGroup Γ)) := ⟨q₀⟩
  have hfin : ∀ s t : Cusp × Cusp, IsSimplePair (deckGroup Γ) s(s.1, s.2) →
      IsSimplePair (deckGroup Γ) s(t.1, t.2) → {g : deckGroup Γ | Cr s (g • t)}.Finite :=
    fun s t _ _ => h.finite_cr_smul s t
  refine ⟨?_, fun u p => ?_⟩
  · have : Nonempty (AxisClass Γ) := ⟨R.point q₀⟩
    refine ⟨fun u w => ?_⟩
    obtain ⟨a, ha⟩ := exists_arcAvoids h u
    obtain ⟨b, hb⟩ := exists_arcAvoids h w
    obtain ⟨q⟩ := Placement.arcGraph_connected isInnerPair_cusp hfin (modularPlacement Γ) a b
    exact ⟨((stepWalk (R.near_point ha).symm).append (R.image q)).append
      (stepWalk (R.near_point hb))⟩
  obtain ⟨a, ha⟩ := exists_arcAvoids h u
  obtain ⟨q, hq⟩ := exists_image h R p ha ha
  have hrev : ∀ x y (hxy : (arcGraph (deckGroup Γ) Cusp).Adj x y),
      WalkHomotopic (triangleCells (axisGraph Γ))
        ((R.edgeWalk x y (ArcComplex.compatible_of_near (.inr hxy))).append
          (R.edgeWalk y x (ArcComplex.compatible_of_near (.inr hxy.symm)))) .nil :=
    fun x y _ => R.edgeWalk_back _ _
  have h0 : WalkHomotopic (triangleCells (axisGraph Γ)) (R.image q) .nil := by
    refine WalkHomotopic.mapWalk R.point _ hrev (fun x c hc => ?_)
      (ArcComplex.walkHomotopic_nil (modularPlacement Γ) isInnerPair_cusp hfin q)
    match c, hc with
    | .cons h1 (.cons h2 (.cons h3 .nil)), _ =>
      refine WalkHomotopic.mapWalk R.point _ hrev (fun y r hr => ?_)
        (triangle_null h hidx hn hgn horbits h1 h2 h3)
      obtain ⟨-, d, hd⟩ := hr
      exact (R.image_through r hd (hd y r.start_mem_support) (hd y r.start_mem_support)).trans
        (stepWalk_back _ _)
    | .nil, hc => simp [triangleCells] at hc
    | .cons _ .nil, hc => simp [triangleCells] at hc
    | .cons _ (.cons _ .nil), hc => simp [triangleCells] at hc
    | .cons _ (.cons _ (.cons _ (.cons _ _))), hc => simp [triangleCells] at hc
  have h1 := hq.symm.trans h0
  have h2 := (h1.append_left (stepWalk (R.near_point ha).symm)).append_right
    (stepWalk (R.near_point ha))
  rw [Walk.append_nil] at h2
  have h3 := (((stepWalk_back (R.near_point ha).symm (R.near_point ha)).append_right p).append
    (stepWalk_back (R.near_point ha).symm (R.near_point ha))).symm
  rw [Walk.nil_append, Walk.append_nil] at h3
  simp only [← Walk.append_assoc] at h2 h3
  exact h3.trans (h2.trans (by
    simpa only [← Walk.append_assoc] using stepWalk_back (R.near_point ha).symm (R.near_point ha)))

end BordismPresentation.AxisComplex
