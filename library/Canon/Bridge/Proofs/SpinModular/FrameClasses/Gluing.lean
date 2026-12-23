import Canon.Bridge.Proofs.SpinModular.FrameClasses.Matrix
import Canon.Bridge.Proofs.SpinModular.FrameClasses.Union

/-!
# Classes of frames glued from pieces with frame fields

A class with values in an abelian group on the frames over an open set, with the value `c` on
turns, that extends in exactly one such way to each of finitely many disjoint open pieces, meeting
the set in path connected sets and covering the manifold with it, comes from exactly one class of
all frames with the value `c` on turns.

## Main results

* `SpinModular.existsUnique_hasTurnValue_extension`
* `SpinModular.existsUnique_classOn_of_pieces`, `SpinModular.existsUnique_class_of_pieces`
-/

noncomputable section

open Module Set
open scoped Manifold ContDiff

namespace SpinModular

open Canon
open Canon.Skein.FrameParity (E3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {U V : Set M} {G : Type*} [AddCommGroup G] {c : G}

/-- A class with the value `c` on turns extends from the frames over an intersection to those
over a set with a field exactly once if its values along the field extend exactly once. -/
theorem existsUnique_hasTurnValue_extension (hc : c + c = 0) (e : C(↥V, PositiveFrames o 3))
    (he : ∀ x, PositiveFrames.foot o 3 (e x) = x)
    (u₀ : singularHomology 1 ↥(framesOver o U) →+ G) (hu₀ : HasTurnValue c u₀)
    (hβ : ∃! β : singularHomology 1 ↥V →+ G,
      restrictHom (inter_subset_right (s := U)) β = u₀.comp (singularHomologyMap 1
        ((ContinuousMap.inclusion (preimage_mono inter_subset_left)).comp
          (fieldLift (e.comp (ContinuousMap.inclusion inter_subset_right)) fun _ => he _)))) :
    ∃! u : singularHomology 1 ↥(framesOver o V) →+ G, HasTurnValue c u ∧
      restrictHom (inter_subset_right (s := framesOver o U)) u =
        restrictHom inter_subset_left u₀ := by
  let e' : C(↥(U ∩ V), PositiveFrames o 3) :=
    e.comp (ContinuousMap.inclusion inter_subset_right)
  have he' : ∀ x, PositiveFrames.foot o 3 (e' x) = x := fun x => he _
  have hside : ∀ {T : Set (PositiveFrames o 3)} (h : framesOver o (U ∩ V) ⊆ T)
      (w : singularHomology 1 ↥T →+ G) (d : C(Circle, ↥(U ∩ V))),
      restrictHom h w (closedCurveClass ((fieldLift e' he').comp d)) =
        w (closedCurveClass (((ContinuousMap.inclusion h).comp (fieldLift e' he')).comp d)) :=
    fun h w d => restrictHom_closedCurveClass h w _
  obtain ⟨β, hβ, huniq⟩ := hβ
  obtain ⟨u, ⟨hu, hud⟩, huu⟩ := existsUnique_hasTurnValue_of_field hc e he β
  refine ⟨u, ⟨hu, ?_⟩, fun v hv => huu v ⟨hv.1, fun d => ?_⟩⟩
  · refine HasTurnValue.ext_of_field hc (W := U ∩ V) (hu.restrictHom _) (hu₀.restrictHom _) e' he'
      fun d => ?_
    refine ((hside _ u d).trans
      (hud ((ContinuousMap.inclusion inter_subset_right).comp d))).trans
        (Eq.trans ?_ (hside _ u₀ d).symm)
    have h := DFunLike.congr_fun hβ (closedCurveClass d)
    rw [restrictHom_closedCurveClass, AddMonoidHom.comp_apply,
      singularHomologyMap_closedCurveClass] at h
    exact h
  · have hres : restrictHom (inter_subset_right (s := U))
        (v.comp (singularHomologyMap 1 (fieldLift e he))) = u₀.comp (singularHomologyMap 1
          ((ContinuousMap.inclusion (preimage_mono inter_subset_left)).comp
            (fieldLift e' he'))) :=
      addMonoidHom_ext_closedCurveClass fun d => by
        rw [restrictHom_closedCurveClass, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
          singularHomologyMap_closedCurveClass, singularHomologyMap_closedCurveClass]
        exact (hside _ v d).symm.trans
          ((DFunLike.congr_fun hv.2 _).trans (hside _ u₀ d))
    rw [← huniq _ hres, AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass]

/-- A class with the value `c` on turns over a set that covers an open set `Y` with pairwise
disjoint open pieces and extends uniquely to each piece gives exactly one class of the frames over
`Y` with the value `c` on turns. -/
theorem existsUnique_classOn_of_pieces {ι : Type*} [Finite ι] {P : ι → Set M} {Y : Set M}
    (hU : IsOpen U) (hP : ∀ a, IsOpen (P a)) (hdisj : Pairwise fun a b => Disjoint (P a) (P b))
    (hY : Y = U ∪ ⋃ a, P a) (e : C(U, PositiveFrames o 3))
    (he : ∀ x, PositiveFrames.foot o 3 (e x) = x) (hconn : ∀ a, IsPathConnected (U ∩ P a))
    (u₀ : singularHomology 1 ↥(framesOver o U) →+ G) (hu₀ : HasTurnValue c u₀)
    (hpiece : ∀ a, ∃! u : singularHomology 1 ↥(framesOver o (P a)) →+ G, HasTurnValue c u ∧
      restrictHom (inter_subset_right (s := framesOver o U)) u = restrictHom inter_subset_left u₀) :
    ∃! s : singularHomology 1 ↥(framesOver o Y) →+ G, HasTurnValue c s ∧
      restrictHom (show framesOver o U ⊆ framesOver o Y from
        preimage_mono (hY ▸ subset_union_left)) s = u₀ := by
  classical
  have := Fintype.ofFinite ι
  let S : Finset ι → Set (PositiveFrames o 3) := fun k =>
    framesOver o U ∪ ⋃ a ∈ k, framesOver o (P a)
  have hS : ∀ k, framesOver o U ⊆ S k := fun k => subset_union_left
  have hSo : ∀ k, IsOpen (S k) := fun k =>
    (hU.preimage (PositiveFrames.foot o 3).continuous).union
      (isOpen_biUnion fun a _ => (hP a).preimage (PositiveFrames.foot o 3).continuous)
  have main : ∀ k : Finset ι, ∃! w : singularHomology 1 ↥(S k) →+ G,
      HasTurnValue c w ∧ restrictHom (hS k) w = u₀ := by
    intro k
    induction k using Finset.induction_on with
    | empty =>
      have h : S ∅ ⊆ framesOver o U := by simp [S]
      refine ⟨restrictHom h u₀, ⟨hu₀.restrictHom h, ?_⟩, fun w hw => ?_⟩
      · rw [restrictHom_restrictHom]
        exact AddMonoidHom.ext fun x => congrArg u₀ (singularHomologyMap_id x)
      · rw [← hw.2, restrictHom_restrictHom]
        exact AddMonoidHom.ext fun x => (congrArg w (singularHomologyMap_id x)).symm
    | insert a k hak ih =>
      obtain ⟨w, ⟨hw, hwu⟩, hwuniq⟩ := ih
      obtain ⟨v, ⟨hv, hvu⟩, hvuniq⟩ := hpiece a
      have hC : S k ∪ framesOver o (P a) = S (insert a k) := by
        ext f
        simp [S, or_left_comm, or_comm]
      have hI : S k ∩ framesOver o (P a) = framesOver o U ∩ framesOver o (P a) := by
        refine Subset.antisymm (fun f hf => ⟨?_, hf.2⟩) fun f hf => ⟨hS k hf.1, hf.2⟩
        rcases hf.1 with h | h
        · exact h
        · obtain ⟨b, hb, hfb⟩ := mem_iUnion₂.1 h
          exact absurd hf.2 fun h => (hdisj (fun hab : b = a => hak (hab ▸ hb))).le_bot ⟨hfb, h⟩
      have hIc : IsPathConnected (S k ∩ framesOver o (P a)) := by
        rw [hI]
        exact isPathConnected_frames (hconn a)
          (e.comp (ContinuousMap.inclusion inter_subset_left)) fun x => he _
      have hagree : restrictHom inter_subset_left w =
          restrictHom (inter_subset_right (s := S k) (t := framesOver o (P a))) v := by
        have e1 := restrictHom_restrictHom hI.le (inter_subset_left (s := framesOver o U)) u₀
        have e2 := restrictHom_restrictHom hI.le (inter_subset_right (s := framesOver o U)) v
        rw [hvu] at e2
        rw [e1] at e2
        rw [← e2, ← hwu, restrictHom_restrictHom]
      obtain ⟨x, ⟨hxw, hxv⟩, hxuniq⟩ := existsUnique_hom_union (hSo k)
        ((hP a).preimage (PositiveFrames.foot o 3).continuous) hC hIc w v hagree
      have hxc : HasTurnValue c x := fun γ hγ => by
        obtain ⟨p, hp⟩ := hγ.foot_const
        have hfoot : ∀ z, PositiveFrames.foot o 3 (γ z).1 = p := fun z => DFunLike.congr_fun hp z
        have hsub : ∀ T : Set M, p ∈ T → ∀ z, (γ z).1 ∈ framesOver o T := fun T hT z => by
          show PositiveFrames.foot o 3 (γ z).1 ∈ T
          rw [hfoot]
          exact hT
        by_cases hpa : p ∈ P a
        · refine Eq.trans ?_ (hv ⟨fun z => ⟨(γ z).1, hsub _ hpa z⟩, by fun_prop⟩ hγ)
          rw [← hxv, restrictHom_closedCurveClass]
          rfl
        · have hmem : ∀ z, (γ z).1 ∈ S k := fun z => by
            have h := (Set.ext_iff.1 hC _).2 (γ z).2
            refine h.resolve_right fun h => hpa ?_
            rw [← hfoot z]
            exact h
          refine Eq.trans ?_ (hw ⟨fun z => ⟨(γ z).1, hmem z⟩, by fun_prop⟩ hγ)
          rw [← hxw, restrictHom_closedCurveClass]
          rfl
      refine ⟨x, ⟨hxc, ?_⟩, fun y hy => hxuniq y ⟨hwuniq _ ⟨hy.1.restrictHom _, ?_⟩,
        hvuniq _ ⟨hy.1.restrictHom _, ?_⟩⟩⟩
      · rw [← hwu, ← hxw, restrictHom_restrictHom]
      · rw [restrictHom_restrictHom]
        exact hy.2
      · rw [restrictHom_restrictHom, ← hy.2, restrictHom_restrictHom]
  have hYS : framesOver o Y = S Finset.univ := by
    ext f
    simp [S, hY, framesOver]
  have key : ∀ {T : Set (PositiveFrames o 3)} (h : framesOver o U ⊆ T), T = S Finset.univ →
      ∃! w : singularHomology 1 ↥T →+ G, HasTurnValue c w ∧ restrictHom h w = u₀ := by
    rintro T h rfl
    exact main Finset.univ
  exact key _ hYS

/-- A class with the value `c` on turns over a set that covers the manifold with pairwise
disjoint open pieces and extends uniquely to each piece gives exactly one class of all frames
with the value `c` on turns. -/
theorem existsUnique_class_of_pieces {ι : Type*} [Finite ι] {P : ι → Set M} (hU : IsOpen U)
    (hP : ∀ a, IsOpen (P a)) (hdisj : Pairwise fun a b => Disjoint (P a) (P b))
    (hcover : ∀ x, x ∈ U ∨ ∃ a, x ∈ P a) (e : C(U, PositiveFrames o 3))
    (he : ∀ x, PositiveFrames.foot o 3 (e x) = x) (hconn : ∀ a, IsPathConnected (U ∩ P a))
    (u₀ : singularHomology 1 ↥(framesOver o U) →+ G) (hu₀ : HasTurnValue c u₀)
    (hpiece : ∀ a, ∃! u : singularHomology 1 ↥(framesOver o (P a)) →+ G, HasTurnValue c u ∧
      restrictHom (inter_subset_right (s := framesOver o U)) u = restrictHom inter_subset_left u₀) :
    ∃! s : singularHomology 1 (PositiveFrames o 3) →+ G,
      (∀ γ : C(Circle, PositiveFrames o 3), IsPlaneTurn γ → s (closedCurveClass γ) = c) ∧
        s.comp (singularHomologyMap 1 (subtypeInclusion (framesOver o U))) = u₀ := by
  have hY : (univ : Set M) = U ∪ ⋃ a, P a :=
    (eq_univ_of_forall fun x => (hcover x).imp id mem_iUnion.2).symm
  obtain ⟨w, ⟨hw, hwu⟩, huniq⟩ :=
    existsUnique_classOn_of_pieces hU hP hdisj hY e he hconn u₀ hu₀ hpiece
  let j : C(PositiveFrames o 3, ↥(framesOver o (univ : Set M))) :=
    ⟨fun f => ⟨f, mem_univ _⟩, continuous_id.subtype_mk _⟩
  refine ⟨w.comp (singularHomologyMap 1 j), ⟨fun γ hγ => ?_, ?_⟩, fun s hs => ?_⟩
  · rw [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass]
    exact hw _ hγ
  · refine AddMonoidHom.ext fun x => ?_
    rw [← hwu]
    simp only [restrictHom, AddMonoidHom.comp_apply, ← singularHomologyMap_comp]
    rfl
  · have := huniq (s.comp (singularHomologyMap 1 (subtypeInclusion _)))
      ⟨hasTurnValue_comp_subtypeInclusion hs.1 _, by
        rw [← hs.2]
        refine AddMonoidHom.ext fun x => ?_
        simp only [restrictHom, AddMonoidHom.comp_apply, ← singularHomologyMap_comp]
        rfl⟩
    rw [← this]
    refine AddMonoidHom.ext fun x => ?_
    simp only [AddMonoidHom.comp_apply, ← singularHomologyMap_comp]
    exact (congrArg s (singularHomologyMap_id x)).symm

end SpinModular

end
