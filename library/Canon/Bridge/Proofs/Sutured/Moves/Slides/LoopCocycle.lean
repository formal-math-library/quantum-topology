/-
A local cocycle of a surface which only null-homotopic closed curves follow periodically.
-/
import Canon.Lemmas.Covering.LocalCocycleTransport
import Canon.Lemmas.EilenbergMacLane.Filling
import Canon.Other.Proofs.Lemmas.Manifold.Surface.NullhomotopicCurve
import Canon.Other.Proofs.Lemmas.Topology.CircleMapLoop
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Detecting null-homotopy by a cocycle

On a surface the loops at all points together give a group, the product of the fundamental
groups, and short paths closed up by chosen paths from the base points give a local cocycle with
values in it.  A closed curve along which its values can be carried periodically is
null-homotopic, so if it is simple it bounds an embedded disc.

## Main results

* `Sutured.Slides.exists_nullDetecting`: the cocycle.
* `Sutured.Slides.exists_isDiscMap_of_nullhomotopic`: the disc.
-/

open Set Filter Topology Function Canon IsLocalCocycle
open scoped unitInterval

noncomputable section

namespace Sutured.Slides

variable {Y : Type} [TopologicalSpace Y]

/-- The loop at `z` which runs out along `p`, along `q` and back along `p'`. -/
private def closeUp {z a b : Y} (p : Path.Homotopic.Quotient z a) (q : Path.Homotopic.Quotient a b)
    (p' : Path.Homotopic.Quotient z b) : FundamentalGroup Y z :=
  FundamentalGroup.fromPath ((p.trans q).trans p'.symm)

/-- Closed up paths compose, the right factor running first. -/
private theorem closeUp_trans {z a b c : Y} (pa : Path.Homotopic.Quotient z a)
    (pb : Path.Homotopic.Quotient z b) (pc : Path.Homotopic.Quotient z c)
    (q : Path.Homotopic.Quotient a b) (q' : Path.Homotopic.Quotient b c) :
    closeUp pb q' pc * closeUp pa q pb = closeUp pa (q.trans q') pc := by
  show ((pa.trans q).trans pb.symm).trans ((pb.trans q').trans pc.symm) =
    (pa.trans (q.trans q')).trans pc.symm
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc pb.symm pb, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

/-- A path closed up along itself is trivial. -/
private theorem closeUp_refl {z a : Y} (p : Path.Homotopic.Quotient z a) :
    closeUp p (Path.Homotopic.Quotient.refl a) p = 1 := by
  show (p.trans (Path.Homotopic.Quotient.refl a)).trans p.symm = Path.Homotopic.Quotient.refl z
  rw [Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.trans_symm]

/-- Closing up is injective. -/
private theorem closeUp_injective {z a b : Y} {p : Path.Homotopic.Quotient z a}
    {q q' : Path.Homotopic.Quotient a b} {p' : Path.Homotopic.Quotient z b}
    (h : closeUp p q p' = closeUp p q' p') : q = q' := by
  have h' := congrArg (fun r => (p.symm.trans r).trans p')
    (show (p.trans q).trans p'.symm = (p.trans q').trans p'.symm from h)
  simpa [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    ← Path.Homotopic.Quotient.trans_assoc p.symm p] using h'

/-- In a surface the classes of short paths make a local cocycle with values in a group, and a
closed curve followed periodically is null-homotopic. -/
theorem exists_nullDetecting (hY : HasPlaneCharts Y) :
    ∃ (G : Type) (_ : Group G) (ψ : Y → Y → G), IsLocalCocycle ψ ∧
      ∀ F : C(Circle, Y),
        (∃ ν : ℝ → G, Follows ψ (fun t => F (Circle.exp (2 * Real.pi * t))) ν ∧ Periodic ν 1) →
          F.Nullhomotopic := by
  classical
  have := hY.locallyPathConnectedSpace
  choose N hN hnull using hY.exists_nhds_loops_nullhomotopic
  set W : Y → Set Y := fun x => pathComponentIn (N x) x
  have hWn : ∀ x, W x ∈ 𝓝 x := fun x => pathComponentIn_mem_nhds (hN x)
  have hWN : ∀ x, W x ⊆ N x := fun x => pathComponentIn_subset
  have hWp : ∀ x, IsPathConnected (W x) := fun x =>
    isPathConnected_pathComponentIn (mem_of_mem_nhds (hN x))
  -- paths inside one small set are homotopic
  have huniq : ∀ (x : Y) {a b : Y} (p q : Path a b), range p ⊆ N x → range q ⊆ N x →
      Path.Homotopic.Quotient.mk p = Path.Homotopic.Quotient.mk q := fun x a b p q hp hq => by
    have h := hnull x a (p.trans q.symm) (by
      rw [Path.trans_range, Path.symm_range]; exact union_subset hp hq)
    have h' := congrArg (fun r => Path.Homotopic.Quotient.trans r (Path.Homotopic.Quotient.mk q))
      (Path.Homotopic.Quotient.eq.2 h)
    simpa [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans] using h'
  have hsmall : ∀ x y, y ∈ W x → ∃ p : Path x y, range p ⊆ N x := fun x y hy => by
    obtain ⟨p, hp⟩ := (hWp x).joinedIn x (mem_of_mem_nhds (hWn x)) y hy
    exact ⟨p, range_subset_iff.2 fun t => hWN x (hp t)⟩
  choose s hs using hsmall
  -- the value at a base point
  let P : ∀ {z x : Y}, Joined z x → Path.Homotopic.Quotient z x := fun h =>
    Path.Homotopic.Quotient.mk h.somePath
  let ψ : Y → Y → ∀ z : Y, FundamentalGroup Y z := fun x y z =>
    if h : y ∈ W x ∧ Joined z x ∧ Joined z y then
      closeUp (P h.2.2) (Path.Homotopic.Quotient.mk (s x y h.1)).symm (P h.2.1)
    else 1
  have hψ : ∀ {x y z : Y}, y ∈ W x → ∀ (hx : Joined z x) (hzy : Joined z y) (p : Path x y),
      range p ⊆ N x → ψ x y z = closeUp (P hzy) (Path.Homotopic.Quotient.mk p).symm (P hx) :=
    fun {x y z} hy hx hzy p hp => by
      simp only [ψ, dif_pos (show y ∈ W x ∧ Joined z x ∧ Joined z y from ⟨hy, hx, hzy⟩)]
      rw [huniq x (s x y hy) p (hs x y hy) hp]
  have hψ1 : ∀ {x y z : Y}, ¬Joined z x → ψ x y z = 1 := fun {x y z} h =>
    dif_neg fun h' => h h'.2.1
  refine ⟨∀ z : Y, FundamentalGroup Y z, inferInstance, ψ, ⟨fun x => funext fun z => ?_,
    fun x => ?_⟩, fun F => ?_⟩
  · by_cases hx : Joined z x
    · rw [hψ (mem_of_mem_nhds (hWn x)) hx hx (Path.refl x) (by
        simpa [Path.refl_range] using mem_of_mem_nhds (hN x)), Path.Homotopic.Quotient.mk_refl,
        show (Path.Homotopic.Quotient.refl x).symm = Path.Homotopic.Quotient.refl x from
          (congrArg Path.Homotopic.Quotient.mk Path.refl_symm : _)]
      exact closeUp_refl _
    · exact hψ1 hx
  · filter_upwards [hWn x, eventually_eventually_nhds.2 (hWn x)] with y hy hyev
    have hV : pathComponentIn (W x ∩ W y) y ∈ 𝓝 y :=
      pathComponentIn_mem_nhds (inter_mem hyev (hWn y))
    filter_upwards [hV] with c hc
    funext z
    show ψ x c z = ψ x y z * ψ y c z
    have hcW : c ∈ W x ∩ W y := pathComponentIn_subset hc
    by_cases hx : Joined z x
    · obtain ⟨w, hw⟩ := hc
      have hwW : range w ⊆ W x ∩ W y := range_subset_iff.2 hw
      have hzy : Joined z y := hx.trans ⟨s x y hy⟩
      rw [hψ hcW.1 hx (hzy.trans ⟨w⟩) ((s x y hy).trans w) (by
          rw [Path.trans_range]
          exact union_subset (hs x y hy) ((hwW.trans inter_subset_left).trans (hWN x))),
        hψ hy hx hzy (s x y hy) (hs x y hy),
        hψ hcW.2 hzy (hzy.trans ⟨w⟩) w ((hwW.trans inter_subset_right).trans (hWN y)),
        closeUp_trans, ← Path.Homotopic.Quotient.mk_symm, Path.trans_symm,
        Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.mk_symm]
    · have hy' : ¬Joined z y := fun h => hx (h.trans (Joined.symm ⟨s x y hy⟩))
      rw [hψ1 hx, hψ1 hx, hψ1 hy', one_mul]
  · rintro ⟨ν, hν, hper⟩
    set f : ℝ → Y := fun t => F (Circle.exp (2 * Real.pi * t)) with hfd
    have hf : Continuous f := F.continuous.comp (Circle.exp.continuous.comp (by fun_prop))
    -- the path up to a time
    let seg : ∀ a b : ℝ, Path (f a) (f b) := fun a b => (Path.segment a b).map hf
    have hseg : ∀ {a b : ℝ} (p : Path a b),
        Path.Homotopic.Quotient.mk (seg a b) = Path.Homotopic.Quotient.mk (p.map hf) := fun p =>
      Path.Homotopic.Quotient.eq.2 ((SimplyConnectedSpace.paths_homotopic _ p).map ⟨f, hf⟩)
    have hj : ∀ t, Joined (f 0) (f t) := fun t => ⟨seg 0 t⟩
    let μ : ℝ → FundamentalGroup Y (f 0) := fun t =>
      closeUp (P (hj 0)) (Path.Homotopic.Quotient.mk (seg 0 t)) (P (hj t))
    have hμ : Follows (fun a b => ψ a b (f 0)) f μ := fun t => by
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hf.continuousAt.preimage_mem_nhds (hWn (f t)))
      filter_upwards [Metric.ball_mem_nhds t hε] with u hu
      have hr : range (seg t u) ⊆ N (f t) := by
        rintro _ ⟨r, rfl⟩
        refine hWN _ (hball ?_)
        exact (convex_ball t ε).segment_subset (Metric.mem_ball_self hε) hu
          (Path.range_segment t u ▸ mem_range_self r)
      show μ t = ψ (f t) (f u) (f 0) * μ u
      rw [hψ (hball hu) (hj t) (hj u) (seg t u) hr, closeUp_trans,
        ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans]
      simp only [μ]
      rw [hseg ((Path.segment 0 u).trans (Path.segment t u).symm), Path.map_trans, ← Path.map_symm]
    have hν' : Follows (fun a b => ψ a b (f 0)) f fun t => ν t (f 0) * ((ν 0 (f 0))⁻¹ * μ 0) :=
      fun t => (hν t).mono fun u hu => by
        have hu' : ν t (f 0) = ψ (f t) (f u) (f 0) * ν u (f 0) := congrFun hu (f 0)
        show ν t (f 0) * _ = ψ (f t) (f u) (f 0) * (ν u (f 0) * _)
        rw [hu', mul_assoc]
    have heq := hν'.eq hμ (s₀ := 0) (by group)
    have h1 : μ 1 = μ 0 := (congrFun heq 1).symm.trans (by
      show ν 1 (f 0) * _ = μ 0
      rw [show ν 1 = ν 0 by simpa using hper 0]
      exact congrFun heq 0)
    have hend : f 1 = f 0 := by simp [f]
    let p : Path (f 0) (f 0) := (seg 0 1).cast rfl hend.symm
    have key : ∀ {a : Y} (h' : Joined (f 0) a) (e : a = f 0) (q : Path (f 0) a),
        closeUp (P (hj 0)) (Path.Homotopic.Quotient.mk q) (P h') = μ 0 →
        Path.Homotopic.Quotient.mk (q.cast rfl e.symm) = Path.Homotopic.Quotient.refl (f 0) := by
      intro a h' e q h
      subst e
      rw [Path.cast_rfl_rfl]
      refine closeUp_injective (h.trans ?_)
      simp only [μ]
      rw [hseg (Path.refl 0), ← Path.Homotopic.Quotient.mk_refl]
      rfl
    have hp : p.Homotopic (Path.refl (f 0)) := Path.Homotopic.Quotient.eq.1
      ((key (hj 1) hend (seg 0 1) h1).trans (Path.Homotopic.Quotient.mk_refl _).symm)
    have hFp : F = p.circleCurve := ContinuousMap.ext fun z => by
      obtain ⟨t, rfl⟩ := surjective_exp_two_pi z
      rw [Path.circleCurve_exp]
      simp [p, seg, f, Path.segment_apply, AffineMap.lineMap_apply]
    have hrefl : (Path.refl (f 0)).circleCurve = ContinuousMap.const Circle (f 0) :=
      ContinuousMap.ext fun z => by
        obtain ⟨t, rfl⟩ := surjective_exp_two_pi z
        rw [Path.circleCurve_exp]
        rfl
    exact ⟨f 0, hFp ▸ hrefl ▸ homotopic_circleCurve hp⟩

/-- A null-homotopic simple closed curve of a surface bounds an embedded disc. -/
theorem exists_isDiscMap_of_nullhomotopic [T2Space Y] (hY : HasPlaneCharts Y) (F : C(Circle, Y))
    (hi : Injective F) (hF : F.Nullhomotopic) :
    ∃ G : ℂ → Y, IsDiscMap G ∧ G '' Metric.sphere 0 1 = range F := by
  have hc : Continuous fun z : Metric.sphere (0 : ℂ) 1 => (⟨z.1, z.2⟩ : Circle) :=
    continuous_subtype_val.subtype_mk _
  obtain ⟨g, hg⟩ := ContinuousMap.exists_extend_closedBall_of_nullhomotopic
    (hF.comp_left ⟨_, hc⟩)
  let H : ℂ → Y := Function.extend Subtype.val g fun _ => F 1
  have hH : ∀ z : Metric.closedBall (0 : ℂ) 1, H z = g z :=
    Subtype.val_injective.extend_apply _ _
  have hs : ∀ z (hz : z ∈ Metric.sphere (0 : ℂ) 1), H z = F ⟨z, hz⟩ := fun z hz =>
    (hH ⟨z, Metric.sphere_subset_closedBall hz⟩).trans (hg ⟨z, hz⟩)
  obtain ⟨G, hG, hGs⟩ := exists_isDiscMap_of_injOn_sphere hY
    (F := H) (continuousOn_iff_continuous_domRestrict.2 (g.continuous.congr fun z => (hH z).symm))
    fun z hz w hw e => congrArg Subtype.val (hi ((hs z hz).symm.trans (e.trans (hs w hw))))
  refine ⟨G, hG, hGs.trans ?_⟩
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z, hz⟩, (hs z hz).symm⟩
  · rintro ⟨u, rfl⟩
    exact ⟨u, u.2, hs u u.2⟩

end Sutured.Slides

end
