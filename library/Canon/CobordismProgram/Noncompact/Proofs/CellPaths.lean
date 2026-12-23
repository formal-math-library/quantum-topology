import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.InclChart
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Connected.PathConnected

/-!
# Paths in the members of families of surfaces

The members of a family of surfaces are locally path connected, uniformly near each point of the
family. So inside an open set the components of a member are path components, and two points in
one component have nearby points, over nearby parameters, in one component.

## Main results

* `CobordismProgram.Noncompact.exists_nhds_joinedIn`: the local statement.
* `CobordismProgram.Noncompact.joinedIn_of_mem_connectedComponentIn`: components by paths.
* `CobordismProgram.Noncompact.eventually_exists_joinedIn`: nearby parameters.
-/

open Set Filter Canon Canon.Bordism
open scoped Topology

noncomputable section

namespace CobordismProgram.Noncompact

variable {n l : ℕ} {k : Fin n → ℕ} {I : IntervalGrid k l} {M O : Set (Point n l)}

/-- Near each point of a family the points over one parameter are joined inside a given open
set, and there are points over every nearby parameter. -/
theorem exists_nhds_joinedIn (hM : IsBordismFamily I M) (hO : IsOpen O) {p : Point n l}
    (hp : p ∈ M) (hpO : p ∈ O) :
    ∃ W ∈ 𝓝 p, W ⊆ O ∧
      (∀ q ∈ M ∩ W, ∀ q' ∈ M ∩ W, q.2 = q'.2 → JoinedIn (fibre (M ∩ O) q.2) q.1 q'.1) ∧
      ∀ V ∈ 𝓝 p, ∀ᶠ s in 𝓝 p.2, ∃ q ∈ M ∩ V, q.2 = s := by
  obtain ⟨N, hN, hsub⟩ := hM.exists_chart
  set e := projLinear n N p.1
  have hpe : inclPoint N (e, p.2) = p := inclPoint_projLinear (hN p hp)
  obtain ⟨Φ, L, hΦ, -, hsnd, -, -, hmem⟩ := hsub (e, p.2) (show inclPoint N (e, p.2) ∈ M from
    hpe.symm ▸ hp)
  set z := Φ (e, p.2)
  have hz : z.2 = p.2 := hsnd _ hΦ
  have hsymm : Φ.symm z = (e, p.2) := Φ.left_inv hΦ
  have hzL : z.1 ∈ L := (hmem _ hΦ).1 (show inclPoint N (e, p.2) ∈ M from hpe.symm ▸ hp)
  have hback : ContinuousAt (fun w ↦ inclPoint N (Φ.symm w)) z :=
    (continuous_inclPoint N).continuousAt.comp (Φ.continuousAt_symm (Φ.map_source hΦ))
  have hsymmM : ∀ w ∈ Φ.target, w.1 ∈ L → inclPoint N (Φ.symm w) ∈ M ∧ (Φ.symm w).2 = w.2 := by
    intro w hw hwL
    have h := Φ.map_target hw
    refine ⟨(hmem _ h).2 (by rwa [Φ.right_inv hw]), ?_⟩
    rw [← hsnd _ h, Φ.right_inv hw]
  have hgood : ∀ᶠ w in 𝓝 z, w ∈ Φ.target ∧ inclPoint N (Φ.symm w) ∈ O := by
    refine (Φ.open_target.eventually_mem (Φ.map_source hΦ)).and
      (hback.eventually (hO.eventually_mem ?_))
    show inclPoint N (Φ.symm z) ∈ O
    rwa [hsymm, hpe]
  rw [nhds_prod_eq] at hgood
  obtain ⟨A, hA, B, hB, hAB⟩ := eventually_prod_iff.1 hgood
  obtain ⟨ε, hε, hεA⟩ := Metric.mem_nhds_iff.1 hA
  let pr : Point n l → ((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex l :=
    fun q ↦ (projLinear n N q.1, q.2)
  have hpr : Continuous pr := ((projLinear n N).continuous.comp continuous_fst).prodMk
    continuous_snd
  let W : Set (Point n l) := O ∩
    {q | pr q ∈ Φ.source ∧ (Φ (pr q)).1 ∈ Metric.ball z.1 ε ∧ B (Φ (pr q)).2}
  have hW : W ∈ 𝓝 p := by
    refine inter_mem (hO.mem_nhds hpO) ?_
    have hc : ContinuousAt (fun q ↦ Φ (pr q)) p :=
      (Φ.continuousAt (show pr p ∈ Φ.source from hΦ)).comp hpr.continuousAt
    exact (hpr.continuousAt.eventually (Φ.open_source.eventually_mem hΦ)).and
      ((hc.fst.eventually (Metric.ball_mem_nhds _ hε)).and (hc.snd.eventually hB))
  refine ⟨W, hW, inter_subset_left, fun q hq q' hq' hqq ↦ ?_, fun V hV ↦ ?_⟩
  · have key : ∀ r ∈ M ∩ W, (Φ (pr r)).1 ∈ L ∧ (Φ (pr r)).2 = r.2 ∧
        (inclPoint N (Φ.symm (Φ (pr r)))).1 = r.1 := fun r hr ↦ by
      have hr' : inclPoint N (pr r) = r := inclPoint_projLinear (hN r hr.1)
      exact ⟨(hmem _ hr.2.2.1).1 (show inclPoint N (pr r) ∈ M from hr'.symm ▸ hr.1),
        hsnd _ hr.2.2.1, by rw [Φ.left_inv hr.2.2.1, hr']⟩
    obtain ⟨hqL, hq2, hqe⟩ := key q hq
    obtain ⟨hqL', hq2', hqe'⟩ := key q' hq'
    have hS : IsPathConnected (Metric.ball z.1 ε ∩ (L : Set _)) :=
      ((convex_ball z.1 ε).inter L.convex).isPathConnected ⟨z.1, Metric.mem_ball_self hε, hzL⟩
    have hj := hS.joinedIn _ ⟨hq.2.2.2.1, hqL⟩ _ ⟨hq'.2.2.2.1, hqL'⟩
    have hwt : ∀ u ∈ Metric.ball z.1 ε ∩ (L : Set _),
        (u, q.2) ∈ Φ.target ∧ inclPoint N (Φ.symm (u, q.2)) ∈ O :=
      fun u hu ↦ hAB (hεA hu.1) (hq2 ▸ hq.2.2.2.2)
    let f : (Fin N → ℝ) × (Fin n → ℝ) → Ambient n := fun u ↦
      (inclPoint N (Φ.symm (u, q.2))).1
    have hf : ContinuousOn f (Metric.ball z.1 ε ∩ L) :=
      (continuous_fst.comp (continuous_inclPoint N)).comp_continuousOn
        (Φ.symm.continuousOn.comp (Continuous.prodMk_left q.2).continuousOn
          fun u hu ↦ (hwt u hu).1)
    have h₀ : f (Φ (pr q)).1 = q.1 := by
      show (inclPoint N (Φ.symm ((Φ (pr q)).1, q.2))).1 = q.1
      rw [show ((Φ (pr q)).1, q.2) = Φ (pr q) from Prod.ext rfl hq2.symm, hqe]
    have h₁ : f (Φ (pr q')).1 = q'.1 := by
      show (inclPoint N (Φ.symm ((Φ (pr q')).1, q.2))).1 = q'.1
      rw [show ((Φ (pr q')).1, q.2) = Φ (pr q') from Prod.ext rfl (hqq.trans hq2'.symm), hqe']
    refine h₀ ▸ h₁ ▸ (hj.map_continuousOn hf).mono ?_
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨ht, hO'⟩ := hwt u hu
    obtain ⟨hM', hs⟩ := hsymmM _ ht hu.2
    have : ((inclPoint N (Φ.symm (u, q.2))).1, q.2) = inclPoint N (Φ.symm (u, q.2)) :=
      Prod.ext rfl hs.symm
    show ((inclPoint N (Φ.symm (u, q.2))).1, q.2) ∈ M ∩ O
    rw [this]
    exact ⟨hM', hO'⟩
  · have hzs : ((z.1, p.2) : ((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex l) = z :=
      Prod.ext rfl hz.symm
    have hc : ContinuousAt (fun s ↦ ((z.1, s) : ((Fin N → ℝ) × (Fin n → ℝ)) ×
        TopologicalSimplex l)) p.2 := (Continuous.prodMk_right z.1).continuousAt
    have h : ∀ᶠ w in 𝓝 z, w ∈ Φ.target ∧ inclPoint N (Φ.symm w) ∈ V :=
      (Φ.open_target.eventually_mem (Φ.map_source hΦ)).and
        (hback.preimage_mem_nhds (by rwa [hsymm, hpe]))
    filter_upwards [hc.eventually (hzs.symm ▸ h)] with s hs
    obtain ⟨hM', hs'⟩ := hsymmM _ hs.1 hzL
    exact ⟨_, ⟨hM', hs.2⟩, hs'⟩

/-- The components of a member inside an open set are path components. -/
theorem joinedIn_of_mem_connectedComponentIn (hM : IsBordismFamily I M) (hO : IsOpen O)
    {s : TopologicalSimplex l} {x y : Ambient n} (hx : x ∈ fibre (M ∩ O) s)
    (hy : y ∈ connectedComponentIn (fibre (M ∩ O) s) x) : JoinedIn (fibre (M ∩ O) s) x y := by
  set S := fibre (M ∩ O) s
  refine isPreconnected_connectedComponentIn.induction₂ (JoinedIn S) (fun w hw ↦ ?_)
    (fun _ _ _ _ _ _ ↦ JoinedIn.trans) (fun _ _ _ _ ↦ JoinedIn.symm)
    (mem_connectedComponentIn hx) hy
  have hwS : w ∈ S := connectedComponentIn_subset S x hw
  obtain ⟨W, hW, -, hjoin, -⟩ := exists_nhds_joinedIn hM hO hwS.1 hwS.2
  filter_upwards [nhdsWithin_le_nhds
      ((Continuous.prodMk_left s).continuousAt.preimage_mem_nhds hW),
    self_mem_nhdsWithin] with u hu huC
  exact hjoin (w, s) ⟨hwS.1, mem_of_mem_nhds hW⟩ (u, s)
    ⟨(connectedComponentIn_subset S x huC).1, hu⟩ rfl

/-- Near two points of one component there are, over every nearby parameter, points of one
component. -/
theorem eventually_exists_joinedIn (hM : IsBordismFamily I M) (hO : IsOpen O)
    {s : TopologicalSimplex l} {x y : Ambient n} (hx : x ∈ fibre (M ∩ O) s)
    (hy : y ∈ connectedComponentIn (fibre (M ∩ O) s) x) {V : Set (Point n l)}
    (hV : V ∈ 𝓝 (y, s)) :
    ∀ᶠ q in 𝓝 (x, s), q ∈ M → ∃ q' ∈ M ∩ V, q'.2 = q.2 ∧
      JoinedIn (fibre (M ∩ O) q.2) q.1 q'.1 := by
  set S := fibre (M ∩ O) s
  let R : Ambient n → Ambient n → Prop := fun u w ↦ ∀ V' ∈ 𝓝 ((w, s) : Point n l),
    ∀ᶠ q in 𝓝 ((u, s) : Point n l), q ∈ M → ∃ q' ∈ M ∩ V', q'.2 = q.2 ∧
      JoinedIn (fibre (M ∩ O) q.2) q.1 q'.1
  refine isPreconnected_connectedComponentIn.induction₂' R (fun w hw ↦ ?_)
    (fun u v w _ _ _ huv hvw V' hV' ↦ ?_) (mem_connectedComponentIn hx) hy V hV
  · have hwS : w ∈ S := connectedComponentIn_subset S x hw
    obtain ⟨W, hW, hWO, hjoin, -⟩ := exists_nhds_joinedIn hM hO hwS.1 hwS.2
    obtain ⟨W', hW'W, hW', hwW'⟩ := mem_nhds_iff.1 hW
    filter_upwards [nhdsWithin_le_nhds
        ((hW'.preimage (Continuous.prodMk_left s)).mem_nhds hwW'), self_mem_nhdsWithin]
      with u hu huC
    have huS : u ∈ S := connectedComponentIn_subset S x huC
    have key : ∀ a b : Ambient n, (a, s) ∈ W' → (b, s) ∈ W' → (b, s) ∈ M → R a b := by
      intro a b ha hb hbM V' hV'
      obtain ⟨-, -, -, -, hex⟩ := exists_nhds_joinedIn hM hO hbM (hWO (hW'W hb))
      filter_upwards [hW'.eventually_mem ha,
        continuous_snd.continuousAt.eventually (hex _ (inter_mem hV' (hW'.mem_nhds hb)))]
        with q hqW hq hqM
      obtain ⟨q', ⟨hq'M, hq'V⟩, hq'2⟩ := hq
      exact ⟨q', ⟨hq'M, hq'V.1⟩, hq'2,
        hjoin q ⟨hqM, hW'W hqW⟩ q' ⟨hq'M, hW'W hq'V.2⟩ hq'2.symm⟩
    exact ⟨key w u hwW' hu huS.1, key u w hu hwW' hwS.1⟩
  · obtain ⟨U, hUV, hU, hvU⟩ := eventually_nhds_iff.1 (hvw V' hV')
    filter_upwards [huv U (hU.mem_nhds hvU)] with q hq hqM
    obtain ⟨q', ⟨hq'M, hq'U⟩, hq'2, hj⟩ := hq hqM
    obtain ⟨q'', hq'', h2, hj'⟩ := hUV q' hq'U hq'M
    exact ⟨q'', hq'', h2.trans hq'2, hj.trans (hq'2 ▸ hj')⟩

end CobordismProgram.Noncompact
