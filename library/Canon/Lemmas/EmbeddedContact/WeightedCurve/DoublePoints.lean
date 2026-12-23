/-
Maps of punctured surfaces with isolated double points are curves with multiplicities.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Basic

/-!
# Maps with isolated double points

A map of a punctured surface that consists of holomorphic discs, tends to infinity at the punctures
and has only isolated double points is a curve with multiplicities.

## Main results

* `EmbeddedContact.Parametrisation.eventually_forall_mem`: the fibres are upper semicontinuous.
* `EmbeddedContact.Parametrisation.isWeightedCurve_ncard`: the number of points over each point is
  the multiplicity of a curve.
-/

open FarFloer.Taubes Filter Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact.Parametrisation

variable {M : Type*} [TopologicalSpace M] [T2Space M] {w : Parametrisation M} [T2Space w.Domain]
  (hw : ContinuousOn w.map w.interior)
  (hp : ∀ p ∈ w.punctures, Tendsto (fun z => |(w.map z).1|) (𝓝[≠] p) atTop)
include hw hp

/-- Points near one that is not over `x` are not over points near `x`. -/
theorem eventually_map_ne {x : ℝ × M} {y : w.Domain} (hy : y ∈ w.interior → w.map y ≠ x) :
    ∀ᶠ q in 𝓝 (x, y), q.2 ∈ w.interior → w.map q.2 ≠ q.1 := by
  by_cases hyi : y ∈ w.interior
  · have h1 : ContinuousAt (fun q : (ℝ × M) × w.Domain => w.map q.2) (x, y) :=
      (hw.continuousAt (w.punctures.finite_toSet.isClosed.isOpen_compl.mem_nhds hyi)).comp
        (f := fun q : (ℝ × M) × w.Domain => q.2) continuous_snd.continuousAt
    exact ((h1.ne_iff_eventually_ne continuous_fst.continuousAt).1 (hy hyi)).mono fun _ h _ => h
  · have h1 := eventually_nhdsWithin_iff.1 ((hp y (not_not.1 hyi)).eventually_gt_atTop (|x.1| + 1))
    have h2 : ∀ᶠ q : ℝ × M in 𝓝 x, |q.1| < |x.1| + 1 :=
      (continuous_fst.abs.tendsto x).eventually_lt_const (lt_add_one _)
    filter_upwards [(continuous_snd.tendsto (x, y)).eventually h1,
      (continuous_fst.tendsto (x, y)).eventually h2] with q h3 h4 h5 h6
    have h7 := h3 fun h => hyi (h ▸ h5)
    rw [h6] at h7
    exact h7.asymm h4

/-- The points of the surface over the points near `x` lie near those over `x`. -/
theorem eventually_forall_mem [CompactSpace w.Domain] {x : ℝ × M} {O : Set w.Domain}
    (hO : ∀ z ∈ w.interior, w.map z = x → O ∈ 𝓝 z) :
    ∀ᶠ q in 𝓝 x, ∀ z ∈ w.interior, w.map z = q → z ∈ O := by
  refine (isCompact_univ.eventually_forall_of_forall_eventually (P := fun q z => z ∈ w.interior →
    w.map z = q → z ∈ O) fun y _ => ?_).mono fun _ h z => h z (mem_univ z)
  by_cases hy : y ∈ w.interior → w.map y ≠ x
  · exact (eventually_map_ne hw hp hy).mono fun q hq h1 h2 => (hq h1 h2).elim
  · push Not at hy
    exact ((continuous_snd.tendsto (x, y)).eventually (hO y hy.1 hy.2)).mono fun q hq _ _ => hq

/-- **A map of a punctured surface with isolated double points** that consists of holomorphic discs
and tends to infinity at the punctures is a curve with multiplicities. -/
theorem isWeightedCurve_ncard [CompactSpace w.Domain] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {X : M → ℝ × Space →L[ℝ] ℝ × Space}
    (hb : ∀ z ∈ w.interior, ∀ O ∈ 𝓝 z, ∃ b : ℂ → w.Domain, b 0 = z ∧ Filter.map b (𝓝 0) = 𝓝 z ∧
      MapsTo b (ball 0 1) O ∧ InjOn b (ball 0 1) ∧ IsHolomorphicMap X (ball 0 1) (w.map ∘ b))
    (hd : ∀ z ∈ w.interior, ∀ z' ∈ w.interior, w.map z = w.map z' →
      ∀ᶠ q in 𝓝 (z, z'), w.map q.1 = w.map q.2 → q.1 = q.2 ∨ q = (z, z')) :
    IsWeightedCurve X univ (fun x => (w.interior ∩ w.map ⁻¹' {x}).ncard) ∧
      (∀ x, (w.interior ∩ w.map ⁻¹' {x}).Finite) ∧
      ∀ z ∈ w.interior, ∀ᶠ z' in 𝓝[≠] z, w.interior ∩ w.map ⁻¹' {w.map z'} = {z'} := by
  have hwo : IsOpen w.interior := w.punctures.finite_toSet.isClosed.isOpen_compl
  have hca {z : w.Domain} (hz : z ∈ w.interior) := hw.continuousAt (hwo.mem_nhds hz)
  let S (x : ℝ × M) : Set w.Domain := w.interior ∩ w.map ⁻¹' {x}
  -- the fibres are finite
  have hS (x : ℝ × M) : (S x).Finite := by
    by_contra h
    obtain ⟨y, hy⟩ := (show (S x).Infinite from h).exists_accPt_principal
    rw [accPt_iff_frequently] at hy
    by_cases h1 : y ∈ w.interior → w.map y ≠ x
    · obtain ⟨z, h2, h3⟩ := (hy.and_eventually ((show Tendsto (fun z => (x, z)) (𝓝 y) (𝓝 (x, y)) by
        exact (by fun_prop : Continuous fun z => (x, z)).tendsto y).eventually
          (eventually_map_ne hw hp h1))).exists
      exact h3 h2.2.1 h2.2.2
    · push Not at h1
      obtain ⟨z, h2, h3⟩ := (hy.and_eventually ((by fun_prop : Continuous fun z => (y, z)).tendsto
        y |>.eventually (hd y h1.1 y h1.1 rfl))).exists
      exact h2.1 ((h3 (h1.2.trans h2.2.2.symm)).elim Eq.symm fun h => congrArg Prod.snd h)
  -- for each point there are neighbourhoods of the points over it that meet only over it
  have key (x : ℝ × M) : ∃ N : w.Domain → Set w.Domain, (∀ z ∈ S x, N z ∈ 𝓝 z) ∧
      (S x).PairwiseDisjoint N ∧ ∀ z ∈ S x, ∀ y ∈ N z, y ≠ z → S (w.map y) = {y} := by
    obtain ⟨U, hU, hUd⟩ := (hS x).t2_separation
    have h1 : ∀ z ∈ S x, ∀ z' ∈ S x, ∃ A ∈ 𝓝 z, ∃ B ∈ 𝓝 z', ∀ y ∈ A, ∀ y' ∈ B,
        w.map y = w.map y' → y = y' ∨ (y, y') = (z, z') := fun z hz z' hz' => by
      have h1 := hd z hz.1 z' hz'.1 (hz.2.trans hz'.2.symm)
      rw [nhds_prod_eq] at h1
      obtain ⟨A, hA, B, hB, h⟩ := mem_prod_iff.1 h1
      exact ⟨A, hA, B, hB, fun y hy y' hy' => h (mk_mem_prod hy hy')⟩
    choose! A hA B hB hAB using h1
    let N (z : w.Domain) : Set w.Domain :=
      U z ∩ w.interior ∩ ((⋂ z' ∈ S x, A z z') ∩ ⋂ z' ∈ S x, B z' z)
    have hN : ∀ z ∈ S x, N z ∈ 𝓝 z := fun z hz =>
      inter_mem (inter_mem ((hU z).2.mem_nhds (hU z).1) (hwo.mem_nhds hz.1))
        (inter_mem ((biInter_mem (hS x)).2 fun z' hz' => hA z hz z' hz')
          ((biInter_mem (hS x)).2 fun z' hz' => hB z' hz' z hz))
    have hV := eventually_forall_mem hw hp (x := x) (O := ⋃ z ∈ S x, N z) fun z hz hzx =>
      mem_of_superset (hN z ⟨hz, hzx⟩) (subset_biUnion_of_mem (show z ∈ S x from ⟨hz, hzx⟩))
    refine ⟨fun z => N z ∩ w.map ⁻¹' {q | ∀ z ∈ w.interior, w.map z = q → z ∈ ⋃ z ∈ S x, N z},
      fun z hz => inter_mem (hN z hz) ?_, fun z hz z' hz' h => (hUd hz hz' h).mono
        (fun y hy => hy.1.1.1) fun y hy => hy.1.1.1, fun z hz y hy hyz => ?_⟩
    · have h1 := (hca hz.1).tendsto
      rw [show w.map z = x from hz.2] at h1
      exact h1 hV
    · refine eq_singleton_iff_unique_mem.2 ⟨⟨hy.1.1.2, rfl⟩, fun y' hy' => ?_⟩
      obtain ⟨z', hz', h1⟩ := mem_iUnion₂.1 (hy.2 y' hy'.1 hy'.2)
      refine (hAB z hz z' hz' y (mem_iInter₂.1 hy.1.2.1 z' hz') y' (mem_iInter₂.1 h1.2.2 z hz)
        (Eq.symm hy'.2)).elim Eq.symm fun h => (hyz (congrArg Prod.fst h)).elim
  refine ⟨fun x _ => ?_, hS, fun z hz => ?_⟩
  · obtain ⟨N, hN, hNd, hNS⟩ := key x
    have := (hS x).to_subtype
    let e := (Finite.equivFin (S x)).symm
    choose b hb0 hbm hbN hbi hbX using fun j => hb (e j) (e j).2.1 (N (e j)) (hN _ (e j).2)
    have h1 {j} {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1 \ {0}) : S (w.map (b j ζ)) = {b j ζ} :=
      hNS (e j) (e j).2 _ (hbN j hζ.1) fun h => hζ.2 (hbi j hζ.1 (mem_ball_self one_pos)
        (h.trans (hb0 j).symm))
    refine ⟨_, fun j => w.map ∘ b j, fun _ => 1, fun j => ⟨one_pos, ?_, hbX j⟩, ?_,
      fun j ζ hζ => ⟨fun h => ?_, ?_⟩, fun U hU => ?_, ?_⟩
    · exact (congrArg w.map (hb0 j)).trans (e j).2.2
    · rintro ⟨i, ζ⟩ hζ ⟨j, ζ'⟩ hζ' h
      have h2 : b j ζ' ∈ S (w.map (b i ζ)) := by
        have h3 : b j ζ' ∈ S (w.map (b j ζ')) := h1 hζ' ▸ mem_singleton _
        exact ⟨h3.1, Eq.symm h⟩
      rw [h1 hζ] at h2
      have h3 : e i = e j := Subtype.ext (by_contra fun h4 => disjoint_left.1
        (hNd (e i).2 (e j).2 h4) (hbN i hζ.1) (h2 ▸ hbN j hζ'.1))
      obtain rfl := e.injective h3
      exact congrArg _ (hbi i hζ'.1 hζ.1 h2).symm
    · have h2 : (e j : w.Domain) ∈ S (w.map (b j ζ)) := ⟨(e j).2.1, (e j).2.2.trans h.symm⟩
      rw [h1 hζ] at h2
      exact hζ.2 (hbi j hζ.1 (mem_ball_self one_pos) ((mem_singleton_iff.1 h2).symm.trans
        (hb0 j).symm))
    · exact (congrArg ncard (h1 hζ)).trans (ncard_singleton _)
    · filter_upwards [eventually_forall_mem hw hp (x := x) (O := ⋃ j, b j '' U) fun z hz hzx => by
        obtain ⟨j, hj⟩ := e.surjective ⟨z, hz, hzx⟩
        refine mem_of_superset ?_ (subset_iUnion _ j)
        rw [← show (e j : w.Domain) = z from congrArg Subtype.val hj, ← hbm j]
        exact image_mem_map hU] with q hq h2
      obtain ⟨z, hz⟩ := nonempty_of_ncard_ne_zero h2
      obtain ⟨j, ζ, hζ, rfl⟩ := mem_iUnion.1 (hq z hz.1 hz.2)
      exact ⟨j, ζ, hζ, hz.2⟩
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.card_coe_set_eq, smul_eq_mul,
        mul_one]
  · obtain ⟨N, hN, -, hNS⟩ := key (w.map z)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hN z ⟨hz, rfl⟩), self_mem_nhdsWithin] with y hy hyz
    exact hNS z ⟨hz, rfl⟩ y hy hyz

end EmbeddedContact.Parametrisation
