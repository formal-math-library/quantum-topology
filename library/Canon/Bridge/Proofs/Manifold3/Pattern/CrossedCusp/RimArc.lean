/-
The arcs of a lifted rim in the lifted cusp part.
-/
import Canon.Bridge.Proofs.Manifold3.Lifted.CuspRim
import Canon.Bridge.Proofs.Manifold3.Lifted.SimplyConnected
import Canon.Bridge.Proofs.Manifold3.Pattern.CutTower
import Canon.Lemmas.Covering.FiniteCoveringManifold

/-!
# The arcs of a lifted rim in the lifted cusp part

Let the rim of a cut leave the cusp part only at sides, let each of its lifted arcs there miss the
sides or run between two of them, and let no lifted rim that stays in the cusp part be compact.
Then an arc that misses the sides is a whole line of the rim and lies over a circle that misses
them, and one that meets them is a closed interval with its two ends there.

## Main results

* `Manifold3.Pattern.isOpen_image_rim`: a lifted rim curve is open in the lifted rim.
* `Manifold3.Pattern.rim_component_eq`: an arc that misses the sides is a line.
* `Manifold3.Pattern.disjoint_component_sides`: its circle misses them.
* `Manifold3.Pattern.arc_of_meets_sides`: an arc that meets them is compact, connected without
  them, and in the closure of that.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Filter Function Topology TopManifold Canon
open scoped Pointwise

namespace Manifold3.Pattern

variable {X W : Type} [TopologicalSpace X] [TopologicalSpace W] {p : W → X} {C : TwoSidedCut X}
  (hp : IsUniversalCover p) [LocallyPathConnectedSpace W] [T2Space X]
  (hS : IsTopologicalManifold 2 C.surface) {K D : Set X} (hK : IsClosed K)
  (hKb : K ⊆ boundary 3 X) (hfr : C.surface ∩ K ∩ closure (boundary 3 X \ K) ⊆ D)
  (hrim : ∀ z, p z ∈ C.surface ∩ boundary 3 X →
    connectedComponentIn (p ⁻¹' (C.surface ∩ boundary 3 X)) z ⊆ p ⁻¹' K →
    ¬ IsCompact (connectedComponentIn (p ⁻¹' (C.surface ∩ boundary 3 X)) z))

omit [LocallyPathConnectedSpace W] [T2Space X] in
include hp hS in
/-- **A lifted rim curve is open** in the lifted rim, as long as it stays within one turn. -/
theorem isOpen_image_rim {θ : ℝ → W} (hθ : Continuous θ)
    (hθR : ∀ u, p (θ u) ∈ C.surface ∩ boundary 3 X)
    (hinj : ∀ s s', p (θ s) = p (θ s') → ∃ n : ℤ, s - s' = n) {a b : ℝ} (hab : b - a ≤ 1) :
    IsOpen (Subtype.val ⁻¹' (θ '' Ioo a b) : Set ↥(p ⁻¹' (C.surface ∩ boundary 3 X))) := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨_, hyR⟩ ⟨u, hu, rfl⟩
  obtain ⟨φ, huφ, hφ⟩ := hp.isCoveringMap.isLocalHomeomorph (θ u)
  obtain ⟨a', b', hu', hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1
    (inter_mem (Ioo_mem_nhds hu.1 hu.2) (hθ.continuousAt (φ.open_source.mem_nhds huφ)))
  set F : ℝ → ↥(C.surface ∩ boundary 3 X) := fun s => ⟨p (θ s), hθR s⟩
  have hFi : InjOn F (Ioo a' b') := fun s hs t ht hst => by
    obtain ⟨n, hn⟩ := hinj s t (congrArg Subtype.val hst)
    have h1 := (hsub hs).1
    have h2 := (hsub ht).1
    have h3 : |(n : ℝ)| < 1 := by rw [← hn, abs_lt]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at h3
    rwa [h3, Int.cast_zero, sub_eq_zero] at hn
  have hO := (C.hasArcs_rim hS).isOpen_image isOpen_Ioo
    ((hp.isCoveringMap.continuous.comp hθ).subtype_mk _).continuousOn hFi
  refine mem_of_superset (inter_mem
    (((hp.isCoveringMap.continuous.comp continuous_subtype_val).subtype_mk fun y => y.2
      ).continuousAt.preimage_mem_nhds (hO.mem_nhds ⟨u, hu', rfl⟩))
    (continuous_subtype_val.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds huφ))) ?_
  rintro ⟨y, hy⟩ ⟨⟨v, hv, hvy⟩, hyφ⟩
  refine ⟨v, (hsub hv).1, φ.injOn (hsub hv).2 hyφ ?_⟩
  rw [← congrFun hφ, ← congrFun hφ]
  exact congrArg Subtype.val hvy

omit [LocallyPathConnectedSpace W] in
include hp hS hK hKb hfr in
/-- **An arc that misses the sides is a line** of the lifted rim. -/
theorem rim_component_eq {z : W} (hz : p z ∈ C.surface ∩ K)
    (hd : Disjoint (connectedComponentIn (p ⁻¹' (C.surface ∩ K)) z) (p ⁻¹' D)) :
    connectedComponentIn (p ⁻¹' (C.surface ∩ boundary 3 X)) z =
      connectedComponentIn (p ⁻¹' (C.surface ∩ K)) z :=
  TwoSidedCut.component_rim_eq hp hS hK hKb hz fun _ hy hcl => disjoint_left.1 hd hy
    (hfr ⟨connectedComponentIn_subset (p ⁻¹' (C.surface ∩ K)) z hy,
      map_mem_closure hp.isCoveringMap.continuous hcl fun _ h => ⟨h.1.2, h.2⟩⟩)

include hp hS hK hKb hfr in
/-- **Its circle misses the sides.** -/
theorem disjoint_component_sides {z : W} (hz : p z ∈ C.surface ∩ K)
    (hd : Disjoint (connectedComponentIn (p ⁻¹' (C.surface ∩ K)) z) (p ⁻¹' D)) :
    Disjoint (connectedComponentIn (C.surface ∩ K) (p z)) D := by
  have hzR : p z ∈ C.surface ∩ boundary 3 X := ⟨hz.1, hKb hz.2⟩
  obtain ⟨θ, c, hθ, hθ0, hrange, hmove, hinj, -⟩ := TwoSidedCut.exists_periodic_rim hp hS hzR
  rw [rim_component_eq hp hS hK hKb hfr hz hd] at hrange
  have hθZ : ∀ s, θ s ∈ connectedComponentIn (p ⁻¹' (C.surface ∩ K)) z := fun s => hrange.le ⟨s, rfl⟩
  have hθK : ∀ s, p (θ s) ∈ C.surface ∩ K := fun s =>
    connectedComponentIn_subset (p ⁻¹' (C.surface ∩ K)) z (hθZ s)
  set R := C.surface ∩ boundary 3 X
  let F : ℝ → R := fun s => ⟨p (θ s), (hθK s).1, hKb (hθK s).2⟩
  have hF : Continuous F := (hp.isCoveringMap.continuous.comp hθ).subtype_mk _
  have hper : Periodic F 1 := fun s => Subtype.ext (by simp only [F, hmove]; exact c.2 _)
  have hclo : IsClopen (range F) := by
    refine ⟨hper.image_Icc one_pos 0 ▸ (isCompact_Icc.image hF).isClosed,
      isOpen_iff_forall_mem_open.2 ?_⟩
    rintro _ ⟨u, rfl⟩
    refine ⟨F '' Ioo (u - 1 / 2) (u + 1 / 2), image_subset_range _ _,
      (C.hasArcs_rim hS).isOpen_image isOpen_Ioo hF.continuousOn ?_,
      mem_image_of_mem F ⟨by linarith, by linarith⟩⟩
    intro s hs t ht hst
    obtain ⟨n, hn⟩ := hinj s t (congrArg Subtype.val hst)
    have h3 : |(n : ℝ)| < 1 := by rw [← hn, abs_lt]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
    rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at h3
    rwa [h3, Int.cast_zero, sub_eq_zero] at hn
  refine disjoint_left.2 fun x hx hxD => ?_
  have hxR := connectedComponentIn_mono (p z) (inter_subset_inter_right C.surface hKb) hx
  rw [connectedComponentIn_eq_image hzR] at hxR
  obtain ⟨x', hx', rfl⟩ := hxR
  obtain ⟨s, hs⟩ := hclo.connectedComponent_subset
    (x := (⟨p z, hzR⟩ : R)) ⟨0, Subtype.ext (by simp [F, hθ0])⟩ hx'
  exact disjoint_left.1 hd (hθZ s)
    (show p (θ s) ∈ D by rw [show p (θ s) = (x' : X) from congrArg Subtype.val hs]; exact hxD)

include hp hS hK hKb hfr hrim in
/-- **An arc that meets the sides is an interval** with two ends there. -/
theorem arc_of_meets_sides {z : W} (hz : p z ∈ C.surface ∩ K)
    (hspan : ∃ a b, connectedComponentIn (p ⁻¹' (C.surface ∩ K)) z ∩ p ⁻¹' D = {a, b} ∧
      connectedComponentIn (p ⁻¹' D) a ≠ connectedComponentIn (p ⁻¹' D) b) :
    IsCompact (connectedComponentIn (p ⁻¹' (C.surface ∩ K)) z) ∧
      IsPreconnected (connectedComponentIn (p ⁻¹' (C.surface ∩ K)) z \ p ⁻¹' D) ∧
      connectedComponentIn (p ⁻¹' (C.surface ∩ K)) z ⊆
        closure (connectedComponentIn (p ⁻¹' (C.surface ∩ K)) z \ p ⁻¹' D) := by
  have := hp.simplyConnectedSpace
  obtain ⟨a₀, b₀, hab, hne⟩ := hspan
  set Z := connectedComponentIn (p ⁻¹' (C.surface ∩ K)) z
  set R := p ⁻¹' (C.surface ∩ boundary 3 X)
  have hzR : p z ∈ C.surface ∩ boundary 3 X := ⟨hz.1, hKb hz.2⟩
  obtain ⟨θ, c, hθ, hθ0, hrange, hmove, hinj, -⟩ := TwoSidedCut.exists_periodic_rim hp hS hzR
  have hθR : ∀ u, p (θ u) ∈ C.surface ∩ boundary 3 X := fun u =>
    connectedComponentIn_subset R z (hrange.le ⟨u, rfl⟩)
  have hpn : ∀ (u : ℝ) (n : ℤ), p (θ (u + n)) = p (θ u) := fun u n => by
    have hper : Periodic (fun s => p (θ s)) 1 := fun s => by simp only [hmove]; exact c.2 _
    simpa using hper.int_mul n u
  have hzθ : z ∈ range θ := ⟨0, hθ0⟩
  have hZR : Z ⊆ range θ :=
    hrange ▸ connectedComponentIn_mono z (preimage_mono (inter_subset_inter_right _ hKb))
  -- somewhere the rim leaves the cusp part
  obtain ⟨h₀, hh₀⟩ : ∃ h, p (θ h) ∉ K := by
    by_contra! hall
    have hsub : connectedComponentIn R z ⊆ Z := isPreconnected_connectedComponentIn
      |>.subset_connectedComponentIn (mem_connectedComponentIn (F := R) hzR) fun y hy =>
        ⟨(connectedComponentIn_subset R z hy).1, by
          obtain ⟨u, rfl⟩ := hrange.ge hy
          exact hall u⟩
    have hnc := hrim z hzR fun y hy =>
      (connectedComponentIn_subset (p ⁻¹' (C.surface ∩ K)) z (hsub hy)).2
    obtain ⟨u, hu⟩ := hZR (hab.ge (mem_insert a₀ _)).1
    have huD : p (θ u) ∈ D := hu ▸ (hab.ge (mem_insert a₀ {b₀})).2
    have hmem : ∀ n : ℤ, θ (u + n) = a₀ ∨ θ (u + n) = b₀ := fun n =>
      hab.le ⟨hsub (hrange.le ⟨_, rfl⟩), show p (θ (u + n)) ∈ D from hpn u n ▸ huD⟩
    have hper : ∀ (m n : ℤ), θ (u + m) = θ (u + n) → m = n := fun m n hmn => by
      by_contra hne'
      refine hnc ?_
      obtain ⟨k, hk0, hk⟩ : ∃ k : ℕ, 0 < k ∧ ∀ s, θ (s + k) = θ s := by
        obtain ⟨k, hk0, hk⟩ : ∃ k : ℕ, 0 < k ∧ ∃ s₀, θ (s₀ + k) = θ s₀ := by
          rcases lt_or_gt_of_ne hne' with h | h
          · obtain ⟨k, hk⟩ := Int.le.dest h.le
            exact ⟨k, by omega, u + m, by rw [hmn, ← hk]; push_cast; rw [add_assoc]⟩
          · obtain ⟨k, hk⟩ := Int.le.dest h.le
            exact ⟨k, by omega, u + n, by rw [← hmn, ← hk]; push_cast; rw [add_assoc]⟩
        obtain ⟨s₀, hs₀⟩ := hk
        exact ⟨k, hk0, congrFun (hp.isCoveringMap.eq_of_comp_eq
          (hθ.comp (by fun_prop : Continuous fun s : ℝ => s + k)) hθ
          (funext fun s => by simpa using hpn s k) s₀ hs₀)⟩
      rw [← hrange, ← Periodic.image_Icc (f := θ) hk (Nat.cast_pos.2 hk0) 0]
      exact isCompact_Icc.image hθ
    rcases hmem 0 with h0 | h0 <;> rcases hmem 1 with h1 | h1 <;> rcases hmem 2 with h2 | h2 <;>
      first
      | exact absurd (hper 0 1 (h0.trans h1.symm)) (by norm_num)
      | exact absurd (hper 0 2 (h0.trans h2.symm)) (by norm_num)
      | exact absurd (hper 1 2 (h1.trans h2.symm)) (by norm_num)
  -- the interval about the point
  set Q : Set ℝ := {u | p (θ u) ∈ K}
  have hQ : IsClosed Q := hK.preimage (hp.isCoveringMap.continuous.comp hθ)
  have h0Q : (0 : ℝ) ∈ Q := show p (θ 0) ∈ K from hθ0 ▸ hz.2
  have hper : ∀ {u : ℝ} (n : ℤ), u + n ∉ Q → u ∉ Q := fun {u} n h hu => h (show p (θ (u + n)) ∈ K from
    (hpn u n).symm ▸ hu)
  obtain ⟨h, hhQ, hh0, hh1⟩ : ∃ h, h ∉ Q ∧ h < 0 ∧ -1 ≤ h := by
    refine ⟨Int.fract h₀ - 1, hper (⌊h₀⌋ + 1) ?_, by linarith [Int.fract_lt_one h₀],
      by linarith [Int.fract_nonneg h₀]⟩
    rwa [Int.cast_add, Int.cast_one, show Int.fract h₀ - 1 + ((⌊h₀⌋ : ℝ) + 1) = h₀ by
      rw [Int.fract]; ring]
  have hh'Q : h + 1 ∉ Q := fun hm => hper (-1) (by simpa using hhQ) hm
  have hne0 : h + 1 ≠ 0 := fun e => hh'Q (e ▸ h0Q)
  have hh1' : 0 < h + 1 := lt_of_le_of_ne (by linarith) hne0.symm
  set J := connectedComponentIn Q 0
  have h0J : (0 : ℝ) ∈ J := mem_connectedComponentIn h0Q
  have hJh : J ⊆ Ioo h (h + 1) := fun u hu => by
    constructor
    · by_contra! hle
      exact hhQ (connectedComponentIn_subset Q 0
        (isPreconnected_connectedComponentIn.Icc_subset hu h0J ⟨hle, hh0.le⟩))
    · by_contra! hle
      exact hh'Q (connectedComponentIn_subset Q 0
        (isPreconnected_connectedComponentIn.Icc_subset h0J hu ⟨hh1'.le, hle⟩))
  have hJc : IsClosed J := by
    show IsClosed (connectedComponentIn Q 0)
    rw [connectedComponentIn_eq_image h0Q]
    exact hQ.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  have hJne : J.Nonempty := ⟨0, h0J⟩
  have hJb : BddBelow J := ⟨h, fun u hu => (hJh hu).1.le⟩
  have hJa : BddAbove J := ⟨h + 1, fun u hu => (hJh hu).2.le⟩
  set s := sInf J
  set t := sSup J
  have hsJ : s ∈ J := hJc.csInf_mem hJne hJb
  have htJ : t ∈ J := hJc.csSup_mem hJne hJa
  have hst : s ≤ t := csInf_le hJb htJ
  have hJI : J = Icc s t := Subset.antisymm (fun u hu => ⟨csInf_le hJb hu, le_csSup hJa hu⟩)
    (isPreconnected_connectedComponentIn.Icc_subset hsJ htJ)
  have hgap : ∀ u v, u < s → s ≤ v → v ≤ t → ∃ w ∈ Ioo u s, w ∉ Q := fun u v hu hv hvt => by
    by_contra! hall
    obtain ⟨w, huw, hws⟩ := exists_between hu
    have hsub : Icc w t ⊆ Q := fun y hy => by
      rcases lt_or_ge y s with hys | hys
      · exact hall y ⟨huw.trans_le hy.1, hys⟩
      · exact connectedComponentIn_subset Q 0 (hJI.ge ⟨hys, hy.2⟩)
    exact hws.not_ge (csInf_le hJb (isPreconnected_Icc.subset_connectedComponentIn
      ⟨hws.le.trans (csInf_le hJb h0J), le_csSup hJa h0J⟩ hsub ⟨le_rfl, hws.le.trans hst⟩))
  have hgap' : ∀ u, t < u → ∃ w ∈ Ioo t u, w ∉ Q := fun u hu => by
    by_contra! hall
    obtain ⟨w, htw, hwu⟩ := exists_between hu
    have hsub : Icc s w ⊆ Q := fun y hy => by
      rcases lt_or_ge t y with hys | hys
      · exact hall y ⟨hys, hy.2.trans_lt hwu⟩
      · exact connectedComponentIn_subset Q 0 (hJI.ge ⟨hy.1, hys⟩)
    exact htw.not_ge (le_csSup hJa (isPreconnected_Icc.subset_connectedComponentIn
      ⟨csInf_le hJb h0J, (le_csSup hJa h0J).trans htw.le⟩ hsub ⟨hst.trans htw.le, le_rfl⟩))
  have hQK : ∀ u, u ∈ Q → θ u ∈ p ⁻¹' (C.surface ∩ K) := fun u hu => ⟨(hθR u).1, hu⟩
  have hJZ : θ '' Icc s t ⊆ Z := (isPreconnected_Icc.image θ hθ.continuousOn
    ).subset_connectedComponentIn ⟨0, hJI.le h0J, hθ0⟩
      (image_subset_iff.2 fun u hu => hQK u (connectedComponentIn_subset Q 0 (hJI.ge hu)))
  have hinj' : InjOn θ (Ioo h (h + 1)) := fun u hu v hv huv => by
    obtain ⟨n, hn⟩ := hinj u v (congrArg p huv)
    have h3 : |(n : ℝ)| < 1 := by rw [← hn, abs_lt]; constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
    rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at h3
    rwa [h3, Int.cast_zero, sub_eq_zero] at hn
  have hcut : ∀ a b, h < a → a ≤ s → t ≤ b → b < h + 1 → a ∉ Q → b ∉ Q →
      Z ⊆ θ '' Ioo a b := by
    intro a b ha has htb hb haQ hbQ
    set P := p ⁻¹' (C.surface ∩ K)
    have hPR : P ⊆ R := preimage_mono (inter_subset_inter_right _ hKb)
    have hclo : IsClopen (Subtype.val ⁻¹' (θ '' Ioo a b) : Set P) := by
      refine ⟨?_, (isOpen_image_rim hp hS hθ hθR hinj (by linarith)).preimage
        (continuous_inclusion hPR)⟩
      have hpre : (Subtype.val ⁻¹' (θ '' Ioo a b) : Set P) =
          Subtype.val ⁻¹' (θ '' (Icc a b ∩ Q)) := by
        ext ⟨y, hy⟩
        refine ⟨fun ⟨u, hu, huy⟩ => ⟨u, ⟨Ioo_subset_Icc_self hu,
          show p (θ u) ∈ K from huy ▸ hy.2⟩, huy⟩, ?_⟩
        rintro ⟨u, ⟨hu, huQ⟩, huy⟩
        exact ⟨u, ⟨hu.1.lt_of_ne fun e => haQ (e ▸ huQ),
          hu.2.lt_of_ne fun e => hbQ (e ▸ huQ)⟩, huy⟩
      have := hp.isCoveringMap.t2Space
      rw [hpre]
      exact ((isCompact_Icc.inter_right hQ).image hθ).isClosed.preimage continuous_subtype_val
    intro y hy
    show y ∈ θ '' Ioo a b
    have hzP : z ∈ P := hz
    rw [show Z = _ from connectedComponentIn_eq_image hzP] at hy
    obtain ⟨y', hy', rfl⟩ := hy
    exact hclo.connectedComponent_subset (x := ⟨z, hzP⟩)
      ⟨0, ⟨lt_of_le_of_ne (has.trans (csInf_le hJb h0J)) fun e => haQ (e ▸ h0Q),
        lt_of_le_of_ne ((le_csSup hJa h0J).trans htb) fun e => hbQ (e ▸ h0Q)⟩, hθ0⟩ hy'
  have hZ : Z = θ '' Icc s t := by
    refine Subset.antisymm (fun y hy => ?_) hJZ
    obtain ⟨a, ha, haQ⟩ := hgap h s (hJh hsJ).1 le_rfl hst
    obtain ⟨b, hb, hbQ⟩ := hgap' (h + 1) (hJh htJ).2
    obtain ⟨u, hu, rfl⟩ := hcut a b ha.1 ha.2.le hb.1.le hb.2 haQ hbQ hy
    have huh : u ∈ Ioo h (h + 1) := ⟨ha.1.trans hu.1, hu.2.trans hb.2⟩
    refine mem_image_of_mem θ ⟨?_, ?_⟩
    · by_contra! hus
      obtain ⟨a', ha', ha'Q⟩ := hgap u s hus le_rfl hst
      obtain ⟨v, hv, hvu⟩ := hcut a' b (huh.1.trans ha'.1) ha'.2.le hb.1.le hb.2 ha'Q hbQ hy
      obtain rfl := hinj' ⟨(huh.1.trans ha'.1).trans hv.1, hv.2.trans hb.2⟩ huh hvu
      exact lt_irrefl _ (hv.1.trans' ha'.1)
    · by_contra! hus
      obtain ⟨b', hb', hb'Q⟩ := hgap' u hus
      obtain ⟨v, hv, hvu⟩ := hcut a b' ha.1 ha.2.le hb'.1.le (hb'.2.trans huh.2) haQ hb'Q hy
      obtain rfl := hinj' ⟨ha.1.trans hv.1, (hv.2.trans hb'.2).trans huh.2⟩ huh hvu
      exact lt_irrefl _ (hv.2.trans hb'.2)
  -- the ends are at sides
  have hend : ∀ u ∈ J, u ∈ closure Qᶜ → p (θ u) ∈ D := fun u hu hcl =>
    hfr ⟨hQK u (connectedComponentIn_subset Q 0 hu),
      map_mem_closure (f := fun v => p (θ v)) (hp.isCoveringMap.continuous.comp hθ) hcl
        fun v hv => ⟨(hθR v).2, hv⟩⟩
  have hsD : p (θ s) ∈ D := hend s hsJ <| mem_closure_iff_nhds.2 fun N hN => by
    obtain ⟨u, v, huv, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 hN
    obtain ⟨w, hw, hwQ⟩ := hgap u s huv.1 le_rfl hst
    exact ⟨w, hsub ⟨hw.1, hw.2.trans huv.2⟩, hwQ⟩
  have htD : p (θ t) ∈ D := hend t htJ <| mem_closure_iff_nhds.2 fun N hN => by
    obtain ⟨u, v, huv, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 hN
    obtain ⟨w, hw, hwQ⟩ := hgap' v huv.2
    exact ⟨w, hsub ⟨huv.1.trans hw.1, hw.2⟩, hwQ⟩
  have hs' : θ s = a₀ ∨ θ s = b₀ := hab.le ⟨hJZ ⟨s, ⟨le_rfl, hst⟩, rfl⟩, hsD⟩
  have ht' : θ t = a₀ ∨ θ t = b₀ := hab.le ⟨hJZ ⟨t, ⟨hst, le_rfl⟩, rfl⟩, htD⟩
  have hslt : s < t := hst.lt_of_ne fun e => by
    have hone : ∀ y ∈ Z, y = θ s := fun y hy => by
      obtain ⟨u, hu, rfl⟩ := hZ.le hy
      rw [le_antisymm (hu.2.trans e.ge) hu.1]
    exact hne (by rw [hone a₀ (hab.ge (mem_insert _ _)).1,
      hone b₀ (hab.ge (mem_insert_of_mem _ rfl)).1])
  have hinjI : InjOn θ (Icc s t) := hinj'.mono fun u hu => hJh (hJI.ge hu)
  have hmid : Z \ p ⁻¹' D = θ '' Ioo s t := by
    ext y
    constructor
    · rintro ⟨hy, hyD⟩
      obtain ⟨u, hu, rfl⟩ := hZ.le hy
      exact ⟨u, ⟨hu.1.lt_of_ne fun e => hyD (e ▸ hsD), hu.2.lt_of_ne fun e => hyD (e ▸ htD)⟩, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      have huI := Ioo_subset_Icc_self hu
      refine ⟨hJZ ⟨u, huI, rfl⟩, fun huD => ?_⟩
      have hne1 : θ u ≠ θ s := fun e => hu.1.ne' (hinjI huI ⟨le_rfl, hst⟩ e)
      have hne2 : θ u ≠ θ t := fun e => hu.2.ne (hinjI huI ⟨hst, le_rfl⟩ e)
      have hst' : θ s ≠ θ t := fun e => hslt.ne (hinjI ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ e)
      rcases hab.le ⟨hJZ ⟨u, huI, rfl⟩, huD⟩ with h1 | h1 <;> rcases hs' with h2 | h2 <;>
        rcases ht' with h3 | h3 <;>
        first
        | exact hne1 (h1.trans h2.symm)
        | exact hne2 (h1.trans h3.symm)
        | exact hst' (h2.trans h3.symm)
  refine ⟨hZ ▸ isCompact_Icc.image hθ, hmid ▸ isPreconnected_Ioo.image θ hθ.continuousOn, ?_⟩
  rw [hmid, hZ, ← closure_Ioo hslt.ne]
  exact image_closure_subset_closure_image hθ

end Manifold3.Pattern

end
