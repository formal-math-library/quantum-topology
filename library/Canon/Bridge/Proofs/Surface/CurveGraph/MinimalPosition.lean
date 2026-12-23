/-
Finitely many classes of curves in minimal position at once.
-/
import Canon.Bridge.Proofs.Surface.CurveGraph.Returns
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.SurfaceTree
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Parallels
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.TransverseIsotopy

/-!
# Simultaneous minimal position

Finitely many curves of a closed surface, none null-homotopic, are freely homotopic up to
direction to curves every two of which are in minimal position and no three of which pass through
a point.  The curves are added one at a time: while the new one returns on one of the others it
is surgered along the return, which lowers its crossings with one of them and raises them with
none.  In particular any two of these curves are disjoint as soon as curves homotopic to them
are.

## Main results

* `Canon.SimpleClosedCurve.exists_isMinimalFamily`: simultaneous minimal position.
* `Canon.SimpleClosedCurve.exists_disjoint_of_homotopicTo`: simultaneous disjointness.
-/

noncomputable section

open Set Function Filter Surface Topology
open scoped Manifold ContDiff Topology

namespace Canon

namespace SimpleClosedCurve

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- The curves are freely homotopic up to direction. -/
def IsHomotopicTo (a b : SimpleClosedCurve (𝓡 2) F) : Prop :=
  ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ LoopHomotopic a.toFun fun t => b (ε * t)

/-- A curve is homotopic to itself. -/
theorem IsHomotopicTo.refl (a : SimpleClosedCurve (𝓡 2) F) : a.IsHomotopicTo a :=
  ⟨1, .inl rfl, by
    simpa using LoopHomotopic.refl a.contMDiff_toFun.continuous a.periodic⟩

/-- Homotopy up to direction is transitive. -/
theorem IsHomotopicTo.trans {a b c : SimpleClosedCurve (𝓡 2) F} (h : a.IsHomotopicTo b)
    (h' : b.IsHomotopicTo c) : a.IsHomotopicTo c := by
  obtain ⟨ε, hε, hh⟩ := h
  obtain ⟨δ, hδ, hh'⟩ := h'
  refine ⟨δ * ε, ?_, ?_⟩
  · rcases hδ with rfl | rfl <;> rcases hε with rfl | rfl <;> norm_num
  · simpa only [mul_assoc] using hh.trans (hh'.comp_mul hε)

/-- Homotopy up to direction is symmetric. -/
theorem IsHomotopicTo.symm {a b : SimpleClosedCurve (𝓡 2) F} (h : a.IsHomotopicTo b) :
    b.IsHomotopicTo a := by
  obtain ⟨ε, hε, hh⟩ := h
  refine ⟨ε, hε, ?_⟩
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  simpa only [← mul_assoc, hεε, one_mul] using (hh.comp_mul hε).symm

/-- A curve homotopic to one that is not null-homotopic is not null-homotopic. -/
theorem IsHomotopicTo.not_null {a b : SimpleClosedCurve (𝓡 2) F} (h : a.IsHomotopicTo b)
    (hb : ∀ z, ¬ LoopHomotopic b.toFun fun _ => z) (z : F) :
    ¬ LoopHomotopic a.toFun fun _ => z := fun hz => by
  obtain ⟨ε, hε, hh⟩ := h.symm
  exact hb z (hh.trans (hz.comp_mul hε))

/-- The curves are pairwise transverse and in minimal position, and no three pass one point. -/
structure IsMinimalFamily [T2Space F] {ι : Type*} (d : ι → SimpleClosedCurve (𝓡 2) F) : Prop where
  /-- The curves are pairwise transverse. -/
  transverse : Pairwise fun i j => (d i).IsTransverse (d j)
  /-- The curves are pairwise in minimal position. -/
  minimal : Pairwise fun i j => (d i).IsMinimalWith (d j)
  /-- No three of the curves have a point in common. -/
  triple : ∀ i j k, i ≠ j → k ≠ i → k ≠ j → Disjoint ((d i).range ∩ (d j).range) (d k).range

/-- The curve is transverse to those of the family and passes none of their common points. -/
structure IsGenericTo {ι : Type*} (a : SimpleClosedCurve (𝓡 2) F)
    (d : ι → SimpleClosedCurve (𝓡 2) F) : Prop where
  /-- The curve is transverse to each curve of the family. -/
  transverse : ∀ i, a.IsTransverse (d i)
  /-- The curve passes no common point of two curves of the family. -/
  triple : ∀ i j, i ≠ j → Disjoint (a.range ∩ (d i).range) (d j).range

variable [T2Space F]

/-- A minimal family stays one with a generic curve in minimal position to each of it. -/
theorem IsMinimalFamily.cons {n : ℕ} {d : Fin n → SimpleClosedCurve (𝓡 2) F}
    {a : SimpleClosedCurve (𝓡 2) F} (hd : IsMinimalFamily d) (ha : a.IsGenericTo d)
    (hm : ∀ i, a.IsMinimalWith (d i) ∧ (d i).IsMinimalWith a) :
    IsMinimalFamily (Fin.cons a d : Fin (n + 1) → SimpleClosedCurve (𝓡 2) F) := by
  refine ⟨fun i j h => ?_, fun i j h => ?_, fun i j k hij hki hkj => ?_⟩
  · cases i using Fin.cases with
    | zero => cases j using Fin.cases with
      | zero => exact absurd rfl h
      | succ j => simpa using ha.transverse j
    | succ i => cases j using Fin.cases with
      | zero => simpa using (ha.transverse i).symm
      | succ j => simpa using hd.transverse fun e => h (by rw [e])
  · cases i using Fin.cases with
    | zero => cases j using Fin.cases with
      | zero => exact absurd rfl h
      | succ j => simpa using (hm j).1
    | succ i => cases j using Fin.cases with
      | zero => simpa using (hm i).2
      | succ j => simpa using hd.minimal fun e => h (by rw [e])
  · cases i using Fin.cases with
    | zero => cases j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j => cases k using Fin.cases with
        | zero => exact absurd rfl hki
        | succ k => simpa using ha.triple j k fun e => hkj (by rw [e])
    | succ i => cases j using Fin.cases with
      | zero => cases k using Fin.cases with
        | zero => exact absurd rfl hkj
        | succ k => simpa [inter_comm] using ha.triple i k fun e => hki (by rw [e])
      | succ j => cases k using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero, Fin.cons_succ]
          exact disjoint_left.2 fun z hz hza =>
            disjoint_left.1 (ha.triple i j fun e => hij (by rw [e])) ⟨hza, hz.1⟩ hz.2
        | succ k =>
          simpa using hd.triple i j k (fun e => hij (by rw [e])) (fun e => hki (by rw [e]))
            fun e => hkj (by rw [e])

variable [IsManifold (𝓡 2) ∞ F]

/-- A curve has a generic parallel, homotopic to it, relative to a family. -/
theorem exists_isGenericTo (o : ManifoldOrientation (𝓡 2) F) {ι : Type*} [Finite ι]
    {d : ι → SimpleClosedCurve (𝓡 2) F} (hd : Pairwise fun i j => (d i).IsTransverse (d j))
    (a : SimpleClosedCurve (𝓡 2) F) :
    ∃ a' : SimpleClosedCurve (𝓡 2) F, a'.IsHomotopicTo a ∧ a'.IsGenericTo d := by
  obtain ⟨e, he, hea, -⟩ := exists_annularBand_subset o isOpen_univ (subset_univ a.range)
  have hfin : (⋃ i, ⋃ j, {z | i ≠ j ∧ z ∈ (d i).range ∩ (d j).range}).Finite :=
    finite_iUnion fun i => finite_iUnion fun j => by
      by_cases h : i = j
      · simp [h]
      · exact (finite_inter_range o (hd h)).subset fun z hz => hz.2
  obtain ⟨r, -, hrS, hrt⟩ := he.exists_isTransverse_parallel d one_pos
    (S := bandHeight e '' ⋃ i, ⋃ j, {z | i ≠ j ∧ z ∈ (d i).range ∩ (d j).range}) (hfin.image _)
  refine ⟨he.parallel r, ⟨1, .inl rfl, fun q => e (q.2, (1 - q.1) * r),
    he.contMDiff.continuous.comp (by fun_prop), fun t => by simp; rfl, fun t => ?_,
    fun u t => he.periodic t _⟩, hrt, fun i j hij => disjoint_left.2 fun z hz hzj => hrS
      ⟨z, mem_iUnion₂.2 ⟨i, j, hij, hz.2, hzj⟩, (he.mem_range_parallel_iff.1 hz.1).2⟩⟩
  show e (t, (1 - 1) * r) = a.toFun (1 * t)
  rw [← hea]
  simp
  rfl

variable [CompactSpace F] [ConnectedSpace F]

omit [CompactSpace F] in
/-- While a generic curve that is not null-homotopic is not in minimal position with a minimal
family, there are homotopic curves which cross in fewer points. -/
theorem exists_fewer_crossings (o : ManifoldOrientation (𝓡 2) F) {ι : Type*} [Fintype ι]
    {d : ι → SimpleClosedCurve (𝓡 2) F} (hd : IsMinimalFamily d)
    {a : SimpleClosedCurve (𝓡 2) F} (hat : a.IsGenericTo d)
    (ha : ∀ z, ¬ LoopHomotopic a.toFun fun _ => z) {i : ι}
    (hi : ¬ (a.IsMinimalWith (d i) ∧ (d i).IsMinimalWith a)) :
    ∃ (d' : ι → SimpleClosedCurve (𝓡 2) F) (a' : SimpleClosedCurve (𝓡 2) F),
      IsMinimalFamily d' ∧ a'.IsGenericTo d' ∧ a'.IsHomotopicTo a ∧
      (∀ j, (d' j).IsHomotopicTo (d j)) ∧
      ∑ j, (a'.range ∩ (d' j).range).ncard < ∑ j, (a.range ∩ (d j).range).ncard := by
  classical
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) F
  have : PathConnectedSpace F := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨E, _, p, hp, hps, _, _⟩ := exists_simplyConnected_covering (X := F)
    (exists_nhds_loops_nullhomotopic_of_model (𝓡 2) (M := F))
  set b := d i
  obtain ⟨β, A₀, φ₀, φ₁, u, v, hβ, hA₀, hφ, hφ', hfree₀, hu, hv⟩ :=
    (isMinimalWith_or_exists_return o (hat.transverse i) hp hps).resolve_left hi
  obtain ⟨A, Â, x₀, x₁, ε, hε, hAr, hAfun, hÂ, hx, hx', he₀, he₁⟩ :=
    exists_segment_of_return o (hat.transverse i) hp hps ha hβ hA₀ hφ hφ' hfree₀ hu hv
  have hfree : ∀ t ∈ Ioo φ₀ φ₁, b t ∉ A.range := hAr ▸ hfree₀
  have hAt : ∀ g : SimpleClosedCurve (𝓡 2) F, a.IsTransverse g → A.IsTransverse g := fun g h =>
    h.of_range_eq hAr rfl
  have hA₀b : A x₀ = b φ₀ := by rw [← hÂ, ← he₀, hβ]
  have hA₁b : A x₁ = b φ₁ := by
    rw [← hβ, he₁, hÂ, show A.toFun (x₁ - 1) = A x₁ from A.periodic.sub_eq x₁]
  -- the finitely many points which the parallel is to avoid
  set Z : Set F := ⋃ j, ⋃ k, {z | j ≠ i ∧ (z ∈ a.range ∨ (k ≠ i ∧ k ≠ j ∧ z ∈ (d k).range)) ∧
    z ∈ (d j).range} with hZ
  have hZfin : Z.Finite := by
    refine finite_iUnion fun j => finite_iUnion fun k => ?_
    by_cases hkj : k = j
    · refine (finite_inter_range o (hat.transverse j)).subset fun z hz => ⟨?_, hz.2.2⟩
      exact hz.2.1.resolve_right fun h => h.2.1 hkj
    · refine ((finite_inter_range o (hat.transverse j)).union
        (finite_inter_range o (hd.transverse hkj))).subset fun z hz => ?_
      exact hz.2.1.imp (fun h => ⟨h, hz.2.2⟩) fun h => ⟨h.2.2, hz.2.2⟩
  have hZb : ∀ z ∈ Z, z ∉ b.range := by
    intro z hz hzb
    obtain ⟨j, k, hji, hzjk, hzj⟩ := mem_iUnion₂.1 hz
    rcases hzjk with hza | ⟨hki, hkj, hzk⟩
    · exact disjoint_left.1 (hat.triple j i hji) ⟨hza, hzj⟩ hzb
    · exact disjoint_left.1 (hd.triple k j i hkj hki.symm hji.symm) ⟨hzk, hzj⟩ hzb
  obtain ⟨f, hf, hfb, -⟩ := exists_annularBand_subset o isOpen_univ (subset_univ b.range)
  have hev : ∀ᶠ r in 𝓝 (0 : ℝ), (∀ z ∈ Z, z ∉ (hf.parallel r).range) ∧ ∀ j, j ≠ i →
      (hf.parallel r).IsTransverse (d j) ∧
        ((hf.parallel r).range ∩ (d j).range).ncard = (b.range ∩ (d j).range).ncard := by
    refine ((eventually_all_finite hZfin).2 fun z hz => ?_).and (eventually_all.2 fun j => ?_)
    · by_cases h : z ∈ Set.range f
      · have hne : (0 : ℝ) ≠ bandHeight f z := fun h0 =>
          hZb z hz (hfb ▸ hf.mem_range_parallel_iff.2 ⟨h, h0.symm⟩)
        filter_upwards [eventually_ne_nhds hne] with r hr hmem
        exact hr (hf.mem_range_parallel_iff.1 hmem).2.symm
      · exact Eventually.of_forall fun r hr => h (hf.mem_range_parallel_iff.1 hr).1
    · by_cases hji : j = i
      · exact Eventually.of_forall fun r h => absurd hji h
      · filter_upwards [hf.eventually_ncard_eq o (g := d j)
          (hfb.symm ▸ hd.transverse (Ne.symm hji))] with r hr _
        rwa [hfb] at hr
  obtain ⟨δ, hδ, hδev⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨r, hr, hrδ, hrA, hrcard⟩ := hf.exists_parallel_arc o (g := A)
    (hfb.symm ▸ (hAt b (hat.transverse i)).symm) hx hx' (hfb.symm ▸ ⟨φ₀, hA₀b.symm⟩) hδ
  obtain ⟨hZr, hcount⟩ := hδev (show dist r 0 < δ by rwa [Real.dist_eq, sub_zero])
  set b' := hf.parallel r
  have hbb' : Disjoint b.range b'.range := hfb ▸ hf.disjoint_parallel (Ne.symm hr)
  -- the surgery
  set K := b'.range ∪ ⋃ j : {j // j ≠ i}, (d j).range with hKdef
  have hK : IsClosed K := b'.isCompact_range.isClosed.union
    (isClosed_iUnion_of_finite fun j => (d j.1).isCompact_range.isClosed)
  have hend : ∀ {x φ}, A x = b φ → ∀ j, j ≠ i → b φ ∉ (d j).range := fun {x φ} e j hji h =>
    disjoint_left.1 (hat.triple i j (Ne.symm hji)) ⟨hAr ▸ ⟨x, e⟩, φ, rfl⟩ h
  have hoffK : ∀ {x φ}, A x = b φ → A x ∉ K := by
    intro x φ e h
    rw [e] at h
    rcases h with h | h
    · exact disjoint_left.1 hbb' ⟨φ, rfl⟩ h
    · obtain ⟨⟨j, hji⟩, hj⟩ := mem_iUnion.1 h
      exact hend e j hji hj
  obtain ⟨γ, -, hγK, hγt, jz, hjz, hγA, -⟩ := exists_surgery_loopHomotopic_pow o isOpen_univ
    (subset_univ A.range) (subset_univ b.range) (hAt b (hat.transverse i)) hp hps hβ hÂ
    (m := 1) hx hx' hφ hφ' he₀ (by simpa using he₁) hfree hK (hoffK hA₀b) (hoffK hA₁b)
  have hres : ∀ S ⊆ K, γ.range ∩ S = (A.toFun '' Ioo x₀ x₁ ∪ b.toFun '' Ioo φ₀ φ₁) ∩ S :=
    fun S hS => by
      have := congrArg (· ∩ S) hγK
      simpa only [inter_assoc, inter_eq_right.2 hS] using this
  have hjK : ∀ {j}, j ≠ i → (d j).range ⊆ K := fun {j} hj =>
    subset_union_of_subset_right (subset_iUnion (fun j : {j // j ≠ i} => (d j.1).range) ⟨j, hj⟩) _
  set d' := Function.update d i b' with hd'
  have hd'i : d' i = b' := Function.update_self ..
  have hd'j : ∀ {j}, j ≠ i → d' j = d j := fun hj => Function.update_of_ne hj ..
  have hhom : LoopHomotopic b.toFun b'.toFun :=
    ⟨fun q => f (q.2, q.1 * r), hf.contMDiff.continuous.comp (by fun_prop),
      fun t => by rw [← hfb]; simp; rfl, fun t => by simp; rfl,
      fun s t => hf.periodic t _⟩
  obtain ⟨hmove, hh, hmove'⟩ := exists_isIsotopicToIdIn_parallel o isOpen_univ hf
    (subset_univ _) r 0
  obtain ⟨Φ, hΦ, -, hΦ0, rfl, -⟩ := hh.isCompactlyIsotopicToId
  have hwall : ∀ z, z ∈ b'.range ↔ Φ 1 z ∈ b.range := by
    refine fun z => ⟨?_, ?_⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t, by rw [hmove' t, hfb]⟩
    · rintro ⟨t, ht⟩
      exact ⟨t, (Φ 1).injective ((hmove' t).trans (by rw [hfb, ht]; rfl))⟩
  have hpre : ∀ (ψ : ℝ → F), (fun t => Φ 1 (ψ t)) ⁻¹' b.range = ψ ⁻¹' b'.range := fun ψ =>
    Set.ext fun t => (hwall (ψ t)).symm
  have hstrict : (γ.range ∩ (d' i).range).ncard < (a.range ∩ b.range).ncard := by
    rw [hd'i, hres _ subset_union_left, union_inter_distrib_right,
      (hbb'.mono_left (image_subset_range b.toFun _)).inter_eq, union_empty, inter_comm]
    refine hrcard.trans_lt ?_
    rw [hfb, ← hAr]
    refine ncard_lt_ncard ⟨fun z hz => ⟨image_subset_range _ _ hz.2, hz.1⟩, fun h => ?_⟩
      (finite_inter_range o (hAt _ (hat.transverse i)))
    obtain ⟨t, htI, hta⟩ := (h ⟨⟨x₀, rfl⟩, φ₀, hA₀b.symm⟩).2
    linarith [A.injOn_Ico x₀ ⟨le_rfl, by linarith⟩ ⟨htI.1.le, htI.2.trans_lt hx'⟩ hta.symm,
      htI.1]
  refine ⟨d', γ, ⟨fun j k hjk => ?_, fun j k hjk => ?_, fun j k l hjk hlj hlk => ?_⟩,
    ⟨fun j => ?_, fun j k hjk => ?_⟩, ?_, fun j => ?_, ?_⟩
  · rcases eq_or_ne j i with rfl | hj
    · rw [hd'i, hd'j (Ne.symm hjk)]
      exact (hcount k (Ne.symm hjk)).1
    rcases eq_or_ne k i with rfl | hk
    · rw [hd'i, hd'j hj]
      exact (hcount j hj).1.symm
    · rw [hd'j hj, hd'j hk]
      exact hd.transverse hjk
  · rcases eq_or_ne j i with rfl | hj
    · rw [hd'i, hd'j (Ne.symm hjk)]
      intro ψ hψ
      rw [(hcount k (Ne.symm hjk)).2, ← hpre]
      obtain ⟨H, hH, hH0, hH1, hHp⟩ := hψ
      have hψc : Continuous ψ := by
        rw [show ψ = fun t => H (1, t) from funext fun t => (hH1 t).symm]
        fun_prop
      have hψp : Periodic ψ 1 := fun t => by rw [← hH1, ← hH1, hHp]
      refine hd.minimal hjk _ (LoopHomotopic.trans ⟨H, hH, hH0, hH1, hHp⟩
        ⟨fun q => Φ q.1 (ψ q.2), hΦ.continuous.comp (continuous_fst.prodMk
          (hψc.comp continuous_snd)), fun t => hΦ0 _, fun t => rfl,
          fun s t => congrArg (Φ s) (hψp t)⟩)
    rcases eq_or_ne k i with rfl | hk
    · rw [hd'i, hd'j hj]
      intro ψ hψ
      rw [inter_comm, (hcount j hj).2, inter_comm]
      exact hd.minimal hjk ψ (hhom.trans hψ)
    · rw [hd'j hj, hd'j hk]
      exact hd.minimal hjk
  · have hoff : ∀ {j k}, j ≠ i → k ≠ i → j ≠ k →
        Disjoint ((d j).range ∩ (d k).range) b'.range := fun {j k} hj hk hjk =>
      disjoint_left.2 fun z hz hzb => hZr z
        (mem_iUnion₂.2 ⟨k, j, hk, .inr ⟨hj, hjk, hz.1⟩, hz.2⟩) hzb
    rcases eq_or_ne l i with rfl | hl
    · rw [hd'i, hd'j (Ne.symm hlj), hd'j (Ne.symm hlk)]
      exact hoff (Ne.symm hlj) (Ne.symm hlk) hjk
    rcases eq_or_ne j i with rfl | hj
    · rw [hd'i, hd'j (Ne.symm hjk), hd'j hl]
      exact disjoint_left.2 fun z hz hzl =>
        disjoint_left.1 (hoff (Ne.symm hjk) hl (Ne.symm hlk)) ⟨hz.2, hzl⟩ hz.1
    rcases eq_or_ne k i with rfl | hk
    · rw [hd'i, hd'j hj, hd'j hl]
      exact disjoint_left.2 fun z hz hzl =>
        disjoint_left.1 (hoff hj hl (Ne.symm hlj)) ⟨hz.1, hzl⟩ hz.2
    · rw [hd'j hj, hd'j hk, hd'j hl]
      exact hd.triple j k l hjk hlj hlk
  · rcases eq_or_ne j i with rfl | hj
    · rw [hd'i]
      exact hγt b' subset_union_left hrA.symm (isTransverse_of_disjoint hbb')
    · rw [hd'j hj]
      exact hγt _ (hjK hj) (hAt _ (hat.transverse j)) (hd.transverse (Ne.symm hj))
  · refine disjoint_left.2 fun z hz hzk => ?_
    -- a common point lies on one of the two arcs
    have hsub : ∀ j, (d' j).range ⊆ K := fun j => by
      rcases eq_or_ne j i with rfl | hj
      exacts [hd'i ▸ subset_union_left, hd'j hj ▸ hjK hj]
    have hz' : z ∈ A.toFun '' Ioo x₀ x₁ ∪ b.toFun '' Ioo φ₀ φ₁ :=
      ((hres _ (hsub j)).subset hz).1
    rcases hz' with ⟨t, -, rfl⟩ | ⟨t, -, rfl⟩
    · have hta : A t ∈ a.range := hAr ▸ ⟨t, rfl⟩
      rcases eq_or_ne j i with rfl | hj
      · rw [hd'i] at hz
        rw [hd'j (Ne.symm hjk)] at hzk
        exact hZr _ (mem_iUnion₂.2 ⟨k, k, Ne.symm hjk, .inl hta, hzk⟩) hz.2
      rcases eq_or_ne k i with rfl | hk
      · rw [hd'i] at hzk
        rw [hd'j hj] at hz
        exact hZr _ (mem_iUnion₂.2 ⟨j, j, hj, .inl hta, hz.2⟩) hzk
      · rw [hd'j hj] at hz
        rw [hd'j hk] at hzk
        exact disjoint_left.1 (hat.triple j k hjk) ⟨hta, hz.2⟩ hzk
    · rcases eq_or_ne j i with rfl | hj
      · rw [hd'i] at hz
        exact disjoint_left.1 hbb' ⟨t, rfl⟩ hz.2
      rcases eq_or_ne k i with rfl | hk
      · rw [hd'i] at hzk
        exact disjoint_left.1 hbb' ⟨t, rfl⟩ hzk
      · rw [hd'j hj] at hz
        rw [hd'j hk] at hzk
        exact disjoint_left.1 (hd.triple j k i hjk (Ne.symm hj) (Ne.symm hk)) ⟨hz.2, hzk⟩ ⟨t, rfl⟩
  · rw [Int.natAbs_one] at hjz
    obtain rfl | rfl := show jz = 1 ∨ jz = -1 by omega
    · exact ⟨ε, hε, by simpa [hAfun] using hγA⟩
    · refine ⟨-ε, ?_, by simpa [hAfun] using hγA⟩
      rcases hε with rfl | rfl <;> norm_num
  · rcases eq_or_ne j i with rfl | hj
    · rw [hd'i]
      exact ⟨1, .inl rfl, by simpa using hhom.symm⟩
    · rw [hd'j hj]
      exact .refl _
  · refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
    · rcases eq_or_ne j i with rfl | hj
      · exact hstrict.le
      · rw [hd'j hj, hres _ (hjK hj), union_inter_distrib_right]
        have hcA : (d j).IsTransverse A := (hAt _ (hat.transverse j)).symm
        have harc := (hd.minimal hj).ncard_inter_arc_le o (hd.transverse hj) hcA hp hβ hÂ hφ hφ'
          (y₀ := x₀) (y₁ := x₁ - 1) (by linarith) (by linarith) he₀ he₁
          (hend hA₀b j hj) (hend hA₁b j hj)
        have hfin := finite_inter_range o hcA
        refine (ncard_union_le _ _).trans ?_
        rw [inter_comm (b.toFun '' _), inter_comm (A.toFun '' _)]
        refine (Nat.add_le_add_left harc _).trans ?_
        rw [← ncard_union_eq
          (show Disjoint ((d j).range ∩ A.toFun '' Ioo x₀ x₁)
              ((d j).range ∩ A.toFun '' Ioo (x₁ - 1) x₀) from
            disjoint_left.2 fun z ⟨_, s, hs, hsz⟩ ⟨_, t, ht, htz⟩ => by
            linarith [hs.1, ht.2, A.injOn_Ico (x₁ - 1) ⟨by linarith [hs.1], by linarith [hs.2]⟩
              ⟨ht.1.le, by linarith [ht.2]⟩ (hsz.trans htz.symm)])
          (hfin.subset (inter_subset_inter_right _ (image_subset_range _ _)))
          (hfin.subset (inter_subset_inter_right _ (image_subset_range _ _))),
          ← inter_union_distrib_left,
          inter_comm, ← hAr]
        exact ncard_le_ncard (inter_subset_inter_left _
          (union_subset (image_subset_range _ _) (image_subset_range _ _)))
          (inter_comm (d j).range A.range ▸ hfin)
    · exact hstrict

omit [CompactSpace F] in
/-- Finitely many curves, none null-homotopic, are homotopic to a minimal family. -/
theorem exists_isMinimalFamily (o : ManifoldOrientation (𝓡 2) F) :
    ∀ {n : ℕ} (c : Fin n → SimpleClosedCurve (𝓡 2) F),
      (∀ i z, ¬ LoopHomotopic (c i).toFun fun _ => z) →
      ∃ d, IsMinimalFamily d ∧ ∀ i, (d i).IsHomotopicTo (c i) := by
  intro n
  induction n with
  | zero => exact fun c _ => ⟨c, ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩,
      fun i => i.elim0⟩
  | succ n ih =>
    intro c hc
    obtain ⟨d₀, hd₀, hd₀c⟩ := ih (fun i => c i.succ) fun i => hc i.succ
    obtain ⟨a₀, ha₀c, ha₀⟩ := exists_isGenericTo o hd₀.transverse (c 0)
    suffices h : ∀ k (d : Fin n → SimpleClosedCurve (𝓡 2) F) (a : SimpleClosedCurve (𝓡 2) F),
        IsMinimalFamily d → a.IsGenericTo d → a.IsHomotopicTo (c 0) →
        (∀ i, (d i).IsHomotopicTo (c i.succ)) → ∑ i, (a.range ∩ (d i).range).ncard = k →
        ∃ d', IsMinimalFamily d' ∧ ∀ i, (d' i).IsHomotopicTo (c i) from
      h _ d₀ a₀ hd₀ ha₀ ha₀c hd₀c rfl
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ihk =>
      intro d a hd ha hac hdc hk
      by_cases hall : ∀ i, a.IsMinimalWith (d i) ∧ (d i).IsMinimalWith a
      · exact ⟨Fin.cons a d, hd.cons ha hall, fun i => by
          cases i using Fin.cases with
          | zero => simpa using hac
          | succ i => simpa using hdc i⟩
      push Not at hall
      obtain ⟨i, hi⟩ := hall
      obtain ⟨d', a', hd', ha', haa, hdd, hlt⟩ :=
        exists_fewer_crossings o hd ha (hac.not_null (hc 0)) (i := i) fun h => hi h.1 h.2
      exact ihk _ (hk ▸ hlt) d' a' hd' ha' (haa.trans hac) (fun i => (hdd i).trans (hdc i)) rfl

/-- Finitely many curves, none null-homotopic, are homotopic to curves of which any two are
disjoint as soon as some curves homotopic to them are. -/
theorem exists_disjoint_of_homotopicTo (o : ManifoldOrientation (𝓡 2) F) {n : ℕ}
    (c : Fin n → SimpleClosedCurve (𝓡 2) F)
    (hc : ∀ i z, ¬ LoopHomotopic (c i).toFun fun _ => z) :
    ∃ d : Fin n → SimpleClosedCurve (𝓡 2) F, (∀ i, (d i).IsHomotopicTo (c i)) ∧
      ∀ i j, i ≠ j → ∀ x y : SimpleClosedCurve (𝓡 2) F, x.IsHomotopicTo (c i) →
        y.IsHomotopicTo (c j) → Disjoint x.range y.range → Disjoint (d i).range (d j).range := by
  obtain ⟨d, hd, hdc⟩ := exists_isMinimalFamily o c hc
  refine ⟨d, hdc, fun i j hij x y hx hy hxy => ?_⟩
  obtain ⟨h, hh, him⟩ := exists_isCompactlyIsotopicToId_image_iUnion_eq_of_not_loopHomotopic o
    (x := fun _ : Fin 1 => x) (y := fun _ => d i)
    (fun k l hkl => absurd (Subsingleton.elim k l) hkl) (fun _ => hx.not_null (hc i))
    (fun k l hkl => absurd (Subsingleton.elim k l) hkl) fun _ => hx.trans (hdc i).symm
  simp only [iUnion_const] at him
  obtain ⟨ε, hε, hyd⟩ := (hdc j).trans hy.symm
  obtain ⟨Φ, hΦ, -, h0, rfl, -⟩ := hh
  have hyc : Continuous fun t => y (ε * t) := y.contMDiff_toFun.continuous.comp (by fun_prop)
  have hψ : LoopHomotopic (d j).toFun fun t => Φ 1 (y (ε * t)) :=
    hyd.trans ⟨fun q => Φ q.1 (y (ε * q.2)),
      hΦ.continuous.comp (continuous_fst.prodMk (hyc.comp continuous_snd)), fun t => h0 _,
      fun t => rfl, fun s t => congrArg (Φ s) (by
        rcases hε with rfl | rfl
        · simpa using y.periodic t
        · rw [mul_add, show (-1 : ℝ) * t + -1 * 1 = -1 * t - 1 by ring]
          exact y.periodic.sub_eq _)⟩
  have hempty : Ico (0 : ℝ) 1 ∩ (fun t => Φ 1 (y (ε * t))) ⁻¹' (d i).range = ∅ := by
    refine eq_empty_of_forall_notMem fun t ht => ?_
    obtain ⟨z, hzx, hz⟩ := him.symm.subset ht.2
    exact disjoint_left.1 hxy hzx ⟨ε * t, ((Φ 1).injective hz).symm⟩
  have := hd.minimal hij _ hψ
  rw [hempty, encard_empty, nonpos_iff_eq_zero, Nat.cast_eq_zero,
    ncard_eq_zero (finite_inter_range o (hd.transverse hij))] at this
  exact disjoint_iff_inter_eq_empty.2 this

end SimpleClosedCurve

end Canon
