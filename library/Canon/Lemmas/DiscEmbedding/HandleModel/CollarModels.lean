/-
Models of stages with a collar in front of their attaching edges.
-/
import Canon.Lemmas.DiscEmbedding.Grope.TorusSources
import Canon.Lemmas.DiscEmbedding.HandleModel.StageModels
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Models with a collar in front

A collar of the attaching edges in front of models of a stage gives models of the same children on
the outer edges of the collar: the outer annulus of each disc carries the collar and the models
are stretched over the rest. The collars used are those between two readings of a framed circle,
at two levels and with fibres which differ by a rotation.

## Main results

* `DiscEmbedding.StageModels.exists_extendCollar`: models with a collar in front.
-/

open Set Metric Function Topology
open scoped Real Manifold ContDiff

namespace DiscEmbedding

noncomputable section

variable {X : Type*} [TopologicalSpace X]

/-- The stretch of the plane which fixes the disc of radius `c` and takes the circle of radius
`(1 + c) / 2` to the unit circle. -/
def stretch (c : ℝ) (a : ℂ) : ℂ := (2 - c / max c ‖a‖) • a

theorem stretch_of_le {c : ℝ} (hc : 0 < c) {a : ℂ} (ha : ‖a‖ ≤ c) : stretch c a = a := by
  rw [stretch, max_eq_left ha, div_self hc.ne']
  norm_num

theorem norm_stretch {c : ℝ} (hc : 0 < c) {a : ℂ} (ha : c ≤ ‖a‖) :
    ‖stretch c a‖ = 2 * ‖a‖ - c := by
  have h := hc.trans_le ha
  have hd := (div_le_one h).2 ha
  rw [stretch, max_eq_right ha, norm_smul, Real.norm_of_nonneg (by linarith)]
  field_simp

theorem norm_stretch_le_iff {c : ℝ} (hc : 0 < c) {a : ℂ} : ‖stretch c a‖ ≤ c ↔ ‖a‖ ≤ c := by
  refine ⟨fun h => ?_, fun h => by rwa [stretch_of_le hc h]⟩
  by_contra hlt
  rw [norm_stretch hc (not_le.1 hlt).le] at h
  linarith

theorem continuous_stretch {c : ℝ} (hc : 0 < c) : Continuous (stretch c) :=
  (continuous_const.sub (continuous_const.div (continuous_const.max continuous_norm)
    fun _ => (hc.trans_le (le_max_left _ _)).ne')).smul continuous_id

theorem injective_stretch {c : ℝ} (hc : 0 < c) : Injective (stretch c) := by
  intro a b h
  have hn : ‖a‖ = ‖b‖ := by
    rcases le_total ‖a‖ c with ha | ha <;> rcases le_total ‖b‖ c with hb | hb
    · rw [stretch_of_le hc ha, stretch_of_le hc hb] at h
      rw [h]
    · have h' := congrArg norm h
      rw [stretch_of_le hc ha, norm_stretch hc hb] at h'
      linarith
    · have h' := congrArg norm h
      rw [norm_stretch hc ha, stretch_of_le hc hb] at h'
      linarith
    · have h' := congrArg norm h
      rw [norm_stretch hc ha, norm_stretch hc hb] at h'
      linarith
  rw [stretch, stretch, hn] at h
  have h1 : c / max c ‖b‖ ≤ 1 := (div_le_one (hc.trans_le (le_max_left _ _))).2 (le_max_left _ _)
  exact smul_right_injective ℂ (by linarith) h

theorem exists_stretch_eq {c : ℝ} (hc : 0 < c) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ∃ a : ℂ, ‖a‖ ≤ max c ((1 + c) / 2) ∧ stretch c a = w := by
  rcases le_total ‖w‖ c with h | h
  · exact ⟨w, h.trans (le_max_left _ _), stretch_of_le hc h⟩
  have hp := hc.trans_le h
  have hn : ‖(((‖w‖ + c) / 2) / ‖w‖) • w‖ = (‖w‖ + c) / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hp.ne']
  refine ⟨(((‖w‖ + c) / 2) / ‖w‖) • w, le_max_of_le_right (by rw [hn]; linarith), ?_⟩
  rw [stretch, hn, max_eq_right (by linarith), smul_smul]
  convert one_smul ℝ w using 2
  field_simp
  ring

namespace StageModels

variable {ι κ : Type} {α : ι → ℂ × ℂ → X} {U : Set X}

/-- **Models with a collar in front.** If collars `h` in `U'` lead from the edges `β` to the
attaching edges `α`, off the models and off one another, the models grow over them: there are
models of the same children on `β` with the same attaching maps of the children, whose images are
the old ones with the collars, off the edge above the same fibre coordinates. -/
theorem exists_extendCollar [Finite κ] (S : StageModels κ α U)
    (hS : ∀ c, ∀ z ∈ closedBall (0 : ℂ × ℂ) 1, ‖(S.child c z).1‖ < 1)
    (hαU : ∀ i, Disjoint (α i '' handleEdge) U) {U' : Set X} (hU : U ⊆ U')
    (h : ι → ℝ × (ℂ × ℂ) → X) (hc : ∀ i, ContinuousOn (h i) (Icc 0 1 ×ˢ handleEdge))
    (hi : ∀ i, InjOn (h i) (Icc 0 1 ×ˢ handleEdge))
    (h1 : ∀ i, EqOn (fun z => h i (1, z)) (α i) handleEdge)
    (hin : ∀ i, MapsTo (h i) (Ioc 0 1 ×ˢ handleEdge) U')
    (hoff : ∀ i j, Disjoint (h i '' (Ico 0 1 ×ˢ handleEdge))
      (S.map j '' handleModel (S.family j)))
    (hpair : Pairwise (Disjoint on fun i => h i '' (Icc 0 1 ×ˢ handleEdge))) :
    ∃ S' : StageModels κ (fun i z => h i (0, z)) U', S'.parent = S.parent ∧
      S'.child = S.child ∧ S'.back = S.back ∧
      (∀ c, EqOn (S'.attach c) (S.attach c) handleEdge) ∧
      (∀ i, S'.map i '' handleModel (S'.family i) =
        S.map i '' handleModel (S.family i) ∪ h i '' (Icc 0 1 ×ˢ handleEdge)) ∧
      (∀ (i : ι) (A : Set ℂ), S.map i '' (handleModel (S.family i) ∩ {z | z.2 ∈ A}) ∪
          h i '' (Ioc 0 1 ×ˢ (handleEdge ∩ {z | z.2 ∈ A})) ⊆
        S'.map i '' (handleModel (S'.family i) ∩ {z | ‖z.1‖ < 1 ∧ z.2 ∈ A})) ∧
      S'.rest = U' \ ⋃ i,
        (S.map i '' handleModel (S.family i) ∪ h i '' (Icc 0 1 ×ˢ handleEdge)) := by
  classical
  have := Fintype.ofFinite κ
  obtain ⟨c, hc0, hc1, hcS⟩ : ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      ∀ d, ∀ z ∈ closedBall (0 : ℂ × ℂ) 1, ‖(S.child d z).1‖ ≤ c := by
    have hK : IsCompact (⋃ d, (fun z => ‖(S.child d z).1‖) '' closedBall (0 : ℂ × ℂ) 1) :=
      isCompact_iUnion fun d => (isCompact_closedBall _ _).image_of_continuousOn
        ((S.isLevelled d).isHandleMap.continuousOn.fst.norm)
    have hne : (insert (1 / 2 : ℝ)
        (⋃ d, (fun z => ‖(S.child d z).1‖) '' closedBall (0 : ℂ × ℂ) 1)).Nonempty :=
      insert_nonempty _ _
    obtain ⟨c, hcmem, hmax⟩ := (hK.insert (1 / 2 : ℝ)).exists_isGreatest hne
    refine ⟨c, (by norm_num : (0 : ℝ) < 1 / 2).trans_le (hmax (mem_insert _ _)), ?_,
      fun d z hz => hmax (Or.inr (mem_iUnion.2 ⟨d, z, hz, rfl⟩))⟩
    rcases hcmem with rfl | hm
    · norm_num
    obtain ⟨d, z, hz, rfl⟩ := mem_iUnion.1 hm
    exact hS d z hz
  set m : ℝ := (1 + c) / 2 with hm
  have hcm : c < m := by rw [hm]; linarith
  have hm1 : m < 1 := by rw [hm]; linarith
  let σ : ℂ × ℂ → ℂ × ℂ := fun z => (stretch c z.1, z.2)
  let τ : ℂ × ℂ → ℝ × (ℂ × ℂ) := fun z => ((1 - ‖z.1‖) / (1 - m), (‖z.1‖⁻¹ • z.1, z.2))
  let F : ι → ℂ × ℂ → X := fun i z => if ‖z.1‖ ≤ m then S.map i (σ z) else h i (τ z)
  have hfam : ∀ i (z : ℂ × ℂ), z ∈ closedBall (0 : ℂ × ℂ) 1 → c < ‖z.1‖ →
      z ∈ handleModel (S.family i) := fun i z hz hlt => ⟨hz, fun hmem => by
    obtain ⟨d, u, hu, rfl⟩ := mem_iUnion.1 hmem
    exact (hcS d.1 u hu.1).not_gt hlt⟩
  have hσm : ∀ z, ‖z.1‖ ≤ m → ‖z.2‖ ≤ 1 → σ z ∈ closedBall (0 : ℂ × ℂ) 1 := fun z h1 h2 => by
    refine mem_handle ?_ h2
    rcases le_total ‖z.1‖ c with hle | hle
    · show ‖stretch c z.1‖ ≤ 1
      rw [stretch_of_le hc0 hle]
      linarith
    · show ‖stretch c z.1‖ ≤ 1
      rw [norm_stretch hc0 hle]
      linarith
  have hσD : ∀ i, ∀ z ∈ handleModel (S.family i), ‖z.1‖ ≤ m → σ z ∈ handleModel (S.family i) := by
    intro i z hz h1
    rcases le_or_gt ‖z.1‖ c with hle | hlt
    · rwa [show σ z = z from Prod.ext (stretch_of_le hc0 hle) rfl]
    · exact hfam i _ (hσm z h1 (handle_bound hz.1).2)
        (lt_of_not_ge fun h => hlt.not_ge ((norm_stretch_le_iff hc0).1 h))
  have hτ : ∀ z ∈ closedBall (0 : ℂ × ℂ) 1, m ≤ ‖z.1‖ → τ z ∈ Icc (0 : ℝ) 1 ×ˢ handleEdge := by
    intro z hz hmz
    have hp : 0 < ‖z.1‖ := lt_of_lt_of_le (by linarith) hmz
    have hn : ‖‖z.1‖⁻¹ • z.1‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hp.ne']
    refine ⟨⟨div_nonneg ?_ ?_, (div_le_one ?_).2 ?_⟩, mem_handle hn.le (handle_bound hz).2, hn⟩
    all_goals linarith [(handle_bound hz).1]
  have hτinj : ∀ z ∈ closedBall (0 : ℂ × ℂ) 1, ∀ w ∈ closedBall (0 : ℂ × ℂ) 1, m ≤ ‖z.1‖ →
      m ≤ ‖w.1‖ → τ z = τ w → z = w := by
    intro z _ w _ hmz hmw he
    obtain ⟨e1, e2, e3⟩ : (1 - ‖z.1‖) / (1 - m) = (1 - ‖w.1‖) / (1 - m) ∧
        ‖z.1‖⁻¹ • z.1 = ‖w.1‖⁻¹ • w.1 ∧ z.2 = w.2 := by simpa [τ, Prod.ext_iff] using he
    rw [div_left_inj' (by linarith), sub_right_inj] at e1
    refine Prod.ext (smul_right_injective ℂ (inv_ne_zero (?_ : ‖w.1‖ ≠ 0)) ?_) e3
    · linarith
    · show ‖w.1‖⁻¹ • z.1 = ‖w.1‖⁻¹ • w.1
      rw [← e2, e1]
  -- where the map is the stretched model and where it is the collar
  have hFold : ∀ i z, ‖z.1‖ ≤ m → F i z = S.map i (σ z) := fun i z h => if_pos h
  have hFnew : ∀ i, ∀ z ∈ handleModel (S.family i), m ≤ ‖z.1‖ → F i z = h i (τ z) := by
    intro i z hz hmz
    rcases hmz.eq_or_lt with he | hlt
    · rw [hFold i z he.ge]
      have hp : 0 < ‖z.1‖ := lt_of_lt_of_le (by linarith) hmz
      have hn : ‖(σ z).1‖ = 1 := by
        show ‖stretch c z.1‖ = 1
        rw [norm_stretch hc0 (by linarith), ← he, hm]
        ring
      have hτz : τ z = (1, σ z) := by
        refine Prod.ext ?_ (Prod.ext ?_ rfl)
        · show (1 - ‖z.1‖) / (1 - m) = 1
          rw [← he, div_self (by linarith)]
        · show ‖z.1‖⁻¹ • z.1 = (2 - c / max c ‖z.1‖) • z.1
          rw [max_eq_right (by linarith)]
          congr 1
          field_simp
          rw [← he, hm]
          ring
      have hE : σ z ∈ handleEdge := ⟨hσm z he.ge (handle_bound hz.1).2, hn⟩
      rw [hτz, S.eqOn_edge i hE, ← h1 i hE]
    · exact if_neg hlt.not_ge
  have hFimg : ∀ i, ∀ z ∈ handleModel (S.family i), ‖z.1‖ < 1 →
      F i z ∈ S.map i '' handleModel (S.family i) ∨ F i z ∈ h i '' (Ioo 0 1 ×ˢ handleEdge) := by
    intro i z hz hlt
    rcases le_or_gt ‖z.1‖ m with hle | hgt
    · exact Or.inl ⟨σ z, hσD i z hz hle, (hFold i z hle).symm⟩
    · obtain ⟨-, hE⟩ := hτ z hz.1 hgt.le
      refine Or.inr ⟨τ z, ⟨⟨div_pos ?_ ?_, (div_lt_one ?_).2 ?_⟩, hE⟩,
        (hFnew i z hz hgt.le).symm⟩
      all_goals linarith
  have hFpre : ∀ i, (∀ w ∈ handleModel (S.family i), ∃ z ∈ handleModel (S.family i),
      ‖z.1‖ < 1 ∧ z.2 = w.2 ∧ F i z = S.map i w) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ handleEdge, ∃ z ∈ handleModel (S.family i),
        (0 < t → ‖z.1‖ < 1) ∧ z.2 = u.2 ∧ F i z = h i (t, u) := by
    refine fun i => ⟨fun w hw => ?_, fun t ⟨ht0, ht1⟩ u hu => ?_⟩
    · obtain ⟨a, ha, hae⟩ := exists_stretch_eq hc0 (handle_bound hw.1).1
      rw [max_eq_right hcm.le] at ha
      have hmem : (a, w.2) ∈ handleModel (S.family i) := by
        rcases le_or_gt ‖a‖ c with hle | hlt
        · rwa [show (a, w.2) = w from Prod.ext ((stretch_of_le hc0 hle).symm.trans hae) rfl]
        · exact hfam i _ (mem_handle (by linarith) (handle_bound hw.1).2) hlt
      refine ⟨(a, w.2), hmem, ha.trans_lt hm1, rfl, ?_⟩
      rw [hFold i _ ha]
      exact congrArg (S.map i) (Prod.ext hae rfl)
    · set r : ℝ := 1 - t * (1 - m) with hr
      have hr1 : m ≤ r := by rw [hr]; nlinarith
      have hr2 : r ≤ 1 := by rw [hr]; nlinarith
      have hn : ‖(r : ℝ) • u.1‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith), hu.2, mul_one]
      have hmem : (r • u.1, u.2) ∈ handleModel (S.family i) :=
        hfam i _ (mem_handle (hn.le.trans hr2) (handle_bound hu.1).2) (by
          show c < ‖r • u.1‖
          linarith)
      refine ⟨_, hmem, fun ht => ?_, rfl, ?_⟩
      · show ‖r • u.1‖ < 1
        rw [hn, hr]
        nlinarith
      rw [hFnew i _ hmem (hn.symm ▸ hr1)]
      refine congrArg (h i) (Prod.ext ?_ (Prod.ext ?_ rfl))
      · show (1 - ‖r • u.1‖) / (1 - m) = t
        rw [hn, hr]
        field_simp [show (1 : ℝ) - m ≠ 0 by linarith]
        ring
      · show ‖r • u.1‖⁻¹ • r • u.1 = u.1
        rw [hn, smul_smul, inv_mul_cancel₀ (by linarith), one_smul]
  have hFimage : ∀ i, F i '' handleModel (S.family i) =
      S.map i '' handleModel (S.family i) ∪ h i '' (Icc 0 1 ×ˢ handleEdge) := by
    intro i
    refine subset_antisymm ?_ (union_subset ?_ ?_)
    · rintro _ ⟨z, hz, rfl⟩
      rcases le_or_gt ‖z.1‖ m with hle | hgt
      · exact Or.inl ⟨σ z, hσD i z hz hle, (hFold i z hle).symm⟩
      · exact Or.inr ⟨τ z, hτ z hz.1 hgt.le, (hFnew i z hz hgt.le).symm⟩
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨z, hz, -, -, he⟩ := (hFpre i).1 w hw
      exact ⟨z, hz, he⟩
    · rintro _ ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
      obtain ⟨z, hz, -, -, he⟩ := (hFpre i).2 t ht u hu
      exact ⟨z, hz, he⟩
  refine ⟨{ parent := S.parent
            child := S.child
            back := S.back
            map := F
            isLevelled := S.isLevelled
            disjoint := S.disjoint
            continuousOn := fun i => ?_
            injOn := fun i => ?_
            eqOn_edge := fun i z hz => ?_
            mapsTo := fun i z hz => ?_
            disjoint_map := fun i j hij => ?_ }, rfl, rfl, rfl, fun d z hz => ?_, hFimage,
            fun i A => union_subset ?_ ?_, ?_⟩
  · have hcl : IsClosed (handleModel (S.family i)) :=
      (S.isHandleFamily i).isCompact_handleModel.isClosed
    have hA : ContinuousOn (F i) (handleModel (S.family i) ∩ {z | ‖z.1‖ ≤ m}) :=
      ((S.continuousOn i).comp (((continuous_stretch hc0).comp continuous_fst).prodMk
        continuous_snd).continuousOn fun z hz => hσD i z hz.1 hz.2).congr
        fun z hz => hFold i z hz.2
    have hB : ContinuousOn (F i) (handleModel (S.family i) ∩ {z | m ≤ ‖z.1‖}) := by
      refine ((hc i).comp ?_ fun z hz => hτ z hz.1.1 hz.2).congr fun z hz => hFnew i z hz.1 hz.2
      have hne : ∀ z ∈ handleModel (S.family i) ∩ {z : ℂ × ℂ | m ≤ ‖z.1‖}, ‖z.1‖ ≠ 0 :=
        fun z hz => (lt_of_lt_of_le (by linarith) hz.2).ne'
      fun_prop (disch := assumption)
    refine ((hA.union_of_isClosed hB (hcl.inter (isClosed_le (by fun_prop) continuous_const))
      (hcl.inter (isClosed_le continuous_const (by fun_prop)))).mono fun z hz => ?_)
    exact (le_total ‖z.1‖ m).imp (⟨hz, ·⟩) (⟨hz, ·⟩)
  · intro z hz w hw he
    have hcross : ∀ z ∈ handleModel (S.family i), ∀ w ∈ handleModel (S.family i),
        ‖z.1‖ ≤ m → m < ‖w.1‖ → F i z ≠ F i w := by
      intro z hz w hw hzm hwm he
      obtain ⟨⟨ht0, -⟩, hE⟩ := hτ w hw.1 hwm.le
      rw [hFold i z hzm, hFnew i w hw hwm.le] at he
      refine disjoint_left.1 (hoff i i) ⟨τ w, ⟨⟨ht0, (div_lt_one ?_).2 ?_⟩, hE⟩, rfl⟩
        ⟨σ z, hσD i z hz hzm, he⟩
      all_goals linarith
    rcases le_or_gt ‖z.1‖ m with hzm | hzm <;> rcases le_or_gt ‖w.1‖ m with hwm | hwm
    · rw [hFold i z hzm, hFold i w hwm] at he
      have := Prod.ext_iff.1 (S.injOn i (hσD i z hz hzm) (hσD i w hw hwm) he)
      exact Prod.ext (injective_stretch hc0 this.1) this.2
    · exact absurd he (hcross z hz w hw hzm hwm)
    · exact absurd he.symm (hcross w hw z hz hwm hzm)
    · rw [hFnew i z hz hzm.le, hFnew i w hw hwm.le] at he
      exact hτinj z hz.1 w hw.1 hzm.le hwm.le (hi i (hτ z hz.1 hzm.le) (hτ w hw.1 hwm.le) he)
  · have hz1 : ‖z.1‖ = 1 := hz.2
    rw [hFnew i z (hfam i z hz.1 (by linarith)) (by linarith)]
    exact congrArg (h i) (Prod.ext (by simp [τ, hz1]) (by simp [τ, hz1]))
  · have hlt : ‖z.1‖ < 1 := hz.2
    rcases le_or_gt ‖z.1‖ m with hle | hgt
    · rw [hFold i z hle]
      rcases handleModel_cases (hσD i z hz.1 hle) with hE | hO
      · rw [S.eqOn_edge i hE, ← h1 i hE]
        exact hin i ⟨⟨one_pos, le_rfl⟩, hE⟩
      · exact hU (S.mapsTo i hO)
    · obtain ⟨⟨-, ht1⟩, hE⟩ := hτ z hz.1.1 hgt.le
      rw [hFnew i z hz.1 hgt.le]
      refine hin i ⟨⟨div_pos ?_ ?_, ht1⟩, hE⟩
      all_goals linarith
  · refine disjoint_left.2 ?_
    rintro y ⟨z, hz, rfl⟩ ⟨w, hw, hwy⟩
    have hsep : ∀ (k l : ι) (x : X), k ≠ l → x ∈ S.map k '' handleModel (S.family k) →
        x ∉ S.map l '' handleModel (S.family l) := by
      rintro k l _ hkl ⟨u, hu, rfl⟩ ⟨v, hv, hvu⟩
      rcases handleModel_cases hu with hu' | hu' <;> rcases handleModel_cases hv with hv' | hv'
      · rw [S.eqOn_edge k hu', ← h1 k hu', S.eqOn_edge l hv', ← h1 l hv'] at hvu
        exact disjoint_left.1 (hpair hkl) ⟨_, ⟨⟨zero_le_one, le_rfl⟩, hu'⟩, rfl⟩
          ⟨_, ⟨⟨zero_le_one, le_rfl⟩, hv'⟩, hvu⟩
      · exact disjoint_left.1 (hαU k) ⟨u, hu', (S.eqOn_edge k hu').symm⟩
          (hvu ▸ S.mapsTo l hv')
      · exact disjoint_left.1 (hαU l) ⟨v, hv', (S.eqOn_edge l hv').symm.trans hvu⟩
          (S.mapsTo k hu')
      · exact disjoint_left.1 (S.disjoint_map hkl) ⟨u, hu', rfl⟩ ⟨v, hv', hvu⟩
    have hI : ∀ k, h k '' (Ioo 0 1 ×ˢ handleEdge) ⊆ h k '' (Ico 0 1 ×ˢ handleEdge) := fun k =>
      image_mono (prod_mono Ioo_subset_Ico_self subset_rfl)
    have hI' : ∀ k, h k '' (Ioo 0 1 ×ˢ handleEdge) ⊆ h k '' (Icc 0 1 ×ˢ handleEdge) := fun k =>
      image_mono (prod_mono Ioo_subset_Icc_self subset_rfl)
    rcases hFimg i z hz.1 hz.2 with hi' | hi' <;> rcases hFimg j w hw.1 hw.2 with hj' | hj' <;>
      rw [hwy] at hj'
    · exact hsep i j _ hij hi' hj'
    · exact disjoint_left.1 (hoff j i) (hI j hj') hi'
    · exact disjoint_left.1 (hoff i j) (hI i hi') hj'
    · exact disjoint_left.1 (hpair hij) (hI' i hi') (hI' j hj')
  · refine (hFold _ _ ((hcS d z hz.1).trans hcm.le)).trans ?_
    exact congrArg (S.map _) (Prod.ext (stretch_of_le hc0 (hcS d z hz.1)) rfl)
  · rintro _ ⟨w, ⟨hw, hA⟩, rfl⟩
    obtain ⟨z, hz, hlt, hz2, he⟩ := (hFpre i).1 w hw
    exact ⟨z, ⟨hz, hlt, show z.2 ∈ A from hz2 ▸ hA⟩, he⟩
  · rintro _ ⟨⟨t, u⟩, ⟨ht, hu, hA⟩, rfl⟩
    obtain ⟨z, hz, hlt, hz2, he⟩ := (hFpre i).2 t (Ioc_subset_Icc_self ht) u hu
    exact ⟨z, ⟨hz, hlt ht.1, show z.2 ∈ A from hz2 ▸ hA⟩, he⟩
  · exact congrArg (U' \ ·) (iUnion_congr hFimage)

end StageModels

/-! ### Readings of a framed circle -/

section Reading

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- A framed circle at the parameter of a point of the unit circle. -/
theorem IsTube.apply_arg {C : ℂ × ℂ → M} (hC : IsTube J circlePeriods C) (s : ℝ) {a : ℂ}
    (ha : a = Complex.exp ((2 * π * s : ℝ) * Complex.I)) (x : ℝ) (w : ℂ) :
    C (⟨a.arg / (2 * π), x⟩, w) = C (⟨s, x⟩, w) := by
  refine (hC.eq_iff _ _).2 ⟨rfl, mem_circlePeriods.2
    ⟨toIocDiv Real.two_pi_pos (-π) (2 * π * s), Complex.ext ?_ (by simp)⟩⟩
  rw [Complex.sub_re, Complex.intCast_re]
  show _ = s - a.arg / (2 * π)
  rw [ha, Complex.arg_exp_mul_I, toIocMod, zsmul_eq_mul]
  field_simp
  ring

end Reading

end

end DiscEmbedding
