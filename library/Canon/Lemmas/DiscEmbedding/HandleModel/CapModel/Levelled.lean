/-
The twisted child with radial levels, and the rest of the handle in the plumbed disc.
-/
import Canon.Lemmas.DiscEmbedding.Endgame.HandleShrink
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.Back
import Canon.Lemmas.DiscEmbedding.HandleModel.RadialLevels
import Mathlib.Topology.CompactOpen

/-!
# The levelled twisted child

With radial levels the twisted child is a levelled handle map.  The rest of the handle is the
kinky handle with a collar of its back, and goes into the plumbed disc by pushing the back up
with the levels.

## Main definitions

* `DiscEmbedding.CapModel.levelKink`: the levelled twisted child.
* `DiscEmbedding.CapModel.levelBody`, `DiscEmbedding.CapModel.levelPlace`: the rest of the handle
  and its place in the plumbed disc.

## Main results

* `DiscEmbedding.CapModel.isLevelled_levelKink`: the child is levelled.
* `DiscEmbedding.CapModel.continuousOn_comp_levelPlace`,
  `DiscEmbedding.CapModel.injOn_comp_levelPlace`: the rest embeds.
-/

open Set Metric Function

namespace DiscEmbedding

namespace CapModel

open BingWhitehead (SolidTorus)
open StageHandle

noncomputable section

variable {n : ℤ}

/-- The levelled twisted child. -/
def levelKink (n : ℤ) : ℂ × ℂ → ℂ × ℂ := levels (kinkCore n)

/-- The handle less the open levelled child. -/
def levelBody (n : ℤ) : Set (ℂ × ℂ) :=
  closedBall 0 1 ∩ (fun w : ℂ × ℂ => (w.1, levelBase w.2)) ⁻¹' kinkBody n

/-- How far a level is pushed. -/
def levelPush (b : ℂ) : ℝ := (2 * levelRadius b - 1) / 4

/-- The place of the rest of the handle in the plumbed disc. -/
def levelPlace (n : ℤ) (w : ℂ × ℂ) : ℂ × ℂ :=
  thicken (levelPush w.2) (kinkPlace n (w.1, levelBase w.2))

theorem levelPush_mem {b : ℂ} (hb : ‖b‖ ≤ 1) : levelPush b ∈ Icc (0 : ℝ) (1 / 4) := by
  have h1 : levelRadius b ≤ 1 := max_le (by norm_num) hb
  have h2 : 1 / 2 ≤ levelRadius b := le_max_left _ _
  exact ⟨by simp only [levelPush]; linarith, by simp only [levelPush]; linarith⟩

theorem continuous_levelBase : Continuous levelBase :=
  ((continuous_levelRadius).inv₀ fun b => (levelRadius_pos b).ne').smul continuous_id

theorem norm_levelBase_of_push {b : ℂ} (h : 0 < levelPush b) : ‖levelBase b‖ = 1 := by
  have hr : 1 / 2 < levelRadius b := by simp only [levelPush] at h; linarith
  have hn : levelRadius b = ‖b‖ := by
    rcases max_choice (1 / 2 : ℝ) ‖b‖ with e | e
    · rw [levelRadius, e] at hr; linarith
    · exact e
  rw [levelBase, hn, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith)]

theorem levelBase_mem {w : ℂ × ℂ} (hw : w ∈ closedBall (0 : ℂ × ℂ) 1) :
    (w.1, levelBase w.2) ∈ closedBall (0 : ℂ × ℂ) 1 :=
  mem_handle (handle_bound hw).1 (norm_levelBase_le _)

/-! ### The child -/

theorem mapsTo_kinkCore_handle (n : ℤ) :
    MapsTo (kinkCore n) (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) (closedBall 0 1) :=
  mapsTo_kinkCore n

theorem mem_kinkDomain (n : ℤ) {z : ℂ × ℂ} (hz : z ∈ closedBall (0 : ℂ × ℂ) 1) :
    z ∈ levelsDomain (kinkCore n) (closedBall 0 1) := by
  obtain ⟨hc, hb⟩ := handle_bound hz
  refine ⟨mem_closedBall_zero_iff.2 hc, hb, fun h => ?_⟩
  refine (norm_kinkCore_snd_eq_one_iff n (z := (z.1, levelBase z.2)) hc (norm_levelBase_le _)).2 ?_
  show ‖levelBase z.2‖ = 1
  rw [levelBase, show levelRadius z.2 = ‖z.2‖ from max_eq_right h.le, norm_smul, norm_inv,
    norm_norm, inv_mul_cancel₀ (by linarith)]

/-- The levels undo. -/
theorem levelKink_base (n : ℤ) {z : ℂ × ℂ} (hz : z ∈ closedBall (0 : ℂ × ℂ) 1) :
    levelRadius (levelKink n z).2 = levelRadius z.2 ∧
      ((levelKink n z).1, levelBase (levelKink n z).2) = kinkCore n (z.1, levelBase z.2) := by
  have hr := levelRadius_levels (mapsTo_kinkCore_handle n) (mem_kinkDomain n hz)
  refine ⟨hr, Prod.ext rfl ?_⟩
  show (levelRadius (levels (kinkCore n) z).2)⁻¹ • (levels (kinkCore n) z).2 = _
  rw [hr]
  exact inv_smul_smul₀ (levelRadius_pos _).ne' _

theorem levelKink_mem (n : ℤ) {z : ℂ × ℂ} (hz : z ∈ closedBall (0 : ℂ × ℂ) 1) :
    levelKink n z ∈ closedBall (0 : ℂ × ℂ) 1 :=
  levels_mem (mapsTo_kinkCore_handle n) (mem_kinkDomain n hz)

theorem continuousOn_levelKink (n : ℤ) : ContinuousOn (levelKink n) (closedBall 0 1) := by
  have h : ContinuousOn (fun z : ℂ × ℂ => kinkCore n (z.1, levelBase z.2)) (closedBall 0 1) :=
    (continuousOn_kinkCore n).comp
      (continuous_fst.prodMk (continuous_levelBase.comp continuous_snd)).continuousOn
      fun z hz => ⟨mem_closedBall_zero_iff.2 (handle_bound hz).1,
        mem_closedBall_zero_iff.2 (norm_levelBase_le _)⟩
  exact h.fst.prodMk ((continuous_levelRadius.comp continuous_snd).continuousOn.smul h.snd)

/-- The levelled child meets the rest of the handle only in its attaching region, which lies
there. -/
theorem levelKink_mem_levelBody_iff {z : ℂ × ℂ}
    (hz : z ∈ closedBall (0 : ℂ × ℂ) 1) : levelKink n z ∈ levelBody n ↔ ‖z.1‖ = 1 := by
  obtain ⟨hc, hb⟩ := handle_bound hz
  have hbase := norm_levelBase_le z.2
  simp only [levelBody, mem_inter_iff, levelKink_mem n hz, true_and, mem_preimage,
    (levelKink_base n hz).2]
  constructor
  · rintro (⟨⟨p, e⟩, ⟨hp, he⟩, h⟩ | h)
    · exact norm_fst_eq_one_of_mem_twistedStage n (z := (z.1, levelBase z.2)) hc hbase hp
        (mem_closedBall_zero_iff.1 he) h.symm
    · exact absurd h (disjoint_left.1 (disjoint_kinkCore_childCore n)
        ⟨(z.1, levelBase z.2), ⟨mem_closedBall_zero_iff.2 hc, mem_closedBall_zero_iff.2 hbase⟩,
          rfl⟩)
  · intro h
    obtain ⟨p, hp, e, he, hpe⟩ := exists_twistedStage_eq n (z := (z.1, levelBase z.2)) h hbase
    exact Or.inl ⟨(p, e), ⟨hp, mem_closedBall_zero_iff.2 he⟩, hpe⟩

/-- The levelled child and the rest fill the handle. -/
theorem handle_subset_levelled (n : ℤ) :
    closedBall (0 : ℂ × ℂ) 1 ⊆ levelBody n ∪ levelKink n '' closedBall 0 1 := by
  intro w hw
  rcases handle_subset_twisted n (levelBase_mem hw) with h | h
  · exact Or.inl ⟨hw, h⟩
  · obtain ⟨z, hz, he⟩ := mem_image_levels (fun c hc e he h =>
      (norm_kinkCore_snd_eq_one_iff n (z := (c, e)) (mem_closedBall_zero_iff.1 hc) he).1 h)
      (handle_bound hw).2 h
    exact Or.inr ⟨z, mem_handle (mem_closedBall_zero_iff.1 hz.1) hz.2.1, he⟩

theorem isClosed_levelBody (n : ℤ) : IsClosed (levelBody n) := by
  obtain ⟨h1, h2⟩ := kinkBody_isClosed_parts n
  exact isClosed_closedBall.inter ((h1.isClosed.union h2.isClosed).preimage
    (continuous_fst.prodMk (continuous_levelBase.comp continuous_snd)))

/-- **The levelled twisted child is a levelled handle map.** -/
theorem isLevelled_levelKink (hn : n = 1 ∨ n = -1) :
    IsLevelled (levelKink n) (kinkPattern n) where
  isHandleMap := by
    have hi : InjOn (levelKink n) (closedBall 0 1) := fun z hz w hw h =>
      injOn_levels (mapsTo_kinkCore_handle n) (injOn_kinkCore hn) (mem_kinkDomain n hz)
        (mem_kinkDomain n hw) h
    refine
      { continuousOn := continuousOn_levelKink n
        injOn := hi
        mapsTo := fun z hz => levelKink_mem n hz
        norm_fst_lt := fun z _ h => norm_kinkCore_fst_lt n h (norm_levelBase_le _)
        norm_snd_eq_one_iff := fun z hz => ?_
        back := fun p => ?_
        exists_isOpen := ⟨(levelBody n)ᶜ, (isClosed_levelBody n).isOpen_compl, ?_⟩ }
    · have hone : ∀ {b : ℂ}, ‖b‖ ≤ 1 → (‖b‖ = 1 ↔ levelRadius b = 1) := fun {b} hb =>
        ⟨fun e => by rw [levelRadius, e]; norm_num, fun e => by
          rcases max_choice (1 / 2 : ℝ) ‖b‖ with e' | e'
          · rw [levelRadius, e'] at e; norm_num at e
          · exact e'.symm.trans e⟩
      rw [hone (handle_bound (levelKink_mem n hz)).2, (levelKink_base n hz).1,
        ← hone (handle_bound hz).2]
    · show levels (kinkCore n) ((p.1 : ℂ), (1 : ℝ) • (AddCircle.toCircle p.2 : ℂ)) = _
      rw [levels_smul _ _ (Circle.norm_coe _) (by norm_num)]
      simpa only [atRadius, one_smul] using (isHandleMap_kinkCore hn).back p
    · ext w
      refine ⟨fun ⟨hw, hwb⟩ => ?_, ?_⟩
      · obtain ⟨z, hz, rfl⟩ := (handle_subset_levelled n hwb).resolve_left hw
        exact ⟨z, ⟨hz, lt_of_le_of_ne (handle_bound hz).1
          fun h => hw ((levelKink_mem_levelBody_iff hz).2 h)⟩, rfl⟩
      · rintro ⟨z, ⟨hz, h1⟩, rfl⟩
        exact ⟨fun h => h1.ne ((levelKink_mem_levelBody_iff hz).1 h), levelKink_mem n hz⟩
  norm_le_half z hz hb := by
    have h := (levelKink_base n hz).1
    rw [show levelRadius z.2 = 1 / 2 from max_eq_left hb] at h
    exact (le_max_right _ _).trans h.le
  radial r hr p := by
    show levels (kinkCore n) ((p.1 : ℂ), r • (AddCircle.toCircle p.2 : ℂ)) = _
    rw [levels_smul _ _ (Circle.norm_coe _) hr.1]
    have h := (isHandleMap_kinkCore hn).back p
    simp only [atRadius, one_smul] at h
    simp only [atRadius, h]

/-! ### The rest in the plumbed disc -/

variable {X : Type*} [TopologicalSpace X] {K : ℂ × ℂ → X}

open Classical in
/-- All pushes of a point of the plumbed disc at once. -/
def pushPath (hK : IsPlumbed n K) (z : ℂ × ℂ) : C(↥(Icc (0 : ℝ) (1 / 4)), X) :=
  if hz : z ∈ closedBall (0 : ℂ) 6 ×ˢ closedBall (0 : ℂ) 1 then
    ⟨fun s => K (thicken s z), hK.continuousOn.comp_continuous
      (continuous_thicken.comp (continuous_subtype_val.prodMk continuous_const))
      fun s => mapsTo_thicken ⟨s.2.1, by linarith [s.2.2]⟩ hz⟩
  else ContinuousMap.const _ (K 0)

theorem pushPath_apply (hK : IsPlumbed n K) {z : ℂ × ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 6 ×ˢ closedBall (0 : ℂ) 1) (s : ↥(Icc (0 : ℝ) (1 / 4))) :
    pushPath hK z s = K (thicken s z) := by
  rw [pushPath, dif_pos hz]
  rfl

/-- The family of pushed plumbed discs is plumbed. -/
theorem isPlumbed_pushPath (hK : IsPlumbed n K) : IsPlumbed n (pushPath hK) where
  continuousOn := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have h : Continuous fun q :
        ↥(closedBall (0 : ℂ) 6 ×ˢ closedBall (0 : ℂ) 1) × ↥(Icc (0 : ℝ) (1 / 4)) =>
          K (thicken q.2 q.1) :=
      hK.continuousOn.comp_continuous (continuous_thicken.comp
        ((continuous_subtype_val.comp continuous_snd).prodMk
          (continuous_subtype_val.comp continuous_fst)))
        fun q => mapsTo_thicken ⟨q.2.2.1, by linarith [q.2.2.2]⟩ q.1.2
    exact h.congr fun q => (pushPath_apply hK q.1.2 q.2).symm
  plumbed a a1 a2 := by
    ext s
    have hs : (s : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨s.2.1, by linarith [s.2.2]⟩
    show pushPath hK (boxPlace a) s = _
    rw [pushPath_apply hK (mem_domain_boxPlace a1 a2),
      pushPath_apply hK (mem_domain_plumbMate n a1 a2), thicken_plumbMate _ n a2,
      thicken_boxPlace _ a1]
    exact hK.plumbed _ (norm_pushBall_le_one hs a1) (norm_pushBall_le_one hs a2)
  eq_imp z hz w hw h := by
    have := congrArg (fun f : C(↥(Icc (0 : ℝ) (1 / 4)), X) => f ⟨0, by norm_num⟩) h
    simp only [pushPath_apply hK hz, pushPath_apply hK hw, thicken_zero] at this
    exact hK.eq_imp z hz w hw this

/-- **The rest of the handle maps continuously.** -/
theorem continuousOn_comp_levelPlace (hn : n = 1 ∨ n = -1) (hK : IsPlumbed n K) :
    ContinuousOn (fun w => K (levelPlace n w)) (levelBody n) := by
  have h : ContinuousOn (fun w : ℂ × ℂ => pushPath hK (kinkPlace n (w.1, levelBase w.2)))
      (levelBody n) :=
    (continuousOn_comp_kinkPlace hn (isPlumbed_pushPath hK)).comp
      (continuous_fst.prodMk (continuous_levelBase.comp continuous_snd)).continuousOn
      fun w hw => hw.2
  rw [continuousOn_iff_continuous_domRestrict] at h ⊢
  have hs : Continuous fun w : levelBody n => (⟨levelPush (w : ℂ × ℂ).2,
      levelPush_mem (handle_bound w.2.1).2⟩ : ↥(Icc (0 : ℝ) (1 / 4))) :=
    Continuous.subtype_mk (((continuous_const.mul (continuous_levelRadius.comp
      (continuous_snd.comp continuous_subtype_val))).sub continuous_const).div_const _) _
  refine (h.eval hs).congr fun w => ?_
  exact pushPath_apply hK (mem_domain_kinkPlace hn w.2.2) _

/-- **The rest of the handle is embedded.** -/
theorem injOn_comp_levelPlace (hn : n = 1 ∨ n = -1) (hK : IsPlumbed n K) :
    InjOn (fun w => K (levelPlace n w)) (levelBody n) := by
  intro w hw w' hw' h
  have hm : ∀ {v : ℂ × ℂ}, v ∈ levelBody n → levelPush v.2 ∈ Ico (0 : ℝ) 1 := fun hv =>
    ⟨(levelPush_mem (handle_bound hv.1).2).1,
      by linarith [(levelPush_mem (handle_bound hv.1).2).2]⟩
  obtain ⟨es, ew⟩ := eq_of_thicken_eq hn hK hw.2 hw'.2 (hm hw) (hm hw')
    (fun hs => Or.inl (norm_levelBase_of_push hs)) (fun hs => Or.inl (norm_levelBase_of_push hs)) h
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 ew
  simp only at e1 e2
  refine Prod.ext e1 ?_
  rw [← smul_levelBase w.2, ← smul_levelBase w'.2, e2]
  simp only [levelPush] at es
  congr 1
  linarith

end

end CapModel

end DiscEmbedding
