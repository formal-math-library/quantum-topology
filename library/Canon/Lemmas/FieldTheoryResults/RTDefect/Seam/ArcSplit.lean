/-
An arc which runs through two arcs one after the other.
-/
import Canon.Lemmas.DefectTQFT.Manifold.SameArc
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# An arc through two arcs

A regular arc whose points are those of two regular arcs, which meet only where the first ends
and the second starts, runs through the one and then the other, with velocities of one sign.

## Main results

* `FieldTheoryResults.RTDefect.exists_arc_split`.
-/

open Set Filter Function
open scoped Manifold Topology

noncomputable section

namespace FieldTheoryResults.RTDefect

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (I) in
/-- Two parameters give one point and velocities of one sign. -/
def RunsAlong (f g : ℝ → M) (J J' : Set ℝ) (s t : ℝ) : Prop :=
  g t = f s ∧ ∃ x > (0 : ℝ), (mfderivWithin 𝓘(ℝ, ℝ) I f J s (1 : ℝ) : E) =
    x • (mfderivWithin 𝓘(ℝ, ℝ) I g J' t (1 : ℝ) : E)

/-- A regular embedded arc. -/
structure IsRegularArc (I : ModelWithCorners ℝ E H) (f : ℝ → M) (J : Set ℝ) : Prop where
  /-- It is differentiable. -/
  mdifferentiable : ∀ s ∈ J, MDifferentiableWithinAt 𝓘(ℝ, ℝ) I f J s
  /-- It is regular. -/
  regular : ∀ s ∈ J, (mfderivWithin 𝓘(ℝ, ℝ) I f J s (1 : ℝ) : E) ≠ 0
  /-- It is embedded. -/
  injOn : InjOn f J

/-- A part of an arc is one with the same velocities. -/
theorem IsRegularArc.mono {f : ℝ → M} {a b a' b' : ℝ} (hf : IsRegularArc I f (Icc a b))
    (h : a' < b') (ha : a ≤ a') (hb : b' ≤ b) :
    IsRegularArc I f (Icc a' b') ∧ ∀ s ∈ Icc a' b',
      mfderivWithin 𝓘(ℝ, ℝ) I f (Icc a' b') s = mfderivWithin 𝓘(ℝ, ℝ) I f (Icc a b) s := by
  have hsub : Icc a' b' ⊆ Icc a b := Icc_subset_Icc ha hb
  have heq : ∀ s ∈ Icc a' b',
      mfderivWithin 𝓘(ℝ, ℝ) I f (Icc a' b') s = mfderivWithin 𝓘(ℝ, ℝ) I f (Icc a b) s :=
    fun s hs => mfderivWithin_subset hsub
      (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc h s hs))
      (hf.mdifferentiable s (hsub hs))
  exact ⟨⟨fun s hs => (hf.mdifferentiable s (hsub hs)).mono hsub,
    fun s hs => by rw [heq s hs]; exact hf.regular s (hsub hs), hf.injOn.mono hsub⟩, heq⟩

variable [T2Space M]

/-- **An arc through two arcs** runs through the first and then through the second. -/
theorem exists_arc_split {f g h : ℝ → M} {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hf : IsRegularArc I f (Icc 0 1)) (hg : IsRegularArc I g (Icc a b))
    (hh : IsRegularArc I h (Icc c d))
    (himg : f '' Icc 0 1 = g '' Icc a b ∪ h '' Icc c d) (hjoin : g b = h c)
    (happ : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, g x = h y → x = b)
    (h0 : f 0 = g a) (h1 : f 1 = h d) :
    ∃ m ∈ Ioo (0 : ℝ) 1, f m = g b ∧
      (∀ s ∈ Ico 0 m, ∃ t ∈ Ico a b, RunsAlong I f g (Icc 0 1) (Icc a b) s t) ∧
      (∀ t ∈ Ico a b, ∃ s ∈ Ico 0 m, RunsAlong I f g (Icc 0 1) (Icc a b) s t) ∧
      (∀ s ∈ Ioc m 1, ∃ t ∈ Ioc c d, RunsAlong I f h (Icc 0 1) (Icc c d) s t) ∧
      ∀ t ∈ Ioc c d, ∃ s ∈ Ioc m 1, RunsAlong I f h (Icc 0 1) (Icc c d) s t := by
  have hfc : ContinuousOn f (Icc 0 1) := fun s hs => (hf.mdifferentiable s hs).continuousWithinAt
  set G := g '' Icc a b
  set K := h '' Icc c d
  have hGc : IsClosed G := (isCompact_Icc.image_of_continuousOn
    fun s hs => (hg.mdifferentiable s hs).continuousWithinAt).isClosed
  have hKc : IsClosed K := (isCompact_Icc.image_of_continuousOn
    fun s hs => (hh.mdifferentiable s hs).continuousWithinAt).isClosed
  obtain ⟨m, hm, hfm⟩ : g b ∈ f '' Icc (0 : ℝ) 1 :=
    himg ▸ Or.inl (mem_image_of_mem g (right_mem_Icc.2 hab.le))
  have hboth : ∀ s ∈ Icc (0 : ℝ) 1, f s ∈ G → f s ∈ K → s = m := by
    rintro s hs ⟨x, hx, ex⟩ ⟨y, hy, ey⟩
    obtain rfl := happ x hx y hy (ex.trans ey.symm)
    exact hf.injOn hs hm (ex.symm.trans hfm.symm)
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hab.ne (hg.injOn (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) (h0.symm.trans hfm))
  have hm1 : m ≠ 1 := by
    rintro rfl
    exact hcd.ne (hh.injOn (left_mem_Icc.2 hcd.le) (right_mem_Icc.2 hcd.le)
      ((hjoin.symm.trans hfm.symm).trans h1))
  have hm' : m ∈ Ioo (0 : ℝ) 1 := ⟨hm.1.lt_of_ne hm0.symm, hm.2.lt_of_ne hm1⟩
  have hside : ∀ J ⊆ Icc (0 : ℝ) 1, IsPreconnected J → m ∉ J → ∀ s ∈ J, f s ∈ G →
      MapsTo f J G := by
    intro J hJ hpc hmJ s hs hsG t ht
    rcases himg.subset (mem_image_of_mem f (hJ ht)) with h' | h'
    · exact h'
    obtain ⟨_, ⟨x, hx, rfl⟩, hwG, hwK⟩ :=
      isPreconnected_closed_iff.1 (hpc.image f (hfc.mono hJ)) G K hGc hKc
        ((image_mono hJ).trans himg.subset) ⟨f s, mem_image_of_mem f hs, hsG⟩
        ⟨f t, mem_image_of_mem f ht, h'⟩
    exact absurd (hboth x (hJ hx) hwG hwK ▸ hx) hmJ
  have hlow : MapsTo f (Ico 0 m) G := hside _ (fun s hs => ⟨hs.1, hs.2.le.trans hm.2⟩)
    isPreconnected_Ico (fun h' => lt_irrefl _ h'.2) 0 ⟨le_rfl, hm'.1⟩
    (h0 ▸ mem_image_of_mem g (left_mem_Icc.2 hab.le))
  have hhigh : MapsTo f (Ioc m 1) K := fun s hs => by
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hm.1.trans hs.1.le, hs.2⟩
    refine (himg.subset (mem_image_of_mem f hs')).resolve_left fun hG => hm1 (Eq.symm ?_)
    have h1G := hside (Ioc m 1) (fun t ht => ⟨hm.1.trans ht.1.le, ht.2⟩) isPreconnected_Ioc
      (fun h' => lt_irrefl _ h'.1) s hs hG ⟨hm'.2, le_rfl⟩
    exact hboth 1 ⟨zero_le_one, le_rfl⟩ h1G (h1 ▸ mem_image_of_mem h (right_mem_Icc.2 hcd.le))
  have hlow' : f '' Icc 0 m = G := by
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨s, hs, rfl⟩
      rcases hs.2.eq_or_lt with rfl | h'
      · exact hfm ▸ mem_image_of_mem g (right_mem_Icc.2 hab.le)
      · exact hlow ⟨hs.1, h'⟩
    · obtain ⟨s, hs, rfl⟩ := himg.symm.subset (Or.inl hy)
      refine mem_image_of_mem f ⟨hs.1, le_of_not_gt fun hlt => ?_⟩
      exact hlt.ne' (hboth s hs hy (hhigh ⟨hlt, hs.2⟩))
  have hhigh' : f '' Icc m 1 = K := by
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨s, hs, rfl⟩
      rcases hs.1.eq_or_lt with rfl | h'
      · exact (hfm.trans hjoin) ▸ mem_image_of_mem h (left_mem_Icc.2 hcd.le)
      · exact hhigh ⟨h', hs.2⟩
    · obtain ⟨s, hs, rfl⟩ := himg.symm.subset (Or.inr hy)
      refine mem_image_of_mem f ⟨le_of_not_gt fun hlt => ?_, hs.2⟩
      exact hlt.ne (hboth s hs (hlow ⟨hs.1, hlt⟩) hy)
  obtain ⟨hfl, heql⟩ := hf.mono hm'.1 le_rfl hm.2
  obtain ⟨hfh, heqh⟩ := hf.mono hm'.2 hm.1 le_rfl
  have runsG : ∀ s ∈ Ico (0 : ℝ) m, ∃ t ∈ Ico a b,
      RunsAlong I f g (Icc 0 1) (Icc a b) s t := by
    intro s hs
    obtain ⟨t, ht, et, hx⟩ := Manifold.exists_pos_smul_of_image_eq hm'.1 hab.le
      hfl.mdifferentiable hfl.regular hfl.injOn hg.mdifferentiable hg.regular hg.injOn hlow' h0
      (Ico_subset_Icc_self hs)
    refine ⟨t, ⟨ht.1, ht.2.lt_of_ne ?_⟩, et, by rwa [heql s (Ico_subset_Icc_self hs)] at hx⟩
    rintro rfl
    exact hs.2.ne (hf.injOn ⟨hs.1, hs.2.le.trans hm.2⟩ hm (et.symm.trans hfm.symm))
  have runsK : ∀ s ∈ Ioc m 1, ∃ t ∈ Ioc c d, RunsAlong I f h (Icc 0 1) (Icc c d) s t := by
    intro s hs
    obtain ⟨t, ht, et, hx⟩ := Manifold.exists_pos_smul_of_image_eq hm'.2 hcd.le
      hfh.mdifferentiable hfh.regular hfh.injOn hh.mdifferentiable hh.regular hh.injOn hhigh'
      (hfm.trans hjoin) (Ioc_subset_Icc_self hs)
    refine ⟨t, ⟨ht.1.lt_of_ne ?_, ht.2⟩, et, by rwa [heqh s (Ioc_subset_Icc_self hs)] at hx⟩
    rintro rfl
    exact hs.1.ne' (hf.injOn ⟨hm.1.trans hs.1.le, hs.2⟩ hm
      (et.symm.trans (hjoin.symm.trans hfm.symm)))
  refine ⟨m, hm', hfm, runsG, fun t ht => ?_, runsK, fun t ht => ?_⟩
  · obtain ⟨s, hs, es⟩ := hlow'.symm.subset (mem_image_of_mem g (Ico_subset_Icc_self ht))
    have hs' : s ∈ Ico 0 m := ⟨hs.1, hs.2.lt_of_ne (by
      rintro rfl
      exact ht.2.ne (hg.injOn (Ico_subset_Icc_self ht) (right_mem_Icc.2 hab.le)
        (es.symm.trans hfm)))⟩
    obtain ⟨t', ht', e, hx⟩ := runsG s hs'
    obtain rfl := hg.injOn (Ico_subset_Icc_self ht') (Ico_subset_Icc_self ht) (e.trans es)
    exact ⟨s, hs', e, hx⟩
  · obtain ⟨s, hs, es⟩ := hhigh'.symm.subset (mem_image_of_mem h (Ioc_subset_Icc_self ht))
    have hs' : s ∈ Ioc m 1 := ⟨hs.1.lt_of_ne (by
      rintro rfl
      exact ht.1.ne' (hh.injOn (Ioc_subset_Icc_self ht) (left_mem_Icc.2 hcd.le)
        (es.symm.trans (hfm.trans hjoin)))), hs.2⟩
    obtain ⟨t', ht', e, hx⟩ := runsK s hs'
    obtain rfl := hh.injOn (Ioc_subset_Icc_self ht') (Ioc_subset_Icc_self ht) (e.trans es)
    exact ⟨s, hs', e, hx⟩

end FieldTheoryResults.RTDefect

end
