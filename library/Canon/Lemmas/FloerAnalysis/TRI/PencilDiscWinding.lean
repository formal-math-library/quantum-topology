/-
The winding of the pencil form along any disc in the symmetric product is its winding about the
divisor of the point of the pencil.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PencilWinding
import Canon.Lemmas.FloerAnalysis.TRI.DiscWinding
import Canon.Lemmas.FloerAnalysis.CLS.MultiplicityExistence

/-!
# Pencils and windings about divisors

A disc in the symmetric product whose boundary misses a divisor is homotopic relative to the
circle to one transverse to it; so the pencil computes the winding about the divisor of every
point of the pencil also without transversality, and for several points at once.

## Main results

* `FloerAnalysis.hasWinding_pencilEval_congr`: the winding does not depend on the section.
* `FloerAnalysis.hasWinding_pencilEval_of_hasDiscWinding`: it is the winding about the divisor.
-/

noncomputable section

namespace FloerAnalysis

open HeegaardFloer HeegaardFloer.DivisorLift HeegaardFloer.ModelDisk Complex Metric Set Filter
open scoped Topology Manifold ContDiff

variable {d : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The form is linear. -/
theorem pencilEval_smul (κ a : ℂ) (G : Fin (d + 1) → ℂ) :
    pencilEval κ (a • G) = a * pencilEval κ G := by
  simp only [pencilEval, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Two sections of the lines along the same map give the forms the same winding. -/
theorem hasWinding_pencilEval_congr {X : Type*} {q : (Fin d → S) → X} (hq : Function.Surjective q)
    {f : ℂ → X} {p : S} {G G' : ℂ → Fin (d + 1) → ℂ} (hG : ContinuousOn G (closedBall 0 1))
    (hG' : ContinuousOn G' (closedBall 0 1))
    (hGl : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ P, q P = f z → ∃ a : ℂ, a ≠ 0 ∧ G z = a • coordVec p P)
    (hGl' : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ P, q P = f z → ∃ a : ℂ, a ≠ 0 ∧ G' z = a • coordVec p P)
    {κ : ℂ} {n : ℤ} (h : HasWinding (fun z => pencilEval κ (G z)) n) :
    HasWinding (fun z => pencilEval κ (G' z)) n := by
  set a : ℂ → ℂ := fun z => pairing (G z) (G' z) / pairing (G z) (G z) with ha
  have key : ∀ z ∈ closedBall (0 : ℂ) 1, a z ≠ 0 ∧ G' z = a z • G z ∧ G z ≠ 0 := by
    intro z hz
    obtain ⟨P, hP⟩ := hq (f z)
    obtain ⟨α, hα, hGα⟩ := hGl z hz P hP
    obtain ⟨β, hβ, hGβ⟩ := hGl' z hz P hP
    have hne : G z ≠ 0 := hGα ▸ smul_ne_zero hα (coordVec_ne_zero p P)
    have hrel : G' z = (β / α) • G z := by rw [hGα, hGβ, smul_smul, div_mul_cancel₀ β hα]
    have haz : a z = β / α := by
      simp only [ha]
      rw [hrel, pairing_smul_div hne]
    rw [haz]
    exact ⟨div_ne_zero hβ hα, hrel, hne⟩
  have hac : ContinuousOn a (closedBall 0 1) := by
    have hi : ∀ (F : ℂ → Fin (d + 1) → ℂ), ContinuousOn F (closedBall 0 1) →
        ∀ i, ContinuousOn (fun z => F z i) (closedBall 0 1) := fun F hF i =>
      (continuous_apply i).comp_continuousOn hF
    refine ContinuousOn.div ?_ ?_ fun z hz => pairing_self_ne_zero (key z hz).2.2
    · exact continuousOn_finsetSum _ fun i _ =>
        (continuous_conj.comp_continuousOn (hi G hG i)).mul (hi G' hG' i)
    · exact continuousOn_finsetSum _ fun i _ =>
        (continuous_conj.comp_continuousOn (hi G hG i)).mul (hi G hG i)
  have h0 := hasWinding_zero_of_forall_ne_zero hac fun z hz => (key z hz).1
  simpa using (h0.mul h).congr fun z hz => by
    rw [(key z (mem_closedBall_zero_iff.2 hz.le)).2.1, pencilEval_smul]

variable [RiemannSurface S] [Nonempty S] {p : S} {κ : ℂ}

/-- Along a disc with winding `n` about the divisor of the point of `κ`, the form of `κ` on a
section of the lines at `p` winds `n` times. -/
theorem hasWinding_pencilEval_of_hasDiscWinding
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {G : ℂ → Fin (d + 1) → ℂ}
    (hG : ContinuousOn G (closedBall 0 1))
    (hGl : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ P, SymmetricProductSpace.mk P = diskExtension u z →
      ∃ a : ℂ, a ≠ 0 ∧ G z = a • coordVec p P)
    (hoff : ∀ z ∈ sphere (0 : ℂ) 1, ∀ P, SymmetricProductSpace.mk P = diskExtension u z →
      ∀ k, P k ≠ pencilPoint p κ)
    {n : ℤ} (h : HasDiscWinding SymmetricProductSpace.mk (pencilPoint p κ) (diskExtension u) n) :
    HasWinding (fun z => pencilEval κ (G z)) n := by
  have hq := SymmetricProductSpace.isQuotientMap_mk (S := S) (d := d)
  have hfib := fun P P' : Fin d → S => SymmetricProductSpace.mk_eq_mk_iff P P'
  set w := pencilPoint p κ with hw
  obtain ⟨v, ⟨H⟩, m, hm⟩ := CLS.exists_homotopicRel_hasMultiplicity u (w := w) fun z hz hmem => by
    obtain ⟨P, hP⟩ := hq.surjective (u z)
    rw [← hP, SymmetricProductSpace.mem_points_mk] at hmem
    obtain ⟨k, hk⟩ := hmem
    exact hoff z (mem_sphere_zero_iff_norm.2 hz) P (by rw [diskExtension, dif_pos z.2, hP]) k hk
  -- the homotopy on the product with the disc
  set F : ℝ × ℂ → SymmetricProductSpace S d := fun a =>
    diskExtension (H.toHomotopy.curry (projIcc 0 1 zero_le_one a.1)) a.2 with hF
  have hFc : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1).domRestrict F =
        fun a => H (projIcc 0 1 zero_le_one a.1.1, ⟨a.1.2, a.2.2⟩) := funext fun a => by
      simp only [Set.domRestrict_apply, hF, diskExtension, dif_pos a.2.2]
      rfl
    rw [heq]
    exact H.continuous.comp
      ((continuous_projIcc.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _))
  have hF0 : ∀ z ∈ closedBall (0 : ℂ) 1, F (0, z) = diskExtension u z := fun z hz => by
    simp only [hF, projIcc_left, diskExtension, dif_pos hz]
    exact H.apply_zero _
  have hF1 : ∀ z ∈ closedBall (0 : ℂ) 1, F (1, z) = diskExtension v z := fun z hz => by
    simp only [hF, projIcc_right, diskExtension, dif_pos hz]
    exact H.apply_one _
  have hFb : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ sphere (0 : ℂ) 1, F (s, z) = diskExtension u z :=
    fun s _ z hz => by
      have hzb := sphere_subset_closedBall hz
      simp only [hF, diskExtension, dif_pos hzb]
      exact H.eq_fst _ (mem_sphere_zero_iff_norm.1 hz)
  have hFoff : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ sphere (0 : ℂ) 1, ∀ P,
      SymmetricProductSpace.mk P = F (s, z) → ∀ k, P k ≠ w := fun s hs z hz P hP =>
    hoff z hz P (hP.trans (hFb s hs z hz))
  obtain rfl : n = m :=
    (((h.congr fun z hz => (hF0 z hz).symm).of_homotopy hq hfib hFc hFoff).congr hF1).unique
      hq.surjective (hasDiscWinding_of_hasMultiplicity hq hfib hm)
  obtain ⟨K, hKc, hKl⟩ := exists_lift p hq hfib
    (isCompact_Icc.prod (isCompact_closedBall (0 : ℂ) 1))
    (fun a ha t ht => ((convex_Icc (0 : ℝ) 1).prod (convex_closedBall (0 : ℂ) 1)).smul_mem_of_zero_mem
      (Set.mk_mem_prod (left_mem_Icc.2 zero_le_one) (mem_closedBall_self zero_le_one)) ha ht) hFc
  have hKs : ∀ s ∈ Icc (0 : ℝ) 1, ContinuousOn (fun z => K (s, z)) (closedBall 0 1) :=
    fun s hs => hKc.comp (by fun_prop) fun z hz => ⟨hs, hz⟩
  have h1 := hasWinding_pencilEval (κ := κ) hq hfib (hKs 1 (right_mem_Icc.2 zero_le_one))
    (fun z hz P hP => hKl (1, z) ⟨right_mem_Icc.2 zero_le_one, hz⟩ P (hP.trans (hF1 z hz).symm))
    hm
  have hne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ = 1 → pencilEval κ (K (1 - s, z)) ≠ 0 := by
    intro s hs z hz h0
    have hs' : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    obtain ⟨P, hP⟩ := hq.surjective (F (1 - s, z))
    obtain ⟨a, ha, hKa⟩ := hKl (1 - s, z) ⟨hs', mem_closedBall_zero_iff.2 hz.le⟩ P hP
    rw [hKa, pencilEval_smul_coordVec, mul_eq_zero, or_iff_right ha, Finset.prod_eq_zero_iff] at h0
    obtain ⟨k, -, hk⟩ := h0
    exact hFoff _ hs' z (mem_sphere_zero_iff_norm.2 hz) P hP k
      ((pencilForm_eq_zero_iff p κ).1 hk)
  have h2 := MultiplicityUnique.hasWinding_of_homotopy (F := fun s z => pencilEval κ (K (1 - s, z)))
    ((continuous_pencilEval κ).comp_continuousOn (hKc.comp (f := fun a : ℝ × ℂ => (1 - a.1, a.2))
      (by fun_prop) fun a ha => ⟨⟨by linarith [ha.1.2], by linarith [ha.1.1]⟩,
        sphere_subset_closedBall ha.2⟩)) hne (by simpa using h1)
  exact hasWinding_pencilEval_congr (p := p) hq.surjective (hKs 0 (left_mem_Icc.2 zero_le_one)) hG
    (fun z hz P hP => hKl (0, z) ⟨left_mem_Icc.2 zero_le_one, hz⟩ P (hP.trans (hF0 z hz).symm))
    hGl (by simpa using h2)

end FloerAnalysis
