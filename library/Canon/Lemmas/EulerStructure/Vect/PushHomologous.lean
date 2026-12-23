/-
Pushes supported in balls do not change the classes of fields.
-/
import Canon.Lemmas.EulerStructure.BallChange
import Canon.Lemmas.EulerStructure.Vect.BallPush
import Canon.Lemmas.EulerStructure.Vect.Finger
import Canon.Lemmas.Manifold.FrameCoeff
import Canon.Lemmas.Manifold.TangentSection

/-!
# Ball pushes keep the class of a field

On a three-manifold with a frame two fields without zeros which agree off a topologically
embedded closed ball are homologous: in the coordinates of the frame they are pushed radially to
their common values on the sphere, as in a ball of a chart.  So a ball push does not change the
class of a field without zeros.

## Main results

* `EulerVect.homologous_of_eqOn_compl_openEmbedding_ball`: fields differing in a ball.
* `EulerVect.IsBallPush.homologous_push`: ball pushes keep the class.
-/

open Set Metric Function Filter Topology
open SmoothEulerStructure SmoothEulerStructure.BallChange
open scoped Manifold ContDiff Topology

noncomputable section

namespace EulerVect

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M]
  [IsManifold 𝓘(ℝ, E3) ∞ M] {e : Fin 3 → (x : M) → TangentSpace 𝓘(ℝ, E3) x}

/-- **One ball.**  Fields without zeros which agree off a topologically embedded closed ball are
homologous. -/
theorem homologous_of_eqOn_compl_openEmbedding_ball
    (he : IsLocalFrameOn 𝓘(ℝ, E3) E3 ∞ e univ) {u v : ∀ x : M, TangentSpace 𝓘(ℝ, E3) x}
    (hu : IsRelativeVectorField 𝓘(ℝ, E3) u) (hv : IsRelativeVectorField 𝓘(ℝ, E3) v)
    {φ : E3 → M} (hφ : IsOpenEmbedding φ)
    (h : ∀ x ∉ φ '' closedBall 0 1, u x = v x) : Homologous 𝓘(ℝ, E3) u v := by
  classical
  -- the coordinates in the frame
  let co : (∀ x : M, TangentSpace 𝓘(ℝ, E3) x) → E3 → Fin 3 → ℝ :=
    fun w y j => he.coeff j (φ y) (w (φ y))
  let vec : (x : M) → (Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, E3) x := fun x c => ∑ j, c j • e j x
  have hback : ∀ (w : ∀ x : M, TangentSpace 𝓘(ℝ, E3) x) y, vec (φ y) (co w y) = w (φ y) :=
    fun w y => (he.coeff_sum_eq w (mem_univ _)).symm
  have hvec : ∀ x c, vec x c = 0 → c = 0 := fun x c hc =>
    funext (Fintype.linearIndependent_iff.1 (he.linearIndependent (mem_univ x)) c hc)
  have hco : ∀ w, IsRelativeVectorField 𝓘(ℝ, E3) w → ContinuousOn (co w) univ := fun w hw =>
    (((Manifold.contMDiff_frame_coeff_totalSpace he).continuous).comp
      (hw.1.comp hφ.continuous)).continuousOn
  have hcone : ∀ w, IsRelativeVectorField 𝓘(ℝ, E3) w → ∀ y, co w y ≠ 0 := fun w hw y h0 =>
    hw.2.1 (φ y) ((hback w y).symm.trans (by simp [vec, h0]))
  have hvc : ∀ {X : Type _} [TopologicalSpace X] {S : Set X} {f : X → M} {p : X → Fin 3 → ℝ},
      ContinuousOn f S → ContinuousOn p S →
        ContinuousOn (fun a => (⟨f a, vec (f a) (p a)⟩ : TangentBundle 𝓘(ℝ, E3) M)) S := by
    intro X _ S f p hf hp
    have hj : ∀ j, ContinuousOn (fun a => (⟨f a, e j (f a)⟩ : TangentBundle 𝓘(ℝ, E3) M)) S :=
      fun j => (continuousOn_univ.1 (he.contMDiffOn j).continuousOn).comp_continuousOn hf
    have hpc := continuousOn_pi.1 hp
    have h2 := Manifold.continuousOn_tangent_smul_add_smul
      (Manifold.continuousOn_tangent_smul_add_smul (hj 0) (hj 1) (hpc 0) (hpc 1)) (hj 2)
      (continuousOn_const (c := (1 : ℝ))) (hpc 2)
    refine h2.congr fun a _ => congrArg (Bundle.TotalSpace.mk (f a)) ?_
    simp [vec, Fin.sum_univ_three]
  -- the two fields agree from the sphere on
  have hagree : ∀ y ∈ (univ : Set E3), 1 ≤ ‖y - 0‖ → co u y = co v y := by
    intro y _ hy
    have hsub : (closedBall (0 : E3) 1)ᶜ ⊆ {y | co u y = co v y} := fun z hz => by
      have h1 : u (φ z) = v (φ z) := h _ fun ⟨w, hw, hwz⟩ => hz (hφ.injective hwz ▸ hw)
      show co u z = co v z
      simp only [co, h1]
    refine (isClosed_eq (continuousOn_univ.1 (hco u hu))
      (continuousOn_univ.1 (hco v hv))).closure_subset_iff.2 hsub ?_
    rw [closure_compl, interior_closedBall _ one_ne_zero]
    simpa using hy
  -- the homotopy off the centre
  obtain ⟨ψ, hψ, hψs, hψt⟩ : ∃ ψ : OpenPartialHomeomorph E3 M,
      ⇑ψ = φ ∧ ψ.source = univ ∧ ψ.target = range φ :=
    ⟨hφ.toOpenPartialHomeomorph, rfl, rfl, by simp⟩
  have hψi : ∀ y, ψ.symm (φ y) = y := fun y => by
    rw [← hψ]
    exact ψ.left_inv (hψs ▸ mem_univ y)
  set B := φ '' closedBall 0 1 with hBdef
  have hB : IsClosed B := ((isCompact_closedBall 0 1).image hφ.continuous).isClosed
  let g := glue (0 : E3) 1 (co u) (co v)
  let F : ℝ → ∀ x : M, TangentSpace 𝓘(ℝ, E3) x := fun t q =>
    if q ∈ range φ then vec q (g t (ψ.symm q)) else u q
  have hin : ∀ q, q ∈ range φ → φ (ψ.symm q) = q := by
    rintro _ ⟨y, rfl⟩
    rw [hψi]
  have hout : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∉ B, F t q = u q := by
    intro t ht q hq
    by_cases hqs : q ∈ range φ
    · obtain ⟨y, rfl⟩ := hqs
      have hy : 1 < ‖y - 0‖ := by
        by_contra hle
        exact hq (mem_image_of_mem φ (by simpa using not_lt.1 hle))
      have hy0 : y ≠ 0 := fun h0 => by simp [h0] at hy; linarith
      simp only [F, if_pos (mem_range_self y), g, glue, hψi]
      split_ifs with ht'
      · rw [push_of_le (by linarith [ht.1]) hy.le hy0, hback u]
      · rw [push_of_le (by linarith [ht.2]) hy.le hy0, hback v, h _ hq]
    · simp only [F, if_neg hqs]
  have hne : ∀ q ∈ range φ, q ≠ φ 0 → ψ.symm q ≠ 0 := fun q hq hne h0 =>
    hne (h0 ▸ (hin q hq).symm)
  have hgc := continuousOn_glue (subset_univ (closedBall (0 : E3) 1)) (hco u hu) (hco v hv) hagree
  have hsrc : ContinuousOn (fun p : ℝ × M => (⟨p.2, F p.1 p.2⟩ : TangentBundle 𝓘(ℝ, E3) M))
      (Icc 0 1 ×ˢ (range φ \ {φ 0})) := by
    have h2 : ContinuousOn (fun p : ℝ × M => ψ.symm p.2) (Icc 0 1 ×ˢ (range φ \ {φ 0})) :=
      ψ.continuousOn_symm.comp continuous_snd.continuousOn fun p hp => hψt ▸ hp.2.1
    exact (hvc continuous_snd.continuousOn (hgc.comp (continuous_fst.continuousOn.prodMk h2)
      fun p hp => ⟨hp.1, mem_univ _, hne _ hp.2.1 hp.2.2⟩)).congr
        fun p hp => congrArg (Bundle.TotalSpace.mk p.2) (if_pos hp.2.1)
  refine homologous_of_homotopy_off_point hu hv (φ 0) (F := F) ?_ ?_ ?_
  · rintro ⟨t, q⟩ ⟨ht, hq⟩
    by_cases hqs : q ∈ range φ
    · refine (hsrc _ ⟨ht, hqs, hq⟩).mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((hφ.isOpen_range.preimage continuous_snd).mem_nhds (show (t, q).2 ∈ range φ from hqs))]
        with p hp hp' using ⟨hp.1, hp', hp.2⟩
    · have hqB : q ∉ B := fun hb => hqs (image_subset_range _ _ hb)
      have hc0 : ContinuousOn (fun p : ℝ × M => (⟨p.2, F p.1 p.2⟩ : TangentBundle 𝓘(ℝ, E3) M))
          (Icc 0 1 ×ˢ Bᶜ) :=
        (hu.1.comp continuous_snd).continuousOn.congr fun p hp =>
          congrArg (Bundle.TotalSpace.mk p.2) (hout _ hp.1 _ hp.2)
      refine (hc0 _ ⟨ht, hqB⟩).mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((hB.isOpen_compl.preimage continuous_snd).mem_nhds (show (t, q).2 ∈ Bᶜ from hqB))]
        with p hp hp' using ⟨hp.1, hp'⟩
  · intro t _ q _
    by_cases hqs : q ∈ range φ
    · simp only [F, if_pos hqs]
      intro h0
      have h1 : g t (ψ.symm q) = 0 := hvec _ _ h0
      simp only [g, glue] at h1
      split_ifs at h1
      exacts [hcone u hu _ h1, hcone v hv _ h1]
    · simp only [F, if_neg hqs]
      exact hu.2.1 q
  · intro q _
    by_cases hqs : q ∈ range φ
    · obtain ⟨y, rfl⟩ := hqs
      simp only [F, if_pos (mem_range_self y), g, glue, hψi]
      norm_num
      exact ⟨by rw [push_zero]; exact hback u y, by rw [push_zero]; exact hback v y⟩
    · have hqB : q ∉ B := fun hb => hqs (image_subset_range _ _ hb)
      simp only [F, if_neg hqs]
      exact ⟨trivial, h q hqB⟩

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {ι : M → W}

omit [T2Space M] in
/-- A field without zeros which is continuous in the ambient space is a relative vector field. -/
theorem IsImmersion.isRelativeVectorField (hι : IsImmersion E3 ι) {u : M → E3}
    (hu : Continuous fun x => ambient ι x (u x)) (hu0 : ∀ x, u x ≠ 0) :
    IsRelativeVectorField 𝓘(ℝ, E3) (fun x => (u x : TangentSpace 𝓘(ℝ, E3) x)) := by
  refine ⟨continuous_iff_continuousAt.2 fun x => ?_, hu0, fun x hx => ?_⟩
  · have h' := (hι.continuousWithinAt_ambient_iff (p := id) (u := u) (s := univ) (z := x)
      continuousWithinAt_id).1 hu.continuousWithinAt
    rwa [continuousWithinAt_univ] at h'
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact absurd hx (notMem_empty x)

/-- **Ball pushes keep the class of a field without zeros.** -/
theorem IsBallPush.homologous_push (he : IsLocalFrameOn 𝓘(ℝ, E3) E3 ∞ e univ)
    (hι : IsImmersion E3 ι) {u : M → E3} (hu : Continuous fun x => ambient ι x (u x))
    (hu0 : ∀ x, u x ≠ 0) {A : Set M} {k : M ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ M} (hk : IsBallPush A k) :
    Homologous 𝓘(ℝ, E3) (fun x => EulerVect.push (E := E3) k u x)
      (fun x => (u x : TangentSpace 𝓘(ℝ, E3) x)) := by
  induction hk with
  | refl =>
    rw [show EulerVect.push (Diffeomorph.refl 𝓘(ℝ, E3) M ∞) u = u from funext fun x =>
      push_eq_of_eventually_eq_id _ u (Eventually.of_forall fun y => rfl)]
    exact .of_isRelativeVectorField (hι.isRelativeVectorField hu hu0)
  | @step k s hk φ hφ hs hA ih =>
    have hw := continuous_push hι hu k
    have hw0 : ∀ x, EulerVect.push k u x ≠ 0 := fun x h0 => hu0 _ ((push_eq_zero_iff k u).1 h0)
    rw [push_trans]
    refine Homologous.trans (homologous_of_eqOn_compl_openEmbedding_ball he
      (hι.isRelativeVectorField (continuous_push hι hw s)
        fun x h0 => hw0 _ ((push_eq_zero_iff s _).1 h0))
      (hι.isRelativeVectorField hw hw0) hφ fun x hx => ?_) ih
    refine push_eq_of_eventually_eq_id s _ ?_
    filter_upwards [((isCompact_closedBall 0 1).image hφ.continuous).isClosed.isOpen_compl.mem_nhds
      hx] with y hy using hs y hy

end EulerVect
