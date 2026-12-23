/-
Changes of changed frames.
-/
import Canon.Lemmas.EmbeddedContact.Flat.FrameCoordinates
import Canon.Lemmas.EmbeddedContact.Flat.NarrowTubes
import Canon.Lemmas.EmbeddedContact.Flat.TubeFrames
import Canon.Lemmas.EmbeddedContact.Nearby.TubeChange
import Canon.Lemmas.Manifold.OneFormBracket

/-!
# Changes of changed frames

A frame that is changed in thin tubes about closed orbits, and then changed again in thinner ones,
is a change of the first frame.

## Main results

* `EmbeddedContact.Flat.HasTubeBounds.glue`: bounds in a thin tube and outside it.
* `EmbeddedContact.Flat.IsFrameChange.trans`: changes of changed frames.
* `EmbeddedContact.Flat.exists_isFrameChange_self`: a frame is a change of itself.
-/

open Complex Filter Manifold3 SeibergWitten.VortexSurface Set Topology
open EmbeddedContact.Ends (modelDeriv)
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact.Flat

/-- **Bounds in a thin tube and outside it** are bounds. -/
theorem HasTubeBounds.glue {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g g' : ℝ × ℂ → V} {C δ δ' : ℝ} {R : Finset ℝ} (h : HasTubeBounds C δ R g)
    (h' : HasTubeBounds C δ' R g') (hf : ∀ p : ℝ × ℂ, ‖p.2‖ < δ → ContDiffAt ℝ ∞ f p)
    (hfg : ∀ p : ℝ × ℂ, δ' ≤ ‖p.2‖ → ‖p.2‖ < δ → f p = g p)
    (hfg' : ∀ p : ℝ × ℂ, ‖p.2‖ < δ' → f p = g' p) : HasTubeBounds C δ R f := fun p hp => by
  refine ⟨hf p hp, ?_⟩
  have hO {r : ℝ} {p : ℝ × ℂ} (hp : ‖p.2‖ < r) : ∀ᶠ q : ℝ × ℂ in 𝓝 p, ‖q.2‖ < r :=
    (isOpen_lt continuous_snd.norm continuous_const).mem_nhds hp
  rcases lt_or_ge ‖p.2‖ δ' with hpδ | hpδ
  · have h1 : f =ᶠ[𝓝 p] g' := (hO hpδ).mono hfg'
    rw [h1.fderiv_eq, h1.fderiv.fderiv_eq]
    exact (h' p hpδ).2
  · have h1 (q : ℝ × ℂ) (hq : ‖q.2‖ < δ) (hq' : δ' ≤ ‖q.2‖) : fderiv ℝ f q = fderiv ℝ g q :=
      fderiv_eq_of_le_norm ((hf q hq).differentiableAt (by simp))
        ((h q hq).1.differentiableAt (by simp)) hq' ((hO hq).mono fun q' h1 h2 => hfg q' h2 h1)
    have h2 : fderiv ℝ (fderiv ℝ f) p = fderiv ℝ (fderiv ℝ g) p :=
      fderiv_eq_of_le_norm (((hf p hp).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))
        (((h p hp).1.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)) hpδ
        ((hO hp).mono h1)
    rw [h1 p hp hpδ, h2]
    exact (h p hp).2

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α₀ α α' α'' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {e e' e'' : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {he'' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e'' univ} {v v' v'' : M → Fin 3 → ℝ}

/-- The values of a smooth form on the vectors of a smooth frame are smooth. -/
theorem contMDiff_form_frame (hα : Manifold.IsSmoothForm (𝓡 3) α)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) :
    ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun x k => α x fun _ => e k x :=
  contMDiff_pi_space.2 fun k => (Manifold.IsSmoothForm.contMDiff_apply_vectorField hα
    (contMDiffOn_univ.1 (he.contMDiffOn k))).congr fun x =>
      congrArg (α x) (funext fun j => by fin_cases j; rfl)

variable {ι : Type*} {T ρ : ι → ℝ} {Ψ : ι → ℝ × ℂ → M} {H : ι → ℝ × ℂ → ℝ}

/-- **Changes of changed frames** are changes of the first frame. -/
theorem IsFrameChange.trans (hΨ : ∀ i, IsContactTube α₀ (T i) (ρ i) (Ψ i) (H i))
    (hd : Pairwise fun i j => Disjoint (Ψ i '' {p | ‖p.2‖ < ρ i}) (Ψ j '' {p | ‖p.2‖ < ρ j}))
    (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
    (h'' : IsReebFrame o he'' α'' v'') {C C' δ δ' : ℝ} (hδ' : 0 < δ') (hδ : δ' ≤ δ)
    (hρ : ∀ i, δ ≤ ρ i) (h : IsFrameChange Ψ C δ e e' α α' v v')
    (h' : IsFrameChange Ψ C' δ' e' e'' α' α'' v' v'') :
    IsFrameChange Ψ (C + C') δ e e'' α α'' v v'' := by
  have hoff (i : ι) (p : ℝ × ℂ) (hp : δ' ≤ ‖p.2‖) (hp' : ‖p.2‖ < δ) :
      α'' (Ψ i p) = α' (Ψ i p) ∧ v'' (Ψ i p) = v' (Ψ i p) ∧ ∀ k, e'' k (Ψ i p) = e' k (Ψ i p) := by
    refine h'.eq_of_notMem _ fun j => ?_
    rintro ⟨q, hq, hqp⟩
    have h1 : ‖q.2‖ < ρ j := (lt_of_lt_of_le hq hδ).trans_le (hρ j)
    have h2 : ‖p.2‖ < ρ i := hp'.trans_le (hρ i)
    rcases eq_or_ne i j with rfl | hij
    · exact (lt_of_lt_of_le hq hp).ne (congrArg norm (((hΨ i).eq_iff q p h1 h2).1 hqp).1)
    · exact Set.disjoint_left.1 (hd hij) ⟨p, h2, rfl⟩ ⟨q, h1, hqp⟩
  refine ⟨fun x hx => ?_, fun i => ?_, fun i p hp w => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := h.eq_of_notMem x hx
    obtain ⟨h4, h5, h6⟩ := h'.eq_of_notMem x fun i hi =>
      hx i (image_mono (fun p hp => lt_of_lt_of_le hp hδ) hi)
    exact ⟨h4.trans h1, h5.trans h2, fun k => (h6 k).trans (h3 k)⟩
  · obtain ⟨E, R, hRC, hR, -, hE, hEb, hvb, hαb⟩ := h.exists_eq i
    obtain ⟨E', R', hRC', hR', hE0', hE', hEb', hvb', hαb'⟩ := h'.exists_eq i
    have hb (p : ℝ × ℂ) (hp : ‖p.2‖ < δ) : Function.Bijective (modelDeriv (Ψ i) p) := by
      have h1 : Function.Surjective (modelDeriv (Ψ i) p) := fun w =>
        ⟨_, (equivFun_symm_eq_modelDeriv he' (fun k => hE k p hp) _).symm.trans
          (LinearEquiv.symm_apply_apply _ w)⟩
      exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (modelDeriv (Ψ i) p).toLinearMap) (by simp)).2 h1, h1⟩
    have hΨi := (hΨ i).mono (hδ'.trans_le hδ) (hρ i)
    obtain ⟨F, _, hF⟩ := hΨi.exists_fields hb he''
    have hFE' (k : Fin 3) (p : ℝ × ℂ) (hp : ‖p.2‖ < δ') : F k p = E' k p :=
      (hb p (hp.trans_le hδ)).1 ((((hF p (hp.trans_le hδ)).2 k).2.2).trans (hE' k p hp))
    have hFE (k : Fin 3) (p : ℝ × ℂ) (hp : δ' ≤ ‖p.2‖) (hp' : ‖p.2‖ < δ) : F k p = E k p :=
      (hb p hp').1 (((hF p hp').2 k).2.2.trans (((hoff i p hp hp').2.2 k).trans (hE k p hp')))
    have hs {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : M → V}
        (hf : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f) (p : ℝ × ℂ) (hp : ‖p.2‖ < δ) :
        ContDiffAt ℝ ∞ (fun p => f (Ψ i p)) p :=
      contMDiffAt_iff_contDiffAt.1 (hf.contMDiffAt.comp p (hΨi.contMDiffAt hp))
    have hU (s) (hs : s ∈ R ∪ R') : 0 < s := (Finset.mem_union.1 hs).elim (hR s) (hR' s)
    have hC : C ≤ C + C' := le_add_of_nonneg_right ((Nat.cast_nonneg _).trans hRC')
    have hC' : C' ≤ C + C' := le_add_of_nonneg_left ((Nat.cast_nonneg _).trans hRC)
    have hg {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f g g' : ℝ × ℂ → V}
        (h : HasTubeBounds C δ R g) (h' : HasTubeBounds C' δ' R' g') :=
      HasTubeBounds.glue (f := f) (h.mono_of_subset hC le_rfl Finset.subset_union_left hU)
        (h'.mono_of_subset hC' le_rfl Finset.subset_union_right hU)
    refine ⟨F, R ∪ R', ?_, hU, fun t => ?_, fun k p hp => ((hF p hp).2 k).2.2.symm, fun k =>
      hg (hEb k) (hEb' k) (fun p hp => ((hF p hp).2 k).1) (hFE k) (hFE' k),
      hg hvb hvb' (hs h''.contMDiff) (fun p hp hp' => (hoff i p hp hp').2.1) fun p hp => rfl,
      hg hαb hαb' (hs (contMDiff_form_frame h''.isSmoothForm he'')) (fun p hp hp' => ?_)
        fun p hp => rfl⟩
    · have h1 : ((R ∪ R').card : ℝ) ≤ R.card + R'.card := by
        exact_mod_cast Finset.card_union_le R R'
      linarith
    · have h1 : ‖((t, 0) : ℝ × ℂ).2‖ < δ' := by simpa using hδ'
      simp only [hFE' _ _ h1]
      exact hE0' t
    · obtain ⟨h1, -, h2⟩ := hoff i p hp hp'
      simp only [h1, h2]
  · have h0 : 0 ≤ C' := by
      obtain ⟨-, R', h1, -⟩ := h'.exists_eq i
      exact (Nat.cast_nonneg _).trans h1
    have h1 := h.abs_sub_le i p hp w
    rcases lt_or_ge ‖p.2‖ δ' with hpδ | hpδ
    · refine (_root_.abs_sub_le _ _ _).trans ((add_le_add (h'.abs_sub_le i p hpδ w) h1).trans_eq ?_)
      ring
    · rw [(hoff i p hpδ hp).1]
      refine h1.trans ?_
      gcongr
      exact le_add_of_nonneg_right h0

/-- **A frame is a change of itself** in thin tubes. -/
theorem exists_isFrameChange_self [Finite ι]
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} (h : IsReebFrame o he α v)
    (hT : ∀ i, 0 < T i) (hΨ : ∀ i, IsContactTube α (T i) (ρ i) (Ψ i) (H i))
    (he0 : ∀ i t k, e k (Ψ i (t, 0)) = modelDeriv (Ψ i) (t, 0) (stdFrame k)) :
    ∃ C δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ≤ δ₀, IsFrameChange Ψ C δ e e α α v v := by
  have key (i : ι) : ∃ C r : ℝ, 0 < r ∧ ∃ E : ℝ × ℂ → Fin 3 → ℝ × ℂ,
      (∀ t, E (t, 0) = stdFrame) ∧ (∀ p : ℝ × ℂ, ‖p.2‖ < r → ∀ k,
        e k (Ψ i p) = modelDeriv (Ψ i) p (E p k)) ∧ HasTubeBounds C r ∅ fun p =>
          (E p, v (Ψ i p), fun k => α (Ψ i p) fun _ => e k (Ψ i p)) := by
    obtain ⟨s, hs, hsρ, E, hE, hEp, hE0, -, hEe⟩ := (hΨ i).exists_isTubeFrame h (hT i) (he0 i)
    have hf {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : M → V}
        (hf : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f) (p : ℝ × ℂ) (hp : ‖p.2‖ < s) :
        ContDiffAt ℝ ∞ (fun p => f (Ψ i p)) p :=
      contMDiffAt_iff_contDiffAt.1 (hf.contMDiffAt.comp p ((hΨ i).contMDiffAt (hp.trans hsρ)))
    have hadd (p : ℝ × ℂ) : p + (T i, 0) = (p.1 + T i, p.2) := Prod.ext rfl (add_zero p.2)
    have hp (p : ℝ × ℂ) (hp : ‖p.2‖ < s) : Ψ i (p + (T i, 0)) = Ψ i p :=
      (((hΨ i).eq_iff p _ (hp.trans hsρ) (by simpa using hp.trans hsρ)).2
        ⟨by simp, 1, by simp⟩).symm
    obtain ⟨C, hC, -⟩ := exists_hasTubeBounds (hT i) (fun p hp => hE.contDiffAt.prodMk
      ((hf h.contMDiff p hp).prodMk (hf (contMDiff_form_frame h.isSmoothForm he) p hp)))
      (fun p hp' => Prod.ext ((congrArg E (hadd p)).trans (hEp p.1 p.2))
        (congrArg (fun x => (v x, fun k => α x fun _ => e k x)) (hp p hp'))) (half_lt_self hs)
    exact ⟨C, s / 2, half_pos hs, E, hE0, fun p hp => (hEe p (by linarith)).2, hC⟩
  choose C r hr E hE0 hE hC using key
  obtain ⟨C₀, hC₀⟩ := (finite_range C).bddAbove
  rw [mem_upperBounds, forall_mem_range] at hC₀
  obtain ⟨δ₀, hδ₀r, hδ₀ : 0 < δ₀⟩ := ((eventually_all.2 fun i =>
    (eventually_le_nhds (hr i)).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin).exists
      (f := 𝓝[>] (0 : ℝ))
  refine ⟨max C₀ 0, δ₀, hδ₀, fun δ hδ => ⟨fun _ _ => ⟨rfl, rfl, fun _ => rfl⟩, fun i => ?_,
    fun i p hp w => ?_⟩⟩
  · have h1 := (hC i).mono_of_subset (R' := ∅) ((hC₀ i).trans (le_max_left _ 0))
      (hδ.trans (hδ₀r i)) subset_rfl (by simp)
    have h2 {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
        [NormedSpace ℝ W] {L : V →L[ℝ] W} (hL : ∀ x, ‖L x‖ ≤ ‖x‖) : ‖L‖ ≤ 1 :=
      L.opNorm_le_bound zero_le_one fun x => (hL x).trans_eq (one_mul _).symm
    refine ⟨fun k p => E i p k, ∅, by simp, by simp, fun t => ?_, fun k p hp =>
      hE i p (hp.trans_le (hδ.trans (hδ₀r i))) k, fun k => ?_, ?_, ?_⟩
    · simp only [hE0]
      exact ⟨rfl, rfl, rfl⟩
    · exact h1.clm_comp (L := (ContinuousLinearMap.proj k).comp (.fst ℝ _ _)) (h2 fun x =>
        (norm_le_pi_norm _ k).trans (norm_fst_le x))
    · exact h1.clm_comp (L := (ContinuousLinearMap.fst ℝ _ _).comp (.snd ℝ _ _)) (h2 fun x =>
        (norm_fst_le _).trans (norm_snd_le x))
    · exact h1.clm_comp (L := (ContinuousLinearMap.snd ℝ _ _).comp (.snd ℝ _ _)) (h2 fun x =>
        (norm_snd_le _).trans (norm_snd_le x))
  · rw [sub_self, abs_zero]
    positivity

end EmbeddedContact.Flat
