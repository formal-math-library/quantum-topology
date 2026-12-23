import Canon.Lemmas.CobordismSingularities.Structured.DegenerateFlow
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# A transport that keeps the values of vectors is somewhere a translation

Let `f` move the points of a set `W` along a parameter and carry vectors to vectors with the same
value, the value determining the vector.  Among the smoothly parametrised pieces of a relatively
open part `O` of `W` along which the vector of each value depends differentiably on the parameters
there is one of greatest dimension; the moved pieces add no dimension, so the centre of such a
piece solves a Lipschitz equation with the initial value at rest and moves by translation.

## Main results

* `exists_forall_eq_add_smul`: some point of `O` moves by translation.
-/

open Filter Function Set

open scoped Topology

namespace CobordismSingularities

/-- In every relatively open nonempty part of `W` some point is only translated by a transport
that is given near every translated point by a differentiable map whose derivative carries the
vectors to the vectors with the same value. -/
theorem exists_forall_eq_add_smul {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {W O : Set E} {val : E → E → Y → Prop} {f : E × ℝ → E}
    {proj : E →L[ℝ] E} {δ : E} {c : ℝ} (hOW : O ⊆ W) (hO : ∀ x ∈ O, O ∈ 𝓝[W] x)
    (hne : O.Nonempty) (hproj : ∀ x ∈ W, proj x = x) (hprojδ : proj δ = 0)
    (hval : ∀ x ∈ W, ∀ u v y, val x u y → val x v y → u = v)
    (htan : ∀ x ∈ W, ∀ v (γ : ℝ → E), HasDerivAt γ v 0 → γ 0 = x →
      (∀ᶠ t in 𝓝 0, γ t ∈ W) → ∃ y, val x v y)
    (hδ : ∀ x ∈ W, ∃ y, val x δ y) (h0 : ∀ x ∈ W, f (x, 0) = x)
    (hcl : ∀ x ∈ W, ∀ b < c, IsClosed (Icc 0 b ∩ {a | f (x, a) = x + a • δ}))
    (hloc : ∀ x ∈ W, ∀ τ ∈ Ico 0 c, f (x, τ) = x + τ • δ →
      ∃ (φ : E × ℝ → E) (A : E × ℝ → E →L[ℝ] E),
        ContDiffAt ℝ 1 φ (x, τ) ∧ ContDiffAt ℝ 1 A (x, τ) ∧
        ∀ᶠ p in 𝓝 (x, τ), (∀ v b, fderiv ℝ φ p (v, b) = A p (v + b • δ)) ∧
          (p.1 ∈ W → 0 ≤ p.2 → f p = φ p ∧ proj (φ p) ∈ W ∧
            (∀ v y, val p.1 v y → val (proj (φ p)) (A p v) y) ∧
            ∀ u y, val (proj (φ p)) u y → ∃ v, val p.1 v y)) :
    ∃ x ∈ O, ∀ a ∈ Ico 0 c, f (x, a) = x + a • δ := by
  classical
  -- pieces along which the vector of every value is differentiable
  let Piece : ℕ → Prop := fun m => ∃ (P : (Fin m → ℝ) → E) (U : Set (Fin m → ℝ)),
    IsOpen U ∧ U.Nonempty ∧ ContDiffOn ℝ 1 P U ∧
      (∀ s ∈ U, P s ∈ O ∧ Injective (fderiv ℝ P s)) ∧
      ∀ y, ∃ Z : (Fin m → ℝ) → E, ContDiffOn ℝ 1 Z U ∧ ∀ s ∈ U, ∀ v, val (P s) v y → Z s = v
  have hzero : Piece 0 := by
    obtain ⟨x₀, hx₀⟩ := hne
    refine ⟨fun _ => x₀, univ, isOpen_univ, univ_nonempty, contDiffOn_const,
      fun s _ => ⟨hx₀, Function.injective_of_subsingleton _⟩, fun y => ?_⟩
    by_cases h : ∃ v, val x₀ v y
    · exact ⟨fun _ => h.choose, contDiffOn_const,
        fun s _ v hv => hval x₀ (hOW hx₀) _ _ y h.choose_spec hv⟩
    · exact ⟨0, contDiffOn_const, fun s _ v hv => absurd ⟨v, hv⟩ h⟩
  suffices key : ∀ d m, Module.finrank ℝ E + 1 ≤ m + d → Piece m →
      ∃ x ∈ O, ∀ a ∈ Ico 0 c, f (x, a) = x + a • δ from
    key (Module.finrank ℝ E + 1) 0 (by omega) hzero
  intro d
  induction d with
  | zero =>
    rintro m hm ⟨P, U, -, ⟨s, hs⟩, -, hPU, -⟩
    have := LinearMap.finrank_le_finrank_of_injective
      (f := (fderiv ℝ P s : (Fin m → ℝ) →ₗ[ℝ] E)) (hPU s hs).2
    simp at this
    omega
  | succ d ih =>
    intro m hm hm'
    by_cases hmax : Piece (m + 1)
    · exact ih (m + 1) (by omega) hmax
    obtain ⟨P, U, hU, ⟨s₀, hs₀⟩, hP, hPU, hPval⟩ := hm'
    have hθ : P s₀ ∈ W := hOW (hPU s₀ hs₀).1
    refine ⟨P s₀, (hPU s₀ hs₀).1, fun a ha => ?_⟩
    have hseg : Icc 0 a ⊆ {b | f (P s₀, b) = P s₀ + b • δ} := by
      refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin
        (inter_comm (Icc 0 a) _ ▸ hcl _ hθ a ha.2) (by simp [h0 _ hθ]) ?_
      rintro τ ⟨hτ, hτ0, hτa⟩
      obtain ⟨φ, A, hφ, hA, hev⟩ := hloc _ hθ τ ⟨hτ0, hτa.trans ha.2⟩ hτ
      let T : (Fin m → ℝ) × ℝ → E × ℝ := fun p => (P p.1, p.2)
      let Q : (Fin m → ℝ) × ℝ → E := fun p => proj (φ (T p))
      have hT : ContDiffAt ℝ 1 T (s₀, τ) :=
        ((hP.contDiffAt (hU.mem_nhds hs₀)).comp _ contDiffAt_fst).prodMk contDiffAt_snd
      have hTc : Tendsto T (𝓝 (s₀, τ)) (𝓝 (P s₀, τ)) := hT.continuousAt
      have hφτ : φ (P s₀, τ) = P s₀ + τ • δ := (hev.self_of_nhds.2 hθ hτ0).1.symm.trans hτ
      have hQτ : Q (s₀, τ) = P s₀ := by
        show proj (φ (P s₀, τ)) = _
        rw [hφτ, map_add, map_smul, hprojδ, smul_zero, add_zero, hproj _ hθ]
      have hQc : ContinuousAt Q (s₀, τ) :=
        proj.continuous.continuousAt.comp (hφ.continuousAt.comp_of_eq hTc rfl)
      have hO' : ∀ᶠ p in 𝓝 (s₀, τ), Q p ∈ W → Q p ∈ O :=
        (show Tendsto Q (𝓝 (s₀, τ)) (𝓝 (P s₀)) from hQτ ▸ hQc.tendsto).eventually
          (eventually_nhdsWithin_iff.1 (hO _ (hPU s₀ hs₀).1))
      obtain ⟨N, hN, hNo, hN₀⟩ := eventually_nhds_iff.1
        ((continuous_fst.tendsto (s₀, τ)).eventually (hU.eventually_mem hs₀) |>.and
          ((hTc.eventually hev).and ((hTc.eventually (hφ.eventually (by simp))).and
            ((hTc.eventually (hA.eventually (by simp))).and hO'))))
      have hTN : ContDiffOn ℝ 1 T N :=
        (hP.comp contDiffOn_fst fun p hp => (hN p hp).1).prodMk contDiffOn_snd
      have hQN : ContDiffOn ℝ 1 Q N := fun p hp =>
        (proj.contDiff.contDiffAt.comp p ((hN p hp).2.2.1.comp p
          (hTN.contDiffAt (hNo.mem_nhds hp)))).contDiffWithinAt
      have hQ' : ∀ p ∈ N, ∀ v b,
          fderiv ℝ Q p (v, b) = proj (A (T p) (fderiv ℝ P p.1 v + b • δ)) := by
        intro p hp v b
        have hP' : HasFDerivAt P (fderiv ℝ P p.1) p.1 :=
          ((hP.contDiffAt (hU.mem_nhds (hN p hp).1)).differentiableAt (by simp)).hasFDerivAt
        have h : HasFDerivAt Q (proj.comp ((fderiv ℝ φ (T p)).comp
            (((fderiv ℝ P p.1).comp (ContinuousLinearMap.fst ℝ _ _)).prod
              (ContinuousLinearMap.snd ℝ _ _)))) p :=
          proj.hasFDerivAt.comp p (((hN p hp).2.2.1.differentiableAt (by simp)).hasFDerivAt.comp p
            ((hP'.comp p hasFDerivAt_fst).prodMk hasFDerivAt_snd))
        rw [h.fderiv]
        exact congrArg proj ((hN p hp).2.1.1 _ _)
      -- the vector with the value of `δ`
      obtain ⟨ν, hν⟩ := hδ _ hθ
      obtain ⟨Zν, hZν, hZνv⟩ := hPval ν
      have hfix : ∀ v y, val (P s₀) v y → A (P s₀, τ) v = v := fun v y hv => by
        refine hval _ hθ _ _ y ?_ hv
        have h := (hev.self_of_nhds.2 hθ hτ0).2.2.1 v y hv
        rwa [show proj (φ (P s₀, τ)) = P s₀ from hQτ] at h
      -- every piece that the moved one gives has the same dimension
      have hdeg : ∀ p ∈ N, τ < p.2 → ¬ Injective (fderiv ℝ Q p) := by
        intro p hp hpτ hpi
        refine hmax ?_
        let e : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin m → ℝ) × ℝ :=
          ContinuousLinearEquiv.ofFinrankEq (by simp)
        let V : Set ((Fin m → ℝ) × ℝ) :=
          (N ∩ {q | τ < q.2}) ∩ fderiv ℝ Q ⁻¹' {L | Injective L}
        have hV : IsOpen V :=
          ContinuousOn.isOpen_inter_preimage
            ((hQN.continuousOn_fderiv_of_isOpen hNo le_rfl).mono inter_subset_left)
            (hNo.inter (isOpen_lt continuous_const continuous_snd))
            ContinuousLinearMap.isOpen_injective
        refine ⟨Q ∘ e, e ⁻¹' V, hV.preimage e.continuous,
          ⟨e.symm p, by simpa [V] using ⟨⟨hp, hpτ⟩, hpi⟩⟩,
          hQN.comp e.contDiff.contDiffOn fun q hq => hq.1.1, fun q hq => ?_, fun y => ?_⟩
        · obtain ⟨hq0, hq1, -, -, hqO⟩ := hN _ hq.1.1
          refine ⟨hqO (hq1.2 (hOW (hPU _ hq0).1) (hτ0.trans hq.1.2.le)).2.1, ?_⟩
          rw [e.comp_right_fderiv]
          exact hq.2.comp e.injective
        · obtain ⟨Z, hZ, hZv⟩ := hPval y
          refine ⟨fun q => A (T (e q)) (Z (e q).1), ?_, fun q hq u hu => ?_⟩
          · have h1 : ContDiffOn ℝ 1 (fun p => A (T p) (Z p.1)) N := fun p hp =>
              (((hN p hp).2.2.2.1.comp p (hTN.contDiffAt (hNo.mem_nhds hp))).clm_apply
                ((hZ.contDiffAt (hU.mem_nhds (hN p hp).1)).comp p
                  contDiffAt_fst)).contDiffWithinAt
            exact h1.comp e.contDiff.contDiffOn fun q hq => hq.1.1
          · obtain ⟨hq0, hq1, -, -, -⟩ := hN _ hq.1.1
            have hW := hOW (hPU _ hq0).1
            obtain ⟨-, hQW, hfwd, hbwd⟩ := hq1.2 hW (hτ0.trans hq.1.2.le)
            obtain ⟨v, hv⟩ := hbwd u y hu
            show A (T (e q)) (Z (e q).1) = u
            rw [hZv _ hq0 v hv]
            exact hval _ hQW _ _ y (hfwd v y hv) hu
      -- the centre is at rest
      have hinj : ∀ v, fderiv ℝ Q (s₀, τ) (v, 0) = 0 → v = 0 := by
        intro v hv
        let γ : ℝ → E := fun u => P (s₀ + u • v)
        have hline : HasDerivAt (fun u : ℝ => s₀ + u • v) v 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add s₀
        have hγ : HasDerivAt γ (fderiv ℝ P s₀ v) 0 :=
          HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
            ((hP.contDiffAt (hU.mem_nhds hs₀)).differentiableAt (by simp)).hasFDerivAt hline
            (by simp)
        have hγU : ∀ᶠ u in 𝓝 (0 : ℝ), γ u ∈ W := by
          filter_upwards [hline.continuousAt.preimage_mem_nhds
            (hU.mem_nhds (by simpa using hs₀))] with u hu
          exact hOW (hPU _ hu).1
        obtain ⟨y, hy⟩ := htan _ hθ _ γ hγ (by simp [γ]) hγU
        rw [hQ' _ hN₀, zero_smul, add_zero, show T (s₀, τ) = (P s₀, τ) from rfl,
          hfix _ y hy] at hv
        have hprojv : proj (fderiv ℝ P s₀ v) = fderiv ℝ P s₀ v :=
          ((proj.hasFDerivAt.comp_hasDerivAt 0 hγ).unique
            (hγ.congr_of_eventuallyEq (hγU.mono fun u hu => hproj _ hu)))
        rw [hprojv] at hv
        exact (hPU s₀ hs₀).2 (hv.trans (map_zero _).symm)
      let Z : (Fin m → ℝ) → E := fun s => proj (A (P s, τ) (Zν s))
      have hZ : ContDiffAt ℝ 1 Z s₀ :=
        proj.contDiff.contDiffAt.comp s₀ (((hA.comp s₀
          ((hP.contDiffAt (hU.mem_nhds hs₀)).prodMk contDiffAt_const))).clm_apply
            (hZν.contDiffAt (hU.mem_nhds hs₀)))
      have hZ0 : Z s₀ = 0 := by
        show proj (A (P s₀, τ) (Zν s₀)) = 0
        rw [hZνv s₀ hs₀ δ hν, hfix δ ν hν, hprojδ]
      have hNp : ∀ᶠ p in 𝓝 (s₀, τ), p ∈ N := hNo.mem_nhds hN₀
      have h1 : ∀ᶠ p in 𝓝 (s₀, τ), (s₀, p.2) ∈ N :=
        ((continuous_const (y := s₀)).prodMk continuous_snd).tendsto (s₀, τ) |>.eventually hNp
      have h2 : ∀ᶠ p in 𝓝 (s₀, τ), (p.1, τ) ∈ N :=
        (continuous_fst.prodMk (continuous_const (y := τ))).tendsto (s₀, τ) |>.eventually hNp
      have hrest := eventually_eq_of_not_injective (hQN.contDiffAt (hNo.mem_nhds hN₀)) hinj
        (hNp.mono hdeg) hZ hZ0 <| by
        filter_upwards [h1, h2] with p hp1 hp2 hpτ hpQ
        rw [hQ' _ hp1, map_zero, zero_add, one_smul]
        obtain ⟨hq0, hq1, -, -, -⟩ := hN _ hp2
        obtain ⟨-, hW2, hfwd2, hbwd2⟩ := hq1.2 (hOW (hPU _ hq0).1) hτ0
        obtain ⟨-, -, hfwd1, -⟩ := (hN _ hp1).2.1.2 hθ (hτ0.trans hpτ)
        have hu : val (proj (φ (T (p.1, τ)))) (A (T (s₀, p.2)) δ) ν := by
          rw [show proj (φ (T (p.1, τ))) = proj (φ (T (s₀, p.2))) from hpQ]
          exact hfwd1 δ ν hν
        obtain ⟨v, hv⟩ := hbwd2 _ _ hu
        show proj (A (T (s₀, p.2)) δ) = proj (A (P p.1, τ) (Zν p.1))
        rw [hZνv _ hq0 v hv, hval _ hW2 _ _ ν hu (hfwd2 v ν hv)]
      -- so it is translated
      have hmem : ∀ᶠ b in 𝓝[≥] τ, Q (s₀, b) = Q (s₀, τ) ∧ (s₀, b) ∈ N :=
        hrest.and (((Continuous.prodMk_right s₀).tendsto τ).eventually hNp |>.filter_mono
          nhdsWithin_le_nhds)
      obtain ⟨η, hη, hηs⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 hmem
      obtain ⟨b₁, hτb, hb₁⟩ := exists_between (show τ < η from hη)
      have hsub : ∀ b ∈ Icc τ b₁, Q (s₀, b) = P s₀ ∧ (s₀, b) ∈ N := fun b hb =>
        let h := hηs ⟨hb.1, hb.2.trans_lt hb₁⟩
        ⟨h.1.trans hQτ, h.2⟩
      have hconst := constant_of_has_deriv_right_zero (a := τ) (b := b₁)
        (f := fun b => φ (P s₀, b) - b • δ) ?_ ?_
      · refine Filter.mem_of_superset (Ioo_mem_nhdsGT hτb) fun b hb => ?_
        have hbI : b ∈ Icc τ b₁ := ⟨hb.1.le, hb.2.le⟩
        show f (P s₀, b) = P s₀ + b • δ
        rw [((hN _ (hsub b hbI).2).2.1.2 hθ (hτ0.trans hb.1.le)).1]
        have h := hconst b hbI
        simp only [hφτ, add_sub_cancel_right] at h
        exact eq_add_of_sub_eq h
      · intro b hb
        have hc : ContinuousAt (fun b => φ (P s₀, b)) b :=
          (hN _ (hsub b hb).2).2.2.1.continuousAt.comp_of_eq
            (Continuous.prodMk_right (P s₀)).continuousAt rfl
        exact (hc.sub ((continuous_id.smul continuous_const).continuousAt
          (x := b))).continuousWithinAt
      · intro b hb
        obtain ⟨hbQ, hbN⟩ := hsub b ⟨hb.1, hb.2.le⟩
        obtain ⟨-, hb1, hbd, -, -⟩ := hN _ hbN
        obtain ⟨-, hbW, hbfwd, -⟩ := hb1.2 hθ (hτ0.trans hb.1)
        have hbQ' : proj (φ (P s₀, b)) = P s₀ := hbQ
        have hAδ : A (P s₀, b) δ = δ :=
          hval _ hθ _ _ ν (by simpa [T, hbQ'] using hbfwd δ ν hν) hν
        have hd : HasDerivAt (fun b => φ (P s₀, b)) δ b := by
          have h := HasFDerivAt.comp_hasDerivAt b (f := fun b : ℝ => ((P s₀, b) : E × ℝ))
            (hbd.differentiableAt (by simp)).hasFDerivAt
            (HasDerivAt.prodMk (hasDerivAt_const b (P s₀)) (hasDerivAt_id b))
          rwa [hb1.1, zero_add, one_smul, show T (s₀, b) = (P s₀, b) from rfl, hAδ] at h
        simpa [Pi.sub_def] using (hd.sub ((hasDerivAt_id b).smul_const δ)).hasDerivWithinAt
    exact hseg ⟨ha.1, le_rfl⟩

end CobordismSingularities
