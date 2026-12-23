/-
Unitary tubes about the short closed Reeb orbits, and a frame that is standard on them.
-/
import Canon.Lemmas.EmbeddedContact.Flat.DisjointTubes
import Canon.Lemmas.EmbeddedContact.Flat.Turn
import Canon.Lemmas.EmbeddedContact.Flat.Unitary
import Canon.Lemmas.EmbeddedContact.Nearby.TubeAxis

/-!
# Unitary tubes and a frame that is standard on the axes

A compatible almost complex structure is standard on the short closed orbits, in suitable
coordinates near them.  An orthonormal frame of its metric can be turned until it consists there of
the coordinate vectors.

## Main results

* `EmbeddedContact.Flat.exists_turned_tubes`: the tubes and the turned frame.
-/

open Complex Filter Manifold3 Set Topology FarFloer.Taubes
open SeibergWitten SeibergWitten.VortexLine SeibergWitten.VortexSurface
open EmbeddedContact.Ends (modelDeriv)
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace EmbeddedContact.Flat

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : M → Fin 3 → ℝ}

/-- **Unitary tubes** about the short closed orbits, and a frame turned so that it is standard on
them. -/
theorem exists_turned_tubes [T2Space M] [CompactSpace M] (hn : IsNondegenerateReeb α)
    (hJ : IsCompatibleStructure α J) (h : IsReebFrame o he α v)
    (hX : leftMul he v = complexStructure α J) (L : ℝ) :
    ∃ (n : ℕ) (T : Fin n → ℝ) (r : ℝ) (Ψ : Fin n → ℝ × ℂ → M) (H : Fin n → ℝ × ℂ → ℝ)
      (K : ℝ × M → ℍ[ℝ]), 0 < r ∧
      (∀ i, IsReebOrbit α (fun t => Ψ i (t, 0)) (T i) ∧ T i < L ∧
        IsContactTube α (T i) r (Ψ i) (H i) ∧ ∀ (t : ℝ) (w : ℂ),
          J (Ψ i (t, 0)) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, 0) (0, w)) =
            mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, 0) (0, I * w)) ∧
      (Pairwise fun i j => Disjoint (Ψ i '' {p | ‖p.2‖ < r}) (Ψ j '' {p | ‖p.2‖ < r})) ∧
      (∀ γ T', IsReebOrbit α γ T' → T' < L → ∃ i, range γ = range fun t => Ψ i (t, 0)) ∧
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ K ∧ (∀ p, ‖K p‖ = 1) ∧ (∀ x, K (0, x) = 1) ∧
      ∀ i t, turnedFrame (fun x => K (1, x)) e 0 (Ψ i (t, 0)) =
          mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, 0) (1, 0) ∧
        turnedFrame (fun x => K (1, x)) e 1 (Ψ i (t, 0)) =
          mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, 0) (0, 1) ∧
        turnedFrame (fun x => K (1, x)) e 2 (Ψ i (t, 0)) =
          mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, 0) (0, I) := by
  have hα := h.isContactForm
  obtain ⟨n, T, r, Ψ, H, hr, hΨ, hd, hL⟩ := exists_disjoint_tubes hα hn L
    (P := fun _ Ψ _ => ∀ (t : ℝ) (w : ℂ),
      J (Ψ (t, 0)) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (t, 0) (0, w)) =
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (t, 0) (0, I * w))
    fun γ T hγ => exists_isContactTube_unitary hα hJ hγ
  have hT (i : Fin n) : 0 < T i := (hΨ i).1.1
  have h0 (i : Fin n) (t a b : ℝ) (w : ℂ) :
      tubeStructure (leftMul he v) (Ψ i) (t, 0) (a, b, w) = (-b, a, I * w) := by
    rw [hX]
    exact tubeStructure_axis hα (hΨ i).2.2.1 hJ (hΨ i).2.2.2 t (a, b, w)
  obtain ⟨K, k, hK, hK1, hK0, hKe⟩ := exists_turn h hT (fun i => (hΨ i).2.2.1) hd h0
  let u (i : Fin n) (t : ℝ) : ℂ := exp (2 * Real.pi * k i * t / T i * I)
  let U (i : Fin n) (t : ℝ) : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ (u i t)
  have hu (i : Fin n) (t : ℝ) : ‖u i t‖ = 1 := by
    have h1 : u i t = exp ((2 * Real.pi * k i * t / T i : ℝ) * I) := by
      push_cast
      rfl
    rw [h1, norm_exp_ofReal_mul_I]
  have hU (i : Fin n) : ContDiff ℝ ∞ (U i) := by
    have h1 : ContDiff ℝ ∞ fun t : ℝ => (t : ℂ) := ofRealCLM.contDiff
    exact (ContinuousLinearMap.mul ℝ ℂ).contDiff.comp (by fun_prop : ContDiff ℝ ∞ (u i))
  have hUp (i : Fin n) : Function.Periodic (U i) (T i) := fun t => by
    have h1 : (T i : ℂ) ≠ 0 := ofReal_ne_zero.2 (hT i).ne'
    refine congrArg (ContinuousLinearMap.mul ℝ ℂ) (exp_eq_exp_iff_exists_int.2 ⟨k i, ?_⟩)
    push_cast
    field_simp
  have hUd (i : Fin n) (t : ℝ) : (U i t).det = 1 := by
    rw [det_eq_inner]
    change ⟪I * (u i t * 1), u i t * I⟫ = 1
    rw [mul_one, mul_comm (u i t), real_inner_self_eq_norm_sq, norm_mul, norm_I, hu, one_mul,
      one_pow]
  choose ρ' h' using fun i => (hΨ i).2.2.1.exists_comp (hT i) (hU i) (hUp i) (hUd i)
  obtain ⟨r', h1, h2⟩ := ((eventually_all.2 fun i => Ioc_mem_nhdsGT (h' i).radius_pos).and
    (Ioc_mem_nhdsGT hr)).exists
  let Ψ' (i : Fin n) (p : ℝ × ℂ) : M := Ψ i (p.1, U i p.1 p.2)
  have hΨ0 (i : Fin n) (t : ℝ) : Ψ' i (t, 0) = Ψ i (t, 0) :=
    congrArg (fun z => Ψ i (t, z)) (map_zero (U i t))
  have hD (i : Fin n) (t c : ℝ) (w : ℂ) :
      modelDeriv (Ψ' i) (t, 0) (c, w) = modelDeriv (Ψ i) (t, 0) (c, u i t * w) := by
    obtain ⟨A, hA, hA'⟩ := exists_hasFDerivAt_linearChange (hU i) (t, 0)
    have h3 : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, U i t 0) := by
      rw [map_zero]
      exact ((hΨ i).2.2.1.contMDiffAt ((hΨ i).2.2.1.norm_axis_lt t)).mdifferentiableAt (by simp)
    rw [modelDeriv_comp (h := fun p : ℝ × ℂ => (p.1, U i p.1 p.2)) h3 hA, hA', map_zero]
    simp [U]
  have himage (i : Fin n) : Ψ' i '' {p | ‖p.2‖ < r'} ⊆ Ψ i '' {p | ‖p.2‖ < r} := by
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨(p.1, U i p.1 p.2), ?_, rfl⟩
    change ‖u i p.1 * p.2‖ < r
    rw [norm_mul, hu, one_mul]
    exact lt_of_lt_of_le hp h2.2
  let F (k : Fin 3) (x : M) : Space := turnedFrame (fun x => K (1, x)) e k x
  refine ⟨n, T, r', Ψ', _, K, h2.1, fun i => ⟨?_, (hΨ i).2.1, (h' i).mono h2.1 (h1 i).2,
    fun t w => ?_⟩, fun i j hij => (hd hij).mono ?_ ?_, fun γ T' hγ hT' => ?_, hK, hK1, hK0,
    fun i t => ⟨?_, ?_, ?_⟩⟩
  · rw [funext (hΨ0 i)]
    exact (hΨ i).1
  · let J' (x : M) : Space →L[ℝ] Space := J x
    refine (congrArg (J' _) (hD i t 0 w)).trans ?_
    rw [hΨ0]
    refine ((hΨ i).2.2.2 t _).trans ((hD i t 0 _).trans ?_).symm
    rw [mul_left_comm]
    rfl
  · exact himage i
  · exact himage j
  · obtain ⟨i, hi⟩ := hL γ T' hγ hT'
    exact ⟨i, by rw [hi, funext (hΨ0 i)]⟩
  · refine (congrArg (F 0) (hΨ0 i t)).trans ((hKe i t).1.trans ((hD i t 1 0).trans ?_).symm)
    rw [mul_zero]
    rfl
  · refine (congrArg (F 1) (hΨ0 i t)).trans ((hKe i t).2.1.trans ((hD i t 0 1).trans ?_).symm)
    rw [mul_one]
    rfl
  · refine (congrArg (F 2) (hΨ0 i t)).trans ((hKe i t).2.2.trans ((hD i t 0 I).trans ?_).symm)
    rw [mul_comm]
    rfl

end EmbeddedContact.Flat
