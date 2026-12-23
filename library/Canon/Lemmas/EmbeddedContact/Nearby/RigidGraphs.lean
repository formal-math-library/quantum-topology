/-
Near finitely many regular curves there is exactly one complex surface each.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.Persistence
import Canon.Lemmas.EmbeddedContact.Nearby.RigidCurrents
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Rigid graphs

Near each of finitely many regular curves there is exactly one complex surface, for all structures
that are reached by small changes in thin tubes about the closed orbits. The constants are the same
for all the curves.

## Main result

* `EmbeddedContact.exists_forall_isRigidGraph`: exactly one complex surface near each curve.
-/

universe u

open EmbeddedContact.Ends EmbeddedContact.Flat FarFloer.Taubes Filter Function Manifold3 Set
open Complex (I)
open Manifold (IsLocalAddition)
open scoped ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

variable {M : Type u}

/-- A chain of regular equations, with less precision at the ends. -/
theorem IsRegularChain.mono {v : Parametrisation M} [T1Space v.Domain]
    [IsManifold 𝓘(ℂ) ω v.Domain] {σ : v.Domain → ℤˣ} {n : v.Domain → ℤ} {Y : v.Domain → ℂ}
    {hY : IsSurfaceField v σ n Y} {θ : v.Domain → ℂ} {S : v.Domain → ℝ → ℝ → ℂ →L[ℝ] ℂ} {η η' : ℝ}
    {B : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ} (hη : η ≤ η') {l : List ℝ} :
    ∀ {B' : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ}, IsRegularChain hY θ S η B l B' →
      IsRegularChain hY θ S η' B l B' := by
  induction l with
  | nil => exact fun h => h
  | cons s l ih =>
    rintro B' ⟨B'', h, hs, h'⟩
    exact ⟨B'', ih h, hs, { h' with
      eventually_le := fun p hp => (h'.eventually_le p hp).mono fun z hz q =>
        ⟨(hz q).1.trans (by gcongr), (hz q).2.trans (by gcongr)⟩ }⟩

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {E : TangentBundle (𝓡 3) M → M} {ι : Type*} [Finite ι]
  {τ ρ : ι → ℝ} {Ψ : ι → ℝ × ℂ → M} {H : ι → ℝ × ℂ → ℝ} {B : ι → ℝ × ℝ → ℂ →L[ℝ] ℂ}
  {κ : Type*} [Finite κ]

/-- **Exactly one complex surface near each of finitely many regular curves**, for all structures
that are reached by small changes in thin tubes about the closed orbits. -/
theorem exists_forall_isRigidGraph (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (hJ : IsCompatibleStructure α J) (hE : IsLocalAddition E) (hτ : ∀ i, 0 < τ i)
    (hΨ : ∀ i, IsContactTube α (τ i) (ρ i) (Ψ i) (H i))
    (hΨJ : ∀ i (t : ℝ) (w : ℂ), J (Ψ i (t, 0)) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, 0) (0, w)) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, 0) (0, I * w))
    (hd : Pairwise fun i j => Disjoint (Ψ i '' {p | ‖p.2‖ < ρ i}) (Ψ j '' {p | ‖p.2‖ < ρ j}))
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hB0 : ∀ i t, B i (0, t) = hessian (H i) t)
    (hB' : ∀ i s, IsNondegenerateLoop (τ i) fun t => B i (s, t)) (C : κ → RegularCurve α J)
    (h0 : ∀ k, ¬ IsOrbitCylinder α (C k).curve) {i : ∀ k, (C k).curve.Domain → ι}
    {m : ∀ k, (C k).curve.Domain → ℕ} (hi : ∀ k, ∀ p ∈ (C k).curve.punctures,
      (C k).curve.IsEnd α p ((C k).side p) (range fun t => Ψ (i k p) (t, 0)) (m k p)) :
    ∃ (φ : ∀ k, (C k).curve.Domain → ℝ) (w : ∀ k, (C k).curve.Domain → ℝ → ℂ),
      (∀ k, ∀ p ∈ (C k).curve.punctures, (ContDiff ℝ ∞ (w k p) ∧ Periodic (w k p) 1 ∧
        ∀ t, ‖w k p t‖ = 1) ∧ IsTubeEnd α J (C k).curve (C k).side (C k).frame (Ψ (i k p))
          (m k p * τ (i k p)) (φ k p) (w k p) p ∧ (C k).limit p =
            framedLoop (m k p * τ (i k p)) (φ k p) (w k p) fun t => B (i k p) (0, t)) ∧
      ∃ η₀ > 0, (∀ k, ∀ p ∈ (C k).curve.punctures, ∀ s ∈ Icc (0 : ℝ) 1, HasCylinderBound
          (framedLoop (m k p * τ (i k p)) (φ k p) (w k p) fun t => B (i k p) (s, t)) (4 * η₀)) ∧
      ∃ η > 0, ∀ c : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ),
        ∃ P : List ℝ → (M → ℝ × Space →L[ℝ] ℝ × Space) → Prop, P [] (complexStructure α J) ∧
        (∀ l X, P l X → ∀ k, ∃ f, (C k).IsRigidGraph E X (fun p s =>
          framedLoop (m k p * τ (i k p)) (φ k p) (w k p) fun t => B (i k p) (s, t)) η₀ l r f) ∧
        ∀ l X, IsInvariantStructure X → P l X → ∀ s ∈ Icc (0 : ℝ) 1,
          (∀ i t w, (fderiv ℝ (tubeStructure X (Ψ i)) (t, 0) (0, w) (0, 1, 0)).2.2 =
            B i (s, t) w) →
          ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ X', IsInvariantStructure X' → IsTubeChange Ψ c η δ X X' →
            P (s :: l) X' := by
  choose φ w hw h1 using fun k => exists_forall_isOnlySolution hα hn hJ hE
    (C k).isFramedCurve (h0 k) hτ hΨ hΨJ hd (hi k) hB hB0 hB' (C k).continuous_weight
    (C k).tsupport_subset (C k).isRegularTerm
  have hbound : ∀ᶠ η₀ in 𝓝[>] (0 : ℝ), ∀ k, ∀ p ∈ (C k).curve.punctures, ∀ s ∈ Icc (0 : ℝ) 1,
      HasCylinderBound (framedLoop (m k p * τ (i k p)) (φ k p) (w k p) fun t => B (i k p) (s, t))
        (4 * η₀) := by
    refine eventually_all.2 fun k => (eventually_all_finset _).2 fun p hp => ?_
    obtain ⟨h2, h3, h4, -⟩ := hw k p hp
    obtain ⟨c, hc, h5⟩ := exists_forall_hasCylinderBound
      (B := fun s => framedLoop (m k p * τ (i k p)) (φ k p) (w k p) fun t => B (i k p) (s, t))
      (by
        have h5 : Continuous (deriv (w k p)) := (contDiff_infty_iff_deriv.1 h2).2.continuous
        have h6 : Continuous (w k p) := h2.continuous
        have h7 := (hB (i k p)).continuous
        unfold framedLoop
        fun_prop)
      fun s _ => isNondegeneratePotential_framedLoop (hτ _) (hB' _ s) (hi k p hp).1 _ h2 h3 h4
    filter_upwards [Ioo_mem_nhdsGT (div_pos hc four_pos)] with η₀ hη₀ s hs
    exact (h5 s hs).mono (mul_nonneg (by norm_num) hη₀.1.le) (by linarith [hη₀.2])
  obtain ⟨η₀, hη₀, hη₀'⟩ := (hbound.and self_mem_nhdsWithin).exists
  refine ⟨φ, w, fun k p hp => ⟨⟨(hw k p hp).1, (hw k p hp).2.1, (hw k p hp).2.2.1⟩,
    (hw k p hp).2.2.2⟩, η₀, hη₀', hη₀, ?_⟩
  choose η₁ hη₁ η hη h2 using fun k => h1 k η₀ hη₀'
  obtain ⟨η', hη', hη''⟩ := ((eventually_all.2 fun k => Ioo_mem_nhdsGT (hη k)).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  refine ⟨η', hη'', fun c => ?_⟩
  choose r₀ hr₀ h3 using fun k => h2 k c
  filter_upwards [eventually_all.2 fun k => Ioo_mem_nhdsGT (hr₀ k)] with r hr
  choose P hP0 hP hP' using fun k => h3 k r (hr k)
  refine ⟨fun l X => ∀ k, P k l X, hP0, fun l X h k => ?_, fun l X hX h s hs hXs => ?_⟩
  · obtain ⟨f, hf, hf', hf''⟩ := hP k l X (h k)
    exact ⟨f, hf, hf', hf''.mono (hη₁ k).2⟩
  · filter_upwards [eventually_all.2 fun k => hP' k l X hX (h k) s hs hXs] with δ hδ X' hX' hXX' k
    exact hδ k X' hX' (hXX'.mono le_rfl (hη' k).2.le)

end EmbeddedContact
