/-
Nearly symmetric paths for nearby complex structures on the surface.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Deformation
import Canon.Lemmas.FloerAnalysis.CONT.Pullback
import Canon.Lemmas.FloerAnalysis.EN.Taming
import Canon.Lemmas.FloerAnalysis.Stab.ScaledPath
import Canon.Lemmas.Geometry.Manifold.JetBundle.Pi
import Canon.Lemmas.HeegaardFloer.NearlySymmetricTransport

/-!
# Nearly symmetric paths for a family of complex structures

Let Riemann surfaces `S'_a` be the surface `S` with complex structures near the one of `S`, with
the same area form, and let diffeomorphisms `Φ_a : Sym^d(S) → Sym^d(S'_a)` be the identity off a
closed set inside `V`.  A path `J₀` of nearly symmetric structures on `Sym^d(S)` then gives
nearly symmetric paths `J_a` on `Sym^d(S'_a)`, for the same `V` and area form, whose pullbacks by
`Φ_a` tend to `J₀` with all derivatives.  This is the approximation on page 50 of Ozsváth and
Szabó, Holomorphic disks.

## Main results

* `FloerAnalysis.eventually_tames`: taming off `V` is an open condition on the parameter.
* `FloerAnalysis.exists_deformed_path`, `FloerAnalysis.exists_nearlySymmetric_family`: the paths
  `J_a`.
* `FloerAnalysis.tendsto_pullbackPath`: pullback of nearly symmetric paths is continuous.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open HeegaardFloer HeegaardFloer.PathCoefficients HeegaardFloer.ModuliTransport
  HeegaardFloer.NearlySymmetricTransport Set Filter Function

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-! ### Taming is open -/

/-- If a family of structures depending continuously on a parameter tames the form of `g` off the
open set `V` around the diagonal at one parameter, it does so at all nearby parameters. -/
theorem eventually_tames [CompactSpace S]
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : S => TangentSpace 𝓘(ℝ, ℂ) x)
    {V : Set (SymmetricProductSpace S d)} (hV : IsOpen V)
    (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V)
    {Λ : Type*} [TopologicalSpace Λ]
    {J : Λ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hJc : Continuous fun a : Λ × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) =>
      (⟨a.2.1, J a.1 a.2.1 a.2.2⟩ :
        TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)))
    {l₀ : Λ}
    (htame : ∀ p : Fin d → S, SymmetricProductSpace.mk p ∉ V → ∀ v w : Fin d → ℂ, v ≠ 0 →
      mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
          SymmetricProductSpace.mk p w =
        J l₀ (SymmetricProductSpace.mk p)
          (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
              SymmetricProductSpace.mk p v) →
      0 < ∑ k, g.inner (p k) (Complex.I * v k) (w k)) :
    ∀ᶠ l in 𝓝 l₀, ∀ p : Fin d → S, SymmetricProductSpace.mk p ∉ V → ∀ v w : Fin d → ℂ, v ≠ 0 →
      mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
          SymmetricProductSpace.mk p w =
        J l (SymmetricProductSpace.mk p)
          (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
              SymmetricProductSpace.mk p v) →
      0 < ∑ k, g.inner (p k) (Complex.I * v k) (w k) := by
  have hK : IsCompact ((SymmetricProductSpace.mk : (Fin d → S) → _) ⁻¹' V)ᶜ :=
    (hV.preimage SymmetricProductSpace.mk.continuous).isClosed_compl.isCompact
  refine hK.eventually_forall_of_forall_eventually fun p₀ hp₀ => ?_
  have hinj : Injective p₀ := not_not.1 fun h => hp₀ (hdiag ⟨p₀, h, rfl⟩)
  obtain ⟨C, hC, hev⟩ := exists_eventually_sum_sq_le_taming g hJc (l₀ := l₀) hinj (htame p₀ hp₀)
  filter_upwards [hev] with a ha v w hv hw
  refine pos_of_mul_pos_right (lt_of_lt_of_le ?_ (ha v w hw)) hC.le
  rw [Finset.sum_add_distrib]
  refine add_pos_of_pos_of_nonneg (sum_inner_self_pos g a.2 hv) ?_
  by_cases hw0 : w = 0
  · subst hw0
    exact (Finset.sum_eq_zero fun k _ => map_zero (g.inner (a.2 k) (0 : ℂ))).ge
  · exact (sum_inner_self_pos g a.2 hw0).le

/-- A nearly symmetric structure plus `i` is invertible. -/
theorem isUnit_add_complexStructure {V : Set (SymmetricProductSpace S d)}
    (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V)
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : S => TangentSpace 𝓘(ℝ, ℂ) x}
    (hg : ∀ (x : S) (v w : ℂ), g.inner x (Complex.I * v) (Complex.I * w) = g.inner x v w)
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (x : SymmetricProductSpace S d) :
    IsUnit (endAt J s x + endAt (complexStructurePath (SymmetricProductSpace S d)) s x) := by
  by_cases hx : x ∈ V
  · have hxJ : endAt J s x = Scaling.mulI (Fin d → ℂ) :=
      ContinuousLinearMap.ext (hJ.2.1 s hs x hx)
    rw [hxJ]
    refine Scaling.isUnit_of_injective ((injective_iff_map_eq_zero _).2 fun v hv => ?_)
    have h2 : (2 * Complex.I) • v = 0 := by rw [mul_smul, two_smul]; exact hv
    exact (smul_eq_zero.1 h2).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  · obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
    obtain ⟨B, -, -, hp, hB, -⟩ := Scaling.exists_form hdiag hg hJ hs hx
    exact Scaling.isUnit_add_mulI_of_pos B hp hB.2

/-! ### The derivative of a map of the products -/

omit [Nonempty S] in
/-- A map of surfaces gives a map of the products whose derivative acts on each component. -/
theorem mfderiv_comp_tuple_apply {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S']
    [RiemannSurface S'] {h : S → S'} (hh : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ h) (p : Fin d → S)
    (v : Fin d → ℂ) (k : Fin d) :
    (show Fin d → ℂ from
      mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ))
          (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) (fun p : Fin d → S => fun k => h (p k)) p
          v) k =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h (p k) (v k) := by
  set H := fun p : Fin d → S => fun k => h (p k) with hH
  have hproj : MDifferentiableAt (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ)
      (fun f : Fin d → S => f k) p :=
    ((Manifold.contMDiff_pi_apply (n := ∞) (fun _ : Fin d => 𝓘(ℝ, ℂ))
      (M := fun _ : Fin d => S) k) p).mdifferentiableAt (by simp)
  have hproj' : MDifferentiableAt
      (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) (fun f : Fin d → S' => f k) (H p) :=
    ((Manifold.contMDiff_pi_apply (n := ∞) (fun _ : Fin d => 𝓘(ℝ, ℂ))
      (M := fun _ : Fin d => S') k) (H p)).mdifferentiableAt (by simp)
  have hHd : MDifferentiableAt (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ))
      (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) H p := by
    refine ContMDiffAt.mdifferentiableAt (n := ∞) ?_ (by simp)
    refine (contMDiffAt_iff_target (I' :=
        (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)))).2 ⟨(continuous_pi fun k =>
      hh.continuous.comp (continuous_apply k)).continuousAt, ?_⟩
    refine contMDiffAt_pi_space.2 fun k => ?_
    exact (contMDiffAt_extChartAt (I := 𝓘(ℝ, ℂ)) (x := h (p k))).comp p
      ((hh (p k)).comp p (Manifold.contMDiff_pi_apply (n := ∞) (fun _ : Fin d => 𝓘(ℝ, ℂ))
        (M := fun _ : Fin d => S) k p))
  have h1 := ContinuousLinearMap.ext_iff.1 (mfderiv_comp p hproj' hHd) v
  have h2 := ContinuousLinearMap.ext_iff.1
    (mfderiv_comp p ((hh (p k)).mdifferentiableAt (by simp)) hproj) v
  refine (mfderiv_tuple_apply k (H p) _).symm.trans (h1.symm.trans (h2.trans ?_))
  exact congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h (p k)) (mfderiv_tuple_apply k p v)

/-! ### Transport to another complex structure -/

variable {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']

/-- The path on `Sym^d(S)` that a diffeomorphism `Φ` carries to `J'`. -/
def pullbackPath
    (Φ : SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
      SymmetricProductSpace S' d)
    (J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)) :
    EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) :=
  transport Φ.symm J'

/-- A diffeomorphism carries the pullback of a path to that path. -/
theorem intertwines_pullbackPath
    (Φ : SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
      SymmetricProductSpace S' d)
    (J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)) :
    Intertwines Φ (pullbackPath Φ J') J' :=
  (intertwines_transport Φ.symm J').symm

/-- Only one path is carried to a given one. -/
theorem eq_pullbackPath
    {Φ : SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
      SymmetricProductSpace S' d}
    {K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)}
    (h : Intertwines Φ K J') : K = pullbackPath Φ J' := by
  funext s x
  refine ContinuousLinearMap.ext fun v => mfderiv_injective Φ x ?_
  rw [h s x v, intertwines_pullbackPath Φ J' s x v]

/-- A path on `Sym^d(S)` that is the pullback of `i` on `V` and tames the form of `g` off `V` is
carried to a nearly symmetric path for the image of `V` and the same area form, by a
diffeomorphism that is the identity off a closed set `W ⊆ V`. -/
theorem isNearlySymmetricPathFor_of_intertwines {h : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S'}
    {Φ : SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
      SymmetricProductSpace S' d}
    {V W : Set (SymmetricProductSpace S d)} (hW : IsClosed W) (hWV : W ⊆ V)
    (hΦ : ∀ p : Fin d → S, SymmetricProductSpace.mk p ∉ W →
      Φ (SymmetricProductSpace.mk p) = SymmetricProductSpace.mk fun k => h (p k))
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : S => TangentSpace 𝓘(ℝ, ℂ) x}
    {g' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : S' => TangentSpace 𝓘(ℝ, ℂ) x}
    (hgg' : ∀ (x : S) (v w : ℂ),
      g'.inner (h x) (Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h x v))
          (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h x w) =
        g.inner x (Complex.I * v) w)
    {K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)}
    (hint : Intertwines Φ K J') (hK : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) K)
    (hKV : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ V, ∀ v : Fin d → ℂ,
      K s x v = pullbackPath Φ (complexStructurePath (SymmetricProductSpace S' d)) s x v)
    (htame : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : Fin d → S, SymmetricProductSpace.mk p ∉ V →
      ∀ v w : Fin d → ℂ, v ≠ 0 →
      mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
          SymmetricProductSpace.mk p w =
        K s (SymmetricProductSpace.mk p)
          (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
              SymmetricProductSpace.mk p v) →
      0 < ∑ k, g.inner (p k) (Complex.I * v k) (w k)) :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk (Φ '' V) g' J' := by
  refine ⟨isAlmostComplexPath_of_intertwines hint hK, ?_, ?_⟩
  · rintro s hs _ ⟨x, hx, rfl⟩ v'
    obtain ⟨v, rfl⟩ := mfderiv_surjective Φ x v'
    rw [← hint s x v, hKV s hs x hx v, intertwines_pullbackPath Φ _ s x v]
    rfl
  intro s hs p' hp' v' w' hv' hw'
  set p : Fin d → S := fun k => h.symm (p' k) with hp_def
  have hp'eq : p' = fun k => h (p k) := funext fun k => (h.apply_symm_apply (p' k)).symm
  have hpV : SymmetricProductSpace.mk p ∉ V := by
    intro hpV
    by_cases hpW : SymmetricProductSpace.mk p ∈ W
    · obtain ⟨x, hx⟩ := Φ.surjective (SymmetricProductSpace.mk p')
      obtain ⟨p₁, rfl⟩ := SymmetricProductSpace.mk_surjective x
      by_cases hp₁ : SymmetricProductSpace.mk p₁ ∈ W
      · exact hp' ⟨_, hWV hp₁, hx⟩
      · change Φ (SymmetricProductSpace.mk p₁) = SymmetricProductSpace.mk p' at hx
        rw [hΦ p₁ hp₁, hp'eq] at hx
        obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 hx
        refine hp₁ ?_
        rwa [(SymmetricProductSpace.mk_eq_mk_iff p₁ p).2
          ⟨σ, funext fun k => h.injective (congrFun hσ k)⟩]
    · exact hp' ⟨_, hpV, by rw [hΦ p hpW, ← hp'eq]⟩
  have hpW : SymmetricProductSpace.mk p ∉ W := fun hW' => hpV (hWV hW')
  set H := fun p : Fin d → S => fun k => h (p k) with hH
  have hev : (Φ ∘ (SymmetricProductSpace.mk : (Fin d → S) → _)) =ᶠ[𝓝 p]
      ((SymmetricProductSpace.mk : (Fin d → S') → _) ∘ H) := by
    filter_upwards [(hW.isOpen_compl.preimage SymmetricProductSpace.mk.continuous).mem_nhds hpW]
      with q hq using hΦ q hq
  have hHd : MDifferentiableAt (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ))
      (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) H p := by
    refine ContMDiffAt.mdifferentiableAt (n := ∞) ?_ (by simp)
    refine (contMDiffAt_iff_target (I' :=
        (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)))).2 ⟨(continuous_pi fun k =>
      h.continuous.comp (continuous_apply k)).continuousAt, ?_⟩
    refine contMDiffAt_pi_space.2 fun k => ?_
    exact (contMDiffAt_extChartAt (I := 𝓘(ℝ, ℂ)) (x := h (p k))).comp p
      ((h.contMDiff (p k)).comp p (Manifold.contMDiff_pi_apply (n := ∞)
        (fun _ : Fin d => 𝓘(ℝ, ℂ)) (M := fun _ : Fin d => S) k p))
  have hmk : MDifferentiableAt (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
      (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) p :=
    (contMDiff_mk_real p).mdifferentiableAt one_ne_zero
  have hmk' : MDifferentiableAt (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
      (SymmetricProductSpace.mk : (Fin d → S') → SymmetricProductSpace S' d) (H p) :=
    (contMDiff_mk_real (H p)).mdifferentiableAt one_ne_zero
  have hchain : ∀ v : Fin d → ℂ,
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ (SymmetricProductSpace.mk p)
          (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
              SymmetricProductSpace.mk p v) =
        mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
            SymmetricProductSpace.mk (H p)
          (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ))
              (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) H p v) := fun v => by
    have h1 := ContinuousLinearMap.ext_iff.1
      (mfderiv_comp p ((Φ.mdifferentiable (by simp)) _) hmk) v
    have h2 := ContinuousLinearMap.ext_iff.1 (mfderiv_comp p hmk' hHd) v
    exact h1.symm.trans ((ContinuousLinearMap.ext_iff.1 hev.mfderiv_eq v).trans h2)
  have hbij : ∀ u : Fin d → ℂ, ∃ v : Fin d → ℂ,
      (show Fin d → ℂ from mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ))
          (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) H p v) = u := fun u => by
    choose v hv using fun k => ModuliTransport.mfderiv_surjective h (p k) (u k)
    exact ⟨fun k => v k, funext fun k =>
      (mfderiv_comp_tuple_apply h.contMDiff p (fun k => v k) k).trans (hv k)⟩
  obtain ⟨v, rfl⟩ := hbij v'
  obtain ⟨w, rfl⟩ := hbij w'
  have hv : v ≠ 0 := by
    rintro rfl
    exact hv' (map_zero _)
  have key : ∀ (a b : SymmetricProductSpace S' d) (_ : a = b) (u : Fin d → ℂ),
      J' s a u = J' s b u := by
    rintro a b rfl u
    rfl
  have hKw : mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
      SymmetricProductSpace.mk p w =
      K s (SymmetricProductSpace.mk p)
        (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
            SymmetricProductSpace.mk p v) := by
    refine mfderiv_injective Φ (SymmetricProductSpace.mk p) ?_
    rw [hint s (SymmetricProductSpace.mk p), hchain w, hchain v]
    rw [hp'eq] at hw'
    exact hw'.trans (key _ _ (hΦ p hpW).symm _)
  refine lt_of_lt_of_eq (htame s hs p hpV v w hv hKw) (Finset.sum_congr rfl fun k _ => ?_)
  rw [hp'eq, mfderiv_comp_tuple_apply h.contMDiff p v k,
    mfderiv_comp_tuple_apply h.contMDiff p w k]
  exact (hgg' (p k) (v k) (w k)).symm

/-- Pullback of paths of almost complex structures is continuous. -/
theorem tendsto_pullbackPath
    (Φ : SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
      SymmetricProductSpace S' d)
    {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)}
    (hJ' : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J') :
    Tendsto (pullbackPath Φ)
      (𝓝[{A | IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) A}] J') (𝓝 (pullbackPath Φ J')) :=
  tendsto_of_intertwines (J' := id) (eventually_mem_nhdsWithin.mono fun _ h => h) hJ'
    (Eventually.of_forall fun A => intertwines_pullbackPath Φ A)
    (intertwines_pullbackPath Φ J') nhdsWithin_le_nhds

/-! ### The family -/

/-- A smooth family of paths whose member at `a₀` tames the form of `g` off `V` does so near
`a₀`. -/
theorem eventually_tames_path [CompactSpace S] {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {U' : Set P} (hU' : IsOpen U') {a₀ : P} (ha₀ : a₀ ∈ U')
    {V : Set (SymmetricProductSpace S d)} (hV : IsOpen V)
    (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V)
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : S => TangentSpace 𝓘(ℝ, ℂ) x)
    {K : P → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hK : ∀ x₀ : SymmetricProductSpace S d, ContDiffOn ℝ ∞
      (fun b : P × (ℝ × (Fin d → ℂ)) => coefficients (K b.1) x₀ b.2)
      (U' ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)))
    (htame : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : Fin d → S, SymmetricProductSpace.mk p ∉ V →
      ∀ v w : Fin d → ℂ, v ≠ 0 →
      mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
          SymmetricProductSpace.mk p w =
        K a₀ s (SymmetricProductSpace.mk p)
          (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
              SymmetricProductSpace.mk p v) →
      0 < ∑ k, g.inner (p k) (Complex.I * v k) (w k)) :
    ∀ᶠ a in 𝓝 a₀, ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : Fin d → S, SymmetricProductSpace.mk p ∉ V →
      ∀ v w : Fin d → ℂ, v ≠ 0 →
      mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
          SymmetricProductSpace.mk p w =
        K a s (SymmetricProductSpace.mk p)
          (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
              SymmetricProductSpace.mk p v) →
      0 < ∑ k, g.inner (p k) (Complex.I * v k) (w k) := by
  have hKc : Continuous fun b : (U' × Icc (0 : ℝ) 1) ×
      TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) =>
      (⟨b.2.1, K (b.1.1 : P) (b.1.2 : ℝ) b.2.1 b.2.2⟩ :
        TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) :=
    (contMDiffOn_of_coefficients hK).continuousOn.comp_continuous
      (((continuous_subtype_val.comp continuous_fst.fst).prodMk
        ((continuous_subtype_val.comp continuous_fst.snd).prodMk continuous_snd)))
      fun b => ⟨b.1.1.2, b.1.2.2, mem_univ _⟩
  have h : ∀ᶠ a : U' in 𝓝 ⟨a₀, ha₀⟩, ∀ s ∈ (univ : Set (Icc (0 : ℝ) 1)),
      ∀ p : Fin d → S, SymmetricProductSpace.mk p ∉ V → ∀ v w : Fin d → ℂ, v ≠ 0 →
      mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
          SymmetricProductSpace.mk p w =
        K a s (SymmetricProductSpace.mk p)
          (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
              SymmetricProductSpace.mk p v) →
      0 < ∑ k, g.inner (p k) (Complex.I * v k) (w k) :=
    isCompact_univ.eventually_forall_of_forall_eventually fun s _ =>
      eventually_tames g hV hdiag (J := fun l : U' × Icc (0 : ℝ) 1 => K l.1 l.2) hKc
        (l₀ := (⟨a₀, ha₀⟩, s)) (htame s s.2)
  rw [nhds_subtype_eq_comap, eventually_comap] at h
  filter_upwards [h, hU'.mem_nhds ha₀] with a ha haU
  exact fun s hs => ha ⟨a, haU⟩ rfl ⟨s, hs⟩ (mem_univ _)


/-- A nearly symmetric path deforms along a smooth deformation of the complex structure: there
are smooth paths near it that are the deformed structure on `V`, tame the form of `g` off `V` and
tend to it. -/
theorem exists_deformed_path [CompactSpace S] {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {U : Set P} (hU : IsOpen U) {a₀ : P} (ha₀ : a₀ ∈ U)
    {V : Set (SymmetricProductSpace S d)} (hV : IsOpen V)
    (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V)
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : S => TangentSpace 𝓘(ℝ, ℂ) x}
    (hg : ∀ (x : S) (v w : ℂ), g.inner x (Complex.I * v) (Complex.I * w) = g.inner x v w)
    {I : P → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hI : ∀ x₀ : SymmetricProductSpace S d, ContDiffOn ℝ ∞
      (fun b : P × (ℝ × (Fin d → ℂ)) => coefficients (I b.1) x₀ b.2)
      (U ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)))
    (hIsq : ∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : SymmetricProductSpace S d)
      (v : TangentSpace 𝓘(ℝ, Fin d → ℂ) x), I a s x (I a s x v) = -v)
    (h₀ : I a₀ = complexStructurePath (SymmetricProductSpace S d))
    {J₀ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hJ₀ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₀) :
    ∃ K : P → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d),
      (∀ᶠ a in 𝓝 a₀, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (K a) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ V, ∀ v : Fin d → ℂ, K a s x v = I a s x v) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : Fin d → S, SymmetricProductSpace.mk p ∉ V →
          ∀ v w : Fin d → ℂ, v ≠ 0 →
          mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
              SymmetricProductSpace.mk p w =
            K a s (SymmetricProductSpace.mk p)
              (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
                  SymmetricProductSpace.mk p v) →
          0 < ∑ k, g.inner (p k) (Complex.I * v k) (w k)) ∧
      Tendsto K (𝓝 a₀) (𝓝 J₀) := by
  have : CompactSpace (SymmetricProductSpace S d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have hI₀ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ)
      (complexStructurePath (SymmetricProductSpace S d)) :=
    ComplexStructurePath.isAlmostComplexPath_smul_I
  generalize hI₀def : (complexStructurePath (SymmetricProductSpace S d) : EndomorphismPath
      𝓘(ℝ, Fin d → ℂ) _) = I₀ at h₀ hI₀
  have hJI : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, IsUnit (endAt J₀ s x + endAt I₀ s x) := fun s hs x =>
    hI₀def ▸ isUnit_add_complexStructure hdiag hg hJ₀ hs x
  have hJV : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ V, endAt J₀ s x = endAt I₀ s x := fun s hs x hx =>
    hI₀def ▸ ContinuousLinearMap.ext (hJ₀.2.1 s hs x hx)
  have hunit : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, IsUnit (deformDenominator J₀ I₀ I a₀ s x) := by
    intro s hs x
    rw [deformDenominator, h₀, sub_add_add_cancel]
    exact hJI s hs x
  obtain ⟨U', hU'sub, hU'o, ha₀'⟩ := mem_nhds_iff.1 (inter_mem (hU.mem_nhds ha₀)
    (eventually_isUnit_deformDenominator hU ha₀ (contDiffOn_coefficients hJ₀.1.2)
      (contDiffOn_coefficients hI₀.2) hI hunit))
  have hU' : U' ⊆ U := fun a ha => (hU'sub ha).1
  have hden : ∀ a ∈ U', ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, IsUnit (deformDenominator J₀ I₀ I a s x) :=
    fun a ha => (hU'sub ha).2
  have hKa₀ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, endAt (deformPath J₀ I₀ I a₀) s x = endAt J₀ s x := by
    intro s hs x
    show deformStructure (endAt J₀ s x) (endAt I₀ s x) (endAt (I a₀) s x) = _
    rw [h₀]
    exact deformStructure_self (ContinuousLinearMap.ext (hJ₀.1.1 s hs x))
      (ContinuousLinearMap.ext (hI₀.1 s hs x)) (hJI s hs x)
  refine ⟨deformPath J₀ I₀ I, ?_, tendsto_deformPath hU'o hU' ha₀' hJ₀.1 hI₀ hI hden
    fun s _ x => congrFun (congrFun h₀ s) x⟩
  filter_upwards [eventually_tames_path hU'o ha₀' hV hdiag g
      (contDiffOn_coefficients_deformPath hU' (contDiffOn_coefficients hJ₀.1.2)
        (contDiffOn_coefficients hI₀.2) hI hden)
      fun s hs p hp v w hv hw => hJ₀.2.2 s hs p hp v w hv
        (hw.trans (ContinuousLinearMap.ext_iff.1 (hKa₀ s hs (SymmetricProductSpace.mk p)) _)),
    hU'o.mem_nhds ha₀'] with a hta ha
  exact ⟨isAlmostComplexPath_deformPath hU' hJ₀.1 hI₀ hI (fun a _ => hIsq a) hden ha,
    fun s hs x hx v => ContinuousLinearMap.ext_iff.1
      (deformStructure_of_eq (hJV s hs x hx) (hden a ha s hs x)) v, hta⟩

/-- **Nearly symmetric paths for nearby complex structures.**  For complex structures on the
surface with the same area form, given with diffeomorphisms of the symmetric products that are
the identity off a closed set inside `V` and vary smoothly, a nearly symmetric path for the
structure at `a₀` is the limit of pullbacks of nearly symmetric paths for the nearby ones. -/
theorem exists_nearlySymmetric_family [CompactSpace S] {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {U : Set P} (hU : IsOpen U) {a₀ : P} (ha₀ : a₀ ∈ U) {T : P → Type*}
    [∀ a, TopologicalSpace (T a)] [∀ a, ChartedSpace ℂ (T a)] [∀ a, RiemannSurface (T a)]
    [∀ a, Nonempty (T a)] (h : ∀ a, S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T a)
    (Φ : ∀ a, SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
      SymmetricProductSpace (T a) d)
    {V W : Set (SymmetricProductSpace S d)} (hV : IsOpen V)
    (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V)
    (hW : IsClosed W) (hWV : W ⊆ V)
    (hΦ : ∀ a ∈ U, ∀ p : Fin d → S, SymmetricProductSpace.mk p ∉ W →
      Φ a (SymmetricProductSpace.mk p) = SymmetricProductSpace.mk fun k => h a (p k))
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : S => TangentSpace 𝓘(ℝ, ℂ) x}
    (hg : ∀ (x : S) (v w : ℂ), g.inner x (Complex.I * v) (Complex.I * w) = g.inner x v w)
    {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun x : T a => TangentSpace 𝓘(ℝ, ℂ) x}
    (hgg' : ∀ a ∈ U, ∀ (x : S) (v w : ℂ),
      (g' a).inner (h a x) (Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h a) x v))
          (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h a) x w) =
        g.inner x (Complex.I * v) w)
    (hsmooth : ∀ x₀ : SymmetricProductSpace S d, ContDiffOn ℝ ∞
      (fun b : P × (ℝ × (Fin d → ℂ)) => coefficients
        (pullbackPath (Φ b.1) (complexStructurePath (SymmetricProductSpace (T b.1) d))) x₀ b.2)
      (U ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)))
    (h₀ : pullbackPath (Φ a₀) (complexStructurePath (SymmetricProductSpace (T a₀) d)) =
      complexStructurePath (SymmetricProductSpace S d))
    {J₀ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hJ₀ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₀) :
    ∃ J : ∀ a, EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace (T a) d),
      (∀ᶠ a in 𝓝 a₀,
        IsNearlySymmetricPathFor SymmetricProductSpace.mk (Φ a '' V) (g' a) (J a)) ∧
      Tendsto (fun a => pullbackPath (Φ a) (J a)) (𝓝 a₀) (𝓝 J₀) := by
  obtain ⟨K, hK, hlim⟩ := exists_deformed_path hU ha₀ hV hdiag hg
    (I := fun a => pullbackPath (Φ a) (complexStructurePath (SymmetricProductSpace (T a) d)))
    hsmooth (fun a s hs x v => mfderiv_injective (Φ a) x (by
      rw [intertwines_pullbackPath, intertwines_pullbackPath, map_neg]
      exact ComplexStructurePath.isAlmostComplexPath_smul_I.1 s hs _ _)) h₀ hJ₀
  refine ⟨fun a => transport (Φ a) (K a), ?_,
    hlim.congr fun a => eq_pullbackPath (intertwines_transport (Φ a) (K a))⟩
  filter_upwards [hK, hU.mem_nhds ha₀] with a ha haU
  exact isNearlySymmetricPathFor_of_intertwines hW hWV (hΦ a haU) (hgg' a haU)
    (intertwines_transport (Φ a) (K a)) ha.1 ha.2.1 ha.2.2

end FloerAnalysis
