/-
Invariant sets of classes are null or conull in the parameters near the full points of a box.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.FullSpan
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.LocalNullConull
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.MotionsKeep

/-!
# The local step at full points

In a box of representations with all velocities, let the orbit directions of the twist flows of
neighbouring handles fill the tangent space at the values of one of them.  Then finitely many
moves by words, read in the coordinates, are motions of the parameters with spanning velocities
that keep a set of classes which the squares of automorphisms keep up to null sets.  So that set
is null or conull near the parameter.

## Main results

* `Goldman.CompactErgodicity.Orbit.exists_nhds_null_or_conull_of_isFullAt`: in the parameters.
-/

open Filter Function MeasureTheory Set LieGroup LieGroup.ChartCalculus
open CharacterVariety (HomConj)
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator

noncomputable section

universe u

namespace Goldman.CompactErgodicity.Orbit

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type u} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] {π : Type} [Group π] {g : ℕ}
  (e : π ≃* SurfaceGroup g) (B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
  {Bc : E →L[ℝ] E →L[ℝ] ℝ} (hBc : ∀ X Y, Bc X Y = B X Y) {c : π × π →₀ ℤ}
  (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
  (hsym : ∀ a b : E, Bc a b = Bc b a) (hpos : ∀ a : E, a ≠ 0 → 0 < Bc a a) (hg : 2 ≤ g)
  (hcyc : ∀ h : π → ℝ, ∑ ab ∈ c.support, (c ab : ℝ) * (h ab.1 + h ab.2 - h (ab.1 * ab.2)) = 0)
  {ν : letI : TopologicalSpace (HomConj π G) := homConjTopology π G
    @Measure (HomConj π G) (borel (HomConj π G))}
  (hν : IsLiouvilleMeasure 𝓘(ℝ, E) B c (centralLocus π G) ν)
  (hval : ∀ e : π ≃* SurfaceGroup g, ∃ r : ℝ, r ≠ 0 ∧
    ∀ f : π → π → ℝ, (∀ a b d, f b d + f a (b * d) = f (a * b) d + f a b) → f 1 1 = 0 →
      ∑ ab ∈ c.support, (c ab : ℝ) * f ab.1 ab.2 =
        r * handleSum (surfaceA g) (surfaceB g) fun a b => f (e.symm a) (e.symm b))
  (hfin : ν univ < ⊤)
  (hsq : letI := homConjTopology π G
    letI : MeasurableSpace (HomConj π G) := borel _
    ∀ β : MulAut π, ν.map (HomConj.comap (β * β)) = ν)
  {N : ℕ} {ι : G →* Matrix (Fin N) (Fin N) ℂ} (hι : Continuous ι) (hinj : Injective ι)
  (hu : ∀ a, ι a ∈ Matrix.unitaryGroup (Fin N) ℂ)
  {Λ : Matrix (Fin N) (Fin N) ℂ → E →L[ℝ] E}
  (hΛ : ∀ k w, chartAd 𝓘(ℝ, E) k (Λ (ι k) w) = Λ (ι k) w) (hΛa : AnalyticOnNhd ℝ Λ univ)
  {U M : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
  [MeasurableSpace (U × M)] [BorelSpace (U × M)] (μ : Measure (U × M)) [μ.IsAddHaarMeasure]
  {α : Type*} {F : (Fin g ⊕ Fin g → Matrix (Fin N) (Fin N) ℂ) → α} {τ : U × M → (π →* G)}
  {χ : (Fin g ⊕ Fin g → Matrix (Fin N) (Fin N) ℂ) → U × M}
  {W : Set (Fin g ⊕ Fin g → Matrix (Fin N) (Fin N) ℂ)} {I : Set U} {J : Set M}
  (hb : IsBox (range fun ψ : π →* G => ι ∘ genValues e ψ) F
    (fun y => ι ∘ genValues e (τ y)) χ W I J)
  (hτ : ∀ y ∈ I ×ˢ J, ∀ γ, ContMDiffAt 𝓘(ℝ, U × M) 𝓘(ℝ, E) ∞ (fun q => τ q γ) y)
  (hfull : ∀ y ∈ I ×ˢ J, ∀ u : π → E,
    (∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (τ y a) (u b)) →
      ∃ v, ∀ γ, u γ = rightLogDeriv 𝓘(ℝ, E) (fun q => τ q γ) y v)
  {z : U × M} (hz : z ∈ I ×ˢ J)
  (hz' : IsFullAt (pairFlow (g := g) (repDeriv (E := E) ι) fun v M => Λ M v)
    (range fun ψ : π →* G => ι ∘ genValues e ψ) (ι ∘ genValues e (τ z)))
  (A : Set (HomConj π G))

include hBc hB hsym hpos hg hcyc hν hval hfin hsq hι hinj hu hΛ hΛa hb hτ hfull hz hz' in
/-- **Full points, in the parameters.**  At a full point of a box an invariant set of classes is
null or conull in the parameters nearby. -/
theorem exists_nhds_null_or_conull_of_isFullAt :
    letI := homConjTopology π G
    letI : MeasurableSpace (HomConj π G) := borel _
    MeasurableSet A → (∀ β : MulAut π, HomConj.comap (β * β) ⁻¹' A =ᵐ[ν] A) →
      ∃ O, IsOpen O ∧ z ∈ O ∧ O ⊆ I ×ˢ J ∧
        (μ (O ∩ (fun y => HomConj.mk (τ y)) ⁻¹' A) = 0 ∨
          μ (O \ (fun y => HomConj.mk (τ y)) ⁻¹' A) = 0) := by
  intro hA hAinv
  obtain ⟨Φ, hΦ, -⟩ := exists_pairMotion hι hinj hu e hΛ hΛa
  set flow := pairFlow (g := g) (repDeriv (E := E) ι) fun v M => Λ M v
  have hφ : ∀ i, AnalyticOnNhd ℝ
      (fun q : ℝ × (Fin g ⊕ Fin g → Matrix (Fin N) (Fin N) ℂ) => flow i q.1 q.2) univ :=
    analyticOnNhd_pairFlow fun v M hM =>
      ((ContinuousLinearMap.apply ℝ E v).analyticAt _).comp (hΛa M hM)
  have h0 : ∀ i x, flow i 0 x = x := pairFlow_zero
  have hinv : ∀ i t x, flow i (-t) (flow i t x) = x :=
    pairFlow_neg_pairFlow (star_repDeriv hι hinj hu)
  have hH : ∀ i t, ∀ x ∈ range (fun ψ : π →* G => ι ∘ genValues e ψ),
      flow i t x ∈ range fun ψ : π →* G => ι ∘ genValues e ψ := by
    rintro i t _ ⟨ψ, rfl⟩
    exact ⟨Φ [(i, t)] ψ, hΦ [(i, t)] ψ⟩
  obtain ⟨n, q, hspan⟩ := exists_finite_spanning hφ h0 hinv hH hb hz hz'
  let w : Fin n → ℝ → List _ := fun k s =>
    ((q k).1.reverse.map fun r => (r.1, -r.2)) ++ ((q k).2, s) :: (q k).1
  let mv : Fin n → ℝ × (U × M) → (Fin g ⊕ Fin g → Matrix (Fin N) (Fin N) ℂ) := fun k p =>
    (w k p.1).foldr (fun r x => flow r.1 r.2 x) (ι ∘ genValues e (τ p.2))
  have hmv0 : ∀ k y, mv k (0, y) = ι ∘ genValues e (τ y) := fun k y => by
    simpa [mv, w, List.foldr_append, h0] using
      move_back_move (φ := flow) hinv (q k).1 (ι ∘ genValues e (τ y))
  have hmva : ∀ k, AnalyticAt ℝ (mv k) (0, z) := fun k => by
    simp only [mv, w, List.foldr_append, List.foldr_cons]
    exact (analyticOnNhd_move_word hφ _ _ (mem_univ _)).comp
      ((hφ (q k).2 _ (mem_univ _)).comp₂ analyticAt_fst
        ((analyticOnNhd_move_word hφ (q k).1 _ (mem_univ _)).comp
          (AnalyticAt.comp (g := fun y => ι ∘ genValues e (τ y)) (hb.analyticOn z hz)
            analyticAt_snd)))
  have hW : ι ∘ genValues e (τ z) ∈ W := (hb.mapsTo hz).2
  have hχ : ∀ k, AnalyticAt ℝ (fun p => χ (mv k p)) (0, z) := fun k =>
    (hb.analyticOn_symm _ (by rw [hmv0]; exact hW)).comp (hmva k)
  refine exists_nhds_null_or_conull_of_parameterMotions μ hτ hb.isOpen_box hA hz
    (F := fun k p => χ (mv k p)) (fun k => (hχ k).contDiffAt) (fun k => ?_) ?_ fun k => ?_
  · filter_upwards [hb.isOpen_box.mem_nhds hz] with y hy
    rw [hmv0]
    exact hb.left_inv y hy
  · rw [← hspan]
    refine congrArg _ (congrArg range (funext fun k => ?_))
    have hd : DifferentiableAt ℝ (fun s => mv k (s, z)) 0 :=
      (hmva k).differentiableAt.comp (f := fun s => (s, z)) (0 : ℝ)
        (differentiableAt_id.prodMk (differentiableAt_const z))
    rw [← deriv_eq_fderiv_prod (hχ k).differentiableAt]
    show deriv (χ ∘ fun s => mv k (s, z)) 0 = _
    rw [fderiv_comp_deriv (0 : ℝ) (by rw [hmv0]; exact (hb.analyticOn_symm _ hW).differentiableAt)
      hd, hmv0]
  have hin : ∀ᶠ p in 𝓝 ((0 : ℝ), z), mv k p ∈ W ∧ p.2 ∈ I ×ˢ J :=
    ((hmva k).continuousAt.eventually (hb.isOpen_source.mem_nhds (by rw [hmv0]; exact hW))).and
      (continuousAt_snd.eventually (hb.isOpen_box.mem_nhds hz))
  obtain ⟨pt, ht, px, hx, hall⟩ := eventually_prod_iff.1 (nhds_prod_eq (X := ℝ) (Y := U × M) ▸ hin)
  refine ⟨{y | px y}, hx, ?_⟩
  filter_upwards [ht] with s hs
  refine measure_mono_null (fun y hy => ?_)
    (forall_pairMotion_mem_iff_ae e B hBc hB hsym hpos hg hcyc hν hval hfin hsq hι hinj hu A hΛ
      hΛa hΦ μ hb.isOpen_box hτ hfull hA hAinv (w k s)).2
  obtain ⟨hyx, hne⟩ := hy
  obtain ⟨hmW, hyV⟩ := hall hs hyx
  have hval' : ι ∘ genValues e (Φ (w k s) (τ y)) = mv k (s, y) := hΦ _ _
  have hτχ : τ (χ (mv k (s, y))) = Φ (w k s) (τ y) := genValues_injective e (hinj.comp_left
    (((hb.right_inv _ ⟨⟨_, hval'⟩, hmW⟩).2).trans hval'.symm))
  exact ⟨hyV, by rwa [hτχ] at hne⟩

end Goldman.CompactErgodicity.Orbit
