/-
An invariant set is null or conull near representations all but one of whose handles are good.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.FullFibres
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.FullLocal
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.FullSpanPair
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.SingularAbsorb
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.SwapReach

/-!
# The local step on crosses

Let all handles of a representation fix only central vectors, all but one be good and go to good
ones when exchanged, and let its fibre have a full point.  This persists in a box around it.  Off
a null set that does not disconnect the box the exchanges make every handle good along the orbit,
so the points there are full, and an invariant set of classes is null or conull near each of
them; so it is near the class of the representation.

## Main results

* `Goldman.CompactErgodicity.Orbit.isOpen_setOf_regular_isFullAt_fibre`: full fibres over regular
  values persist.
* `Goldman.CompactErgodicity.Orbit.exists_isOpen_null_or_conull_of_cross`: the local step.
-/

open Filter Function MeasureTheory Metric Module Set LieGroup LieGroup.ChartCalculus
open CharacterVariety (HomConj)
open scoped Manifold ContDiff Topology commutatorElement Matrix.Norms.L2Operator

noncomputable section

universe u

namespace Goldman.CompactErgodicity.Orbit

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type u} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]

omit [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] [ConnectedSpace G] in
/-- A conjugate of a regular element is regular. -/
theorem structureForm_eq_zero_of_conj {a b : G}
    (h : ∀ x y, chartAd 𝓘(ℝ, E) (a * b * a⁻¹) x = x → chartAd 𝓘(ℝ, E) (a * b * a⁻¹) y = y →
      structureForm 𝓘(ℝ, E) G x y = 0)
    {x y : E} (hx : chartAd 𝓘(ℝ, E) b x = x) (hy : chartAd 𝓘(ℝ, E) b y = y) :
    structureForm 𝓘(ℝ, E) G x y = 0 := by
  have hfix : ∀ {v}, chartAd 𝓘(ℝ, E) b v = v →
      chartAd 𝓘(ℝ, E) (a * b * a⁻¹) (chartAd 𝓘(ℝ, E) a v) = chartAd 𝓘(ℝ, E) a v := fun {v} hv => by
    simp only [← ContinuousLinearMap.comp_apply, ← chartAd_mul, inv_mul_cancel_right]
    rw [chartAd_mul, ContinuousLinearMap.comp_apply, hv]
  have h' := h _ _ (hfix hx) (hfix hy)
  rw [← chartAd_structureForm] at h'
  have h'' := congrArg (chartAd 𝓘(ℝ, E) a⁻¹) h'
  rwa [map_zero, ← ContinuousLinearMap.comp_apply, ← chartAd_mul, inv_mul_cancel, chartAd_one,
    ContinuousLinearMap.id_apply] at h''

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G]
  [LieGroup 𝓘(ℝ, E) ∞ G] in
/-- A connected group without dimension has only one homomorphism from any group. -/
theorem hom_eq_of_subsingleton [Subsingleton E] {π : Type*} [Group π] (φ ψ : π →* G) : φ = ψ := by
  have : DiscreteTopology G := ChartedSpace.discreteTopology E G
  exact MonoidHom.ext fun γ => (isTotallyDisconnected_of_totallyDisconnectedSpace univ) univ
    subset_rfl isPreconnected_univ (mem_univ (φ γ)) (mem_univ (ψ γ))

variable {π : Type} [Group π] {g : ℕ} (e : π ≃* SurfaceGroup g)
  (B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
  {Bc : E →L[ℝ] E →L[ℝ] ℝ} (hBc : ∀ X Y, Bc X Y = B X Y) {z : π × π →₀ ℤ}
  (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
  (hsym : ∀ a b : E, Bc a b = Bc b a) (hpos : ∀ a : E, a ≠ 0 → 0 < Bc a a) (hg : 2 ≤ g)
  (hcyc : ∀ h : π → ℝ, ∑ ab ∈ z.support, (z ab : ℝ) * (h ab.1 + h ab.2 - h (ab.1 * ab.2)) = 0)
  {ν : letI : TopologicalSpace (HomConj π G) := homConjTopology π G
    @Measure (HomConj π G) (borel (HomConj π G))}
  (hν : IsLiouvilleMeasure 𝓘(ℝ, E) B z (centralLocus π G) ν)
  (hval : ∀ e : π ≃* SurfaceGroup g, ∃ r : ℝ, r ≠ 0 ∧
    ∀ f : π → π → ℝ, (∀ a b d, f b d + f a (b * d) = f (a * b) d + f a b) → f 1 1 = 0 →
      ∑ ab ∈ z.support, (z ab : ℝ) * f ab.1 ab.2 =
        r * Goldman.handleSum (surfaceA g) (surfaceB g) fun a b => f (e.symm a) (e.symm b))
  (hfin : ν univ < ⊤)
  (hsq : letI := homConjTopology π G
    letI : MeasurableSpace (HomConj π G) := borel _
    ∀ β : MulAut π, ν.map (HomConj.comap (β * β)) = ν)
  {N : ℕ} {ι : G →* Matrix (Fin N) (Fin N) ℂ} (hι : Continuous ι) (hinj : Injective ι)
  (hu : ∀ a, ι a ∈ Matrix.unitaryGroup (Fin N) ℂ)
  {Λ : Matrix (Fin N) (Fin N) ℂ → E →L[ℝ] E} (hΛa : AnalyticOnNhd ℝ Λ univ)
  (hΛ : ∀ k w, chartAd 𝓘(ℝ, E) k (Λ (ι k) w) = Λ (ι k) w)
  (hΛreg : ∀ k : G, (∀ x y, chartAd 𝓘(ℝ, E) k x = x → chartAd 𝓘(ℝ, E) k y = y →
      structureForm 𝓘(ℝ, E) G x y = 0) →
    (∀ x, chartAd 𝓘(ℝ, E) k x = x → ∃ w, Λ (ι k) w = x) ∧
      ∃ w, ι k = NormedSpace.exp (repDeriv ι (Λ (ι k) w)))
  (hΛzero : ∀ k : G, ¬(∀ x y, chartAd 𝓘(ℝ, E) k x = x → chartAd 𝓘(ℝ, E) k y = y →
      structureForm 𝓘(ℝ, E) G x y = 0) → Λ (ι k) = 0)
  {P : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P] {j : P →* G}
  [DiscreteTopology j.ker] {c : G → G → P} (hc : Continuous fun x : G × G => c x.1 x.2)
  (hcomm : ∀ a b, j (c a b) = ⁅a, b⁆)
  {O O₁ : Set (G × G)} (hO₁ : IsOpen O₁) (hsub : O₁ ⊆ O)
  (hO : ∀ a b K, (a, b) ∈ O → (K * a * K⁻¹, K * b * K⁻¹) ∈ O)
  (hrot : ∀ a b, (a, b) ∈ O₁ → (a * b * a⁻¹, a⁻¹) ∈ O)
  (hirr : ∀ a b, (a, b) ∈ O → ∀ x, chartAd 𝓘(ℝ, E) a x = x → chartAd 𝓘(ℝ, E) b x = x →
    x ∈ centerSubmodule 𝓘(ℝ, E) G)
  (hgood : ∀ a b, (a, b) ∈ O →
    (∀ x y, chartAd 𝓘(ℝ, E) a x = x → chartAd 𝓘(ℝ, E) a y = y →
      structureForm 𝓘(ℝ, E) G x y = 0) ∧
    ∀ c, (∀ x, chartAd 𝓘(ℝ, E) a x = x → ∀ k, ι k = NormedSpace.exp (repDeriv ι x) →
        ∀ w, Bc c (Λ (ι (b * k)) w) = 0) →
      ∃ h, chartAd 𝓘(ℝ, E) a h = h ∧ c = h - chartAd 𝓘(ℝ, E) b h)
  {U M : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
  (hboxes : ∀ ψ : π →* G,
    (∀ i y, chartAd 𝓘(ℝ, E) (genValues e ψ (.inl i)) y = y →
      chartAd 𝓘(ℝ, E) (genValues e ψ (.inr i)) y = y → y ∈ centerSubmodule 𝓘(ℝ, E) G) →
    ∃ (δ : ℝ) (τ : U × M → (π →* G)) (C : Fin g → M → G)
      (W : Set (Fin g ⊕ Fin g → Matrix (Fin N) (Fin N) ℂ))
      (χ : (Fin g ⊕ Fin g → Matrix (Fin N) (Fin N) ℂ) → U × M),
      0 < δ ∧ τ 0 = ψ ∧
      (∀ γ, ∀ y ∈ ball 0 δ, ContMDiffAt 𝓘(ℝ, U × M) 𝓘(ℝ, E) ∞ (fun q => τ q γ) y) ∧
      (∀ y ∈ ball 0 δ, ∀ u : π → E, (∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (τ y a) (u b)) →
        ∃ w, ∀ γ, u γ = rightLogDeriv 𝓘(ℝ, E) (fun q => τ q γ) y w) ∧
      (∀ y ∈ ball 0 δ, ∀ i,
        ⁅genValues e (τ y) (.inl i), genValues e (τ y) (.inr i)⁆ = C i y.2) ∧
      (∀ y ∈ ball 0 δ, ∀ i, finrank ℝ (LinearMap.ker (handleMap (chartAdRep 𝓘(ℝ, E))
        (genValues e (τ y) (.inl i)) (genValues e (τ y) (.inr i)))) ≤
          finrank ℝ (E × E) - finrank ℝ (Bc.toBilinForm.orthogonal (centerSubmodule 𝓘(ℝ, E) G))) ∧
      IsBox (range fun ψ : π →* G => ι ∘ genValues e ψ) (liftValues ι c)
        (fun y => ι ∘ genValues e (τ y)) χ W (ball 0 δ) (ball 0 δ))
  (hfib : ∀ ψ : π →* G, IsPreconnected {x | x ∈ range (fun φ : π →* G => ι ∘ genValues e φ) ∧
    liftValues ι c x = liftValues ι c (ι ∘ genValues e ψ)})
  {A : Set (HomConj π G)}

omit [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] [ConnectedSpace G] [Group P]
  [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P] [FiniteDimensional ℝ U]
  [FiniteDimensional ℝ M] in
include hinj hboxes in
/-- Boxes cover the fibres over representations all of whose lifted commutators are regular
values. -/
theorem exists_fibreBox {ψ' : π →* G}
    (hψ' : ∀ i a b, c a b = c (genValues e ψ' (.inl i)) (genValues e ψ' (.inr i)) →
      ∀ y, chartAd 𝓘(ℝ, E) a y = y → chartAd 𝓘(ℝ, E) b y = y → y ∈ centerSubmodule 𝓘(ℝ, E) G)
    {x : Fin g ⊕ Fin g → Matrix (Fin N) (Fin N) ℂ}
    (hx : x ∈ range fun ψ : π →* G => ι ∘ genValues e ψ)
    (hxψ : liftValues ι c x = liftValues ι c (ι ∘ genValues e ψ')) :
    ∃ (τ : U × M → (π →* G)) (χ : (Fin g ⊕ Fin g → Matrix (Fin N) (Fin N) ℂ) → U × M)
      (W : Set (Fin g ⊕ Fin g → Matrix (Fin N) (Fin N) ℂ)) (I : Set U) (J : Set M),
      x ∈ W ∧ IsBox (range fun ψ : π →* G => ι ∘ genValues e ψ) (liftValues ι c)
        ((fun ψ : π →* G => ι ∘ genValues e ψ) ∘ τ) χ W I J ∧
      (∀ y ∈ I ×ˢ J, ∀ γ, ContMDiffAt 𝓘(ℝ, U × M) 𝓘(ℝ, E) ∞ (fun w => τ w γ) y) ∧
      (∀ y ∈ I ×ˢ J, ∀ u : π → E, (∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (τ y a) (u b)) →
        ∃ (w : U × M) (Y : E), ∀ γ, u γ = rightLogDeriv 𝓘(ℝ, E) (fun q => τ q γ) y w +
          (chartAd 𝓘(ℝ, E) (τ y γ) Y - Y)) ∧
      ∀ ψ : π →* G, ι ∘ genValues e ψ ∈ W → τ (χ (ι ∘ genValues e ψ)) = ψ := by
  obtain ⟨ψ, rfl⟩ := hx
  rw [liftValues_comp hinj, liftValues_comp hinj] at hxψ
  obtain ⟨δ, τ, C, W, χ, hδ, h0', hs, hvel, -, -, hb⟩ :=
    hboxes ψ fun i => hψ' i _ _ (congrFun hxψ i)
  have hball : ball (0 : U) δ ×ˢ ball (0 : M) δ = ball (0 : U × M) δ := ball_prod_same _ _ _
  refine ⟨τ, χ, W, _, _, ?_, hb, fun y hy γ => hs γ y (hball ▸ hy), fun y hy u hu => ?_,
    fun ψ hψ => genValues_injective e (hinj.comp_left (hb.right_inv _ ⟨⟨ψ, rfl⟩, hψ⟩).2)⟩
  · have h := (hb.mapsTo (show (0 : U × M) ∈ _ from hball.symm ▸ mem_ball_self hδ)).2
    simpa [h0'] using h
  · obtain ⟨w, hw⟩ := hvel y (hball ▸ hy) u hu
    exact ⟨w, 0, fun γ => by simp [hw γ]⟩

omit [Group P] [IsTopologicalGroup P] in
include hι hinj hu hΛa hΛ hc hboxes hfib in
/-- The representations over regular values with a full point in their fibre form an open set. -/
theorem isOpen_setOf_regular_isFullAt_fibre :
    IsOpen[homTopology π G] {ψ : π →* G | (∀ i a b,
      c a b = c (genValues e ψ (.inl i)) (genValues e ψ (.inr i)) →
      ∀ y, chartAd 𝓘(ℝ, E) a y = y → chartAd 𝓘(ℝ, E) b y = y → y ∈ centerSubmodule 𝓘(ℝ, E) G) ∧
      ∃ x ∈ range (fun φ : π →* G => ι ∘ genValues e φ),
        liftValues ι c x = liftValues ι c (ι ∘ genValues e ψ) ∧
          IsFullAt (pairFlow (g := g) (repDeriv (E := E) ι) fun v M => Λ M v)
            (range fun φ : π →* G => ι ∘ genValues e φ) x} := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let _ := homTopology π G
  have hgv : Continuous (genValues (G := G) e) := (isInducing_genValues e).continuous
  have hS : IsOpen {ψ : π →* G | ∀ i a b,
      c a b = c (genValues e ψ (.inl i)) (genValues e ψ (.inr i)) → ∀ y,
      chartAd 𝓘(ℝ, E) a y = y → chartAd 𝓘(ℝ, E) b y = y → y ∈ centerSubmodule 𝓘(ℝ, E) G} := by
    simp only [ofPred_forall (ι := Fin g)]
    exact isOpen_iInter_of_finite fun i => (isOpen_setOf_regularValue hc).preimage
      (hc.comp (((continuous_apply (Sum.inl i)).comp hgv).prodMk
        ((continuous_apply (Sum.inr i)).comp hgv)))
  exact isOpen_setOf_exists_isFullAt_fibre
    (analyticOnNhd_pairFlow fun v M _ =>
      ((ContinuousLinearMap.apply ℝ E v).analyticAt _).comp (hΛa M (mem_univ M)))
    pairFlow_zero (pairFlow_neg_pairFlow (star_repDeriv hι hinj hu))
    (pairFlow_mem_range hι hinj hu e hΛ) (fun ψ _ => ⟨ψ, rfl⟩) (fun ψ _ => hfib ψ)
    (fun ψ hψ x hx hxψ => exists_fibreBox e hinj hboxes hψ hx hxψ) hS
    (continuous_pi fun s => hι.comp ((continuous_apply s).comp hgv))

include hBc hB hsym hpos hg hcyc hν hval hfin hsq hι hinj hu hΛa hΛ hΛreg hΛzero hc hcomm hO₁
  hsub hO hrot hirr hgood hboxes hfib in
/-- **The local step on crosses.**  An invariant set of classes is null or conull near the class
of a representation with a full point in its fibre, all of whose lifted commutators are regular
values and all but one of whose handles lie in `O₁`. -/
theorem exists_isOpen_null_or_conull_of_cross {φ : π →* G}
    (hφreg : ∀ i a b, c a b = c (genValues e φ (.inl i)) (genValues e φ (.inr i)) →
      ∀ y, chartAd 𝓘(ℝ, E) a y = y → chartAd 𝓘(ℝ, E) b y = y → y ∈ centerSubmodule 𝓘(ℝ, E) G)
    {k₀ : Fin g} (hφgood : ∀ l ≠ k₀, (genValues e φ (.inl l), genValues e φ (.inr l)) ∈ O₁)
    (hfull : ∃ x ∈ range (fun φ : π →* G => ι ∘ genValues e φ),
      liftValues ι c x = liftValues ι c (ι ∘ genValues e φ) ∧
        IsFullAt (pairFlow (g := g) (repDeriv (E := E) ι) fun v M => Λ M v)
          (range fun φ : π →* G => ι ∘ genValues e φ) x) :
    letI := homConjTopology π G
    letI : MeasurableSpace (HomConj π G) := borel _
    MeasurableSet A → (∀ β : MulAut π, HomConj.comap (β * β) ⁻¹' A =ᵐ[ν] A) →
      ∃ Q : Set (HomConj π G), IsOpen Q ∧ HomConj.mk φ ∈ Q ∧
        (ν (Q ∩ A) = 0 ∨ ν (Q \ A) = 0) := by
  intro hA hAinv
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let _ := homTopology π G
  let _ := homConjTopology π G
  let _ : MeasurableSpace (HomConj π G) := borel _
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- a group without dimension is trivial
    refine ⟨univ, isOpen_univ, mem_univ _, ?_⟩
    have : ∀ x, x = HomConj.mk φ := fun x => by
      induction x using Quotient.inductionOn with
      | _ ψ => exact congrArg HomConj.mk (hom_eq_of_subsingleton (E := E) ψ φ)
    rcases em (HomConj.mk φ ∈ A) with h | h
    · exact .inr (by rw [show univ \ A = ∅ from eq_empty_of_forall_notMem fun y hy =>
        hy.2 (this y ▸ h)]; simp)
    · exact .inl (by rw [show univ ∩ A = ∅ from eq_empty_of_forall_notMem fun y hy =>
        h (this y ▸ hy.2)]; simp)
  set flow := pairFlow (g := g) (repDeriv (E := E) ι) fun v M => Λ M v
  have hfl : ∀ i, AnalyticOnNhd ℝ
      (fun q : ℝ × (Fin g ⊕ Fin g → Matrix (Fin N) (Fin N) ℂ) => flow i q.1 q.2) univ :=
    analyticOnNhd_pairFlow fun v M _ =>
      ((ContinuousLinearMap.apply ℝ E v).analyticAt _).comp (hΛa M (mem_univ M))
  have h0 : ∀ i x, flow i 0 x = x := pairFlow_zero
  have hinv : ∀ i t x, flow i (-t) (flow i t x) = x :=
    pairFlow_neg_pairFlow (star_repDeriv hι hinj hu)
  have hH := pairFlow_mem_range hι hinj hu e hΛ
  have hlog : ∀ k, Λ (ι k) ≠ 0 → ∃ w, ι k = NormedSpace.exp (repDeriv ι (Λ (ι k) w)) :=
    fun k hk => (hΛreg k (by_contra fun h => hk (hΛzero k h))).2
  have hgv : Continuous (genValues (G := G) e) := (isInducing_genValues e).continuous
  let emb : (π →* G) → (Fin g ⊕ Fin g → Matrix (Fin N) (Fin N) ℂ) := fun ψ => ι ∘ genValues e ψ
  have hemb : Continuous emb := continuous_pi fun s => hι.comp ((continuous_apply s).comp hgv)
  set H := range emb
  have hpair : ∀ i, Continuous fun ψ : π →* G =>
      (genValues e ψ (.inl i), genValues e ψ (.inr i)) := fun i =>
    ((continuous_apply (Sum.inl i)).comp hgv).prodMk ((continuous_apply (Sum.inr i)).comp hgv)
  have hFull := isOpen_setOf_regular_isFullAt_fibre e hι hinj hu hΛa hΛ hc hboxes hfib
  have hG : IsOpen {ψ : π →* G | ∀ l ≠ k₀,
      (genValues e ψ (.inl l), genValues e ψ (.inr l)) ∈ O₁} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun l => isOpen_iInter_of_finite fun _ => hO₁.preimage (hpair l)
  -- the box at `φ` and a ball in it where these conditions hold
  obtain ⟨δ, τ, C, W, χ, hδ, hτ0, hs, hvel, hM, hdim, hb⟩ :=
    hboxes φ fun i => hφreg i _ _ rfl
  have hball : ball (0 : U) δ ×ˢ ball (0 : M) δ = ball (0 : U × M) δ := ball_prod_same _ _ _
  have hs' : ∀ y ∈ ball (0 : U) δ ×ˢ ball (0 : M) δ, ∀ γ,
      ContMDiffAt 𝓘(ℝ, U × M) 𝓘(ℝ, E) ∞ (fun q => τ q γ) y := fun y hy γ => hs γ y (hball ▸ hy)
  have hvel' : ∀ y ∈ ball (0 : U) δ ×ˢ ball (0 : M) δ, ∀ u : π → E,
      (∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (τ y a) (u b)) →
        ∃ w, ∀ γ, u γ = rightLogDeriv 𝓘(ℝ, E) (fun q => τ q γ) y w :=
    fun y hy => hvel y (hball ▸ hy)
  have hcont : ContinuousOn τ (ball 0 δ) := fun y hy =>
    ContinuousAt.continuousWithinAt ((isInducing_genValues e).continuousAt_iff.2
      (continuousAt_pi.2 fun s => (hs (e.symm (PresentedGroup.of s)) y hy).continuousAt))
  set T : Set (π →* G) := {ψ | (∀ i a b,
      c a b = c (genValues e ψ (.inl i)) (genValues e ψ (.inr i)) →
      ∀ y, chartAd 𝓘(ℝ, E) a y = y → chartAd 𝓘(ℝ, E) b y = y → y ∈ centerSubmodule 𝓘(ℝ, E) G) ∧
      ∃ x ∈ H, liftValues ι c x = liftValues ι c (emb ψ) ∧ IsFullAt flow H x} ∩
    {ψ | ∀ l ≠ k₀, (genValues e ψ (.inl l), genValues e ψ (.inr l)) ∈ O₁}
  have hV : IsOpen (ball (0 : U × M) δ ∩ τ ⁻¹' T) :=
    hcont.isOpen_inter_preimage isOpen_ball (hFull.inter hG)
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 hV 0
    ⟨mem_ball_self hδ, show τ 0 ∈ T by rw [hτ0]; exact ⟨⟨hφreg, hfull⟩, hφgood⟩⟩
  borelize (U × M)
  let μ : Measure (U × M) := (Module.finBasis ℝ (U × M)).addHaar
  obtain ⟨Sg, hSg, hBo, hBc', hreg⟩ := exists_null_forall_curve_ne_zero hB hsym hpos
    (fun k hk => (hΛreg k hk).1) hι hinj hΛ hu e hΛa μ hV (ρ := τ) (fun y hy γ => hs γ y hy.1)
    (fun y hy => hvel y hy.1) k₀
    (fun y hy l hl => by
      have h1 : (genValues e (τ y) (.inl l), genValues e (τ y) (.inr l)) ∈ O := hsub (hy.2.2 l hl)
      exact ⟨hirr _ _ h1, (hgood _ _ h1).1, fun x x' hx hx' => structureForm_eq_zero_of_conj
        (hgood _ _ (hrot _ _ (hy.2.2 l hl))).1 hx hx'⟩)
    (convex_ball 0 r) isOpen_ball hrV
  obtain ⟨rr, hrr, hv⟩ := hval e
  rw [← hτ0]
  refine exists_isOpen_null_or_conull_of_locally μ hs' e B hBc hB hsym hpos hcyc hν hrr hv
    (fun y hy u hu => ?_) hA (fun N hN => ?_) isOpen_ball (mem_ball_self hr)
    (fun y hy => hball.symm ▸ (hrV hy).1) hSg hBo hBc' fun y hy => ?_
  · obtain ⟨w, hw⟩ := hvel' y hy u hu
    exact ⟨w, 0, fun γ => by simp [hw γ]⟩
  · refine image_mem_nhds_of_chart (val := emb) hemb hb.isOpen_source
      hb.analyticOn_symm.continuousOn (fun ψ hψ => genValues_injective e (hinj.comp_left
        (hb.right_inv _ ⟨⟨ψ, rfl⟩, hψ⟩).2)) (hb.mapsTo ?_).2 (hb.left_inv 0 ?_) hN <;>
      exact hball.symm ▸ mem_ball_self hδ
  -- every point of the ball off `Sg` is full
  obtain ⟨⟨⟨hyS, hyfull⟩, hygood⟩, hyδ⟩ : (τ y ∈ T) ∧ y ∈ ball (0 : U × M) δ :=
    ⟨(hrV hy.1).2, (hrV hy.1).1⟩
  have hyb : y ∈ ball (0 : U) δ ×ˢ ball (0 : M) δ := hball.symm ▸ hyδ
  obtain ⟨u₀, hu₀, hufull⟩ := exists_isFullAt_slice_of_fibre hfl h0 hinv hH
    (M₀ := liftValues ι c (emb (τ y)))
    (fun x hx hxF => by
      obtain ⟨τ', χ', W', I', J', hxW, hb', -⟩ := exists_fibreBox e hinj hboxes hyS hx hxF
      exact ⟨_, χ', W', I', J', hxW, hb'⟩)
    (hfib (τ y)) hyfull hb hyb rfl
  have hfullAt := isFullAt_of_forall_good_handle hι hinj hu e hΛa hΛ Bc hB hsym hpos hM hs j hc
    hcomm hb hg hdim hyδ ⟨u₀, hu₀, hufull⟩ fun k => by
      obtain ⟨x, hxO, hxcl⟩ := exists_mem_closure_orbit_handle_mem hι hinj hu hg hΛa hlog hsub hO
        hrot (genValues e (τ y)) k₀ hygood (hreg y hy) k
      exact ⟨x, hxcl, ⟨(hΛreg _ (hgood _ _ hxO).1).1, (hgood _ _ hxO).2⟩,
        (finrank_ker_handleMap_of_fixed_le_center Bc hB hsym hpos (hirr _ _ hxO)).ge⟩
  obtain ⟨Q, hQ, hyQ, -, hQA⟩ := exists_nhds_null_or_conull_of_isFullAt e B hBc hB hsym hpos hg
    hcyc hν hval hfin hsq hι hinj hu hΛ hΛa μ hb hs' hvel' hyb hfullAt A hA hAinv
  exact ⟨Q, hQ, hyQ, hQA⟩

end Goldman.CompactErgodicity.Orbit
