/-
Full points of the twist flows on the representations of a surface group.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.GoodHandle
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.FullSpan
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.GoodFlows
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.HandleDifferential
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.MotionsKeep

/-!
# Full points of twist flows

The values in a faithful unitary representation of the representations of a surface group are
kept by the twist flows of neighbouring handles; those along the four letters keep the commutator
of each handle, so its lift through a map with discrete kernel, and a box chart makes them a box.
In a box the directions of the slices are the kernels of the linearised commutators, which the
flows of the letters of a good handle span.  So a point whose slice has a full point is full as
soon as each handle is good at some tuple in the closure of its orbit.

## Main results

* `Goldman.CompactErgodicity.Orbit.isBox_of_boxChart`: box charts are boxes.
* `Goldman.CompactErgodicity.Orbit.fderiv_mem_letterSpan`: good handles give the slice directions.
* `Goldman.CompactErgodicity.Orbit.isFullAt_of_forall_good_handle`: the criterion.
-/

open Filter Function Metric Module Set LieGroup LieGroup.ChartCalculus
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator commutatorElement

noncomputable section

namespace Goldman.CompactErgodicity.Orbit

/-- The vectors carried by a part of the flows are carried by the flows. -/
theorem span_carriedVelocity_comp_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι κ : Type*} (φ : ι → ℝ → V → V) (j : κ → ι) (x : V) :
    Submodule.span ℝ (range fun q => carriedVelocity (fun k => φ (j k)) q x) ≤
      Submodule.span ℝ (range fun q => carriedVelocity φ q x) := by
  refine Submodule.span_mono ?_
  rintro _ ⟨⟨l, k⟩, rfl⟩
  exact ⟨(l.map fun a => (j a.1, a.2), j k),
    by simp [carriedVelocity, ← List.map_reverse, List.foldr_map, Function.comp_def]⟩

/-- A continuous map to a group whose composite with a homomorphism with discrete kernel is
constant on a preconnected set is constant there. -/
theorem eq_of_map_eq_of_isPreconnected {X P Q : Type*} [TopologicalSpace X] [Group P]
    [TopologicalSpace P] [IsTopologicalGroup P] [Group Q] (j : P →* Q) [DiscreteTopology j.ker]
    {S : Set X} (hS : IsPreconnected S) {f : X → P} (hf : ContinuousOn f S)
    (hj : ∀ x ∈ S, ∀ y ∈ S, j (f x) = j (f y)) {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    f x = f y := by
  have : PreconnectedSpace S := Subtype.preconnectedSpace hS
  let h : S → j.ker := fun z => ⟨f z * (f y)⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hj z z.2 y hy, mul_inv_cancel]⟩
  have hc : Continuous h :=
    ((continuousOn_iff_continuous_domRestrict.1 hf).mul continuous_const).subtype_mk _
  have h2 := congrArg Subtype.val (PreconnectedSpace.constant ‹_› hc (x := ⟨x, hx⟩) (y := ⟨y, hy⟩))
  simpa [h, mul_inv_eq_one] using h2

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ChartedSpace E G] [Group G]
  [LieGroup 𝓘(ℝ, E) ∞ G] {N : ℕ} {ι : G →* Matrix (Fin N) (Fin N) ℂ}
  (hι : Continuous ι) (hinj : Injective ι) (hunit : ∀ k, ι k ∈ Matrix.unitaryGroup (Fin N) ℂ)
  {π : Type} [Group π] {g : ℕ} (e : π ≃* SurfaceGroup g)
  {Λ : Matrix (Fin N) (Fin N) ℂ → E →L[ℝ] E}
  (hΛa : AnalyticOnNhd ℝ Λ univ) (hΛ : ∀ k w, chartAd 𝓘(ℝ, E) k (Λ (ι k) w) = Λ (ι k) w)

/-- The indices of the flows along the letters of neighbouring handles. -/
abbrev LetterIndex (g : ℕ) (E : Type*) : Type _ :=
  {q : {p : Fin g × Fin g // (p.2 : ℕ) = p.1 + 1} × (Fin 5 × E) // q.2.1 ≠ 4}

/-- The lifted commutators of the handles of a tuple of values in a representation. -/
def liftValues {P : Type*} (ι : G →* Matrix (Fin N) (Fin N) ℂ) (c : G → G → P) 
    (x : Fin g ⊕ Fin g → Matrix (Fin N) (Fin N) ℂ) (i : Fin g) : P :=
  c (invFun ι (x (.inl i))) (invFun ι (x (.inr i)))

include hinj in
omit [TopologicalSpace G] [T2Space G] [CompactSpace G] [ChartedSpace E G]
  [LieGroup 𝓘(ℝ, E) ∞ G] in
/-- The lifted commutators of values. -/
theorem liftValues_comp {P : Type*} (c : G → G → P) (y : Fin g ⊕ Fin g → G) :
    liftValues ι c (ι ∘ y) = fun i => c (y (.inl i)) (y (.inr i)) :=
  funext fun i => by simp [liftValues, leftInverse_invFun hinj _]

/-- The embedding of the velocities of one handle in the velocities of tuples. -/
def handleEmb (ι : G →* Matrix (Fin N) (Fin N) ℂ) (y : Fin g ⊕ Fin g → G) (k : Fin g) :
    E × E →ₗ[ℝ] (Fin g ⊕ Fin g → Matrix (Fin N) (Fin N) ℂ) where
  toFun p := Pi.single (.inl k) (repDeriv (E := E) ι p.1 * ι (y (.inl k))) +
    Pi.single (.inr k) (repDeriv (E := E) ι p.2 * ι (y (.inr k)))
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, add_mul, Pi.single_add]
    abel
  map_smul' t p := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_mul_assoc, Pi.single_smul,
      RingHom.id_apply, smul_add]

include hι hinj in
/-- The embedding of a handle is injective. -/
theorem injective_handleEmb (y : Fin g ⊕ Fin g → G) (k : Fin g) :
    Injective (handleEmb (E := E) ι y k) := by
  refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
  have hz : ∀ (x : G) v, repDeriv (E := E) ι v * ι x = 0 → v = 0 := fun x v h => by
    refine repDeriv_injective hι hinj ?_
    simpa [mul_assoc, ← map_mul] using congrArg (· * ι x⁻¹) h
  have ha := congrFun hp (.inl k)
  have hb := congrFun hp (.inr k)
  simp [handleEmb] at ha hb
  exact Prod.ext (hz _ _ ha) (hz _ _ hb)

include hι hinj hunit hΛ in
/-- **A flow along a letter keeps the commutators.** -/
theorem exists_tuple_eq_letterFlow (q : LetterIndex g E) (t : ℝ) (x : Fin g ⊕ Fin g → G) :
    ∃ y : Fin g ⊕ Fin g → G,
      ι ∘ y = pairFlow (repDeriv (E := E) ι) (fun v M => Λ M v) q.1 t (ι ∘ x) ∧
      ∀ k, ⁅y (.inl k), y (.inr k)⁆ = ⁅x (.inl k), x (.inr k)⁆ := by
  obtain ⟨⟨⟨⟨i, j⟩, hij⟩, n, w⟩, hn⟩ := q
  have hne : i ≠ j := fst_ne_snd ⟨(i, j), hij⟩
  let s : Fin g ⊕ Fin g := ![.inl i, .inr i, .inl j, .inr j, .inl i] n
  set X := Λ (ι (x s)) w
  obtain ⟨u, hu⟩ := exp_smul_repDeriv_mem (E := E) hι hinj X t
  have hcu : Commute (x s) u := by
    have hc : Commute (ι (x s)) (repDeriv (E := E) ι X) := by
      have h := repDeriv_chartAd (E := E) hι (x s) X
      rw [hΛ] at h
      have h' := congrArg (· * ι (x s)) h
      simp only [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] at h'
      exact h'.symm
    refine hinj ?_
    rw [map_mul, map_mul, hu]
    exact ((hc.smul_right t).exp_right).eq
  refine ⟨![update x (.inr i) (x (.inr i) * u), update x (.inl i) (x (.inl i) * u),
    update x (.inr j) (x (.inr j) * u), update x (.inl j) (x (.inl j) * u), x] n, ?_, fun k => ?_⟩
  · have h := withPair_twistBy_comp ι (star_rep hunit) (p := (i, j)) hne x u n
    rw [hu] at h
    fin_cases n
    any_goals exact absurd rfl hn
    all_goals
      refine Eq.trans ?_ (Eq.trans h.symm ?_)
      · simp
      · simp [pairFlow, twistFlow, frame, curve, pairValues, X, s]
  · have hb : ∀ a b : G, Commute a u → ⁅a, b * u⁆ = ⁅a, b⁆ := fun a b h => by
      calc ⁅a, b * u⁆ = a * b * (u * a⁻¹) * u⁻¹ * b⁻¹ := by rw [commutatorElement_def]; group
        _ = ⁅a, b⁆ := by rw [← h.inv_left.eq, commutatorElement_def]; group
    have ha : ∀ a b : G, Commute b u → ⁅a * u, b⁆ = ⁅a, b⁆ := fun a b h => by
      calc ⁅a * u, b⁆ = a * (u * b) * u⁻¹ * a⁻¹ * b⁻¹ := by rw [commutatorElement_def]; group
        _ = ⁅a, b⁆ := by rw [← h.eq, commutatorElement_def]; group
    fin_cases n
    any_goals exact absurd rfl hn
    all_goals
      by_cases h1 : k = i <;> by_cases h2 : k = j <;> subst_vars
    all_goals first
      | exact absurd rfl hne
      | (simp [*]; done)
      | (simp [hne, hne.symm]; first | exact hb _ _ hcu | exact ha _ _ hcu)

include hι hinj hunit hΛ in
/-- The values of representations are kept by the flows. -/
theorem pairFlow_mem_range (i : {p : Fin g × Fin g // (p.2 : ℕ) = p.1 + 1} × (Fin 5 × E))
    (t : ℝ) : ∀ x ∈ range (fun ψ : π →* G => ι ∘ genValues e ψ),
      pairFlow (repDeriv (E := E) ι) (fun v M => Λ M v) i t x ∈
        range fun ψ : π →* G => ι ∘ genValues e ψ := by
  rintro _ ⟨ψ, rfl⟩
  obtain ⟨ψ', h⟩ := exists_genValues_eq_move hι hinj hunit e hΛ ψ [(i, t)]
  exact ⟨ψ', h⟩

include hι hinj hunit hΛ hΛa in
/-- **The flows along the letters keep the lifted commutators.** -/
theorem liftValues_letterFlow {P : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    (j : P →* G) [DiscreteTopology j.ker] {c : G → G → P}
    (hc : Continuous fun x : G × G => c x.1 x.2) (hjc : ∀ a b, j (c a b) = ⁅a, b⁆)
    (q : LetterIndex g E) (t : ℝ) : ∀ x ∈ range (fun ψ : π →* G => ι ∘ genValues e ψ),
      liftValues ι c (pairFlow (repDeriv (E := E) ι) (fun v M => Λ M v) q.1 t x) =
        liftValues ι c x := by
  rintro _ ⟨ψ, rfl⟩
  choose y hy hcomm using fun s => exists_tuple_eq_letterFlow hι hinj hunit hΛ q s (genValues e ψ)
  have hyc : Continuous y := by
    refine continuous_pi fun s => (hι.isClosedEmbedding hinj).isEmbedding.continuous_iff.2 ?_
    have hF : ∀ w : E, AnalyticOnNhd ℝ (fun M => Λ M w) univ := fun w M _ =>
      ((ContinuousLinearMap.apply ℝ E w).analyticAt _).comp (hΛa M (mem_univ M))
    have h : Continuous fun r =>
        pairFlow (repDeriv (E := E) ι) (fun v M => Λ M v) q.1 r (ι ∘ genValues e ψ) :=
      (analyticOnNhd_pairFlow (L := repDeriv (E := E) ι) hF q.1).continuous.comp
        (continuous_id.prodMk continuous_const)
    exact ((continuous_apply s).comp h).congr fun r => (congrFun (hy r) s).symm
  rw [← hy t, liftValues_comp hinj, liftValues_comp hinj]
  funext i
  have h0 : y 0 = genValues e ψ := funext fun s => hinj <| by
    rw [← comp_apply (f := ι), hy 0, pairFlow_zero]
    rfl
  have h := eq_of_map_eq_of_isPreconnected j isPreconnected_univ
    (f := fun r => c (y r (.inl i)) (y r (.inr i)))
    (hc.comp (((continuous_apply _).comp hyc).prodMk ((continuous_apply _).comp hyc))).continuousOn
    (fun r _ r' _ => by rw [hjc, hjc, hcomm, hcomm]) (mem_univ t) (mem_univ 0)
  rwa [h0] at h

section Box

variable {U M' : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup M']
  [NormedSpace ℝ M'] {δ : ℝ} {τ : U × M' → (π →* G)} {M : Fin g → M' → G}
  {W : Set (Fin g ⊕ Fin g → Matrix (Fin N) (Fin N) ℂ)}
  {χ : (Fin g ⊕ Fin g → Matrix (Fin N) (Fin N) ℂ) → U × M'}

variable (hτa : ∀ γ, AnalyticOnNhd ℝ (fun z => ι (τ z γ)) (ball 0 δ))
  (hM : ∀ z ∈ ball 0 δ, ∀ i, ⁅genValues e (τ z) (.inl i), genValues e (τ z) (.inr i)⁆ = M i z.2)

include hι hinj hτa hM in
omit [T2Space G] in
/-- **Box charts are boxes** for the lifted commutators. -/
theorem isBox_of_boxChart {P : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    (j : P →* G) [DiscreteTopology j.ker] {c : G → G → P}
    (hc : Continuous fun x : G × G => c x.1 x.2) (hjc : ∀ a b, j (c a b) = ⁅a, b⁆)
    (hMinj : ∀ z ∈ ball (0 : U × M') δ, ∀ z' ∈ ball (0 : U × M') δ,
      (∀ i, M i z.2 = M i z'.2) → z.2 = z'.2)
    (hW : IsOpen W) (hχ : AnalyticOnNhd ℝ χ W)
    (hleft : ∀ z ∈ ball 0 δ, (fun s => ι (genValues e (τ z) s)) ∈ W ∧
      χ (fun s => ι (genValues e (τ z) s)) = z)
    (hright : ∀ ψ : π →* G, (fun s => ι (genValues e ψ s)) ∈ W →
      χ (fun s => ι (genValues e ψ s)) ∈ ball 0 δ ∧
        τ (χ (fun s => ι (genValues e ψ s))) = ψ) :
    IsBox (range fun ψ : π →* G => ι ∘ genValues e ψ) (liftValues ι c)
      (fun z => ι ∘ genValues e (τ z)) χ W (ball 0 δ) (ball 0 δ) := by
  have hball : ball (0 : U) δ ×ˢ ball (0 : M') δ = ball (0 : U × M') δ := ball_prod_same _ _ _
  have hjF : ∀ ψ ψ' : π →* G, liftValues ι c (ι ∘ genValues e ψ) =
      liftValues ι c (ι ∘ genValues e ψ') → ∀ i,
      ⁅genValues e ψ (.inl i), genValues e ψ (.inr i)⁆ =
        ⁅genValues e ψ' (.inl i), genValues e ψ' (.inr i)⁆ := fun ψ ψ' h i => by
    rw [liftValues_comp hinj, liftValues_comp hinj] at h
    have := congrArg j (congrFun h i)
    rwa [hjc, hjc] at this
  refine ⟨isOpen_ball, convex_ball _ _, isOpen_ball, convex_ball _ _, hW, ?_, hχ, ?_, ?_, ?_, ?_,
    ?_⟩
  · intro z hz
    exact AnalyticAt.pi fun s => hτa (e.symm (PresentedGroup.of s)) z (hball ▸ hz)
  · exact fun z hz => ⟨⟨τ z, rfl⟩, (hleft z (hball ▸ hz)).1⟩
  · exact fun z hz => (hleft z (hball ▸ hz)).2
  · rintro _ ⟨⟨ψ, rfl⟩, hψ⟩
    obtain ⟨h1, h2⟩ := hright ψ hψ
    exact ⟨hball ▸ h1, congrArg (fun ψ => ι ∘ genValues e ψ) h2⟩
  · rintro _ ⟨⟨ψ, rfl⟩, hψ⟩ _ ⟨⟨ψ', rfl⟩, hψ'⟩ h
    obtain ⟨h1, h2⟩ := hright ψ hψ
    obtain ⟨h1', h2'⟩ := hright ψ' hψ'
    exact hMinj _ h1 _ h1' fun i =>
      (hM _ h1 i).symm.trans (Eq.trans (by rw [h2, h2']; exact hjF ψ ψ' h i) (hM _ h1' i))
  · rintro ⟨u, m⟩ hz ⟨u', m'⟩ hz' (rfl : m = m')
    rw [liftValues_comp hinj, liftValues_comp hinj]
    funext i
    have hcont : ∀ s, ContinuousOn (fun v => genValues e (τ (v, m)) s) (ball 0 δ) := by
      intro s v hv
      have hmem : (v, m) ∈ ball (0 : U × M') δ := hball ▸ ⟨hv, hz.2⟩
      refine ((hι.isClosedEmbedding hinj).isEmbedding.tendsto_nhds_iff).2 ?_
      exact ((hτa _ _ hmem).continuousAt.comp_of_eq
        (continuousAt_id.prodMk continuousAt_const) rfl).continuousWithinAt
    refine eq_of_map_eq_of_isPreconnected j (convex_ball (0 : U) δ).isPreconnected
      (f := fun v => c (genValues e (τ (v, m)) (.inl i)) (genValues e (τ (v, m)) (.inr i)))
      (hc.comp_continuousOn ((hcont _).prodMk (hcont _))) (fun v hv v' hv' => ?_) hz.1 hz'.1
    rw [hjc, hjc, hM _ (hball ▸ ⟨hv, hz.2⟩ : (v, m) ∈ ball (0 : U × M') δ),
      hM _ (hball ▸ ⟨hv', hz.2⟩ : (v', m) ∈ ball (0 : U × M') δ)]

variable (hτs : ∀ γ, ∀ z ∈ ball 0 δ, ContMDiffAt 𝓘(ℝ, U × M') 𝓘(ℝ, E) ∞ (fun q => τ q γ) z)

omit [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] in
include hM hτs in
/-- The velocities along a slice are in the kernels of the linearised commutators. -/
theorem handleMap_velocity_eq_zero {z : U × M'} (hz : z ∈ ball 0 δ) (v : U) (i : Fin g) :
    handleMap (chartAdRep 𝓘(ℝ, E)) (genValues e (τ z) (.inl i)) (genValues e (τ z) (.inr i))
      (rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (τ q) (.inl i)) z (v, 0),
        rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (τ q) (.inr i)) z (v, 0)) = 0 := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have ha := hτs (e.symm (surfaceA g i)) z hz
  have hb := hτs (e.symm (surfaceB g i)) z hz
  refine (rightLogDeriv_commutator ha hb _).symm.trans ?_
  have hs : ContMDiffAt 𝓘(ℝ, U × M') 𝓘(ℝ, E) ∞
      (fun q => ⁅genValues e (τ q) (.inl i), genValues e (τ q) (.inr i)⁆) z := by
    simp only [commutatorElement_def]
    exact ((ha.mul hb).mul ha.inv).mul hb.inv
  let line : U → U × M' := fun u => (u, z.2)
  have hline : HasFDerivAt line (ContinuousLinearMap.inl ℝ U M') z.1 :=
    hasFDerivAt_prodMk_left z.1 z.2
  have hev : (fun u => ⁅genValues e (τ (line u)) (.inl i), genValues e (τ (line u)) (.inr i)⁆)
      =ᶠ[𝓝 z.1] fun _ => M i z.2 := by
    filter_upwards [hline.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hz)] with u hu
    exact hM _ hu i
  have h := rightLogDeriv_comp 𝓘(ℝ, E)
    (y := fun q => ⁅genValues e (τ q) (.inl i), genValues e (τ q) (.inr i)⁆) (f := line)
    (q := z.1) hs hline.differentiableAt
  rw [rightLogDeriv_congr 𝓘(ℝ, E) hev, rightLogDeriv_const, hline.fderiv] at h
  exact (DFunLike.congr_fun h v).symm

include hι hM hτs in
/-- The slice directions of a box are sums of handle directions in the kernels. -/
theorem fderiv_eq_sum_handleEmb {z : U × M'} (hz : z ∈ ball 0 δ) (v : U) :
    ∃ p : Fin g → E × E,
      (∀ i, handleMap (chartAdRep 𝓘(ℝ, E)) (genValues e (τ z) (.inl i))
        (genValues e (τ z) (.inr i)) (p i) = 0) ∧
      fderiv ℝ (fun q => ι ∘ genValues e (τ q)) z (v, 0) =
        ∑ i, handleEmb ι (genValues e (τ z)) i (p i) := by
  refine ⟨fun i => (rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (τ q) (.inl i)) z (v, 0),
    rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (τ q) (.inr i)) z (v, 0)),
    fun i => handleMap_velocity_eq_zero e hM hτs hz v i, ?_⟩
  refine (fderiv_rep_tuple hι (fun s => hτs (e.symm (PresentedGroup.of s)) z hz) (v, 0)).trans ?_
  funext s
  rcases s with i | i <;> simp [handleEmb, Finset.sum_apply, Pi.single_apply] <;> rfl

omit [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] in
/-- In a box chart with a bijection of the slice coordinates of a handle with the kernel of its
linearised commutator, all these kernels have the dimension of those coordinates. -/
theorem finrank_ker_handleMap_eq_of_boxChart {k : ℕ}
    {τ : (Fin g → EuclideanSpace ℝ (Fin k)) × M' → (π →* G)}
    (hM : ∀ z ∈ ball 0 δ, ∀ i,
      ⁅genValues e (τ z) (.inl i), genValues e (τ z) (.inr i)⁆ = M i z.2)
    (hτs : ∀ γ, ∀ z ∈ ball 0 δ, ContMDiffAt 𝓘(ℝ, (Fin g → EuclideanSpace ℝ (Fin k)) × M')
      𝓘(ℝ, E) ∞ (fun q => τ q γ) z)
    (hker : ∀ z ∈ ball 0 δ, ∀ i, ∀ p : E × E,
      handleMap (chartAdRep 𝓘(ℝ, E)) (genValues e (τ z) (.inl i)) (genValues e (τ z) (.inr i))
          p = 0 →
        ∃! w : EuclideanSpace ℝ (Fin k),
          (rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (τ q) (.inl i)) z (Pi.single i w, 0),
            rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (τ q) (.inr i)) z (Pi.single i w, 0)) = p)
    {z : (Fin g → EuclideanSpace ℝ (Fin k)) × M'} (hz : z ∈ ball 0 δ) (i : Fin g) :
    finrank ℝ (LinearMap.ker (handleMap (chartAdRep 𝓘(ℝ, E)) (genValues e (τ z) (.inl i))
      (genValues e (τ z) (.inr i)))) = k := by
  let L : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] E × E :=
    ((rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (τ q) (.inl i)) z).toLinearMap.prod
      (rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (τ q) (.inr i)) z).toLinearMap).comp
        ((LinearMap.inl ℝ _ M').comp (LinearMap.single ℝ (fun _ => EuclideanSpace ℝ (Fin k)) i))
  have hL : ∀ w, handleMap (chartAdRep 𝓘(ℝ, E)) (genValues e (τ z) (.inl i))
      (genValues e (τ z) (.inr i)) (L w) = 0 := fun w =>
    handleMap_velocity_eq_zero e hM hτs hz (Pi.single i w) i
  have hinj' : Injective L := fun w w' h =>
    (hker z hz i (L w') (hL w')).unique h rfl
  have hrange : LinearMap.range L = LinearMap.ker (handleMap (chartAdRep 𝓘(ℝ, E))
      (genValues e (τ z) (.inl i)) (genValues e (τ z) (.inr i))) := by
    refine le_antisymm ?_ fun p hp => ?_
    · rintro _ ⟨w, rfl⟩
      exact hL w
    · obtain ⟨w, hw, -⟩ := hker z hz i p hp
      exact ⟨w, hw⟩
  rw [← hrange, ← (LinearEquiv.ofInjective L hinj').finrank_eq, finrank_euclideanSpace_fin]

end Box

/-- A handle is good for the fields: its first value is regular for them and a vector orthogonal
to all their values along its coset of torus translates is a defect. -/
def IsGoodPair (ι : G →* Matrix (Fin N) (Fin N) ℂ) (Λ : Matrix (Fin N) (Fin N) ℂ → E →L[ℝ] E)
    (Bc : E →L[ℝ] E →L[ℝ] ℝ) (a b : G) : Prop :=
  (∀ y, chartAd 𝓘(ℝ, E) a y = y → ∃ w, Λ (ι a) w = y) ∧
  ∀ c, (∀ v, chartAd 𝓘(ℝ, E) a v = v → ∀ k, ι k = NormedSpace.exp (repDeriv ι v) →
      ∀ w, Bc c (Λ (ι (b * k)) w) = 0) →
    ∃ h, chartAd 𝓘(ℝ, E) a h = h ∧ c = h - chartAd 𝓘(ℝ, E) b h

variable (Bc : E →L[ℝ] E →L[ℝ] ℝ)
  (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
  (hsym : ∀ a b : E, Bc a b = Bc b a) (hpos : ∀ x : E, x ≠ 0 → 0 < Bc x x)

omit [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] [LieGroup 𝓘(ℝ, E) ∞ G] in
/-- Every handle has the flows along its two letters among those of a neighbouring pair. -/
theorem exists_letterFlows (hg : 2 ≤ g) (k : Fin g) :
    ∃ qa qb : E → LetterIndex g E,
      (∀ w t (y : Fin g ⊕ Fin g → Matrix (Fin N) (Fin N) ℂ),
        pairFlow (repDeriv (E := E) ι) (fun v M => Λ M v) (qa w).1 t y = update y (.inl k)
          (y (.inl k) * NormedSpace.exp (t • repDeriv (E := E) ι (Λ (y (.inr k)) w)))) ∧
      ∀ w t (y : Fin g ⊕ Fin g → Matrix (Fin N) (Fin N) ℂ),
        pairFlow (repDeriv (E := E) ι) (fun v M => Λ M v) (qb w).1 t y = update y (.inr k)
          (y (.inr k) * NormedSpace.exp (t • repDeriv (E := E) ι (Λ (y (.inl k)) w))) := by
  by_cases h : (k : ℕ) + 1 < g
  · have hne : k ≠ (⟨k + 1, h⟩ : Fin g) := fun hk => by simpa using congrArg Fin.val hk
    refine ⟨fun w => ⟨(⟨(k, ⟨k + 1, h⟩), rfl⟩, 1, w), by simp⟩,
      fun w => ⟨(⟨(k, ⟨k + 1, h⟩), rfl⟩, 0, w), by simp⟩, fun w t y => ?_, fun w t y => ?_⟩ <;>
    · funext s
      simp only [pairFlow, twistFlow, frame, curve, twistBy, pairValues, withPair]
      rcases s with s | s <;> simp [update_apply] <;> grind
  · have hk : (k : ℕ) - 1 < g := by omega
    have hk' : (k : ℕ) = ((k : ℕ) - 1) + 1 := by have := k.2; omega
    have hne : (⟨k - 1, hk⟩ : Fin g) ≠ k := fun h' => by
      have := congrArg Fin.val h'
      simp only at this
      omega
    refine ⟨fun w => ⟨(⟨(⟨k - 1, hk⟩, k), hk'⟩, 3, w), by simp⟩,
      fun w => ⟨(⟨(⟨k - 1, hk⟩, k), hk'⟩, 2, w), by simp⟩, fun w t y => ?_, fun w t y => ?_⟩ <;>
    · funext s
      simp only [pairFlow, twistFlow, frame, curve, twistBy, pairValues, withPair]
      rcases s with s | s <;> simp [update_apply] <;> grind

include hι hinj hB hsym hpos hΛa hΛ in
/-- **A good handle gives its directions.** -/
theorem handleEmb_mem_letterSpan (hg : 2 ≤ g) {x : Fin g ⊕ Fin g → G} {k : Fin g}
    (hgood : IsGoodPair ι Λ Bc (x (.inl k)) (x (.inr k))) {p : E × E}
    (hp : handleMap (chartAdRep 𝓘(ℝ, E)) (x (.inl k)) (x (.inr k)) p = 0) :
    handleEmb ι x k p ∈ Submodule.span ℝ (range fun q =>
      carriedVelocity (fun a : LetterIndex g E => pairFlow (repDeriv (E := E) ι)
        (fun v M => Λ M v) a.1) q (ι ∘ x)) := by
  obtain ⟨qa, qb, hqa, hqb⟩ := exists_letterFlows (ι := ι) (Λ := Λ) hg k
  exact mem_reach_of_good
    (φ := fun q : LetterIndex g E => pairFlow (repDeriv (E := E) ι) (fun v M => Λ M v) q.1)
    hι hinj Bc hB hsym hpos hΛa hΛ
    (ka := Sum.inl k) (kb := Sum.inr k) (by simp) hqa hqb (x := ι ∘ x) rfl rfl hgood.1 hgood.2
    (ξ := p.1) (η := p.2) hp

include hι hinj hB hsym hpos hΛa hΛ in
/-- **Detectors of good handles.**  An analytic function that is not zero at a tuple with a good
generic handle, off whose zeros the flows of the letters of the handle carry as many independent
vectors as that handle has directions keeping its commutator. -/
theorem exists_goodHandle_detector (hg : 2 ≤ g) {x : Fin g ⊕ Fin g → G} {k : Fin g}
    (hgood : IsGoodPair ι Λ Bc (x (.inl k)) (x (.inr k))) :
    ∃ (qa qb : E → LetterIndex g E) (d : (Fin g ⊕ Fin g → Matrix (Fin N) (Fin N) ℂ) → ℝ),
      AnalyticOnNhd ℝ d univ ∧ d (ι ∘ x) ≠ 0 ∧
      (∀ w t (y : Fin g ⊕ Fin g → Matrix (Fin N) (Fin N) ℂ),
        pairFlow (repDeriv (E := E) ι) (fun v M => Λ M v) (qa w).1 t y = update y (.inl k)
          (y (.inl k) * NormedSpace.exp (t • repDeriv (E := E) ι (Λ (y (.inr k)) w)))) ∧
      (∀ w t (y : Fin g ⊕ Fin g → Matrix (Fin N) (Fin N) ℂ),
        pairFlow (repDeriv (E := E) ι) (fun v M => Λ M v) (qb w).1 t y = update y (.inr k)
          (y (.inr k) * NormedSpace.exp (t • repDeriv (E := E) ι (Λ (y (.inl k)) w)))) ∧
      ∀ y, d y ≠ 0 → finrank ℝ (LinearMap.ker (handleMap (chartAdRep 𝓘(ℝ, E))
        (x (.inl k)) (x (.inr k)))) ≤
          finrank ℝ (Submodule.span ℝ (range fun q => carriedVelocity (fun a : E ⊕ E =>
            pairFlow (repDeriv (E := E) ι) (fun v M => Λ M v) (Sum.elim qa qb a).1) q y)) := by
  obtain ⟨qa, qb, hqa, hqb⟩ := exists_letterFlows (ι := ι) (Λ := Λ) hg k
  refine ⟨qa, qb, ?_⟩
  set flow : E ⊕ E → ℝ → _ → _ :=
    fun a => pairFlow (repDeriv (E := E) ι) (fun v M => Λ M v) (Sum.elim qa qb a).1 with hflow
  let gen : List ((E ⊕ E) × ℝ) × (E ⊕ E) → (Fin g ⊕ Fin g → Matrix (Fin N) (Fin N) ℂ) →
      (Fin g ⊕ Fin g → Matrix (Fin N) (Fin N) ℂ) := carriedVelocity flow
  set K := LinearMap.ker (handleMap (chartAdRep 𝓘(ℝ, E)) (x (.inl k)) (x (.inr k)))
  have hle : K.map (handleEmb ι x k) ≤ Submodule.span ℝ (range fun q => gen q (ι ∘ x)) := by
    rintro _ ⟨p, hp, rfl⟩
    exact mem_reach_of_good (φ := flow) hι hinj Bc hB hsym hpos
      hΛa hΛ (ka := Sum.inl k) (kb := Sum.inr k) (qa := Sum.inl) (qb := Sum.inr) (by simp) hqa hqb
      (x := ι ∘ x) rfl rfl hgood.1 hgood.2 (ξ := p.1) (η := p.2) hp
  obtain ⟨σ, a, -, hspan, hli⟩ := exists_linearIndependent' ℝ fun q => gen q (ι ∘ x)
  let e' := Basis.span hli
  have : Fintype σ := FiniteDimensional.fintypeBasisIndex e'
  have hK : finrank ℝ K ≤ Fintype.card σ := by
    rw [(Submodule.equivMapOfInjective _ (injective_handleEmb hι hinj x k) K).finrank_eq,
      ← finrank_eq_card_basis e', hspan]
    exact Submodule.finrank_mono hle
  obtain ⟨L, hL⟩ := (Fintype.linearCombination ℝ fun i => gen (a i) (ι ∘ x)
    ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2
      (linearIndependent_iff_injective_fintypeLinearCombination.1 hli))
  classical
  refine ⟨fun y => (Pi.basisFun ℝ σ).det fun i => L (gen (a i) y), fun y _ => ?_, ?_, hqa, hqb,
    fun y hy => hK.trans ?_⟩
  · exact analyticAt_basis_det _ fun i =>
      ((LinearMap.toContinuousLinearMap L).analyticAt _).comp
        (analyticOnNhd_gen (φ := flow) (fun c =>
          analyticOnNhd_pairFlow (fun v M _ => ((ContinuousLinearMap.apply ℝ E v).analyticAt
            _).comp (hΛa M (mem_univ M))) _) (a i) y (mem_univ y))
  · have h : (fun i => L (gen (a i) (ι ∘ x))) = ⇑(Pi.basisFun ℝ σ) := funext fun i => by
      have h1 := LinearMap.congr_fun hL (Pi.single i 1)
      simpa [Fintype.linearCombination_apply_single] using h1
    simp only [h]
    rw [Basis.det_self]
    exact one_ne_zero
  · have hind : LinearIndependent ℝ fun i => gen (a i) y :=
      LinearIndependent.of_comp L ((Module.Basis.is_basis_iff_det _).2 (Ne.isUnit hy)).1
    rw [← finrank_span_eq_card hind]
    exact Submodule.finrank_mono (Submodule.span_mono
      (by rintro _ ⟨i, rfl⟩; exact ⟨a i, rfl⟩))

section Main

variable {U M' : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [FiniteDimensional ℝ U] [NormedAddCommGroup M'] [NormedSpace ℝ M'] [FiniteDimensional ℝ M']
  {δ : ℝ} {τ : U × M' → (π →* G)} {M : Fin g → M' → G}
  {W : Set (Fin g ⊕ Fin g → Matrix (Fin N) (Fin N) ℂ)}
  {χ : (Fin g ⊕ Fin g → Matrix (Fin N) (Fin N) ℂ) → U × M'}
  (hM : ∀ z ∈ ball 0 δ, ∀ i, ⁅genValues e (τ z) (.inl i), genValues e (τ z) (.inr i)⁆ = M i z.2)
  (hτs : ∀ γ, ∀ z ∈ ball 0 δ, ContMDiffAt 𝓘(ℝ, U × M') 𝓘(ℝ, E) ∞ (fun q => τ q γ) z)
  {P : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] (j : P →* G)
  [DiscreteTopology j.ker] {c : G → G → P} (hc : Continuous fun x : G × G => c x.1 x.2)
  (hjc : ∀ a b, j (c a b) = ⁅a, b⁆)
  (hb : IsBox (range fun ψ : π →* G =>
    ι ∘ genValues e ψ) (liftValues ι c)
    (fun z => ι ∘ genValues e (τ z)) χ W (ball 0 δ) (ball 0 δ))

include hι hinj hB hsym hpos hΛa hΛ hM hτs in
omit hunit [FiniteDimensional ℝ U] [FiniteDimensional ℝ M'] in
/-- **Good handles give the slice directions.** -/
theorem fderiv_mem_letterSpan (hg : 2 ≤ g) {z : U × M'} (hz : z ∈ ball 0 δ)
    (hgood : ∀ k, IsGoodPair ι Λ Bc (genValues e (τ z) (.inl k)) (genValues e (τ z) (.inr k)))
    (v : U) :
    fderiv ℝ (fun q => ι ∘ genValues e (τ q)) z (v, 0) ∈ Submodule.span ℝ (range fun q =>
      carriedVelocity (fun a : LetterIndex g E => pairFlow (repDeriv (E := E) ι)
        (fun v M => Λ M v) a.1) q (ι ∘ genValues e (τ z))) := by
  obtain ⟨p, hp, hsum⟩ := fderiv_eq_sum_handleEmb hι e hM hτs hz v
  rw [hsum]
  exact Submodule.sum_mem _ fun k _ =>
    handleEmb_mem_letterSpan hι hinj hΛa hΛ Bc hB hsym hpos hg (hgood k) (hp k)

include hι hinj hunit hB hsym hpos hΛa hΛ hM hτs hc hjc hb in
/-- **Full points on the orbits of good handles.**  In a box whose handle kernels have the
dimension `n`, a point whose slice has a full point is full when for each handle the closure of
its orbit has a tuple at which that handle is good and has a kernel of dimension at least `n`. -/
theorem isFullAt_of_forall_good_handle (hg : 2 ≤ g) {n : ℕ}
    (hdim : ∀ z ∈ ball 0 δ, ∀ i, finrank ℝ (LinearMap.ker (handleMap (chartAdRep 𝓘(ℝ, E))
      (genValues e (τ z) (.inl i)) (genValues e (τ z) (.inr i)))) ≤ n)
    {z : U × M'} (hz : z ∈ ball 0 δ)
    (hex : ∃ u ∈ ball (0 : U) δ, IsFullAt (pairFlow (repDeriv (E := E) ι) fun v M => Λ M v)
      (range fun ψ : π →* G => ι ∘ genValues e ψ) (ι ∘ genValues e (τ (u, z.2))))
    (hreach : ∀ k, ∃ y : Fin g ⊕ Fin g → G,
      ι ∘ y ∈ closure (range fun w : List (({p : Fin g × Fin g // (p.2 : ℕ) = p.1 + 1} ×
          (Fin 5 × E)) × ℝ) =>
        w.foldr (fun q y => pairFlow (repDeriv (E := E) ι) (fun v M => Λ M v) q.1 q.2 y)
          (ι ∘ genValues e (τ z))) ∧
      IsGoodPair ι Λ Bc (y (.inl k)) (y (.inr k)) ∧
      n ≤ finrank ℝ (LinearMap.ker
        (handleMap (chartAdRep 𝓘(ℝ, E)) (y (.inl k)) (y (.inr k))))) :
    IsFullAt (pairFlow (repDeriv (E := E) ι) fun v M => Λ M v)
      (range fun ψ : π →* G => ι ∘ genValues e ψ) (ι ∘ genValues e (τ z)) := by
  choose y hy hgood hn using hreach
  choose qa qb d hda hd0 hqa hqb hdim' using fun k =>
    exists_goodHandle_detector hι hinj hΛa hΛ Bc hB hsym hpos hg (hgood k)
  set flow := pairFlow (g := g) (repDeriv (E := E) ι) fun v M => Λ M v with hflow
  have hφ : ∀ i, AnalyticOnNhd ℝ
      (fun r : ℝ × (Fin g ⊕ Fin g → Matrix (Fin N) (Fin N) ℂ) => flow i r.1 r.2) univ :=
    analyticOnNhd_pairFlow fun v M _ =>
      ((ContinuousLinearMap.apply ℝ E v).analyticAt _).comp (hΛa M (mem_univ M))
  have h0 : ∀ i x, flow i 0 x = x := pairFlow_zero
  have hinv : ∀ i t x, flow i (-t) (flow i t x) = x :=
    pairFlow_neg_pairFlow (star_repDeriv hι hinj hunit)
  have hH := pairFlow_mem_range hι hinj hunit e hΛ
  have hF := fun q : LetterIndex g E => liftValues_letterFlow hι hinj hunit e hΛa hΛ j hc hjc q
  have hball : ball (0 : U) δ ×ˢ ball (0 : M') δ = ball (0 : U × M') δ := ball_prod_same _ _ _
  refine isFullAt_of_detectors hφ h0 hinv hH Subtype.val hF hb (hball.symm ▸ hz) hex Finset.univ
    (c := d) (fun k _ => hda k) (fun k _ => ?_) fun z' hz' hdz v => ?_
  · obtain ⟨_, hw, w, rfl⟩ := mem_closure_iff_nhds.1 (hy k) {x | d k x ≠ 0}
      ((hda k _ (mem_univ _)).continuousAt.eventually_ne (hd0 k))
    exact ⟨w, hw⟩
  have hzb : z' ∈ ball (0 : U × M') δ := hball ▸ hz'
  obtain ⟨p, hp, hsum⟩ := fderiv_eq_sum_handleEmb hι e hM hτs hzb v
  rw [hsum]
  refine Submodule.sum_mem _ fun k _ => ?_
  set x : Fin g ⊕ Fin g → Matrix (Fin N) (Fin N) ℂ := ι ∘ genValues e (τ z') with hxdef
  set φk : E ⊕ E → ℝ → _ → _ := fun a => flow (Sum.elim (qa k) (qb k) a).1 with hφk
  set K := LinearMap.ker (handleMap (chartAdRep 𝓘(ℝ, E)) (genValues e (τ z') (.inl k))
    (genValues e (τ z') (.inr k)))
  set S := Submodule.span ℝ (range fun q => carriedVelocity φk q x)
  suffices hSK : S ≤ K.map (handleEmb ι (genValues e (τ z')) k) by
    have heq : S = K.map (handleEmb ι (genValues e (τ z')) k) :=
      Submodule.eq_of_le_of_finrank_le hSK <| by
        rw [← (Submodule.equivMapOfInjective _ (injective_handleEmb hι hinj _ k) K).finrank_eq]
        exact ((hdim _ hzb k).trans (hn k)).trans (hdim' k x (hdz k (Finset.mem_univ k)))
    exact span_carriedVelocity_comp_le (fun q : LetterIndex g E => flow q.1)
      (Sum.elim (qa k) (qb k)) x
      (heq ▸ (Submodule.mem_map_of_mem (hp k)) : handleEmb ι (genValues e (τ z')) k (p k) ∈ S)
  refine Submodule.span_le.2 ?_
  rintro _ ⟨q, rfl⟩
  obtain ⟨hd, hd0', hmove⟩ := hasDerivAt_segment (φ := φk) (fun a => hφ _) (fun a => h0 _)
    (fun a => hinv _) q x
  set C : ℝ → Fin g ⊕ Fin g → Matrix (Fin N) (Fin N) ℂ := fun t =>
    (q.1.reverse.map fun a => (a.1, -a.2)).foldr (fun a y => φk a.1 a.2 y)
      (φk q.2 t (q.1.foldr (fun a y => φk a.1 a.2 y) x)) with hC
  have hx : x ∈ (range fun ψ : π →* G => ι ∘ genValues e ψ) ∩ W := hb.mapsTo hz'
  have hCH : ∀ t, C t ∈ range fun ψ : π →* G => ι ∘ genValues e ψ := fun t => by
    rw [hC]; beta_reduce; rw [hmove t]
    exact move_mem_of_forall (φ := φk) (fun a t => hH _ t) hx.1 _
  have hCW : ∀ᶠ t in 𝓝 (0 : ℝ), C t ∈ W :=
    hd.continuousAt.preimage_mem_nhds ((show C 0 = x from hd0') ▸ hb.isOpen_source.mem_nhds hx.2)
  have hvel := hb.fderiv_fderiv_curve hx hd.differentiableAt hd0' (.of_forall hCH)
  rw [hd.deriv, hxdef, hb.left_inv z' hz'] at hvel
  have hsnd : (fderiv ℝ χ x (deriv C 0)).2 = 0 := by
    have h1 : HasDerivAt (fun t => (χ (C t)).2) (fderiv ℝ χ x (deriv C 0)).2 0 :=
      HasFDerivAt.comp_hasDerivAt (l := fun v => (χ v).2)
        (l' := (ContinuousLinearMap.snd ℝ U M').comp (fderiv ℝ χ x)) 0
        (by rw [hC]; beta_reduce; rw [hd0']
            exact (hb.analyticOn_symm x hx.2).differentiableAt.hasFDerivAt.snd)
        hd.differentiableAt.hasDerivAt
    refine h1.unique ((hasDerivAt_const (0 : ℝ) (χ x).2).congr_of_eventuallyEq ?_)
    filter_upwards [hCW] with t ht
    refine hb.snd_eq _ ⟨hCH t, ht⟩ x hx ?_
    rw [hC]; beta_reduce; rw [hmove t]
    exact move_invariant (φ := φk) (fun a t => hH _ t) (fun a t => hF _ t) hx.1 _
  rw [hd.deriv] at hsnd
  set v' := fderiv ℝ χ x _ with hv'
  rw [show v' = (v'.1, 0) from Prod.ext rfl hsnd] at hvel
  obtain ⟨p', hp', hsum'⟩ := fderiv_eq_sum_handleEmb hι e hM hτs hzb v'.1
  rw [hsum'] at hvel
  refine ⟨p' k, hp' k, ?_⟩
  rw [hxdef]
  beta_reduce
  rw [← hvel]
  have hzero : ∀ (w : List ((E ⊕ E) × ℝ)) (y : Fin g ⊕ Fin g → Matrix (Fin N) (Fin N) ℂ)
      (s : Fin g ⊕ Fin g), s ≠ .inl k → s ≠ .inr k →
      w.foldr (fun a y => φk a.1 a.2 y) y s = y s := by
    intro w y s hs1 hs2
    induction w with
    | nil => rfl
    | cons a w ih =>
      rw [List.foldr_cons]
      rcases a.1 with u | u
      · simp [φk, hqa, update_of_ne hs1, ih]
      · simp [φk, hqb, update_of_ne hs2, ih]
  funext s
  by_cases hs : s = .inl k ∨ s = .inr k
  · rcases hs with rfl | rfl <;> simp [handleEmb, Finset.sum_apply, Pi.single_apply]
  · push Not at hs
    have h1 : deriv C 0 s = 0 := by
      have h2 : HasDerivAt (fun t => C t s) (deriv C 0 s) 0 :=
        hasDerivAt_pi.1 hd.differentiableAt.hasDerivAt s
      refine h2.unique
        ((hasDerivAt_const (0 : ℝ) (x s)).congr_of_eventuallyEq (.of_forall fun t => ?_))
      rw [hC]; beta_reduce; rw [hmove t]
      exact hzero _ _ s hs.1 hs.2
    rw [hd.deriv, ← hvel] at h1
    rw [h1]
    simp [handleEmb, hs.1, hs.2]

end Main

end Goldman.CompactErgodicity.Orbit
