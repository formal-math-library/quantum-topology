import Canon.Bridge.Proofs.HigherBord.Smoothing.Partition
import Canon.CobordismGeneral.FramedFunctions.Proofs.Euclidean.Setting

/-!
# Small changes from a family of perturbations

A family of functions on the variables and a space of coefficients, zero at the coefficient zero
and outside a compact part of the domain, gives changes of a Euclidean family by letting the
coefficient be a continuous function of the parameter.  When the coefficients are small such a
change is small, keeps an open condition on the jets at the points of a compact set and creates
no critical point on a compact set without one, uniformly in the function of the parameter.

## Main results

* `CobordismGeneral.FramedFunctions.Euclidean.eventually_forall_perturbation`: what small
  coefficients keep.
* `CobordismGeneral.FramedFunctions.Euclidean.exists_forall_isSmallChange`: the bound on the
  coefficients.
-/

open Set Filter Canon.Bordism
open scoped Topology

noncomputable section

namespace CobordismGeneral.FramedFunctions.Euclidean

variable {n l : ℕ} {f : Point n l → ℝ} {ω : Label n l} {U : Set (Point n l)}
  {O : Set (stdSimplex ℝ (Fin (l + 1)))}

/-- The change of a family by perturbations with coefficients depending on the parameter. -/
def perturbation {A : Type} (g : (Fin n → ℝ) × (stdSimplex ℝ (Fin (l + 1)) × A) → ℝ)
    (C : stdSimplex ℝ (Fin (l + 1)) → A) : Point n l → ℝ :=
  fun q ↦ g (q.1, (q.2, C q.2))

/-- At a zero coefficient the derivatives of the family with the perturbation added are those of
the family. -/
theorem fibreDeriv_add_perturbation_zero {A : Type} [Zero A]
    {g : (Fin n → ℝ) × (stdSimplex ℝ (Fin (l + 1)) × A) → ℝ} (hg0 : ∀ e p, g (e, (p, 0)) = 0)
    (q : Point n l) :
    fibreDeriv ((fun p ↦ f (p.1, p.2.1)) + g) (q.1, (q.2, 0)) = fibreDeriv f q ∧
    fibreDeriv (fibreDeriv ((fun p ↦ f (p.1, p.2.1)) + g)) (q.1, (q.2, 0)) =
      fibreDeriv (fibreDeriv f) q ∧
    fibreDeriv (fibreDeriv (fibreDeriv ((fun p ↦ f (p.1, p.2.1)) + g))) (q.1, (q.2, 0)) =
      fibreDeriv (fibreDeriv (fibreDeriv f)) q := by
  set F : (Fin n → ℝ) × (stdSimplex ℝ (Fin (l + 1)) × A) → ℝ :=
    (fun p ↦ f (p.1, p.2.1)) + g with hF
  have hzero : ∀ q : Point n l, fibreDeriv F (q.1, (q.2, 0)) = fibreDeriv f q := fun q ↦ by
    simp [fibreDeriv, hF, hg0]
  have hzero₂ : ∀ q : Point n l,
      fibreDeriv (fibreDeriv F) (q.1, (q.2, 0)) = fibreDeriv (fibreDeriv f) q := fun q ↦ by
    change fderiv ℝ (fun e ↦ fibreDeriv F (e, (q.2, 0))) q.1 = _
    rw [funext fun e ↦ hzero (e, q.2)]
    rfl
  refine ⟨hzero q, hzero₂ q, ?_⟩
  change fderiv ℝ (fun e ↦ fibreDeriv (fibreDeriv F) (e, (q.2, 0))) q.1 = _
  rw [funext fun e ↦ hzero₂ (e, q.2)]
  rfl

set_option maxSynthPendingDepth 3 in
/-- **The open conditions near the zero coefficient.** For all small coefficients the perturbation
and its derivative are small on given compact sets, an open condition on the jets holds on one of
them and another has no critical point. -/
theorem eventually_forall_perturbation (hs : IsSetting f ω U O)
    {A : Type} [NormedAddCommGroup A]
    {g : (Fin n → ℝ) × (stdSimplex ℝ (Fin (l + 1)) × A) → ℝ}
    (hg : IsSmoothAlongFibres g univ) (hg0 : ∀ e p, g (e, (p, 0)) = 0)
    {Z : Set (Point n l)} (hZ : IsCompact Z) (hZU : Z ⊆ U)
    {W : Set (Point n l × FlagJet n)} (hW : IsOpen W)
    {D : Set (Point n l)} (hD : IsCompact D) (hDU : D ⊆ U)
    (hfW : ∀ q ∈ D, (q, jetAt f ω q) ∈ W)
    {S : Set (Point n l)} (hS : IsCompact S) (hSU : S ⊆ U) (hfS : ∀ q ∈ S, fibreDeriv f q ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c in 𝓝 (0 : A), ∀ q ∈ Z ∪ S ∪ D,
      (|g (q.1, (q.2, c))| ≤ ε ∧ ‖fibreDeriv g (q.1, (q.2, c))‖ ≤ ε) ∧
      (q ∈ D → (q, (fibreDeriv (fibreDeriv ((fun p ↦ f (p.1, p.2.1)) + g)) (q.1, (q.2, c)),
        fibreDeriv (fibreDeriv (fibreDeriv ((fun p ↦ f (p.1, p.2.1)) + g))) (q.1, (q.2, c)),
        ω q)) ∈ W) ∧
      (q ∈ S → fibreDeriv ((fun p ↦ f (p.1, p.2.1)) + g) (q.1, (q.2, c)) ≠ 0) := by
  set U' : Set ((Fin n → ℝ) × (stdSimplex ℝ (Fin (l + 1)) × A)) := {p | (p.1, p.2.1) ∈ U}
  have hU' : IsOpen U' := hs.isOpen.preimage (by fun_prop)
  set F : (Fin n → ℝ) × (stdSimplex ℝ (Fin (l + 1)) × A) → ℝ :=
    (fun p ↦ f (p.1, p.2.1)) + g
  have hFs : IsSmoothAlongFibres F U' :=
    (hs.smooth.pullback continuous_fst).add (hg.mono (subset_univ _))
  have hF₁ := hFs.fibreDeriv hU'
  have hF₂ := hF₁.fibreDeriv hU'
  have hF₃ := hF₂.fibreDeriv hU'
  have hzero := fibreDeriv_add_perturbation_zero (f := f) hg0
  let J : (Point n l × A) → Point n l × FlagJet n := fun y ↦
    (y.1, (fibreDeriv (fibreDeriv F) (y.1.1, (y.1.2, y.2)),
      fibreDeriv (fibreDeriv (fibreDeriv F)) (y.1.1, (y.1.2, y.2)), ω y.1))
  have hι : ∀ y : Point n l × A,
      ContinuousAt (fun y : Point n l × A ↦ (y.1.1, (y.1.2, y.2))) y := fun y ↦
    (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)).continuousAt
  have hcontF : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
      {k : (Fin n → ℝ) × (stdSimplex ℝ (Fin (l + 1)) × A) → G}, IsSmoothAlongFibres k U' →
      ∀ q ∈ U, ContinuousAt (fun y : Point n l × A ↦ k (y.1.1, (y.1.2, y.2))) (q, 0) :=
    fun {G _ _ k} hk q hq ↦ ContinuousAt.comp (x := (q, (0 : A)))
      (hk.continuousOn.continuousAt (hU'.mem_nhds (show (q.1, (q.2, (0 : A))) ∈ U' from hq)))
        (hι (q, 0))
  have hcontg : ∀ q : Point n l,
      ContinuousAt (fun y : Point n l × A ↦ g (y.1.1, (y.1.2, y.2))) (q, 0) ∧
      ContinuousAt (fun y : Point n l × A ↦ fibreDeriv g (y.1.1, (y.1.2, y.2))) (q, 0) := fun q ↦
    ⟨((continuousOn_univ.1 hg.continuousOn).comp (by fun_prop)).continuousAt,
      ((continuousOn_univ.1 (hg.fibreDeriv isOpen_univ).continuousOn).comp
        (by fun_prop)).continuousAt⟩
  refine ((hZ.union hS).union hD).eventually_forall_of_forall_eventually
    (P := fun c q ↦ (|g (q.1, (q.2, c))| ≤ ε ∧ ‖fibreDeriv g (q.1, (q.2, c))‖ ≤ ε) ∧
      (q ∈ D → J (q, c) ∈ W) ∧
      (q ∈ S → fibreDeriv F (q.1, (q.2, c)) ≠ 0)) fun q hq ↦ ?_
  have hqU : q ∈ U := hq.elim (fun h ↦ h.elim (fun h ↦ hZU h) (hSU ·)) (hDU ·)
  have hsmall : ∀ᶠ y : Point n l × A in 𝓝 (q, 0),
      |g (y.1.1, (y.1.2, y.2))| ≤ ε ∧ ‖fibreDeriv g (y.1.1, (y.1.2, y.2))‖ ≤ ε := by
    have hg1 : fibreDeriv g (q.1, (q.2, (0 : A))) = 0 := by simp [fibreDeriv, hg0]
    refine Eventually.and ((Filter.Tendsto.eventually_le_const hε ?_))
      (Filter.Tendsto.eventually_le_const hε ?_)
    · simpa [hg0] using (hcontg q).1.abs.tendsto
    · simpa [hg1] using (hcontg q).2.norm.tendsto
  have hd := hcontF hF₁ q hqU
  have hjets : ∀ᶠ y : Point n l × A in 𝓝 (q, 0), y.1 ∈ D → J y ∈ W := by
    by_cases hqD : q ∈ D
    · have hJ : ContinuousAt J (q, 0) := continuousAt_fst.prodMk
        ((hcontF hF₂ q hqU).prodMk ((hcontF hF₃ q hqU).prodMk
          ((hs.continuous_label.continuousAt (hs.isOpen.mem_nhds hqU)).comp continuousAt_fst)))
      have hmem : J (q, 0) ∈ W := by
        simpa [J, F, (hzero q).2.1, (hzero q).2.2, jetAt] using hfW q hqD
      exact (hJ.eventually_mem (hW.mem_nhds hmem)).mono fun y hy _ ↦ hy
    · exact (continuousAt_fst.eventually_mem
        (hD.isClosed.isOpen_compl.mem_nhds (show (q, (0 : A)).1 ∈ Dᶜ from hqD))).mono
        fun y hy h ↦ absurd h hy
  have hne : ∀ᶠ y : Point n l × A in 𝓝 (q, 0),
      y.1 ∈ S → fibreDeriv F (y.1.1, (y.1.2, y.2)) ≠ 0 := by
    by_cases hqS : q ∈ S
    · exact (hd.eventually_ne (by rw [(hzero q).1]; exact hfS q hqS)).mono fun y hy _ ↦ hy
    · exact (continuousAt_fst.eventually_mem
        (hS.isClosed.isOpen_compl.mem_nhds (show (q, (0 : A)).1 ∈ Sᶜ from hqS))).mono
        fun y hy h ↦ absurd h hy
  have hswap : Tendsto (fun z : A × Point n l ↦ (z.2, z.1)) (𝓝 (0, q)) (𝓝 (q, 0)) :=
    continuous_swap.tendsto _
  exact hswap.eventually (hsmall.and (hjets.and hne))

set_option maxSynthPendingDepth 3 in
/-- **A bound on the coefficients.** Below it every continuous choice of coefficients gives a
change which is small, keeps an open condition on the jets at the points of a compact set and
creates no critical point on a compact set without one. -/
theorem exists_forall_isSmallChange (hs : IsSetting f ω U O)
    {A : Type} [NormedAddCommGroup A]
    {g : (Fin n → ℝ) × (stdSimplex ℝ (Fin (l + 1)) × A) → ℝ}
    (hg : IsSmoothAlongFibres g univ) (hg0 : ∀ e p, g (e, (p, 0)) = 0)
    {Z : Set (Point n l)} (hZ : IsCompact Z) (hZU : Z ⊆ U ∩ Prod.snd ⁻¹' O)
    (hgZ : ∀ q ∉ Z, ∀ c, g (q.1, (q.2, c)) = 0)
    {W : Set (Point n l × FlagJet n)} (hW : IsOpen W)
    {D : Set (Point n l)} (hD : IsCompact D) (hDU : D ⊆ U)
    (hfW : ∀ q ∈ D, (q, jetAt f ω q) ∈ W)
    {S : Set (Point n l)} (hS : IsCompact S) (hSU : S ⊆ U) (hfS : ∀ q ∈ S, fibreDeriv f q ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ C : C(stdSimplex ℝ (Fin (l + 1)), A), (∀ p, ‖C p‖ ≤ η) →
      IsSmallChange U O (perturbation g C) 0 ε ∧ (∀ q ∉ Z, perturbation g C q = 0) ∧
      (∀ q ∈ D, (q, jetAt (f + perturbation g C) ω q) ∈ W) ∧
      ∀ q ∈ S, fibreDeriv (f + perturbation g C) q ≠ 0 := by
  set F : (Fin n → ℝ) × (stdSimplex ℝ (Fin (l + 1)) × A) → ℝ :=
    (fun p ↦ f (p.1, p.2.1)) + g
  have hev := eventually_forall_perturbation hs hg hg0 hZ (fun q hq ↦ (hZU hq).1) hW hD hDU hfW hS
    hSU hfS hε
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨r / 2, half_pos hr, fun C hC ↦ ?_⟩
  have hCr : ∀ p, dist (C p) 0 < r := fun p ↦ by
    rw [dist_zero_right]
    linarith [hC p]
  have hhs : IsSmoothAlongFibres (perturbation g C) univ :=
    hg.pullback (g := fun p ↦ (p, C p)) (continuous_id.prodMk C.continuous)
  have hoff : ∀ q ∉ Z, perturbation g C =ᶠ[𝓝 q] 0 := fun q hq ↦
    (hZ.isClosed.isOpen_compl.eventually_mem hq).mono fun p hp ↦ hgZ p hp _
  have hderiv : ∀ q, fibreDeriv (f + perturbation g C) q = fibreDeriv F (q.1, (q.2, C q.2)) :=
    fun q ↦ rfl
  refine ⟨⟨hhs, continuous_const, ⟨Z, hZ, hZU, fun q hq ↦ ⟨hgZ q hq _, rfl⟩⟩, fun q ↦ ?_⟩,
    fun q hq ↦ hgZ q hq _, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · by_cases hq : q ∈ Z
    · exact (hball (hCr q.2) q (.inl (.inl hq))).1
    · have he : (fun e ↦ perturbation g C (e, q.2)) =ᶠ[𝓝 q.1] fun _ ↦ 0 :=
        ((Continuous.prodMk_left q.2).tendsto q.1).eventually (hoff q hq)
      have h₀ : fibreDeriv (perturbation g C) q = 0 := by
        rw [fibreDeriv, he.fderiv_eq]
        simp
      rw [h₀]
      simp [(hoff q hq).eq_of_nhds, hε.le]
  · exact (hball (hCr q.2) q (.inr hq)).2.1 hq
  · rw [hderiv]
    exact (hball (hCr q.2) q (.inl (.inr hq))).2.2 hq

end CobordismGeneral.FramedFunctions.Euclidean
