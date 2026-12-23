/-
The top of the cones of a cut family.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.ConeTrivialEnd
import Canon.InstantonFloer.Closed.Proofs.Casson.CutSlab
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.WordDegree.Quaternion

/-!
# The top of the cones of a cut family

The last maps of the cones of a cut family, for two-forms in the tube over the disc whose mass is
`-1` times parallel functions, pair with parallel functions as these functions do.  So the cones
are exact if the functions take every imaginary value at a point, and at the trivial connection,
where the functions are constants, the block at the top is minus the identity.

## Main results

* `FarTopology.InstantonClosed.Casson.CollarLayers.exists_cutProfile`: the profile of the cut.
* `FarTopology.InstantonClosed.Casson.CollarLayers.exists_cutTop`: exactness and the trivial end.
-/

open Set Filter Topology Metric MeasureTheory InstantonFloer.Closed Canon.CassonHeegaard
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Casson

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

namespace CollarLayers

variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M] {g : ℕ} (C : CollarLayers o g)

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
/-- **The profile of a cut**: a function of the height which is one about `[a₂, b₂]` and
supported between `a₁` and `b₁`. -/
theorem exists_cutProfile {a₁ a₂ b₂ b₁ : ℝ} (h₁ : a₁ < a₂) (h₂ : b₂ < b₁) :
    ∃ (χ : M → ℝ) (ψ : ℝ → ℝ), ContMDiff (𝓡 3) 𝓘(ℝ) ∞ χ ∧ ContDiff ℝ ∞ ψ ∧
      (∀ p t, χ (C.collar (p, t)) = ψ t) ∧
      (∀ x ∈ C.heights (Icc a₂ b₂), χ =ᶠ[𝓝 x] fun _ => 1) ∧
      tsupport χ ⊆ C.heights (Ioo a₁ b₁) := by
  obtain ⟨l, hal, hla⟩ := exists_between h₁
  obtain ⟨l', hll, hl'a⟩ := exists_between hla
  obtain ⟨r, hbr, hrb⟩ := exists_between h₂
  obtain ⟨r', hbr', hr'r⟩ := exists_between hbr
  set ψ : ℝ → ℝ := fun t =>
    Real.smoothTransition ((t - l) / (l' - l)) * Real.smoothTransition ((r - t) / (r - r'))
  have hψ : ContDiff ℝ ∞ ψ :=
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  have hsupp : Function.support ψ ⊆ Icc l r := fun t ht => by
    simp only [ψ, Function.mem_support, ne_eq, mul_eq_zero, not_or] at ht
    refine ⟨le_of_not_gt fun h => ht.1 (Real.smoothTransition.zero_of_nonpos ?_),
      le_of_not_gt fun h => ht.2 (Real.smoothTransition.zero_of_nonpos ?_)⟩
    · exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    · exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  obtain ⟨χ, hχ, hval, hχs⟩ := C.exists_heightProfile hψ hsupp
  refine ⟨χ, ψ, hχ, hψ, hval, fun x hx => ?_,
    hχs.trans (image_mono (prod_mono subset_rfl (Icc_subset_Ioo hal hrb)))⟩
  filter_upwards [(C.isOpen_heights (isOpen_Ioo (a := l') (b := r'))).mem_nhds
    (image_mono (prod_mono subset_rfl (Icc_subset_Ioo hl'a hbr')) hx)] with y hy
  obtain ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩ := hy
  rw [hval]
  show ψ t = 1
  simp only [ψ]
  rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, one_mul] <;>
    rw [le_div_iff₀ (by linarith)] <;> linarith [ht.1, ht.2]

variable {e : OrientedFrame (-o)} [ConnectedSpace M] {Q : Type*} {F₁ F₂ : Type*}
  [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁] [NormedAddCommGroup F₂]
  [InnerProductSpace ℝ F₂]

/-- **The top of the cones of a cut family.**  The two-forms `β` in the tube over the disc have
the density `area` of integral `-1` times parallel functions with every imaginary value at a
point, constants at the trivial connection. -/
theorem exists_cutTop {A : Q → Form M} (hA : ∀ q, IsConnection (A q))
    {a₁ a b b₁ t₀ r : ℝ} (ha₁ : a₁ ≤ a) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ b₁)
    {area : E2 → ℝ} (harea : ∫ v in closedBall (0 : E2) r, area v = -1)
    {χ : M → ℝ} {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hprof : ∀ p t, χ (C.collar (p, t)) = ψ t)
    (hone : χ (C.collar (C.base, a)) = 1) (hsupp : tsupport χ ⊆ C.heights (Ioo a₁ b₁))
    {β : Q → EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] Form M}
    (hβ0 : ∀ q u, ∀ p, p ∉ C.disc '' closedBall (0 : E2) r → ∀ t ∈ Ioo a₁ b₁,
      ∀ c, β q u c (C.collar (p, t)) = 0)
    (hside : ∀ q u, ∀ s ∈ Ioo a₁ b₁ ×ˢ ball (0 : E2) r,
      (∑ c, layerMinor e (fun s : ℝ × E2 => C.collar (C.disc s.2, s.1)) s (layerVec 0)
        (layerVec 1) c • β q u c (C.collar (C.disc s.2, s.1)) = 0) ∧
      ∑ c, layerMinor e (fun s : ℝ × E2 => C.collar (C.disc s.2, s.1)) s (layerVec 0)
        (layerVec 2) c • β q u c (C.collar (C.disc s.2, s.1)) = 0)
    (hmass : ∀ q, ∃ (U : Set M) (x₁ : M) (η : EuclideanSpace ℝ (Fin 3) → M → ℍ[ℝ]), IsOpen U ∧
      IsPreconnected U ∧ x₁ ∈ U ∧
      (∀ s ∈ Icc a₁ b₁ ×ˢ closedBall (0 : E2) r, C.collar (C.disc s.2, s.1) ∈ U) ∧
      (∀ u, ∀ x ∈ U, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (η u) x ∧
        ∀ c, covDeriv e (A q) (η u) c x = 0) ∧
      (∀ v : ℍ[ℝ], v.re = 0 → ∃ u, η u x₁ = v) ∧
      ∀ u, ∀ s ∈ Ioo a₁ b₁ ×ˢ ball (0 : E2) r,
        ∑ c, layerMinor e (fun s : ℝ × E2 => C.collar (C.disc s.2, s.1)) s (layerVec 1)
          (layerVec 2) c • β q u c (C.collar (C.disc s.2, s.1)) =
            area s.2 • η u (C.collar (C.disc s.2, s.1)))
    (htriv : ∀ q, A q = 0 → ∀ u, ∀ s ∈ Ioo a₁ b₁ ×ˢ ball (0 : E2) r,
      ∑ c, layerMinor e (fun s : ℝ × E2 => C.collar (C.disc s.2, s.1)) s (layerVec 1)
        (layerVec 2) c • β q u c (C.collar (C.disc s.2, s.1)) =
          area s.2 • imQuaternion fun i => u i)
    {punct : Q → EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] formFields e}
    (hpunct : ∀ q u c x, (toPair (punct q u).1).2 c x = χ x • β q u c x)
    {cone : Q → ConeData (functionFields e) (formFields e) (EuclideanSpace ℝ (Fin 3)) F₁ F₂
      (EuclideanSpace ℝ (Fin 3))}
    (hd : ∀ q, (cone q).d = gaugeEnd (hA q))
    (hΦ₀ : ∀ q v, (toPair ((cone q).Φ₀ v).1).1 (C.collar (C.base, t₀)) = -imQuaternion v.ofLp)
    (hΦ₃ : ∀ q u, restrict (functionFields e) (C.below b) ((cone q).Φ₃ u) =
        restrict (functionFields e) (C.below b) (-gaugeAdjoint (hA q) (punct q u)) ∧
      restrict (functionFields e) (C.above a) ((cone q).Φ₃ u) =
        restrict (functionFields e) (C.above a) 0)
    (hexact : ∀ q, (∀ γ, gaugeEnd (hA q) γ = 0 → (∀ u, ⟪γ, (cone q).Φ₃ u⟫ = 0) → γ = 0) →
      (cone q).IsExact) :
    (∀ q, (cone q).IsExact) ∧ ∀ q, A q = 0 → (cone q).J = 0 →
      ∃ (κ : functionFields e →ₗ[ℝ] functionFields e) (p : ℝ), 0 < p ∧
        (∀ γ, (cone q).d (κ γ) = 0) ∧ (∀ γ, (cone q).d γ = 0 → κ γ = γ) ∧
        (∀ γ γ', ⟪κ γ, γ'⟫ = ⟪γ, κ γ'⟫) ∧
        (cone q).Ψ₃ ∘ₗ κ ∘ₗ (cone q).Φ₀ = -(p • LinearMap.id) := by
  have h0 : ψ a₁ = 0 := by
    rw [← hprof C.base a₁]
    exact image_eq_zero_of_notMem_tsupport fun hm =>
      lt_irrefl a₁ (C.collar_mem_heights.1 (hsupp hm)).1
  have h1 : ψ a = 1 := (hprof C.base a).symm.trans hone
  have hs' : ∀ s : ℝ × E2, s ∈ Ioo a₁ a ×ˢ ball (0 : E2) r → s ∈ Ioo a₁ b₁ ×ˢ ball (0 : E2) r :=
    fun s hs => ⟨⟨hs.1.1, hs.1.2.trans_le (hab.le.trans hb)⟩, hs.2⟩
  have hpair : ∀ q {γ : functionFields e}, gaugeEnd (hA q) γ = 0 → ∀ {U : Set M} {x₁ : M}
      {η : M → ℍ[ℝ]}, IsOpen U → IsPreconnected U → x₁ ∈ U →
      (∀ s ∈ Icc a₁ b₁ ×ˢ closedBall (0 : E2) r, C.collar (C.disc s.2, s.1) ∈ U) →
      (∀ x ∈ U, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) η x ∧ ∀ c, covDeriv e (A q) η c x = 0) →
      ∀ u, (∀ s ∈ Ioo a₁ b₁ ×ˢ ball (0 : E2) r,
        ∑ c, layerMinor e (fun s : ℝ × E2 => C.collar (C.disc s.2, s.1)) s (layerVec 1)
          (layerVec 2) c • β q u c (C.collar (C.disc s.2, s.1)) =
            area s.2 • η (C.collar (C.disc s.2, s.1))) →
      ⟪γ, (cone q).Φ₃ u⟫ = ⟪(toPair γ.1).1 x₁, η x₁⟫ := by
    intro q γ hγ U x₁ η hU hUc hx₁ htube hη u h12
    have hpar : ∀ x ∈ U, ∀ c, covDeriv e (A q) (toPair γ.1).1 c x = 0 := fun x _ c => by
      have h2 := toPair_gaugeEnd (hA q) γ
      rw [hγ] at h2
      exact (congrFun (congrFun h2 c) x).symm
    rw [C.inner_coneTop (hA q) hU hUc (a₁ := a₁) (a := a) (b := b) (b₁ := b₁) (r := r) ha₁ ha hab
      (fun s hs => htube s ⟨⟨hs.1.1, hs.1.2.trans (hab.le.trans hb)⟩, hs.2⟩) hprof
      (hψ.of_le (by simp)) h0 h1 hsupp (β := β q u) (punct := punct q u) (hpunct q u) (hβ0 q u)
      (η := η) (fun x hx => (hη x hx).1) (fun x hx => (hη x hx).2) (area := area)
      (fun s hs => h12 s (hs' s hs)) (fun s hs => (hside q u s (hs' s hs)).1)
      (fun s hs => (hside q u s (hs' s hs)).2) (Φ := (cone q).Φ₃ u) (hΦ₃ q u).1 (hΦ₃ q u).2
      hpar hx₁, harea, neg_neg, one_mul]
  refine ⟨fun q => hexact q fun γ hγ hz => ?_, fun q hq hJ => ?_⟩
  · obtain ⟨U, x₁, η, hU, hUc, hx₁, htube, hη, hsurj, h12⟩ := hmass q
    exact eq_zero_of_inner_puncture (hA q) hγ (Φ₃ := (cone q).Φ₃) (j := fun u => η u x₁) hsurj
      one_ne_zero (x₀ := x₁)
      (fun u => (hpair q hγ hU hUc hx₁ htube (hη u) u (h12 u)).trans (one_mul _).symm) hz
  · have hzero : ∀ {B : Form M} (hB : IsConnection B), B = 0 →
        gaugeEnd (e := e) hB = gaugeEnd (e := e) (isConnection_trivial (M := M)) := by
      rintro _ _ rfl
      rfl
    have hd₀ : (cone q).d = gaugeEnd (e := e) (isConnection_trivial (M := M)) :=
      (hd q).trans (hzero (hA q) hq)
    obtain ⟨κ, hκ0, hκ, hκs, hblock⟩ := exists_trivialEnd (c := cone q) hd₀ hJ
      (vec := fun v => imQuaternion v.ofLp) (j := fun u => imQuaternion u.ofLp)
      (fun v u => by
        simp [Quaternion.inner_def, PiLp.inner_apply, Fin.sum_univ_three]
        ring) (hΦ₀ q) (m := -1) fun γ hγ u => by
        rw [hpair q (by rw [← hd, hd₀, hγ]) isOpen_univ isPreconnected_univ
          (mem_univ (C.collar (C.base, t₀))) (η := fun _ => imQuaternion u.ofLp)
          (fun _ _ => mem_univ _)
          (fun x _ => ⟨mdifferentiableAt_const, fun c => by
            simp [covDeriv, hq, OrientedFrame.deriv, Manifold.frameDeriv, Ring.lie_def]
            exact add_zero 0⟩) u
          (htriv q hq u), neg_neg, one_mul]
    exact ⟨κ, 1, one_pos, hκ0, hκ, hκs, by rw [hblock, neg_smul]⟩

end CollarLayers

end FarTopology.InstantonClosed.Casson

end
