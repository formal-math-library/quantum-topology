import Canon.Lemmas.DiscEmbedding.Proofs.Bounding.PolarTube
import Canon.Lemmas.HandleCalculus.StandardBall
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Separation.Regular

/-!
# Germs of tubes about the unit circle of `ℂ × ℂ`

A local diffeomorphism near the unit circle of `ℂ × ℂ` that fixes the circle agrees near it with
a diffeomorphism of `ℂ × ℂ`, or with one after multiplication of the second plane by `z / ‖z‖` or
its inverse.  This is the uniqueness of tubes in a four-manifold, up to the one turn.

## Main results

* `DiscEmbedding.exists_diffeomorph_of_circleGerm`: the germs.
-/

open Set Function Filter Topology
open HandleCalculus.Wall
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace DiscEmbedding

attribute [local instance] finrank_real_complex_fact'

/-- The unit circle in the first plane. -/
def unitLoop (θ : Circle) : ℂ × ℂ := ((θ : ℂ), 0)

theorem continuous_unitLoop : Continuous unitLoop :=
  continuous_subtype_val.prodMk continuous_const

/-- Multiplication of the second plane by the `k`-th power of the direction of the first
coordinate. -/
def turnPlane (k : ℤ) (q : ℂ × ℂ) : ℂ × ℂ := (q.1, ((circleDirection q.1 ^ k : Circle) : ℂ) * q.2)

/-- The points at which a map is a local diffeomorphism form an open set. -/
theorem isOpen_setOf_isLocalDiffeomorphAt (g : ℂ × ℂ → ℂ × ℂ) :
    IsOpen {q | IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ g q} := by
  refine isOpen_iff_mem_nhds.2 fun q hq => ?_
  obtain ⟨Φ, hqΦ, heq⟩ := hq
  exact mem_of_superset (Φ.open_source.mem_nhds hqΦ) fun x hx => ⟨Φ, hx, heq⟩

/-- A diffeomorphism of the target of an open smooth embedding fixing the points off its range
gives one of the source. -/
theorem exists_diffeomorph_conj {Z : ClosedFour} {F : ℂ × ℂ → Z.carrier}
    (hF : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ F) (hFi : Injective F)
    (φ : Z.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ Z.carrier) (hφ : ∀ x ∉ range F, φ x = x) :
    ∃ ψ : (ℂ × ℂ) ≃ₘ^∞⟮𝓘(ℝ, ℂ × ℂ), 𝓘(ℝ, ℂ × ℂ)⟯ (ℂ × ℂ), ∀ q, F (ψ q) = φ (F q) := by
  have hmem : ∀ q, φ (F q) ∈ range F := fun q => by
    by_contra h
    exact h ⟨q, φ.injective (hφ _ h).symm⟩
  have hmem' : ∀ q, φ.symm (F q) ∈ range F := fun q => by
    by_contra h
    have h2 := hφ _ h
    rw [φ.apply_symm_apply] at h2
    exact h ⟨q, h2⟩
  have hsmooth : ∀ (h : ℂ × ℂ → ℂ × ℂ) (G : Z.carrier → Z.carrier),
      ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ G → (∀ q, F (h q) = G (F q)) →
      ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ h := fun h G hG heq q => by
    have hd := hF (h q)
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (fun x => F (h x)) q := by
      simp only [heq]
      exact (hG.comp hF.contMDiff).contMDiffAt
    refine (hd.localInverse_contMDiffAt.comp q h1).congr_of_eventuallyEq ?_
    filter_upwards [h1.continuousAt.eventually hd.localInverse_eventuallyEq_right] with x hx
    exact (hFi hx).symm
  choose f hf using hmem
  choose f' hf' using hmem'
  exact ⟨{ toFun := f
           invFun := f'
           left_inv := fun q => hFi (by rw [hf', hf, φ.symm_apply_apply])
           right_inv := fun q => hFi (by rw [hf, hf', φ.apply_symm_apply])
           contMDiff_toFun := hsmooth f φ φ.contMDiff hf
           contMDiff_invFun := hsmooth f' φ.symm φ.symm.contMDiff hf' }, hf⟩

theorem conjSnd_conjSnd (b : Bool) (q : ℂ × ℂ) : conjSnd b (conjSnd b q) = q := by
  cases b <;> simp [conjSnd]

/-- **Germs of tubes about the circle.** -/
theorem exists_diffeomorph_of_circleGerm {g : ℂ × ℂ → ℂ × ℂ}
    (hg : ∀ θ, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ g (unitLoop θ))
    (hfix : ∀ θ, g (unitLoop θ) = unitLoop θ) :
    ∃ ψ : (ℂ × ℂ) ≃ₘ^∞⟮𝓘(ℝ, ℂ × ℂ), 𝓘(ℝ, ℂ × ℂ)⟯ (ℂ × ℂ),
      (∀ θ, ∀ᶠ q in 𝓝 (unitLoop θ), g q = ψ q) ∨
        ∃ k : ℤ, (k = 1 ∨ k = -1) ∧ ∀ θ, ∀ᶠ q in 𝓝 (unitLoop θ), g q = ψ (turnPlane k q) := by
  -- a neighbourhood of the circle on which `g` is an embedding
  set K : Set (ℂ × ℂ) := range unitLoop with hKdef
  have hK : IsCompact K := isCompact_range continuous_unitLoop
  obtain ⟨W, hW, hKW, hWinj⟩ : ∃ W, IsOpen W ∧ K ⊆ W ∧ InjOn g W := by
    have hKinj : InjOn g K := by
      rintro _ ⟨θ, rfl⟩ _ ⟨θ', rfl⟩ h
      rwa [hfix, hfix] at h
    obtain ⟨t, ht, htinj⟩ := hKinj.exists_mem_nhdsSet hK
      (fun x ⟨θ, hθ⟩ => hθ ▸ (hg θ).contMDiffAt.continuousAt)
      fun x ⟨θ, hθ⟩ => hθ ▸ (hg θ).exists_injOn
    obtain ⟨W, hW, hKW, hWt⟩ := mem_nhdsSet_iff_exists.1 ht
    exact ⟨W, hW, hKW, htinj.mono hWt⟩
  set S := W ∩ {q | IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ g q}
  have hS : IsOpen S := hW.inter (isOpen_setOf_isLocalDiffeomorphAt g)
  obtain ⟨ε, hε, hεS⟩ : ∃ ε > 0, ∀ p : CircleModel, ‖p.1‖ < ε → polarTube p ∈ S := by
    obtain ⟨u, v, hu, -, hu0, hv, huv⟩ := generalized_tube_lemma
      (isCompact_singleton (x := (0 : EuclideanSpace ℝ (Fin 3)))) (isCompact_univ (X := Circle))
      (hS.preimage contMDiff_polarTube.continuous)
      (by
        rintro ⟨a, θ⟩ ⟨rfl : a = 0, -⟩
        rw [mem_preimage, polarTube_core]
        exact ⟨hKW ⟨θ, rfl⟩, hg θ⟩)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hu 0 (hu0 rfl)
    exact ⟨ε, hε, fun p hp => huv ⟨hball (mem_ball_zero_iff.2 hp), hv trivial⟩⟩
  -- a chart of the four-sphere
  let Z : ClosedFour := BordismB.sphere 3
  obtain ⟨F₀, hF₀, hF₀i, -⟩ := HandleCalculus.exists_positiveChart Z
    (Classical.arbitrary (BordismB.sphere 3).carrier)
  have hdim : Module.finrank ℝ (ℂ × ℂ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    simp [Complex.finrank_real_complex]
  let L : (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) := ContinuousLinearEquiv.ofFinrankEq hdim
  let F : ℂ × ℂ → Z.carrier := fun q => F₀ (L q)
  have hF : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ F := fun q =>
    IsLocalDiffeomorphAt.comp (g := F₀) (f := L) _ _ (L.toDiffeomorph.isLocalDiffeomorph q)
      (hF₀ (L q))
  have hFi : Injective F := hF₀i.comp L.injective
  -- the two thin tubes
  let sq : CircleModel → CircleModel := fun p => (squash ε p.1, p.2)
  have hsq : IsLocalDiffeomorph ((𝓡 3).prod (𝓡 1)) ((𝓡 3).prod (𝓡 1)) ∞ sq := fun p =>
    (isLocalDiffeomorph_squash (E := EuclideanSpace ℝ (Fin 3)) hε p.1).prodMap
      ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph p.2)
  have hsqS : ∀ p, polarTube (sq p) ∈ S := fun p => hεS _ (norm_squash_lt hε p.1)
  have hsqi : Injective sq := fun p q h =>
    Prod.ext (injective_squash hε (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2
  let T₀ : CircleModel → Z.carrier := fun p => F (polarTube (sq p))
  let T₁ : CircleModel → Z.carrier := fun p => F (g (polarTube (sq p)))
  have hT₀ : IsLocalDiffeomorph ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) ∞ T₀ := fun p =>
    IsLocalDiffeomorphAt.comp (g := F) (f := fun p => polarTube (sq p)) _ _
      (IsLocalDiffeomorphAt.comp (g := polarTube) (f := sq) _ _ (hsq p)
        (isLocalDiffeomorph_polarTube _)) (hF _)
  have hT₁ : IsLocalDiffeomorph ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) ∞ T₁ := fun p =>
    IsLocalDiffeomorphAt.comp (g := F) (f := fun p => g (polarTube (sq p))) _ _
      (IsLocalDiffeomorphAt.comp (g := g) (f := fun p => polarTube (sq p)) _ _
        (IsLocalDiffeomorphAt.comp (g := polarTube) (f := sq) _ _ (hsq p)
          (isLocalDiffeomorph_polarTube _)) (hsqS p).2) (hF _)
  have hmir : ∀ b p, IsLocalDiffeomorphAt ((𝓡 3).prod (𝓡 1)) ((𝓡 3).prod (𝓡 1)) ∞
      (mirrorModel b) p := fun b p => by
    cases b
    · exact (Diffeomorph.refl ((𝓡 3).prod (𝓡 1)) CircleModel ∞).isLocalDiffeomorph p
    · exact (mirrorNormal.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph p.1).prodMap
        ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph p.2)
  obtain ⟨b₀, hb₀⟩ := exists_preserves_mirrorModel (Z := Z) hT₀
  obtain ⟨b₁, hb₁⟩ := exists_preserves_mirrorModel (Z := Z) hT₁
  have htube₀ : IsCircleTube Z (T₀ ∘ mirrorModel b₀) := ⟨fun p =>
    IsLocalDiffeomorphAt.comp _ _ (hmir b₀ p) (hT₀ _), fun p q h => (LeftInverse.injective
      (mirrorModel_mirrorModel b₀)) (hsqi (injective_polarTube (hFi h))), hb₀⟩
  have htube₁ : IsCircleTube Z (T₁ ∘ mirrorModel b₁) := ⟨fun p =>
    IsLocalDiffeomorphAt.comp _ _ (hmir b₁ p) (hT₁ _), fun p q h => (LeftInverse.injective
      (mirrorModel_mirrorModel b₁))
        (hsqi (injective_polarTube (hWinj (hsqS _).1 (hsqS _).1 (hFi h)))), hb₁⟩
  have hcore : ∀ θ, (T₁ ∘ mirrorModel b₁) (0, θ) = (T₀ ∘ mirrorModel b₀) (0, θ) := fun θ => by
    simp only [comp_apply, T₀, T₁, sq, mirrorModel_core, squash_zero, polarTube_core]
    exact congrArg F (hfix θ)
  obtain ⟨Φ, δ, hΦ, -, hδ, hcase⟩ := htube₀.exists_isotopy_or_twist htube₁ hcore
    (hF.isOpenMap.isOpen_range) (by rintro _ ⟨p, -, rfl⟩; exact ⟨_, rfl⟩)
  obtain ⟨ψ₀, hψ₀⟩ := exists_diffeomorph_conj hF hFi (Φ 1) fun x hx => hΦ.apply_of_notMem 1 hx
  -- the points near the circle are the images of the thin model
  have hnear : ∀ θ, ∀ᶠ q in 𝓝 (unitLoop θ),
      ∃ p : CircleModel, ‖p.1‖ ≤ δ ∧ polarTube (sq (mirrorModel b₁ p)) = q := fun θ => by
    have hd : IsLocalDiffeomorph ((𝓡 3).prod (𝓡 1)) 𝓘(ℝ, ℂ × ℂ) ∞
        fun p => polarTube (sq (mirrorModel b₁ p)) := fun p =>
      IsLocalDiffeomorphAt.comp (g := polarTube) (f := fun p => sq (mirrorModel b₁ p)) _ _
        (IsLocalDiffeomorphAt.comp (g := sq) (f := mirrorModel b₁) _ _ (hmir b₁ p) (hsq _))
        (isLocalDiffeomorph_polarTube _)
    have himg := hd.isOpenMap {p : CircleModel | ‖p.1‖ < δ}
      (isOpen_lt continuous_fst.norm continuous_const)
    refine mem_of_superset (himg.mem_nhds ⟨(0, θ), by simpa using hδ, ?_⟩) ?_
    · simp [sq, mirrorModel_core, squash_zero, polarTube_core, unitLoop]
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨p, le_of_lt hp, rfl⟩
  have hkey : ∀ (m : CircleModel → CircleModel) (N : ℂ × ℂ → ℂ × ℂ),
      (∀ p, polarTube (sq (m p)) = N (polarTube (sq p))) →
      (∀ p : CircleModel, ‖p.1‖ ≤ δ →
        Φ 1 ((T₁ ∘ mirrorModel b₁) p) = (T₀ ∘ mirrorModel b₀) (m p)) →
      ∀ θ, ∀ᶠ q in 𝓝 (unitLoop θ), g q =
        ψ₀.symm (conjSnd b₀ (N (conjSnd b₁ q))) := fun m N hm heq θ => by
    filter_upwards [hnear θ] with q ⟨p, hp, hpq⟩
    have h2 : ψ₀ (g q) = polarTube (sq (mirrorModel b₀ (m p))) := by
      refine hFi ((hψ₀ _).trans ?_)
      rw [← hpq]
      exact heq p hp
    have h3 : polarTube (sq (mirrorModel b₀ (m p))) = conjSnd b₀ (N (conjSnd b₁ q)) := by
      simp only [sq, ← mirrorModel_squash, polarTube_mirrorModel] at hpq ⊢
      rw [← hpq, conjSnd_conjSnd]
      exact congrArg (conjSnd b₀) (hm p)
    rw [← h3, ← h2, ψ₀.symm_apply_apply]
  let C : (ℂ × ℂ) ≃L[ℝ] ℂ × ℂ := (conjSnd b₁).trans (conjSnd b₀)
  refine ⟨C.toDiffeomorph.trans ψ₀.symm, hcase.imp (fun h θ => ?_) fun h => ?_⟩
  · filter_upwards [hkey id id (fun _ => rfl) (fun p hp => h p hp) θ] with q hq using hq
  · refine ⟨if b₁ then -1 else 1, by cases b₁ <;> simp, fun θ => ?_⟩
    filter_upwards [hkey (fun p => (axialTwist p.2 p.1, p.2))
      (fun q => (q.1, (circleDirection q.1 : ℂ) * q.2))
      (fun p => by
        simp only [sq, ← axialTwist_squash]
        exact polarTube_twist (squash ε p.1, p.2))
      (fun p hp => h p hp) θ] with q hq
    rw [hq]
    refine congrArg ψ₀.symm (congrArg (conjSnd b₀) ?_)
    show _ = conjSnd b₁ (turnPlane _ q)
    cases b₁ <;> simp [turnPlane, conjSnd, ← Circle.coe_inv_eq_conj]

end DiscEmbedding
