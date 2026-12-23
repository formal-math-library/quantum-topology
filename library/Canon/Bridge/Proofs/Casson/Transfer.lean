/-
Casson invariants in the two parts of the library.
-/
import Canon.Bridge.Proofs.Alexander.Normalized
import Canon.Bridge.Proofs.Casson.ReciprocalSurgery
import Canon.Bridge.Proofs.Manifold.HomologySphere
import Canon.Casson.Basic
import Canon.Lemmas.Knot.MeridianHomology
import Canon.Lemmas.LaurentPolynomial.Derivative
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Existence

/-!
# Casson invariants in the two parts of the library

`Canon.IsCassonInvariant` asks for invariance under homeomorphisms and for the change under every
surgery `1 / n`; `Casson.IsCassonInvariant` for invariance under diffeomorphisms and for the jump
between consecutive coefficients.  An invariant of the first kind gives one of the second, and
invariants of the second kind are unique, as the link induction of the other part of the library needs no
more than diffeomorphisms.

## Main results

* `Casson.isCassonInvariant_toOurs`;
* `Casson.IsCassonInvariant.eq_toOurs`: every invariant is that of the other part of the library.
-/

noncomputable section

open Topology Module Set Function
open scoped Manifold ContDiff LaurentPolynomial

namespace Canon.OrientedHomologySphere

/-- An oriented integral homology sphere given by a space, as one of the other part of the library. -/
@[reducible]
def ofData (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) :
    OrientedHomologySphere :=
  haveI : CompactSpace M := hM.2.2.1
  ⟨{ carrier := M, orientation := o.toOther }, hM.toOther o⟩

end Canon.OrientedHomologySphere

namespace Casson

/-- A function of the homology spheres of the other part of the library, as one of those of this library. -/
def toOurs (f : Canon.OrientedHomologySphere → ℤ) :
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M],
      Manifold.Orientation (𝓡 3) M → Manifold3.IsIntegralHomologySphere (𝓡 3) M → ℤ :=
  fun M _ _ _ _ o hM => f (Canon.OrientedHomologySphere.ofData M o hM)

/-- A function of the homology spheres of this library, as one of those of the other part of the library. -/
def ofOurs (lam : ∀ (M : Type) [TopologicalSpace M] [T2Space M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M],
      Manifold.Orientation (𝓡 3) M → Manifold3.IsIntegralHomologySphere (𝓡 3) M → ℤ)
    (M : Canon.OrientedHomologySphere) : ℤ :=
  lam M.carrier (Manifold.Orientation.ofOther M.orientation) M.isIntegralHomologySphere_ofOther

variable {lam : ∀ (M : Type) [TopologicalSpace M] [T2Space M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M],
      Manifold.Orientation (𝓡 3) M → Manifold3.IsIntegralHomologySphere (𝓡 3) M → ℤ}

/-- The jump of the surgery formula through the second derivative of the other part of the library. -/
theorem isSurgeryJump_iff_secondDerivAtOne (Δ : ℤ[T;T⁻¹]) (a b : ℤ) :
    IsCassonInvariant.IsSurgeryJump Δ a b ↔ 2 * (a - b) = Canon.secondDerivAtOne Δ := by
  unfold IsCassonInvariant.IsSurgeryJump Canon.secondDerivAtOne
  rw [LaurentPolynomial.eval₂_one_derivative_derivative]
  simp [mul_comm]

/-- An invariant with the axioms of the other part of the library has those of this one. -/
theorem isCassonInvariant_toOurs {f : Canon.OrientedHomologySphere → ℤ}
    (hf : Canon.IsCassonInvariant f) : IsCassonInvariant (toOurs f) := by
  have hdiff : ∀ (M N : Canon.OrientedHomologySphere) (φ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.carrier),
      Canon.IsOrientationPreserving M.orientation N.orientation φ → f M = f N := fun M N φ hφ =>
    hf.invariant M N φ.toHomeomorph
      (Canon.isTopologicallyOrientationPreserving_of_mdifferentiable
        (φ.mdifferentiable (by simp)) hφ)
  refine ⟨fun M _ _ _ _ o hM N _ _ _ _ o' hN φ hφ => ?_, fun o h => ?_, ?_⟩
  · exact hdiff (.ofData M o hM) (.ofData N o' hN) φ ((o.preserves_toOther_iff o' φ).2 hφ)
  · exact hf.sphere (.ofData _ o h) ⟨Diffeomorph.refl (𝓡 3) Canon.SphereThree ∞⟩
  · intro M _ _ _ _ o hM K T m n N _ _ _ _ oN hN N' _ _ _ _ oN' hN' Δ h0 hmn hs hs' hΔ
    have : CompactSpace M := hM.2.2.1
    let P := Canon.OrientedHomologySphere.ofData M o hM
    have hK : range (K 0) = K.carrier := by
      rw [Knot.Link.carrier]
      exact (Set.iUnion_congr fun i => by rw [Subsingleton.elim i 0]).trans (iUnion_const _) |>.symm
    have hτ : Canon.IsSeifertFramedTube P.orientation K.carrier (T.circleTube 0) :=
      hK ▸ T.isSeifertFramedTube_circleTube hs.2.1 h0 0
    have hA : Canon.IsNormalizedAlexanderPolynomialIn M K.carrier Δ :=
      hΔ.toOther (Homeomorph.refl _)
    have key : ∀ (k : ℤ) (Q : Type) [TopologicalSpace Q] [T2Space Q]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Q] [IsManifold (𝓡 3) ∞ Q]
        (oQ : Manifold.Orientation (𝓡 3) Q) (hQ : Manifold3.IsIntegralHomologySphere (𝓡 3) Q),
        Manifold3.IsOrientedDehnSurgery o T (fun _ => 1) (fun _ => k) oQ →
          2 * (toOurs f Q oQ hQ - f P) = k * Canon.secondDerivAtOne Δ := by
      intro k Q _ _ _ _ oQ hQ hsQ
      obtain ⟨Q₀, σ, ψ, hg⟩ := P.exists_isReciprocalGluing hτ k
      obtain ⟨φ, hφ⟩ := hsQ.exists_diffeomorph
        (Manifold3.isOrientedDehnSurgery_of_reciprocalGluing hg)
      rw [show toOurs f Q oQ hQ = f Q₀ from hdiff (.ofData Q oQ hQ) Q₀ φ
        ((oQ.preserves_toOther_iff (Manifold.Orientation.ofOther Q₀.orientation) φ).2 hφ)]
      exact hf.surgery P Q₀ _ k Δ ⟨_, σ, ψ, hg⟩ hA
    have e₁ := key m N oN hN hs
    have e₂ := key n N' oN' hN' hs'
    rw [IsCassonInvariant.IsConsecutive] at hmn
    subst hmn
    rw [isSurgeryJump_iff_secondDerivAtOne]
    linear_combination e₁ - e₂

/-- Surgery with coefficient `1 / 0` gives back the manifold. -/
theorem isReciprocalGluing_zero {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Canon.ManifoldOrientation (𝓡 3) M} {K : Set M} {τ : Circle × ℂ → M}
    (hτ : Canon.IsSeifertFramedTube o K τ) : Canon.IsReciprocalGluing o o K 0 τ τ id := by
  obtain ⟨hτ', -⟩ := id hτ
  refine ⟨hτ, hτ'.isOpenEmbedding, hτ'.isLocalDiffeomorph, contMDiffOn_id, Set.injOn_id _, ?_,
    fun p _ => Canon.isOrientationPreserving_id _ p,
    fun z x _ => by rw [Canon.reciprocalTwist_zero]; rfl⟩
  rw [Set.image_id, hτ'.range_core]

/-- The first homology of the complement of a knot with a tube in a homology sphere is infinite. -/
theorem infinite_abelianization_compl {M : Canon.OrientedHomologySphere} {K : Set M.carrier}
    {τ : Circle × ℂ → M.carrier} (hτ : Canon.IsOrientedTube M.orientation K τ)
    (hpc : PathConnectedSpace ↥Kᶜ) (x : ↥Kᶜ) :
    Infinite (Abelianization (FundamentalGroup ↥Kᶜ x)) := by
  obtain ⟨F, hF⟩ := hτ.exists_torusHom
  have hinj : Injective fun b : ℤ => F (Canon.torusBaseClass b 0) := by
    intro a b hab
    have h1 : F (Canon.torusBaseClass (a - b) 0) = 1 := by
      have hmul : F (Canon.torusBaseClass a 0) =
          F (Canon.torusBaseClass (a - b) 0) * F (Canon.torusBaseClass b 0) := by
        rw [← map_mul, Canon.torusBaseClass_mul]
        simp
      exact mul_eq_right.1 (hmul.symm.trans hab)
    exact sub_eq_zero.1 (hτ.eq_zero_of_isNullHomologousCurve_meridian ((hF _ _).2 h1))
  have := Infinite.of_injective _ hinj
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPath (hpc.somePath x (hτ.torusMap 1))
  exact Infinite.of_injective _ e.abelianizationCongr.symm.injective

/-- A normalised Alexander polynomial of a knot with a tube in the other part of the library is one of the
complement of its core. -/
theorem isNormalizedAlexanderPolynomial_link {M : Canon.OrientedHomologySphere}
    {K : Set M.carrier} {τ : Circle × ℂ → M.carrier}
    (hτ : Canon.IsOrientedTube M.orientation K τ) {Δ : ℤ[T;T⁻¹]}
    (hΔ : Canon.IsNormalizedAlexanderPolynomialIn M.carrier K Δ) :
    Alexander.IsNormalizedAlexanderPolynomial hτ.link.complement Δ := by
  have hM := M.isIntegralHomologySphere
  have := hM.connectedSpace
  have : PathConnectedSpace M.carrier :=
    ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) M.carrier
  have hpc : PathConnectedSpace ↥Kᶜ :=
    isPathConnected_iff_pathConnectedSpace.1
      (hτ.range_link 0 ▸ hτ.tube.isPathConnected_compl_range 0)
  let e : ↥hτ.link.complement ≃ₜ {y : M.carrier // y ∉ K} :=
    Homeomorph.setCongr (show hτ.link.carrierᶜ = Kᶜ by rw [hτ.carrier_link])
  have : PathConnectedSpace {y : M.carrier // y ∉ K} := hpc
  have : PathConnectedSpace hτ.link.complement :=
    e.symm.surjective.pathConnectedSpace e.symm.continuous
  exact Alexander.IsNormalizedAlexanderPolynomial.ofOther e
    (infinite_abelianization_compl hτ hpc) hΔ

/-- An invariant of this library changes by half the second derivative from the coefficient `n` to
`n + 1`, in the surgeries of the other part of the library. -/
theorem IsCassonInvariant.jump_ofOurs (h : IsCassonInvariant lam)
    {M N N' : Canon.OrientedHomologySphere} {K : Set M.carrier} {τ : Circle × ℂ → M.carrier}
    {n : ℤ} {σ : Circle × ℂ → N.carrier} {ψ : M.carrier → N.carrier}
    (hg : Canon.IsReciprocalGluing M.orientation N.orientation K (n + 1) τ σ ψ)
    {σ' : Circle × ℂ → N'.carrier} {ψ' : M.carrier → N'.carrier}
    (hg' : Canon.IsReciprocalGluing M.orientation N'.orientation K n τ σ' ψ') {Δ : ℤ[T;T⁻¹]}
    (hΔ : Canon.IsNormalizedAlexanderPolynomialIn M.carrier K Δ) :
    2 * (ofOurs lam N - ofOurs lam N') = Canon.secondDerivAtOne Δ := by
  obtain ⟨hτ, hl⟩ := hg.tube
  have h0 : hτ.tube.IsZeroFramed :=
    (hτ.tube.isZeroFramed_iff_isSeifertFramedTube hτ.preservesOrientation_tube).2 fun i => by
      rw [hτ.circleTube_tube, hτ.range_link]
      exact ⟨hτ, hl⟩
  rw [← isSurgeryJump_iff_secondDerivAtOne]
  exact h.2.2 M.carrier _ M.isIntegralHomologySphere_ofOther hτ.link hτ.tube (n + 1) n N.carrier _
    N.isIntegralHomologySphere_ofOther N'.carrier _ N'.isIntegralHomologySphere_ofOther Δ h0 rfl
    (hg.isOrientedDehnSurgery hτ) (hg'.isOrientedDehnSurgery hτ)
    (isNormalizedAlexanderPolynomial_link hτ hΔ)

/-- A function of homology spheres unchanged by orientation-preserving diffeomorphisms and by
surgery with coefficient `±1` on knots is unchanged by surgery on algebraically split unit-framed
links. -/
theorem eq_of_splitLink_of_diffeomorph {α : Type*} {g : Canon.OrientedHomologySphere → α}
    (hi : ∀ (M N : Canon.OrientedHomologySphere) (φ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.carrier),
      Canon.IsOrientationPreserving M.orientation N.orientation φ → g M = g N)
    (hstep : ∀ (M N : Canon.OrientedHomologySphere) (K : Set M.carrier) (ε : ℤˣ),
        Canon.IsReciprocalSurgery M.orientation N.orientation K ε → g M = g N) :
    ∀ (d : ℕ) (M N : Canon.OrientedHomologySphere) (τ : Fin d → Circle × ℂ → M.carrier),
      Canon.IsUnitFramedSplitLink M.orientation τ →
        Canon.IsFramedSurgery M.orientation N.orientation τ → g N = g M := by
  intro d
  induction d with
  | zero =>
    rintro M N τ - ⟨σ, ψ, h⟩
    obtain ⟨e, rfl, -⟩ := h.exists_homeomorph_of_isEmpty
    have hpres : Canon.IsOrientationPreserving M.orientation N.orientation e := fun p =>
      h.orientation p isEmptyElim
    have hsm : ContMDiff (𝓡 3) (𝓡 3) ∞ e :=
      contMDiffOn_univ.1 ((show (⋃ i, Canon.coreCircle (τ i))ᶜ = univ by simp) ▸ h.contMDiffOn)
    have hl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e := fun p =>
      Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun y => hsm.contMDiffAt)
        (hpres p).bijective
    exact (hi M N (hl.diffeomorphOfBijective e.bijective) hpres).symm
  | succ d ih =>
    rintro M N τ ⟨hl, hu, hs⟩ hN
    obtain ⟨ε, hε⟩ := hu 0
    obtain ⟨M₁, S, ψ, hg⟩ := M.exists_isReciprocalGluing hε ε
    let ι₀ := ↥({0} : Finset (Fin (d + 1)))
    let u : Unique ι₀ :=
      ⟨⟨⟨0, Finset.mem_singleton_self _⟩⟩, fun c => Subtype.ext (Finset.mem_singleton.1 c.2)⟩
    have hl₀ : Canon.IsFramedLinkTubes M.orientation fun i : ι₀ => τ i :=
      ⟨fun i => hl.tube i, fun _ _ hij => hl.disjoint (Subtype.val_injective.ne hij),
        inferInstance⟩
    have h₁ := hg.isFramedSurgeryGluing (ι := ι₀) hl₀
    let e : ι₀ ⊕ Fin d → Fin (d + 1) := Sum.elim Subtype.val Fin.succ
    have he : Bijective e := by
      refine ⟨Injective.sumElim Subtype.val_injective (Fin.succ_injective d)
        fun c i hc => Fin.succ_ne_zero i (hc.symm.trans (Finset.mem_singleton.1 c.2)), fun j => ?_⟩
      induction j using Fin.cases with
      | zero => exact ⟨.inl default, rfl⟩
      | succ i => exact ⟨.inr i, rfl⟩
    obtain ⟨σ₂, ψ₂, h₂⟩ := hN.reindex (Equiv.ofBijective e he)
    rw [show τ ∘ Equiv.ofBijective e he = Sum.elim (fun i : ι₀ => τ i) fun i => τ i.succ from
      funext fun c => by cases c <;> rfl] at h₂
    obtain ⟨φ, hφ⟩ := h₁.sublink h₂
    have hsplit : Canon.IsUnitFramedSplitLink M₁.orientation fun i : Fin d => ψ ∘ τ i.succ :=
      ⟨h₁.isFramedLinkTubes_succ hl,
        h₁.isUnitFramed_image hl.range_succ_subset hs.exists_null_off_zero fun i => hu i.succ,
        h₁.isAlgebraicallySplit_image hl.comp_succ hl.range_succ_subset hs.exists_null_off_zero
          fun i j hij => hs _ _ ((Fin.succ_injective d).ne hij)⟩
    exact (ih M₁ N _ hsplit ⟨_, φ, hφ⟩).trans
      (hstep M M₁ (Canon.coreCircle (τ 0)) ε ⟨_, S, ψ, hg⟩).symm

/-- Every invariant with the axioms of this library comes from every one of the other. -/
theorem IsCassonInvariant.eq_toOurs (h : IsCassonInvariant lam)
    {f : Canon.OrientedHomologySphere → ℤ} (hf : Canon.IsCassonInvariant f) : lam = toOurs f := by
  suffices key : ∀ N, ofOurs lam N = f N by
    funext M _ _ _ _ o hM
    exact key (Canon.OrientedHomologySphere.ofData M o hM)
  intro N
  let g := fun P => ofOurs lam P - f P
  have hi : ∀ (A B : Canon.OrientedHomologySphere) (φ : A.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ B.carrier),
      Canon.IsOrientationPreserving A.orientation B.orientation φ → g A = g B := fun A B φ hφ =>
    congrArg₂ (· - ·) (h.1 A.carrier _ _ B.carrier _ _ φ
        ((Manifold.Orientation.preserves_ofOther_iff A.orientation B.orientation φ).2 hφ))
      (hf.invariant A B φ.toHomeomorph
        (Canon.isTopologicallyOrientationPreserving_of_mdifferentiable
          (φ.mdifferentiable (by simp)) hφ))
  have hstep : ∀ (A B : Canon.OrientedHomologySphere) (K : Set A.carrier) (ε : ℤˣ),
      Canon.IsReciprocalSurgery A.orientation B.orientation K ε → g A = g B := by
    rintro A B K ε ⟨τ, σ, ψ, hg⟩
    obtain ⟨Δ, hΔ⟩ := A.exists_isNormalizedAlexanderPolynomialIn K τ hg.tube
    obtain ⟨A₀, σ₀, ψ₀, hg₀⟩ := A.exists_isReciprocalGluing hg.tube 0
    have hτ := hg.tube.1
    obtain ⟨φ, hφ⟩ := (hg₀.isOrientedDehnSurgery hτ).exists_diffeomorph
      ((isReciprocalGluing_zero hg.tube).isOrientedDehnSurgery hτ)
    have hA : g A₀ = g A := hi A₀ A φ ((Manifold.Orientation.preserves_ofOther_iff _ _ φ).1 hφ)
    have e₀ := hf.surgery A A₀ K 0 Δ ⟨τ, σ₀, ψ₀, hg₀⟩ hΔ
    have e₁ := hf.surgery A B K ε Δ ⟨τ, σ, ψ, hg⟩ hΔ
    simp only [Canon.IsSurgeryChange, zero_mul] at e₀ e₁
    rw [← hA]
    show ofOurs lam A₀ - f A₀ = ofOurs lam B - f B
    rcases Int.units_eq_one_or ε with rfl | rfl
    · have e := h.jump_ofOurs (n := 0) (by simpa using hg) hg₀ hΔ
      simp at e₁; linarith
    · have e := h.jump_ofOurs (n := -1) (by simpa using hg₀) (by simpa using hg) hΔ
      simp at e₁; linarith
  obtain ⟨d, τ, hl, hN⟩ := N.exists_splitLink_framedSurgery
  have e := eq_of_splitLink_of_diffeomorph hi hstep d _ N τ hl hN
  have hs : f Canon.OrientedHomologySphere.sphere = 0 :=
    hf.sphere _ ⟨Diffeomorph.refl (𝓡 3) Canon.SphereThree ∞⟩
  have hs' : ofOurs lam Canon.OrientedHomologySphere.sphere = 0 := h.2.1 _ _
  simp only [g, hs, hs', sub_self, sub_eq_zero] at e
  exact e

end Casson

end
