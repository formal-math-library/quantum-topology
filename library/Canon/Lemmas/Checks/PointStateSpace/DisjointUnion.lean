/-
The invariant of closed extended 3-manifolds is multiplicative for disjoint unions.
-/
import Canon.Lemmas.Bordism.CircleReduction
import Canon.Lemmas.Bordism.GluingClosed
import Canon.Lemmas.LinearAlgebra.MaslovCocycle
import Canon.Lemmas.Manifold.OpensDiffeomorph
import Canon.Lemmas.Skein.ImageClass
import Canon.Lemmas.WRT.PairTransport
import Canon.WRT.TQFT

/-!
# Values of disjoint unions

A gluing of two closed extended 3-manifolds along the empty surface is their disjoint union.  Its
components are those of the two pieces and its weight is the sum of the weights, so the values of
`θ_p` on it are the products of the values on the pieces.

## Main results

* `Checks.PointVectors.isExtendedValue_iff_of_isGluing`
-/

open scoped Manifold ContDiff
open BordismB Set TopologicalSpace WRT

noncomputable section

namespace Checks.PointVectors

variable {p : ℕ} {A : ℂˣ}

/-- A family of components indexed by any finite type gives a value. -/
theorem isExtendedValue_of_family {E E' : ExtendedSurface} (hE : IsEmpty E.surface.carrier)
    (hE' : IsEmpty E'.surface.carrier) (X : ExtendedBordismB E E')
    (L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier) {ι : Type*} [Fintype ι]
    (U : ι → Opens X.toBordismB.carrier) (v : ι → ℂ)
    (hconn : ∀ i, IsConnected (U i : Set X.toBordismB.carrier))
    (hdisj : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (hcover : (⋃ i, (U i : Set X.toBordismB.carrier)) = univ)
    (hval : ∀ i, ∃ (oU : Manifold.Orientation (𝓡∂ (2 + 1)) (U i))
        (Λ : Skein.FramedLink (𝓡∂ (2 + 1)) (U i)),
      oU.Preserves X.toBordismB.orientation Subtype.val ∧
      (Λ : Set (U i)) = Subtype.val ⁻¹' (L : Set X.toBordismB.carrier) ∧
      IsPairValue p A (U i) oU Λ (v i)) :
    IsExtendedValue p A X L (kappa p A ^ X.weight * ∏ i, v i) := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨hE, hE', Fintype.card ι, U ∘ e, v ∘ e, fun i => hconn _,
    fun i j hij => hdisj _ _ (e.injective.ne hij), ?_, fun i => hval (e i), ?_⟩
  · rw [← hcover]
    exact e.surjective.iUnion_comp fun i => (U i : Set X.toBordismB.carrier)
  · rw [← e.prod_comp v]
    rfl

section Part

variable {M X : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) M] [IsManifold (𝓡∂ (2 + 1)) ∞ M]
  [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [IsManifold (𝓡∂ (2 + 1)) ∞ X]

/-- The value of an open part of a 3-manifold is that of its image under an embedding. -/
theorem exists_isPairValue_iff {oM : Manifold.Orientation (𝓡∂ (2 + 1)) M}
    {oX : Manifold.Orientation (𝓡∂ (2 + 1)) X} {j : M → X} {V : Opens M} {U : Opens X}
    (hj : ∀ x ∈ V, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j x)
    (hjo : ∀ x ∈ V, oM.PreservesAt oX j x) (hinj : InjOn j V) (himg : j '' V = U)
    {L : Set M} {LX : Set X} (hL : ∀ x ∈ V, x ∈ L ↔ j x ∈ LX) (v : ℂ) :
    (∃ (oV : Manifold.Orientation (𝓡∂ (2 + 1)) V) (Λ : Skein.FramedLink (𝓡∂ (2 + 1)) V),
      oV.Preserves oM Subtype.val ∧ (Λ : Set V) = Subtype.val ⁻¹' L ∧
      IsPairValue p A V oV Λ v) ↔
    ∃ (oU : Manifold.Orientation (𝓡∂ (2 + 1)) U) (Λ : Skein.FramedLink (𝓡∂ (2 + 1)) U),
      oU.Preserves oX Subtype.val ∧ (Λ : Set U) = Subtype.val ⁻¹' LX ∧
      IsPairValue p A U oU Λ v := by
  obtain ⟨Φ, hΦ⟩ := Manifold.exists_diffeomorph_opens hj hinj himg
  have hΦo : (oM.restrictOpens V).Preserves (oX.restrictOpens U) Φ :=
    Manifold.Orientation.preserves_restrictOpens_of_comp hΦ
      (fun v => Φ.mdifferentiable (by simp) v) (fun x hx => (hj x hx).mdifferentiableAt (by simp))
      hjo
  have hΦo' : (oX.restrictOpens U).Preserves (oM.restrictOpens V) Φ.symm :=
    hΦo.of_inverse Φ.apply_symm_apply (Φ.mdifferentiable (by simp))
      (Φ.symm.mdifferentiable (by simp))
  constructor
  · rintro ⟨oV, Λ, hoV, hΛ, hv⟩
    obtain rfl := Manifold.Orientation.eq_restrictOpens_of_preserves hoV
    refine ⟨_, ⟨Φ '' (Λ : Set V), Skein.FramedLink.exists_bands_image_of_preserves Φ.contMDiff
      Φ.injective hΦo Λ⟩, oX.restrictOpens_preserves U, ?_,
      hv.of_homeomorph Φ.toHomeomorph Φ.contMDiff hΦo rfl⟩
    change Φ '' (Λ : Set V) = _
    rw [hΛ]
    ext u
    constructor
    · rintro ⟨x, hx, rfl⟩
      show (Φ x : X) ∈ LX
      rw [hΦ]
      exact (hL x x.2).1 hx
    · intro hu
      refine ⟨Φ.symm u, ?_, Φ.apply_symm_apply u⟩
      refine (hL _ (Φ.symm u).2).2 ?_
      rw [← hΦ, Φ.apply_symm_apply]
      exact hu
  · rintro ⟨oU, Λ, hoU, hΛ, hv⟩
    obtain rfl := Manifold.Orientation.eq_restrictOpens_of_preserves hoU
    refine ⟨_, ⟨Φ.symm '' (Λ : Set U), Skein.FramedLink.exists_bands_image_of_preserves
      Φ.symm.contMDiff Φ.symm.injective hΦo' Λ⟩, oM.restrictOpens_preserves V, ?_,
      hv.of_homeomorph Φ.symm.toHomeomorph Φ.symm.contMDiff hΦo' rfl⟩
    change Φ.symm '' (Λ : Set U) = _
    rw [hΛ]
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine (hL _ (Φ.symm u).2).2 ?_
      rw [← hΦ, Φ.apply_symm_apply]
      exact hu
    · intro hx
      refine ⟨Φ x, ?_, Φ.symm_apply_apply x⟩
      show (Φ x : X) ∈ LX
      rw [hΦ]
      exact (hL x x.2).1 hx

end Part

variable {E S E' : ExtendedSurface} {M : ExtendedBordismB E S} {N : ExtendedBordismB S E'}
  {X : ExtendedBordismB E E'} {j₁ : M.toBordismB.carrier → X.toBordismB.carrier}
  {j₂ : N.toBordismB.carrier → X.toBordismB.carrier}

/-- Along the empty surface the weights of a gluing add up. -/
theorem weight_eq_of_isGluing [IsEmpty S.surface.carrier] (hg : M.IsGluing N X j₁ j₂) :
    X.weight = M.weight + N.weight := by
  obtain ⟨-, β, -, hw⟩ := hg
  have : Subsingleton (AlgebraicTopology.singularCohomologyB ℝ S.surface.carrier ℝ 1) :=
    AlgebraicTopology.subsingleton_singularCohomology_of_isEmpty _ _ 1
  rw [hw, Subsingleton.elim (N.toBordismB.pullLagrangian E'.lagrangian) S.lagrangian,
    LinearMap.BilinForm.maslovIndexB_self_right_of_isotropic _ _ fun b _ b' _ => by
      rw [Subsingleton.elim b 0, map_zero, LinearMap.zero_apply], sub_zero]

/-- **The invariant `θ_p` is multiplicative for disjoint unions.** -/
theorem isExtendedValue_iff_of_isGluing [IsEmpty E.surface.carrier] [IsEmpty S.surface.carrier]
    [IsEmpty E'.surface.carrier] (hκ : kappa p A ≠ 0) (hg : M.IsGluing N X j₁ j₂)
    {L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier}
    {K : Skein.FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier}
    {LX : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier}
    (hLX : (LX : Set X.toBordismB.carrier) =
      j₁ '' (L : Set M.toBordismB.carrier) ∪ j₂ '' (K : Set N.toBordismB.carrier)) (z : ℂ) :
    IsExtendedValue p A X LX z ↔
      ∃ x y, IsExtendedValue p A M L x ∧ IsExtendedValue p A N K y ∧ z = x * y := by
  classical
  have hw := weight_eq_of_isGluing hg
  have hB := hg.1
  have hd₁ : ∀ w, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j₁ w ∧
      M.toBordismB.orientation.PreservesAt X.toBordismB.orientation j₁ w := fun w =>
    hB.2.2.2.1 w fun ⟨q, _⟩ => isEmptyElim q.2
  have hd₂ : ∀ w, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j₂ w ∧
      N.toBordismB.orientation.PreservesAt X.toBordismB.orientation j₂ w := fun w =>
    hB.2.2.2.2.1 w fun ⟨q, _⟩ => isEmptyElim q.2
  have hne : ∀ w₁ w₂, j₁ w₁ ≠ j₂ w₂ := fun w₁ w₂ h => by
    obtain ⟨y, -⟩ := (hB.eq_iff w₁ w₂).1 h
    exact isEmptyElim y
  have hL₁ : ∀ w, w ∈ (L : Set M.toBordismB.carrier) ↔ j₁ w ∈ (LX : Set X.toBordismB.carrier) :=
    fun w => by
      rw [hLX]
      refine ⟨fun h => Or.inl ⟨w, h, rfl⟩, ?_⟩
      rintro (⟨w', h, he⟩ | ⟨w', -, he⟩)
      · exact hB.injective_left he ▸ h
      · exact (hne w w' he.symm).elim
  have hL₂ : ∀ w, w ∈ (K : Set N.toBordismB.carrier) ↔ j₂ w ∈ (LX : Set X.toBordismB.carrier) :=
    fun w => by
      rw [hLX]
      refine ⟨fun h => Or.inr ⟨w, h, rfl⟩, ?_⟩
      rintro (⟨w', -, he⟩ | ⟨w', h, he⟩)
      · exact (hne w' w he).elim
      · exact hB.injective_right he ▸ h
  have hop₁ : IsOpenMap j₁ := IsLocalDiffeomorph.isOpenMap (n := ∞) fun w => (hd₁ w).1
  have hop₂ : IsOpenMap j₂ := IsLocalDiffeomorph.isOpenMap (n := ∞) fun w => (hd₂ w).1
  constructor
  · rintro ⟨-, -, n, U, v, hconn, hdisj, hcover, hval, rfl⟩
    have hsub : ∀ i, ¬ (U i : Set X.toBordismB.carrier) ⊆ range j₁ →
        (U i : Set X.toBordismB.carrier) ⊆ range j₂ := fun i hi => by
      rw [hB.range_right_eq_compl]
      exact fun x hx hx' => hi ((hconn i).isPreconnected.subset_isClopen hB.isClopen_range_left
        ⟨x, hx, hx'⟩)
    have hM := isExtendedValue_of_family (p := p) (A := A) ‹_› ‹_› M L
      (fun i : {i // (U i : Set X.toBordismB.carrier) ⊆ range j₁} =>
        ⟨j₁ ⁻¹' (U i.1 : Set X.toBordismB.carrier), (U i.1).2.preimage hB.continuous_left⟩)
      (fun i => v i.1)
      (fun i => (hconn i.1).preimage_of_isOpenMap hB.injective_left hop₁ i.2)
      (fun i k hik => by
        have h := Opens.coe_disjoint.2 (hdisj i.1 k.1 fun h => hik (Subtype.ext h))
        exact Opens.coe_disjoint.1 (h.preimage j₁))
      (eq_univ_of_forall fun x => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover ▸ mem_univ (j₁ x) :
          j₁ x ∈ ⋃ i, (U i : Set X.toBordismB.carrier))
        exact mem_iUnion.2 ⟨⟨i, (hconn i).isPreconnected.subset_isClopen hB.isClopen_range_left
          ⟨_, hi, mem_range_self x⟩⟩, hi⟩)
      fun i => (exists_isPairValue_iff (fun x _ => (hd₁ x).1) (fun x _ => (hd₁ x).2)
        hB.injective_left.injOn (image_preimage_eq_of_subset i.2) (fun x _ => hL₁ x) _).2
        (hval i.1)
    have hN := isExtendedValue_of_family (p := p) (A := A) ‹_› ‹_› N K
      (fun i : {i // ¬ (U i : Set X.toBordismB.carrier) ⊆ range j₁} =>
        ⟨j₂ ⁻¹' (U i.1 : Set X.toBordismB.carrier), (U i.1).2.preimage hB.continuous_right⟩)
      (fun i => v i.1)
      (fun i => (hconn i.1).preimage_of_isOpenMap hB.injective_right hop₂ (hsub i.1 i.2))
      (fun i k hik => by
        have h := Opens.coe_disjoint.2 (hdisj i.1 k.1 fun h => hik (Subtype.ext h))
        exact Opens.coe_disjoint.1 (h.preimage j₂))
      (eq_univ_of_forall fun x => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover ▸ mem_univ (j₂ x) :
          j₂ x ∈ ⋃ i, (U i : Set X.toBordismB.carrier))
        refine mem_iUnion.2 ⟨⟨i, fun h => ?_⟩, hi⟩
        obtain ⟨y, hy⟩ := h hi
        exact hne y x hy)
      fun i => (exists_isPairValue_iff (fun x _ => (hd₂ x).1) (fun x _ => (hd₂ x).2)
        hB.injective_right.injOn (image_preimage_eq_of_subset (hsub i.1 i.2))
        (fun x _ => hL₂ x) _).2 (hval i.1)
    refine ⟨_, _, hM, hN, ?_⟩
    rw [mul_mul_mul_comm, ← zpow_add₀ hκ, ← hw, Fintype.prod_subtype_mul_prod_subtype]
  · rintro ⟨-, -, ⟨-, -, n, V, v, hVc, hVd, hVu, hVv, rfl⟩,
      ⟨-, -, m, W, w, hWc, hWd, hWu, hWv, rfl⟩, rfl⟩
    let U : Fin n ⊕ Fin m → Opens X.toBordismB.carrier :=
      Sum.elim (fun i => ⟨j₁ '' (V i : Set M.toBordismB.carrier), hop₁ _ (V i).2⟩)
        fun i => ⟨j₂ '' (W i : Set N.toBordismB.carrier), hop₂ _ (W i).2⟩
    have h := isExtendedValue_of_family (p := p) (A := A) ‹_› ‹_› X LX U (Sum.elim v w) ?_ ?_ ?_ ?_
    · rw [Fintype.prod_sum_type, hw, zpow_add₀ hκ] at h
      simp only [Sum.elim_inl, Sum.elim_inr] at h
      rwa [mul_mul_mul_comm]
    · rintro (i | i)
      · exact (hVc i).image _ hB.continuous_left.continuousOn
      · exact (hWc i).image _ hB.continuous_right.continuousOn
    · rintro (i | i) (k | k) hik <;> rw [← Opens.coe_disjoint]
      · exact (disjoint_image_iff hB.injective_left).2 (Opens.coe_disjoint.2 (hVd i k fun h =>
          hik (congrArg _ h)))
      · exact disjoint_left.2 fun _ ⟨a, _, ha⟩ ⟨b, _, hb⟩ => hne a b (ha.trans hb.symm)
      · exact disjoint_left.2 fun _ ⟨a, _, ha⟩ ⟨b, _, hb⟩ => hne b a (hb.trans ha.symm)
      · exact (disjoint_image_iff hB.injective_right).2 (Opens.coe_disjoint.2 (hWd i k fun h =>
          hik (congrArg _ h)))
    · rw [iUnion_sum]
      show (⋃ i, j₁ '' (V i : Set M.toBordismB.carrier)) ∪
        (⋃ i, j₂ '' (W i : Set N.toBordismB.carrier)) = univ
      rw [← image_iUnion, ← image_iUnion, hVu, hWu, image_univ, image_univ, hB.range_union]
    · rintro (i | i)
      · exact (exists_isPairValue_iff (fun x _ => (hd₁ x).1) (fun x _ => (hd₁ x).2)
          hB.injective_left.injOn rfl (fun x _ => hL₁ x) _).1 (hVv i)
      · exact (exists_isPairValue_iff (fun x _ => (hd₂ x).1) (fun x _ => (hd₂ x).2)
          hB.injective_right.injOn rfl (fun x _ => hL₂ x) _).1 (hWv i)

end Checks.PointVectors
