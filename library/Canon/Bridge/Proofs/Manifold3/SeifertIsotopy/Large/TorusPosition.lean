/-
Two vertical tori are moved to meet in circles that are essential in the manifold.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Lemmas.NormalSurfaces.SeifertClass.CharTrace
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Large.CommonFibre.Transport
import Canon.Bridge.Proofs.Manifold3.SeifertIsotopy.Large.Position
import Canon.Bridge.Proofs.Manifold3.SeifertIsotopy.Large.SmoothEnds
import Canon.Manifold3.TorusDecomposition.Proofs.LeastPosition.Preimage
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.HalfSpaceModel
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.SmoothBalls
import Canon.Other.Proofs.Lemmas.Manifold.Pi1Injective.Range
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.ProductRegion.RimCircles

/-!
# Position of two collared tori

A collared torus in a smooth closed 3-manifold is moved by an isotopy supported in its collar to
a smooth two-sided surface. So in an irreducible manifold two collared tori that are injective on
fundamental groups are moved to meet in circles none of which is null-homotopic in the manifold.

## Main results

* `Manifold3.SeifertIsotopy.exists_smooth_collar`
* `Manifold3.SeifertIsotopy.exists_smooth_torus`
* `Manifold3.SeifertIsotopy.exists_position_tori`
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]

/-- **A smooth collar.** An isotopy supported in the collar of a torus makes a smaller collar of
the moved torus a local diffeomorphism. -/
theorem exists_smooth_collar {c : (Circle × Circle) × ℝ → M} (hc : IsOpenEmbedding c) :
    ∃ (G : M ≃ₜ M) (e : (Circle × Circle) × ℝ → M), Canon.IsIsotopicToIdRel (range c)ᶜ G ∧
      IsOpenEmbedding e ∧ IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ e ∧
      (∀ p, e (p, 0) = G (c (p, 0))) ∧ range e ⊆ range c := by
  obtain ⟨G, hG, hreg⟩ := exists_isIsotopicToIdRel_regular_embedding
    (I := ((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (by simp) hc
    (C := univ ×ˢ Icc (-2 : ℝ) 2) (K := ∅) (U := univ ×ˢ Ioo (-3 : ℝ) 3)
    (D := univ ×ˢ Icc (-3 : ℝ) 3) (isCompact_univ.prod isCompact_Icc) isClosed_empty
    (fun x hx => hx.elim) (isOpen_univ.prod isOpen_Ioo)
    (prod_mono subset_rfl (Icc_subset_Ioo (by norm_num) (by norm_num)))
    (isCompact_univ.prod isCompact_Icc) (prod_mono subset_rfl Ioo_subset_Icc_self)
  have hG' : Canon.IsIsotopicToIdRel (range c)ᶜ G :=
    hG.mono fun y hy => .inl fun h => hy (image_subset_range _ _ h)
  let w : (Circle × Circle) × ℝ → (Circle × Circle) × ℝ := fun q => (q.1, Real.arctan q.2)
  have hw : IsOpenEmbedding w := IsOpenEmbedding.id.prodMap
    ⟨Real.arctan_strictMono.isEmbedding_of_ordConnected
      (by rw [Real.range_arctan]; exact ordConnected_Ioo),
      by rw [Real.range_arctan]; exact isOpen_Ioo⟩
  let e : (Circle × Circle) × ℝ → M := G ∘ c ∘ w
  have he : IsOpenEmbedding e := G.isOpenEmbedding.comp (hc.comp hw)
  have hloc : IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ e := fun q => by
    have h1 := isLocalDiffeomorph_of_deriv_ne_zero (h := Real.arctan) Real.contDiff_arctan
      fun t => by rw [Real.deriv_arctan]; positivity
    have h2 : w q ∈ (univ : Set (Circle × Circle)) ×ˢ Icc (-2 : ℝ) 2 :=
      ⟨trivial, by linarith [Real.neg_pi_div_two_lt_arctan q.2, Real.pi_le_four],
        by linarith [Real.arctan_lt_pi_div_two q.2, Real.pi_le_four]⟩
    exact ((((Diffeomorph.refl ((𝓡 1).prod (𝓡 1)) (Circle × Circle) ∞).isLocalDiffeomorph
      q.1).prodMap (h1 q.2))).comp (K := 𝓡 3) (P := M) (hreg _ (Or.inl h2))
  refine ⟨G, e, hG', he, hloc, fun p => by simp [e, w], ?_⟩
  rintro _ ⟨q, rfl⟩
  by_contra hq
  obtain ⟨H, -, -, h1, hA⟩ := hG'
  have hfix : G (e q) = e q := congrArg Prod.snd ((h1 _).symm.trans (hA 1 _ hq))
  exact hq ⟨w q, (G.injective hfix).symm⟩

/-- **Smoothing a collared torus** by an isotopy supported in the collar. -/
theorem exists_smooth_torus {c : (Circle × Circle) × ℝ → M} (hc : IsOpenEmbedding c) :
    ∃ G : M ≃ₜ M, Canon.IsIsotopicToIdRel (range c)ᶜ G ∧
      (letI := Canon.spaceHalfCharts M
       haveI := Canon.isManifold_spaceHalfCharts M
       Canon.IsSmoothTwoSidedSurface (G '' range fun p => c (p, 0))) := by
  obtain ⟨G, e, hG, he, hloc, he0, -⟩ := exists_smooth_collar hc
  refine ⟨G, hG, ?_⟩
  let Φ := hloc.toPartialDiffeomorphOfInjective he.injective
  let f : M → ℝ := fun y => (Φ.invFun y).2
  have hfe : ∀ q, f (e q) = q.2 := fun q => congrArg Prod.snd (Φ.left_inv' (mem_univ q))
  have hf : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ f (range e) :=
    contMDiff_snd.comp_contMDiffOn Φ.contMDiffOn_invFun
  have hlevel : Canon.IsEndLevel e f := by
    refine ⟨hf, ?_, 1, fun a t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
    · rintro _ ⟨q, rfl⟩ - h0
      have hd := mfderiv_comp q
        ((hf.contMDiffAt (he.isOpen_range.mem_nhds (mem_range_self q))).mdifferentiableAt
          (by simp)) (hloc.contMDiff.mdifferentiableAt (by simp) (x := q))
      rw [show f ∘ e = Prod.snd from funext hfe, h0, mfderiv_snd] at hd
      exact one_ne_zero (α := ℝ) (DFunLike.congr_fun hd (0, (1 : ℝ)))
    · rw [hfe]; dsimp only; linarith
    · rw [hfe]; dsimp only; linarith
  convert hlevel.isSmoothTwoSidedSurface_endZeros he using 1
  ext y
  constructor
  · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
    have h0 : G (c (p, 0)) = e (p, 0) := (he0 p).symm
    exact ⟨⟨(p, 0), h0.symm⟩, h0 ▸ hfe _⟩
  · rintro ⟨⟨⟨p, t⟩, rfl⟩, h0⟩
    obtain rfl : t = 0 := (hfe (p, t)).symm.trans h0
    exact ⟨c (p, 0), ⟨p, rfl⟩, (he0 p).symm⟩

/-- The torus is no sphere. -/
theorem isEmpty_torus_homeomorph_sphere :
    IsEmpty (Circle × Circle ≃ₜ Metric.sphere (0 : E3) 1) := by
  refine ⟨fun e => ?_⟩
  have := Canon.simplyConnectedSpace_sphere (E := E3) (by simp)
  have : SimplyConnectedSpace (Circle × Circle) := e.toHomotopyEquiv.simplyConnectedSpace
  have h := congrArg (fun z => (FundamentalGroup.torusEquiv (1 : Circle) (1 : Circle) z).2)
    (Subsingleton.elim (NormalSurfaces.SeifertClass.torusClass (1, 1) 0 1) 1)
  replace h := h.trans
    (congrArg Prod.snd (map_one (FundamentalGroup.torusEquiv (1 : Circle) (1 : Circle))))
  rw [NormalSurfaces.SeifertClass.torusEquiv_torusClass ((1, 1) : Circle × Circle)] at h
  exact one_ne_zero (α := ℤ) (Multiplicative.ofAdd.injective (h.trans ofAdd_zero.symm))

omit [T2Space M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] in
/-- An embedded torus that is injective on groups has an injective image. -/
theorem isPi1Injective_range_of_injective_map {τ : C(Circle × Circle, M)} (hi : IsEmbedding τ)
    (hinj : ∀ p, Injective (FundamentalGroup.map τ p)) : Canon.IsPi1Injective (range τ) :=
  Canon.isPi1Injective_range hi fun a l hl => Path.Homotopic.Quotient.eq.1
    ((Canon.fundamentalGroup_map_injective_iff τ a).1 (hinj a) (.mk l)
      (Path.Homotopic.Quotient.eq.2 hl))

/-- **Position of two tori.** In a closed irreducible oriented manifold an isotopy moves the
second of two collared tori that are injective on groups so that they meet in embedded circles,
none of them null-homotopic in the manifold. -/
theorem exists_position_tori [CompactSpace M] (o : Manifold.Orientation (𝓡 3) M)
    (hirr : Manifold3.IsIrreducible M) {τ σ : C(Circle × Circle, M)}
    {c d : (Circle × Circle) × ℝ → M} (hc : IsOpenEmbedding c) (hcτ : ∀ p, c (p, 0) = τ p)
    (hd : IsOpenEmbedding d) (hdσ : ∀ p, d (p, 0) = σ p)
    (hτ : ∀ p, Injective (FundamentalGroup.map τ p))
    (hσ : ∀ p, Injective (FundamentalGroup.map σ p)) :
    ∃ h : M ≃ₜ M, Canon.IsIsotopicToIdRel ∅ h ∧ ∀ x ∈ range τ ∩ h '' range σ,
      ∃ γ : C(Circle, M), Injective γ ∧ x ∈ range γ ∧ range γ ⊆ range τ ∩ h '' range σ ∧
        ¬ γ.Nullhomotopic := by
  have := ChartedSpace.secondCountable_of_sigmaCompact E3 M
  have hor := Canon.isOrientableManifold_of_manifoldOrientation o.toOther
  have hB : Canon.Chartwise.SpheresBoundBalls (univ : Set M) :=
    Canon.Chartwise.spheresBoundBalls_univ_of_isIrreducible o.toOther
      (hirr.toOther TopManifold.IsTopologicalManifold.of_chartedSpace_euclideanSpace)
  have hτc : range τ = range fun p => c (p, 0) := congrArg range (funext fun p => (hcτ p).symm)
  have hσd : range σ = range fun p => d (p, 0) := congrArg range (funext fun p => (hdσ p).symm)
  have hτe : IsEmbedding τ := by
    rw [show (τ : Circle × Circle → M) = fun p => c (p, 0) from funext fun p => (hcτ p).symm]
    exact hc.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  have hσe : IsEmbedding σ := by
    rw [show (σ : Circle × Circle → M) = fun p => d (p, 0) from funext fun p => (hdσ p).symm]
    exact hd.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  obtain ⟨G₁, hG₁, hS⟩ := exists_smooth_torus hc
  obtain ⟨G₂, hG₂, hT⟩ := exists_smooth_torus hd
  rw [← hτc] at hS
  rw [← hσd] at hT
  set S := G₁ '' range τ
  set T := G₂ '' range σ
  have eS : Circle × Circle ≃ₜ S := hτe.toHomeomorph.trans (G₁.image _)
  have eT : Circle × Circle ≃ₜ T := hσe.toHomeomorph.trans (G₂.image _)
  have hconn : IsConnected (univ : Set (Circle × Circle)) := isConnected_univ
  obtain ⟨ψ, hψ, ⟨X⟩, hcirc, hinj⟩ := exists_position hor hB (Homeomorph.refl M) (S := S) hS
    (NormalSurfaces.TorusUniqueness.manifoldInterior_eq_univ_of_torus eS)
    ((isConnected_range τ.continuous).image G₁ G₁.continuous.continuousOn)
    ((isPi1Injective_range_of_injective_map hτe hτ).image G₁) (T := T) hT
    (NormalSurfaces.TorusUniqueness.manifoldInterior_eq_univ_of_torus eT)
    ((isConnected_range σ.continuous).image G₂ G₂.continuous.continuousOn)
    ((isPi1Injective_range_of_injective_map hσe hσ).image G₂)
    ⟨fun e => isEmpty_torus_homeomorph_sphere.false (eT.trans e)⟩
  simp only [Homeomorph.refl_apply, id_eq, image_id'] at X hcirc hinj
  refine ⟨(G₂.trans ψ).trans G₁.symm, ((hG₂.mono (empty_subset _)).trans hψ).trans
    (hG₁.symm.mono (empty_subset _)), fun x hx => ?_⟩
  have himg : ((G₂.trans ψ).trans G₁.symm) '' range σ = G₁.symm '' (ψ '' T) := by
    simp only [T, ← image_comp]
    rfl
  rw [himg] at hx ⊢
  have hmem : ∀ y, y ∈ range τ ∩ G₁.symm '' (ψ '' T) ↔ G₁ y ∈ S ∩ ψ '' T := fun y => by
    rw [G₁.symm.image_eq_preimage_symm, Homeomorph.symm_symm]
    exact and_congr (G₁.injective.mem_set_image).symm Iff.rfl
  obtain ⟨γ, hγ, hxγ, hγr⟩ := hcirc _ ((hmem x).1 hx)
  refine ⟨(G₁.symm : C(M, M)).comp γ, G₁.symm.injective.comp hγ, ?_, ?_, fun hn => ?_⟩
  · obtain ⟨u, hu⟩ := hxγ
    exact ⟨u, show G₁.symm (γ u) = x by rw [hu, G₁.symm_apply_apply]⟩
  · rintro _ ⟨u, rfl⟩
    refine (hmem _).2 ?_
    show G₁ (G₁.symm (γ u)) ∈ _
    rw [G₁.apply_symm_apply]
    exact hγr (mem_range_self u)
  have hY : Canon.HasPlaneCharts ↥(S ∩ univ) := fun z => by
    obtain ⟨φ, hφ⟩ := Canon.hasPlaneCharts_of_manifoldInterior_eq_univ
      (NormalSurfaces.TorusUniqueness.manifoldInterior_eq_univ_of_torus eS) ⟨z.1, z.2.1⟩
    exact ⟨(Homeomorph.setCongr (inter_univ S)).toOpenPartialHomeomorph.trans φ, ⟨trivial, hφ⟩⟩
  refine hinj.not_nullhomotopic_circle hγ hγr ((X.isClopen_of_mem_circlesIn hY (c := range γ)
    ⟨γ, hγ, rfl, hγr.trans fun z hz => ⟨hz, trivial⟩⟩).preimage
      (f := fun w : ↥(S ∩ ψ '' T) => (⟨w.1, w.2, trivial⟩ : ↥(S ∩ ψ '' T ∩ univ))) (by fun_prop)) ?_
  have h := hn.comp_right (G₁ : C(M, M))
  convert h using 1
  exact ContinuousMap.ext fun u => (G₁.apply_symm_apply (γ u)).symm

end Manifold3.SeifertIsotopy

end
