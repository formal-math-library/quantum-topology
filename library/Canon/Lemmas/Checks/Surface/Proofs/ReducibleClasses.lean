/-
Reducible mapping classes permute the isotopy classes of disjoint curves.
-/
import Canon.Bridge.Proofs.Surface.HomotopicallyAperiodic.SmoothReducible
import Canon.Lemmas.Surface.CurveGraph.MulticurvePeriodic

/-!
# Reducible classes by isotopy classes of curves

Birman and Brendle (p. 72) call a mapping class reducible when it preserves up to isotopy a family
of disjoint nontrivial curves, a curve standing for its isotopy class. So every curve of the family
goes to a curve isotopic to some curve of the family, one isotopy for each curve.
`Surface.IsReducibleClass` asks for one isotopy of the union. The two agree, as disjoint curves on
a surface that are isotopic one by one are isotopic all together.

## Main results

* `Checks.ReducibleClasses.isotopicB_iUnion`: isotopic one by one, so isotopic together.
* `Checks.ReducibleClasses.isReducibleClass_iff`: the two definitions of reducible classes.
-/

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Checks.ReducibleClasses

open Surface

/-- Isotopic homeomorphisms have isotopic images of a subset. -/
theorem isotopicB_image {X : Type*} [TopologicalSpace X] {G : Subgroup (X ≃ₜ X)} {f g : X ≃ₜ X}
    (h : Homeomorph.IsotopicThrough G f g) (C : Set X) : IsotopicB (f '' C) (g '' C) := by
  obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 h
  choose k hk hkF using hF
  refine .of_ambientIsotopic ⟨fun t => f.symm.trans (k t), ?_, Homeomorph.ext fun x => ?_, ?_⟩
  · simp only [Homeomorph.trans_apply, hkF]
    fun_prop
  · simp [hkF, h0]
  · simp [image_image, hkF, h1]

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N] [IsManifold (𝓡 2) ∞ N] {U : Opens N}

/-- Let `C₁, …, Cₙ` be disjoint essential curves in an open part of a closed oriented surface and
`D₁, …, Dₙ` disjoint subsets. If `Cᵢ` is isotopic to `Dᵢ` for each `i`, then the unions are
isotopic. -/
theorem isotopicB_iUnion (o : Manifold.Orientation (𝓡 2) U) {n : ℕ} {C D : Fin n → Set U}
    (hC : ∀ i, IsEssentialCurve (C i)) (hCd : Pairwise (Disjoint on C))
    (hDd : Pairwise (Disjoint on D)) (h : ∀ i, IsotopicB (C i) (D i)) :
    IsotopicB (⋃ i, C i) (⋃ i, D i) := by
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) N
  have hD : ∀ i, IsSimpleClosedCurve (D i) := fun i => (h i).isSimpleClosedCurve (hC i).1
  obtain ⟨x, G, hG, hG0, hx⟩ := exists_smooth_family U (fun i => (hC i).1) hCd
  obtain ⟨y, K, hK, hK0, hy⟩ := exists_smooth_family U hD hDd
  have hxd : Pairwise fun i j => Disjoint (x i).range (x j).range := fun i j hij => by
    show Disjoint (x i).range (x j).range
    rw [← hx i, ← hx j]
    exact (disjoint_image_iff (G 1).injective).2 (hCd hij)
  have hyd : Pairwise fun i j => Disjoint (y i).range (y j).range := fun i j hij => by
    show Disjoint (y i).range (y j).range
    rw [← hy i, ← hy j]
    exact (disjoint_image_iff (K 1).injective).2 (hDd hij)
  have hxy : ∀ i, CurveHomotopic (x i).range (y i).range := fun i =>
    (hx i ▸ CurveHomotopic.of_isotopy hG hG0 (hC i).1).symm.trans
      ((CurveHomotopic.of_isotopicB (hC i).1 (h i)).trans
        (hy i ▸ CurveHomotopic.of_isotopy hK hK0 (hD i)))
  have hxC : IsotopicB (⋃ i, C i) (⋃ i, (x i).range) :=
    .of_ambientIsotopic ⟨G, hG, hG0, by simp_rw [image_iUnion, hx]⟩
  have hyD : IsotopicB (⋃ i, D i) (⋃ i, (y i).range) :=
    .of_ambientIsotopic ⟨K, hK, hK0, by simp_rw [image_iUnion, hy]⟩
  refine hxC.trans (IsotopicB.trans ?_ hyD.symm)
  -- the surface over the half-plane
  obtain ⟨M, _, _, _, o', Φ, -⟩ :=
    Manifold.exists_overHalfSpace (m := 2) finrank_euclideanSpace_fin o
  have : T2Space M := Φ.toHomeomorph.t2Space
  have : SecondCountableTopology M := Φ.toHomeomorph.symm.secondCountableTopology
  have : BoundarylessManifold (𝓡∂ 2) M := ⟨fun p =>
    ((Φ.symm.isLocalDiffeomorph p).isInteriorPoint_iff (by simp)).2
      BoundarylessManifold.isInteriorPoint⟩
  have hnc : ∀ i, ¬ IsContractibleCurve (x i).range := fun i hc =>
    (hx i ▸ (hC i).image (G 1)).2.1 <| by
      have :=
        (CurveSystem.isContractibleCurve_image_homeomorph hc Φ.toHomeomorph).boundsDisk_halfSpace
      exact (boundsDisk_image_homeomorph Φ.toHomeomorph _).1 this
  choose c hc hcr hct using fun i => exists_circleParam (x i)
  choose d hd hdr hdt using fun i => exists_circleParam (y i)
  choose ε hε hH using fun i => exists_loopHomotopic_of_curveHomotopic (hxy i)
    (hc i) (hcr i) (hd i) (hdr i)
  have hγ : IsCurveSystem fun i t => Φ ((x i).toFun t) := by
    have := Canon.isCurveSystem_comp Φ hxd (δ := fun _ => 1) fun _ => .inl rfl
    simp only [one_mul] at this
    exact this
  have hγ' : IsCurveSystem fun i t => Φ ((y i).toFun (ε i * t)) :=
    Canon.isCurveSystem_comp Φ hyd hε
  obtain ⟨-, hs⟩ :=
    FurtherProofs.CurveIsotopy.smoothIsotopic_of_forall_not_loopHomotopic o' hγ hγ'
    (fun i z hz => hnc i ⟨c i, hc i, hcr i, Φ.symm z, by
      refine (hz.comp Φ.symm.continuous).homotopic
        (c := c i) (c' := ContinuousMap.const _ _) (fun s => ?_) fun s => rfl
      simp [hct]⟩)
    fun i => by
      have := (hH i).comp Φ.continuous
      simpa [comp_def, hct, hdt] using this
  have hxr : ∀ i, range (fun t => Φ ((x i).toFun t)) = Φ '' (x i).range := fun i => by
    rw [Canon.SimpleClosedCurve.range, ← range_comp]
    rfl
  have hyr : ∀ i, range (fun t => Φ ((y i).toFun (ε i * t))) = Φ '' (y i).range :=
    fun i => (y i).range_comp_mul Φ (hε i)
  have him := hs.isotopic.image Φ.symm.toHomeomorph
  simp only [hxr, hyr, ← image_iUnion] at him
  simpa [image_image] using him

/-- The class of a homeomorphism `φ` of an open part of a closed oriented surface is reducible
exactly when `φ` carries each curve of some essential multicurve to a curve isotopic to one of the
multicurve. -/
theorem isReducibleClass_iff (o : Manifold.Orientation (𝓡 2) U) (φ : homeoGroup o (∅ : Set U)) :
    IsReducibleClass (QuotientGroup.mk φ : HomeoMod o (∅ : Set U)) ↔
      ∃ 𝒞 : Set (Set U), IsEssentialMulticurve 𝒞 ∧
        ∀ C ∈ 𝒞, ∃ D ∈ 𝒞, IsotopicB (φ.1 '' C) D := by
  constructor
  · rintro ⟨ψ, hψ, 𝒞, h𝒞, hiso⟩
    refine ⟨𝒞, h𝒞, fun C hC => ?_⟩
    obtain ⟨D, hD, hCD⟩ := h𝒞.exists_isotopicB ψ.1 hiso hC
    exact ⟨D, hD, (isotopicB_image (HomeoMod.mk_eq_mk_iff.1 hψ.symm) C).trans hCD⟩
  · rintro ⟨𝒞, h𝒞, hφ⟩
    refine ⟨φ, rfl, 𝒞, h𝒞, ?_⟩
    have := h𝒞.2.1.to_subtype
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin 𝒞
    choose τ hτ hφτ using fun C : 𝒞 => hφ C.1 C.2
    have hinj : Injective τ := fun C D hCD => by
      by_contra hne
      refine (h𝒞.2.2.2 C.2 D.2 (Subtype.coe_injective.ne hne)).2 ?_
      have := ((hφτ C).trans (hCD ▸ (hφτ D).symm)).image φ.1.symm
      simpa [image_image] using this
    have hsurj : Surjective fun C : 𝒞 => (⟨τ C, hτ C⟩ : 𝒞) :=
      Finite.surjective_of_injective fun C D h => hinj (congrArg Subtype.val h)
    have h1 := isotopicB_iUnion o (C := fun i => φ.1 '' (e.symm i).1) (D := fun i => τ (e.symm i))
      (fun i => (h𝒞.2.2.1 _ (e.symm i).2).image φ.1)
      (fun i j hij => (disjoint_image_iff φ.1.injective).2
        (h𝒞.2.2.2 (e.symm i).2 (e.symm j).2
          (Subtype.coe_injective.ne (e.symm.injective.ne hij))).1)
      (fun i j hij => (h𝒞.2.2.2 (hτ _) (hτ _) (hinj.ne (e.symm.injective.ne hij))).1)
      fun i => hφτ _
    have h2 : ⋃ i, φ.1 '' (e.symm i).1 = φ.1 '' ⋃₀ 𝒞 := by
      rw [← image_iUnion, e.symm.surjective.iUnion_comp fun C : 𝒞 => C.1, sUnion_eq_iUnion]
    have h3 : ⋃ i, τ (e.symm i) = ⋃₀ 𝒞 := by
      rw [e.symm.surjective.iUnion_comp τ, sUnion_eq_iUnion]
      exact hsurj.iUnion_comp fun C : 𝒞 => C.1
    rwa [h2, h3] at h1

end Checks.ReducibleClasses
