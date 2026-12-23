/-
Stacking the loop round one hole over the standard handlebody.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.GraphVector
import Canon.Other.Proofs.Lemmas.Skein.IsotopyFamily
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.CircleStrand
import Canon.Other.Proofs.Lemmas.TQFT.Handlebody.Gates

/-!
# The loop round one hole as a factor

Stacking the loop round one hole over a vector adds a longitude of that hole above it, so it
inserts an innermost strand in the petal of the hole.

## Main results

* `Canon.BHMVPlanar.stateMul_vector`: a product of vectors of links is the vector of the union of
  the squeezed links;
* `Canon.BHMVPlanar.adds_stateMul_loopVector`: stacking the loop adds longitudes;
* `Canon.BHMVPlanar.stateMul_loopVector_rowVector`: it inserts an innermost strand.
-/

noncomputable section

open Set Function
open Canon.PlanarMatching (petalSize)
open Canon.StrandShift (rowOffset)
open Canon.Skein.Torus (planeManifoldOrientation)
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

open Canon.Skein (LoopShape)

variable {g : ℕ} {R : Type*} [CommRing R] {A : Rˣ}

/-- A link in the range of an injective immersion between spaces of dimension three is the image
of one. -/
theorem exists_map_eq_of_range {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {f : M → standardHandlebodyUnion [g]} (hf : ContMDiff I (𝓡 3) ∞ f) (hinj : Injective f)
    (himm : ∀ x, Injective (mfderiv I (𝓡 3) f x)) (hE : Module.finrank ℝ E = 3)
    (L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])) (hL : L.image ⊆ range f) :
    ∃ M', FramedLink.map M' hf hinj himm = L :=
  FramedLink.exists_map_eq hf hinj (fun x => ⟨himm x,
    @LinearMap.injective_iff_surjective_of_finrank_eq_finrank ℝ E _ _ _
      (EuclideanSpace ℝ (Fin 3)) _ _ _ _ (hE.trans finrank_euclideanSpace_fin.symm)
      (mfderiv I (𝓡 3) f x).toLinearMap |>.1 (himm x)⟩) L hL

/-- Squeezed links in the two halves are disjoint. -/
theorem disjoint_image_squeezes (M K : FramedLink (𝓡 3) (standardHandlebodyUnion [g])) :
    Disjoint (M.map (contMDiff_upperSqueeze g) (upperSqueeze_injective g)
        (isOrientationPreserving_upperSqueeze g).injective_mfderiv).image
      (K.map (contMDiff_lowerSqueeze g) (lowerSqueeze_injective g)
        (isOrientationPreserving_lowerSqueeze g).injective_mfderiv).image := by
  rw [FramedLink.image_map, FramedLink.image_map]
  exact (disjoint_range_upperSqueeze_lowerSqueeze g).mono (image_subset_range _ _)
    (image_subset_range _ _)

/-- The product of the vectors of two links is the vector of the union of the squeezed links, the
first in the upper half. -/
theorem stateMul_vector (M K : FramedLink (𝓡 3) (standardHandlebodyUnion [g])) :
    stateMul g R A (bhmvStateSpace.vector R A M) (bhmvStateSpace.vector R A K) =
      bhmvStateSpace.vector R A
        ((M.map (contMDiff_upperSqueeze g) (upperSqueeze_injective g)
          (isOrientationPreserving_upperSqueeze g).injective_mfderiv).union
        (K.map (contMDiff_lowerSqueeze g) (lowerSqueeze_injective g)
          (isOrientationPreserving_lowerSqueeze g).injective_mfderiv)
        (disjoint_image_squeezes M K)) := by
  have hpre := fun L : FramedLink (𝓡 3) (standardHandlebodyUnion [g]) =>
    exists_map_eq_of_range (contMDiff_thickenedRegionMap g)
      (leftInverse_thickenedRegionInv g).injective
      (isOrientationPreserving_thickenedRegionMap g).injective_mfderiv
      (by simp [Module.finrank_prod]) L
      (by rw [(rightInverse_thickenedRegionInv g).surjective.range_eq]; exact subset_univ _)
  obtain ⟨M', rfl⟩ := hpre M
  obtain ⟨K', rfl⟩ := hpre K
  have e : ∀ L : FramedLink (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (planarRegion g × openUnitInterval),
      bhmvStateSpace.vector R A (L.map (contMDiff_thickenedRegionMap g)
        (leftInverse_thickenedRegionInv g).injective
        (isOrientationPreserving_thickenedRegionMap g).injective_mfderiv) =
      regionState g R A (SkeinAlgebra.mk _ R A L) := fun L => by
    rw [regionState, LinearMap.comp_apply, regionSkein_mk]
    rfl
  rw [e, e, stateMul_regionState, regionState, LinearMap.comp_apply, regionSkein_mul,
    regionSkein_mk, regionSkein_mk, SkeinModule.union₂_mk]
  rfl

/-- Between the full height and the half. -/
private def shrinkFactor (s : ℝ) : ℝ := 1 - 1 / 2 * Real.smoothTransition s

private theorem shrinkFactor_mem (s : ℝ) : shrinkFactor s ∈ Icc (1 / 2 : ℝ) 1 := by
  have h0 := Real.smoothTransition.nonneg s
  have h1 := Real.smoothTransition.le_one s
  constructor <;> unfold shrinkFactor <;> linarith

/-- The handlebody squeezed towards the bottom, from the identity to its lower half. -/
private def shrinkFamily (g : ℕ) (s : ℝ) (x : standardHandlebodyUnion [g]) :
    standardHandlebodyUnion [g] :=
  ⟨heightAffine 0 (shrinkFactor s) x, heightAffine_mem g le_rfl
    (lt_of_lt_of_le (by norm_num) (shrinkFactor_mem s).1)
    (by linarith [(shrinkFactor_mem s).2]) x⟩

private theorem shrinkFamily_spec :
    ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞
        (fun p : ℝ × standardHandlebodyUnion [g] => shrinkFamily g p.1 p.2) ∧
      (∀ s, Injective (shrinkFamily g s)) ∧
      (∀ s x, Injective (mfderiv (𝓡 3) (𝓡 3) (shrinkFamily g s) x)) ∧
      shrinkFamily g 0 = id ∧ shrinkFamily g 1 = lowerSqueeze g := by
  have hne : ∀ s, shrinkFactor s ≠ 0 := fun s => (lt_of_lt_of_le (by norm_num)
    (shrinkFactor_mem s).1).ne'
  have hd : ContDiff ℝ ∞ shrinkFactor :=
    contDiff_const.sub (contDiff_const.mul Real.smoothTransition.contDiff)
  have hsm : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞
      (fun p : ℝ × standardHandlebodyUnion [g] => shrinkFamily g p.1 p.2) := fun p => by
    refine (ContMDiffWithinAt.subtypeVal_comp_iff _ _ univ p).1 ?_
    have h : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) =>
        heightAffine 0 (shrinkFactor q.1) q.2 := by
      refine (contDiff_piLp' 2) fun k => ?_
      fin_cases k <;> simp [heightAffine] <;> fun_prop
    exact ((h.contMDiff.comp ((contMDiff_fst (I := 𝓘(ℝ))).prodMk_space
      (contMDiff_subtype_val.comp contMDiff_snd))) p).contMDiffWithinAt
  refine ⟨hsm, fun s x y h => Subtype.ext ((heightAffine_leftInverse (hne s)).injective
    (congrArg Subtype.val h :)), fun s x => ?_, funext fun x => Subtype.ext ?_,
    funext fun x => Subtype.ext ?_⟩
  · refine Injective.of_comp (f := mfderiv (𝓡 3) (𝓡 3)
      (Subtype.val : standardHandlebodyUnion [g] → EuclideanSpace ℝ (Fin 3))
      (shrinkFamily g s x)) ?_
    have h2 : MDifferentiableAt (𝓡 3) (𝓡 3) (shrinkFamily g s) x :=
      (hsm.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
    have e := mfderiv_comp (g := (Subtype.val : standardHandlebodyUnion [g] → _)) (I'' := 𝓡 3) x
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)) h2
    rw [← ContinuousLinearMap.coe_comp, ← e,
      show Subtype.val ∘ shrinkFamily g s = heightAffine 0 (shrinkFactor s) ∘ Subtype.val from rfl,
      mfderiv_comp x ((contMDiff_heightAffine _ _).mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))]
    exact ((isOrientationPreserving_heightAffine _ (lt_of_lt_of_le (by norm_num)
      (shrinkFactor_mem s).1)).injective_mfderiv _).comp
        ((isOrientationPreserving_standardHandlebodyOrientation [g]).injective_mfderiv x)
  · show heightAffine 0 (shrinkFactor 0) x.1 = x.1
    refine PiLp.ext fun k => ?_
    fin_cases k <;> simp [heightAffine, shrinkFactor, Real.smoothTransition.zero]
  · show heightAffine 0 (shrinkFactor 1) x.1 = heightAffine 0 (1 / 2) x.1
    simp only [shrinkFactor, Real.smoothTransition.one]
    norm_num

/-- Some vector has as its stacking an operator that adds longitudes round the hole `j`. -/
theorem exists_adds_stateMul (j : Fin g) :
    ∃ v : bhmvStateSpace R A [g], (longitudeKind (genera := [g]) 0
      (⟨j, by simp⟩ : Fin [g][((0 : Fin [g].length) : ℕ)])).Adds (stateMul g R A v) := by
  set P : Fin [g][((0 : Fin [g].length) : ℕ)] := ⟨j, by simp⟩
  set κ := longitudeKind (genera := [g]) 0 P with hκ
  let S₁ : LoopShape := circleShape (genera := [g]) 0 P (3 / 4)
  have hS₁ : κ.Allowed S₁ := ⟨3 / 4, by norm_num, rfl⟩
  obtain ⟨M₁, hM₁⟩ := exists_inSpace_eq (genera := [g]) (K := κ.link S₁)
    (by rw [LoopKind.image_link]; exact κ.image_subset hS₁)
  -- the circle is in the upper half
  obtain ⟨M₀, hM₀⟩ := exists_map_eq_of_range (contMDiff_upperSqueeze g) (upperSqueeze_injective g)
    (isOrientationPreserving_upperSqueeze g).injective_mfderiv finrank_euclideanSpace_fin M₁
    fun x hx => by
      have hx3 : (x : EuclideanSpace ℝ (Fin 3)) ∈ κ.toFun '' S₁.curve := by
        rw [← LoopKind.image_link, ← hM₁, inSpace, FramedLink.image_map]
        exact mem_image_of_mem _ hx
      obtain ⟨p, ⟨a, b, -, -, -, p2⟩, hp⟩ := hx3
      have h2 : (x : EuclideanSpace ℝ (Fin 3)) 2 = 3 / 4 := by rw [← hp]; exact p2
      refine ⟨⟨heightAffine (-(1 / 2) / (1 / 2)) (1 / 2)⁻¹ x, ?_⟩, Subtype.ext
        (heightAffine_rightInverse (by norm_num) _)⟩
      refine mem_union_singleton.2 ⟨by simpa using (mem_union_singleton.1 x.2).1, ?_, ?_⟩ <;>
        rw [heightAffine_two, h2] <;> norm_num
  refine ⟨bhmvStateSpace.vector R A M₀, fun K S hS hSK => ?_⟩
  obtain ⟨h, hh, rfl⟩ := hS
  have hh' : h ∈ Ioo (0 : ℝ) 1 := by simpa using hh
  have hlow : ∀ x ∈ K.image, (x : EuclideanSpace ℝ (Fin 3)) 2 < h := fun x hx =>
    hSK x (by rw [inSpace, FramedLink.image_map]; exact mem_image_of_mem _ hx)
      (by simpa using (mem_union_singleton.1 x.2).2)
  obtain ⟨MS, hMS⟩ := exists_inSpace_eq (genera := [g])
    (K := κ.link (circleShape (genera := [g]) 0 P h))
    (by rw [LoopKind.image_link]; exact κ.image_subset ⟨h, hh, rfl⟩)
  obtain ⟨hfam, hkinj, hkimm, hk0, hk1⟩ := shrinkFamily_spec (g := g)
  have hΦ := FramedLink.isSmoothFamily_map K hfam hkinj hkimm
  have himg : ∀ s, (hΦ.member s).image = shrinkFamily g s '' K.image := fun s => by
    exact (FramedLink.image_map K (f := shrinkFamily g s)
      (hfam.comp (contMDiff_const.prodMk contMDiff_id)) (hkinj s) (hkimm s))
  have hbelow : ∀ s, ∀ x ∈ (hΦ.member s).image, (x : EuclideanSpace ℝ (Fin 3)) 2 < h := fun s => by
    rw [himg]
    rintro _ ⟨x, hx, rfl⟩
    have hz := (mem_union_singleton.1 x.2).2.1
    show heightAffine 0 (shrinkFactor s) x.1 2 < h
    rw [heightAffine_two, zero_add]
    nlinarith [hlow x hx, (shrinkFactor_mem s).2]
  have hMSd : ∀ (N : FramedLink (𝓡 3) (standardHandlebodyUnion [g])),
      (∀ x ∈ N.image, (x : EuclideanSpace ℝ (Fin 3)) 2 < h) → Disjoint MS.image N.image := by
    intro N hN
    refine disjoint_left.2 fun x hx hxN => ?_
    have : (x : EuclideanSpace ℝ (Fin 3)) ∈
        κ.toFun '' (circleShape (genera := [g]) 0 P h).curve := by
      rw [← LoopKind.image_link, ← hMS, inSpace, FramedLink.image_map]
      exact mem_image_of_mem _ hx
    obtain ⟨p, ⟨a, b, -, -, -, p2⟩, hp⟩ := this
    have h2 : (x : EuclideanSpace ℝ (Fin 3)) 2 = h := by rw [← hp]; exact p2
    exact absurd (hN x hxN) (by rw [h2]; exact lt_irrefl h)
  have hval := stateMul_vector (R := R) (A := A) M₀ K
  refine ⟨MS.union K (hMSd K hlow), ?_, hval.trans ?_⟩
  · rw [inSpace, FramedLink.support_map, FramedLink.support_union, image_union,
      ← κ.support_link, ← hMS]
    simp [inSpace, FramedLink.support_map]
  refine congrArg Submodule.Quotient.mk (SkeinModule.mk_eq_mk_of_isIsotopic ?_)
  -- lower the link, then move the circle
  have hK1 : (hΦ.member 1).support = (K.map (contMDiff_lowerSqueeze g) (lowerSqueeze_injective g)
      (isOrientationPreserving_lowerSqueeze g).injective_mfderiv).support := by
    rw [FramedLink.support_map, ← hk1]
    exact FramedLink.support_map K (f := shrinkFamily g 1)
      (hfam.comp (contMDiff_const.prodMk contMDiff_id)) (hkinj 1) (hkimm 1)
  have hK0 : (hΦ.member 0).support = K.support := by
    rw [show (hΦ.member 0).support = tangentMap (𝓡 3) (𝓡 3) (shrinkFamily g 0) '' K.support from
      FramedLink.support_map K (f := shrinkFamily g 0)
        (hfam.comp (contMDiff_const.prodMk contMDiff_id)) (hkinj 0) (hkimm 0), hk0, tangentMap_id,
      image_id]
  have hlow1 : Disjoint MS.image (K.map (contMDiff_lowerSqueeze g) (lowerSqueeze_injective g)
      (isOrientationPreserving_lowerSqueeze g).injective_mfderiv).image :=
    hMSd _ fun x hx => hbelow 1 x (by rwa [FramedLink.image, hK1])
  refine .symm _ _ (.trans _ _ _ ?_ (κ.isIsotopic_of_blend (j := Subtype.val) contMDiff_subtype_val
    Subtype.val_injective (ManifoldOrientation.bijective_differential_val _)
    (S := circleShape (genera := [g]) 0 P h) (T := S₁) (fun s => ?_) (L := MS) ?_ ?_ _
    (fun s => ?_) hlow1 (disjoint_image_squeezes M₀ K)))
  · refine .trans _ _ _ (FramedLink.isIsotopic_of_support_eq ?_) (.trans _ _ _
      (hΦ.isIsotopic_union MS fun s => (hMSd _ (hbelow s)).symm)
      (FramedLink.isIsotopic_of_support_eq ?_))
    · rw [FramedLink.support_union, FramedLink.support_union, hK0, union_comm]
    · rw [FramedLink.support_union, FramedLink.support_union, hK1, union_comm]
  · rw [Subtype.range_coe_subtype]
    exact κ.image_subset (κ.allowed_blend ⟨h, hh, rfl⟩ hS₁ s)
  · rw [← κ.support_link, ← hMS, inSpace, FramedLink.support_map]
  · rw [hM₀, ← κ.support_link, ← hM₁, inSpace, FramedLink.support_map]
  · refine κ.disjoint (κ.allowed_blend ⟨h, hh, rfl⟩ hS₁ s) (κ.avoids_blend ?_ ?_ s)
    · rintro _ ⟨y, hy, rfl⟩ -
      exact hbelow 1 y (by rwa [FramedLink.image, hK1])
    · rintro _ ⟨y, hy, rfl⟩ -
      rw [FramedLink.image_map] at hy
      obtain ⟨x, -, rfl⟩ := hy
      show heightAffine 0 (1 / 2) x.1 2 < 3 / 4
      rw [heightAffine_two]
      linarith [(mem_union_singleton.1 x.2).2.2]

variable {A : ℂˣ} {δ : ℂ} (hA : δ = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) (hδ : δ ≠ 0)
include hA

omit hA in
/-- The vector of the unit skein is that of the row without strands. -/
theorem rowVector_zero_one :
    rowVector A hδ (0 : Fin g → ℕ) 1 = regionState g ℂ A 1 := by
  have key : ∀ N, N = 0 →
      ∃ D : PlanarMatching 0 N, TL.stableClose hδ N 1 = TL.diagram δ D := by
    rintro N rfl
    exact ⟨PlanarMatching.id 0, by rw [← TL.stableOf_id 0, TL.stableClose_stableOf]; rfl⟩
  have h0 : petalSize (0 : Fin g → ℕ) = 0 := by
    simp [StrandShift.petalSize_eq_rowOffset, rowOffset]
  obtain ⟨D, hD⟩ := key _ h0
  rw [regionState, LinearMap.comp_apply, rowVector, LinearMap.comp_apply, LinearMap.comp_apply, hD,
    petalVector_diagram (L := FramedLink.emptyLink _ _) ?_]
  · rw [show (1 : SkeinAlgebra (planeManifoldOrientation.restrict (planarRegion g)) ℂ A) =
      SkeinAlgebra.mk _ ℂ A (FramedLink.emptyLink _ _) from rfl, regionSkein_mk]
    refine congrArg _ (SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_))
    simp [FramedLink.support, FramedLink.emptyLink, FramedLink.map]
  · have : IsEmpty (Fin (petalSize (0 : Fin g → ℕ))) :=
      ⟨fun i => Nat.not_lt_zero _ (i.2.trans_eq h0)⟩
    simp [petalNet, Skein.Encircling.capSet, Skein.Encircling.planarLift, inSpace,
      FramedLink.support, FramedLink.emptyLink, FramedLink.map]

/-- Stacking the loop round a hole adds longitudes of that hole. -/
theorem adds_stateMul_loopVector (j : Fin g) :
    (longitudeKind (genera := [g]) 0 (⟨j, by simp⟩ : Fin [g][((0 : Fin [g].length) : ℕ)])).Adds
      (stateMul g ℂ A (loopVector A hδ j)) := by
  obtain ⟨v, hv⟩ := exists_adds_stateMul (R := ℂ) (A := A) j
  have h := apply_rowVector_of_adds hA hδ hv (0 : Fin g → ℕ) 1
  rw [rowVector_zero_one hδ, stateMul_one_right, mul_one] at h
  convert hv
  rw [h, loopVector]
  rw [show rowOffset (0 : Fin g → ℕ) j + (0 : Fin g → ℕ) j = 0 by simp [rowOffset],
    show update (0 : Fin g → ℕ) j ((0 : Fin g → ℕ) j + 1) = Pi.single j 1 by
      simp [Pi.single], StrandShift.sh_zero]

/-- **Stacking the loop inserts an innermost strand.** -/
theorem stateMul_loopVector_rowVector (j : Fin g) (b : Fin g → ℕ) (x : TL.StableTangle δ) :
    stateMul g ℂ A (loopVector A hδ j) (rowVector A hδ b x) =
      rowVector A hδ (update b j (b j + 1))
        ((TL.stableStrands δ).sh (rowOffset b j + b j) (TL.stableStrands δ).cup * x) :=
  apply_rowVector_of_adds hA hδ (adds_stateMul_loopVector hA hδ j) b x

end Canon.BHMVPlanar

end
