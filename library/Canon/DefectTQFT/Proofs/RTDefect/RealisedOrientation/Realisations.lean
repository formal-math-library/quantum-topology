import Canon.DefectTQFT.Proofs.RTDefect.RealisedOrientation.AffinePieces
import Canon.DefectTQFT.RTDefect.Surface
import Canon.Lemmas.Manifold.OpensDiffeomorph
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Triangulation.Purity

/-!
# Piecewise linear homeomorphisms of realisations preserve orientation

When two complexes are realised in oriented three-manifolds, a map between the manifolds that
comes from an isomorphism of the complexes has in every component an interior point at which it
is differentiable with a differential that preserves orientation: on an open piece of a
tetrahedron it is an affine map read in the positive parametrisations of two tetrahedra, and the
signs of these and the sign of the determinant agree.

## Main results

* `DefectTQFT.RTDefect.exists_parametrisation_inverse`
* `DefectTQFT.RTDefect.exists_preservesAt_of_iso`
-/

noncomputable section

open Set Filter Topology Module Matrix
open scoped Manifold ContDiff

universe u

namespace DefectTQFT.RTDefect

open StratifiedComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X]
  [ChartedSpace H X] [IsManifold I 1 X]

omit [FiniteDimensional ℝ E] in
/-- A positive ordering of a tetrahedron parametrises its open simplex by a map with a
differentiable inverse at each of its points. -/
theorem exists_parametrisation_inverse (T : TriangulationB X) (hcard : ∀ s ∈ T.faces, s.card ≤ 4)
    {o : Manifold.Orientation I X} {a : Fin 4 → Fin T.numVertices}
    (ha : T.IsPositiveOrdering o a) :
    ∃ (F : (EuclideanSpace ℝ (Fin 3)) → X) (G : X → (EuclideanSpace ℝ (Fin 3))),
      ∀ t, (∀ i, 0 < coords t i) →
      (∀ x : T.complex.stdRealization, (∀ i, (x : Fin T.numVertices → ℝ) (a i) = coords t i) →
        F t = T.toHomeomorph x) ∧
      I.IsInteriorPoint (F t) ∧ MDifferentiableAt (𝓡 3) I F t ∧
      (Manifold.Orientation.euclidean 3).PreservesAt o F t ∧ G (F t) = t ∧
      MDifferentiableAt I (𝓡 3) G (F t) ∧
      o.PreservesAt (Manifold.Orientation.euclidean 3) G (F t) ∧
      ∀ᶠ y in 𝓝 (F t), F (G y) = y := by
  classical
  obtain ⟨hinj, hs, F₀, hF₀, hpres⟩ := ha
  have hmem : ∀ t : (EuclideanSpace ℝ (Fin 3)), t ∈ TriangulationB.openSimplex 3 ↔
      ∀ i, 0 < coords t i := fun t => by
    constructor
    · intro h i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [coords] using h.2
      · simpa [coords] using h.1 j
    · intro h
      exact ⟨fun j => by simpa [coords] using h j.succ, by simpa [coords] using h 0⟩
  let c₀ : TriangulationB.openSimplex 3 :=
    ⟨WithLp.toLp 2 fun _ => (1 / 4 : ℝ), (hmem _).2 fun i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [coords]
        norm_num
      · simp [coords]⟩
  let F : (EuclideanSpace ℝ (Fin 3)) → X := fun t =>
    if h : t ∈ TriangulationB.openSimplex 3 then F₀ ⟨t, h⟩ else F₀ c₀
  let z : X → Fin T.numVertices → ℝ := fun y => (T.toHomeomorph.symm y : Fin T.numVertices → ℝ)
  have hz : Continuous z := continuous_subtype_val.comp T.toHomeomorph.symm.continuous
  let G : X → (EuclideanSpace ℝ (Fin 3)) := fun y => WithLp.toLp 2 fun i => z y (a i.succ)
  have hG : Continuous G :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => (continuous_apply _).comp hz)
  -- a point with its coordinates on the simplex is determined
  have huniq : ∀ (x : T.complex.stdRealization) (w : stdSimplex ℝ (Fin 4)),
      (∀ i, (x : Fin T.numVertices → ℝ) (a i) = w.1 i) →
        (x : Fin T.numVertices → ℝ) = stdSimplex.map a w := by
    intro x w hxw
    obtain ⟨s, -, hxs⟩ := mem_iUnion₂.1 x.2
    have hsum : ∑ v ∈ Finset.univ.image a, (x : Fin T.numVertices → ℝ) v = 1 := by
      rw [Finset.sum_image fun _ _ _ _ h => hinj h]
      simp only [hxw]
      exact w.2.2
    funext v
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    by_cases hv : v ∈ Finset.univ.image a
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
      rw [hxw, Finset.sum_eq_single i (fun j hj hne => absurd (hinj (Finset.mem_filter.1 hj).2) hne)
        fun h => absurd (by simp) h]
      rfl
    · rw [Finset.sum_eq_zero fun j hj => absurd (Finset.mem_image.2
        ⟨j, Finset.mem_univ j, (Finset.mem_filter.1 hj).2⟩) hv]
      have h := hxs.1.2
      rw [← Finset.sum_sdiff (Finset.subset_univ (Finset.univ.image a)), hsum, add_eq_right] at h
      exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hxs.1.1 i).1 h v
        (Finset.mem_sdiff.2 ⟨Finset.mem_univ v, hv⟩)
  have hFval : ∀ t, (∀ i, 0 < coords t i) → ∀ x : T.complex.stdRealization,
      (∀ i, (x : Fin T.numVertices → ℝ) (a i) = coords t i) → F t = T.toHomeomorph x := by
    intro t ht x hx
    rw [show F t = F₀ ⟨t, (hmem t).2 ht⟩ from dif_pos ((hmem t).2 ht)]
    refine (hF₀ _).trans (congrArg T.toHomeomorph (Subtype.ext (Eq.symm ?_)))
    exact huniq x (TriangulationB.barycentric ⟨t, (hmem t).2 ht⟩) hx
  refine ⟨F, G, fun t ht => ?_⟩
  let tU : TriangulationB.openSimplex 3 := ⟨t, (hmem t).2 ht⟩
  obtain ⟨A, hA, hAo⟩ := hpres tU
  have hval := Manifold.isLocalDiffeomorph_subtype_val (n := 1) (I := 𝓡 3)
    (TriangulationB.openSimplex 3) tU
  have hFF : F ∘ Subtype.val = F₀ := funext fun u => dif_pos u.2
  have hF₀d : MDifferentiableAt (𝓡 3) I F₀ tU := by
    by_contra hd
    have h0 : A (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = 0 :=
      (hA _).trans (by rw [mfderiv_zero_of_not_mdifferentiableAt hd]; rfl)
    have h1 : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = 0 := A.map_eq_zero_iff.1 h0
    simpa using congrArg (fun z : (EuclideanSpace ℝ (Fin 3)) => z 0) h1
  have hFd : MDifferentiableAt (𝓡 3) I F t := by
    have hcomp : MDifferentiableAt (𝓡 3) I (F₀ ∘ hval.localInverse) t := by
      refine MDifferentiableAt.comp t ?_
        (hval.localInverse_contMDiffAt.mdifferentiableAt one_ne_zero)
      rw [show hval.localInverse t = tU from hval.localInverse_eventuallyEq_left.eq_of_nhds]
      exact hF₀d
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [hval.localInverse_eventuallyEq_right] with y hy
    show F y = F₀ (hval.localInverse y)
    conv_lhs => rw [show y = ((hval.localInverse y : TriangulationB.openSimplex 3) :
      (EuclideanSpace ℝ (Fin 3))) from hy.symm]
    exact congrFun hFF _
  have hFo : (Manifold.Orientation.euclidean 3).PreservesAt o F t :=
    Manifold.Orientation.PreservesAt.of_comp_right
      ((Manifold.Orientation.euclidean 3).restrictOpens_preserves _ tU)
      (hFF ▸ ⟨A, hA, hAo⟩) hFd
      ((contMDiff_subtype_val (n := 1) tU).mdifferentiableAt one_ne_zero)
  obtain ⟨B, hB, -⟩ := id hFo
  have hint : I.IsInteriorPoint (F t) := hFd.isInteriorPoint_of_surjective_mfderiv
    (fun v => ⟨B.symm v, (hB _).symm.trans (B.apply_symm_apply v)⟩)
    BoundarylessManifold.isInteriorPoint
  -- the inverse
  have hx₀ := T.complex.map_mem_realization a hs
    (fun j => Finset.mem_image_of_mem a (Finset.mem_univ j)) (TriangulationB.barycentric tU)
  have hFt : F t = T.toHomeomorph ⟨_, hx₀⟩ := (dif_pos ((hmem t).2 ht)).trans (hF₀ tU)
  have hzFt : ∀ i, z (F t) (a i) = coords t i := fun i => by
    rw [show z (F t) = stdSimplex.map a (TriangulationB.barycentric tU) by
      simp [z, hFt], stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
      Finset.sum_eq_single i (fun j hj hne => absurd (hinj (Finset.mem_filter.1 hj).2) hne)
        fun h => absurd (by simp) h]
    rfl
  have hGF : G (F t) = t := by
    ext i
    show z (F t) (a i.succ) = t i
    rw [hzFt]
    simp [coords]
  have hev : ∀ᶠ y in 𝓝 (F t), F (G y) = y := by
    have hopen : IsOpen {y | ∀ i, 0 < z y (a i)} := by
      simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun i =>
        isOpen_lt continuous_const ((continuous_apply _).comp hz)
    filter_upwards [hopen.mem_nhds (fun i => (hzFt i).symm ▸ ht i)] with y hy
    obtain ⟨s, hsT, hys⟩ := mem_iUnion₂.1 (T.toHomeomorph.symm y).2
    have hsub : Finset.univ.image a ⊆ s := fun v hv => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
      by_contra h
      exact (hy i).ne' (hys.2 _ h)
    have hseq : Finset.univ.image a = s := Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_image_of_injective _ hinj]
      simpa using hcard s hsT)
    have hsum : z y (a 0) + ∑ i : Fin 3, z y (a i.succ) = 1 := by
      rw [← Fin.sum_univ_succ (fun i => z y (a i))]
      have h := hys.1.2
      rw [← Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hys.2 i hi, ← hseq,
        Finset.sum_image fun _ _ _ _ h => hinj h] at h
      exact h
    have hc : ∀ i, z y (a i) = coords (G y) i := fun i => by
      refine Fin.cases ?_ (fun j => by simp [coords, G]) i
      simp only [coords, Fin.cons_zero, G]
      linarith
    rw [hFval (G y) (fun i => hc i ▸ hy i) (T.toHomeomorph.symm y) hc,
      T.toHomeomorph.apply_symm_apply]
  have hGd : MDifferentiableAt I (𝓡 3) G (F t) := by
    let B' : (EuclideanSpace ℝ (Fin 3)) ≃ₗ[ℝ] E := B
    let D : (EuclideanSpace ℝ (Fin 3)) ≃L[ℝ] E := B'.toContinuousLinearEquiv
    have hf : HasFDerivAt (extChartAt I (F t) ∘ F) (D : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] E) t := by
      have h := hFd.hasMFDerivAt.2
      simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
        PartialEquiv.refl_symm, CompTriple.comp_eq, modelWithCornersSelf_coe, range_id,
        id_eq] at h
      rw [show (D : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] E) = mfderiv (𝓡 3) I F t from
        ContinuousLinearMap.ext fun v => hB v]
      exact hasFDerivWithinAt_univ.1 h
    set q := extChartAt I (F t) (F t) with hq
    have htgt : (extChartAt I (F t)).target ∈ 𝓝 q :=
      mem_interior_iff_mem_nhds.1 (ModelWithCorners.isInteriorPoint_iff.1 hint)
    have hq' : (extChartAt I (F t)).symm q = F t :=
      (extChartAt I (F t)).left_inv (mem_extChartAt_source _)
    have hgc : ContinuousAt (G ∘ (extChartAt I (F t)).symm) q :=
      hG.continuousAt.comp (continuousAt_extChartAt_symm (F t))
    have hg : HasFDerivAt (G ∘ (extChartAt I (F t)).symm)
        (D.symm : E →L[ℝ] (EuclideanSpace ℝ (Fin 3))) q := by
      refine HasFDerivAt.of_local_left_inverse (f := extChartAt I (F t) ∘ F) hgc ?_ ?_
      · rw [show (G ∘ (extChartAt I (F t)).symm) q = t by rw [Function.comp_apply, hq', hGF]]
        exact hf
      · filter_upwards [htgt, (continuousAt_extChartAt_symm (F t)).tendsto.eventually
          (hq'.symm ▸ hev)] with w hw hw'
        show extChartAt I (F t) (F (G ((extChartAt I (F t)).symm w))) = w
        rw [hw', (extChartAt I (F t)).right_inv hw]
    refine mdifferentiableAt_iff_of_mem_source (mem_chart_source _ _)
      (mem_chart_source _ _) |>.2 ⟨hG.continuousAt, ?_⟩
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp]
    exact hg.differentiableAt.differentiableWithinAt
  refine ⟨hFval t ht, hint, hFd, hFo, hGF, hGd, ?_, hev⟩
  refine hFo.of_comp_right ?_ hGd hFd
  refine ((Manifold.Orientation.euclidean 3).preservesAt_id t).congr_of_eventuallyEq ?_
  have hcs : ∀ᶠ y in 𝓝 t, ∀ i, 0 < coords y i := eventually_all.2 fun i =>
    ((continuous_apply i).comp continuous_coords).continuousAt.eventually (lt_mem_nhds (ht i))
  filter_upwards [hcs] with y hy
  let yU : TriangulationB.openSimplex 3 := ⟨y, (hmem y).2 hy⟩
  symm
  show G (F y) = y
  rw [show F y = T.toHomeomorph _ from (dif_pos ((hmem y).2 hy)).trans (hF₀ yU)]
  ext i
  show z _ (a i.succ) = y i
  simp only [z, Homeomorph.symm_apply_apply]
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
    Finset.sum_eq_single i.succ (fun j hj hne => absurd (hinj (Finset.mem_filter.1 hj).2) hne)
      fun h => absurd (by simp) h]
  show (TriangulationB.barycentric yU).1 i.succ = y i
  simp [TriangulationB.barycentric, yU]

variable {L : Fin 4 → Type u} {P Q : StratifiedComplex L 0} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {Y : Type} [TopologicalSpace Y] [ChartedSpace H' Y]
  [IsManifold J 1 Y]

omit [FiniteDimensional ℝ E'] in
/-- A map of realisations that comes from an isomorphism of the complexes has in every component
an interior point at which it is differentiable and preserves orientation. -/
theorem exists_preservesAt_of_iso (hE : finrank ℝ E = 3) {o : Manifold.Orientation I X}
    {o' : Manifold.Orientation J Y} {T : TriangulationB X} {v : Fin T.numVertices → ℕ}
    (hP : IsRealisation P T v o 3) {T' : TriangulationB Y} {v' : Fin T'.numVertices → ℕ}
    (hQ : IsRealisation Q T' v' o' 3) (e : Iso P Q) (h : X → Y)
    (hh : ∀ (z : P.Space) (x : T.complex.stdRealization) (y : T'.complex.stdRealization),
      (∀ i, (x : Fin T.numVertices → ℝ) i = z.1 (v i)) →
      (∀ j, (y : Fin T'.numVertices → ℝ) j = (e.toHomeomorph z).1 (v' j)) →
        h (T.toHomeomorph x) = T'.toHomeomorph y) (x₀ : X) :
    ∃ y ∈ connectedComponent x₀, I.IsInteriorPoint y ∧ MDifferentiableAt I J h y ∧
      o.PreservesAt o' h y := by
  classical
  obtain ⟨hclass, hv, hfaces, hrange, hsign⟩ := hP
  obtain ⟨hclass', hv', hfaces', hrange', hsign'⟩ := hQ
  have hcardP : ∀ s ∈ T.faces, s.card ≤ 4 := fun s hs => by
    obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.1 (mem_faces.1 ((hfaces s).1 hs))
    have := P.card_le hσ
    have := σ.1.is_le
    rw [Finset.card_image_of_injective _ hv] at *
    omega
  have hcardQ : ∀ s ∈ T'.faces, s.card ≤ 4 := fun s hs => by
    obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.1 (mem_faces.1 ((hfaces' s).1 hs))
    have := Q.card_le hσ
    have := σ.1.is_le
    rw [Finset.card_image_of_injective _ hv'] at *
    omega
  -- a tetrahedron through the point
  obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 (T.toHomeomorph.symm x₀).2
  obtain ⟨τ, hτ, hτc, hsτ⟩ := hclass.exists_top_containing hs
  rw [hE] at hτc
  have hτP : τ.image v ∈ P.faces := (hfaces τ).1 hτ
  have hτcard : (τ.image v).card = 4 := by rw [Finset.card_image_of_injective _ hv]; exact hτc
  let aN : Fin 4 → ℕ := ⇑((τ.image v).orderEmbOfFin hτcard)
  have haim : Finset.univ.image aN = τ.image v := Finset.image_orderEmbOfFin_univ _ _
  have haT : ∀ i, ∃ w ∈ τ, v w = aN i := fun i =>
    Finset.mem_image.1 ((τ.image v).orderEmbOfFin_mem hτcard i)
  choose a haτ hav using haT
  have hva : v ∘ a = aN := funext hav
  have haim' : Finset.univ.image a = τ := Finset.image_injective hv (by
    rw [Finset.image_image, hva, haim])
  obtain ⟨b, N, U, hb, hbQ, hU, ⟨t, htU⟩, hUpos, hN1, hdet, hval⟩ :=
    exists_affine_piece_iso e ((τ.image v).orderEmbOfFin hτcard).strictMono
      (show Finset.univ.image aN ∈ P.faces by rw [haim]; exact hτP)
  have hbT : ∀ j, ∃ w, v' w = b j := fun j => by
    simpa using hrange' _ hbQ (Finset.mem_coe.2 (Finset.mem_image_of_mem b (Finset.mem_univ j)))
  choose a' ha' using hbT
  have hva' : v' ∘ a' = b := funext ha'
  have hs' : Finset.univ.image a' ∈ T'.faces := (hfaces' _).2 (by
    rwa [Finset.image_image, hva'])
  -- the parametrisations
  have hsa := hsign a (hva ▸ ((τ.image v).orderEmbOfFin hτcard).strictMono) (haim' ▸ hτ)
  have hsa' := hsign' a' (hva' ▸ hb) hs'
  rw [hva] at hsa
  rw [hva'] at hsa'
  obtain ⟨F, G, hFG⟩ := exists_parametrisation_inverse T hcardP hsa
  obtain ⟨F', G', hFG'⟩ := exists_parametrisation_inverse T' hcardQ hsa'
  -- the affine map
  let Λ : (EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 3)) :=
    Matrix.toLin (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (Matrix.of fun i j : Fin 3 => N i.succ j.succ - N 0 j.succ)ᵀ
  let c : (EuclideanSpace ℝ (Fin 3)) := WithLp.toLp 2 fun j => N 0 j.succ
  let Aff : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)) := fun t => Λ t + c
  have hAff : ∀ t, coords (Aff t) = coords t ᵥ* N := fun t => by
    have h1 : ∀ j : Fin 3, coords (Aff t) j.succ = (coords t ᵥ* N) j.succ := fun j => by
      rw [show coords (Aff t) j.succ = Aff t j by simp [coords]]
      fin_cases j <;>
        simp [coords, Aff, c, Λ, Matrix.toLin_apply, Matrix.vecMul, dotProduct, Matrix.mulVec,
          Fin.sum_univ_succ] <;> ring
    funext i
    refine Fin.cases ?_ h1 i
    have h2 := sum_coords (Aff t)
    have h3 : ∑ j, (coords t ᵥ* N) j = 1 := by
      simp only [Matrix.vecMul, dotProduct]
      rw [Finset.sum_comm]
      simp [← Finset.mul_sum, hN1, sum_coords]
    rw [Fin.sum_univ_succ] at h2 h3
    simp only [h1] at h2
    linarith
  have hAffd : ∀ t, HasFDerivAt Aff Λ.toContinuousLinearMap t := fun t =>
    Λ.toContinuousLinearMap.hasFDerivAt.add_const c
  have hΛdet : LinearMap.det Λ = N.det := by
    rw [det_eq_det_sub N hN1, ← Matrix.det_transpose]
    exact LinearMap.det_toLin _ _
  have hcols : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      (fun j => fderiv ℝ Aff t (EuclideanSpace.single j (1 : ℝ))) = N.det := by
    simp only [(hAffd t).fderiv, LinearMap.coe_toContinuousLinearMap']
    rw [Manifold.Orientation.basisFun_det_apply_single, hΛdet]
  -- the point and the map near it
  obtain ⟨hFval, hFint, hFd, -, hGF, hGd, hGo, hev⟩ := hFG t (hUpos t htU)
  have hAU : ∀ u ∈ U, ∀ i, 0 < coords (Aff u) i := fun u hu i => by
    obtain ⟨x, hx⟩ : ∃ x : P.Space, ∀ i, x.1 (aN i) = coords u i := by
      refine ⟨⟨fun w => ∑ i, if aN i = w then coords u i else 0, mem_points_of_mem_faces hτP
        (fun w => Finset.sum_nonneg fun i _ => ?_) (fun w hw => Finset.sum_eq_zero fun i _ => ?_)
        ?_⟩, fun i => ?_⟩
      · split_ifs
        exacts [(hUpos u hu i).le, le_rfl]
      · exact if_neg fun h : aN i = w => hw (by
          rw [← h, ← haim]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ i))
      · rw [← haim, Finset.sum_image fun _ _ _ _ h =>
          ((τ.image v).orderEmbOfFin hτcard).injective h]
        simpa [aN, ((τ.image v).orderEmbOfFin hτcard).injective.eq_iff] using sum_coords u
      · simp [aN, ((τ.image v).orderEmbOfFin hτcard).injective.eq_iff]
    rw [hAff]
    exact (hval u hu x hx i).1
  have hev' : ∀ᶠ y in 𝓝 (F t), h y = F' (Aff (G y)) := by
    have hGU : ∀ᶠ y in 𝓝 (F t), G y ∈ U :=
      hGd.continuousAt.preimage_mem_nhds (hU.mem_nhds (hGF.symm ▸ htU))
    filter_upwards [hev, hGU] with y hy hyU
    conv_lhs => rw [← hy]
    -- the points of the realisations
    let w : ℕ → ℝ := fun u => ∑ i, if aN i = u then coords (G y) i else 0
    have hwa : ∀ i, w (aN i) = coords (G y) i := fun i => by
      simp [w, aN, ((τ.image v).orderEmbOfFin hτcard).injective.eq_iff]
    have hw0 : ∀ u ∉ τ.image v, w u = 0 := fun u hu => Finset.sum_eq_zero fun i _ =>
      if_neg fun h : aN i = u => hu (by
        rw [← h, ← haim]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have hwP : w ∈ P.points := mem_points_of_mem_faces hτP
      (fun u => Finset.sum_nonneg fun i _ => by split_ifs; exacts [(hUpos _ hyU i).le, le_rfl])
      hw0 (by
        rw [← haim, Finset.sum_image fun _ _ _ _ h =>
          ((τ.image v).orderEmbOfFin hτcard).injective h]
        show ∑ i, w (aN i) = 1
        simp only [hwa, sum_coords])
    have hx : (fun i => w (v i)) ∈ T.complex.stdRealization := mem_biUnion hτ ⟨⟨fun i => hwP.1 _,
      by rw [← Finset.sum_subset (Finset.subset_univ τ) fun i _ hi => hw0 _ fun h => hi (by
          obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 h
          rwa [← hv hji]), ← haim', Finset.sum_image fun _ _ _ _ h => by
            have := congrArg v h
            rw [hav, hav] at this
            exact ((τ.image v).orderEmbOfFin hτcard).injective this]
         simp only [hav, hwa, sum_coords]⟩,
      fun i hi => hw0 _ fun h => hi (by
        obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 h
        rwa [← hv hji])⟩
    let z' : P.Space := ⟨w, hwP⟩
    have he := hval (G y) hyU z' hwa
    have hy' : (fun j => (e.toHomeomorph z').1 (v' j)) ∈ T'.complex.stdRealization := by
      obtain ⟨s', hs'', hsupp⟩ : ∃ s' ∈ Q.faces, Q.support (e.toHomeomorph z').1 ⊆ s' :=
        ⟨_, (e.toHomeomorph z').2.2.2.1, subset_rfl⟩
      have hpre : ∃ τ' : Finset (Fin T'.numVertices), τ'.image v' = s' :=
        ⟨Finset.univ.filter (v' · ∈ s'), by
          refine Finset.ext fun u => ⟨fun hu => ?_, fun hu => ?_⟩
          · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hu
            exact (Finset.mem_filter.1 hj).2
          · obtain ⟨j, rfl⟩ := hrange' s' hs'' (Finset.mem_coe.2 hu)
            exact Finset.mem_image_of_mem v' (Finset.mem_filter.2 ⟨Finset.mem_univ j, hu⟩)⟩
      obtain ⟨τ', rfl⟩ := hpre
      refine mem_biUnion ((hfaces' τ').2 hs'') ⟨⟨fun j => (e.toHomeomorph z').2.1 _, ?_⟩,
        fun j hj => eq_zero_of_support_subset _ hsupp fun h => hj (by
          obtain ⟨i, hi, hij⟩ := Finset.mem_image.1 h
          rwa [← hv' hij])⟩
      rw [← Finset.sum_subset (Finset.subset_univ τ') fun j _ hj =>
        eq_zero_of_support_subset _ hsupp fun h => hj (by
          obtain ⟨i, hi, hij⟩ := Finset.mem_image.1 h
          rwa [← hv' hij]), ← Finset.sum_image (f := (e.toHomeomorph z').1)
            fun _ _ _ _ h => hv' h]
      exact StratifiedComplex.sum_eq_one Q _ (subset_vertexFinset hs'') hsupp
    obtain ⟨hF, -⟩ := hFG (G y) (hUpos _ hyU)
    obtain ⟨hF', -⟩ := hFG' (Aff (G y)) (hAU _ hyU)
    rw [hF ⟨_, hx⟩ (fun i => by simp only [hav]; exact hwa i),
      hF' ⟨_, hy'⟩ (fun j => by simp only [ha', hAff]; exact (he j).2)]
    exact hh z' _ _ (fun i => rfl) fun j => rfl
  refine ⟨F t, ?_, hFint, ?_, ?_⟩
  · -- the closed tetrahedron is connected
    have hconv : IsPreconnected (AbstractSimplicialComplex.closedFace τ) := by
      refine (Convex.isPreconnected ?_)
      intro p hp q hq α β hα hβ hαβ
      exact ⟨convex_stdSimplex ℝ _ hp.1 hq.1 hα hβ hαβ, fun i hi => by simp [hp.2 i hi, hq.2 i hi]⟩
    have hpre : IsPreconnected (T.simplex τ) := by
      refine IsPreconnected.image ?_ _ T.toHomeomorph.continuous.continuousOn
      refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
      rw [Subtype.image_preimage_coe, inter_eq_right.2 fun p hp => mem_biUnion hτ hp]
      exact hconv
    refine hpre.subset_connectedComponent ⟨T.toHomeomorph.symm x₀, ?_, by simp⟩ ?_
    · exact ⟨hxs.1, fun i hi => hxs.2 i fun h => hi (hsτ h)⟩
    · let x : T.complex.stdRealization := ⟨_, T.complex.map_mem_realization a (haim' ▸ hτ)
        (fun j => Finset.mem_image_of_mem a (Finset.mem_univ j))
        ⟨coords t, fun i => (hUpos t htU i).le, sum_coords t⟩⟩
      have hainj : Function.Injective a := fun i j hij =>
        ((τ.image v).orderEmbOfFin hτcard).injective (by
          show aN i = aN j
          rw [← hav i, ← hav j, hij])
      refine ⟨x, AbstractSimplicialComplex.map_mem_closedFace a haτ _, (hFval x fun i => ?_).symm⟩
      show (stdSimplex.map a _ : Fin T.numVertices → ℝ) (a i) = _
      rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
        Finset.sum_eq_single i (fun j hj hne => absurd (hainj (Finset.mem_filter.1 hj).2) hne)
          fun h => absurd (by simp) h]
      rfl
  · obtain ⟨-, -, hF'd, -⟩ := hFG' (Aff t) (hAU t htU)
    refine MDifferentiableAt.congr_of_eventuallyEq ?_ hev'
    refine MDifferentiableAt.comp (g := F') (F t) (by rw [hGF]; exact hF'd) ?_
    exact (hAffd _).differentiableAt.mdifferentiableAt.comp (F t) hGd
  · obtain ⟨-, -, hF'd, hF'o, -⟩ := hFG' (Aff t) (hAU t htU)
    refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq (f := F' ∘ Aff ∘ G) ?_
      (hev'.mono fun y hy => hy.symm)
    have hAd : MDifferentiableAt (𝓡 3) (𝓡 3) Aff t := (hAffd _).differentiableAt.mdifferentiableAt
    have hpos := hdet
    rw [haim] at hpos hGo
    have hpt : (Aff ∘ G) (F t) = Aff t := by rw [Function.comp_apply, hGF]
    have hkey : o.PreservesAt o' (F' ∘ Aff ∘ G) (F t) := by
      have hneg : ∀ {o₁ : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
          {o₂ : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))},
          o₁.PreservesAt o₂ Aff t → (-o₁).PreservesAt (-o₂) Aff t := fun h =>
        Manifold.Orientation.preservesAt_neg_neg_iff.2 h
      have hAffG : MDifferentiableAt I (𝓡 3) (Aff ∘ G) (F t) :=
        MDifferentiableAt.comp (F t) (hGF.symm ▸ hAd) hGd
      rcases Int.units_eq_one_or (P.orient (τ.image v)) with e₁ | e₁ <;>
        rcases Int.units_eq_one_or (Q.orient (Finset.univ.image b)) with e₂ | e₂ <;>
        simp only [e₁, e₂, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul,
          neg_mul, neg_neg, mul_neg, mul_one, Left.neg_pos_iff, show (-1 : ℤˣ) ≠ 1 by decide,
          if_true, if_false] at hpos hGo hF'o
      · refine Manifold.Orientation.PreservesAt.comp (g := F')
          (o' := Manifold.Orientation.euclidean 3)
          ?_ ?_ (hpt.symm ▸ hF'd) hAffG
        · exact hpt.symm ▸ hF'o
        refine Manifold.Orientation.PreservesAt.comp (g := Aff) ?_ hGo (hGF.symm ▸ hAd) hGd
        rw [hGF]
        exact Manifold.Orientation.euclidean_preservesAt_iff_det_pos.2 (hcols.symm ▸ hpos)
      · refine Manifold.Orientation.PreservesAt.comp (g := F')
          (o' := -Manifold.Orientation.euclidean 3)
          ?_ ?_ (hpt.symm ▸ hF'd) hAffG
        · exact hpt.symm ▸ (Manifold.Orientation.neg_neg o' ▸
          Manifold.Orientation.preservesAt_neg_neg_iff.2 hF'o)
        refine Manifold.Orientation.PreservesAt.comp (g := Aff) ?_ hGo (hGF.symm ▸ hAd) hGd
        rw [hGF]
        exact Manifold.Orientation.euclidean_preservesAt_neg_of_det_neg (hcols.symm ▸ hpos)
      · refine Manifold.Orientation.PreservesAt.comp (g := F')
          (o' := Manifold.Orientation.euclidean 3)
          ?_ ?_ (hpt.symm ▸ hF'd) hAffG
        · exact hpt.symm ▸ hF'o
        refine Manifold.Orientation.PreservesAt.comp (g := Aff) ?_
          (Manifold.Orientation.neg_neg o ▸ Manifold.Orientation.preservesAt_neg_neg_iff.2 hGo)
          (hGF.symm ▸ hAd) hGd
        rw [hGF]
        have h := hneg (Manifold.Orientation.euclidean_preservesAt_neg_of_det_neg
          (f := Aff) (x := t) (hcols.symm ▸ hpos))
        simpa only [Manifold.Orientation.neg_neg] using h
      · refine Manifold.Orientation.PreservesAt.comp (g := F')
          (o' := -Manifold.Orientation.euclidean 3)
          ?_ ?_ (hpt.symm ▸ hF'd) hAffG
        · exact hpt.symm ▸ (Manifold.Orientation.neg_neg o' ▸
          Manifold.Orientation.preservesAt_neg_neg_iff.2 hF'o)
        refine Manifold.Orientation.PreservesAt.comp (g := Aff) ?_
          (Manifold.Orientation.neg_neg o ▸ Manifold.Orientation.preservesAt_neg_neg_iff.2 hGo)
          (hGF.symm ▸ hAd) hGd
        rw [hGF]
        exact hneg (Manifold.Orientation.euclidean_preservesAt_iff_det_pos.2 (hcols.symm ▸ hpos))
    exact hkey

end DefectTQFT.RTDefect

end
