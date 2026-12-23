/-
Orientation of maps of realisations that come from subcomplexes.
-/
import Canon.DefectTQFT.Proofs.RTDefect.RealisedOrientation.Realisations
import Canon.Lemmas.DefectTQFT.Bord.MapLaws
import Canon.Lemmas.FieldTheoryResults.RTDefect.RealisedSpace

/-!
# A realised complex inside a complex isomorphic to a realised one

When a realised complex is renamed increasingly into a subcomplex of a second one, and the second
is isomorphic to a realised complex, the map of the manifolds has in every component of the first
an open set of interior points at which it preserves orientation.

## Main results

* `FieldTheoryResults.RTDefect.exists_open_preservesAt_of_marked`.
-/

open Finset Module Matrix DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.RTDefect
open scoped Manifold

noncomputable section

universe u

namespace FieldTheoryResults.RTDefect

variable {L : Fin 4 → Type u} {P C Q : StratifiedComplex L 0} {f : ℕ → ℕ}

/-- An increasing renaming followed by an isomorphism has an affine piece with the right
determinant in every tetrahedron. -/
theorem exists_affine_piece_marked (hf : StrictMono f) (hsub : Sub (P.map f) C) (e : Iso C Q)
    (hfs : ∀ s ∈ P.faces, s.image f ∈ C.faces) {a : Fin 4 → ℕ} (ha : StrictMono a)
    (hs : univ.image a ∈ P.faces) :
    ∃ (b : Fin 4 → ℕ) (N : Matrix (Fin 4) (Fin 4) ℝ) (U : Set (EuclideanSpace ℝ (Fin 3))),
      StrictMono b ∧ univ.image b ∈ Q.faces ∧ IsOpen U ∧ U.Nonempty ∧
      (∀ t ∈ U, ∀ i, 0 < coords t i) ∧ (∀ i, ∑ j, N i j = 1) ∧
      0 < ((P.orient (univ.image a) : ℤ) : ℝ) *
        ((Q.orient (univ.image b) : ℤ) : ℝ) * N.det ∧
      ∀ t ∈ U, ∀ z : P.Space, (∀ i, z.1 (a i) = coords t i) → ∀ j, 0 < (coords t ᵥ* N) j ∧
        (e.toHomeomorph (markedPoint hf.injective.injOn hfs z)).1 (b j) = (coords t ᵥ* N) j := by
  classical
  have him : univ.image (f ∘ a) = (univ.image a).image f := image_image.symm
  have hcard : (univ.image a).card = 4 := by
    rw [card_image_of_injective _ ha.injective, card_univ, Fintype.card_fin]
  have htop : P.IsTop (univ.image a) := by
    obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.1 (mem_faces.1 hs)
    refine ⟨σ, hσ, ?_⟩
    have := P.card_le hσ
    have := σ.1.is_le
    omega
  obtain ⟨hT, ho⟩ := orient_map_image (f := f) hf.injective.injOn htop
  have hone : relabelSign f (univ.image a) = 1 := by
    rw [relabelSign, filter_eq_empty_iff.2 fun p _ hp => (hf hp.1).not_gt hp.2]
    rfl
  obtain ⟨b, N, U, hb, hbQ, hU, hne, hpos, hsum, hdet, hval⟩ :=
    exists_affine_piece_iso e (hf.comp ha) (him ▸ hfs _ hs)
  refine ⟨b, N, U, hb, hbQ, hU, hne, hpos, hsum, ?_, fun t ht z hz => hval t ht _ fun i => ?_⟩
  · rwa [him, hsub.orient_eq _ hT, ho, hone, mul_one] at hdet
  · exact (markedPoint_apply _ hfs z (mem_vertices_of_mem hs
      (mem_image_of_mem a (mem_univ i)))).trans (hz i)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X]
  [ChartedSpace H X] [IsManifold I 1 X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace H' Y] [IsManifold J 1 Y]

omit [FiniteDimensional ℝ E'] in
/-- **Orientation through a subcomplex**: the map of realisations given by an increasing renaming
into a complex and an isomorphism preserves orientation on an open set in every component, of interior points. -/
theorem exists_open_preservesAt_of_marked (hE : finrank ℝ E = 3) {o : Manifold.Orientation I X}
    {o' : Manifold.Orientation J Y} {T : TriangulationB X} {v : Fin T.numVertices → ℕ}
    (hP : IsRealisation P T v o 3) {T' : TriangulationB Y} {v' : Fin T'.numVertices → ℕ}
    (hQ : IsRealisation Q T' v' o' 3) (hf : StrictMono f) (hsub : Sub (P.map f) C)
    (hfs : ∀ s ∈ P.faces, s.image f ∈ C.faces) (e : Iso C Q) (h : X → Y)
    (hh : ∀ z, h (realise hP z) =
      realise hQ (e.toHomeomorph (markedPoint hf.injective.injOn hfs z))) (x₀ : X) :
    ∃ O : Set X, IsOpen O ∧ O.Nonempty ∧ O ⊆ connectedComponent x₀ ∧
      ∀ y ∈ O, I.IsInteriorPoint y ∧ MDifferentiableAt I J h y ∧ o.PreservesAt o' h y := by
  classical
  obtain ⟨hclass, hv, hfaces, -, hsign⟩ := id hP
  obtain ⟨-, hv', hfaces', hrange', hsign'⟩ := id hQ
  have hcard : ∀ {R : StratifiedComplex L 0} {Z : Type} [TopologicalSpace Z]
      {S : TriangulationB Z} {w : Fin S.numVertices → ℕ}, Function.Injective w →
      (∀ s, s ∈ S.faces ↔ s.image w ∈ R.faces) → ∀ s ∈ S.faces, s.card ≤ 4 := by
    intro R Z _ S w hw hiff s hs
    obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.1 (mem_faces.1 ((hiff s).1 hs))
    have := R.card_le hσ
    have := σ.1.is_le
    rw [card_image_of_injective _ hw] at *
    omega
  -- a tetrahedron through the point
  obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.1 (T.toHomeomorph.symm x₀).2
  obtain ⟨τ, hτ, hτc, hsτ⟩ := hclass.exists_top_containing hs
  rw [hE] at hτc
  have hτP : τ.image v ∈ P.faces := (hfaces τ).1 hτ
  have hτcard : (τ.image v).card = 4 := by rw [card_image_of_injective _ hv]; exact hτc
  let aN : Fin 4 → ℕ := ⇑((τ.image v).orderEmbOfFin hτcard)
  have haim : univ.image aN = τ.image v := image_orderEmbOfFin_univ _ _
  have haN : StrictMono aN := ((τ.image v).orderEmbOfFin hτcard).strictMono
  have haT : ∀ i, ∃ w ∈ τ, v w = aN i := fun i =>
    mem_image.1 ((τ.image v).orderEmbOfFin_mem hτcard i)
  choose a haτ hav using haT
  have hva : v ∘ a = aN := funext hav
  have hainj : Function.Injective a := fun i j hij =>
    haN.injective (by rw [← hav i, ← hav j, hij])
  have haim' : univ.image a = τ := image_injective hv (by rw [image_image, hva, haim])
  obtain ⟨b, N, U, hb, hbQ, hU, ⟨t, htU⟩, hUpos, hN1, hdet, hval⟩ :=
    exists_affine_piece_marked hf hsub e hfs haN (haim ▸ hτP)
  have hbT : ∀ j, ∃ w, v' w = b j := fun j => by
    simpa using hrange' _ hbQ (mem_coe.2 (mem_image_of_mem b (mem_univ j)))
  choose a' ha' using hbT
  have hva' : v' ∘ a' = b := funext ha'
  have hsa := hsign a (hva ▸ haN) (haim' ▸ hτ)
  have hsa' := hsign' a' (hva' ▸ hb) ((hfaces' _).2 (by rwa [image_image, hva']))
  rw [hva] at hsa
  rw [hva'] at hsa'
  obtain ⟨F, G, hFG⟩ := exists_parametrisation_inverse T (hcard hv hfaces) hsa
  obtain ⟨F', G', hFG'⟩ := exists_parametrisation_inverse T' (hcard hv' hfaces') hsa'
  -- points over the parameters
  have hpt : ∀ u ∈ U, ∃ (x : T.complex.stdRealization) (z : P.Space),
      (∀ i, (x : Fin T.numVertices → ℝ) (a i) = coords u i) ∧
      (x : Fin T.numVertices → ℝ) ∈ AbstractSimplicialComplex.closedFace τ ∧
      (∀ i, z.1 (aN i) = coords u i) ∧ realise hP z = T.toHomeomorph x := fun u hu => by
    let w : stdSimplex ℝ (Fin 4) := ⟨coords u, fun i => (hUpos u hu i).le, sum_coords u⟩
    let x : T.complex.stdRealization := ⟨_, T.complex.map_mem_realization a (haim' ▸ hτ)
      (fun j => mem_image_of_mem a (mem_univ j)) w⟩
    have hx : ∀ i, (x : Fin T.numVertices → ℝ) (a i) = coords u i := fun i => by
      show (stdSimplex.map a w : Fin T.numVertices → ℝ) (a i) = _
      rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
        sum_eq_single i (fun j hj hne => absurd (hainj (mem_filter.1 hj).2) hne)
          fun h => absurd (by simp) h]
      rfl
    refine ⟨x, (realise hP).symm (T.toHomeomorph x), hx,
      AbstractSimplicialComplex.map_mem_closedFace a haτ w, fun i => ?_,
      (realise hP).apply_symm_apply _⟩
    have hread : readCoords hP ((realise hP).symm (T.toHomeomorph x)) = x :=
      T.toHomeomorph.injective ((realise hP).apply_symm_apply _)
    rw [← hav i, ← hx i]
    exact congrFun (congrArg Subtype.val hread) (a i)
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
      rw [sum_comm]
      simp [← mul_sum, hN1, sum_coords]
    rw [Fin.sum_univ_succ] at h2 h3
    simp only [h1] at h2
    linarith
  have hAffd : ∀ t, HasFDerivAt Aff Λ.toContinuousLinearMap t := fun t =>
    Λ.toContinuousLinearMap.hasFDerivAt.add_const c
  have hAU : ∀ u ∈ U, ∀ i, 0 < coords (Aff u) i := fun u hu i => by
    obtain ⟨x, z, -, -, hz, -⟩ := hpt u hu
    rw [hAff]
    exact (hval u hu z hz i).1
  suffices key : ∀ u ∈ U, F u ∈ connectedComponent x₀ ∧ I.IsInteriorPoint (F u) ∧
      MDifferentiableAt I J h (F u) ∧ o.PreservesAt o' h (F u) by
    obtain ⟨-, -, -, -, hGF, hGd, -, hev⟩ := hFG t (hUpos t htU)
    refine ⟨interior {y | G y ∈ U ∧ F (G y) = y}, isOpen_interior, ⟨F t, mem_interior_iff_mem_nhds.2
      (Filter.inter_mem (hGd.continuousAt.preimage_mem_nhds (hU.mem_nhds (hGF.symm ▸ htU))) hev)⟩,
      fun y hy => (interior_subset hy).2 ▸ (key _ (interior_subset hy).1).1,
      fun y hy => (interior_subset hy).2 ▸ (key _ (interior_subset hy).1).2⟩
  clear htU t
  intro t htU
  have hcols : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      (fun j => fderiv ℝ Aff t (EuclideanSpace.single j (1 : ℝ))) = N.det := by
    simp only [(hAffd t).fderiv, LinearMap.coe_toContinuousLinearMap']
    rw [Manifold.Orientation.basisFun_det_apply_single, det_eq_det_sub N hN1, ← det_transpose]
    exact LinearMap.det_toLin _ _
  obtain ⟨hFval, hFint, -, -, hGF, hGd, hGo, hev⟩ := hFG t (hUpos t htU)
  obtain ⟨-, -, hF'd, hF'o, -⟩ := hFG' (Aff t) (hAU t htU)
  have hev' : ∀ᶠ y in nhds (F t), h y = F' (Aff (G y)) := by
    have hGU : ∀ᶠ y in nhds (F t), G y ∈ U :=
      hGd.continuousAt.preimage_mem_nhds (hU.mem_nhds (hGF.symm ▸ htU))
    filter_upwards [hev, hGU] with y hy hyU
    obtain ⟨x, z, hx, -, hz, hzx⟩ := hpt (G y) hyU
    conv_lhs => rw [← hy, (hFG (G y) (hUpos _ hyU)).1 x hx, ← hzx, hh]
    refine ((hFG' (Aff (G y)) (hAU _ hyU)).1 (readCoords hQ _) fun j => ?_).symm
    rw [hAff]
    show (e.toHomeomorph _).1 (v' (a' j)) = _
    rw [ha']
    exact (hval (G y) hyU z hz j).2
  refine ⟨?_, hFint, ?_, ?_⟩
  · -- the closed tetrahedron is connected
    have hconv : IsPreconnected (AbstractSimplicialComplex.closedFace τ) := by
      refine (Convex.isPreconnected ?_)
      intro p hp q hq α β hα hβ hαβ
      exact ⟨convex_stdSimplex ℝ _ hp.1 hq.1 hα hβ hαβ, fun i hi => by simp [hp.2 i hi, hq.2 i hi]⟩
    have hpre : IsPreconnected (T.simplex τ) := by
      refine IsPreconnected.image ?_ _ T.toHomeomorph.continuous.continuousOn
      refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
      rw [Subtype.image_preimage_coe, Set.inter_eq_right.2 fun p hp => Set.mem_biUnion hτ hp]
      exact hconv
    obtain ⟨x, -, hx, hxτ, -, -⟩ := hpt t htU
    exact hpre.subset_connectedComponent ⟨T.toHomeomorph.symm x₀,
      ⟨hxs.1, fun i hi => hxs.2 i fun h => hi (hsτ h)⟩, by simp⟩ ⟨x, hxτ, (hFval x hx).symm⟩
  · refine MDifferentiableAt.congr_of_eventuallyEq ?_ hev'
    refine MDifferentiableAt.comp (g := F') (F t) (by rw [hGF]; exact hF'd) ?_
    exact (hAffd _).differentiableAt.mdifferentiableAt.comp (F t) hGd
  refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq (f := F' ∘ Aff ∘ G) ?_
    (hev'.mono fun y hy => hy.symm)
  have hAd : MDifferentiableAt (𝓡 3) (𝓡 3) Aff (G (F t)) :=
    (hAffd _).differentiableAt.mdifferentiableAt
  have hF'd' : MDifferentiableAt (𝓡 3) J F' (Aff (G (F t))) := by rwa [hGF]
  have kcomp : ∀ {o₁ : Manifold.Orientation I X} {o₂ : Manifold.Orientation J Y}
      {E₂ : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))},
      o₁.PreservesAt (Manifold.Orientation.euclidean 3) G (F t) →
      (Manifold.Orientation.euclidean 3).PreservesAt E₂ Aff t → E₂.PreservesAt o₂ F' (Aff t) →
      o₁.PreservesAt o₂ (F' ∘ Aff ∘ G) (F t) := fun {o₁ o₂ E₂} k₁ k₂ k₃ =>
    Manifold.Orientation.PreservesAt.comp (g := F') (o' := E₂)
      (by rwa [Function.comp_apply, hGF])
      (Manifold.Orientation.PreservesAt.comp (g := Aff) (by rwa [hGF]) k₁ hAd hGd)
      hF'd' (hAd.comp (F t) hGd)
  rw [haim] at hdet hGo
  rcases Int.units_eq_one_or (P.orient (τ.image v)) with e₁ | e₁ <;>
    rcases Int.units_eq_one_or (Q.orient (univ.image b)) with e₂ | e₂ <;>
    simp only [e₁, e₂, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul,
      neg_mul, neg_neg, mul_neg, mul_one, Left.neg_pos_iff, show (-1 : ℤˣ) ≠ 1 by decide,
      if_true, if_false] at hdet hGo hF'o
  · exact kcomp hGo (Manifold.Orientation.euclidean_preservesAt_iff_det_pos.2
      (hcols.symm ▸ hdet)) hF'o
  · exact kcomp hGo (Manifold.Orientation.euclidean_preservesAt_neg_of_det_neg
      (hcols.symm ▸ hdet)) (Manifold.Orientation.neg_neg o' ▸
      Manifold.Orientation.preservesAt_neg_neg_iff.2 hF'o)
  · exact Manifold.Orientation.preservesAt_neg_neg_iff.1 (kcomp hGo (Manifold.Orientation.euclidean_preservesAt_neg_of_det_neg
      (hcols.symm ▸ hdet)) (Manifold.Orientation.preservesAt_neg_neg_iff.2 hF'o))
  · exact Manifold.Orientation.preservesAt_neg_neg_iff.1 (kcomp hGo (Manifold.Orientation.euclidean_preservesAt_iff_det_pos.2
      (hcols.symm ▸ hdet)) hF'o)

end FieldTheoryResults.RTDefect

end
