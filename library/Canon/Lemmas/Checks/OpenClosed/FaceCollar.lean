/-
The collar of an embedded face of a manifold with corners.
-/
import Canon.Lemmas.Checks.OpenClosed.BoundaryMaps
import Canon.Lemmas.Checks.OpenClosed.FacePush
import Canon.Lemmas.Manifold.ImmersionInjOn
import Canon.Lemmas.Manifold.SurfaceCollar

/-!
# The collar of an embedded face

A compact manifold `P` embedded in the boundary of a manifold with corners `W`, with one dimension
less than `W`, has a collar as soon as `W` can be pushed off the image of `P` along a part of the
boundary which contains the image of the boundary of `P`.

## Main results

* `Checks.exists_collar_of_isFacePush`: the collar.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Manifold Module

namespace Checks

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {P : Type*} [TopologicalSpace P] [ChartedSpace G P]
  {j : P → W} {D : Set W} {ν : W → E →L[ℝ] ℝ} {Ψ : EuclideanHalfSpace 1 × W → W}

/-- A push off an embedded face, restricted to the face, has bijective differentials at time
`0`. -/
theorem bijective_mfderiv_of_isFacePush (hj : ContMDiff J I ∞ j)
    (hjd : ∀ z, Injective (mfderiv J I j z))
    (hjν : ∀ z (w : F), ν (j z) (mfderiv J I j z w) = 0)
    (hΨ : IsFacePush I (range j) D ν (range j) Ψ) (hdim : finrank ℝ E = finrank ℝ F + 1) (z : P) :
    Bijective (mfderiv ((𝓡∂ 1).prod J) I (fun p : EuclideanHalfSpace 1 × P => Ψ (p.1, j p.2))
      (halfLineMk 0, z)) := by
  set c : EuclideanHalfSpace 1 × P → W := fun p => Ψ (p.1, j p.2) with hc
  have hcs : ContMDiff ((𝓡∂ 1).prod J) I ∞ c :=
    hΨ.contMDiff.comp (contMDiff_fst.prodMk (hj.comp contMDiff_snd))
  set t₀ : EuclideanHalfSpace 1 := halfLineMk 0 with ht₀
  set A : EuclideanSpace ℝ (Fin 1) × F →L[ℝ] E := mfderiv ((𝓡∂ 1).prod J) I c (t₀, z) with hA
  set d : F →L[ℝ] E := mfderiv J I j z with hd
  have hsplit : ∀ (τ : EuclideanSpace ℝ (Fin 1)) (w : F),
      A (τ, w) = τ 0 • velocity I Ψ (j z) + d w := by
    intro τ w
    let B : EuclideanSpace ℝ (Fin 1) →L[ℝ] E := mfderiv (𝓡∂ 1) I (fun t => Ψ (t, j z)) t₀
    let d' : F →L[ℝ] E := mfderiv J I (fun z' => Ψ (t₀, j z')) z
    have h1 : A (τ, w) = B τ + d' w :=
      mfderiv_prod_eq_add_apply (v := ((τ, w) : TangentSpace ((𝓡∂ 1).prod J) (t₀, z)))
        (hcs.mdifferentiableAt (by simp))
    have h2 : B τ = τ 0 • velocity I Ψ (j z) := by
      have hτ : τ = τ 0 • (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
        ext i
        fin_cases i
        simp
      exact (congrArg B hτ).trans (map_smul _ _ _)
    have h3 : d' = d := by
      change mfderiv J I (fun z' => Ψ (t₀, j z')) z = _
      rw [show (fun z' => Ψ (t₀, j z')) = j from funext fun z' => hΨ.zero (j z')]
    rw [h1, h2, h3]
  have hinj : Injective A := by
    refine (injective_iff_map_eq_zero A).2 fun p hp => ?_
    obtain ⟨τ, w⟩ := p
    have h0 : τ 0 * ν (j z) (velocity I Ψ (j z)) = 0 := by
      have h := congrArg (ν (j z)) ((hsplit τ w).symm.trans hp)
      rwa [map_add, map_smul, show ν (j z) (d w) = 0 from hjν z w, add_zero, map_zero,
        smul_eq_mul] at h
    have hτ : τ = 0 := by
      ext i
      fin_cases i
      exact (mul_eq_zero.1 h0).resolve_right (hΨ.pos _ (mem_range_self z) (mem_range_self z)).ne'
    subst hτ
    have h1 : d w = 0 := by
      have h := (hsplit 0 w).symm.trans hp
      rwa [PiLp.zero_apply, zero_smul, zero_add] at h
    have hw : w = 0 := hjd z (h1.trans (map_zero d).symm)
    rw [hw]
    rfl
  have hrank : finrank ℝ (EuclideanSpace ℝ (Fin 1) × F) = finrank ℝ E := by
    rw [finrank_prod, finrank_euclideanSpace_fin, hdim, add_comm]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := A.toLinearMap) hrank).1 hinj⟩

variable [IsManifold I ∞ W] [T2Space W] [IsManifold J ∞ P] [CompactSpace P]

/-- **The collar of an embedded face.**  Let `j` embed the compact manifold `P` in the boundary of
`W`, in codimension one, and let `W` be pushed off the image along a part `D` of the boundary which
contains the image of the boundary of `P`.  Then `j` extends to an injective local diffeomorphism
of `[0, ∞) × P` into `W`. -/
theorem exists_collar_of_isFacePush (hj : ContMDiff J I ∞ j) (hji : Injective j)
    (hjd : ∀ z, Injective (mfderiv J I j z))
    (hjν : ∀ z (w : F), ν (j z) (mfderiv J I j z w) = 0)
    (hjb : ∀ z, I.IsBoundaryPoint (j z)) (hjD : ∀ z, J.IsBoundaryPoint z → j z ∈ D)
    (hDb : ∀ x ∈ D, I.IsBoundaryPoint x) (hΨ : IsFacePush I (range j) D ν (range j) Ψ)
    (hdim : finrank ℝ E = finrank ℝ F + 1) :
    ∃ c : EuclideanHalfSpace 1 × P → W, IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c ∧ Injective c ∧
      ∀ z, c (halfLineMk 0, z) = j z := by
  have : IsManifold I 1 W := .of_le (n := ∞) (by simp)
  have : IsManifold J 1 P := .of_le (n := ∞) (by simp)
  have : LocallyCompactSpace G := J.locallyCompactSpace
  have : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace G P
  have : LocallyCompactSpace (EuclideanHalfSpace 1) := (𝓡∂ 1).locallyCompactSpace
  set c₀ : EuclideanHalfSpace 1 × P → W := fun p => Ψ (p.1, j p.2) with hc₀
  have hc₀s : ContMDiff ((𝓡∂ 1).prod J) I ∞ c₀ :=
    hΨ.contMDiff.comp (contMDiff_fst.prodMk (hj.comp contMDiff_snd))
  have hc₀0 : ∀ z, c₀ (halfLineMk 0, z) = j z := fun z => hΨ.zero _
  have hbij := bijective_mfderiv_of_isFacePush hj hjd hjν hΨ hdim
  set S : Set (EuclideanHalfSpace 1 × P) := {halfLineMk 0} ×ˢ univ with hS
  have hScpt : IsCompact S := isCompact_singleton.prod isCompact_univ
  have hSeq : ∀ p ∈ S, p = (halfLineMk 0, p.2) := fun p hp => Prod.ext hp.1 rfl
  have hinjS : InjOn c₀ S := by
    intro p hp q hq h
    rw [hSeq p hp, hSeq q hq, hc₀0, hc₀0] at h
    rw [hSeq p hp, hSeq q hq, hji h]
  obtain ⟨T, hT, hinjT⟩ := hinjS.exists_mem_nhdsSet hScpt
    (fun p _ => hc₀s.continuous.continuousAt)
    (fun p hp => by
      rw [hSeq p hp]
      exact exists_mem_nhds_injOn_of_injective_mfderiv ((hc₀s _).of_le (by simp)) (hbij p.2).1)
  set O : Set (EuclideanHalfSpace 1 × P) :=
    {p | Bijective (mfderiv ((𝓡∂ 1).prod J) I c₀ p)} with hO
  have hOo : IsOpen O := isOpen_iff_mem_nhds.2 fun p hp =>
    eventually_bijective_mfderiv ((hc₀s _).of_le (by simp)) hp
  have hSO : S ⊆ O ∩ interior T := fun p hp =>
    ⟨by rw [hSeq p hp]; exact hbij p.2, subset_interior_iff_mem_nhdsSet.2 hT hp⟩
  obtain ⟨u, v, hu, -, hSu, hSv, huv⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ (hOo.inter isOpen_interior) hSO
  obtain ⟨ε, hε, hεu⟩ := exists_halfLineCoord_lt_subset hu (hSu rfl)
  obtain ⟨κ, hκ, hκd, hκid, hκlt⟩ := exists_contDiff_squeeze hε
  have hκ0 : κ 0 = 0 := hκid 0 (by positivity)
  have hκmono : StrictMono κ := strictMono_of_deriv_pos hκd
  have hκnn : ∀ t, 0 ≤ t → 0 ≤ κ t := fun t ht => hκ0 ▸ hκmono.monotone ht
  set sq : EuclideanHalfSpace 1 × P → EuclideanHalfSpace 1 × P :=
    Prod.map (halfLineMap κ) id with hsq
  have hcoord : ∀ t : EuclideanHalfSpace 1,
      halfLineCoord (halfLineMap κ t) = κ (halfLineCoord t) :=
    fun t => halfLineCoord_map (hκnn _ (halfLineCoord_nonneg t))
  have hsqmem : ∀ p, sq p ∈ O ∩ interior T := fun p =>
    huv ⟨hεu _ (by
      change halfLineCoord (halfLineMap κ p.1) < ε
      rw [hcoord]
      exact hκlt _), hSv (mem_univ _)⟩
  have hsqd : IsLocalDiffeomorph ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ sq :=
    (isLocalDiffeomorph_halfLineMap_of_deriv_pos hκ hκd hκ0).prodMap
      (Diffeomorph.refl J P ∞).isLocalDiffeomorph
  have hinj : Injective (c₀ ∘ sq) := fun p q h => injective_prodMap_halfLineMap hκmono hκ0
    (hinjT (interior_subset (hsqmem p).2) (interior_subset (hsqmem q).2) h)
  refine ⟨c₀ ∘ sq, isLocalDiffeomorph_of_mapsTo_boundary (hc₀s.comp hsqd.contMDiff) hinj
    (fun p => ?_) ?_, hinj, fun z => ?_⟩
  · rw [mfderiv_comp p (hc₀s.mdifferentiableAt (by simp))
      (hsqd.contMDiff.mdifferentiableAt (by simp))]
    exact (hsqmem p).1.comp (hsqd.mfderivToContinuousLinearEquiv (by simp) p).bijective
  · intro p hp
    rw [ModelWithCorners.boundary_prod] at hp
    change I.IsBoundaryPoint (Ψ (halfLineMap κ p.1, j p.2))
    rcases hp with hp | hp
    · exact hDb _ (hΨ.mapsTo _ (hjD _ hp.2))
    · have h1 : halfLineMap κ p.1 = halfLineMk 0 := by
        refine halfLine_ext ?_
        rw [hcoord, halfLineCoord_mk, max_self]
        have h2 : halfLineCoord p.1 = 0 := (mem_boundary_euclideanHalfSpace_iff _).1 hp.1
        rw [h2, hκ0]
      rw [h1, hΨ.zero]
      exact hjb _
  · have h0 : sq (halfLineMk 0, z) = (halfLineMk 0, z) := prodMap_halfLineMap_of_eq (by
      change κ (halfLineCoord (halfLineMk 0)) = halfLineCoord (halfLineMk 0)
      rw [halfLineCoord_mk_of_nonneg le_rfl, hκ0])
    rw [comp_apply, h0, hc₀0]

end Checks
