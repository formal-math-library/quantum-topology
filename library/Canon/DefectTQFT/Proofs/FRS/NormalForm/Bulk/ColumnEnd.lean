/-
The free end of a vertical ribbon of a carried network.
-/
import Canon.DefectTQFT.Proofs.FRS.Filling.CollarEnd
import Canon.DefectTQFT.Proofs.FRS.Transport.Marks
import Canon.Lemmas.DefectTQFT.FRS.Realisation.InRegion

/-!
# Free ends off the middle

A ribbon of a carried network which starts on the double off the middle crosses the level of the
double with non-zero speed, and its framings there are those of a smooth field along it which
starts with the vector of a mark.

## Main results

* `DefectTQFT.FRS.exists_columnEnd`.
-/

open CategoryTheory Set Filter Function DGGPR
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface}
  {e : W.carrier → X.carrier × ℝ}

omit [RightRigidCategory C] in
/-- Off the middle the velocity of a collar line crosses the level of the double. -/
theorem mfderiv_level_collarVelocity_ne_zero (he : D.IsConnectingManifold W e)
    (m : MarkedPoint C D.surface.surface) (ht : (D.incl m.pt).2 ≠ 0) :
    mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
      (fun z : X.carrier × ℝ => D.height z.1 - z.2 ^ 2) (D.incl m.pt)
      (collarVelocity W e m.pt 0) ≠ 0 := by
  set G : X.carrier × ℝ → ℝ := fun z => D.height z.1 - z.2 ^ 2
  have hG : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ G :=
    (D.isBoundaryDefining.contMDiff.comp contMDiff_fst).sub
      ((contDiff_id.pow 2).contMDiff.comp contMDiff_snd)
  let dG : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] ℝ :=
    mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) G (D.incl m.pt)
  let di : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    mfderiv (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) D.incl m.pt
  intro h0
  have hdi : ∀ v, dG (di v) = 0 := fun v => by
    have hcomp := mfderiv_comp_apply m.pt (g := G) (f := D.incl)
      (hG.mdifferentiableAt (by simp)) (D.contMDiff_incl.mdifferentiableAt (by simp))
      (v : TangentSpace (𝓡 2) m.pt)
    have hconst : (G ∘ D.incl : D.surface.surface.carrier → ℝ) = fun _ => (0 : ℝ) :=
      funext fun s => sub_eq_zero.2 (D.range_incl.subset (mem_range_self s)).symm
    rw [hconst, mfderiv_const] at hcomp
    exact hcomp.symm
  -- the vectors of the double and the velocity span everything
  set Λ : EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    di.toLinearMap.coprod (LinearMap.id.smulRight
      (collarVelocity W e m.pt 0 : EuclideanSpace ℝ (Fin 2) × ℝ))
  have hΛ : Injective Λ := by
    refine (injective_iff_map_eq_zero _).2 fun ⟨v, c⟩ hvc => ?_
    have hvc' : di v + c • (collarVelocity W e m.pt 0 : EuclideanSpace ℝ (Fin 2) × ℝ) = 0 := hvc
    rcases eq_or_ne v 0 with rfl | hv
    · rw [map_zero, zero_add] at hvc'
      have hne : collarVelocity W e m.pt 0 ≠ 0 :=
        (linearIndependent_pushedVec_collarVelocity he m 0).ne_zero (1 : Fin 2)
      rw [(smul_eq_zero.1 hvc').resolve_right hne]
      rfl
    · exfalso
      have hpush : pushedVec W e { m with vec := v, vec_ne_zero := hv } 0 = di v := by
        rw [pushedVec_eq he]
        exact congrArg (fun f => (mfderiv (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) f m.pt v :
          EuclideanSpace ℝ (Fin 2) × ℝ)) (funext fun y => he.outEnd y)
      have hli := linearIndependent_pushedVec_collarVelocity he
        { m with vec := v, vec_ne_zero := hv } 0
      rw [hpush] at hli
      exact one_ne_zero (LinearIndependent.pair_iff.1 hli 1 c (by rw [one_smul]; exact hvc')).1
  obtain ⟨⟨v, c⟩, hvc⟩ := LinearMap.injective_iff_surjective.1 hΛ
    ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ)
  have hvert : dG (0, 1) = 0 := by
    rw [← hvc]
    show dG (di v + c • (collarVelocity W e m.pt 0 : EuclideanSpace ℝ (Fin 2) × ℝ)) = 0
    rw [map_add, map_smul, hdi, zero_add]
    exact smul_eq_zero_of_right c h0
  set x := (D.incl m.pt).1
  set t := (D.incl m.pt).2
  have hι : HasMFDerivAt 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun τ : ℝ => ((x, τ) : X.carrier × ℝ)) t
      ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)).prod (ContinuousLinearMap.id ℝ ℝ)) :=
    (hasMFDerivAt_const x t).prodMk (hasMFDerivAt_id t)
  have h2 : HasDerivAt (fun τ : ℝ => D.height x - τ ^ 2) (-(2 * t)) t := by
    simpa using (hasDerivAt_pow 2 t).const_sub (D.height x)
  have h1 := mfderiv_comp_apply t (g := G) (f := fun τ : ℝ => ((x, τ) : X.carrier × ℝ))
    (hG.mdifferentiableAt (by simp)) hι.mdifferentiableAt (1 : ℝ)
  rw [hι.mfderiv, show (G ∘ fun τ : ℝ => ((x, τ) : X.carrier × ℝ)) =
    fun τ : ℝ => D.height x - τ ^ 2 from rfl, mfderiv_eq_fderiv, h2.hasFDerivAt.fderiv] at h1
  have h3 : dG (0, 1) = -(2 * t) := h1.symm.trans (one_smul ℝ (-(2 * t)))
  exact ht (by linarith)

variable {M : DecoratedCobordism DecoratedSurface.empty D.surface} {N : Network X}

/-- **A free start on the double, off the middle**: the ribbon crosses the level with non-zero
speed, and its framings there are on the side of a smooth field which starts with the vector of
its mark. -/
theorem exists_columnEnd (hM : IsCarried D N M) (hin : N.IsInRegion D)
    {r : Fin N.graph.ribbons} (hfree : N.graph.IsFree (r, false)) (ht : (N.strand r 0).2 ≠ 0) :
    ∃ m ∈ D.surface.marks, N.strand r 0 = D.incl m.pt ∧
      mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun z : X.carrier × ℝ => D.height z.1 - z.2 ^ 2)
        (N.strand r 0) (curveVelocity (N.strand r) 0) ≠ 0 ∧
      ∃ δ ∈ Ioo (0 : ℝ) 1, ∃ P : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ,
        ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).tangent ∞ (fun s => (⟨N.strand r s, P s⟩ :
          TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (X.carrier × ℝ))) (Icc 0 δ) ∧
        P 0 = mfderiv (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) D.incl m.pt m.vec ∧
        ∀ s ∈ Icc (0 : ℝ) δ, ∃ β γ : ℝ, 0 < β ∧
          N.framing r s = β • P s + γ • curveVelocity (N.strand r) s := by
  obtain ⟨-, f, he, hfig⟩ := hM
  obtain ⟨m, hm, -, -, h0, U, hU, u, hus, hcu⟩ := exists_collarEnd (N' := N) (b := (r, false)) he
    hfig.1 isClosed_empty (fun z hz _ => hz) (fun r s hs => hin.le hs)
      (fun s hs => hin.inner r s hs)
    (notMem_empty _) (hin.free_end (r, false) hfree)
  simp only [RibbonGraphB.level, Bool.false_eq_true, if_false] at h0 hU
  set c := N.strand r
  set v : ℝ → ℝ := fun t => Manifold.halfLineCoord (Manifold.halfLineMk (u t))
  have hv0 : ∀ t, 0 ≤ v t := fun t => Manifold.halfLineCoord_nonneg _
  have hmk : ∀ t, Manifold.halfLineMk (v t) = Manifold.halfLineMk (u t) := fun t =>
    Manifold.halfLineMk_coord _
  have hvs : ContDiffOn ℝ ∞ v (U ∩ Icc 0 1) :=
    contMDiffOn_iff_contDiffOn.1 (Manifold.contMDiff_halfLineCoord.comp_contMDiffOn hus)
  have hmem0 : (0 : ℝ) ∈ U ∩ Icc (0 : ℝ) 1 := ⟨mem_of_mem_nhds hU, le_rfl, zero_le_one⟩
  have hcv : ∀ t ∈ U ∩ Icc (0 : ℝ) 1,
    c t = f (M.toBordismB.outCollar (Manifold.halfLineMk (v t), m.pt)) :=
    fun t ht => by rw [hmk]; exact (hcu t ht).1
  have hstart : c 0 = D.incl m.pt := h0
  have hpt : Manifold.halfLineMk (u 0) = Manifold.halfLineMk 0 := by
    have h := (hcu 0 hmem0).1
    rw [hstart, ← he.outEnd] at h
    exact (congrArg Prod.fst (M.toBordismB.injective_outCollar (he.injective h))).symm
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 hU
  set δ := min (η / 2) (1 / 2)
  have hδ : δ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min (half_pos hη) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  have hsub : Icc 0 δ ⊆ U ∩ Icc (0 : ℝ) 1 := fun t ht => ⟨hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    linarith [ht.2.trans (min_le_left (η / 2) (1 / 2))]), ht.1, ht.2.trans hδ.2.le⟩
  refine ⟨m, hm, hstart, ?_, δ, hδ, fun s => pushedVec M.toBordismB f m (u s), ?_, ?_, fun s hs =>
    (hcu s (hsub hs)).2⟩
  · have hmemN : U ∩ Icc (0 : ℝ) 1 ∈ 𝓝[Icc 0 1] (0 : ℝ) :=
      inter_mem (mem_nhdsWithin_of_mem_nhds hU) self_mem_nhdsWithin
    have hd := (((hvs.differentiableOn (by simp)) 0 hmem0).mono_of_mem_nhdsWithin
      hmemN).hasDerivWithinAt
    have hvel : curveVelocity c 0 = _ • collarVelocity M.toBordismB f m.pt (v 0) :=
      curveVelocity_collarLine he hmem0.2 hd hv0 (eventually_of_mem hmemN hcv)
    have hv00 : v 0 = 0 := by
      simp only [v]
      rw [hpt]
      simp
    rw [hv00] at hvel
    have hne := mfderiv_level_collarVelocity_ne_zero he m (hstart ▸ ht)
    rw [← hstart] at hne
    rw [hvel]
    intro h
    let dG : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] ℝ := mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
      (fun z : X.carrier × ℝ => D.height z.1 - z.2 ^ 2) (c 0)
    refine hne ((smul_eq_zero.1 ((dG.map_smul _ _).symm.trans h)).resolve_left fun h0 => ?_)
    exact (N.framing_independent r 0 hmem0.2).ne_zero (0 : Fin 2)
      (hvel.trans (by rw [h0, zero_smul]))
  · intro s hs
    have h := Manifold.contMDiffWithinAt_vector_collar
      (he.contMDiff.comp M.toBordismB.isLocalDiffeomorph_outCollar.contMDiff)
        ((hus s (hsub hs)).mono hsub)
      m.pt m.vec
    have key : ∀ t ∈ Icc (0 : ℝ) δ, (⟨c t, pushedVec M.toBordismB f m (u t)⟩ :
        TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (X.carrier × ℝ)) =
        ⟨(f ∘ M.toBordismB.outCollar) (Manifold.halfLineMk (u t), m.pt), mfderiv (𝓡 2)
          ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
            (fun z => (f ∘ M.toBordismB.outCollar) (Manifold.halfLineMk (u t), z))
          m.pt m.vec⟩ := fun t ht =>
      Bundle.TotalSpace.ext (hcu t (hsub ht)).1 (heq_of_eq (pushedVec_eq he m _))
    exact h.congr key (key s hs)
  · show pushedVec M.toBordismB f m (u 0) = _
    rw [pushedVec_eq he, hpt]
    exact congrArg (fun g => (mfderiv (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) g m.pt m.vec :
      EuclideanSpace ℝ (Fin 2) × ℝ)) (funext fun y => he.outEnd y)

end DefectTQFT.FRS

end
