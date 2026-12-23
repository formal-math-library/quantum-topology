import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.Displaced
import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.LongFamily
import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.MemberCharts
import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.Preimages
import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.SplitTime
import Canon.Lemmas.Manifold.ImmersionCriterion

/-!
# Cuts of long manifolds as objects

Near each parameter the cuts of long manifolds at times where the manifolds are vertical are
objects of the topological cobordism category that depend continuously on the parameter.

## Main results

* `CobordismProgram.Topological.exists_objectParam`
-/

open Set Filter Function Manifold TopCat CobordismProgram.Submanifolds
open FurtherTheorems.TopologicalCobordism Canon.Bordism
open scoped ContDiff Topology

noncomputable section

namespace CobordismProgram.Topological

variable {d N : ℕ} {Y T : Type} {S : Set (EuclideanSpace ℝ (Fin (N + 1)) × T)} {g : S → Y}
  {t : T → ℝ}

/-- The part of the graph over a parameter between two times is parametrised by the points
there. -/
theorem range_eq_restrict {s : T} {a b : ℝ} {M : Type} {y : M → S} {p : M → ℕ →₀ ℝ}
    (hys : ∀ m, (y m).1.2 = s) (hp : ∀ m, p m = finiteCoordinates (N + 1) (y m).1.1)
    (hab : ∀ m, (y m).1.1 0 ∈ Icc a b)
    (hsurj : ∀ e, (e, s) ∈ S → e 0 ∈ Icc a b → ∃ m, (y m).1.1 = e) :
    (range fun m ↦ (p m, g (y m))) = GMTW.restrict (liftGraph g s) a b := by
  refine Set.ext fun z ↦ ⟨?_, fun hz ↦ ?_⟩
  · rintro ⟨m, rfl⟩
    have hm : ((y m).1.1, s) = (y m).1 := Prod.ext rfl (hys m).symm
    refine ⟨⟨_, hm ▸ (y m).2, Prod.ext (hp m) (congrArg g (Subtype.ext hm.symm))⟩, ?_⟩
    show GMTW.time (p m) ∈ Icc a b
    rw [hp, time_finiteCoordinates]
    exact hab m
  · obtain ⟨⟨e, he, rfl⟩, h0⟩ := hz
    replace h0 : GMTW.time (finiteCoordinates (N + 1) e) ∈ Icc a b := h0
    rw [time_finiteCoordinates] at h0
    obtain ⟨m, rfl⟩ := hsurj e he h0
    exact ⟨m, Prod.ext (hp m) (congrArg g (Subtype.ext (Prod.ext rfl (hys m))))⟩

/-- A tangent space that contains the direction of time is the sum of this direction and its
part in the other coordinates. -/
theorem map_finiteCoordinates_eq {W : Submodule ℝ (EuclideanSpace ℝ (Fin (N + 1)))}
    (hW : EuclideanSpace.single 0 1 ∈ W)
    {D : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin (N + 1))}
    (hD : ∀ u, D u = (splitTime N).symm (u, 0)) :
    W.map (finiteCoordinates (N + 1)) = Submodule.span ℝ {Finsupp.single 0 1} ⊔
      (W.comap D).map ((GMTW.ambient N).comp (LinearMap.inl ℝ _ ℝ)) := by
  have h₁ : finiteCoordinates (N + 1) (EuclideanSpace.single 0 1) = Finsupp.single 0 1 := by
    rw [← splitTime_symm_zero, finiteCoordinates_splitTime_symm]
    simp [GMTW.ambient]
  have h₂ : ∀ u, finiteCoordinates (N + 1) (D u) =
      (GMTW.ambient N).comp (LinearMap.inl ℝ _ ℝ) u := fun u ↦ by
    rw [hD, finiteCoordinates_splitTime_symm]
    rfl
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rintro _ ⟨w, hw, rfl⟩
    have hw' : w = w 0 • EuclideanSpace.single 0 1 + D (splitTime N w).1 := by
      rw [hD, ← splitTime_symm_zero, ← map_smul, ← map_add]
      simp [← splitTime_snd]
    rw [hw', map_add, map_smul, h₁, h₂]
    refine Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
      (Submodule.mem_map_of_mem ?_)
    rw [Submodule.mem_comap, ← add_sub_cancel_left (w 0 • EuclideanSpace.single 0 1) (D _), ← hw']
    exact W.sub_mem hw (W.smul_mem _ hW)
  · rw [Submodule.span_singleton_le_iff_mem, ← h₁]
    exact Submodule.mem_map_of_mem hW
  · rintro _ ⟨u, hu, rfl⟩
    exact h₂ u ▸ Submodule.mem_map_of_mem hu

/-- At times where the members are vertical the inclusions are transverse to them. -/
theorem isTransverse_atTime (htan : ∀ s e, (e, s) ∈ S → e 0 = t s →
    EuclideanSpace.single 0 1 ∈ tangentSpan {e | (e, s) ∈ S} e) :
    IsTransverse (atTime t) S := fun q hq u ↦ by
  have h : u - fibreDeriv (atTime t) q (splitTime N u).1 = u 0 • EuclideanSpace.single 0 1 := by
    rw [fibreDeriv_atTime, ← splitTime_symm_zero, ← map_smul, sub_eq_iff_eq_add, ← map_add]
    simp [← splitTime_snd]
  refine ⟨(splitTime N u).1, ?_⟩
  rw [h]
  exact Submodule.smul_mem _ _ (htan q.2 _ hq (atTime_zero q))

/-- **Cuts as objects.** Near each parameter the cuts at the times `t` are the images of one closed
manifold, continuously in the parameter. -/
theorem exists_objectParam [NeZero d] [TopologicalSpace Y] {η : C(Y, infiniteGrassmannian d)}
    [TopologicalSpace T] (hg : IsLongFamily η S g) (ht : Continuous t)
    (htan : ∀ s e, (e, s) ∈ S → e 0 = t s →
      EuclideanSpace.single 0 1 ∈ tangentSpan {e | (e, s) ∈ S} e) (s₀ : T) :
    ∃ (U : Set T) (M : Type) (_ : TopologicalSpace M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin (d - 1))) M) (_ : IsManifold (𝓡 (d - 1)) ∞ M)
      (_ : CompactSpace M) (q : U → GMTW.ObjectParam η N M), IsOpen U ∧ s₀ ∈ U ∧ Continuous q ∧
      ∀ s : U, (q s).graph = (t s, GMTW.restrict (liftGraph g s) (t s) (t s)) := by
  set k := Module.finrank ℝ (EuclideanSpace ℝ (Fin (N + 1))) - d with hk
  have hcut : IsCutOut k S := isCutOut_of_isFibrewiseSubmanifold hg.isFibrewiseSubmanifold
  have htr := isTransverse_atTime htan
  have hgs := isSmoothAlongFibres_atTime (N := N) ht
  have hgc : Continuous fun q : EuclideanSpace ℝ (Fin N) × T ↦ (atTime t q, q.2) :=
    (continuousOn_univ.1 (continuousOn_of_isSmoothAlongFibres hgs)).prodMk continuous_snd
  let S' : Set (EuclideanSpace ℝ (Fin N) × T) := {q | (atTime t q, q.2) ∈ S}
  have hS : IsCutOut k S' := hcut.preimage hgs htr
  have hScl : IsClosed S' := hg.isClosed.preimage hgc
  have hdim : ∀ q ∈ S', Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = d - 1 + k := fun q hq ↦ by
    have h₁ := le_finrank_of_isFibrewiseSubmanifold hg.isFibrewiseSubmanifold hq
    have h₂ := NeZero.pos d
    rw [finrank_euclideanSpace_fin] at h₁ hk ⊢
    omega
  -- the cuts are bounded
  obtain ⟨c, hc⟩ := norm_le_of_forall_abs_le N
  obtain ⟨C, hC⟩ := hg.exists_bound s₀ (|t s₀| + 1)
  have hb : ∀ᶠ s in 𝓝 s₀, ∀ e ∈ (univ : Set (EuclideanSpace ℝ (Fin N))), (e, s) ∈ S' →
      ‖e‖ ≤ c * |C| := by
    filter_upwards [hC, ht.abs.continuousAt.eventually_lt_const (lt_add_one |t s₀|)]
      with s hs hts e _ he
    refine hc e _ (abs_nonneg C) fun i ↦ ?_
    have h₁ : atTime t (e, s) i.succ = e i := by rw [← splitTime_fst, splitTime_atTime]
    rw [← h₁]
    exact (hs _ he (by rw [atTime_zero]; exact hts.le) i).trans (le_abs_self C)
  obtain ⟨δ, U, F, -, hU, hsU, hF, hbij⟩ := hS.exists_bijOn hScl isClosed_univ hb one_pos
    fun _ _ _ _ _ ↦ Iff.rfl
  simp only [inter_univ] at hF hbij
  -- the closed manifold
  let K : Set (EuclideanSpace ℝ (Fin N)) := {e | (e, s₀) ∈ S'}
  have hch : ∀ x : K, ∃ c : DomainChart (𝓡 (d - 1)) K, (x : EuclideanSpace ℝ (Fin N)) ∈ c.source :=
    fun x ↦ hS.exists_domainChart (hdim _ x.2) x.2
  let _ := DomainChart.chartedSpace hch
  have := DomainChart.isManifold hch
  have hval := DomainChart.contMDiff_val hch
  have hKc : IsCompact K := by
    have := FiniteDimensional.proper_real (EuclideanSpace ℝ (Fin N))
    exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) (c * |C|)).of_isClosed_subset
      (hScl.preimage (Continuous.prodMk_left s₀)) fun e he ↦
        mem_closedBall_zero_iff.2 (hb.self_of_nhds e trivial he)
  have := isCompact_iff_compactSpace.1 hKc
  have hr := hF.isLocalRestriction (ι := (Subtype.val : K → _)) Subtype.prop
  have hmd : ∀ (s : U) (x : K), Injective (mfderiv (𝓡 (d - 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N))
      (fun m : K ↦ F (m, s)) x) := fun s x ↦ hF.injective_mfderiv (fun _ h ↦ h) Subtype.prop hval
    s.2 (DomainChart.injective_mfderiv_val hch x)
  have hmem : ∀ (s : U) (x : K), (F (x, s), (s : T)) ∈ S' := fun s x ↦ (hbij s s.2).mapsTo x.2
  let f : U → Emb (EuclideanSpace ℝ (Fin N)) (𝓡 (d - 1)) K := fun s ↦
    ⟨⟨fun m ↦ F (m, s), hr.contMDiff hval s⟩, isSmoothEmbedding_of_injective_mfderiv (by simp)
      (hr.contMDiff hval s) (fun x y h ↦ Subtype.ext ((hbij s s.2).injOn x.2 y.2 h)) (hmd s)⟩
  have hf : Continuous f := continuous_induced_rng.2 (hr.continuous_mk hval)
  -- the structures
  let y : K × U → S := fun q ↦ ⟨(atTime t (F (q.1, q.2), q.2), q.2), hmem q.2 q.1⟩
  have hy : Continuous y := Continuous.subtype_mk (hgc.comp
    ((hr.continuous continuous_subtype_val).prodMk (continuous_subtype_val.comp continuous_snd))) _
  have hgr : Continuous fun q : K × U ↦ g (y q) := hg.continuous.comp hy
  let l : U → C(K, Y) := fun s ↦ ⟨fun m ↦ g (y (m, s)), hgr.comp (Continuous.prodMk_left s)⟩
  have hl : Continuous l :=
    ContinuousMap.continuous_of_continuous_uncurry _ (hgr.comp continuous_swap)
  refine ⟨U, K, inferInstance, inferInstance, inferInstance, inferInstance,
    fun s ↦ ⟨(t s, f s, l s), fun m ↦ ?_⟩, hU, hsU, ?_, fun s ↦ ?_⟩
  · refine (hg.plane_eq (y (m, s))).trans ?_
    rw [map_finiteCoordinates_eq (htan s _ (hmem s m) (atTime_zero _))
      (D := (fibreDeriv (atTime t) (F (m, s), (s : T))).toLinearMap) (fibreDeriv_atTime _)]
    refine congrArg (fun A ↦ _ ⊔ Submodule.map _ A) ?_
    refine (hcut.span_tangentConeAt_preimage hgs htr (hmem s m)).symm.trans ?_
    refine (hF.range_mfderiv (fun _ h ↦ h) Subtype.prop hval s.2
      (DomainChart.injective_mfderiv_val hch m) hS ?_).symm
    rw [hdim _ (hmem s m), finrank_euclideanSpace_fin]
  · exact Continuous.subtype_mk ((ht.comp continuous_subtype_val).prodMk (hf.prodMk hl)) _
  · refine Prod.ext rfl (range_eq_restrict (y := fun m ↦ y (m, s)) (fun _ ↦ rfl)
      (fun m ↦ (finiteCoordinates_splitTime_symm _).symm) (fun m ↦ ?_) fun e he he0 ↦ ?_)
    · rw [Icc_self]
      exact atTime_zero _
    · rw [Icc_self] at he0
      have hes : atTime t ((splitTime N e).1, (s : T)) = e := by
        rw [atTime, ContinuousLinearEquiv.symm_apply_eq, ← show e 0 = t s from he0]
        rfl
      obtain ⟨m, hm, hme⟩ := (hbij s s.2).surjOn (show ((splitTime N e).1, (s : T)) ∈ S' by
        show (atTime t ((splitTime N e).1, (s : T)), (s : T)) ∈ S
        rwa [hes])
      refine ⟨⟨m, hm⟩, ?_⟩
      show atTime t (F (m, s), (s : T)) = e
      rw [show F (m, s) = _ from hme, hes]

end CobordismProgram.Topological
