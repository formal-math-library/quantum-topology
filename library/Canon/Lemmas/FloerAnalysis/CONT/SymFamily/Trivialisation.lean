/-
Diffeomorphisms of the symmetric products in a family of complex structures with the one at the
base parameter.
-/
import Canon.Lemmas.FloerAnalysis.CONT.SymFamily.Averaging
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Trivialisations of a family of symmetric products

The average of the local identifications is, near the base parameter, bijective for each
parameter, with an inverse that is smooth in the parameter and the point together, read in the
coordinates of any adapted chart.

## Main results

* `FloerAnalysis.SymFamily.IsComplexFamily.exists_isTrivialisation`: a family of symmetric
  products is smoothly trivial near the base parameter, by maps that are the identity outside a
  given neighbourhood of the tuples with a repeated point.
-/

open Set Function Filter SymmetricProductSpace
open scoped Manifold ContDiff Topology

namespace FloerAnalysis.SymFamily.IsComplexFamily

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {κ : Type*} {T : Set ℝ} {U : κ → Set S} {φ : κ → ℝ → S → ℂ} {d : ℕ}

/-- Over the parameters in `J` the maps `G (t, ·)` and `G' (t, ·)` identify the symmetric product
at `t` with the one at the base parameter, smoothly and as the identity outside `W`. -/
structure IsTrivialisation (hA : IsComplexFamily T U φ) (t₀ : ℝ) (J : Set ℝ)
    (W : Set (SymmetricProductSpace S d))
    (G G' : ℝ × SymmetricProductSpace S d → SymmetricProductSpace S d) : Prop where
  isOpen_times : IsOpen J
  base_mem : t₀ ∈ J
  times_subset : J ⊆ T
  apply_base : ∀ x, G (t₀, x) = x
  apply_of_notMem : ∀ t ∈ J, ∀ x ∉ W, G (t, x) = x
  left_inv : ∀ t ∈ J, ∀ x, G' (t, G (t, x)) = x
  right_inv : ∀ t ∈ J, ∀ x, G (t, G' (t, x)) = x
  isSmoothAt : ∀ q ∈ J ×ˢ (univ : Set (SymmetricProductSpace S d)),
    hA.IsSmoothAt 𝓘(ℝ, Fin d → ℂ) G q
  continuousAt_inv : ∀ q ∈ J ×ˢ (univ : Set (SymmetricProductSpace S d)), ContinuousAt G' q
  contMDiffAt_coord_inv : ∀ q ∈ J ×ˢ (univ : Set (SymmetricProductSpace S d)),
    ∀ (I : Set ℝ) (V : Set S) (ψ : ℝ → S → ℂ) (a : hA.IsAdapted I V ψ),
      (q.1, G' q) ∈ a.chart.symSource d →
      ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞
        (fun q => a.chart.coord q.1 (G' q)) q

variable {hA : IsComplexFamily T U φ} {t₀ : ℝ}

omit [Nonempty S] in
/-- A smooth family of maps into a manifold, read as the identity by a smooth function at one
parameter, gives with the parameter a local diffeomorphism there. -/
theorem isLocalDiffeomorphAt_prodMk_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] {f : ℝ × E → M} {c : M → E} {t₀ : ℝ} {e₀ : E}
    (hf : ∀ᶠ y in 𝓝 (t₀, e₀), ContMDiffAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E) ∞ f y)
    (hc : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c (f (t₀, e₀)))
    (hcf : ∀ᶠ e in 𝓝 e₀, c (f (t₀, e)) = e) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
      (fun y : ℝ × E => (y.1, f y)) (t₀, e₀) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (hf.mono fun y hy => contDiffAt_fst.contMDiffAt.prodMk hy) ?_
  set D : ℝ × E →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E) f (t₀, e₀) with hDdef
  have hfd : MDifferentiableAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E) f (t₀, e₀) :=
    hf.self_of_nhds.mdifferentiableAt (by simp)
  set C : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (f (t₀, e₀)) with hCdef
  have hcd : HasFDerivAt (c ∘ f) (C.comp D) (t₀, e₀) :=
    hasMFDerivAt_iff_hasFDerivAt.1
      ((hc.mdifferentiableAt (by simp)).hasMFDerivAt.comp (t₀, e₀) hfd.hasMFDerivAt)
  have h1 : HasFDerivAt (fun e : E => c (f (t₀, e)))
      ((C.comp D).comp (ContinuousLinearMap.inr ℝ ℝ E)) e₀ :=
    hcd.comp e₀ (hasFDerivAt_prodMk_right t₀ e₀)
  have hslice : (C.comp D).comp (ContinuousLinearMap.inr ℝ ℝ E) = ContinuousLinearMap.id ℝ E :=
    h1.unique ((hasFDerivAt_id e₀).congr_of_eventuallyEq hcf)
  have hD : HasMFDerivAt 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (fun y : ℝ × E => (y.1, f y))
      (t₀, e₀) ((ContinuousLinearMap.fst ℝ ℝ E).prod D) :=
    ((hasFDerivAt_fst (p := (t₀, e₀))).hasMFDerivAt).prodMk hfd.hasMFDerivAt
  rw [hD.mfderiv]
  have hinj : Injective ((ContinuousLinearMap.fst ℝ ℝ E).prod D) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hv1 : v.1 = 0 := congrArg Prod.fst hv
    have hv2 : D v = 0 := congrArg Prod.snd hv
    have h := DFunLike.congr_fun hslice v.2
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      show ((0 : ℝ), v.2) = v from Prod.ext hv1.symm rfl, ContinuousLinearMap.comp_apply, hv2,
      map_zero] at h
    exact Prod.ext hv1 h.symm
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := (((ContinuousLinearMap.fst ℝ ℝ E).prod D :
    ℝ × E →L[ℝ] ℝ × E) : ℝ × E →ₗ[ℝ] ℝ × E))).1 hinj⟩

/-- Near the base parameter a map that is smooth in the family and is the identity there gives,
with the parameter, a local diffeomorphism in the coordinates of an adapted chart. -/
theorem isLocalDiffeomorphAt_of_apply_base (hb : hA.IsBasedAt t₀) {J : Set ℝ} (hJ : IsOpen J)
    (htJ : t₀ ∈ J) {G : ℝ × SymmetricProductSpace S d → SymmetricProductSpace S d}
    (hG₀ : ∀ x, G (t₀, x) = x)
    (hG : ∀ q ∈ J ×ˢ (univ : Set (SymmetricProductSpace S d)),
      hA.IsSmoothAt 𝓘(ℝ, Fin d → ℂ) G q)
    {I : Set ℝ} {V : Set S} {ψ : ℝ → S → ℂ} (a : hA.IsAdapted I V ψ)
    {x : SymmetricProductSpace S d} (hx : (t₀, x) ∈ a.chart.symSource d) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × (Fin d → ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℂ)) ∞
      (fun y : ℝ × (Fin d → ℂ) => (y.1, G (y.1, a.chart.point y.1 y.2)))
      (t₀, a.chart.coord t₀ x) := by
  obtain ⟨e₀, he₀⟩ : ∃ e, e = a.chart.coord t₀ x := ⟨_, rfl⟩
  rw [← he₀]
  have hmem : (t₀, e₀) ∈ a.chart.symTarget d := he₀ ▸ a.chart.coord_mem hx
  have hpt : a.chart.point t₀ e₀ = x := by
    rw [he₀]
    have h := a.chart.point_coord hx
    dsimp only at h
    exact h
  refine isLocalDiffeomorphAt_prodMk_fst
    (f := fun y : ℝ × (Fin d → ℂ) => G (y.1, a.chart.point y.1 y.2))
    (c := fun z : SymmetricProductSpace S d => a.chart.coord t₀ z) ?_ ?_ ?_
  · filter_upwards [(a.chart.isOpen_symTarget d).mem_nhds hmem,
      (hJ.preimage continuous_fst).mem_nhds
        (show ((t₀, e₀) : ℝ × (Fin d → ℂ)).1 ∈ J from htJ)] with y hy hyJ
    have h := hG (y.1, a.chart.point y.1 y.2) ⟨hyJ, mem_univ _⟩ I V ψ a (a.chart.point_mem hy)
    dsimp only at h
    rw [a.chart.coord_point hy] at h
    exact h
  · dsimp only
    rw [hG₀, hpt]
    exact a.contMDiffAt_coord_base hb hx.1 hx.2
  · filter_upwards [((a.chart.isOpen_symTarget d).preimage
      (Continuous.prodMk_right t₀)).mem_nhds hmem] with e he
    have h := a.chart.coord_point (y := (t₀, e)) he
    dsimp only at h ⊢
    rw [hG₀]
    exact h

/-- **A family of symmetric products is smoothly trivial near the base parameter.** -/
theorem exists_isTrivialisation [CompactSpace S] (hb : hA.IsBasedAt t₀) (ht₀ : t₀ ∈ T)
    {W : Set (SymmetricProductSpace S d)} (hW : IsOpen W)
    (hdiag : ∀ x, ¬ (points x).Nodup → x ∈ W) :
    ∃ J G G', hA.IsTrivialisation t₀ J W G G' := by
  classical
  obtain ⟨hX, -⟩ := compactSpace_and_isCompact_repeated (S := S) (d := d)
  obtain ⟨J₁, G, hJ₁, htJ₁, hJ₁T, hG₀, hGW, hGsm⟩ :=
    exists_average hb ht₀ hW hdiag
  -- local diffeomorphisms around the pairs with the base parameter
  have hloc : ∀ x : SymmetricProductSpace S d, ∃ (I : Set ℝ) (V : Set S) (ψ : ℝ → S → ℂ)
      (a : hA.IsAdapted I V ψ) (Ψ : PartialDiffeomorph 𝓘(ℝ, ℝ × (Fin d → ℂ))
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℂ)) (ℝ × (Fin d → ℂ))
        (ℝ × SymmetricProductSpace S d) ∞) (N : Set (ℝ × SymmetricProductSpace S d)),
      EqOn (fun y : ℝ × (Fin d → ℂ) => (y.1, G (y.1, a.chart.point y.1 y.2))) Ψ Ψ.source ∧
      (∀ q ∈ N, q ∈ a.chart.symSource d ∧ (q.1, a.chart.coord q.1 q.2) ∈ Ψ.source) ∧
      N ∈ 𝓝 (t₀, x) ∧ Ψ.target ∈ 𝓝 (t₀, x) := by
    intro x
    obtain ⟨I, V, ψ, ht, hF, a⟩ := hA.exists_adapted ht₀ (points x).toFinset
    have hp : (t₀, x) ∈ a.chart.symSource d :=
      ⟨ht, fun q hq => hF (Multiset.mem_toFinset.2 hq)⟩
    obtain ⟨Ψ, hsrc, heq⟩ := isLocalDiffeomorphAt_of_apply_base hb hJ₁ htJ₁ hG₀ hGsm a hp
    have hc : ContinuousAt
        (fun q : ℝ × SymmetricProductSpace S d => (q.1, a.chart.coord q.1 q.2)) (t₀, x) :=
      continuousAt_fst.prodMk
        (a.chart.continuousOn_coord.continuousAt ((a.chart.isOpen_symSource d).mem_nhds hp))
    refine ⟨I, V, ψ, a, Ψ, a.chart.symSource d ∩
      (fun q : ℝ × SymmetricProductSpace S d => (q.1, a.chart.coord q.1 q.2)) ⁻¹' Ψ.source,
      heq, fun q hq => hq, inter_mem ((a.chart.isOpen_symSource d).mem_nhds hp)
        (hc.preimage_mem_nhds (Ψ.open_source.mem_nhds hsrc)), ?_⟩
    have himg : Ψ (t₀, a.chart.coord t₀ x) = (t₀, x) := by
      rw [← heq hsrc]
      have h := a.chart.point_coord hp
      dsimp only at h ⊢
      rw [hG₀, h]
    rw [← himg]
    exact Ψ.open_target.mem_nhds (Ψ.map_source hsrc)
  choose Il Vl ψl al Ψ N heq hN hNn hΨn using hloc
  have hcG : ∀ q, q.1 ∈ J₁ → ContinuousAt G q := fun q hq =>
    (hGsm q ⟨hq, mem_univ _⟩).continuousAt (hJ₁T hq)
  -- injectivity near the base parameter
  have hinj : ∀ᶠ t in 𝓝 t₀,
      ∀ p ∈ (univ : Set (SymmetricProductSpace S d × SymmetricProductSpace S d)),
        G (t, p.1) = G (t, p.2) → p.1 = p.2 := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun p _ => ?_
    have hc₁ : ContinuousAt
        (fun z : ℝ × (SymmetricProductSpace S d × SymmetricProductSpace S d) => (z.1, z.2.1))
        (t₀, p) := (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousAt
    have hc₂ : ContinuousAt
        (fun z : ℝ × (SymmetricProductSpace S d × SymmetricProductSpace S d) => (z.1, z.2.2))
        (t₀, p) := (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousAt
    rcases eq_or_ne p.1 p.2 with hp | hp
    · filter_upwards [hc₁.preimage_mem_nhds (hNn p.1),
        hc₂.preimage_mem_nhds (by dsimp only; rw [← hp]; exact hNn p.1)] with z hz1 hz2 hGz
      obtain ⟨h1s, h1t⟩ := hN _ _ hz1
      obtain ⟨h2s, h2t⟩ := hN _ _ hz2
      have e1 := (al p.1).chart.point_coord h1s
      have e2 := (al p.1).chart.point_coord h2s
      dsimp only at e1 e2 h1t h2t
      have h3 : Ψ p.1 (z.1, (al p.1).chart.coord z.1 z.2.1) =
          Ψ p.1 (z.1, (al p.1).chart.coord z.1 z.2.2) := by
        rw [← heq _ h1t, ← heq _ h2t]
        dsimp only
        rw [e1, e2, hGz]
      have h5 : (al p.1).chart.coord z.1 z.2.1 = (al p.1).chart.coord z.1 z.2.2 :=
        congrArg Prod.snd ((Ψ p.1).toPartialEquiv.injOn h1t h2t h3)
      rw [← e1, ← e2, h5]
    · have hne : G (t₀, p.1) ≠ G (t₀, p.2) := by rwa [hG₀, hG₀]
      have h1 : ContinuousAt (fun z : ℝ × (SymmetricProductSpace S d × SymmetricProductSpace S d) =>
          G (z.1, z.2.1)) (t₀, p) := ContinuousAt.comp_of_eq (hcG (t₀, p.1) htJ₁) hc₁ rfl
      have h2 : ContinuousAt (fun z : ℝ × (SymmetricProductSpace S d × SymmetricProductSpace S d) =>
          G (z.1, z.2.2)) (t₀, p) := ContinuousAt.comp_of_eq (hcG (t₀, p.2) htJ₁) hc₂ rfl
      filter_upwards [(h1.prodMk h2).preimage_mem_nhds
        (isClosed_diagonal.isOpen_compl.mem_nhds hne)] with z hz hGz
      exact absurd hGz hz
  -- surjectivity and local diffeomorphisms near the base parameter
  have hsurj : ∀ᶠ t in 𝓝 t₀, ∀ x ∈ (univ : Set (SymmetricProductSpace S d)),
      (∃ x₀, (t, x) ∈ N x₀) ∧ ∃ x', G (t, x') = x := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun x _ => ?_
    filter_upwards [hNn x, hΨn x] with z hzN hz
    refine ⟨⟨x, hzN⟩, ?_⟩
    have hs := (Ψ x).map_target hz
    have h1 : ((Ψ x).toPartialEquiv.symm z).1 = z.1 ∧
        G (((Ψ x).toPartialEquiv.symm z).1, (al x).chart.point
          ((Ψ x).toPartialEquiv.symm z).1 ((Ψ x).toPartialEquiv.symm z).2) = z.2 :=
      Prod.ext_iff.1 ((heq x hs).trans ((Ψ x).right_inv hz))
    exact ⟨_, by rw [← h1.1]; exact h1.2⟩
  obtain ⟨J₂, hJ₂, hJ₂o, htJ₂⟩ := eventually_nhds_iff.1 (hinj.and hsurj)
  have : Nonempty (SymmetricProductSpace S d) :=
    ⟨SymmetricProductSpace.mk fun _ => Classical.arbitrary S⟩
  set J : Set ℝ := J₁ ∩ J₂ with hJdef
  let G' : ℝ × SymmetricProductSpace S d → SymmetricProductSpace S d :=
    fun q => invFun (fun x => G (q.1, x)) q.2
  have hleft : ∀ t ∈ J, ∀ x, G' (t, G (t, x)) = x := fun t ht x =>
    leftInverse_invFun (f := fun x => G (t, x))
      (fun u v huv => (hJ₂ t ht.2).1 (u, v) (mem_univ _) huv) x
  have hright : ∀ t ∈ J, ∀ x, G (t, G' (t, x)) = x := fun t ht x =>
    rightInverse_invFun (f := fun x => G (t, x))
      (fun u => ((hJ₂ t ht.2).2 u (mem_univ _)).2) x
  -- near every pair the inverse is given by a local diffeomorphism
  have hinv : ∀ q ∈ J ×ˢ (univ : Set (SymmetricProductSpace S d)), ∃ x₀,
      q ∈ (Ψ x₀).target ∧
      (q.1, G' q) ∈ (al x₀).chart.symSource d ∧
      (Ψ x₀).toPartialEquiv.symm q = (q.1, (al x₀).chart.coord q.1 (G' q)) ∧
      ∀ᶠ q' in 𝓝 q, (q'.1, G' q') = (((Ψ x₀).toPartialEquiv.symm q').1, (al x₀).chart.point
          ((Ψ x₀).toPartialEquiv.symm q').1 ((Ψ x₀).toPartialEquiv.symm q').2) := by
    intro q hq
    obtain ⟨⟨x₀, hx₀⟩, -⟩ := (hJ₂ q.1 hq.1.2).2 (G' q) (mem_univ _)
    obtain ⟨hs, ht⟩ := hN _ _ hx₀
    have e1 := (al x₀).chart.point_coord hs
    dsimp only at e1 ht
    have hval : Ψ x₀ (q.1, (al x₀).chart.coord q.1 (G' q)) = q := by
      rw [← heq x₀ ht]
      dsimp only
      rw [e1, hright q.1 hq.1]
    have htgt : q ∈ (Ψ x₀).target := hval ▸ (Ψ x₀).map_source ht
    refine ⟨x₀, htgt, hs, ?_, ?_⟩
    · conv_lhs => rw [← hval]
      exact (Ψ x₀).left_inv ht
    filter_upwards [(Ψ x₀).open_target.mem_nhds htgt,
      ((hJ₁.inter hJ₂o).preimage continuous_fst).mem_nhds hq.1] with q' hq' hqJ
    have hs' := (Ψ x₀).map_target hq'
    obtain ⟨h1, h2⟩ : ((Ψ x₀).toPartialEquiv.symm q').1 = q'.1 ∧
        G (((Ψ x₀).toPartialEquiv.symm q').1, (al x₀).chart.point
          ((Ψ x₀).toPartialEquiv.symm q').1 ((Ψ x₀).toPartialEquiv.symm q').2) = q'.2 :=
      Prod.ext_iff.1 ((heq x₀ hs').trans ((Ψ x₀).right_inv hq'))
    rw [h1] at h2 ⊢
    refine Prod.ext rfl ?_
    conv_lhs => rw [show q' = (q'.1, q'.2) from rfl, ← h2]
    exact hleft q'.1 hqJ _
  refine ⟨J, G, G', hJ₁.inter hJ₂o, ⟨htJ₁, htJ₂⟩, fun t ht => hJ₁T ht.1, hG₀,
    fun t ht => hGW t ht.1, hleft, hright, fun q hq => hGsm q ⟨hq.1.1, hq.2⟩, ?_, ?_⟩
  · intro q hq
    obtain ⟨x₀, htgt, hs, hsymm, hev⟩ := hinv q hq
    have hsy : ContinuousAt (Ψ x₀).toPartialEquiv.symm q :=
      (Ψ x₀).contMDiffOn_invFun.continuousOn.continuousAt ((Ψ x₀).open_target.mem_nhds htgt)
    have hmem := (al x₀).chart.coord_mem hs
    dsimp only at hmem
    have hpc : ContinuousAt (fun y : ℝ × (Fin d → ℂ) => (al x₀).chart.point y.1 y.2)
        ((Ψ x₀).toPartialEquiv.symm q) := by
      rw [hsymm]
      exact (al x₀).chart.continuousOn_point.continuousAt
        (((al x₀).chart.isOpen_symTarget d).mem_nhds hmem)
    refine (hpc.comp hsy).congr ?_
    filter_upwards [hev] with q' hq'
    exact (congrArg Prod.snd hq').symm
  · intro q hq I V ψ a hqa
    obtain ⟨x₀, htgt, hs, hsymm, hev⟩ := hinv q hq
    have hmem := (al x₀).chart.coord_mem hs
    have e1 := (al x₀).chart.point_coord hs
    dsimp only at hmem e1
    have htr := (al x₀).chart.contDiffAt_coord_transition a.chart
      ((al x₀).isHolomorphicTransition a) hmem (by dsimp only; rw [e1]; exact hqa)
    rw [← hsymm] at htr
    refine (htr.contMDiffAt.comp q
      ((Ψ x₀).contMDiffOn_invFun.contMDiffAt ((Ψ x₀).open_target.mem_nhds htgt))
      ).congr_of_eventuallyEq ?_
    filter_upwards [hev] with q' hq'
    exact congrArg (fun z : ℝ × SymmetricProductSpace S d => a.chart.coord z.1 z.2) hq'

end FloerAnalysis.SymFamily.IsComplexFamily
