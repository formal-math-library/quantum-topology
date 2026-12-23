/-
Points of the fibres with tori in general position.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.SewingPairs
import Canon.Goldman.Ergodicity.Proofs.Compact.SewingTori
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Points and values for the sewing step

Two conjugates of a maximal abelian subspace meet in central vectors only, for a dense open set of
conjugating elements: near a conjugating element where the intersection has the least dimension a
vector `z` of it moves continuously, so `⁅z, ξ⁆` lies in the sum of the two subspaces, which
commutes with `z`.  Along fibres of the commutator the tori of the conjugates `a b a⁻¹` take all
positions near the torus at the base point, so arbitrarily near it the tori of several handles
meet pairwise in the centre.  The closed set of small values is made stable under inversion,
which gives both pairs of the sewing twist over the other values.

## Main results

* `Goldman.CompactErgodicity.Orbit.dense_setOf_inf_conj_le_center`: general position.
* `Goldman.CompactErgodicity.Orbit.exists_sewingPoints`: points of several fibres.
* `Goldman.CompactErgodicity.Orbit.exists_sewingValues`: the set of values.
-/

open Filter Function Module Set LieGroup LieGroup.ChartCalculus
open scoped Manifold ContDiff Topology commutatorElement Matrix.Norms.L2Operator

noncomputable section

namespace Goldman.CompactErgodicity.Orbit

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ChartedSpace E G] [Group G]
  [LieGroup 𝓘(ℝ, E) ∞ G] (Bc : E →L[ℝ] E →L[ℝ] ℝ)
  (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
  (hsym : ∀ a b : E, Bc a b = Bc b a) (hpos : ∀ a : E, a ≠ 0 → 0 < Bc a a)
  {t : Submodule ℝ E} (habel : ∀ x ∈ t, ∀ y ∈ t, structureForm 𝓘(ℝ, E) G x y = 0)

include hB hpos habel in
/-- **General position.** Every non-empty open set has an element `k` such that `t` meets its
conjugate by `k` only in central vectors. -/
theorem dense_setOf_inf_conj_le_center :
    Dense {k : G | ∀ z ∈ t, chartAd 𝓘(ℝ, E) k⁻¹ z ∈ t →
      z ∈ Goldman.centerSubmodule 𝓘(ℝ, E) G} := by
  classical
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨n, ι, hι, hinj, -⟩ := exists_injective_unitary_representation E G
  obtain ⟨ex, hex, hexs, hex0, -⟩ := exists_smooth_exponential (E := E) hι hinj
  set β := structureForm 𝓘(ℝ, E) G
  refine dense_iff_inter_open.2 fun U hU hne => ?_
  obtain ⟨Q, hQ⟩ := t.exists_isCompl
  let π : E →L[ℝ] Q := LinearMap.toContinuousLinearMap (Q.projectionOnto t hQ.symm)
  have hπ : ∀ {v}, π v = 0 ↔ v ∈ t := fun {v} => Submodule.projectionOnto_apply_eq_zero_iff hQ.symm
  let T : G → t →L[ℝ] Q := fun k => π.comp ((chartAd 𝓘(ℝ, E) k⁻¹).comp t.subtypeL)
  have hTker : ∀ {k : G} {v : t},
      v ∈ (T k).toLinearMap.ker ↔ chartAd 𝓘(ℝ, E) k⁻¹ v ∈ t := fun {k v} => hπ
  have hTc : Continuous T := by
    have := continuous_chartAd (E := E) (G := G)
    fun_prop
  have : Nonempty U := hne.to_subtype
  obtain ⟨⟨k₀, hk₀⟩, hmin⟩ := Nat.sInf_mem
    (range_nonempty fun k : U => finrank ℝ (T k).toLinearMap.ker)
  refine ⟨k₀, hk₀, fun z hz hz' => (Goldman.mem_centerSubmodule 𝓘(ℝ, E)).2 fun ξ => ?_⟩
  -- near `k₀` the intersection has the same dimension and depends continuously on `k`
  set R := LinearMap.range (T k₀).toLinearMap
  obtain ⟨P, hP⟩ := R.subtype.exists_leftInverse_of_injective R.ker_subtype
  let Pc : Q →L[ℝ] R := LinearMap.toContinuousLinearMap P
  obtain ⟨S, hS⟩ := (T k₀).toLinearMap.rangeRestrict.exists_rightInverse_of_surjective
    (T k₀).toLinearMap.range_rangeRestrict
  let Sc : R →L[ℝ] t := LinearMap.toContinuousLinearMap S
  let A : G → R →L[ℝ] R := fun k => Pc.comp ((T k).comp Sc)
  have hA₀ : A k₀ = 1 := ContinuousLinearMap.ext fun r => by
    have h1 : (T k₀).toLinearMap (S r) = (r : Q) :=
      congrArg Subtype.val (LinearMap.congr_fun hS r)
    change P (T k₀ (S r)) = r
    rw [show T k₀ (S r) = (r : Q) from h1]
    exact LinearMap.congr_fun hP r
  have hAc : Continuous A := by fun_prop
  have hunit : ∀ᶠ k in 𝓝 k₀, IsUnit (A k) := hAc.continuousAt.eventually
    ((Units.isOpen (R := R →L[ℝ] R)).mem_nhds (show IsUnit (A k₀) from hA₀ ▸ isUnit_one))
  let zt : t := ⟨z, hz⟩
  let Z : G → t := fun k => zt - Sc (Ring.inverse (A k) (Pc (T k zt)))
  have hZc : ContinuousAt Z k₀ := by
    have h : ContinuousAt (fun k => Ring.inverse (A k)) k₀ := by
      refine ContinuousAt.comp (g := Ring.inverse) ?_ hAc.continuousAt
      rw [hA₀]
      have : CompleteSpace R := FiniteDimensional.complete ℝ R
      simpa using NormedRing.inverse_continuousAt (R := R →L[ℝ] R) 1
    exact continuousAt_const.sub (Sc.continuous.continuousAt.comp
      (h.clm_apply (Pc.continuous.continuousAt.comp
        (hTc.continuousAt.clm_apply continuousAt_const))))
  have hTz : T k₀ zt = 0 := hπ.2 hz'
  have hZ₀ : Z k₀ = zt := by simp [Z, hTz]
  have hle : ∀ᶠ k in 𝓝 k₀,
      finrank ℝ (T k).toLinearMap.ker ≤ finrank ℝ (T k₀).toLinearMap.ker :=
    eventually_finrank_ker_le (T := fun k => (T k).toLinearMap) fun v =>
      (hTc.continuousAt.clm_apply continuousAt_const).tendsto
  have hmem : ∀ᶠ k in 𝓝 k₀, chartAd 𝓘(ℝ, E) k⁻¹ (Z k : E) ∈ t := by
    filter_upwards [hunit, hle, hU.mem_nhds hk₀] with k hu hk hkU
    obtain ⟨u, hu⟩ := hu
    have hmin' : finrank ℝ (T k₀).toLinearMap.ker ≤ finrank ℝ (T k).toLinearMap.ker :=
      hmin.trans_le (Nat.sInf_le ⟨⟨k, hkU⟩, rfl⟩)
    let M : t →ₗ[ℝ] R := Pc.toLinearMap.comp (T k).toLinearMap
    have hMsurj : LinearMap.range M = ⊤ := LinearMap.range_eq_top.2 fun r =>
      ⟨Sc ((↑u⁻¹ : R →L[ℝ] R) r), by
        change A k ((↑u⁻¹ : R →L[ℝ] R) r) = r
        rw [← hu, ← mul_apply_eq_comp, u.mul_inv, one_apply_eq_self]⟩
    have hker : (T k).toLinearMap.ker = M.ker := by
      refine Submodule.eq_of_le_of_finrank_le (fun v hv => ?_) ?_
      · change Pc (T k v) = 0
        rw [show T k v = 0 from hv, map_zero]
      · have h1 := M.finrank_range_add_finrank_ker
        have h2 := (T k₀).toLinearMap.finrank_range_add_finrank_ker
        rw [hMsurj, finrank_top] at h1
        simp only [R] at h1 h2 ⊢
        omega
    refine hTker.1 (hker ▸ LinearMap.mem_ker.2 ?_)
    change Pc (T k (zt - Sc (Ring.inverse (A k) (Pc (T k zt))))) = 0
    rw [map_sub, map_sub, sub_eq_zero]
    change _ = A k (Ring.inverse (A k) (Pc (T k zt)))
    rw [← hu, Ring.inverse_unit, ← mul_apply_eq_comp, u.mul_inv, one_apply_eq_self]
  -- the bracket with `z` takes its values in the two subspaces
  set t' := t.map (chartAd 𝓘(ℝ, E) k₀).toLinearMap
  let F : ℝ → E →L[ℝ] E := fun s => chartAd 𝓘(ℝ, E) (ex (s • ξ))
  have hFd : HasDerivAt F (deriv F 0) 0 :=
    ((contDiffAt_chartAd 𝓘(ℝ, E) ((hexs _).comp (0 : ℝ)
      (contDiff_id.smul contDiff_const).contDiffAt.contMDiffAt)).differentiableAt
        (by simp)).hasDerivAt
  have hF' : deriv F 0 z = β z ξ := by
    have h1 := hFd.clm_apply (hasDerivAt_const (0 : ℝ) z)
    have h2 : HasDerivAt (fun s : ℝ => (s • ξ, z)) (ξ, (0 : E)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ξ).prodMk (hasDerivAt_const (0 : ℝ) z)
    have h3 := HasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (show HasFDerivAt (fun p : E × E => chartAd 𝓘(ℝ, E) (ex p.1) p.2)
        (ContinuousLinearMap.snd ℝ E E + (β z).comp (ContinuousLinearMap.fst ℝ E E))
        ((fun s : ℝ => (s • ξ, z)) 0) by
          simpa using ((contDiff_chartAd_expMap hι hinj hex).2 z).hasFDerivAt) h2
    simpa using h1.unique h3
  have hlim : deriv F 0 z ∈ t ⊔ t' := by
    let γ : ℝ → G := fun s => (ex (s • ξ))⁻¹ * k₀
    have hγ : Tendsto γ (𝓝[≠] 0) (𝓝 k₀) :=
      ((((hexs.continuous.comp (continuous_id.smul continuous_const)).inv).mul
        continuous_const).tendsto' 0 k₀ (by simp [hex0])).mono_left nhdsWithin_le_nhds
    have hZlim : Tendsto (fun s => (Z (γ s) : E)) (𝓝[≠] 0) (𝓝 z) :=
      (continuous_subtype_val.tendsto' zt z rfl).comp ((hZc.tendsto.comp hγ).mono_right
        (by rw [hZ₀]))
    have hslope := hasDerivAt_iff_tendsto_slope.1 hFd
    have hev : Continuous fun q : (E →L[ℝ] E) × E => q.1 q.2 :=
      isBoundedBilinearMap_apply.continuous
    refine (t ⊔ t').closed_of_finiteDimensional.mem_of_tendsto
      ((hev.tendsto _).comp (hslope.prodMk_nhds hZlim)) ?_
    filter_upwards [hγ.eventually hmem] with s hs
    simp only [comp_apply, slope_def_module, sub_zero, smul_apply, sub_apply]
    refine Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.mem_sup_right ?_)
      (Submodule.mem_sup_left ?_))
    · refine ⟨_, hs, ?_⟩
      change chartAd 𝓘(ℝ, E) k₀ (chartAd 𝓘(ℝ, E) ((ex (s • ξ))⁻¹ * k₀)⁻¹ _) = _
      rw [← ContinuousLinearMap.comp_apply, ← chartAd_mul, mul_inv_rev, mul_inv_cancel_left,
        inv_inv]
    · simp only [F, zero_smul, hex0, chartAd_one, ContinuousLinearMap.id_apply]
      exact (Z (γ s)).2
  have hsup : t ⊔ t' ≤ LinearMap.ker (β z).toLinearMap := by
    refine sup_le (fun x hx => habel z hz x hx) ?_
    rintro _ ⟨x, hx, rfl⟩
    change β z (chartAd 𝓘(ℝ, E) k₀ x) = 0
    conv_lhs => rw [← chartAd_apply_inv 𝓘(ℝ, E) k₀ z]
    rw [← chartAd_structureForm, habel _ hz' x hx, map_zero]
  have h0 : β z ξ = 0 :=
    eq_zero_of_mem_range_of_mem_ker Bc hB hpos ⟨ξ, rfl⟩ (hsup (hF' ▸ hlim))
  rw [structureForm_swap, h0, neg_zero]

variable (hmax : ∀ y, (∀ x ∈ t, structureForm 𝓘(ℝ, E) G x y = 0) → y ∈ t) [ConnectedSpace G]

include hmax in
/-- The conjugating elements in general position form an open set. -/
theorem isOpen_setOf_inf_conj_le_center :
    IsOpen {k : G | ∀ z ∈ t, chartAd 𝓘(ℝ, E) k⁻¹ z ∈ t →
      z ∈ Goldman.centerSubmodule 𝓘(ℝ, E) G} := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  set c := Goldman.centerSubmodule 𝓘(ℝ, E) G
  have hct : c ≤ t := fun ζ hζ => hmax ζ fun x _ => (Goldman.mem_centerSubmodule 𝓘(ℝ, E)).1 hζ x
  obtain ⟨V, hV⟩ := c.exists_isCompl
  obtain ⟨Q, hQ⟩ := t.exists_isCompl
  let π : E →L[ℝ] Q := LinearMap.toContinuousLinearMap (Q.projectionOnto t hQ.symm)
  have hπ : ∀ {v}, π v = 0 ↔ v ∈ t := fun {v} => Submodule.projectionOnto_apply_eq_zero_iff hQ.symm
  let L : G → (t ⊓ V : Submodule ℝ E) →L[ℝ] Q := fun k =>
    π.comp ((chartAd 𝓘(ℝ, E) k⁻¹).comp (t ⊓ V).subtypeL)
  have hL : Continuous L := by
    have := continuous_chartAd (E := E) (G := G)
    fun_prop
  convert ContinuousLinearMap.isOpen_injective.preimage hL using 1
  ext k
  refine ⟨fun h => (injective_iff_map_eq_zero _).2 fun v hv =>
    Subtype.ext (hV.disjoint.eq_bot.le ⟨h v v.2.1 (hπ.1 hv), v.2.2⟩), fun h z hz hz' => ?_⟩
  obtain ⟨ζ, hζ, v, hv, rfl⟩ := Submodule.mem_sup.1 (hV.sup_eq_top ▸ Submodule.mem_top (x := z))
  have hvt : v ∈ t := by simpa using t.sub_mem hz (hct hζ)
  rw [map_add, chartAd_apply_of_mem_centerSubmodule _ hζ] at hz'
  have h0 : (⟨v, hvt, hv⟩ : (t ⊓ V : Submodule ℝ E)) = 0 :=
    (injective_iff_map_eq_zero _).1 h _ (hπ.2 (by simpa using t.sub_mem hz' (hct hζ)))
  rw [show v = 0 from congrArg Subtype.val h0, add_zero]
  exact hζ

include hB hsym hpos habel hmax in
/-- **Points in general position.** Let finitely many pairs `(a i, b i)` run through fibres of the
commutator with velocities the whole kernel at `p i`, each `a b a⁻¹` fixing exactly `t` there.
Arbitrarily near `p` the vectors fixed by two of these conjugates at a time are central. -/
theorem exists_sewingPoints {I : Type*} [Finite I] {P : I → Type*}
    [∀ i, NormedAddCommGroup (P i)] [∀ i, NormedSpace ℝ (P i)] [∀ i, FiniteDimensional ℝ (P i)]
    {a b : ∀ i, P i → G} {p : ∀ i, P i}
    (ha : ∀ i, ContMDiffAt 𝓘(ℝ, P i) 𝓘(ℝ, E) ∞ (a i) (p i))
    (hb : ∀ i, ContMDiffAt 𝓘(ℝ, P i) 𝓘(ℝ, E) ∞ (b i) (p i))
    (hfull : ∀ i, ∀ α ε : E,
      handleMap (chartAdRep 𝓘(ℝ, E)) (a i (p i)) (b i (p i)) (α, ε) = 0 →
        ∃ u, rightLogDeriv 𝓘(ℝ, E) (a i) (p i) u = α ∧ rightLogDeriv 𝓘(ℝ, E) (b i) (p i) u = ε)
    (hu : ∀ i v, chartAd 𝓘(ℝ, E) (a i (p i) * b i (p i) * (a i (p i))⁻¹) v = v ↔ v ∈ t)
    {N : Set (∀ i, P i)} (hN : N ∈ 𝓝 p) :
    ∃ q ∈ N, ∀ i j, i ≠ j → ∀ z,
      chartAd 𝓘(ℝ, E) (a i (q i) * b i (q i) * (a i (q i))⁻¹) z = z →
      chartAd 𝓘(ℝ, E) (a j (q j) * b j (q j) * (a j (q j))⁻¹) z = z →
      z ∈ Goldman.centerSubmodule 𝓘(ℝ, E) G := by
  classical
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  obtain ⟨n, ι, hι, hinj, -⟩ := exists_injective_unitary_representation E G
  obtain ⟨ex, hex, hexs, hex0, -, -, -, hexvel⟩ :=
    exists_smooth_exponential (E := E) (φ := ι) hι hinj
  have hexd := rightLogDeriv_exp_zero hexs hexvel
  have hAd : ∀ (g k : G) y, chartAd 𝓘(ℝ, E) (g * k) y =
      chartAd 𝓘(ℝ, E) g (chartAd 𝓘(ℝ, E) k y) := fun g k y => by rw [chartAd_mul]; rfl
  -- the torus coordinates
  let u : ∀ i, P i → G := fun i q => a i q * b i q * (a i q)⁻¹
  have hus : ∀ i, ContMDiffAt 𝓘(ℝ, P i) 𝓘(ℝ, E) ∞ (u i) (p i) := fun i =>
    ((ha i).mul (hb i)).mul (ha i).inv
  choose v hvs hvp hvo hvd hvt using fun i =>
    exists_torusCoordinate Bc hB hpos habel hι hinj hex hexs hex0 hexd (D := univ) (hus i) (hu i)
      fun x => by
      obtain ⟨α, ε, h0, hmem⟩ := exists_fibre_velocity Bc hB hsym hpos (hu i) x
      obtain ⟨w, hw₁, hw₂⟩ := hfull i α ε (by
        rw [← h0]; simp [handleMap, chartAdRep_apply, ← hAd, mul_assoc])
      exact ⟨w, mem_univ w, by rw [rightLogDeriv_conj (ha i) (hb i), hw₁, hw₂]; exact hmem⟩
  let W : Submodule ℝ E :=
    { carrier := {x | ∀ y ∈ t, Bc x y = 0}
      add_mem' := fun hu hv y hy => by simp [hu y hy, hv y hy]
      zero_mem' := fun y _ => by simp
      smul_mem' := fun r u hu y hy => by simp [hu y hy] }
  obtain ⟨W', hW'⟩ := W.exists_isCompl
  let pW : E →L[ℝ] W := LinearMap.toContinuousLinearMap (W.projectionOnto W' hW')
  have hpW : ∀ x (hx : x ∈ W), pW x = ⟨x, hx⟩ := fun x hx =>
    Submodule.projectionOnto_apply_left hW' ⟨x, hx⟩
  rw [nhds_pi, Filter.mem_pi'] at hN
  obtain ⟨J, V, hV, hVN⟩ := hN
  -- the conjugating elements available for each pair
  have hK : ∀ i, ∃ K ∈ 𝓝 (1 : G), ∀ k ∈ K, ∃ q ∈ V i, ∀ z,
      chartAd 𝓘(ℝ, E) (u i q) z = z → chartAd 𝓘(ℝ, E) k⁻¹ z ∈ t := fun i => by
    have h := image_mem_map (m := fun q => pW (v i q)) (inter_mem (hV i) (hvt i))
    rw [map_nhds_zero_of_surjective pW (fun x => hpW x x.2) (hvs i) (hvp i)
      fun x => (hvd i x x.2).imp fun u hu => hu.2] at h
    have hsup : W ⊔ t = ⊤ := eq_top_iff.2 fun e _ => by
      obtain ⟨f, q, hf, rfl⟩ := exists_fixed_add_sub_chartAd Bc hB hpos (u i (p i)) e
      exact Submodule.add_mem _ (Submodule.mem_sup_right ((hu i f).1 hf))
        (Submodule.mem_sup_left fun y hy => apply_sub_chartAd_eq_zero Bc hB (hu i) q hy)
    refine ⟨_, expMap_mul_image_mem_nhds hι hinj hex hexs hex0 hsup 1
      (prod_mem_nhds h (univ_mem (f := 𝓝 (0 : t)))), ?_⟩
    rintro _ ⟨⟨_, τ⟩, ⟨⟨q, ⟨hqV, hqt⟩, rfl⟩, -⟩, rfl⟩
    refine ⟨q, hqV, fun z hz => ?_⟩
    have hz' := (hqt z).1 hz
    beta_reduce
    rw [show ((pW (v i q) : W) : E) = v i q by rw [hpW _ (hvo i q)], one_mul, mul_inv_rev, hAd]
    have hfix := chartAd_expMap_eq_self hι hinj hex (habel _ τ.2 _ hz')
    conv in (chartAd 𝓘(ℝ, E) (ex (τ : E))⁻¹ _) => rw [← hfix]
    rw [← hAd, inv_mul_cancel, chartAd_one]
    exact hz'
  choose K hK hKq using hK
  -- elements in general position
  set G₀ := {k : G | ∀ z ∈ t, chartAd 𝓘(ℝ, E) k⁻¹ z ∈ t →
    z ∈ Goldman.centerSubmodule 𝓘(ℝ, E) G}
  let Ω : {r : I × I // r.1 ≠ r.2} → Set (I → G) := fun r =>
    {k | (k r.1.1)⁻¹ * k r.1.2 ∈ G₀}
  have hΩ : Dense (⋂ r, Ω r) := by
    refine dense_iInter_of_isOpen
      (fun r => (isOpen_setOf_inf_conj_le_center hmax).preimage (by fun_prop)) fun r => ?_
    refine dense_iff_inter_open.2 fun O hO hne => ?_
    obtain ⟨k, hk⟩ := hne
    let ψ : G → I → G := fun g => Function.update k r.1.2 (k r.1.1 * g)
    have hψ : Continuous ψ := continuous_const.update r.1.2 (continuous_const_mul _)
    obtain ⟨g, hgO, hg⟩ := (dense_setOf_inf_conj_le_center Bc hB hpos habel).inter_open_nonempty
      (ψ ⁻¹' O) (hO.preimage hψ) ⟨(k r.1.1)⁻¹ * k r.1.2, by simpa [ψ] using hk⟩
    exact ⟨ψ g, hgO, by simpa [Ω, ψ, G₀, Function.update_of_ne r.2] using hg⟩
  obtain ⟨k, hk, hkΩ⟩ := hΩ.inter_open_nonempty (univ.pi fun i => interior (K i))
    (isOpen_set_pi finite_univ fun i _ => isOpen_interior)
    ⟨fun _ => 1, fun i _ => mem_interior_iff_mem_nhds.2 (hK i)⟩
  choose q hqV hq using fun i => hKq i (k i) (interior_subset (hk i (mem_univ i)))
  refine ⟨q, hVN fun i _ => hqV i, fun i j hij z hzi hzj => ?_⟩
  have h := mem_iInter.1 hkΩ ⟨(i, j), hij⟩ _ (hq i z hzi) (by
    rw [← hAd, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel, mul_one]
    exact hq j z hzj)
  have h' := chartAd_mem_centerSubmodule 𝓘(ℝ, E) (k i) h
  rwa [chartAd_apply_inv] at h'

omit [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G] in
/-- A cover of the preimage of a set in the quotient by the centre gives one of the preimage of
the set of inverses. -/
theorem preimage_inv_subset {X : Type*} {ι : Type*} {S : Set (G ⧸ Subgroup.center G)}
    {f : ι → X → G} {D : ι → Set X}
    (h : ((↑) : G → G ⧸ Subgroup.center G) ⁻¹' S ⊆ ⋃ i, f i '' D i) :
    ((↑) : G → G ⧸ Subgroup.center G) ⁻¹' S⁻¹ ⊆ ⋃ i, (fun x => (f i x)⁻¹) '' D i := fun g hg => by
  obtain ⟨i, x, hx, hxg⟩ := mem_iUnion.1 (h (show g⁻¹ ∈ _ from hg))
  exact mem_iUnion.2 ⟨i, x, hx, by simp [hxg]⟩

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] {φ : G →* A}
  (hφ : Continuous φ) (hinjφ : Injective φ) {ex : E → G}
  (hex : ∀ v, φ (ex v) = NormedSpace.exp (repDeriv φ v))
  (hexs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ex) (hex0 : ex 0 = 1)
  {P : Type*} [Group P] [TopologicalSpace P] [T2Space P] [SimplyConnectedSpace P]
  [IsTopologicalGroup P]
  {p : P →* G ⧸ Subgroup.center G} (hp : IsCoveringMap p) {j : P →* G} [DiscreteTopology j.ker]
  (hj : Continuous j)
  (hjp : ∀ z, ((j z : G) : G ⧸ Subgroup.center G) = p z) {c : G → G → P}
  (hc : Continuous fun x : G × G => c x.1 x.2) (hjc : ∀ a b, j (c a b) = ⁅a, b⁆)

include hφ hinjφ hex hexs hex0 hB hsym hpos habel hmax hp hj hjp hc hjc in
/-- **The values for sewing.** Some closed set of the quotient by the centre, stable under
inversion and empty or of codimension at least two, has both pairs of the sewing twist over every
point of `P` not over it. -/
theorem exists_sewingValues :
    ∃ S : Set (G ⧸ Subgroup.center G), IsClosed S ∧ S⁻¹ = S ∧
      (S.Nonempty → finrank ℝ E - 2 + 1 < finrank ℝ E) ∧
      (∃ (f : ℕ → EuclideanSpace ℝ (Fin (finrank ℝ E - 2)) → G)
        (D : ℕ → Set (EuclideanSpace ℝ (Fin (finrank ℝ E - 2)))),
        (∀ i, IsOpen (D i) ∧ ContMDiffOn
          𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E - 2))) 𝓘(ℝ, E) 1 (f i) (D i)) ∧
        ((↑) : G → G ⧸ Subgroup.center G) ⁻¹' S ⊆ ⋃ i, f i '' D i) ∧
      ∀ m, p m ∉ S →
        (∃ a b : G, c a b = m ∧ (∀ y, chartAd 𝓘(ℝ, E) b y = y ↔ y ∈ t) ∧
          ∀ y, chartAd 𝓘(ℝ, E) a y = y → chartAd 𝓘(ℝ, E) b y = y →
            y ∈ Goldman.centerSubmodule 𝓘(ℝ, E) G) ∧
        ∃ a b : G, c a b = m ∧ (∀ y, chartAd 𝓘(ℝ, E) (a * b * a⁻¹) y = y ↔ y ∈ t) ∧
          ∀ y, chartAd 𝓘(ℝ, E) a y = y → chartAd 𝓘(ℝ, E) b y = y →
            y ∈ Goldman.centerSubmodule 𝓘(ℝ, E) G := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have : LieGroup 𝓘(ℝ, E) 1 G := LieGroup.of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
  have : Nonempty G := ⟨1⟩
  obtain ⟨S, hSc, hSd, ⟨f, D, hfD, hcov⟩, hS⟩ :=
    exists_smallValues hφ hinjφ hex hexs hex0 Bc hB hsym hpos habel hmax
  obtain ⟨g, D', hg, hsub⟩ := exists_nat_family (ι := ℕ ⊕ ℕ)
    (p := fun (h : EuclideanSpace ℝ (Fin (finrank ℝ E - 2)) → G) R => IsOpen R ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ E - 2))) 𝓘(ℝ, E) 1 h R)
    (fun _ => ⟨isOpen_empty, fun _ h => h.elim⟩)
    (f := Sum.elim f fun i x => (f i x)⁻¹) (D := Sum.elim D D) (by
      rintro (i | i)
      exacts [hfD i, ⟨(hfD i).1, (hfD i).2.inv⟩])
  refine ⟨S ∪ S⁻¹, hSc.union (hSc.preimage continuous_inv), by simp [union_comm], ?_,
    ⟨g, D', hg, ?_⟩, fun m hm => ⟨?_, ?_⟩⟩
  · rintro ⟨x, hx | hx⟩
    exacts [hSd ⟨x, hx⟩, hSd ⟨_, hx⟩]
  · rw [preimage_union]
    refine (union_subset_union hcov (preimage_inv_subset hcov)).trans (Subset.trans ?_ hsub)
    rintro y (hy | hy) <;> obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    exacts [mem_iUnion.2 ⟨.inl i, hi⟩, mem_iUnion.2 ⟨.inr i, hi⟩]
  · exact exists_pair_regular_left hφ hinjφ hex hexs hex0 Bc hB hsym hpos habel hmax hp hj hjp hc
      hjc fun h => hm (.inl (hjp m ▸ hS _ h))
  · refine exists_pair_regular_right hφ hinjφ hex hexs hex0 Bc hB hsym hpos habel hmax hp hj hjp
      hc hjc fun h => hm (.inr ?_)
    have h1 : p (c 1 1) = 1 := by rw [← hjp, hjc]; simp
    have h' := hjp (m⁻¹ * (c 1 1 * c 1 1)) ▸ hS _ h
    simpa [map_mul, map_inv, h1] using h'

end Goldman.CompactErgodicity.Orbit
