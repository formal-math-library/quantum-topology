/-
The constants of the taming condition are uniform for nearby complex structures and paths.
-/
import Canon.Lemmas.FloerAnalysis.CONT.TrivialisedFamily
import Canon.Lemmas.FloerAnalysis.EN.Bound
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Taming

/-!
# Uniform constants near a parameter

For a trivialised family of surfaces the derivatives of the tuples read at the parameter `a`, and
the squared lengths for `g` against the area of `v` and `j_a v`, are bounded uniformly for `a`
near the base parameter; and for paths of almost complex structures near a nearly symmetric one
the taming condition off `V` has one constant.  These are the pointwise ingredients of the energy
bound of Ozsváth and Szabó, Holomorphic disks, Lemma 3.5, for structures that vary.

## Main results

* `FloerAnalysis.exists_eventually_inner_mfderiv_le`: the derivatives of a smooth family of maps
  of the product.
* `FloerAnalysis.IsTrivialisedFamily.exists_eventually_sum_sq_le`: the squares against the area
  for `w = j_a v`.
* `FloerAnalysis.exists_eventually_path_sum_sq_le`: the constant of taming near a path.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Bundle HeegaardFloer HeegaardFloer.PathCoefficients HeegaardFloer.ModuliTransport Set Filter
  Function

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : S => TangentSpace 𝓘(ℝ, ℂ) x}

/-- The derivative of the members of a family of maps of the product depends continuously on the
parameter and the tangent vector. -/
theorem continuousAt_mfderiv_member {U : Set P} (hU : IsOpen U)
    {f : P → (Fin d → S) → SymmetricProductSpace S d}
    (hf : ContMDiffOn (𝓘(ℝ, P).prod (tupleModel d)) 𝓘(ℝ, Fin d → ℂ) 1
      (fun q : P × (Fin d → S) => f q.1 q.2) (U ×ˢ univ))
    {a : P} (ha : a ∈ U) (p : Fin d → S) (v : Fin d → ℂ) :
    ContinuousAt (fun z : P × TangentBundle (tupleModel d) (Fin d → S) =>
      (⟨f z.1 z.2.1, mfderiv (tupleModel d) 𝓘(ℝ, Fin d → ℂ) (f z.1) z.2.1 z.2.2⟩ :
        TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))) (a, ⟨p, v⟩) := by
  set F := fun q : P × (Fin d → S) => f q.1 q.2
  set O : Set (P × (Fin d → S)) := U ×ˢ univ
  have hO : IsOpen O := hU.prod isOpen_univ
  set e := equivTangentBundleProd 𝓘(ℝ, P) P (tupleModel d) (Fin d → S)
  set j := fun z : P × TangentBundle (tupleModel d) (Fin d → S) =>
    e.symm ((⟨z.1, 0⟩ : TangentBundle 𝓘(ℝ, P) P), z.2)
  have hj : Continuous j :=
    (contMDiff_equivTangentBundleProd_symm (n := 0)).continuous.comp
      (((contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, P) : P → Type _) (IB := 𝓘(ℝ, P))
        (n := 0)).continuous.comp continuous_fst).prodMk continuous_snd)
  have hT := hf.continuousOn_tangentMapWithin le_rfl hO.uniqueMDiffOn
  have hmem : ∀ᶠ z in 𝓝 (a, (⟨p, v⟩ : TangentBundle (tupleModel d) (Fin d → S))),
      z.1 ∈ U := continuous_fst.continuousAt.preimage_mem_nhds (hU.mem_nhds ha)
  refine ((hT.continuousAt ((hO.preimage (FiberBundle.continuous_proj _ _)).mem_nhds
    ⟨ha, mem_univ _⟩)).comp hj.continuousAt).congr ?_
  filter_upwards [hmem] with z hz
  have hFd : MDifferentiableAt (𝓘(ℝ, P).prod (tupleModel d)) 𝓘(ℝ, Fin d → ℂ) F (z.1, z.2.1) :=
    ((hf _ ⟨hz, mem_univ _⟩).contMDiffAt (hO.mem_nhds ⟨hz, mem_univ _⟩)).mdifferentiableAt
      one_ne_zero
  have hs : HasMFDerivAt (tupleModel d) (𝓘(ℝ, P).prod (tupleModel d))
      (fun q : Fin d → S => (z.1, q)) z.2.1
      ((0 : (Fin d → ℂ) →L[ℝ] P).prod (ContinuousLinearMap.id ℝ (Fin d → ℂ))) :=
    (hasMFDerivAt_const z.1 z.2.1).prodMk (hasMFDerivAt_id z.2.1)
  have hc := (hFd.hasMFDerivAt.comp z.2.1 hs).mfderiv
  simp only [comp_apply, tangentMapWithin]
  rw [mfderivWithin_of_isOpen hO ⟨hz, mem_univ _⟩]
  exact (congrArg (TotalSpace.mk' (Fin d → ℂ) (f z.1 z.2.1))
    (ContinuousLinearMap.ext_iff.1 hc z.2.2)).symm

variable [CompactSpace S]

variable (g) in
/-- **The derivatives of a family of maps of the product are bounded near a parameter.** -/
theorem exists_eventually_inner_mfderiv_le
    (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
      fun x : SymmetricProductSpace S d => TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    {U : Set P} (hU : IsOpen U) {a₀ : P} (ha₀ : a₀ ∈ U)
    {f : P → (Fin d → S) → SymmetricProductSpace S d}
    (hf : ContMDiffOn (𝓘(ℝ, P).prod (tupleModel d)) 𝓘(ℝ, Fin d → ℂ) 1
      (fun q : P × (Fin d → S) => f q.1 q.2) (U ×ˢ univ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ a in 𝓝 a₀, ∀ (p : Fin d → S) (v : Fin d → ℂ),
      G.inner (f a p) (mfderiv (tupleModel d) 𝓘(ℝ, Fin d → ℂ) (f a) p v)
          (mfderiv (tupleModel d) 𝓘(ℝ, Fin d → ℂ) (f a) p v) ≤
        C * ∑ k, g.inner (p k) (v k) (v k) := by
  set L : P × (Fin d → S) → ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :=
    fun x => mfderiv (tupleModel d) 𝓘(ℝ, Fin d → ℂ) (f x.1) x.2 with hL
  have hhom : ∀ (B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ) (y : Fin d → ℂ) (c : ℝ),
      B (c • y) (c • y) = c ^ 2 * B y y := fun B y c => by
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  have hloc : ∀ p₀ : Fin d → S, ∃ C, 0 < C ∧ ∀ᶠ x in 𝓝 (a₀, p₀), ∀ v : Fin d → ℂ,
      G.inner (f x.1 x.2) (L x v) (L x v) ≤ C * ∑ k, g.inner (x.2 k) (v k) (v k) := by
    intro p₀
    set e := trivializationAt (Fin d → ℂ) (TangentSpace (tupleModel d)) p₀ with he
    have hbase : Prod.snd ⁻¹' e.baseSet ∈ 𝓝 (a₀, p₀) :=
      continuous_snd.continuousAt.preimage_mem_nhds
        (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' p₀))
    have hproj : ∀ v : Fin d → ℂ, ContinuousAt
        (fun b : (P × (Fin d → S)) × (Fin d → ℂ) => (b.1.2, b.2)) ((a₀, p₀), v) := fun v =>
      (continuous_fst.snd.prodMk continuous_snd).continuousAt
    refine (exists_eventually_forall_le_mul (x₀ := (a₀, p₀)) hbase
      (f := fun b => G.inner (f b.1.1 b.1.2) (L b.1 (tupleVector p₀ b.1.2 b.2))
        (L b.1 (tupleVector p₀ b.1.2 b.2)))
      (h := fun b => ∑ k, g.inner (b.1.2 k) (tupleVector p₀ b.1.2 b.2 k)
        (tupleVector p₀ b.1.2 b.2 k))
      (R := univ)
      (fun v => continuousAt_inner_symmetricProduct G
        ((continuousAt_mfderiv_member hU hf ha₀ p₀ (tupleVector p₀ p₀ v)).comp_of_eq
          (continuous_fst.fst.continuousAt.prodMk
            ((continuousAt_tupleVector p₀ v).comp_of_eq (hproj v) rfl)) rfl))
      (fun v => tendsto_finsetSum _ fun k _ => continuousAt_inner_surface g
        ((continuousAt_tupleVector_apply p₀ v k).comp_of_eq (hproj v) rfl)
        ((continuousAt_tupleVector_apply p₀ v k).comp_of_eq (hproj v) rfl))
      (fun v hv => absurd (mem_univ _) hv) (fun x _ v c h => h) (fun x _ v c => ?_)
      (fun x _ v c => ?_) (fun v hv _ => ?_)).imp fun C hC => ⟨hC.1, ?_⟩
    · dsimp only
      rw [map_smul (tupleVector p₀ x.2), map_smul (L x)]
      exact hhom (G.inner _) _ c
    · dsimp only
      rw [map_smul (tupleVector p₀ x.2), Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => inner_smul_smul g _ c _ _
    · refine sum_inner_self_pos g p₀ fun h0 => hv ?_
      rw [← e.continuousLinearMapAt_symmL (R := ℝ)
        (FiberBundle.mem_baseSet_trivializationAt' p₀) v]
      exact (congrArg _ h0).trans (map_zero _)
    · filter_upwards [hC.2, hbase] with x hx hxe v
      obtain ⟨u, rfl⟩ := exists_tupleVector_eq hxe v
      exact hx u (mem_univ _)
  choose C hC0 hC using hloc
  choose A hA B hB hAB using fun p => mem_nhds_prod_iff.1 (hC p)
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover B fun p _ => hB p
  refine ⟨∑ p ∈ t, C p, Finset.sum_nonneg fun p _ => (hC0 p).le, ?_⟩
  filter_upwards [(biInter_finset_mem t).2 fun p _ => hA p] with a ha p v
  obtain ⟨p₀, hp₀, hp⟩ := mem_iUnion₂.1 (ht (mem_univ p))
  refine (hAB p₀ (mk_mem_prod (mem_iInter₂.1 ha p₀ hp₀) hp) v).trans
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun q _ => (hC0 q).le) hp₀) ?_)
  by_cases hv : v = 0
  · subst hv
    exact (Finset.sum_eq_zero fun k _ => map_zero (g.inner (p k) (0 : ℂ))).ge
  · exact (sum_inner_self_pos g p hv).le

omit [CompactSpace S] in
/-- The pulled back complex structures act continuously on tangent vectors. -/
theorem IsTrivialisedFamily.continuousOn_pullbackPath {T : P → Type*}
    [∀ a, TopologicalSpace (T a)] [∀ a, ChartedSpace ℂ (T a)] [∀ a, RiemannSurface (T a)]
    [∀ a, Nonempty (T a)] {h : ∀ a, S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T a}
    {Φ : ∀ a, SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
      SymmetricProductSpace (T a) d}
    {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun x : T a => TangentSpace 𝓘(ℝ, ℂ) x}
    {U : Set P} {a₀ : P} {W : Set (SymmetricProductSpace S d)}
    (hF : IsTrivialisedFamily h Φ g g' U a₀ W) :
    ContinuousOn (fun z : P × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) =>
      (⟨z.2.1, pullbackPath (Φ z.1) (complexStructurePath (SymmetricProductSpace (T z.1) d))
        0 z.2.1 z.2.2⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)))
      (U ×ˢ univ) :=
  ((contMDiffOn_of_coefficients (J := fun a =>
    pullbackPath (Φ a) (complexStructurePath (SymmetricProductSpace (T a) d)))
      hF.contDiffOn_pullback).continuousOn.comp
    (f := fun z : P × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) =>
      (z.1, ((0 : ℝ), z.2)))
    (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).continuousOn
    fun z (hz : z ∈ U ×ˢ (univ : Set (TangentBundle 𝓘(ℝ, Fin d → ℂ)
      (SymmetricProductSpace S d)))) => ⟨hz.1, left_mem_Icc.2 zero_le_one, mem_univ _⟩ :)

variable {T : P → Type*} [∀ a, TopologicalSpace (T a)] [∀ a, ChartedSpace ℂ (T a)]
  [∀ a, RiemannSurface (T a)] [∀ a, Nonempty (T a)]
  {h : ∀ a, S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T a}
  {Φ : ∀ a, SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
    SymmetricProductSpace (T a) d}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun x : T a => TangentSpace 𝓘(ℝ, ℂ) x}
  {U : Set P} {a₀ : P} {W : Set (SymmetricProductSpace S d)}

omit [RiemannSurface S] [Nonempty S] [CompactSpace S] in
/-- Every point is an entry of a tuple of distinct points, at any position. -/
theorem exists_injective_tuple_apply_eq (k₀ : Fin d) (x : S) :
    ∃ q : Fin d → S, Injective q ∧ q k₀ = x := by
  classical
  have hS : Infinite S :=
    have : Infinite (chartAt ℂ x).target :=
      (infinite_of_mem_nhds _ ((chartAt ℂ x).open_target.mem_nhds
        (mem_chart_target ℂ x))).to_subtype
    Infinite.of_injective (fun z : (chartAt ℂ x).target => (chartAt ℂ x).symm z)
      fun a b hab => Subtype.ext ((chartAt ℂ x).symm.injOn a.2 b.2 hab)
  have hI : Infinite ({x}ᶜ : Set S) := (Set.finite_singleton x).infinite_compl.to_subtype
  set e : Fin d ↪ ({x}ᶜ : Set S) := Fin.valEmbedding.trans (Infinite.natEmbedding _)
  refine ⟨update (fun k => (e k : S)) k₀ x, fun i j hij => ?_, update_self _ _ _⟩
  rcases eq_or_ne i k₀ with hi | hi <;> rcases eq_or_ne j k₀ with hj | hj
  · rw [hi, hj]
  · rw [hi, update_self, update_of_ne hj] at hij
    exact absurd hij.symm (e j).2
  · rw [hj, update_self, update_of_ne hi] at hij
    exact absurd hij (e i).2
  · rw [update_of_ne hi, update_of_ne hj] at hij
    exact e.injective (Subtype.ext hij)

/-- **The area of `v` and `j_a v` controls their squares**, uniformly for `a` near the base
parameter. -/
theorem IsTrivialisedFamily.exists_eventually_sum_sq_le
    (hF : IsTrivialisedFamily h Φ g g' U a₀ W) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in 𝓝 a₀, ∀ (p : Fin d → S) (v w : Fin d → ℂ),
      (∀ k, (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h a) (p k) (w k)) =
        Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h a) (p k) (v k))) →
      ∑ k, (g.inner (p k) (v k) (v k) + g.inner (p k) (w k) (w k)) ≤
        C * ∑ k, g.inner (p k) (Complex.I * v k) (w k) := by
  set L : P × (Fin d → S) → ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :=
    fun x => mfderiv (tupleModel d) 𝓘(ℝ, Fin d → ℂ) (tupleMap h Φ x.1) x.2 with hLdef
  set I₀ : P → SymmetricProductSpace S d → ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :=
    fun a x => pullbackPath (Φ a) (complexStructurePath (SymmetricProductSpace (T a) d)) 0 x
    with hI₀
  have hL := fun (p₀ : Fin d → S) (v : Fin d → ℂ) =>
    continuousAt_mfderiv_member hF.isOpen_params hF.contMDiffOn_tupleMap hF.base_mem p₀ v
  -- near a point of the surface, on one factor
  have hloc : ∀ (k₀ : Fin d) (x₀ : S), ∃ C, 0 < C ∧ ∀ᶠ z in 𝓝 (a₀, x₀), ∀ v w : ℂ,
      (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h z.1) z.2 w) =
        Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h z.1) z.2 v) →
      g.inner z.2 v v + g.inner z.2 w w ≤ C * g.inner z.2 (Complex.I * v) w := by
    intro k₀ x₀
    obtain ⟨q, hq, hqx⟩ := exists_injective_tuple_apply_eq k₀ x₀
    have hinj : Injective (L (a₀, q)) := by
      intro v w hvw
      have h1 := congrArg (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (Φ a₀) (tupleMap h Φ a₀ q))
        (show L (a₀, q) v = L (a₀, q) w from hvw)
      erw [mfderiv_apply_tupleMap, mfderiv_apply_tupleMap] at h1
      funext k
      exact ModuliTransport.mfderiv_injective (h a₀) (q k)
        (congrFun ((bijective_mkDeriv ((h a₀).injective.comp hq)).1 h1) k)
    have hpos : ∀ v w : Fin d → ℂ, v ≠ 0 →
        L (a₀, q) w = I₀ a₀ (tupleMap h Φ a₀ q) (L (a₀, q) v) →
        0 < ∑ k, g.inner (q k) (Complex.I * v k) (w k) := by
      intro v w hv hvw
      have hk := eq_I_mul_of_mfderiv_tupleMap hq
        (show L (a₀, q) w = I₀ a₀ (tupleMap h Φ a₀ q) (L (a₀, q) v) from hvw)
      obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact hv (funext hcon)
      refine Finset.sum_pos' (fun k _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
      · rw [hF.inner_I_mul_eq_of_mfderiv hF.base_mem (hk k)]
        exact inner_surface_self_nonneg _ _ _
      · rw [hF.inner_I_mul_eq_of_mfderiv hF.base_mem (hk j)]
        exact (g' a₀).pos _ _ fun h0 => hj (ModuliTransport.mfderiv_injective (h a₀) (q j)
          (h0.trans (map_zero _).symm))
    obtain ⟨C, hC0, hC⟩ := exists_eventually_sum_sq_le_of_rel g (l₀ := a₀) (p₀ := q)
      (b := fun x => tupleMap h Φ x.1 x.2) (A := fun x => (I₀ x.1 (tupleMap h Φ x.1 x.2)).comp
        (L x)) (B := L)
      (fun v => ((hF.continuousOn_pullbackPath).continuousAt
        ((hF.isOpen_params.prod isOpen_univ).mem_nhds ⟨hF.base_mem, mem_univ _⟩)).comp_of_eq
          (continuous_fst.continuousAt.prodMk (hL q v)) rfl)
      (fun v => hL q v)
      hinj hpos
    refine ⟨C, hC0, ?_⟩
    have hupd : ContinuousAt (fun z : P × S => (z.1, update q k₀ z.2)) (a₀, x₀) :=
      (continuous_fst.prodMk (continuous_const.update k₀ continuous_snd)).continuousAt
    have hval : update q k₀ x₀ = q := by rw [← hqx, update_eq_self]
    filter_upwards [hupd.preimage_mem_nhds (by dsimp only; rw [hval]; exact hC)] with z hz v w hvw
    have hrel : ∀ k, (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h z.1) (update q k₀ z.2 k)
          (Pi.single (M := fun _ : Fin d => ℂ) k₀ w k)) =
        Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h z.1) (update q k₀ z.2 k)
          (Pi.single (M := fun _ : Fin d => ℂ) k₀ v k)) := fun k => by
      rcases eq_or_ne k k₀ with rfl | hk
      · rw [update_self, Pi.single_eq_same, Pi.single_eq_same]
        exact hvw
      · rw [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne hk]
        exact (map_zero _).trans ((congrArg (Complex.I * ·) (map_zero _)).trans (mul_zero _)).symm
    have h' := hz (Pi.single (M := fun _ : Fin d => ℂ) k₀ v)
      (Pi.single (M := fun _ : Fin d => ℂ) k₀ w) (mfderiv_tupleMap_eq_pullbackPath hrel 0)
    rw [Finset.sum_eq_single k₀, Finset.sum_eq_single k₀] at h'
    · simp only [Pi.single_eq_same] at h'
      have key : ∀ y : S, y = z.2 →
          g.inner y v v + g.inner y w w ≤ C * g.inner y (Complex.I * v) w →
          g.inner z.2 v v + g.inner z.2 w w ≤ C * g.inner z.2 (Complex.I * v) w := by
        rintro _ rfl hy
        exact hy
      exact key _ (update_self k₀ z.2 q) h'
    all_goals first
      | exact fun hk => absurd (Finset.mem_univ k₀) hk
      | intro k _ hk
        simp only [Pi.single_eq_of_ne hk, mul_zero]
        first
          | exact map_zero (g.inner _ (0 : ℂ))
          | exact (add_eq_zero_iff_of_nonneg (inner_surface_self_nonneg _ _ _)
              (inner_surface_self_nonneg _ _ _)).2 ⟨map_zero (g.inner _ (0 : ℂ)),
                map_zero (g.inner _ (0 : ℂ))⟩
  have hfac : ∀ k₀ : Fin d, ∃ C, 0 < C ∧ ∀ᶠ a in 𝓝 a₀, ∀ x : S, ∀ v w : ℂ,
      (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h a) x w) =
        Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h a) x v) →
      g.inner x v v + g.inner x w w ≤ C * g.inner x (Complex.I * v) w := by
    intro k₀
    choose C hC0 hC using hloc k₀
    choose A hA B hB hAB using fun x => mem_nhds_prod_iff.1 (hC x)
    obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover B fun x _ => hB x
    have hpos : 0 ≤ ∑ x ∈ t, C x := Finset.sum_nonneg fun x _ => (hC0 x).le
    refine ⟨∑ x ∈ t, C x + 1, by linarith, ?_⟩
    filter_upwards [(biInter_finset_mem t).2 fun x _ => hA x,
      hF.isOpen_params.mem_nhds hF.base_mem] with a ha haU x v w hvw
    obtain ⟨x₀, hx₀, hx⟩ := mem_iUnion₂.1 (ht (mem_univ x))
    refine (hAB x₀ (mk_mem_prod (mem_iInter₂.1 ha x₀ hx₀) hx) v w hvw).trans
      (mul_le_mul_of_nonneg_right ((Finset.single_le_sum (fun y _ => (hC0 y).le) hx₀).trans
        (le_add_of_nonneg_right zero_le_one)) ?_)
    rw [hF.inner_I_mul_eq_of_mfderiv haU hvw]
    exact inner_surface_self_nonneg _ _ _
  choose C hC0 hC using hfac
  have hpos : 0 ≤ ∑ k, C k := Finset.sum_nonneg fun k _ => (hC0 k).le
  refine ⟨∑ k, C k + 1, by linarith, ?_⟩
  filter_upwards [eventually_all.2 hC, hF.isOpen_params.mem_nhds hF.base_mem]
    with a ha haU p v w hvw
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => (ha k (p k) (v k) (w k) (hvw k)).trans
    (mul_le_mul_of_nonneg_right ((Finset.single_le_sum (fun j _ => (hC0 j).le)
      (Finset.mem_univ k)).trans (le_add_of_nonneg_right zero_le_one)) ?_)
  rw [hF.inner_I_mul_eq_of_mfderiv haU (hvw k)]
  exact inner_surface_self_nonneg _ _ _

omit [∀ a, TopologicalSpace (T a)] in
/-- **Taming has one constant near a path.**  The paths of almost complex structures near a
nearly symmetric one tame the form of `g` off `V` with one constant. -/
theorem exists_eventually_path_sum_sq_le {V : Set (SymmetricProductSpace S d)} (hV : IsOpen V)
    (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V)
    {J₀ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hJ₀ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ J in 𝓝[{A : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) |
        IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) A}] J₀,
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : Fin d → S, SymmetricProductSpace.mk p ∉ V →
        ∀ v w : Fin d → ℂ,
        mkDeriv p w = J s (SymmetricProductSpace.mk p) (mkDeriv p v) →
        ∑ k, (g.inner (p k) (v k) (v k) + g.inner (p k) (w k) (w k)) ≤
          C * ∑ k, g.inner (p k) (Complex.I * v k) (w k) := by
  set Q := {A : PathSpace.Family (Fin d → ℂ) (SymmetricProductSpace S d) |
    IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) A} with hQ
  set q : Q := ⟨J₀, hJ₀.1⟩
  have hc := PathSpace.continuous_action (Q := Q) fun J hJ => contDiffOn_coefficients hJ.2
  have hK : IsCompact ((univ : Set (Icc (0 : ℝ) 1)) ×ˢ
      ((SymmetricProductSpace.mk : (Fin d → S) → _) ⁻¹' V)ᶜ) :=
    isCompact_univ.prod (hV.preimage SymmetricProductSpace.mk.continuous).isClosed_compl.isCompact
  have hloc : ∀ c ∈ (univ : Set (Icc (0 : ℝ) 1)) ×ˢ
      ((SymmetricProductSpace.mk : (Fin d → S) → _) ⁻¹' V)ᶜ, ∃ C : ℝ, 0 < C ∧
      ∀ᶠ z : Q × (Icc (0 : ℝ) 1 × (Fin d → S)) in 𝓝 (q, c), ∀ v w : Fin d → ℂ,
        mkDeriv z.2.2 w = z.1.1 z.2.1 (SymmetricProductSpace.mk z.2.2) (mkDeriv z.2.2 v) →
        ∑ k, (g.inner (z.2.2 k) (v k) (v k) + g.inner (z.2.2 k) (w k) (w k)) ≤
          C * ∑ k, g.inner (z.2.2 k) (Complex.I * v k) (w k) := fun c hc' => by
    obtain ⟨C, hC, hev⟩ := exists_eventually_sum_sq_le_taming g
      (J := fun l : Q × Icc (0 : ℝ) 1 => l.1.1 l.2) hc (l₀ := (q, c.1))
      (not_not.1 fun hn => hc'.2 (hdiag ⟨c.2, hn, rfl⟩))
      fun v w hv hw => hJ₀.2.2 c.1 c.1.2 c.2 hc'.2 v w hv hw
    have hcont : Continuous fun z : Q × (Icc (0 : ℝ) 1 × (Fin d → S)) =>
        ((z.1, z.2.1), z.2.2) :=
      (continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd
    exact ⟨C, hC, (hcont.continuousAt (x := (q, c))).eventually hev⟩
  choose! C hC0 hC using hloc
  choose! A hA B hB hAB using fun c hc' => mem_nhds_prod_iff.1 (hC c hc')
  obtain ⟨t, htK, ht⟩ := hK.elim_nhds_subcover B fun c hc' => hB c hc'
  have hpos : 0 ≤ ∑ c ∈ t, |C c| := Finset.sum_nonneg fun c _ => abs_nonneg _
  refine ⟨∑ c ∈ t, |C c| + 1, by linarith, ?_⟩
  rw [nhdsWithin_eq_map_subtype_coe (show J₀ ∈ Q from hJ₀.1)]
  refine eventually_map.2 ?_
  filter_upwards [(biInter_finset_mem t).2 fun c hc' => hA c (htK c hc')]
    with J hJ s hs p hp v w hvw
  obtain ⟨c, hct, hcB⟩ := mem_iUnion₂.1 (ht (mk_mem_prod (mem_univ (⟨s, hs⟩ : Icc (0 : ℝ) 1)) hp))
  have hle := hAB c (htK c hct) (mk_mem_prod (mem_iInter₂.1 hJ c hct) hcB) v w hvw
  have hlhs : 0 ≤ ∑ k, (g.inner (p k) (v k) (v k) + g.inner (p k) (w k) (w k)) :=
    Finset.sum_nonneg fun k _ =>
      add_nonneg (inner_surface_self_nonneg g _ _) (inner_surface_self_nonneg g _ _)
  refine hle.trans (mul_le_mul_of_nonneg_right ?_
    (nonneg_of_mul_nonneg_right (hlhs.trans hle) (hC0 c (htK c hct))))
  exact ((le_abs_self _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (C j)) hct)).trans
    (le_add_of_nonneg_right zero_le_one)

end FloerAnalysis
