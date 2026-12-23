import Canon.AlgebraicTopology.ConfigurationSpaceIntegral.Admissible
import Canon.Lemmas.ComplementaryLemmas.ChainBoundary
import Canon.AlgebraicTopology.ConfigurationSpace.FultonMacPherson.Sanity

noncomputable section

universe u

namespace Manifold.AdmissibleSanity

open Set Function
open scoped Manifold ContDiff Classical

/-- Euclidean space. -/
abbrev 𝔼 (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- The model of manifolds with corners. -/
abbrev 𝓠 (n : ℕ) : ModelWithCorners ℝ (𝔼 n) (EuclideanQuadrant n) :=
  modelWithCornersEuclideanQuadrant n

section Section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {Y : Type*} [TopologicalSpace Y] {d n : ℕ}

/-- The antipode of an `S^{d-1}`-bundle is an involution. -/
theorem antipode_antipode (S : AntipodalSphereBundle I X Y d) (x : X) :
    S.antipode (S.antipode x) = x := by
  have hb := S.mem_baseSet_trivAt (S.proj x)
  have hx : x ∈ (S.trivAt (S.proj x)).source := by
    rw [(S.trivAt (S.proj x)).source_eq]; exact hb
  have h1 : S.antipode x ∈ (S.trivAt (S.proj x)).source := by
    rw [(S.trivAt (S.proj x)).source_eq, mem_preimage, S.proj_antipode]; exact hb
  have h2 : S.antipode (S.antipode x) ∈ (S.trivAt (S.proj x)).source := by
    rw [(S.trivAt (S.proj x)).source_eq, mem_preimage, S.proj_antipode, S.proj_antipode]
    exact hb
  refine (S.trivAt (S.proj x)).toOpenPartialHomeomorph.injOn h2 hx (Prod.ext ?_ ?_)
  · exact ((S.trivAt _).coe_fst h2).trans
      ((S.proj_antipode _).trans ((S.proj_antipode _).trans ((S.trivAt _).coe_fst hx).symm))
  · exact (S.trivAt_antipode _ _ h1).trans
      ((congrArg Neg.neg (S.trivAt_antipode _ _ hx)).trans (neg_neg _))

/-- The piece `ν ∘ σ` opposite to the piece `σ`. -/
abbrev opposite (S : AntipodalSphereBundle I X Y d) (σ : OrientedCornerMap.{u} I X n) :
    OrientedCornerMap.{u} I X n :=
  { σ with
    toFun := S.antipode ∘ σ.toFun
    contMDiff_toFun := S.contMDiff_antipode.comp σ.contMDiff_toFun }

/-- The piece opposite to the opposite piece is the piece itself. -/
theorem opposite_opposite (S : AntipodalSphereBundle I X Y d) (σ : OrientedCornerMap.{u} I X n) :
    opposite S (opposite S σ) = σ := by
  have hνν : S.antipode ∘ S.antipode = id := funext (antipode_antipode S)
  cases σ
  simp only [opposite, ← Function.comp_assoc, hνν, Function.id_comp]

/-- The antipode has no fixed point. -/
theorem antipode_ne (S : AntipodalSphereBundle I X Y d) (x : X) : S.antipode x ≠ x := by
  intro h
  have hx : x ∈ (S.trivAt (S.proj x)).source := by
    rw [(S.trivAt (S.proj x)).source_eq]; exact S.mem_baseSet_trivAt _
  have h1 := S.trivAt_antipode (S.proj x) x hx
  rw [h] at h1
  have h2 : (S.trivAt (S.proj x) x).2.1 = -(S.trivAt (S.proj x) x).2.1 := congrArg Subtype.val h1
  have h3 := mem_sphere_zero_iff_norm.1 (S.trivAt (S.proj x) x).2.2
  have h4 : (2 : ℝ) • (S.trivAt (S.proj x) x).2.1 = 0 := by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.2 h2
  rw [(smul_eq_zero.1 h4).resolve_left two_ne_zero, norm_zero] at h3
  exact zero_ne_one h3

/-- A piece that is not empty differs from the opposite one. -/
theorem opposite_ne (S : AntipodalSphereBundle I X Y d) (σ : OrientedCornerMap.{u} I X n)
    (p : σ.carrier) : opposite S σ ≠ σ := fun h ↦
  antipode_ne S (σ.toFun p)
    (congrFun (eq_of_heq (congr_arg_heq OrientedCornerMap.toFun h) : S.antipode ∘ σ.toFun = _) p)

/-- A chain is an admissible section exactly when opposite pieces have equal coefficients. -/
theorem isAdmissibleSection_iff (S : AntipodalSphereBundle I X Y d)
    (c : GeometricChain.{u} I X n) :
    c.IsAdmissibleSection S ↔ ∀ σ, c (opposite S σ) = c σ := by
  have hinj : Injective (opposite (n := n) S) :=
    Involutive.injective (f := opposite (n := n) S) (opposite_opposite S)
  have h (σ) : Finsupp.mapDomain (opposite S) c σ = c (opposite S σ) := by
    conv_lhs => rw [← opposite_opposite S σ]
    exact Finsupp.mapDomain_apply hinj c _
  exact ⟨fun hc σ ↦ (h σ).symm.trans (DFunLike.congr_fun hc σ),
    fun hc ↦ Finsupp.ext fun σ ↦ (h σ).trans (hc σ)⟩

/-- A piece and the opposite one are together an admissible section. -/
theorem isAdmissibleSection_add_opposite (S : AntipodalSphereBundle I X Y d)
    (σ : OrientedCornerMap.{u} I X n) :
    GeometricChain.IsAdmissibleSection S (.single σ 1 + .single (opposite S σ) 1) := by
  show Finsupp.mapDomain (opposite S) _ = _
  rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single, opposite_opposite]
  exact add_comm _ _

/-- A piece that is not empty is not an admissible section by itself: a section of the bundle is
none. -/
theorem not_isAdmissibleSection_single (S : AntipodalSphereBundle I X Y d)
    (σ : OrientedCornerMap.{u} I X n) (p : σ.carrier) :
    ¬ GeometricChain.IsAdmissibleSection S (.single σ 1) := by
  intro h
  have := (isAdmissibleSection_iff S _).1 h σ
  rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (opposite_ne S σ p)] at this
  exact zero_ne_one this

end Section

section Product

variable {HY Y : Type*} [TopologicalSpace HY] [TopologicalSpace Y] [ChartedSpace HY Y]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (J : ModelWithCorners ℝ E HY) (m : ℕ)

/-- The dimension of `ℝ^{m+1}`, for the manifold structure of `S^m`. -/
local instance finrankFact : Fact (Module.finrank ℝ (𝔼 (m + 1)) = m + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

variable (Y) in
/-- The trivial sphere bundle `Y × S^m → Y` with the antipode `(y, v) ↦ (y, -v)`. -/
def productSphereBundle :
    AntipodalSphereBundle (J.prod (𝓡 m)) (Y × Metric.sphere (0 : 𝔼 (m + 1)) 1) Y (m + 1) where
  proj := Prod.fst
  antipode x := (x.1, -x.2)
  contMDiff_antipode := contMDiff_fst.prodMk (contMDiff_neg_sphere.comp contMDiff_snd)
  proj_antipode _ := rfl
  trivAt _ :=
    { (Homeomorph.refl (Y × Metric.sphere (0 : 𝔼 (m + 1)) 1)).toOpenPartialHomeomorph with
      baseSet := univ
      open_baseSet := isOpen_univ
      source_eq := preimage_univ.symm
      target_eq := univ_prod_univ.symm
      proj_toFun := fun _ _ ↦ rfl }
  mem_baseSet_trivAt _ := mem_univ _
  trivAt_antipode _ _ _ := rfl

end Product

section Interval

attribute [local instance] Bordism.Corners.iccCharted Bordism.Corners.isManifold_Icc
  AdmissibleSanity.finrankFact

open ComplementaryLemmas ChainBoundary

variable {m : ℕ} (e : Metric.sphere (0 : 𝔼 (m + 1)) 1)

/-- The constant section `e` of the trivial sphere bundle over the interval `[0, 1]`. -/
abbrev constSection : OrientedCornerMap ((𝓠 1).prod (𝓡 m))
    (Icc (0 : ℝ) 1 × Metric.sphere (0 : 𝔼 (m + 1)) 1) 1 :=
  arc (fun t ↦ (t, e)) (contMDiff_id.prodMk contMDiff_const)

/-- Over the interval `[0, 1]`, the constant sections `e` and `-e` of the trivial sphere bundle are
together an admissible section; `e` alone is none. -/
theorem isAdmissibleSection_interval :
    GeometricChain.IsAdmissibleSection (productSphereBundle (Icc (0 : ℝ) 1) (𝓠 1) m)
        (.single (constSection e) 1 + .single (constSection (-e)) 1) ∧
      ¬ GeometricChain.IsAdmissibleSection (productSphereBundle (Icc (0 : ℝ) 1) (𝓠 1) m)
        (.single (constSection e) 1) :=
  ⟨isAdmissibleSection_add_opposite _ (constSection e),
    not_isAdmissibleSection_single _ _ (0 : Icc (0 : ℝ) 1)⟩

end Interval

section Gauss

open SphereConfigurationSpace SphereConfigurationSpace.FultonMacPherson EuclideanSpace Filter
open scoped Topology

/-- The configuration of the points `0` and `(m + 1) a` of `ℝ^{d+1}`. -/
def farPair {d : ℕ} (a : Metric.sphere (0 : 𝔼 (d + 1)) 1) (m : ℕ) :
    SphereConfigurationSpace (d + 1) 2 :=
  ⟨fun i ↦ ⟨stereoEquatorSymm (d + 1) (if i = 0 then 0 else ((m : ℝ) + 1) • (a : 𝔼 (d + 1))),
    DiskTwist.stereoEquatorSymm_ne_northPole _⟩, fun i j h ↦ by
    have h1 := congrArg (fun x ↦ stereoEquator (d + 1) (Subtype.val x)) (congrArg Subtype.val h)
    simp only [DiskTwist.stereoEquator_stereoEquatorSymm] at h1
    have ha : ((m : ℝ) + 1) • (a : 𝔼 (d + 1)) ≠ 0 :=
      smul_ne_zero (by positivity) (ne_zero_of_mem_unit_sphere a)
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd h1.symm ha
    · exact absurd h1 ha
    · rfl⟩

/-- For every direction `a` there is a point of `C̄_2(S^{d+1}, ∞)` with `x_1 ≠ ∞`, `x_2 = ∞` and
Gauss direction `a`. -/
theorem exists_gaussMap_eq {d : ℕ} (a : Metric.sphere (0 : 𝔼 (d + 1)) 1) :
    ∃ (p : FultonMacPherson (d + 1) 2) (h : p ∈ boundary), gaussMap ⟨p, h⟩ = a ∧
      p.1.1 (some 0) ≠ p.1.1 (some 1) := by
  have := compactSpace_fultonMacPherson (d := d + 1) (n := 2)
  let q (m : ℕ) : FultonMacPherson (d + 1) 2 := ofConf (farPair a m)
  obtain ⟨p, hp⟩ := exists_clusterPt_of_compactSpace (map q atTop)
  have : NeBot (𝓝 p ⊓ map q atTop) := hp
  have hlim {α : Type} [TopologicalSpace α] [T2Space α] {g : FultonMacPherson (d + 1) 2 → α} {x : α}
      (hg : Tendsto g (𝓝 p ⊓ map q atTop) (𝓝 (g p)))
      (hx : Tendsto (g ∘ q) atTop (𝓝 x)) : g p = x :=
    tendsto_nhds_unique hg (Tendsto.mono_left (tendsto_map'_iff.2 hx) inf_le_right)
  have hlast (i : Fin 2) : Continuous fun q : FultonMacPherson (d + 1) 2 ↦
      (q.1.1 (some i) : 𝔼 (d + 1 + 1)) (Fin.last (d + 1)) := by fun_prop
  have h0 : (p.1.1 (some 0) : 𝔼 (d + 1 + 1)) (Fin.last (d + 1)) = -1 := by
    refine hlim ((hlast 0).continuousAt.mono_left inf_le_left) (tendsto_const_nhds.congr fun m ↦ ?_)
    refine Eq.trans ?_ (DiskTwist.stereoEquatorSymm_last (0 : 𝔼 (d + 1))).symm
    norm_num
  have h1 : (p.1.1 (some 1) : 𝔼 (d + 1 + 1)) (Fin.last (d + 1)) = 1 := by
    refine hlim ((hlast 1).continuousAt.mono_left inf_le_left) ?_
    have hT : Tendsto (fun m : ℕ ↦ 1 - 2 / (((m : ℝ) + 1) ^ 2 + 1)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (Tendsto.const_div_atTop (tendsto_atTop_mono (fun m ↦ by nlinarith)
        tendsto_natCast_atTop_atTop) 2)
    rw [sub_zero] at hT
    refine hT.congr fun m ↦ ?_
    refine Eq.trans ?_ (DiskTwist.stereoEquatorSymm_last (((m : ℝ) + 1) • (a : 𝔼 (d + 1)))).symm
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, sq_abs]
    field_simp
    ring
  have h1' : p.1.1 (some 1) = northPole (d + 1) := by
    by_contra h
    have := GaussDictionary.one_sub_last_pos _ h
    linarith
  have hb : p ∈ boundary := fun hinj ↦ by
    have := hinj (h1'.trans (position_none p).symm)
    simp at this
  obtain ⟨w, hw⟩ := exists_tendsto_gauss ⟨p, hb⟩
  refine ⟨p, hb, (gaussMap_eq_of_tendsto _ w hw).trans ?_, fun h ↦ ?_⟩
  · have hq (m : ℕ) : gauss (q m) = a := by
      have hv : stereoEquator (d + 1) ((q m).1.1 (some 1)) -
          stereoEquator (d + 1) ((q m).1.1 (some 0)) = ((m : ℝ) + 1) • (a : 𝔼 (d + 1)) :=
        (congrArg₂ (· - ·) (DiskTwist.stereoEquator_stereoEquatorSymm _)
          (DiskTwist.stereoEquator_stereoEquatorSymm _)).trans (sub_zero _)
      have hm : (0 : ℝ) < m + 1 := by positivity
      unfold gauss
      simp only [hv]
      rw [dif_neg (smul_ne_zero hm.ne' (ne_zero_of_mem_unit_sphere a))]
      refine Subtype.ext ?_
      show ‖((m : ℝ) + 1) • (a : 𝔼 (d + 1))‖⁻¹ • ((m : ℝ) + 1) • (a : 𝔼 (d + 1)) = a
      rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hm.le, smul_smul,
        inv_mul_cancel₀ hm.ne', one_smul]
    refine tendsto_nhds_unique (hw.mono_left ?_)
      (Tendsto.mono_left (tendsto_map'_iff.2 (tendsto_const_nhds.congr fun m ↦ (hq m).symm))
        (inf_le_right : 𝓝 p ⊓ map q atTop ≤ _))
    exact inf_le_inf_left _ (Filter.le_principal_iff.2 (Filter.mem_map.2 (Filter.univ_mem' fun m ↦
      not_not.2 (withInfty_injective _))))
  · rw [h, h1] at h0
    norm_num at h0

end Gauss

section Propagator

open ComplementaryLemmas SphereConfigurationSpace SphereConfigurationSpace.FultonMacPherson

variable {k d n : ℕ} {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanQuadrant k) B]
  [IsManifold (𝓠 k) ∞ B] {oB : Manifold.Orientation (𝓠 k) B}
  {T : TwoPointBlowUp (d + 1) (𝓠 (2 * (d + 1))) (𝓠 (2 * (d + 1))) (𝓠 (d + 1))}
  {Z : DiskBundle (𝓠 k) B (d + 1)} {F : Z.FultonMacPhersonBundleCore 2} {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ (𝔼 (n + 1 + d)) H} [ChartedSpace H F.TotalSpace]
  [IsManifold I ∞ F.TotalSpace] {oE : Manifold.Orientation I F.TotalSpace}
  {hswap : ContMDiff I I ∞ (F.restrict F (Equiv.swap (0 : Fin 2) 1).toEmbedding)}
  {θ : GeometricChain.{u} I F.TotalSpace (n + 1)}

/-- An admissible propagator has a boundary in `∂EC̄_2(π)`, the union of the fibrewise boundary and
the part over the boundary of the base (condition (1) of the source). -/
theorem exists_isChainBoundary_of_isAdmissiblePropagator
    (hθ : F.IsAdmissiblePropagator oB T oE hswap θ) : ∃ b, IsChainBoundary b θ ∧
      ∀ σ ∈ b.support, range σ.toFun ⊆ F.fiberwiseBoundaryFM ∪ {x | x.proj ∈ (𝓠 k).boundary B} := by
  obtain ⟨-, a, θf, θΔ, θB, hbd, ⟨hf, -⟩, hΔ, -, hB, -⟩ := hθ
  refine ⟨_, hbd, fun σ hσ ↦ ?_⟩
  rcases Finset.mem_union.1 (Finsupp.support_add hσ) with h | h
  · rcases Finset.mem_union.1 (Finsupp.support_add h) with h | h
    · intro x hx
      have hx' : x ∈ ⋃ τ ∈ θf.support, range τ.toFun := mem_iUnion₂.2 ⟨σ, h, hx⟩
      rw [hf] at hx'
      exact Or.inl hx'.2.1
    · exact fun x hx ↦ Or.inl (face_subset_boundary _ (by decide) (hΔ σ h hx))
  · exact fun x hx ↦ Or.inr (hB σ h hx)

/-- Over the interior of the base and away from the diagonal, the boundary of an admissible
propagator has a piece with coefficient `1`. -/
theorem exists_apply_eq_one (hθ : F.IsAdmissiblePropagator oB T oE hswap θ) {b : B}
    (hb : b ∉ (𝓠 k).boundary B) : ∃ β, IsChainBoundary β θ ∧ ∃ σ, β σ = 1 := by
  obtain ⟨-, a, θf, θΔ, θB, hbd, ⟨hf, hf1, -⟩, hΔ, -, hB, -⟩ := hθ
  obtain ⟨p, hp, hpa, hne⟩ := exists_gaussMap_eq a
  let x : F.TotalSpace := ⟨b, p⟩
  have hx : x ∈ ⋃ σ ∈ θf.support, range σ.toFun := by
    rw [hf]
    exact ⟨fun h ↦ hne h.1, hp, Or.inl hpa⟩
  obtain ⟨σ, hσ, q, hq⟩ := mem_iUnion₂.1 hx
  refine ⟨_, hbd, σ, ?_⟩
  have h1 : θΔ σ = 0 := Finsupp.notMem_support_iff.1 fun h ↦ hne <|
    GaussDictionary.face_position _ p (by
      have := hΔ σ h ⟨q, hq⟩
      exact this) (by decide) (by decide)
  have h2 : θB σ = 0 := Finsupp.notMem_support_iff.1 fun h ↦ hb (hB σ h ⟨q, hq⟩)
  rw [Finsupp.add_apply, Finsupp.add_apply, h1, h2, (hf1 σ hσ).1, add_zero, add_zero]

/-- The chain zero is not an admissible propagator, unless the base has no interior point. -/
theorem not_isAdmissiblePropagator_zero {b : B} (hb : b ∉ (𝓠 k).boundary B) :
    ¬ F.IsAdmissiblePropagator oB T oE hswap (0 : GeometricChain.{u} I F.TotalSpace (n + 1)) := by
  intro h
  obtain ⟨β, hβ, σ, hσ⟩ := exists_apply_eq_one h hb
  rw [(ChainBoundary.isChainBoundary_zero_iff β).1 hβ] at hσ
  exact zero_ne_one hσ

/-- A chain with even coefficients is not an admissible propagator: the points of `φ₀⁻¹{a, -a}`
count once. -/
theorem not_isAdmissiblePropagator_of_even {b : B} (hb : b ∉ (𝓠 k).boundary B)
    (hθ : ∀ σ, ∃ m : ℤ, θ σ = 2 * m) : ¬ F.IsAdmissiblePropagator oB T oE hswap θ := by
  intro h
  obtain ⟨β, hβ, σ, hσ⟩ := exists_apply_eq_one h hb
  obtain ⟨φ, hφ, rfl⟩ := hβ
  choose m hm using hθ
  have key : ∀ τ ∈ θ.support, ∃ l : ℤ, φ τ σ = l := fun τ hτ ↦ by
    obtain ⟨_, τ', s, _, hb, _⟩ := hφ τ hτ
    refine ⟨∑ j, if τ' j = σ then (s j : ℤ) else 0, ?_⟩
    rw [hb, Finsupp.finsetSum_apply]
    push_cast
    exact Finset.sum_congr rfl fun j _ ↦ Finsupp.single_apply
  choose! l hl using key
  have h1 : Finsupp.linearCombination ℚ φ θ σ = ((2 * ∑ τ ∈ θ.support, m τ * l τ : ℤ) : ℚ) := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun τ hτ ↦ ?_
    rw [Pi.smul_apply, hl τ hτ, hm τ, smul_eq_mul]
    ring
  rw [h1] at hσ
  have h2 : 2 * ∑ τ ∈ θ.support, m τ * l τ = 1 := by exact_mod_cast hσ
  omega

/-- The part of the boundary that lies in the fibrewise boundary away from the diagonal is itself
invariant under the exchange of the two points. -/
theorem exists_isInvariant_of_isAdmissiblePropagator
    (hθ : F.IsAdmissiblePropagator oB T oE hswap θ) :
    ∃ (a : _) (θf : GeometricChain.{u} I F.TotalSpace n),
      IsGaussChain F oE a θf ∧ θf.IsInvariant _ hswap := by
  obtain ⟨-, a, θf, θΔ, θB, -, hf, -, hΔ, -, h3, -⟩ := hθ
  refine ⟨a, θf, hf, ?_⟩
  unfold GeometricChain.IsInvariant at *
  rw [Finsupp.mapDomain_add, hΔ] at h3
  exact add_right_cancel h3

/-- Over the empty base, the chain zero is an admissible propagator. -/
theorem isAdmissiblePropagator_zero_of_isEmpty [IsEmpty B] :
    F.IsAdmissiblePropagator oB T oE hswap (0 : GeometricChain.{u} I F.TotalSpace (n + 1)) := by
  have h0 : GeometricChain.IsInvariant _ hswap (0 : GeometricChain.{u} I F.TotalSpace n) :=
    Finsupp.mapDomain_zero
  have hE : IsEmpty F.TotalSpace := ⟨fun x ↦ isEmptyElim x.proj⟩
  have hs {P : OrientedCornerMap.{u} I F.TotalSpace n → Prop} :
      ∀ σ ∈ (0 : GeometricChain.{u} I F.TotalSpace n).support, P σ := fun σ hσ ↦ absurd hσ (by simp)
  refine ⟨fun i ↦ ⟨fun x ↦ isEmptyElim x, fun y ↦ isEmptyElim y.1, fun x ↦ isEmptyElim x⟩,
    EuclideanSpace.northPole d, 0, 0, 0, ?_, ⟨Subsingleton.elim _ _, hs, ?_⟩, hs, h0, hs, ?_,
    fun σ hσ ↦ absurd hσ (by simp), fun σ hσ ↦ ?_⟩
  · simp only [add_zero]
    exact (ChainBoundary.isChainBoundary_zero_iff 0).2 rfl
  · exact ⟨fun x ↦ isEmptyElim x, fun x ↦ isEmptyElim x, hs⟩
  · rwa [add_zero]
  · rw [add_zero] at hσ
    exact absurd hσ (by simp)

end Propagator

section SmoothBundle

open ComplementaryLemmas SphereConfigurationSpace SphereConfigurationSpace.FultonMacPherson

attribute [local instance] Manifold.RealBlowUp.topologicalSpace Manifold.RealBlowUp.chartedSpace

variable {k d : ℕ} {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanQuadrant k) B]
  [IsManifold (𝓠 k) ∞ B] {oB : Manifold.Orientation (𝓠 k) B}
  {T : TwoPointBlowUp (d + 1) (𝓠 (2 * (d + 1))) (𝓠 (2 * (d + 1))) (𝓠 (d + 1))}
  {Z : DiskBundle (𝓠 k) B (d + 1)} {F : Z.FultonMacPhersonBundleCore 2}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H F.TotalSpace] [IsManifold I ∞ F.TotalSpace]
  {oE : Manifold.Orientation I F.TotalSpace}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [ChartedSpace H' F.TotalSpace] [IsManifold I' ∞ F.TotalSpace]
  {oE' : Manifold.Orientation I' F.TotalSpace}

/-- The bundle has only one smooth structure, up to the choice of the model. -/
theorem contMDiff_id_of_isSmoothBundle (h : IsSmoothBundle F oB T oE)
    (h' : IsSmoothBundle F oB T oE') : ContMDiff I I' ∞ (id : F.TotalSpace → F.TotalSpace) := by
  intro x
  let i := F.indexAt x.proj
  let e := F.toFiberBundleCore.localTriv i
  have hx : x ∈ e.source := e.mem_source.2 (F.mem_baseSet_at x.proj)
  have h1 := ((h' i).2.1.comp (h i).1 fun y hy ↦ ⟨?_, trivial⟩)
  · refine (h1.congr fun y hy ↦ ?_).contMDiffAt (e.open_source.mem_nhds hx)
    show y = e.toOpenPartialHomeomorph.symm ((e y).1, T.homeomorph (T.homeomorph.symm (e y).2))
    rw [Homeomorph.apply_symm_apply]
    exact (e.toOpenPartialHomeomorph.left_inv hy).symm
  · exact (congrArg (· ∈ e.baseSet) (e.coe_fst hy)).mpr (e.mem_source.1 hy)

/-- The bundle has only one orientation, for a given orientation of the base. -/
theorem toFun_eq_of_isSmoothBundle {o : Manifold.Orientation I F.TotalSpace}
    (h : IsSmoothBundle F oB T oE) (h' : IsSmoothBundle F oB T o) {x : F.TotalSpace}
    (hx : x ∉ F.fiberwiseBoundaryFM) : oE.toFun x = o.toFun x := by
  let i := F.indexAt x.proj
  let e := F.toFiberBundleCore.localTriv i
  have hi : x ∈ e.source := e.mem_source.2 (F.mem_baseSet_at x.proj)
  obtain ⟨A, hA, h1⟩ := (h i).2.2 x hi hx
  obtain ⟨A', hA', h2⟩ := (h' i).2.2 x hi hx
  obtain rfl : A = A' := LinearEquiv.ext fun v ↦ (hA v).trans (hA' v).symm
  exact (_root_.Orientation.map _ A).injective (Equiv.injective _ (h1.trans h2.symm))

/-- The reversed orientation is not the one of the bundle. -/
theorem not_isSmoothBundle_neg (h : IsSmoothBundle F oB T oE) {x : F.TotalSpace}
    (hx : x ∉ F.fiberwiseBoundaryFM) : ¬ IsSmoothBundle F oB T (-oE) := fun h' ↦
  Module.Ray.ne_neg_self _ (toFun_eq_of_isSmoothBundle h h' hx)

end SmoothBundle

section Transverse

attribute [local instance] Bordism.Corners.iccCharted Bordism.Corners.isManifold_Icc

open ComplementaryLemmas ChainBoundary

/-- The interval, as a chain of itself, is transverse to its end points. -/
theorem isTransverseOverBoundary_interval :
    IsTransverseOverBoundary (k := 1) (B := Icc (0 : ℝ) 1) id
      (.single (arc (I := modelWithCornersEuclideanQuadrant 1) id contMDiff_id) 1) := by
  intro σ hσ p _
  obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hσ)
  refine eq_top_iff.2 fun v _ ↦ Submodule.mem_sup_left ⟨v, ?_⟩
  exact DFunLike.congr_fun (mfderiv_id (I := 𝓠 1) (M := Icc (0 : ℝ) 1) (x := p)) v

/-- A chain that stays over an end point of the interval is not transverse to the end points. -/
theorem not_isTransverseOverBoundary_const :
    ¬ IsTransverseOverBoundary (k := 1) (B := Icc (0 : ℝ) 1) id
      (.single (arc (I := 𝓠 1) (fun _ ↦ (0 : Icc (0 : ℝ) 1)) contMDiff_const) 1) := by
  intro h
  have h1 := h _ (Finsupp.mem_support_iff.2 (by rw [Finsupp.single_eq_same]; exact one_ne_zero))
    (0 : Icc (0 : ℝ) 1) (by
      show (0 : Icc (0 : ℝ) 1) ∈ _
      rw [Bordism.Corners.boundary_Icc_zero_one]; exact Or.inl rfl)
  have hv : (EuclideanSpace.single 0 1 : 𝔼 1) ∈ (⊤ : Submodule ℝ (𝔼 1)) := trivial
  rw [← h1] at hv
  obtain ⟨u, ⟨w, hw⟩, v, hv, huv⟩ := Submodule.mem_sup.1 hv
  have hu : u = 0 := hw.symm.trans (DFunLike.congr_fun (mfderiv_const (I := 𝓠 1) (I' := 𝓠 1)
    (M := Icc (0 : ℝ) 1) (M' := Icc (0 : ℝ) 1) (x := 0) (c := 0)) w)
  have hv0 : v 0 = 0 := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hv 0)
    (congrArg (· 0) Bordism.Corners.chartAt_Icc_zero)
  have := congrArg (fun v : 𝔼 1 ↦ v 0) huv
  simp [hu, hv0] at this

end Transverse

/-- The one-point manifold with corners `EuclideanQuadrant 0`. -/
abbrev Pt : Type := EuclideanQuadrant 0

/-- `Pt` has exactly one point. -/
local instance uniquePt : Unique Pt where
  default := 0
  uniq _ := EuclideanQuadrant.ext _ _ (PiLp.ext fun i ↦ i.elim0)

/-- `Pt` is Hausdorff. -/
local instance t2SpacePt : T2Space Pt :=
  inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 0) // ∀ i, 0 ≤ x i})

/-- `Pt` is compact. -/
local instance compactSpacePt : CompactSpace Pt := ⟨Set.subsingleton_of_subsingleton.isCompact⟩

/-- The point generator: the point `x : X` with the orientation `o` of `ℝ⁰`. -/
noncomputable abbrev ptGen {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type}
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {X : Type} [TopologicalSpace X]
    [ChartedSpace H X] (x : X) (o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 0)) (Fin 0)) :=
  ({ carrier := Pt
     orientation := fun _ ↦ o
     orientation_coordChange := fun _ ↦ Filter.Eventually.of_forall fun _ e _ ↦
       Orientation.map_of_isEmpty (Fin 0) o e
     toFun := fun _ ↦ x
     contMDiff_toFun := contMDiff_const } : OrientedCornerMap I X 0)

/-- Every representative of the positive orientation over an empty index set is positive
on every family. -/
theorem someVector_pos {ι M : Type} [IsEmpty ι] [AddCommGroup M] [Module ℝ M] (v : ι → M) :
    0 < Module.Ray.someVector (positiveOrientation : _root_.Orientation ℝ M ι) v := by
  have hne := Module.Ray.someVector_ne_zero (positiveOrientation : _root_.Orientation ℝ M ι)
  have hc : (AlternatingMap.constLinearEquivOfIsEmpty (1 : ℝ) : M [⋀^ι]→ₗ[ℝ] ℝ) ≠ 0 :=
    AlternatingMap.constLinearEquivOfIsEmpty.injective.ne (by norm_num)
  have hs : SameRay ℝ (Module.Ray.someVector (positiveOrientation : _root_.Orientation ℝ M ι))
      (AlternatingMap.constLinearEquivOfIsEmpty (1 : ℝ) : M [⋀^ι]→ₗ[ℝ] ℝ) :=
    (ray_eq_iff hne hc).1 (Module.Ray.someVector_ray _)
  obtain ⟨r, hr, he⟩ := hs.exists_pos_left hne hc
  have h1 : r * Module.Ray.someVector (positiveOrientation : _root_.Orientation ℝ M ι) v = 1 := by
    have h2 := congrArg (fun f : M [⋀^ι]→ₗ[ℝ] ℝ ↦ f v) he
    exact h2
  exact pos_of_mul_pos_right (by rw [h1]; exact one_pos) hr.le

/-- `ℝ⁰`. -/
abbrev X0 : Type := EuclideanSpace ℝ (Fin 0)

/-- `Fin (1 * 0)` is empty. -/
local instance isEmptyFinMul : IsEmpty (Fin (1 * 0)) := inferInstanceAs (IsEmpty (Fin 0))

/-- `Fin (0 + 0)` is empty. -/
local instance isEmptyFinAdd : IsEmpty (Fin (0 + 0)) := inferInstanceAs (IsEmpty (Fin 0))

/-- The swap of the two points of `C̄_2(S^d, ∞)` is an involution. -/
theorem restrict_swap_restrict_swap {d : ℕ} (p : SphereConfigurationSpace.FultonMacPherson d 2) :
    SphereConfigurationSpace.FultonMacPherson.restrict (Equiv.swap (0 : Fin 2) 1).toEmbedding
      (SphereConfigurationSpace.FultonMacPherson.restrict (Equiv.swap (0 : Fin 2) 1).toEmbedding
        p) = p := by
  have h : ∀ o : Option (Fin 2),
      (o.map (Equiv.swap (0 : Fin 2) 1)).map (Equiv.swap (0 : Fin 2) 1) = o := by
    intro o; cases o <;> simp
  apply Subtype.ext
  obtain ⟨⟨x, v, r⟩, hp⟩ := p
  simp only [SphereConfigurationSpace.FultonMacPherson.restrict, Equiv.coe_toEmbedding, h]

section Restrict

variable {k : ℕ} {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanQuadrant k) B]

/-- The fibrewise reindexing `EC̄_n(π) → EC̄_m(π)` along `τ` covers the identity of `B` and reads
the position of the point `τ i` as the position of the point `i`. -/
theorem restrict_proj_position {d m n : ℕ}
    {Z : DiskBundle (modelWithCornersEuclideanQuadrant k) B d} (F : Z.FultonMacPhersonBundleCore n)
    (F' : Z.FultonMacPhersonBundleCore m) (τ : Fin m ↪ Fin n) (x : F.TotalSpace) :
    (F.restrict F' τ x).proj = x.proj ∧ ∀ i,
      (show SphereConfigurationSpace.FultonMacPherson d m from (F.restrict F' τ x).2).1.1 (some i) =
        (show SphereConfigurationSpace.FultonMacPherson d n from x.2).1.1 (some (τ i)) :=
  ⟨rfl, fun _ ↦ rfl⟩

/-- The fibrewise swap of `EC̄_2(π)` is an involution. -/
theorem restrict_swap_involutive {d : ℕ}
    {Z : DiskBundle (modelWithCornersEuclideanQuadrant k) B d}
    (F : Z.FultonMacPhersonBundleCore 2) :
    Involutive (F.restrict F (Equiv.swap (0 : Fin 2) 1).toEmbedding) := by
  rintro ⟨b, p⟩
  exact congrArg (Bundle.TotalSpace.mk b) (restrict_swap_restrict_swap p)

end Restrict

/-- A negatively oriented point meeting the pullback of a point of `ℝ⁰` counts `-1`: the
orientation sign `ε(σ)` of the generator enters the intersection number. -/
theorem pullbackIntersectionNumber_neg_point :
    OrientedCornerMap.pullbackIntersectionNumber (q := 1) (r := 0) 𝓘(ℝ, X0)
      (fun _ ↦ positiveOrientation)
      (fun _ : X0 ↦ (positiveOrientation : _root_.Orientation ℝ X0 (Fin (0 + 0))))
      (fun _ ↦ id)
      (fun _ ↦ ptGen 𝓘(ℝ, X0) (0 : X0) (-(EuclideanSpace.basisFun (Fin 0) ℝ).toBasis.orientation))
      = -1 := by
  have hu : ∀ cp : X0 × (Fin 1 → Pt), cp = ((0 : X0), fun _ ↦ default) := fun cp ↦
    Prod.ext (PiLp.ext fun i ↦ i.elim0) (funext fun _ ↦ Subsingleton.elim _ _)
  have h1 : (-(EuclideanSpace.basisFun (Fin 0) ℝ).toBasis.orientation :
      _root_.Orientation ℝ X0 (Fin 0)) ≠ (EuclideanSpace.basisFun (Fin 0) ℝ).toBasis.orientation :=
    (Module.Ray.ne_neg_self _).symm
  unfold OrientedCornerMap.pullbackIntersectionNumber
  rw [finsum_eq_single _ ((0 : X0), fun _ ↦ (default : Pt)) fun cp h ↦ absurd (hu cp) h,
    finsum_eq_if]
  simp only [ptGen, id, forall_const, ↓reduceIte, Fin.prod_univ_one, if_neg h1,
    Fintype.sum_subsingleton _ (1 : Equiv.Perm (Fin (1 * 0))), Equiv.Perm.sign_one,
    Units.val_one, Int.cast_one, one_mul, sign_pos, someVector_pos, SignType.coe_one]
  norm_num

section Integral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {X : Type*} [TopologicalSpace X] {q r m : ℕ} {HX : Type*} [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin ((q + 1) * r))) HX} [ChartedSpace HX X]
  {IY : ModelWithCorners ℝ E H} {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y]

/-- The pullback intersection vanishes when one of the chains is zero (multilinearity). -/
theorem pullbackIntersection_of_eq_zero
    {oX : X → _root_.Orientation ℝ (EuclideanSpace ℝ (Fin ((q + 1) * r))) (Fin ((q + 1) * r))}
    {oY : Y → _root_.Orientation ℝ E (Fin (m + r))} {φ : Fin (q + 1) → X → Y}
    {θ : Fin (q + 1) → GeometricChain.{u} IY Y m} (h : θ 0 = 0) :
    GeometricChain.pullbackIntersection IX oX oY φ θ = 0 := by
  unfold GeometricChain.pullbackIntersection
  rw [Fintype.piFinset_eq_empty.2 ⟨0, by rw [h, Finsupp.support_zero]⟩, Finset.sum_empty]

end Integral

section SelfLoop

variable {k m : ℕ} {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanQuadrant k) B]
  {Z : DiskBundle (modelWithCornersEuclideanQuadrant k) B 4}
  {F : Z.FultonMacPhersonBundleCore (2 * k)} {F₂ : Z.FultonMacPhersonBundleCore 2}
  {HX : Type*} [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (3 * k * 3))) HX} [ChartedSpace HX F.TotalSpace]
  {EY HY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {IY : ModelWithCorners ℝ EY HY} [ChartedSpace HY F₂.TotalSpace]
  {oX : F.TotalSpace → _root_.Orientation ℝ (EuclideanSpace ℝ (Fin (3 * k * 3))) (Fin (3 * k * 3))}
  {oY : F₂.TotalSpace → _root_.Orientation ℝ EY (Fin (m + 3))}
  {θ : Fin (3 * k) → GeometricChain.{u} IY F₂.TotalSpace m}

/-- A graph with a self-loop has `I^adm(Γ) = 0` (the convention of the module). -/
theorem admissibleIntegral_of_selfLoop {Γ : LabelledTrivalentGraph k} (e : Fin (3 * k))
    (he : (Γ.1.ends e).out.1 = (Γ.1.ends e).out.2) :
    F.admissibleIntegral F₂ IX oX oY θ Γ = 0 := by
  rw [DiskBundle.FultonMacPhersonBundleCore.admissibleIntegral, dif_neg fun h ↦ h e he]

/-- On a graph without self-loops `I^adm(Γ)` vanishes when one propagator `θ e` is zero
(multilinearity through the edge maps). -/
theorem admissibleIntegral_eq_zero_of_eq_zero {Γ : LabelledTrivalentGraph k}
    (hΓ : ∀ e, (Γ.1.ends e).out.1 ≠ (Γ.1.ends e).out.2) (e : Fin (3 * k)) (he : θ e = 0) :
    F.admissibleIntegral F₂ IX oX oY θ Γ = 0 := by
  rw [DiskBundle.FultonMacPhersonBundleCore.admissibleIntegral, dif_pos hΓ]
  unfold GeometricChain.pullbackIntersection
  rw [Fintype.piFinset_eq_empty.2 ⟨e, by rw [he, Finsupp.support_zero]⟩, Finset.sum_empty]

/-- For embeddings `τ e : Fin 2 ↪ Fin (2k)` onto the ends `(Γ.ends e).out` of each edge (they
exist exactly when `Γ` has no self-loop), `I^adm(Γ)` is the pullback intersection of the `θ e`
along the edge maps `restrict (τ e)`; each covers the identity of `B` and reads the positions of
the two ends of `e`. -/
theorem admissibleIntegral_eq_pullbackIntersection {Γ : LabelledTrivalentGraph k}
    (τ : Fin (3 * k) → (Fin 2 ↪ Fin (2 * k)))
    (hτ : ∀ e, τ e 0 = (Γ.1.ends e).out.1 ∧ τ e 1 = (Γ.1.ends e).out.2) :
    F.admissibleIntegral F₂ IX oX oY θ Γ =
        GeometricChain.pullbackIntersection IX oX oY (fun e ↦ F.restrict F₂ (τ e)) θ ∧
      ∀ e x, (F.restrict F₂ (τ e) x).proj = x.proj ∧
        (show SphereConfigurationSpace.FultonMacPherson 4 2 from (F.restrict F₂ (τ e) x).2).1.1
            (some 0) =
          (show SphereConfigurationSpace.FultonMacPherson 4 (2 * k) from x.2).1.1
            (some (Γ.1.ends e).out.1) ∧
        (show SphereConfigurationSpace.FultonMacPherson 4 2 from (F.restrict F₂ (τ e) x).2).1.1
            (some 1) =
          (show SphereConfigurationSpace.FultonMacPherson 4 (2 * k) from x.2).1.1
            (some (Γ.1.ends e).out.2) := by
  have hΓ : ∀ e, (Γ.1.ends e).out.1 ≠ (Γ.1.ends e).out.2 := fun e h ↦ by
    have := (τ e).injective.ne (show (0 : Fin 2) ≠ 1 by decide)
    rw [(hτ e).1, (hτ e).2] at this
    exact this h
  refine ⟨?_, fun e x ↦ ⟨rfl, by rw [← (hτ e).1]; rfl, by rw [← (hτ e).2]; rfl⟩⟩
  rw [DiskBundle.FultonMacPhersonBundleCore.admissibleIntegral, dif_pos hΓ]
  congr 1
  funext e
  congr 1
  ext i
  fin_cases i
  · exact congrArg Fin.val (hτ e).1.symm
  · exact congrArg Fin.val (hτ e).2.symm

end SelfLoop

/-- The normalisation at `k = 2`: `2^6 · 4! · 6! = 1105920`, so a single graph `Γ` with
`I(Γ) = 1` contributes `[Γ] / 1105920`. -/
theorem normalizedGraphSum_two_indicator (Γ : LabelledTrivalentGraph 2) :
    TrivalentDiagramSpace.normalizedGraphSum 2 (fun Γ' ↦ if Γ' = Γ then 1 else 0) =
      (1105920 : ℚ)⁻¹ • TrivalentDiagramSpace.mk 2 (GraphVectorSpace.of Γ) := by
  unfold TrivalentDiagramSpace.normalizedGraphSum
  rw [finsum_eq_single _ Γ fun Γ' h ↦ by simp [h]]
  simp only [if_pos, one_smul]
  norm_num [Nat.factorial]

/-- `Z_0 = 0`: there is no connected trivalent graph on the empty vertex set. -/
theorem normalizedGraphSum_zero (f : LabelledTrivalentGraph 0 → ℚ) :
    TrivalentDiagramSpace.normalizedGraphSum 0 f = 0 := by
  have : IsEmpty (LabelledTrivalentGraph 0) := ⟨fun Γ ↦ by
    obtain ⟨v⟩ := (show Γ.1.toSimpleGraph.Connected from Γ.2).nonempty
    exact v.elim0⟩
  unfold TrivalentDiagramSpace.normalizedGraphSum
  rw [finsum_of_isEmpty, smul_zero]

end Manifold.AdmissibleSanity
