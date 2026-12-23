/-
The zero section of the resolved conifold as the Riemann sphere.
-/
import Canon.Geometry.Manifold.Symplectic.HolomorphicDisc.Sanity
import Canon.Lemmas.Geometry.Conifold.RelativeHomology
import Canon.Lemmas.SingularHomology.Pair
import Canon.Lemmas.SingularHomology.RelativeHomotopy

/-!
# The class of the zero section

The stereographic parametrisation of the zero section by the Riemann sphere, and the class of the
sphere as a generator of its second homology.

* `JHolomorphic.bijective_zsmul_sphereClass_id`: the class of the identical sphere generates.
* `JHolomorphic.map_sphereClass`: classes of spheres are natural.
* `ConifoldTransition.stereoHomeomorph`: the stereographic parametrisation.
* `ConifoldTransition.exists_homology_equiv`: the degree on the second homology of `X × ℝ`, for
  a copy `X` of the resolved conifold, which is one on that sphere.
-/

open Set AlgebraicTopology CategoryTheory
open Canon.Models.RiemannSphereOnePoint Canon.Models.DiscSimplexModel

noncomputable section

namespace JHolomorphic

/-- The class of a sphere is the image of that of the identical sphere. -/
theorem map_sphereClass {M : Type} [TopologicalSpace M] (f : C(OnePoint ℂ, M)) :
    (relativeHomology.map ℤ f (subset_univ ∅) (subset_univ ∅) (mapsTo_univ _ _)
      (mapsTo_empty _ _) 2).hom (sphereClass id) = sphereClass f := by
  have hc : Continuous fun t => id (discCollapse (discSimplex t)) := continuous_collapsed
  have hf : Continuous fun t => f (discCollapse (discSimplex t)) := f.continuous.comp hc
  have es : ∀ {N : Type} [TopologicalSpace N] (g : C(OnePoint ℂ, N))
      (h : Continuous fun t => g (discCollapse (discSimplex t))),
      sphereClass g = cycleClass ℤ (relativeChainComplex ℤ (univ : Set N) ∅ (subset_univ ∅)) 2
        (((toRelativeChainComplex ℤ (univ : Set N) ∅ (subset_univ ∅)).f 2).hom
          (singularChainComplexB.ofSimplex ℤ 2
              ⟨fun t => ⟨g (discCollapse (discSimplex t)), mem_univ _⟩, h.subtype_mk _⟩ -
            singularChainComplexB.ofSimplex ℤ 2
              (ContinuousMap.const _ ⟨g OnePoint.infty, mem_univ _⟩))) := fun g h => by
    unfold sphereClass
    exact dif_pos h
  rw [show sphereClass (id : OnePoint ℂ → OnePoint ℂ) = _ from es (ContinuousMap.id _) hc, es f hf]
  refine (relativeHomology.map_cycleClass ℤ (subset_univ ∅) 2 f (subset_univ ∅) (mapsTo_univ _ _)
    (mapsTo_empty _ _) _ (Sanity.isCycle_sphereChain hc)).trans ?_
  simp only [map_sub, singularChainComplexB.map_ofSimplex]
  rfl

/-- The sphere punctured at `0` is contractible, being the plane. -/
theorem contractibleSpace_compl_zero :
    ContractibleSpace ({((0 : ℂ) : OnePoint ℂ)}ᶜ : Set (OnePoint ℂ)) := by
  have h : Topology.IsEmbedding fun z : ℂ => sphereInv (z : OnePoint ℂ) :=
    (Function.LeftInverse.isEmbedding (f := sphereInv) sphereInv_sphereInv continuous_sphereInv
      continuous_sphereInv).comp OnePoint.isOpenEmbedding_coe.isEmbedding
  have hr : range (fun z : ℂ => sphereInv (z : OnePoint ℂ)) = {((0 : ℂ) : OnePoint ℂ)}ᶜ := by
    ext x
    refine ⟨?_, fun hx => ?_⟩
    · rintro ⟨z, rfl⟩ h0
      have := congrArg sphereInv h0
      rw [sphereInv_sphereInv, sphereInv_zero] at this
      exact OnePoint.coe_ne_infty z this
    · rcases OnePoint.ne_infty_iff_exists.1 (show sphereInv x ≠ OnePoint.infty from fun h => hx (by
        have := congrArg sphereInv h
        rwa [sphereInv_sphereInv, sphereInv_infty] at this)) with ⟨z, hz⟩
      exact ⟨z, show sphereInv (z : OnePoint ℂ) = x by rw [hz, sphereInv_sphereInv]⟩
  exact (h.toHomeomorph.trans (Homeomorph.setCongr hr)).symm.contractibleSpace

/-- **The class of the identical sphere generates** the second homology of the sphere. -/
theorem bijective_zsmul_sphereClass_id :
    Function.Bijective fun k : ℤ => k • sphereClass (id : OnePoint ℂ → OnePoint ℂ) := by
  let P : Set (OnePoint ℂ) := {((0 : ℂ) : OnePoint ℂ)}ᶜ
  let j := (relativeHomology.map ℤ (ContinuousMap.id (OnePoint ℂ)) (subset_univ ∅)
    (subset_univ P) (mapsTo_univ _ _) (mapsTo_empty _ _) 2).hom
  have hj : Function.Injective j := by
    refine (injective_iff_map_eq_zero j).2 fun c hc => ?_
    obtain ⟨x, rfl⟩ := (relativeHomology.bijective_fromAbsolute_of_isEmpty ℤ
      (subset_univ (∅ : Set (OnePoint ℂ))) 2).2 c
    have hn : relativeHomology.fromAbsolute ℤ (univ : Set (OnePoint ℂ)) ∅ (subset_univ _) 2 ≫
        relativeHomology.map ℤ (ContinuousMap.id (OnePoint ℂ)) (subset_univ ∅) (subset_univ P)
          (mapsTo_univ _ _) (mapsTo_empty _ _) 2 =
        relativeHomology.fromAbsolute ℤ (univ : Set (OnePoint ℂ)) P (subset_univ _) 2 := by
      rw [relativeHomology.fromAbsolute_naturality, restrictPair_id, singularChainMap_id,
        HomologicalComplex.homologyMap_id, Category.id_comp]
    have hx : (relativeHomology.fromAbsolute ℤ (univ : Set (OnePoint ℂ)) P (subset_univ _) 2).hom x =
        0 := (congrArg (fun f => f.hom x) hn).symm.trans hc
    obtain ⟨y, rfl⟩ := (relativeHomology.fromAbsolute_eq_zero_iff ℤ _ _ _ 2 x).1 hx
    have := contractibleSpace_compl_zero
    have : Subsingleton ((singularChainComplexB ℤ P).homology 2) :=
      subsingleton_singularHomology_of_contractibleSpace (ModuleCat.of ℤ (ULift.{0} ℤ))
        two_ne_zero P
    rw [Subsingleton.elim y 0, map_zero, map_zero]
  have hgen : Function.Bijective fun k : ℤ => j (k • sphereClass id) := by
    have h := (homologyAlong.bijective_map ℤ (OnePoint.some : ℂ → OnePoint ℂ)
      OnePoint.isOpenEmbedding_coe 0 2).comp Sanity.triangle_positive_generates.2
    refine (congrArg Function.Bijective (funext fun k : ℤ => ?_)).mp h
    rw [map_zsmul]
    exact (map_zsmul _ k _).trans (congrArg (k • ·) Sanity.sphereClass_id_triangle.symm)
  refine ⟨fun a b h => hgen.1 (congrArg j h), fun c => ?_⟩
  obtain ⟨k, hk⟩ := hgen.2 (j c)
  exact ⟨k, hj hk⟩

end JHolomorphic

namespace ConifoldTransition

/-- The stereographic image of a point of the plane in the zero section. -/
def stereoPoint (z : ℂ) : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) :=
  ((1 + ‖z‖ ^ 2)⁻¹ • ![2 * z.re, -2 * z.im, ‖z‖ ^ 2 - 1], 0)

/-- A point of the unit sphere is in the zero section. -/
theorem mem_zeroSection_of_unit {n : Fin 3 → ℝ} (h : n ⬝ᵥ n = 1) :
    ((n, 0) : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) ∈ zeroSection :=
  ⟨⟨h, by rw [show Matrix.of (0 : Fin 2 → Fin 2 → ℂ) = 0 from rfl, Matrix.mul_zero]⟩, rfl⟩

/-- The stereographic point lies in the zero section. -/
theorem stereoPoint_mem (z : ℂ) : stereoPoint z ∈ zeroSection := by
  refine mem_zeroSection_of_unit ?_
  have h := Complex.sq_norm z
  rw [Complex.normSq_apply] at h
  have hpos : (1 + ‖z‖ ^ 2) ≠ 0 := by positivity
  simp only [dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  field_simp
  rw [h]
  ring

/-- The inverse of the stereographic map, on the unit sphere without the north pole. -/
theorem stereoPoint_eq_iff {n : Fin 3 → ℝ} (h : n ⬝ᵥ n = 1) (hn : n 2 ≠ 1) (z : ℂ) :
    stereoPoint z = (n, 0) ↔ z = ⟨n 0 / (1 - n 2), -n 1 / (1 - n 2)⟩ := by
  have hw : 1 - n 2 ≠ 0 := sub_ne_zero.2 (Ne.symm hn)
  simp only [dotProduct, Fin.sum_univ_three] at h
  constructor
  · intro e
    have e0 := congrFun (congrArg Prod.fst e) 0
    have e1 := congrFun (congrArg Prod.fst e) 1
    have e2 := congrFun (congrArg Prod.fst e) 2
    simp [stereoPoint] at e0 e1 e2
    have hpos : (1 + ‖z‖ ^ 2) ≠ 0 := by positivity
    apply Complex.ext
    · rw [← e0, ← e2]; field_simp; ring
    · rw [← e1, ← e2]; field_simp; ring
  · rintro rfl
    have hsq : ‖(⟨n 0 / (1 - n 2), -n 1 / (1 - n 2)⟩ : ℂ)‖ ^ 2 = (1 + n 2) / (1 - n 2) := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      field_simp
      nlinarith
    refine Prod.ext ?_ rfl
    funext i
    simp only [stereoPoint, hsq, Pi.smul_apply, smul_eq_mul]
    have h2 : 1 + (1 + n 2) / (1 - n 2) = 2 / (1 - n 2) := by field_simp; ring
    rw [h2]
    fin_cases i <;> simp <;> field_simp <;> ring

/-- The north pole. -/
theorem north_mem : ((![0, 0, 1], 0) : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) ∈ zeroSection :=
  mem_zeroSection_of_unit (by simp [dotProduct, Fin.sum_univ_three])

/-- The stereographic map of the Riemann sphere to the zero section. -/
def stereo (z : OnePoint ℂ) : ↥zeroSection :=
  z.elim ⟨_, north_mem⟩ fun w => ⟨stereoPoint w, stereoPoint_mem w⟩

/-- The stereographic map is bijective. -/
theorem bijective_stereo : Function.Bijective stereo := by
  have hne : ∀ z : ℂ, (stereoPoint z).1 2 ≠ 1 := fun z h => by
    simp [stereoPoint] at h
    field_simp at h
    linarith
  refine ⟨fun a b h => ?_, fun ⟨⟨n, W⟩, ⟨hu, _⟩, hW⟩ => ?_⟩
  · cases a using OnePoint.rec with
    | infty => cases b using OnePoint.rec with
      | infty => rfl
      | coe w =>
        exact absurd (congrFun (congrArg (fun p => p.1.1) h.symm) 2) (by simpa [stereo] using hne w)
    | coe z => cases b using OnePoint.rec with
      | infty =>
        exact absurd (congrFun (congrArg (fun p => p.1.1) h) 2) (by simpa [stereo] using hne z)
      | coe w =>
        have e : stereoPoint z = stereoPoint w := congrArg Subtype.val h
        have hu := (stereoPoint_mem w).1.1
        have he : stereoPoint w = ((stereoPoint w).1, 0) := Prod.ext rfl (stereoPoint_mem w).2
        rw [(stereoPoint_eq_iff hu (hne w) z).1 (e.trans he),
          ← (stereoPoint_eq_iff hu (hne w) w).1 he]
  · obtain rfl : W = 0 := hW
    change n ⬝ᵥ n = 1 at hu
    by_cases hn : n 2 = 1
    · refine ⟨OnePoint.infty, Subtype.ext (Prod.ext ?_ rfl)⟩
      simp only [dotProduct, Fin.sum_univ_three] at hu
      have h0 : n 0 = 0 := by nlinarith
      have h1 : n 1 = 0 := by nlinarith
      funext i
      fin_cases i <;> simp [stereo, h0, h1, hn]
    · exact ⟨((⟨n 0 / (1 - n 2), -n 1 / (1 - n 2)⟩ : ℂ) : OnePoint ℂ),
        Subtype.ext ((stereoPoint_eq_iff hu hn _).2 rfl)⟩

/-- The stereographic map is continuous. -/
theorem continuous_stereo : Continuous stereo := by
  rw [OnePoint.continuous_iff]
  refine ⟨?_, ?_⟩
  · rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, tendsto_subtype_rng]
    have hnorm := tendsto_norm_cobounded_atTop (E := ℂ)
    have hinv : Filter.Tendsto (fun z : ℂ => (1 + ‖z‖ ^ 2)⁻¹) (Bornology.cobounded ℂ) (nhds 0) :=
      tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_left _ 1
        ((Filter.tendsto_pow_atTop two_ne_zero).comp hnorm))
    have hsq : Filter.Tendsto (fun z : ℂ => ‖z‖ * (1 + ‖z‖ ^ 2)⁻¹) (Bornology.cobounded ℂ)
        (nhds 0) := by
      refine squeeze_zero' (.of_forall fun z => by positivity) ?_
        (tendsto_inv_atTop_zero.comp hnorm)
      filter_upwards [hnorm.eventually_gt_atTop 0] with z hz
      simp only [Function.comp]
      field_simp
      nlinarith
    refine Filter.Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun i => ?_) tendsto_const_nhds
    fin_cases i <;> simp
    · refine squeeze_zero_norm (fun z => ?_) (by simpa using hsq.const_mul 2)
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos (by positivity : (0:ℝ) < (1 + ‖z‖ ^ 2)⁻¹),
        norm_mul]
      have := Complex.abs_re_le_norm z
      have hp : (0:ℝ) ≤ (1 + ‖z‖ ^ 2)⁻¹ := by positivity
      simp
      nlinarith
    · refine squeeze_zero_norm (fun z => ?_) (by simpa using hsq.const_mul 2)
      have := Complex.abs_im_le_norm z
      have hp : (0:ℝ) ≤ (1 + ‖z‖ ^ 2)⁻¹ := by positivity
      simp [abs_of_pos (by positivity : (0:ℝ) < (1 + ‖z‖ ^ 2))]
      nlinarith
    · have h := (hinv.const_mul 2).const_sub (1 : ℝ)
      simp only [mul_zero, sub_zero] at h
      exact h.congr fun z => by field_simp; ring
  · refine Continuous.subtype_mk ?_ _
    have : Continuous fun z : ℂ => (1 + ‖z‖ ^ 2)⁻¹ :=
      Continuous.inv₀ (by fun_prop) fun z => by positivity
    unfold stereoPoint
    fun_prop

/-- The stereographic parametrisation of the zero section. -/
def stereoHomeomorph : OnePoint ℂ ≃ₜ ↥zeroSection :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective stereo bijective_stereo)
    continuous_stereo

/-- The time slice followed by the stereographic sphere generates the second homology of
`X × ℝ`, and any continuous sphere with those values gives its class. -/
theorem exists_homology_equiv {X : Type} [TopologicalSpace X] (e : X → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ))
    (he : Topology.IsEmbedding e) (he_range : range e = resolvedConifold) :
    ∃ χ : relativeHomology ℤ (univ : Set (X × ℝ)) ∅ (subset_univ ∅) 2 ≃+ ℤ,
      ∀ (s : ℝ) (v : OnePoint ℂ → X), Continuous v →
        (∀ z : ℂ, e (v z) = stereoPoint z) →
        χ ((relativeHomology.map ℤ
          (⟨fun x => (x, s), continuous_id.prodMk continuous_const⟩ : C(X, X × ℝ))
          (subset_univ ∅) (subset_univ ∅) (mapsTo_univ _ _) (mapsTo_empty _ _) 2).hom
            (JHolomorphic.sphereClass v)) = 1 := by
  let eh := he.toHomeomorph.trans (Homeomorph.setCongr he_range)
  let st := stereoHomeomorph
  have hzs : ∀ z, (st z : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) ∈
      resolvedConifold := fun z => (st z).2.1
  let v₀ : C(OnePoint ℂ, X) := ⟨fun z => eh.symm ⟨st z, hzs z⟩, by fun_prop⟩
  have he₀ : ∀ z, e (v₀ z) = st z := fun z =>
    congrArg Subtype.val (eh.apply_symm_apply ⟨st z, hzs z⟩)
  let f : ℝ → C(OnePoint ℂ, X × ℝ) := fun s => v₀.prodMk (ContinuousMap.const _ s)
  let q : C(X × ℝ, OnePoint ℂ) :=
    ⟨fun p => st.symm ⟨((eh p.1).1.1, 0),
      origin_mem_zeroSection (eh p.1).2⟩, by fun_prop⟩
  have hqf : ∀ s, q.comp (f s) = ContinuousMap.id _ := fun s => ContinuousMap.ext fun z => by
    refine st.symm_apply_eq.2 (Subtype.ext (Prod.ext ?_ (st z).2.2.symm))
    show (eh (v₀ z)).1.1 = (st z).1.1
    exact congrArg Prod.fst (he₀ z)
  let H : C((X × ℝ) × unitInterval, X × ℝ) :=
    ⟨fun p => (eh.symm ⟨((eh p.1.1).1.1, (p.2 : ℝ) • (eh p.1.1).1.2),
      scale_mem_resolvedConifold (eh p.1.1).2 _⟩, (p.2 : ℝ) * p.1.2), by
      fun_prop⟩
  have h0 : ∀ x, H (x, 0) = (f 0).comp q x := fun x => by
    have hst : st (q x) = ⟨((eh x.1).1.1, 0),
        origin_mem_zeroSection (eh x.1).2⟩ := st.apply_symm_apply _
    refine Prod.ext (congrArg eh.symm (Subtype.ext ?_)) (zero_mul _)
    show ((eh x.1).1.1, (0 : ℝ) • (eh x.1).1.2) = (st (q x)).1
    rw [hst, zero_smul]
  have h1 : ∀ x, H (x, 1) = x := fun x => by
    refine Prod.ext ?_ (one_mul _)
    show eh.symm _ = x.1
    rw [Homeomorph.symm_apply_eq]
    exact Subtype.ext (Prod.ext rfl (one_smul _ _))
  let F := fun s => relativeHomology.map ℤ (f s) (subset_univ ∅)
    (subset_univ (∅ : Set (X × ℝ))) (mapsTo_univ _ _) (mapsTo_empty _ _) 2
  let Q := relativeHomology.map ℤ q (subset_univ ∅)
    (subset_univ (∅ : Set (OnePoint ℂ))) (mapsTo_univ _ _) (mapsTo_empty _ _) 2
  have hFQ : F 0 ≫ Q = 𝟙 _ :=
    (relativeHomology.map_comp ℤ (f 0) q _ _ _ _ _ (mapsTo_univ _ _) (mapsTo_empty _ _) 2).symm.trans
      ((relativeHomology.map_congr ℤ (hqf 0) _ _ _ _ (mapsTo_univ _ _) (mapsTo_empty _ _) 2).trans
        (relativeHomology.map_id ℤ _ _ _ 2))
  have hQF : Q ≫ F 0 = 𝟙 _ :=
    (relativeHomology.map_comp ℤ q (f 0) _ _ _ _ _ (mapsTo_univ _ _) (mapsTo_empty _ _) 2).symm.trans
      ((relativeHomology.map_eq_of_homotopy ℤ (mapsTo_empty _ _) (mapsTo_empty _ _)
        (g := ContinuousMap.id _) H h0 h1 (fun x hx => hx.elim) 2).trans
        (relativeHomology.map_id ℤ _ _ _ 2))
  have hbij : Function.Bijective (F 0).hom :=
    Function.bijective_iff_has_inverse.2 ⟨Q.hom, fun c => congrArg (fun g => g.hom c) hFQ,
      fun c => congrArg (fun g => g.hom c) hQF⟩
  let T := zmultiplesHom _ ((F 0).hom (JHolomorphic.sphereClass id))
  have hT : Function.Bijective T := by
    refine (congrArg Function.Bijective (funext fun k : ℤ => ?_)).mp
      (hbij.comp JHolomorphic.bijective_zsmul_sphereClass_id)
    exact map_zsmul _ k _
  refine ⟨(AddEquiv.ofBijective T hT).symm, fun s v hv hev => ?_⟩
  have : T2Space X := he.t2Space
  obtain rfl : v = v₀ := DenseRange.equalizer OnePoint.denseRange_coe hv v₀.continuous
    (funext fun z => he.injective ((hev z).trans (he₀ z).symm))
  rw [← JHolomorphic.map_sphereClass v₀]
  refine (AddEquiv.ofBijective T hT).symm_apply_eq.2 (Eq.trans ?_ (one_zsmul _).symm)
  let ts : C(X, X × ℝ) := ⟨fun x => (x, s), continuous_id.prodMk continuous_const⟩
  have hmap : relativeHomology.map ℤ v₀ (subset_univ ∅) (subset_univ (∅ : Set X))
        (mapsTo_univ _ _) (mapsTo_empty _ _) 2 ≫
      relativeHomology.map ℤ ts (subset_univ ∅) (subset_univ (∅ : Set (X × ℝ)))
        (mapsTo_univ _ _) (mapsTo_empty _ _) 2 = F 0 :=
    (relativeHomology.map_comp ℤ v₀ ts _ _ _ _ _ _ _ 2).symm.trans
      (relativeHomology.map_eq_of_homotopy ℤ (f := ts.comp v₀) (g := f 0) (mapsTo_empty _ _)
        (mapsTo_empty _ _) ⟨fun p => (v₀ p.1, (1 - (p.2 : ℝ)) * s), by fun_prop⟩
        (fun x => Prod.ext rfl (by simp [ts])) (fun x => Prod.ext rfl (by simp [f]))
        (fun x hx => hx.elim) 2)
  exact congrArg (fun g => g.hom (JHolomorphic.sphereClass id)) hmap

end ConifoldTransition
