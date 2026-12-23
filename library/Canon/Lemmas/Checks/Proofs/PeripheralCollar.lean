/-
The exterior of a knot of the 3-sphere, with the peripheral collar of its boundary torus.
-/
import Canon.Bridge.Proofs.Knot.LinkExteriorAtlas
import Canon.Gauge.KirkKlassen.NormalForm
import Canon.Lemmas.Gauge.KirkKlassen.CollarModel

/-!
# Every knot exterior has a peripheral collar

The exterior of a tube of a knot of the 3-sphere is a compact smooth 3-manifold whose boundary is a
torus, and meridian and longitude extend to coordinates of a collar of it.  Conversely a manifold
with peripheral collar coordinates is compact when the ambient manifold is, and the two coordinates
of the face identify its whole boundary with the torus `ℝ² / ℤ²`.

## Main results

* `Checks.PeripheralCollar.exists_isPeripheralCollar`
* `Checks.PeripheralCollar.compactSpace`, `Checks.PeripheralCollar.exists_homeomorph_boundary`
-/

open Function Gauge.CollarModel Knot Metric Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Checks.PeripheralCollar

section Existence

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The coordinates of a collar of the solid torus: `(x, y, r) ↦ (-2πy, (1 + r) e^{2πix})`. -/
def reading (q : (ℝ × ℝ) × ℝ) : ℝ × ℂ :=
  (-(2 * Real.pi * q.1.2), (1 + (q.2 : ℂ)) * Complex.exp (2 * Real.pi * q.1.1 * Complex.I))

/-- These coordinates are smooth. -/
theorem contDiff_reading : ContDiff ℝ ∞ reading := by
  unfold reading
  have h : ContDiff ℝ ∞ fun x : ℝ => (x : ℂ) := Complex.ofRealCLM.contDiff
  have h1 : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => (q.2 : ℂ) := h.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => (q.1.1 : ℂ) :=
    h.comp (contDiff_fst.comp contDiff_fst)
  exact (contDiff_const.mul (contDiff_snd.comp contDiff_fst)).neg.prodMk
    ((contDiff_const.add h1).mul ((contDiff_const.mul h2).mul contDiff_const).cexp)

/-- Their differential is injective at non-negative `r`. -/
theorem injective_fderiv_reading (q : (ℝ × ℝ) × ℝ) (hq : 0 ≤ q.2) :
    Injective (fderiv ℝ reading q) := by
  let X : (ℝ × ℝ) × ℝ →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ _ _))
  let Z : (ℝ × ℝ) × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ _ _)
  let R : (ℝ × ℝ) × ℝ →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ _ _)
  have h1 := (R.hasFDerivAt (x := q)).const_add 1
  have h2 := ((Z.hasFDerivAt (x := q)).const_mul (2 * Real.pi)).neg
  have h3 := (((X.hasFDerivAt (x := q)).const_mul (2 * Real.pi : ℂ)).mul_const Complex.I).cexp
  have h := h2.prodMk (h1.mul h3)
  have he : reading = fun z => (-(2 * Real.pi * Z z),
      (1 + R z) * Complex.exp (2 * Real.pi * X z * Complex.I)) := by
    funext z
    simp [reading, X, Z, R]
  rw [he]
  erw [h.fderiv]
  rw [injective_iff_map_eq_zero]
  rintro ⟨⟨a, b⟩, r⟩ hv
  obtain ⟨hx, hu⟩ := Prod.ext_iff.1 hv
  simp [Z, Real.pi_ne_zero] at hx
  subst hx
  have hu' : Complex.exp (2 * Real.pi * (q.1.1 : ℂ) * Complex.I) *
      ((1 + (q.2 : ℂ)) * (2 * Real.pi * (a : ℂ) * Complex.I) + (r : ℂ)) = 0 := by
    refine Eq.trans ?_ hu
    simp [X, R]
    ring
  have h4 := (mul_eq_zero.1 hu').resolve_left (Complex.exp_ne_zero _)
  have hr : r = 0 := by simpa using congrArg Complex.re h4
  have ha : a = 0 := by
    have h5 := congrArg Complex.im h4
    simp [hr, Real.pi_ne_zero] at h5
    rcases h5 with h5 | h5
    · linarith
    · exact h5
  simp [hr, ha]

/-- The exterior of a tube is a manifold with boundary, smoothly included, and every retraction onto
it is smooth within it. -/
theorem exists_exteriorStructure (T : Tube K) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 3) T.exterior) (_ : IsManifold (𝓡∂ 3) ∞ T.exterior),
      ContMDiff (𝓡∂ 3) (𝓡 3) ∞ (Subtype.val : T.exterior → _) ∧
      (𝓡∂ 3).boundary T.exterior = Subtype.val ⁻¹' T.boundaryTorus 0 ∧
      ∀ r : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → T.exterior, (∀ x : T.exterior, r x = x) →
        ContMDiffOn (𝓡 3) (𝓡∂ 3) ∞ r T.exterior := by
  obtain ⟨G, hside, hset, hzero⟩ := T.exists_exteriorLevel
  have key : ∀ X : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), X = {x | 0 ≤ G x} →
      ∃ (_ : ChartedSpace (EuclideanHalfSpace 3) X) (_ : IsManifold (𝓡∂ 3) ∞ X),
        ContMDiff (𝓡∂ 3) (𝓡 3) ∞ (Subtype.val : X → _) ∧
        (𝓡∂ 3).boundary X = {x : X | G x = 0} ∧
        ∀ r : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → X, (∀ x : X, r x = x) →
          ContMDiffOn (𝓡 3) (𝓡∂ 3) ∞ r X := by
    rintro X rfl
    obtain ⟨cs, hM, hval, hbd, hinv⟩ := hside.exists_sideManifold
    exact ⟨cs, hM, hval,
      (Canon.manifoldBoundary_eq_boundary (M := {x // 0 ≤ G x})).symm.trans hbd, hinv⟩
  obtain ⟨cs, hM, hval, hbd, hinv⟩ := key T.exterior hset.symm
  refine ⟨cs, hM, hval, hbd.trans ?_, hinv⟩
  ext x
  rw [mem_ofPred_eq, hzero, mem_preimage]
  constructor
  · rintro ⟨i, p, hp, hx⟩
    rw [← hx, Subsingleton.elim i 0]
    exact T.apply_mem_boundaryTorus_iff.2 ⟨rfl, hp⟩
  · rintro ⟨⟨t, w⟩, hw, hx⟩
    exact ⟨0, (Circle.exp t, w), mem_sphere_zero_iff_norm.1 hw.2, (T.circleTube_exp 0 t w).trans hx⟩

/-- The point with coordinate `r` has distance `1 + r` from the core. -/
theorem norm_reading {q : (ℝ × ℝ) × ℝ} (hq : 0 ≤ q.2) : ‖(reading q).2‖ = 1 + q.2 := by
  have h : (2 * Real.pi * q.1.1 * Complex.I : ℂ) =
      ((2 * Real.pi * q.1.1 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [reading, norm_mul, h, Complex.norm_exp_ofReal_mul_I, mul_one, ← Complex.ofReal_one,
    ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg (by linarith)]

/-- **The exterior of a knot.** For every tube of a knot of the 3-sphere the exterior has the
structure of a smooth 3-manifold with boundary in which meridian and longitude extend to coordinates
of a collar of the boundary. -/
theorem exists_isPeripheralCollar (T : Tube K) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 3) T.exterior) (_ : IsManifold (𝓡∂ 3) ∞ T.exterior)
      (c : (ℝ × ℝ) × Icc (0 : ℝ) 1 → T.exterior),
      T.IsPeripheralCollar (𝓡∂ 3) (Subtype.val : T.exterior → _) c := by
  obtain ⟨cs, hM, hval, hbd, hinv⟩ := exists_exteriorStructure T
  classical
  let g : (ℝ × ℝ) × Icc (0 : ℝ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun p => T 0 (reading (p.1, (p.2 : ℝ)))
  have hn : ∀ p : (ℝ × ℝ) × Icc (0 : ℝ) 1, ‖(reading (p.1, (p.2 : ℝ))).2‖ = 1 + (p.2 : ℝ) :=
    fun p => norm_reading p.2.2.1
  have hg : ∀ p, g p ∈ T.exterior := fun p =>
    T.apply_mem_exterior_iff.2 ((hn p).symm ▸ le_add_of_nonneg_right p.2.2.1)
  let c : (ℝ × ℝ) × Icc (0 : ℝ) 1 → T.exterior := fun p => ⟨g p, hg p⟩
  let v : (ℝ × ℝ) × Icc (0 : ℝ) 1 → (ℝ × ℝ) × ℝ := fun q => (q.1, (q.2 : ℝ))
  have hv : ContMDiff ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1)) 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞ v :=
    contMDiff_fst.prodMk_space (contMDiff_subtypeVal_Icc.comp contMDiff_snd)
  have hT : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T 0) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact T.contMDiff 0
  have hgs : ContMDiff ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1)) (𝓡 3) ∞ g :=
    hT.comp (contDiff_reading.contMDiff.comp hv)
  have hc : ContMDiff ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1)) (𝓡∂ 3) ∞ c := by
    let r : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → T.exterior :=
      fun y => if hy : y ∈ T.exterior then ⟨y, hy⟩ else c (0, 0)
    have hr := (hinv r fun x => dif_pos x.2).comp_contMDiff hgs hg
    exact hr.congr fun p => (dif_pos (hg p)).symm
  have hface : ∀ p : (ℝ × ℝ) × Icc (0 : ℝ) 1,
      c p ∈ (𝓡∂ 3).boundary T.exterior ↔ (p.2 : ℝ) = 0 := by
    intro p
    rw [hbd, mem_preimage]
    refine T.apply_mem_boundaryTorus_iff.trans ?_
    have h : ‖(reading (p.1, (p.2 : ℝ))).2‖ = 1 ↔ (p.2 : ℝ) = 0 := by rw [hn]; simp
    exact (and_iff_right rfl).trans h
  have hmem : ∀ (x : T.exterior) (t : ℝ) (w : ℂ), T 0 (t, w) = x → ‖w‖ ≤ 2 →
      ∃ p : (ℝ × ℝ) × Icc (0 : ℝ) 1, c p = x ∧ (p.2 : ℝ) = ‖w‖ - 1 := by
    intro x t w hx hw
    have h1 : 1 ≤ ‖w‖ := T.apply_mem_exterior_iff.1 (hx ▸ x.2 : T 0 (t, w) ∈ T.exterior)
    refine ⟨((Complex.arg w / (2 * Real.pi), -(t / (2 * Real.pi))),
      ⟨‖w‖ - 1, by linarith, by linarith⟩), Subtype.ext ?_, rfl⟩
    refine Eq.trans (congrArg (T 0) (Prod.ext ?_ ?_)) hx
    · show -(2 * Real.pi * -(t / (2 * Real.pi))) = t
      rw [mul_neg, neg_neg, mul_div_cancel₀ _ Real.two_pi_pos.ne']
    · show (1 + ((‖w‖ - 1 : ℝ) : ℂ)) *
        Complex.exp (2 * Real.pi * (Complex.arg w / (2 * Real.pi) : ℝ) * Complex.I) = w
      have h2 : (2 * Real.pi * (Complex.arg w / (2 * Real.pi) : ℝ) : ℂ) = Complex.arg w := by
        rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
          mul_div_cancel₀ _ Real.two_pi_pos.ne']
      rw [h2, Complex.ofReal_sub, Complex.ofReal_one, add_sub_cancel,
        Complex.norm_mul_exp_arg_mul_I]
  refine ⟨cs, hM, c, ⟨⟨hc, fun p => ?_, fun p q => ?_, ?_, ?_⟩, fun x hx => ?_, fun p hp => ?_,
    fun x => ?_, fun y => ?_, IsEmbedding.subtypeVal, Subtype.range_coe, fun y hy => ?_⟩⟩
  · obtain ⟨φ, ⟨e, he⟩, hd⟩ := hasMFDerivAt_collarVal p
    have hi : Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) (reading (v p))) := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact T.mfderiv_injective 0 (reading (v p))
    have h1 := mfderiv_comp p (hval.mdifferentiableAt (x := c p) (by simp))
      (hc.mdifferentiableAt (x := p) (by simp))
    have h2 := mfderiv_comp p (hT.mdifferentiableAt (x := reading (v p)) (by simp))
      ((contDiff_reading.contMDiff.comp hv).mdifferentiableAt (x := p) (by simp))
    have h3 := mfderiv_comp p (contDiff_reading.contMDiff.mdifferentiableAt (x := v p) (by simp))
      hd.mdifferentiableAt
    have hj : Injective ((mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) (reading (v p))) ∘
        (fderiv ℝ reading (v p)) ∘
          fun u : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 1) => (u.1, φ u.2)) :=
      hi.comp ((injective_fderiv_reading _ p.2.2.1).comp fun u w h =>
        Prod.ext (Prod.ext_iff.1 h).1
          (injective_of_apply_ne_zero φ (v := e) (he ▸ one_ne_zero) (Prod.ext_iff.1 h).2))
    rw [h3, mfderiv_eq_fderiv, hd.mfderiv] at h2
    refine fun u w h => hj ?_
    exact (DFunLike.congr_fun h2 u).symm.trans (((DFunLike.congr_fun h1 u).trans
      (congrArg (mfderiv (𝓡∂ 3) (𝓡 3) (Subtype.val : T.exterior → _) (c p)) h)).trans
        ((DFunLike.congr_fun h1 w).symm.trans (DFunLike.congr_fun h2 w)))
  · constructor
    · intro h
      obtain ⟨-, hw, k, hk⟩ := T.injective (congrArg Subtype.val h : g p = g q)
      have hr : p.2 = q.2 := Subtype.ext (by
        have h1 := congrArg norm hw
        change ‖(reading (p.1, (p.2 : ℝ))).2‖ = ‖(reading (q.1, (q.2 : ℝ))).2‖ at h1
        rw [hn, hn] at h1
        linarith)
      refine ⟨hr, ?_, -k, ?_⟩
      · rw [← turn_eq_iff, ← Circle.coe_inj, coe_turn, coe_turn]
        refine mul_left_cancel₀ (?_ : (1 + ((p.2 : ℝ) : ℂ)) ≠ 0) (hw.trans ?_)
        · rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.ofReal_ne_zero]
          linarith [p.2.2.1]
        · rw [hr]
      · have hk' : -(2 * Real.pi * p.1.2) - -(2 * Real.pi * q.1.2) = k * (2 * Real.pi) := hk
        push_cast
        refine mul_left_cancel₀ Real.two_pi_pos.ne' ?_
        linarith
    · rintro ⟨hr, hx, l, hl⟩
      rw [← turn_eq_iff, ← Circle.coe_inj, coe_turn, coe_turn] at hx
      refine Subtype.ext ?_
      show T 0 (-(2 * Real.pi * p.1.2), (1 + ((p.2 : ℝ) : ℂ)) * _) =
        T 0 (-(2 * Real.pi * q.1.2), (1 + ((q.2 : ℝ) : ℂ)) * _)
      rw [hx, hr, ← tube_add_int T (-(2 * Real.pi * p.1.2)) _ l]
      refine congrArg (T 0) (Prod.ext ?_ rfl)
      show -(2 * Real.pi * p.1.2) + l * (2 * Real.pi) = -(2 * Real.pi * q.1.2)
      rw [← hl]
      ring
  · rintro _ ⟨p, hp, rfl⟩
    exact (hface p).2 hp
  · have h : c '' {p | (p.2 : ℝ) < 1} = Subtype.val ⁻¹' (T 0 '' (univ ×ˢ ball 0 2)) := by
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        refine ⟨reading (p.1, (p.2 : ℝ)), ⟨mem_univ _, ?_⟩, rfl⟩
        rw [mem_ball_zero_iff, hn]
        linarith [show (p.2 : ℝ) < 1 from hp]
      · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, hx⟩
        rw [mem_ball_zero_iff] at hw
        obtain ⟨p, hp, hr⟩ := hmem x t w hx hw.le
        exact ⟨p, show (p.2 : ℝ) < 1 by linarith, hp⟩
    rw [h]
    exact (T.isOpenMap 0 _ (isOpen_univ.prod isOpen_ball)).preimage continuous_subtype_val
  · rw [hbd] at hx
    obtain ⟨⟨t, w⟩, ⟨-, hw⟩, h⟩ := hx
    rw [mem_sphere_zero_iff_norm] at hw
    obtain ⟨p, hp, hr⟩ := hmem x t w h (by linarith)
    exact ⟨p, show (p.2 : ℝ) = 0 by linarith, hp⟩
  · have h := (hface p).2 hp
    rwa [hbd] at h
  · show T 0 (-(2 * Real.pi * 0), (1 + ((0 : ℝ) : ℂ)) * _) = _
    simp
  · show T 0 (-(2 * Real.pi * y), (1 + ((0 : ℝ) : ℂ)) * Complex.exp (2 * Real.pi * (0 : ℝ) * _)) = _
    simp
  · exact ⟨⟨y, T.boundaryTorus_subset_exterior 0 hy⟩, hbd ▸ hy, rfl⟩

end Existence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {K : Link (𝓡 3) Y 1} {T : Tube K} {ι : M → Y} {c : (ℝ × ℝ) × Icc (0 : ℝ) 1 → M}

/-- A manifold with peripheral collar coordinates for a knot of a compact manifold is compact. -/
theorem compactSpace [CompactSpace Y] (h : T.IsPeripheralCollar I ι c) : CompactSpace M := by
  have hr : IsClosed (range ι) := h.range_eq_exterior ▸ T.isClosed_exterior
  exact (Topology.IsClosedEmbedding.mk h.isEmbedding hr).compactSpace

/-- **The boundary is a torus.** The two coordinates of the face of peripheral collar coordinates
identify the torus `ℝ² / ℤ²` with the whole boundary. -/
theorem exists_homeomorph_boundary (h : T.IsPeripheralCollar I ι c) :
    ∃ e : UnitAddCircle × UnitAddCircle ≃ₜ I.boundary M,
      ∀ x y : ℝ, (e (x, y) : M) = c ((x, y), 0) := by
  have : T2Space Y := K.t2Space
  have : T2Space M := h.isEmbedding.t2Space
  let q : ℝ × ℝ → UnitAddCircle × UnitAddCircle := fun v => (v.1, v.2)
  have hq : IsOpenQuotientMap q :=
    (QuotientAddGroup.isOpenQuotientMap_mk (N := AddSubgroup.zmultiples (1 : ℝ))).prodMap
      (QuotientAddGroup.isOpenQuotientMap_mk (N := AddSubgroup.zmultiples (1 : ℝ)))
  have hqe : ∀ v w : ℝ × ℝ, q v = q w ↔
      (∃ k : ℤ, v.1 - w.1 = k) ∧ ∃ k : ℤ, v.2 - w.2 = k := fun v w => by
    have h1 : ∀ a b : ℝ, (a : UnitAddCircle) = b ↔ ∃ k : ℤ, a - b = k := fun a b => by
      rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
      simp [eq_comm]
    exact Prod.ext_iff.trans (and_congr (h1 _ _) (h1 _ _))
  let f : C(ℝ × ℝ, I.boundary M) := ⟨fun v => ⟨c (v, 0), h.isTorusCollar.2.2.2.1 ⟨_, rfl, rfl⟩⟩,
    (h.isTorusCollar.1.continuous.comp (by fun_prop)).subtype_mk _⟩
  have hf : ∀ v w, f v = f w ↔ q v = q w := fun v w => by
    rw [hqe, Subtype.ext_iff]
    exact (h.isTorusCollar.2.2.1 (v, 0) (w, 0)).trans (and_iff_right rfl)
  have hq' : IsQuotientMap (⟨q, hq.continuous⟩ : C(ℝ × ℝ, _)) := hq.isQuotientMap
  let g := hq'.lift f fun v w hvw => (hf v w).2 hvw
  have hg : ∀ v, g (q v) = f v := fun v =>
    DFunLike.congr_fun (hq'.lift_comp f fun v w hvw => (hf v w).2 hvw) v
  have hb : Bijective g := by
    constructor
    · intro a b hab
      obtain ⟨v, rfl⟩ := hq.surjective a
      obtain ⟨w, rfl⟩ := hq.surjective b
      rw [hg, hg] at hab
      exact (hf v w).1 hab
    · rintro ⟨x, hx⟩
      obtain ⟨⟨v, r⟩, hr, rfl⟩ := h.boundary_subset hx
      obtain rfl : r = 0 := Subtype.ext hr
      exact ⟨q v, hg v⟩
  exact ⟨(isHomeomorph_iff_continuous_bijective.2 ⟨g.continuous, hb⟩).homeomorph,
    fun x y => congrArg Subtype.val (hg (x, y))⟩

end Checks.PeripheralCollar
