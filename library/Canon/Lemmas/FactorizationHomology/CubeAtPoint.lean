import Canon.FactorizationHomology.FramedOperad
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Cubes around the points of a framed manifold

Every point of a framed manifold has a chart whose differential at the point is the identity in
the coordinates of the framing.  On a small cube the straight segment from the identity to the
differential, in these coordinates, stays invertible, so the cube has a framed embedding in the
manifold.

## Main results

* `HigherBord.IsSubmanifold.exists_chart`: a chart of a submanifold at a point that inverts
  given coordinates on the tangent space.
* `FactorizationHomology.FramedManifold.exists_emb1_cube_map_eq`: a framed embedding of the cube
  with its centre at a given point.
* `FactorizationHomology.Emb1.nonempty_cube_iff`: a piece has a framed embedding of the cube
  exactly when it has a point.
-/

open Topology Filter
open scoped ContDiff unitInterval

noncomputable section

namespace HigherBord

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- At a point `x` of an `n`-dimensional submanifold `S`, coordinates `φ` on the tangent space are
inverted by the differential at `0` of a chart: a smooth map `h` from a ball to `S` with a
continuous left inverse `L` on an open neighbourhood of `x` in `S`. -/
theorem IsSubmanifold.exists_chart {n : ℕ} {S : Set E} (hS : IsSubmanifold n S) {x : E}
    (hx : x ∈ S) (φ : tangentSpace S x ≃ₗ[ℝ] (Fin n → ℝ)) :
    ∃ (δ : ℝ) (V : Set E) (h : (Fin n → ℝ) → E) (L : E → Fin n → ℝ), 0 < δ ∧ IsOpen V ∧
      Continuous L ∧ ContDiffOn ℝ ∞ h (Metric.ball 0 δ) ∧ h 0 = x ∧
      (∀ y ∈ Metric.ball (0 : Fin n → ℝ) δ, h y ∈ S ∧ h y ∈ V ∧ L (h y) = y ∧
        ∀ v, fderiv ℝ h y v ∈ tangentSpace S (h y)) ∧
      (∀ z ∈ S ∩ V, L z ∈ Metric.ball (0 : Fin n → ℝ) δ → h (L z) = z) ∧
      ∀ v, fderiv ℝ h 0 v = φ.symm v := by
  obtain ⟨c, F, hdim, hF⟩ := hS x hx
  have hT : tangentSpace S x = LinearMap.ker (fderiv ℝ F x : E →ₗ[ℝ] Fin c → ℝ) :=
    tangentSpace_eq_ker hF hx
  obtain ⟨hFd, hsurj, U, hU, hxU, hSU⟩ := hF
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl (tangentSpace S x)
  let P := (tangentSpace S x).projectionOnto q hq
  let Λ : E →L[ℝ] (Fin n → ℝ) := LinearMap.toContinuousLinearMap (φ.toLinearMap.comp P)
  have hΛ : ∀ u : tangentSpace S x, Λ (u : E) = φ u := fun u => by
    change φ (P u) = φ u
    simp [P]
  let Φ : E → (Fin c → ℝ) × (Fin n → ℝ) := fun z => (F z, Λ (z - x))
  have hΦ : ContDiff ℝ ∞ Φ := hFd.prodMk (Λ.contDiff.comp (contDiff_id.sub contDiff_const))
  have hΦ' : ∀ z, HasFDerivAt Φ ((fderiv ℝ F z).prod Λ) z := fun z =>
    ((hFd.differentiable (by simp)) z).hasFDerivAt.prodMk
      (Λ.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const x) |>.congr_fderiv (by ext; simp))
  let D : E →ₗ[ℝ] (Fin c → ℝ) × (Fin n → ℝ) :=
    ((fderiv ℝ F x).prod Λ : E →L[ℝ] (Fin c → ℝ) × (Fin n → ℝ))
  have hinj : Function.Injective D := by
    refine (injective_iff_map_eq_zero D).2 fun v hv => ?_
    obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.1 (show (fderiv ℝ F x v, Λ v) = 0 from hv)
    have hvT : v ∈ tangentSpace S x := by rw [hT]; exact h1
    have h3 : φ ⟨v, hvT⟩ = 0 := (hΛ ⟨v, hvT⟩).symm.trans h2
    exact congrArg Subtype.val (φ.map_eq_zero_iff.1 h3)
  have hfin : Module.finrank ℝ E = Module.finrank ℝ ((Fin c → ℝ) × (Fin n → ℝ)) := by
    simp [← hdim]
  let e : E ≃L[ℝ] (Fin c → ℝ) × (Fin n → ℝ) :=
    (LinearEquiv.ofBijective D
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1 hinj⟩
      ).toContinuousLinearEquiv
  have he : HasFDerivAt Φ (e : E →L[ℝ] (Fin c → ℝ) × (Fin n → ℝ)) x :=
    (hΦ' x).congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
  let Ψ := (hΦ.contDiffAt (x := x)).toOpenPartialHomeomorph Φ he (by simp)
  have hΨ : (Ψ : E → (Fin c → ℝ) × (Fin n → ℝ)) = Φ := rfl
  -- the part where the differential of `Φ` is invertible
  let W : Set E := {z | IsUnit ((e.symm : _ →L[ℝ] E).comp (fderiv ℝ Φ z))}
  have hW : IsOpen W := (Units.isOpen (R := E →L[ℝ] E)).preimage
    (continuous_const.clm_comp (hΦ.continuous_fderiv (by simp)))
  have hxW : x ∈ W := by
    change IsUnit _
    rw [he.fderiv]
    convert isUnit_one
    ext v
    simp
  let V : Set E := Ψ.source ∩ (U ∩ W)
  have hV : IsOpen V := Ψ.open_source.inter (hU.inter hW)
  have hxV : x ∈ V :=
    ⟨(hΦ.contDiffAt (x := x)).mem_toOpenPartialHomeomorph_source he (by simp), hxU, hxW⟩
  have hxF : F x = 0 := by
    have h1 : x ∈ F ⁻¹' {0} ∩ U := hSU ▸ ⟨hx, hxU⟩
    exact h1.1
  have hO : IsOpen (Ψ '' V) := Ψ.isOpen_image_of_subset_source hV fun _ h => h.1
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1
    (hO.preimage (continuous_const.prodMk continuous_id : Continuous fun y : Fin n → ℝ =>
      ((0 : Fin c → ℝ), y))) 0 ⟨x, hxV, by rw [hΨ]; simp [Φ, hxF]⟩
  let h : (Fin n → ℝ) → E := fun y => Ψ.symm (0, y)
  have hh : ∀ y ∈ Metric.ball (0 : Fin n → ℝ) δ, h y ∈ V ∧ Φ (h y) = (0, y) := fun y hy => by
    obtain ⟨z, hz, hzy⟩ := hball hy
    have h1 : h y = z := by
      change Ψ.symm (0, y) = z
      rw [show ((0 : Fin c → ℝ), y) = Ψ z from hzy.symm, Ψ.left_inv hz.1]
    exact h1.symm ▸ ⟨hz, hzy⟩
  have hsmooth : ContDiffOn ℝ ∞ h (Metric.ball 0 δ) := fun y hy => by
    have hy' := hh y hy
    have htgt : ((0 : Fin c → ℝ), y) ∈ Ψ.target := by
      rw [← hy'.2]
      exact Ψ.map_source hy'.1.1
    obtain ⟨u, hu⟩ := hy'.1.2.2
    let g : E ≃L[ℝ] (Fin c → ℝ) × (Fin n → ℝ) :=
      (ContinuousLinearEquiv.unitsEquiv ℝ E u).trans e
    have hg : HasFDerivAt Ψ (g : E →L[ℝ] (Fin c → ℝ) × (Fin n → ℝ)) (h y) := by
      rw [hΨ]
      refine ((hΦ.differentiable (by simp)) (h y)).hasFDerivAt.congr_fderiv ?_
      ext1 v
      have h1 := DFunLike.congr_fun hu v
      change fderiv ℝ Φ (h y) v = e ((u : E →L[ℝ] E) v)
      rw [h1]
      simp
    refine ContDiffAt.contDiffWithinAt ?_
    exact (Ψ.contDiffAt_symm htgt hg (hΨ ▸ hΦ.contDiffAt)).comp y
      (contDiffAt_const.prodMk contDiffAt_id)
  have h0 : h 0 = x := by
    have h1 : Φ x = (0, 0) := by simp [Φ, hxF]
    change Ψ.symm (0, 0) = x
    rw [← h1]
    exact Ψ.left_inv hxV.1
  have hmem : ∀ y ∈ Metric.ball (0 : Fin n → ℝ) δ, h y ∈ S := fun y hy => by
    have h1 : h y ∈ F ⁻¹' {0} ∩ U := ⟨congrArg Prod.fst (hh y hy).2, (hh y hy).1.2.1⟩
    rw [← hSU] at h1
    exact h1.1
  refine ⟨δ, V, h, fun z => Λ (z - x), hδ, hV,
    Λ.continuous.comp (continuous_id.sub continuous_const), hsmooth, h0,
    fun y hy => ⟨hmem y hy, (hh y hy).1, congrArg Prod.snd (hh y hy).2, fun v => ?_⟩,
    fun z hz hz' => ?_, fun v => ?_⟩
  · have hd : HasDerivAt (fun t : ℝ => h (y + t • v)) (fderiv ℝ h y v) 0 := by
      have hl : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
      have hfd : HasFDerivAt h (fderiv ℝ h y) (y + (0 : ℝ) • v) := by
        simpa using ((hsmooth.contDiffAt (Metric.isOpen_ball.mem_nhds hy)).differentiableAt
          (by simp)).hasFDerivAt
      exact hfd.comp_hasDerivAt (0 : ℝ) hl
    refine mem_tangentSpace_of_hasDerivAt hd (by simp) ?_
    filter_upwards [(continuous_const.add (continuous_id.smul continuous_const) :
      Continuous fun t : ℝ => y + t • v).continuousAt.preimage_mem_nhds
        (Metric.isOpen_ball.mem_nhds (by simpa using hy : y + (0 : ℝ) • v ∈ Metric.ball 0 δ))]
      with t ht
    exact hmem _ ht
  · have h1 : z ∈ F ⁻¹' {0} ∩ U := hSU ▸ ⟨hz.1, hz.2.2.1⟩
    change Ψ.symm (0, Λ (z - x)) = z
    rw [show ((0 : Fin c → ℝ), Λ (z - x)) = Φ z from Prod.ext (Eq.symm h1.1) rfl]
    exact Ψ.left_inv hz.2.1
  · have hd : HasFDerivAt h (fderiv ℝ h 0) 0 :=
      ((hsmooth.contDiffAt (Metric.ball_mem_nhds 0 hδ)).differentiableAt (by simp)).hasFDerivAt
    have he0 : HasFDerivAt Φ (e : E →L[ℝ] (Fin c → ℝ) × (Fin n → ℝ)) (h 0) := by
      rw [h0]
      exact he
    have hc := he0.comp (0 : Fin n → ℝ) hd
    have heq : Φ ∘ h =ᶠ[𝓝 0] fun y => ((0 : Fin c → ℝ), y) :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ) fun y hy => (hh y hy).2
    have h1 : e (fderiv ℝ h 0 v) = ((0 : Fin c → ℝ), v) := by
      have h2 := ((hasFDerivAt_const (𝕜 := ℝ) (0 : Fin c → ℝ) (0 : Fin n → ℝ)).prodMk
        (hasFDerivAt_id (𝕜 := ℝ) (0 : Fin n → ℝ))).congr_of_eventuallyEq heq
      exact DFunLike.congr_fun (hc.unique h2) v
    refine e.injective (h1.trans (Prod.ext ?_ ?_).symm)
    · change fderiv ℝ F x ((φ.symm v : E)) = 0
      exact LinearMap.mem_ker.1 (hT.le (φ.symm v).2)
    · exact (hΛ _).trans (φ.apply_symm_apply v)

end HigherBord

namespace FactorizationHomology

variable {n : ℕ}

/-- The cube lies in the unit ball. -/
theorem norm_lt_one_of_mem_cube (y : Cube n) : ‖(y : Fin n → ℝ)‖ < 1 :=
  (pi_norm_lt_iff one_pos).2 fun i => y.2 i

/-- Every framed manifold has, at each of its points, a framed embedding of the cube that sends
the centre to this point. -/
theorem FramedManifold.exists_emb1_cube_map_eq (M : FramedManifold n) (p : M.support) :
    ∃ e : Emb1 (Sum.inl 1 : Piece n) (Sum.inr M),
      e.map ((0 : Fin 1), (⟨0, fun i => by simp⟩ : Cube n)) = p := by
  obtain ⟨r, S, φ, hS, hφ, hG⟩ := M.isFramingGraph
  have hsupp : ∀ q : Inf n, q ∈ M.support → ∃ z : S, q = toInf r n z := fun q hq => by
    obtain ⟨u, w, h⟩ := hq
    rw [hG] at h
    obtain ⟨z, a, hz⟩ := h
    exact ⟨z, congrArg Prod.fst hz⟩
  obtain ⟨x, hx⟩ := hsupp _ p.2
  obtain ⟨δ, V, h, L, hδ, hV, hL, hsm, h0, hh, hinv, hd0⟩ := hS.exists_chart x.2 (φ x)
  let B : Set (Fin n → ℝ) := Metric.ball 0 δ
  let A : B → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := fun y =>
    LinearMap.toContinuousLinearMap ((φ ⟨h y, (hh y y.2).1⟩).toLinearMap.comp
      ((fderiv ℝ h y : (Fin n → ℝ) →ₗ[ℝ] _).codRestrict _ (hh y y.2).2.2.2))
  have hdc : Continuous fun y : B => fderiv ℝ h y :=
    (hsm.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by simp)).domRestrict
  have hA : Continuous A := continuous_clm_apply.2 fun v => by
    let g : B → {q : S × ((Fin r → ℝ) × (Fin n → ℝ)) //
        q.2 ∈ HigherBord.tangentSpace S (q.1 : (Fin r → ℝ) × (Fin n → ℝ))} := fun y =>
      ⟨(⟨h y, (hh y y.2).1⟩, fderiv ℝ h y v), (hh y y.2).2.2.2 v⟩
    have hg : Continuous g := (((hsm.continuousOn.domRestrict).subtype_mk _).prodMk
      (hdc.clm_apply continuous_const)).subtype_mk _
    exact continuous_snd.comp (hφ.continuous.comp hg)
  have hA0 : A ⟨0, Metric.mem_ball_self hδ⟩ = 1 := ContinuousLinearMap.ext fun v => by
    have e : ∀ (z : S) (u : HigherBord.tangentSpace S (z : (Fin r → ℝ) × (Fin n → ℝ))),
        z = x → (u : (Fin r → ℝ) × (Fin n → ℝ)) = (φ x).symm v → φ z u = v := by
      rintro z u rfl hu
      rw [Subtype.ext hu, LinearEquiv.apply_symm_apply]
    exact e _ _ (Subtype.ext h0) (hd0 v)
  obtain ⟨ε₁, hε₁, hsmall⟩ := Metric.continuousAt_iff.1
    (hA.continuousAt (x := ⟨0, Metric.mem_ball_self hδ⟩)) 1 one_pos
  let ε := min (min ε₁ δ) 1
  have hε : 0 < ε := lt_min (lt_min hε₁ hδ) one_pos
  have hεy : ∀ y : Cube n, ‖ε • (y : Fin n → ℝ)‖ < ε := fun y => by
    rw [norm_smul, Real.norm_of_nonneg hε.le]
    exact mul_lt_of_lt_one_right hε (norm_lt_one_of_mem_cube y)
  have hB : ∀ y : Cube n, ε • (y : Fin n → ℝ) ∈ B := fun y =>
    mem_ball_zero_iff.2 ((hεy y).trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  let b : C(Cube n, B) := ⟨fun y => ⟨ε • (y : Fin n → ℝ), hB y⟩,
    (continuous_subtype_val.const_smul ε).subtype_mk _⟩
  have hnorm : ∀ (y : Cube n) (t : I), ‖(t : ℝ) • (1 - A (b y))‖ < 1 := fun y t => by
    have h1 : dist (A (b y)) (A ⟨0, Metric.mem_ball_self hδ⟩) < 1 := hsmall (by
      rw [Subtype.dist_eq, dist_zero_right]
      exact (hεy y).trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    rw [hA0, dist_comm, dist_eq_norm] at h1
    rw [norm_smul, Real.norm_of_nonneg t.2.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) t.2.2) h1
  let u : (Fin 1 × Cube n) × I → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := fun z =>
    (ε ^ (z.2 : ℝ)) • (1 - (z.2 : ℝ) • (1 - A (b z.1.2)))
  have hu : Continuous u := by
    refine ((Real.continuous_const_rpow hε.ne').comp
      (continuous_subtype_val.comp continuous_snd)).smul (continuous_const.sub
        ((continuous_subtype_val.comp continuous_snd).smul (continuous_const.sub
          (hA.comp (b.continuous.comp (continuous_snd.comp continuous_fst))))))
  have hunit : ∀ z, IsUnit (u z) := fun z => by
    have h1 : IsUnit (1 - (z.2 : ℝ) • (1 - A (b z.1.2))) :=
      isUnit_one_sub_of_norm_lt_one (hnorm z.1.2 z.2)
    change IsUnit ((ε ^ (z.2 : ℝ)) • (1 - (z.2 : ℝ) • (1 - A (b z.1.2))))
    exact h1.smul (Units.mk0 _ (Real.rpow_pos_of_pos hε _).ne')
  let γ : C((Fin 1 × Cube n) × I, GLn n) := ⟨fun z => (hunit z).unit,
    Units.isOpenEmbedding_val.isEmbedding.continuous_iff.2 hu⟩
  let f : (Fin n → ℝ) → (Fin r → ℝ) × (Fin n → ℝ) := fun y => h (ε • y)
  have hj : ∀ y : Cube n, toInf r n (f y) ∈ M.support := fun y =>
    ⟨toInf r n (0 : HigherBord.tangentSpace S (f y)), φ ⟨f y, (hh _ (hB y)).1⟩ 0, by
      rw [hG]; exact ⟨⟨f y, (hh _ (hB y)).1⟩, 0, rfl⟩⟩
  have hfc : Continuous fun y : Cube n => f y := hsm.continuousOn.domRestrict.comp b.continuous
  let j : C(Fin 1 × Cube n, M.support) := ⟨fun q => ⟨toInf r n (f q.2), hj q.2⟩,
    ((continuous_toInf r n).comp (hfc.comp continuous_snd)).subtype_mk _⟩
  -- the inverse of the chart
  let tr : M.support → (Fin r → ℝ) × (Fin n → ℝ) := fun q => (fun i => q.1.1 i, q.1.2)
  have htr : Continuous tr := by fun_prop
  have htr' : ∀ (q : M.support) (z : (Fin r → ℝ) × (Fin n → ℝ)), q.1 = toInf r n z → tr q = z :=
    fun q z hq => by
      refine Prod.ext (funext fun i => ?_) ?_
      · change q.1.1 i = z.1 i
        rw [hq]
        simp [toInf, HigherBord.extendZero]
      · change q.1.2 = z.2
        exact congrArg Prod.snd hq
  let g : M.support → Fin n → ℝ := fun q => ε⁻¹ • L (tr q)
  have hg : Continuous g := (hL.comp htr).const_smul ε⁻¹
  have hjg : ∀ y : Cube n, g (j (0, y)) = (y : Fin n → ℝ) := fun y => by
    change ε⁻¹ • L (tr (j (0, y))) = _
    rw [htr' _ (f y) rfl]
    change ε⁻¹ • L (h (ε • (y : Fin n → ℝ))) = _
    rw [(hh _ (hB y)).2.2.1, inv_smul_smul₀ hε.ne']
  have hjoe : IsOpenEmbedding j := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap j.continuous (fun q q' hq => ?_) ?_
    · obtain ⟨c, y⟩ := q
      obtain ⟨c', y'⟩ := q'
      obtain rfl : c = 0 := Subsingleton.elim _ _
      obtain rfl : c' = 0 := Subsingleton.elim _ _
      exact Prod.ext rfl (Subtype.ext ((hjg y).symm.trans ((congrArg g hq).trans (hjg y'))))
    · refine isOpenMap_prod_of_discrete_left.2 fun c => ?_
      obtain rfl : c = 0 := Subsingleton.elim _ _
      intro O hO
      have hO' : IsOpen (Subtype.val '' O : Set (Fin n → ℝ)) :=
        (RectMap.isOpen_cube n).isOpenMap_subtype_val O hO
      have himg : (fun y : Cube n => j (0, y)) '' O =
          tr ⁻¹' V ∩ g ⁻¹' (Subtype.val '' O) := by
        ext q
        constructor
        · rintro ⟨y, hy, rfl⟩
          refine ⟨?_, y, hy, (hjg y).symm⟩
          change tr (j (0, y)) ∈ V
          rw [htr' _ (f y) rfl]
          exact (hh _ (hB y)).2.1
        · rintro ⟨hqV, y, hy, hyq⟩
          refine ⟨y, hy, Subtype.ext ?_⟩
          obtain ⟨z, hz⟩ := hsupp _ q.2
          have htz : tr q = z := htr' q z hz
          have hLz : L z = ε • (y : Fin n → ℝ) := by
            rw [hyq]
            change _ = ε • ε⁻¹ • L (tr q)
            rw [smul_inv_smul₀ hε.ne', htz]
          change toInf r n (h (ε • (y : Fin n → ℝ))) = q.1
          rw [← hLz, hinv z ⟨z.2, htz ▸ hqV⟩ (hLz ▸ hB y), hz]
      rw [himg]
      exact (hV.preimage htr).inter (hO'.preimage hg)
  have hf : ContDiffOn ℝ ∞ f (Cube n) := by
    refine hsm.comp (contDiff_id.const_smul ε).contDiffOn fun y hy => ?_
    exact hB ⟨y, hy⟩
  refine ⟨⟨(j, γ), isEmb1_inl_iff.2 ⟨hjoe, fun z => Units.ext ?_, fun c =>
    ⟨r, f, hf, fun y => ⟨rfl, fun v => ?_⟩⟩⟩⟩, ?_⟩
  · change u (z, 0) = 1
    simp only [u, Set.Icc.coe_zero, Real.rpow_zero]
    module
  · change (toInf r n (f y), toInf r n (fderiv ℝ f y v), u ((c, y), 1) v) ∈ M.graph
    rw [hG]
    have hfd : fderiv ℝ f y v = fderiv ℝ h (ε • (y : Fin n → ℝ)) (ε • v) := by
      have h1 := (((hsm.contDiffAt (Metric.isOpen_ball.mem_nhds (hB y))).differentiableAt
        (by simp)).hasFDerivAt).comp (y : Fin n → ℝ) ((hasFDerivAt_id (y : Fin n → ℝ)).const_smul ε)
      rw [(show HasFDerivAt f _ (y : Fin n → ℝ) from h1).fderiv]
      simp
    refine ⟨⟨f y, (hh _ (hB y)).1⟩, ⟨fderiv ℝ f y v, hfd ▸ (hh _ (hB y)).2.2.2 _⟩,
      Prod.ext rfl (Prod.ext rfl ?_)⟩
    have h2 : u ((c, y), 1) v = A (b y) (ε • v) := by
      simp [u]
    rw [h2]
    exact congrArg (φ ⟨f y, (hh _ (hB y)).1⟩) (Subtype.ext hfd.symm)
  · refine Subtype.ext (Eq.trans ?_ hx.symm)
    change toInf r n (h (ε • (0 : Fin n → ℝ))) = _
    rw [smul_zero, h0]

/-- Every framed manifold has a framed embedding of the cube around each of its points. -/
theorem FramedManifold.nonempty_emb1_cube (M : FramedManifold n) (p : M.support) :
    Nonempty (Emb1 (Sum.inl 1 : Piece n) (Sum.inr M)) :=
  ⟨(M.exists_emb1_cube_map_eq p).choose⟩

namespace Emb1

/-- The embedding of the cube in a union of `k` cubes as the cube with the number `c`. -/
def inclCube {k : ℕ} (c : Fin k) : Emb1 (Sum.inl 1 : Piece n) (Sum.inl k) :=
  ⟨((⟨fun p => (c, p.2), continuous_const.prodMk continuous_snd⟩ :
      C(Fin 1 × Cube n, Fin k × Cube n)), 1),
    (isRectPair_iff.2 ⟨fun p q h => Prod.ext (Subsingleton.elim _ _) (Prod.mk.inj h).2,
      fun _ => ⟨c, RectMap.one, fun y => ⟨by simp [RectMap.apply_one],
        fun t => (RectMap.twist_one _).symm⟩⟩⟩ : IsRectPair _ _).isEmb1⟩

/-- A piece has a framed embedding of the cube exactly when it has a point. -/
theorem nonempty_cube_iff (Q : Piece n) :
    Nonempty (Emb1 (Sum.inl 1 : Piece n) Q) ↔ Nonempty Q.pts := by
  refine ⟨fun ⟨e⟩ => ⟨e.map ((0 : Fin 1), ⟨0, fun i => by simp⟩)⟩, fun ⟨p⟩ => ?_⟩
  rcases Q with k | M
  · exact ⟨inclCube p.1⟩
  · exact M.nonempty_emb1_cube p

end Emb1

end FactorizationHomology
