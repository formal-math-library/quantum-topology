/-
Slices of opposite arcs on the vacuum circle of a finite net.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusionDefectVacuum.Compression
import Canon.Lemmas.ConformalNet.Dual.FourArcs
import Canon.Lemmas.ConformalNet.Dual.CircleSplit
import Canon.Lemmas.ConformalNet.Dual.CircleCyclic
import Canon.Lemmas.VonNeumann.NormalHom.Kernel
import Canon.Lemmas.VonNeumann.SpatialTensor.Slice
import Canon.Lemmas.VonNeumann.CentralCorner.SpatialTensor

/-!
# Slices of opposite arcs on the vacuum circle of a finite net

Two separated arcs represent their spatial tensor product, the kernel being cut out by a central
projection, so a vector that separates the second arc gives a faithful slice onto the first, made
unital because the centre of a finite net is finite-dimensional. After the expectation of finite
index of four arcs it maps the commutant of two opposite arcs onto a single arc, by a family of
operators of the complementary arc.

## Main results

* `FieldTheoryResults.ConformalNets.exists_arc_slice`: the slice of two separated arcs.
* `FieldTheoryResults.ConformalNets.exists_circleSlice`: from the commutant of two opposite arcs.
-/

open Set VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet
open scoped InnerProductSpace

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

variable {A : Net}

/-- A positive injective central element of a finite net is scaled to one by a central element. -/
theorem exists_central_scaling (hf : A.IsFinite) {L : Interval} (c : (A.alg L).Elements)
    (hc : ∀ x, Commute c x)
    (hpos : ∀ q : (A.alg L).Elements, q ≠ 0 → ∃ h : (A.alg L).space, ∃ r : ℝ,
      0 < r ∧ ⟪q.1 h, c.1 (q.1 h)⟫_ℂ = r) :
    ∃ d : (A.alg L).Elements, (∀ x, Commute d x) ∧ star d = d ∧ d * c * d = 1 := by
  obtain ⟨n, P, hμ, ho, hone⟩ := hf.exists_centralFamily
  have hk : ∀ i, ∃ k : ℂ, c * (P i).proj L = k • (P i).proj L := fun i => by
    obtain ⟨k, hk⟩ := ((hμ i).2 L).inter_commutant.subset
      ⟨((P i).projection L c).2, show ((P i).projection L c).1 ∈ _ from
        mem_commutant_iff.2 fun g hg => by
          obtain ⟨y, hy⟩ := (P i).projection_surjective L ⟨g, hg⟩
          have h := congrArg (fun z => ((P i).projection L z).1) (hc y).eq.symm
          rw [map_mul, map_mul, hy] at h
          exact h⟩
    have hk' : (P i).projection L c = k • 1 :=
      (Subtype.ext hk.symm).trans (Algebra.algebraMap_eq_smul_one k)
    refine ⟨k, ?_⟩
    rw [← (P i).extend_projection, hk', map_smul, ← map_one ((P i).projection L),
      (P i).extend_projection, one_mul]
  choose k hk using hk
  have hμ' : ∀ i, ∃ m : ℝ, ((m : ℂ) * m * k i) • (P i).proj L = (P i).proj L := fun i => by
    rcases eq_or_ne ((P i).proj L) 0 with h0 | h0
    · exact ⟨0, by rw [h0, smul_zero]⟩
    obtain ⟨h, r, hr, he⟩ := hpos _ h0
    set u := ((P i).proj L).1 h
    have hu : c.1 u = k i • u := DFunLike.congr_fun (congrArg Subtype.val (hk i)) h
    rw [hu, inner_smul_right, inner_self_eq_norm_sq_to_K] at he
    have hu0 : ‖u‖ ≠ 0 := fun h0 => by
      rw [h0] at he
      simp only [Complex.ofReal_zero, Complex.coe_algebraMap] at he
      simp at he
      exact hr.ne (by exact_mod_cast he)
    refine ⟨‖u‖ / Real.sqrt r, ?_⟩
    have : ((‖u‖ / Real.sqrt r : ℝ) : ℂ) * (‖u‖ / Real.sqrt r : ℝ) * k i = 1 := by
      rw [← Complex.ofReal_mul, div_mul_div_comm, Real.mul_self_sqrt hr.le, Complex.ofReal_div,
        Complex.ofReal_mul, div_mul_eq_mul_div, div_eq_one_iff_eq (by exact_mod_cast hr.ne'),
        ← he]
      simp only [Complex.coe_algebraMap]
      ring
    rw [this, one_smul]
  choose m hm using hμ'
  have hpp : ∀ i j, (P i).proj L * (P j).proj L = if i = j then (P j).proj L else 0 := fun i j => by
    split_ifs with h
    · rw [h]; exact ((P j).isStarProjection L).isIdempotentElem.eq
    · exact ho i j h L
  refine ⟨∑ i, (m i : ℂ) • (P i).proj L,
    fun x => Commute.sum_left _ _ _ fun i _ => ((P i).commute L x).smul_left _, ?_, ?_⟩
  · rw [star_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [star_smul, ((P i).isStarProjection L).isSelfAdjoint.star_eq]
      simp
  · rw [(hc _).symm.eq, mul_assoc, Finset.sum_mul, Finset.mul_sum, ← hone L]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_eq_single i]
    · rw [smul_mul_smul_comm, hpp, if_pos rfl, mul_smul_comm, hk, smul_smul]
      exact hm i
    · intro j _ hj
      rw [smul_mul_smul_comm, hpp, if_neg hj.symm, smul_zero, mul_zero]
    · exact fun h => absurd (Finset.mem_univ i) h

/-- A normal representation is resolved by the part of the space on which it is faithful: the
family intertwines it and compresses it to the product with the kernel projection. -/
theorem exists_compresses_rep {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {M : VonNeumannAlgebra H} (f : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K))
    (hf : IsNormalMap fun x => f x) :
    ∃ (z : M.toStarSubalgebra) (κ : Type) (U : κ → (H →L[ℂ] K)), IsStarProjection z ∧
      (∀ x, Commute x z) ∧ f z = 1 ∧ (∀ x, f x = 0 ↔ x * z = 0) ∧
      (∀ (k : κ) (x : M.toStarSubalgebra), U k ∘L (x : H →L[ℂ] H) = f x ∘L U k) ∧
      ∀ x, Compresses U (f x) ((x * z : M.toStarSubalgebra) : H →L[ℂ] H) := by
  obtain ⟨z, hz, hzc, hfz, hker, -⟩ := IsNormalMap.exists_central_projection_ker f hf
  have hzT : (z : H →L[ℂ] H) ∈ centreAlgebra M := (mem_centreAlgebra M).2 ⟨z.2,
    mem_commutant_iff.2 fun g hg => congrArg Subtype.val (hzc ⟨g, hg⟩).eq⟩
  have hzp : IsStarProjection (z : H →L[ℂ] H) :=
    ⟨congrArg Subtype.val hz.isIdempotentElem.eq, congrArg Subtype.val hz.isSelfAdjoint.star_eq⟩
  obtain ⟨fz, hfzy⟩ : ∃ fz : (centralCorner hzT).toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K),
      ∀ y, fz y = f (cornerExtend hzT hzp y) :=
    ⟨compExtend f (cornerExtend hzT hzp) (map_add _) (map_smul _) (cornerExtend_map_mul hzT hzp)
      (cornerExtend_star hzT hzp) (by rw [cornerExtend_one]; exact hfz),
      fun y => compExtend_apply f (cornerExtend hzT hzp) _ _ _ _ _ y⟩
  have hfzn : IsNormalMap fun y => fz y := by
    simp only [hfzy]
    exact IsNormalMap.comp_map (f := fun a : M.toStarSubalgebra => f a) hf
      (φ := fun y => cornerExtend hzT hzp y) (isNormalMap_cornerExtend hzT hzp)
  have hfzi : Function.Injective fz := (injective_iff_map_eq_zero _).2 fun y hy => by
    have h : cornerExtend hzT hzp y = 0 :=
      (cornerExtend_mul_centralElement hzT hzp y).symm.trans
        ((hker _).1 ((hfzy y).symm.trans hy))
    exact (cornerMap_cornerExtend hzT hzp y).symm.trans
      ((congrArg (cornerMap hzT) h).trans (_root_.map_zero (cornerMap hzT)))
  have hft : ∀ x, fz (cornerMap hzT x) = f x := fun x => by
    rw [hfzy, show cornerExtend hzT hzp (cornerMap hzT x) = x * z from
      Subtype.ext (cornerExtend_cornerMap hzT hzp x), map_mul, hfz, mul_one]
  obtain ⟨κ, U, hU, hUi⟩ := exists_resolution (centralCorner hzT).toStarSubalgebra.subtype
    (isNormalMap_subtype _) fz hfzn hfzi
  let π : H →L[ℂ] fixedSpace (z : H →L[ℂ] H) := (fixedSpace _).subtypeL.adjoint
  refine ⟨z, κ, fun k => U k ∘L π, hz, hzc, hfz, hker,
    fun k x => ContinuousLinearMap.ext fun v => ?_, fun x => ?_⟩
  · refine Eq.trans ?_ (congrArg (fun T : K →L[ℂ] K => T (U k (π v))) (hft x))
    refine (congrArg (U k) (Subtype.ext ?_)).trans (DFunLike.congr_fun (hUi k _) (π v))
    show (((fixedSpace (z : H →L[ℂ] H)).subtypeL.adjoint ((x : H →L[ℂ] H) v)) : H) =
      (x : H →L[ℂ] H) (((fixedSpace (z : H →L[ℂ] H)).subtypeL.adjoint v) : H)
    rw [Submodule.adjoint_subtypeL, Submodule.coe_orthogonalProjectionOnto_apply,
      Submodule.coe_orthogonalProjectionOnto_apply, starProjection_fixedSpace hzp]
    exact DFunLike.congr_fun (congrArg Subtype.val (hzc x).eq.symm) v
  · have hxz : ((x * z : M.toStarSubalgebra) : H →L[ℂ] H) =
        cornerExtend hzT hzp (cornerMap hzT x) := (cornerExtend_cornerMap hzT hzp x).symm
    have hπ : ContinuousLinearMap.adjoint π ∘L (cornerMap hzT x).1 ∘L π =
        ((x * z : M.toStarSubalgebra) : H →L[ℂ] H) :=
      ((congrArg (fun S => S ∘L (cornerMap hzT x).1 ∘L π)
        (ContinuousLinearMap.adjoint_adjoint (fixedSpace (z : H →L[ℂ] H)).subtypeL)).trans
          (coe_cornerExtend_apply hzT hzp (cornerMap hzT x)).symm).trans hxz.symm
    have h₁ : Compresses U (fz (cornerMap hzT x)) (cornerMap hzT x).1 :=
      hU.compresses fun k => hUi k (cornerMap hzT x)
    have h := Compresses.comp_single (D := H) (E := fixedSpace (z : H →L[ℂ] H)) h₁ π
    exact (congrArg₂ (Compresses fun k => U k ∘L π) (hft x) hπ).mp h

section Vector

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}

/-- What two-sided multiplication by a unit kills is zero. -/
theorem eq_zero_of_mul_mul {R : Type} [Ring R] {d c y : R} (hd : d * c * d = 1)
    (hy : d * y * d = 0) : y = 0 :=
  calc y = d * c * d * y * (d * c * d) := by rw [hd, one_mul, mul_one]
    _ = d * c * (d * y * d) * (c * d) := by simp only [mul_assoc]
    _ = 0 := by rw [hy, mul_zero, zero_mul]

/-- The square of a multiple of a central projection. -/
theorem star_mul_mul_of_isStarProjection {R : Type} [Semiring R] [StarRing R] {z : R}
    (hz : IsStarProjection z) (hc : ∀ x, Commute x z) (x : R) :
    star (x * z) * (x * z) = star x * x * z := by
  rw [star_mul, hz.isSelfAdjoint.star_eq, mul_assoc, ← mul_assoc (star x) x z,
    ← (hc (star x * x * z)).eq, mul_assoc _ z z, hz.isIdempotentElem.eq]

/-- The inclusion of `H` by a vector intertwines the first factor. -/
theorem adjoint_flip_tensorCLM_leftFactor (Ω : K) (a : M.toStarSubalgebra)
    (v : HilbertTensor H K) :
    ContinuousLinearMap.adjoint (tensorCLM.flip Ω) ((leftFactor N a).1 v) =
      (a : H →L[ℂ] H) (ContinuousLinearMap.adjoint (tensorCLM.flip Ω) v) := by
  refine ext_inner_left ℂ fun w => ?_
  have hs : star (leftFactor N a).1 = (leftFactor N (star a)).1 := by
    show star (leftAmp a.1) = leftAmp (star a.1)
    rw [leftAmp_eq_map, star_map, star_one, ← leftAmp_eq_map]
  rw [ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.star_eq_adjoint, hs, ← ContinuousLinearMap.adjoint_inner_left a.1,
    ContinuousLinearMap.adjoint_inner_right]
  exact congrArg (⟪·, v⟫_ℂ) (leftAmp_tensorVector (star a.1) w Ω)

/-- **A separating vector slices a representation of a tensor product onto the first factor**:
unitally once positive injective central elements are scaled to one, and faithfully. -/
theorem exists_slice_of_dense (ρ : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K))
    (hρ : IsNormalMap fun x => ρ x) (hρi : Function.Injective ρ)
    (f : (spatialTensor M N).toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K)) (hf : IsNormalMap fun x => f x)
    (hfl : ∀ a, f (leftFactor N a) = ρ a) {Ω : K}
    (hΩ : Dense ((fun b : K →L[ℂ] K => b Ω) '' (N.commutant : Set (K →L[ℂ] K))))
    (hscale : ∀ c : M.toStarSubalgebra, (∀ x, Commute c x) → (∀ e : M.toStarSubalgebra, e ≠ 0 →
      ∃ h : H, ∃ r : ℝ, 0 < r ∧ ⟪e.1 h, c.1 (e.1 h)⟫_ℂ = r) →
        ∃ d, (∀ x, Commute d x) ∧ star d = d ∧ d * c * d = 1) :
    ∃ (κ : Type) (S : κ → (K →L[ℂ] K)), (∀ k a, ρ a ∘L S k = S k ∘L ρ a) ∧ Compresses S 1 1 ∧
      (∀ x, ∃ y, Compresses S (f x) (ρ y)) ∧ ∀ x, (∀ k, f x ∘L S k = 0) → f x = 0 := by
  obtain ⟨z, κ, U, hz, hzc, hfz, hker, hUi, hUx⟩ := exists_compresses_rep f hf
  have hzp : IsStarProjection z.1 :=
    ⟨congrArg Subtype.val hz.isIdempotentElem.eq, congrArg Subtype.val hz.isSelfAdjoint.star_eq⟩
  obtain ⟨ι, T, hT, hTi⟩ := exists_resolution ρ hρ M.toStarSubalgebra.subtype
    (isNormalMap_subtype _) Subtype.val_injective
  let W : H →L[ℂ] HilbertTensor H K := tensorCLM.flip Ω
  have hWl : ∀ (a : M.toStarSubalgebra) h, (leftFactor N a).1 (W h) = W (a.1 h) := fun a h =>
    leftAmp_tensorVector a.1 h Ω
  have hsep : ∀ x : (spatialTensor M N).toStarSubalgebra,
      (∀ h, (x * z).1 (W h) = 0) → f x = 0 := fun x hx => by
    refine (hker x).2 (Subtype.ext (HilbertTensor.ext fun h v => ?_))
    refine congrFun (Continuous.ext_on hΩ
      (f := fun v => (x * z).1 (tensorVector h v)) (g := fun _ => 0)
      ((x * z).1.continuous.comp (tensorCLM h).continuous) continuous_const ?_) v
    rintro _ ⟨b, hb, rfl⟩
    have e := DFunLike.congr_fun (mem_commutant_iff.1
      (map_mem_commutant_spatialTensor (M := M) (N := N) (one_mem M.commutant) hb) _ (x * z).2)
      (tensorVector h Ω)
    simp only [mul_apply_eq_comp, map_tensorVector, one_apply_eq_self] at e
    show (x * z).1 (tensorVector h (b Ω)) = 0
    exact e.trans ((congrArg _ (hx h)).trans (map_zero _))
  let σ : (spatialTensor M N).toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra := leftSliceHom M N Ω Ω
  have hc : ∀ a, Commute (σ z) a := fun a => Subtype.ext <| ContinuousLinearMap.ext fun h => by
    show ContinuousLinearMap.adjoint W (z.1 (W (a.1 h))) =
      a.1 (ContinuousLinearMap.adjoint W (z.1 (W h)))
    rw [← hWl a h, ← adjoint_flip_tensorCLM_leftFactor (N := N) Ω a]
    exact congrArg (ContinuousLinearMap.adjoint W)
      (DFunLike.congr_fun (congrArg Subtype.val (hzc (leftFactor N a)).eq.symm) (W h))
  have hnorm : ∀ h, ⟪h, (σ z).1 h⟫_ℂ = (‖z.1 (W h)‖ ^ 2 : ℝ) := fun h => by
    show ⟪h, ContinuousLinearMap.adjoint W (z.1 (W h))⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_right, Complex.ofReal_pow,
      show ⟪W h, z.1 (W h)⟫_ℂ = ⟪W h, z.1 (z.1 (W h))⟫_ℂ from
        congrArg (fun T => ⟪W h, T (W h)⟫_ℂ) hzp.isIdempotentElem.eq.symm,
      ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      hzp.isSelfAdjoint.star_eq]
    exact inner_self_eq_norm_sq_to_K _
  obtain ⟨d, hd, hds, hdz⟩ := hscale (σ z) hc fun e he => by
    by_contra hne
    push Not at hne
    refine he (hρi ((?_ : ρ e = 0).trans (map_zero _).symm))
    rw [← hfl e]
    refine hsep (leftFactor N e) fun h => ?_
    have h0 : z.1 (W (e.1 h)) = 0 := by
      by_contra h0
      exact hne h _ (by positivity) (hnorm _)
    rw [← hWl e h] at h0
    exact (DFunLike.congr_fun (congrArg Subtype.val (hzc (leftFactor N e)).eq) (W h)).trans h0
  let D := ρ d
  have hDs : ContinuousLinearMap.adjoint D = D := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← StarHomClass.map_star, hds]
  have hT' : ∀ y : M.toStarSubalgebra,
      Compresses (fun k : ι => T k ∘L D) y.1 (ρ (d * y * d)) := fun y => by
    have h : Compresses (fun k : ι => T k ∘L D) y.1 _ :=
      (hT.compresses fun k => hTi k y).comp_single D
    rw [hDs] at h
    rw [map_mul, map_mul, mul_assoc]
    exact h
  have hU' : ∀ x, Compresses (fun k : κ => U k ∘L W) (f x) (σ (x * z)).1 :=
    fun x => (hUx x).comp_single W
  have hS : ∀ x, Compresses (fun k : ι × κ => (U k.2 ∘L W) ∘L T k.1 ∘L D)
      (f x) (ρ (d * σ (x * z) * d)) := fun x => by
    have h := hU' 1
    rw [map_one, one_mul] at h
    have h₄ := Compresses.comp (E := H) (hU' x) h (hT' (σ (x * z))) (hT' (σ z))
    exact h₄
  refine ⟨ι × κ, fun k => (U k.2 ∘L W) ∘L T k.1 ∘L D, fun k a => ?_, ?_,
    fun x => ⟨_, hS x⟩, fun x hk => hsep x fun h => ?_⟩
  · refine ContinuousLinearMap.ext fun v => ?_
    show ρ a (U k.2 (W (T k.1 (D v)))) = U k.2 (W (T k.1 (D (ρ a v))))
    have hD : D (ρ a v) = ρ a (D v) := DFunLike.congr_fun ((hd a).map ρ).eq v
    rw [hD, show T k.1 (ρ a (D v)) = a.1 (T k.1 (D v)) from
      DFunLike.congr_fun (hTi k.1 a) (D v), ← hWl, ← hfl a]
    exact (DFunLike.congr_fun (hUi k.2 (leftFactor N a)) _).symm
  · have h := hS 1
    rwa [map_one, one_mul, hdz, map_one] at h
  · have h0 : ρ (d * σ (star x * x * z) * d) = 0 := ContinuousLinearMap.ext fun u => by
      refine (hS (star x * x)).eq_zero fun k => ?_
      rw [map_mul, mul_apply_eq_comp]
      exact (congrArg _ (DFunLike.congr_fun (hk k) u)).trans (map_zero _)
    have h0' := hρi (h0.trans (map_zero _).symm)
    have hσ0 : σ (star x * x * z) = 0 := eq_zero_of_mul_mul hdz h0'
    refine (inner_self_eq_zero (𝕜 := ℂ)).1 ?_
    have hzz : star (x * z) * (x * z) = star x * x * z :=
      star_mul_mul_of_isStarProjection hz hzc x
    calc ⟪(x * z).1 (W h), (x * z).1 (W h)⟫_ℂ
        = ⟪W h, (star (x * z) * (x * z)).1 (W h)⟫_ℂ := by
          show _ = ⟪W h, star (x * z).1 ((x * z).1 (W h))⟫_ℂ
          rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      _ = ⟪h, (σ (star x * x * z)).1 h⟫_ℂ := by
          rw [hzz]
          exact (inner_leftSlice Ω Ω _ h h).symm
      _ = 0 := by simp [hσ0]

end Vector

section Slice

variable {C : Net.CircleRep A}

/-- **The slice of two separated arcs onto the first**, by operators commuting with it: unital,
faithful, with values in the first arc. -/
theorem exists_arc_slice (hC : C.IsVacuum) (hA : A.IsConformal) (hf : A.IsFinite) {p q r s : ℝ}
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (hsp : s < p + 4) (h₁ : q - p < 4) (h₃ : s - r < 4) :
    ∃ (κ : Type) (S : κ → (C.space →L[ℂ] C.space)),
      (∀ k, S k ∈ (C.algebra ⟨p, q, hpq⟩ h₁).commutant) ∧ Compresses S 1 1 ∧
      (∀ x ∈ C.twoArcs ⟨p, q, hpq⟩ ⟨r, s, hrs⟩ h₁ h₃,
        ∃ y ∈ C.algebra ⟨p, q, hpq⟩ h₁, Compresses S x y) ∧
      ∀ x ∈ C.twoArcs ⟨p, q, hpq⟩ ⟨r, s, hrs⟩ h₁ h₃, (∀ k, x ∘L S k = 0) → x = 0 := by
  obtain ⟨t, ht₁, ht₂, ht₀⟩ : ∃ t : ℝ, q + t < r ∧ s < p - t + 4 ∧ 0 < t :=
    ⟨min (r - q) (p + 4 - s) / 2, by linarith [min_le_left (r - q) (p + 4 - s)],
      by linarith [min_le_right (r - q) (p + 4 - s)],
      half_pos (lt_min (sub_pos.2 hqr) (sub_pos.2 hsp))⟩
  let Kb : Interval := ⟨p - t, q + t, by linarith⟩
  have hKb : Kb.hi - Kb.lo < 4 := by show q + t - (p - t) < 4; linarith
  let L : Interval := ⟨p, q, hpq⟩
  let J : Interval := ⟨r, s, hrs⟩
  obtain ⟨f, hf₀, hfl, hfr⟩ := C.exists_rep_tensor_commutant hA hC C (M := C.algebra J h₃)
    (L := L) (K := Kb) h₁ hKb (show p - t < p by linarith) (show q < q + t by linarith)
    fun m hm x => (mem_commutant_iff.1 (C.algebra_le_commutant hKb h₃ ht₁.le ht₂.le hm) _
      (C.act_mem_algebra Kb hKb x)).symm
  let J' : Interval := ⟨s, r + 4, by linarith⟩
  have hJ' : J'.hi - J'.lo < 4 := by show r + 4 - s < 4; linarith
  obtain ⟨Ω, hΩ, -⟩ := hC.exists_cyclic hA hf hJ' hJ'
  obtain ⟨κ, S, hS, hS1, hSx, hSi⟩ := exists_slice_of_dense (C.act L h₁) (C.act_normal L h₁)
    (hC.act_injective hA L h₁) f hf₀ hfl (Ω := Ω)
    (by rw [hC.commutant_algebra hA (J := J) (K := J') h₃ hJ' rfl rfl]; exact hΩ)
    (exists_central_scaling hf)
  have hrange : ∀ x ∈ C.twoArcs L J h₁ h₃, ∃ a, f a = x := fun x hx => by
    refine IsNormalMap.mem_range.1 ((generated_le (M := IsNormalMap.range f hf₀) ?_) hx)
    rintro _ (h | h)
    · obtain ⟨a, rfl⟩ := IsNormalMap.mem_range.1 h
      exact IsNormalMap.mem_range.2 ⟨_, hfl a⟩
    · exact IsNormalMap.mem_range.2 ⟨_, hfr ⟨_, h⟩⟩
  refine ⟨κ, S, fun k => mem_commutant_iff.2 fun g hg => ?_, hS1, fun x hx => ?_, fun x hx hk => ?_⟩
  · obtain ⟨a, rfl⟩ := IsNormalMap.mem_range.1 hg
    exact hS k a
  · obtain ⟨a, rfl⟩ := hrange x hx
    obtain ⟨y, hy⟩ := hSx a
    exact ⟨_, C.act_mem_algebra L h₁ y, hy⟩
  · obtain ⟨a, rfl⟩ := hrange x hx
    exact hSi a hk

/-- **The slice of the commutant of two opposite arcs onto one arc**, by a family of operators of
the complementary arc: unital, with values in the arc, and faithful. -/
theorem exists_circleSlice (hC : C.IsVacuum) (hA : A.IsConformal) (hf : A.IsFinite) {p q r s : ℝ}
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (hsp : s < p + 4) (h₁ : q - p < 4) (h₂ : r - q < 4)
    (h₃ : s - r < 4) (h₄ : p + 4 - s < 4) (h₅ : p + 4 - q < 4) :
    ∃ (κ : Type) (R : κ → (C.space →L[ℂ] C.space)),
      (∀ k, R k ∈ C.algebra ⟨q, p + 4, by linarith⟩ h₅) ∧
      (∀ v, HasSum (fun k => ‖R k v‖ ^ 2) (‖v‖ ^ 2)) ∧
      ∀ g ∈ (C.twoArcs ⟨q, r, hqr⟩ ⟨s, p + 4, hsp⟩ h₂ h₄).commutant,
        (∃ y ∈ C.algebra ⟨p, q, hpq⟩ h₁, Compresses R g y) ∧
          ((∀ k, g ∘L R k = 0) → g = 0) := by
  obtain ⟨n, e, b, he, hb⟩ := hC.exists_quasiBasis_fourArcs hA hf hpq hqr hrs hsp h₁ h₂ h₃ h₄
  obtain ⟨κ, S, hS, hS1, hSx, hSi⟩ := exists_arc_slice hC hA hf hpq hqr hrs hsp h₁ h₃
  obtain ⟨ι, T, hT, hTx⟩ := exists_compresses_expectation he hb
  have hT1 : Compresses T 1 1 := by simpa [he.map_of_mem (one_mem _)] using hTx 1 (one_mem _)
  refine ⟨κ × ι, fun k => T k.2 ∘L S k.1, fun k => ?_, fun v => ?_,
    fun g hg => ⟨?_, fun h => ?_⟩⟩
  · rw [← hC.commutant_algebra hA (J := ⟨p, q, hpq⟩) h₁ h₅ rfl rfl]
    exact mul_mem (mem_commutant_iff.2 fun a ha =>
      mem_commutant_iff.1 (hT k.2) a (subset_generated _ (Or.inl ha))) (hS k.1)
  · have h := (hT1.comp hT1 hS1 hS1).hasSum_norm_sq v
    rw [one_apply_eq_self] at h
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    exact h
  · obtain ⟨y, hy, hSy⟩ := hSx (e g) (he.map_mem hg)
    exact ⟨y, hy, (hTx g hg).comp hT1 hSy hS1⟩
  · have h0 : ∀ j, e (star (b j) * g) = 0 := fun j => hSi _
      (he.map_mem (mul_mem (star_mem (hb.mem j)) hg)) fun k => ContinuousLinearMap.ext fun u => by
        refine (hTx _ (mul_mem (star_mem (hb.mem j)) hg)).eq_zero fun i => ?_
        rw [mul_apply_eq_comp]
        exact (congrArg _ (DFunLike.congr_fun (h (k, i)) u)).trans (map_zero _)
    rw [← hb.expansion hg]
    simp [h0]

end Slice

end FieldTheoryResults.ConformalNets
