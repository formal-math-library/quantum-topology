/-
The winding numbers of a field cut off from the singular field of the triangulated torus.
-/
import Canon.Lemmas.EulerStructure.TorusDisplacement
import Canon.Lemmas.EulerStructure.TorusGridIndex
import Canon.Lemmas.EulerStructure.TurnsCut

/-!
# Winding numbers of fields cut off from the singular field of the triangulated torus

Let a ball of the torus carry an Euler chain through the barycentres of the grid, and let a field
without zeros agree outside the ball with the singular field of the triangulation.  Its winding
numbers are then, up to constants of the triangulation, the displacement of the chain, turned by
a right angle.

## Main results

* `Manifold.exists_barycentre_of_torusGridSingularCoeff_eq_zero`: the singular field vanishes
  only at barycentres.
* `SmoothEulerStructure.hasTurns_unique_of_homologous`: homologous fields make the same turns
  along a loop which misses a point.
* `Manifold.exists_winding_eq_displacement`: the winding numbers and the displacement.
-/

open scoped Manifold
open Set Metric Topology Topology.CWComplex AlgebraicTopology AbstractSimplicialComplex

noncomputable section

namespace SmoothEulerStructure

open Manifold Manifold.FlatTorus

/-- Homologous fields of the torus make the same turns along a loop which misses a point. -/
theorem hasTurns_unique_of_homologous {a b : (q : FlatTorus 2) → TangentSpace (𝓡 2) q}
    (h : Homologous (𝓡 2) a b) {γ : ℝ → FlatTorus 2} (hγ : Continuous γ)
    (hper : ∀ t, γ (t + 1) = γ t) {p : FlatTorus 2} (hp : ∀ t, γ t ≠ p) {m k : ℤ}
    (hm : HasTurns (fun t => planeComplex (a (γ t))) m)
    (hk : HasTurns (fun t => planeComplex (b (γ t))) k) : m = k := by
  obtain ⟨F, hF, hF', hF''⟩ := h p
  have hmem : ∀ s, γ s ∈ connectedComponent p \ {p} :=
    fun s => ⟨by rw [connectedComponent_flatTorus]; trivial, hp s⟩
  let Fv : ℝ → FlatTorus 2 → EuclideanSpace ℝ (Fin 2) := fun t y => F t y
  have hFv : ContinuousOn (fun q : ℝ × ℝ => Fv q.1 (γ q.2)) (Icc 0 1 ×ˢ univ) := by
    have h1 : ContinuousOn (fun q : ℝ × ℝ =>
        (⟨γ q.2, F q.1 (γ q.2)⟩ : TangentBundle (𝓡 2) (FlatTorus 2))) (Icc 0 1 ×ˢ univ) :=
      hF.comp (f := fun q : ℝ × ℝ => (q.1, γ q.2)) (by fun_prop) (fun q hq => ⟨hq.1, hmem q.2⟩)
    exact continuous_tangentBundle_snd.comp_continuousOn h1
  have hFv0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, Fv t (γ s) ≠ 0 :=
    fun t ht s => (hF' t ht (γ s) (hmem s)).1
  let G : C(unitInterval × unitInterval, {z : ℂ // z ≠ 0}) :=
    ⟨fun q => ⟨planeComplex (Fv q.1 (γ q.2)), planeComplex_ne_zero (hFv0 q.1 q.1.2 q.2)⟩,
      (continuous_planeComplex.comp (hFv.comp_continuous
        (f := fun q : unitInterval × unitInterval => ((q.1 : ℝ), (q.2 : ℝ))) (by fun_prop)
        (fun q => ⟨q.1.2, mem_univ _⟩))).subtype_mk _⟩
  have hloop : ∀ t : unitInterval, G (t, 0) = G (t, 1) := by
    intro t
    apply Subtype.ext
    show planeComplex (Fv t (γ ((0 : unitInterval) : ℝ))) =
      planeComplex (Fv t (γ ((1 : unitInterval) : ℝ)))
    rw [Set.Icc.coe_zero, Set.Icc.coe_one, ← hper 0, zero_add]
  obtain ⟨ℓ, hℓc, hℓ, hℓp⟩ := hm
  obtain ⟨ℓ', hℓc', hℓ', hℓp'⟩ := hk
  have key := lift_sub_eq_of_loops G hloop ⟨fun s => ℓ s, hℓc.comp continuous_subtype_val⟩
    ⟨fun s => ℓ' s, hℓc'.comp continuous_subtype_val⟩
    (fun s => (hℓ s).trans (congrArg planeComplex (hF'' (γ s) (hmem s)).1.symm))
    (fun s => (hℓ' s).trans (congrArg planeComplex (hF'' (γ s) (hmem s)).2.symm))
  simp only [ContinuousMap.coe_mk, Set.Icc.coe_zero, Set.Icc.coe_one] at key
  have h1 := hℓp 0
  have h2 := hℓp' 0
  rw [zero_add] at h1 h2
  rw [h1, h2, add_sub_cancel_left, add_sub_cancel_left] at key
  have h3 := mul_right_cancel₀ (by simp [Real.pi_ne_zero] : (2 * Real.pi * Complex.I : ℂ) ≠ 0) key
  exact_mod_cast h3

/-- Along the line `x + t v` of the plane, with `v` integral, the winding field with the winding
numbers `n` makes `n 0 * v 0 + n 1 * v 1` turns. -/
theorem hasTurns_windingField (n : Fin 2 → ℤ) (x : EuclideanSpace ℝ (Fin 2))
    {v : EuclideanSpace ℝ (Fin 2)} {a b : ℤ} (h0 : v 0 = a) (h1 : v 1 = b) :
    HasTurns (fun t : ℝ => planeComplex (windingField n (proj (x + t • v))))
      (n 0 * a + n 1 * b) := by
  refine ⟨fun t => 2 * Real.pi * Complex.I *
      ∑ i, (n i : ℂ) * (((x + t • v) i : ℝ) : ℂ),
    continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_const.mul
      (Complex.continuous_ofReal.comp ((EuclideanSpace.proj i).continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const))))),
    fun t => ?_, fun t => ?_⟩
  · exact ((planeComplex_windingField n _).trans (torusPhase_proj n _)).symm
  · simp only [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h0, h1]
    push_cast
    ring

end SmoothEulerStructure

namespace Manifold

open FlatTorus SmoothEulerStructure

/-- The singular field of the triangulated torus vanishes only at the barycentres. -/
theorem exists_barycentre_of_torusGridSingularCoeff_eq_zero {q : FlatTorus 2}
    (h : torusGridSingularCoeff q = 0) :
    ∃ (s : Finset (Fin 9)) (hs : s ∈ torusGrid.faces),
      q = torusGridTriangulation.barycentre s hs := by
  classical
  obtain ⟨y, rfl⟩ := torusGridHomeomorph.surjective q
  obtain ⟨s, hs, hys⟩ := mem_iUnion₂.mp y.2
  obtain ⟨i, j, hsq⟩ := exists_square_of_mem_torusGrid hs
  obtain ⟨hw, hd⟩ := hsq y hys.2
  have hy := hys.1
  have hb : gridSingular y = 0 := by
    refine eq_zero_of_gridLinear_eq_zero
      (fun c r hcr => gridSingular_apply_of_eq_zero (hw c r hcr))
      (hd.imp gridSingular_apply_of_eq_zero gridSingular_apply_of_eq_zero)
      (sum_gridSingular hy.2) ?_
    rw [← torusGridSingularCoeff_eq_gridLinear y hw]
    exact h
  set σ : ℝ := ∑ l, (y : Fin 9 → ℝ) l ^ 2 with hσ
  set S := Finset.univ.filter fun k => (y : Fin 9 → ℝ) k ≠ 0 with hS
  have hk : ∀ k ∈ S, (y : Fin 9 → ℝ) k = σ := fun k hkS => by
    have h1 : (y : Fin 9 → ℝ) k * (σ - (y : Fin 9 → ℝ) k) = 0 := congrFun hb k
    have h2 := (mul_eq_zero.1 h1).resolve_left (Finset.mem_filter.1 hkS).2
    linarith
  have hsum : (S.card : ℝ) * σ = 1 := by
    rw [← hy.2, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hk0
    · exact (hk k (Finset.mem_filter.2 ⟨Finset.mem_univ k, hk0⟩)).symm
    · exact (not_not.1 hk0).symm
  have hne : S.Nonempty := Finset.card_pos.1 (Nat.pos_of_ne_zero fun h0 => by
    rw [h0] at hsum
    simp at hsum)
  have hSs : S ⊆ s := fun k hk' => by
    by_contra hks
    exact (Finset.mem_filter.1 hk').2 (hys.2 k hks)
  obtain ⟨-, i', j', h'⟩ := hs
  refine ⟨S, ⟨hne, i', j', h'.imp hSs.trans hSs.trans⟩, congrArg torusGridHomeomorph
    (Subtype.ext (funext fun k => ?_))⟩
  show (y : Fin 9 → ℝ) k = if k ∈ S then ((S.card : ℝ))⁻¹ else 0
  split_ifs with hkS
  · rw [hk k hkS]
    exact eq_inv_of_mul_eq_one_right hsum
  · by_contra hk0
    exact hkS (Finset.mem_filter.2 ⟨Finset.mem_univ k, hk0⟩)

/-- The complex number of the point with coordinates `(re z, im z)` is `z`. -/
theorem planeComplex_planePoint (z : ℂ) : planeComplex (planePoint z) = z := planeComplex_re_im z

/-- The point of the complex number of a vector is the vector. -/
theorem planePoint_planeComplex (v : EuclideanSpace ℝ (Fin 2)) :
    planePoint (planeComplex v) = v := re_im_planeComplex v

/-- The point of a sum is the sum of the points. -/
theorem planePoint_add (z w : ℂ) : planePoint (z + w) = planePoint z + planePoint w := by
  ext i
  fin_cases i <;> simp [planePoint]

/-- Two points of the plane have the same image in the torus exactly when their complex numbers
differ by a Gaussian integer. -/
theorem proj_planePoint_eq_iff {z z' : ℂ} :
    proj (planePoint z) = proj (planePoint z') ↔ ∃ k m : ℤ, z' = z + k + m * Complex.I := by
  rw [proj_eq_proj_iff]
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h 0
    obtain ⟨m, hm⟩ := h 1
    refine ⟨k, m, ?_⟩
    simp only [planePoint] at hk hm
    apply Complex.ext
    · simp at hk ⊢
      linarith
    · simp at hm ⊢
      linarith
  · rintro ⟨k, m, rfl⟩ i
    fin_cases i
    · exact ⟨k, by simp [planePoint]⟩
    · exact ⟨m, by simp [planePoint]⟩

/-- The image of an open set under a continuous lift of an open map to the plane is open. -/
theorem isOpen_image_lift {φ : EuclideanSpace ℝ (Fin 2) → FlatTorus 2} (hφ : IsOpenMap φ)
    (ψ : C(EuclideanSpace ℝ (Fin 2), EuclideanSpace ℝ (Fin 2))) (hψ : ∀ w, proj (ψ w) = φ w)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) : IsOpen (ψ '' U) := by
  rw [isOpen_iff_forall_mem_open]
  intro z hz
  obtain ⟨x, hx, rfl⟩ := (mem_image _ _ _).1 hz
  have hV : IsOpen (φ '' (U ∩ ψ ⁻¹' ball (ψ x) (1 / 2))) :=
    hφ _ (hU.inter (isOpen_ball.preimage ψ.continuous))
  have hsub : ball (ψ x) (1 / 2) ∩ proj ⁻¹' (φ '' (U ∩ ψ ⁻¹' ball (ψ x) (1 / 2))) ⊆ ψ '' U := by
    intro y hy
    obtain ⟨w, hw, hwy⟩ := (mem_image _ _ _).1 (mem_preimage.1 hy.2)
    have hpr : proj (ψ w) = proj y := (hψ w).trans hwy
    refine (mem_image _ _ _).2 ⟨w, hw.1, ?_⟩
    ext i
    obtain ⟨k, hk⟩ := proj_eq_proj_iff.1 hpr i
    have h1 : ‖y - ψ w‖ < 1 := by
      rw [← dist_eq_norm]
      calc dist y (ψ w) ≤ dist y (ψ x) + dist (ψ w) (ψ x) := dist_triangle_right _ _ _
        _ < 1 / 2 + 1 / 2 := add_lt_add (mem_ball.1 hy.1) (mem_ball.1 (mem_preimage.1 hw.2))
        _ = 1 := by norm_num
    have h2 : |(k : ℝ)| < 1 := by
      rw [← hk]
      exact lt_of_le_of_lt (PiLp.norm_apply_le (y - ψ w) i) h1
    rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at h2
    rw [h2, Int.cast_zero] at hk
    exact (sub_eq_zero.1 hk).symm
  have hxU : x ∈ U ∩ ψ ⁻¹' ball (ψ x) (1 / 2) :=
    ⟨hx, mem_preimage.2 (mem_ball_self (by norm_num))⟩
  have hx' : ψ x ∈ proj ⁻¹' (φ '' (U ∩ ψ ⁻¹' ball (ψ x) (1 / 2))) :=
    mem_preimage.2 (hψ x ▸ mem_image_of_mem φ hxU)
  refine ⟨_, hsub, isOpen_ball.inter (IsOpen.preimage continuous_proj hV), ?_, hx'⟩
  exact mem_ball_self (by norm_num)

/-- The alternating number of simplices of the grid vanishes. -/
theorem sum_simplexSign_eq_zero :
    ∑ s : {s : Finset (Fin 9) // s ∈ torusGrid.faces}, simplexSign s.1 = 0 := by
  have h := signedCellSum_one_torusGridCW
  rw [TriangulationB.signedCellSum_eq_finsum_faces] at h
  have h' : ∑ᶠ s : {s : Finset (Fin 9) // s ∈ torusGrid.faces},
    (-1 : ℤ) ^ (s.1.card - 1) • (1 : ℤ) = 0 := h
  rw [finsum_eq_sum_of_fintype] at h'
  simpa [simplexSign] using h'

/-- **The turns of a field cut off from the singular field.**  In the coordinates `z` of the
plane given by `ω = 1` or `ω = -i`, the turns of the field along the line `re z = 1 / 36` are a
constant of the triangulation plus the coordinate `re (ω⁻¹ d)` of the displacement `d` of the
chain. -/
theorem exists_turns_eq_displacement {ω : ℂ} (hω : ω = 1 ∨ ω = -Complex.I) :
    ∃ K : ℝ, ∀ {φ : EuclideanSpace ℝ (Fin 2) → FlatTorus 2}
      {c : FlatTorus 2 → EuclideanSpace ℝ (Fin 2)}
      (ψ : C(EuclideanSpace ℝ (Fin 2), EuclideanSpace ℝ (Fin 2))), (∀ w, proj (ψ w) = φ w) →
      IsOpenEmbedding φ → Continuous c → (∀ x, c x ≠ 0) →
      (∀ x, x ∉ φ '' ball (0 : EuclideanSpace ℝ (Fin 2)) 1 → c x = torusGridSingularCoeff x) →
      ∀ (w : {s : Finset (Fin 9) // s ∈ torusGrid.faces} → EuclideanSpace ℝ (Fin 2)),
      (∀ s, φ (w s) = torusGridTriangulation.barycentre s.1 s.2 ∧ w s ∈ ball 0 1) → ∀ n : ℤ,
      HasTurns (fun t : ℝ => planeComplex
        (c (proj (planePoint (ω * (((1 / 36 : ℝ) : ℂ) + t * Complex.I)))))) n →
      (n : ℝ) = K + (ω⁻¹ * planeComplex (∑ s, simplexSign s.1 • ψ (w s))).re := by
  classical
  have hω0 : ω ≠ 0 := by rcases hω with rfl | rfl <;> simp
  have hωn : ‖ω‖ = 1 := by rcases hω with rfl | rfl <;> simp
  -- multiplication by `ω` and by its inverse preserves the Gaussian integers
  have hgauss : ∀ k m : ℤ, ∃ k' m' : ℤ, ω * (k + m * Complex.I) = k' + m' * Complex.I := by
    intro k m
    rcases hω with rfl | rfl
    · exact ⟨k, m, one_mul _⟩
    · exact ⟨m, -k, by
        push_cast
        linear_combination -(m : ℂ) * Complex.I_mul_I⟩
  have hgauss' : ∀ k m : ℤ, ∃ k' m' : ℤ, ω⁻¹ * (k + m * Complex.I) = k' + m' * Complex.I := by
    intro k m
    rcases hω with rfl | rfl
    · exact ⟨k, m, by simp⟩
    · exact ⟨-m, k, by
        rw [inv_neg, Complex.inv_I, neg_neg]
        push_cast
        linear_combination (m : ℂ) * Complex.I_mul_I⟩
  let Θ : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun z => planePoint (ω * z)
      invFun := fun v => ω⁻¹ * planeComplex v
      left_inv := fun z => by
        show ω⁻¹ * planeComplex (planePoint (ω * z)) = z
        rw [planeComplex_planePoint, ← mul_assoc, inv_mul_cancel₀ hω0, one_mul]
      right_inv := fun v => by
        show planePoint (ω * (ω⁻¹ * planeComplex v)) = v
        rw [← mul_assoc, mul_inv_cancel₀ hω0, one_mul, planePoint_planeComplex]
      continuous_toFun := continuous_planePoint.comp (continuous_const_mul ω)
      continuous_invFun := continuous_const.mul continuous_planeComplex }
  have hΘg : ∀ z (k m : ℤ), proj (Θ (z + k + m * Complex.I)) = proj (Θ z) := fun z k m => by
    obtain ⟨k', m', e⟩ := hgauss k m
    refine (proj_planePoint_eq_iff.2 ⟨k', m', ?_⟩).symm
    rw [add_assoc, mul_add, e, add_assoc]
  have hΘ' : ∀ z z', proj (Θ z) = proj (Θ z') → ∃ k m : ℤ, z' = z + k + m * Complex.I := by
    intro z z' h
    obtain ⟨k, m, e⟩ := proj_planePoint_eq_iff.1 h
    obtain ⟨k', m', e'⟩ := hgauss' k m
    refine ⟨k', m', mul_left_cancel₀ hω0 ?_⟩
    rw [e, add_assoc z, ← e', mul_add, ← mul_assoc, mul_inv_cancel₀ hω0, one_mul, add_assoc]
  set c₀ : ℝ := 1 / 36 with hc₀
  -- the abscissa avoids the zeros
  have h18 : ∀ x : EuclideanSpace ℝ (Fin 2), torusGridSingularCoeff (proj x) = 0 →
      ∀ k : ℤ, (ω⁻¹ * planeComplex x).re + k ≠ c₀ := by
    intro x hx k he
    obtain ⟨N, hN⟩ := exists_int_of_torusGridSingularCoeff_eq_zero hx 0
    obtain ⟨N', hN'⟩ := exists_int_of_torusGridSingularCoeff_eq_zero hx 1
    have : ∃ M : ℤ, (18 : ℝ) * (ω⁻¹ * planeComplex x).re = M := by
      rcases hω with rfl | rfl
      · exact ⟨N, by simpa [planeComplex] using hN⟩
      · exact ⟨-N', by simp [planeComplex, ← hN']⟩
    obtain ⟨M, hM⟩ := this
    have h1 : (2 : ℝ) * (M + 18 * k) = 1 := by
      rw [← hM]
      rw [hc₀] at he
      linarith
    have h2 : (2 * (M + 18 * k) : ℤ) = 1 := by exact_mod_cast h1
    omega
  let V : ℂ → ℂ := fun z => planeComplex (torusGridSingularCoeff (proj (Θ z)))
  have hVc : Continuous V := continuous_planeComplex.comp
    (continuous_torusGridSingularCoeff.comp (continuous_proj.comp Θ.continuous))
  have hV0 : ∀ t : ℝ, V (c₀ + t * Complex.I) ≠ 0 := fun t h0 => by
    have h1 : torusGridSingularCoeff (proj (Θ (c₀ + t * Complex.I))) = 0 := by
      by_contra hne
      exact planeComplex_ne_zero hne h0
    exact h18 _ h1 0 (by
      show (Θ.symm (Θ _)).re + _ = _
      rw [Θ.symm_apply_apply]
      simp)
  obtain ⟨N, hN⟩ := exists_hasTurns (hVc.comp (by fun_prop)) hV0 fun t => by
    show planeComplex _ = planeComplex _
    rw [← hΘg ((c₀ : ℂ) + t * Complex.I) 0 1]
    congr 4
    push_cast
    ring
  refine ⟨N - ∑ s : {s : Finset (Fin 9) // s ∈ torusGrid.faces}, (simplexSign s.1 : ℝ) *
    Int.fract ((ω⁻¹ * planeComplex (lift (torusGridTriangulation.barycentre s.1 s.2))).re - c₀),
    fun {φ c} ψ hψ hφ hc hc0 hout w hw n hn => ?_⟩
  let a : {s : Finset (Fin 9) // s ∈ torusGrid.faces} → ℂ := fun s => Θ.symm (ψ (w s))
  have haproj : ∀ s, proj (Θ (a s)) = torusGridTriangulation.barycentre s.1 s.2 := fun s => by
    show proj (Θ (Θ.symm (ψ (w s)))) = _
    rw [Θ.apply_symm_apply, hψ, (hw s).1]
  have ha : Function.Injective a := by
    intro s t h
    have h1 := haproj s
    rw [h, haproj t] at h1
    obtain ⟨y, hy⟩ := s
    obtain ⟨y', hy'⟩ := t
    have h2 := congrArg Subtype.val (torusGridHomeomorph.injective h1)
    refine Subtype.ext (Finset.ext fun i => ?_)
    have h3 : (if i ∈ y' then ((y'.card : ℝ))⁻¹ else 0) = if i ∈ y then ((y.card : ℝ))⁻¹ else 0 :=
      congrFun h2 i
    constructor <;> intro hi <;> by_contra hi'
    · rw [if_pos hi, if_neg hi'] at h3
      exact inv_ne_zero (Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨i, hi⟩).ne') h3.symm
    · rw [if_pos hi, if_neg hi'] at h3
      exact inv_ne_zero (Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨i, hi⟩).ne') h3
  have key := hasTurns_eq_add_sum_floor (V := V) (U := fun z => planeComplex (c (proj (Θ z))))
    hVc (continuous_planeComplex.comp (hc.comp (continuous_proj.comp Θ.continuous)))
    (fun z => planeComplex_ne_zero (hc0 _)) (fun z k m => by simp only [V, hΘg])
    (fun z k m => by simp only [hΘg])
    ((isOpen_image_lift hφ.isOpenMap ψ hψ isOpen_ball).preimage Θ.continuous)
    (Θ.isCompact_preimage.2 ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).image
      ψ.continuous))
    (preimage_mono (image_mono ball_subset_closedBall))
    (by
      rintro z ⟨x, -, hx⟩ k m ⟨x', -, hx'⟩
      have hxx : φ x' = φ x := by rw [← hψ, ← hψ, hx, hx', hΘg]
      rw [hφ.injective hxx, hx] at hx'
      have h1 := Θ.injective hx'
      constructor
      · simpa using (congrArg Complex.re h1).symm
      · simpa using (congrArg Complex.im h1).symm)
    (fun z hz => by
      have hq : proj (Θ z) ∉ φ '' ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
        rintro ⟨x, hx, hxq⟩
        rw [← hψ, ← Θ.apply_symm_apply (ψ x)] at hxq
        obtain ⟨k, m, e⟩ := hΘ' _ _ hxq.symm
        exact hz k m ⟨x, hx, by rw [← e, Θ.apply_symm_apply]⟩
      show planeComplex _ = planeComplex _
      rw [hout _ hq])
    (a := a) (ε := fun s => simplexSign s.1)
    (fun s => ⟨w s, (hw s).2, (Θ.apply_symm_apply _).symm⟩) ha
    (fun z hz => by
      have h1 : torusGridSingularCoeff (proj (Θ z)) = 0 := by
        by_contra hne
        exact planeComplex_ne_zero hne hz
      obtain ⟨s, hs, hq⟩ := exists_barycentre_of_torusGridSingularCoeff_eq_zero h1
      exact ⟨⟨s, hs⟩, hΘ' _ _ ((haproj ⟨s, hs⟩).trans hq.symm)⟩)
    (fun s => by
      obtain ⟨r, hr, ℓ, hℓc, hℓ⟩ := exists_log_torusGridSingularCoeff s.2 (haproj s)
      have hmem : ∀ v ∈ ball (0 : ℂ) r \ {0}, ω * v ∈ ball (0 : ℂ) r \ {0} := fun v hv =>
        ⟨by simpa [hωn] using hv.1, by simpa [hω0] using hv.2⟩
      refine ⟨r, hr, fun v => ℓ (ω * v) + simplexSign s.1 * Complex.log ω,
        (hℓc.comp (continuous_const_mul ω).continuousOn hmem).add continuousOn_const,
        fun v hv => ?_⟩
      show planeComplex (torusGridSingularCoeff (proj (planePoint (ω * (a s + v))))) = _
      rw [mul_add, planePoint_add]
      refine (hℓ _ (hmem v hv)).trans ?_
      rw [Complex.exp_add, Complex.exp_int_mul, Complex.exp_log hω0, mul_zpow, mul_assoc])
    sum_simplexSign_eq_zero
    (fun s k => h18 (ψ (w s)) (by
      rw [hψ, (hw s).1]
      exact torusGridSingularCoeff_barycentre _ s.2) k)
    hN hn
  have hfloor : ∀ s, (⌊(a s).re - c₀⌋ : ℝ) = (ω⁻¹ * planeComplex (ψ (w s))).re - c₀ -
      Int.fract ((ω⁻¹ * planeComplex (lift (torusGridTriangulation.barycentre s.1 s.2))).re -
        c₀) := by
    intro s
    have h1 : proj (Θ (a s)) =
        proj (Θ (Θ.symm (lift (torusGridTriangulation.barycentre s.1 s.2)))) := by
      rw [haproj, Θ.apply_symm_apply, proj_lift]
    obtain ⟨k, m, e⟩ := hΘ' _ _ h1
    have h2 : (ω⁻¹ * planeComplex (lift (torusGridTriangulation.barycentre s.1 s.2))).re =
        (a s).re + k := by
      show (Θ.symm _).re = _
      rw [e]
      simp
    rw [h2, add_sub_right_comm, Int.fract_add_intCast, Int.fract]
    show _ = (a s).re - c₀ - ((a s).re - c₀ - _)
    ring
  have hlin : (ω⁻¹ * planeComplex (∑ s, simplexSign s.1 • ψ (w s))).re =
      ∑ s, (simplexSign s.1 : ℝ) * (ω⁻¹ * planeComplex (ψ (w s))).re := by
    let L : EuclideanSpace ℝ (Fin 2) →+ ℝ := AddMonoidHom.mk'
      (fun v => (ω⁻¹ * planeComplex v).re) fun u v => by simp [planeComplex]; ring
    have := map_sum L (fun s => simplexSign s.1 • ψ (w s)) Finset.univ
    simpa only [map_zsmul, L, AddMonoidHom.mk'_apply, zsmul_eq_mul] using this
  have hε : ∑ s : {s : Finset (Fin 9) // s ∈ torusGrid.faces}, (simplexSign s.1 : ℝ) = 0 := by
    exact_mod_cast sum_simplexSign_eq_zero
  rw [key]
  push_cast
  simp only [hfloor, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hε, zero_mul]
  rw [hlin]
  ring

attribute [local instance] torusGridCW finite_torusGridCW

/-- **Winding numbers and displacement.**  Let `φ` be a chart of the torus whose disc carries an
Euler chain `ξ` through the barycentres of the grid, let the coefficients `c` without zeros
agree outside the disc with those of the singular field, and let their field be homologous to
the winding field with winding numbers `n`.  Then `(- n 0, n 1)` differs by a constant of the
triangulation from the displacement of `ξ` with its coordinates exchanged. -/
theorem exists_winding_eq_displacement
    {D : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 2))).X 1 →ₗ[ℤ]
        EuclideanSpace ℝ (Fin 2)} (hD : IsDisplacement D) :
    ∃ K : Fin 2 → ℝ, ∀ (ξ : EulerChain (FlatTorus 2))
      (φ : EuclideanSpace ℝ (Fin 2) → FlatTorus 2)
      (c : FlatTorus 2 → EuclideanSpace ℝ (Fin 2)) (n : Fin 2 → ℤ),
      (∀ k, ξ.point k = torusGridTriangulation.barycentre k.2.down.1 k.2.down.2.1) →
      IsOpenEmbedding φ →
      (∃ ζ : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
            (TopCat.of ↥(φ '' ball (0 : EuclideanSpace ℝ (Fin 2)) 1))).X 1,
        ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom
            (⟨Subtype.val, continuous_subtype_val⟩ :
              C(↥(φ '' ball (0 : EuclideanSpace ℝ (Fin 2)) 1), FlatTorus 2)))).f 1).hom ζ =
          ξ.chain) →
      Continuous c → (∀ x, c x ≠ 0) →
      (∀ x, x ∉ φ '' ball (0 : EuclideanSpace ℝ (Fin 2)) 1 → c x = torusGridSingularCoeff x) →
      Homologous (𝓡 2) (fun q => (c q : TangentSpace (𝓡 2) q)) (windingField n) →
      (n 0 : ℝ) = K 0 - D ξ.chain 1 ∧ (n 1 : ℝ) = K 1 + D ξ.chain 0 := by
  classical
  obtain ⟨K₁, hK₁⟩ := exists_turns_eq_displacement (ω := 1) (Or.inl rfl)
  obtain ⟨K₀, hK₀⟩ := exists_turns_eq_displacement (ω := -Complex.I) (Or.inr rfl)
  refine ⟨![K₀, K₁], fun ξ φ c n hpt hφ ⟨ζ, hζ⟩ hc hc0 hout hhom => ?_⟩
  obtain ⟨ψ, hψ⟩ := exists_lift ⟨φ, hφ.continuous⟩
  have hψ' : ∀ x, proj (ψ x) = φ x := hψ
  have hin : ∀ s : {s : Finset (Fin 9) // s ∈ torusGrid.faces},
      ∃ x, φ x = torusGridTriangulation.barycentre s.1 s.2 ∧ x ∈ ball 0 1 := by
    intro s
    by_contra hne
    push Not at hne
    exact hc0 _ ((hout _ fun ⟨x, hx, e⟩ => hne x e hx).trans
      (torusGridSingularCoeff_barycentre _ s.2))
  choose w hw using hin
  -- the displacement of the chain
  let h := hφ.isEmbedding.toHomeomorph
  let Ψ : C(↥(φ '' ball (0 : EuclideanSpace ℝ (Fin 2)) 1), EuclideanSpace ℝ (Fin 2)) :=
    ⟨fun y => ψ (h.symm ⟨y.1, image_subset_range _ _ y.2⟩),
      ψ.continuous.comp (h.symm.continuous.comp (continuous_subtype_val.subtype_mk _))⟩
  have hΨ : ∀ y, proj (Ψ y) = y.1 := fun y => (hψ' _).trans
    (congrArg Subtype.val (h.apply_symm_apply ⟨y.1, image_subset_range _ _ y.2⟩))
  have hdisp : D ξ.chain = ∑ s, simplexSign s.1 • ψ (w s) := by
    rw [← hζ, hD.map_eq_sum _ Ψ hΨ ζ (fun s => simplexSign s.1)
      (fun s => ⟨_, w s, (hw s).2, (hw s).1⟩) ?_]
    · refine Finset.sum_congr rfl fun s _ => ?_
      show simplexSign s.1 • ψ (h.symm _) = _
      congr 2
      apply hφ.injective
      exact (congrArg Subtype.val (h.apply_symm_apply _)).trans (hw s).1.symm
    · rw [hζ, ξ.d_chain, TriangulationB.signedCellSum_eq_finsum_faces]
      refine (finsum_eq_sum_of_fintype (M := _) (α := {s : Finset (Fin 9) // s ∈ torusGrid.faces})
        _).trans (Finset.sum_congr rfl fun s _ => ?_)
      rw [hpt]
      rfl
  -- turns of the field along the two lines
  have hline : ∀ (ω : ℂ) (v : EuclideanSpace ℝ (Fin 2)) (a b : ℤ), v 0 = a → v 1 = b →
      ω * Complex.I = planeComplex v →
      (∀ t : ℝ, proj (planePoint (ω * (((1 / 36 : ℝ) : ℂ) + t * Complex.I))) ≠ proj 0) →
      HasTurns (fun t : ℝ => planeComplex
        (c (proj (planePoint (ω * (((1 / 36 : ℝ) : ℂ) + t * Complex.I))))))
          (n 0 * a + n 1 * b) := by
    intro ω v a b ha hb hv hne
    have e : ∀ t : ℝ, planePoint (ω * (((1 / 36 : ℝ) : ℂ) + t * Complex.I)) =
        planePoint (ω * ((1 / 36 : ℝ) : ℂ)) + t • v := by
      intro t
      rw [mul_add, planePoint_add, mul_left_comm, hv]
      congr 1
      ext i
      fin_cases i <;> simp [planePoint, planeComplex]
    simp only [e] at hne ⊢
    have hv0 : proj v = proj 0 := proj_eq_proj_iff.2 fun i => by
      fin_cases i
      · exact ⟨-a, by simp [ha]⟩
      · exact ⟨-b, by simp [hb]⟩
    have hper : ∀ t : ℝ, proj (planePoint (ω * ((1 / 36 : ℝ) : ℂ)) + (t + 1) • v) =
        proj (planePoint (ω * ((1 / 36 : ℝ) : ℂ)) + t • v) := fun t => by
      rw [add_smul, one_smul, ← add_assoc, proj_add, hv0, ← proj_add, add_zero]
    obtain ⟨m, hm⟩ := exists_hasTurns (f := fun t : ℝ => planeComplex
      (c (proj (planePoint (ω * ((1 / 36 : ℝ) : ℂ)) + t • v))))
      (continuous_planeComplex.comp (hc.comp (continuous_proj.comp (by fun_prop))))
      (fun t => planeComplex_ne_zero (hc0 _)) (fun t => by rw [hper])
    rwa [← hasTurns_unique_of_homologous
      (γ := fun t : ℝ => proj (planePoint (ω * ((1 / 36 : ℝ) : ℂ)) + t • v)) hhom
      (continuous_proj.comp (continuous_const.add (continuous_id.smul continuous_const))) hper hne
      hm (hasTurns_windingField n _ ha hb)]
  have hne : ∀ (ω : ℂ) (i : Fin 2), (∀ t : ℝ,
      18 * planePoint (ω * (((1 / 36 : ℝ) : ℂ) + t * Complex.I)) i = 1 / 2 ∨
      18 * planePoint (ω * (((1 / 36 : ℝ) : ℂ) + t * Complex.I)) i = -1 / 2) →
      ∀ t : ℝ, proj (planePoint (ω * (((1 / 36 : ℝ) : ℂ) + t * Complex.I))) ≠ proj 0 := by
    intro ω i hi t h0
    obtain ⟨k, hk⟩ := proj_eq_proj_iff.1 h0 i
    rw [PiLp.zero_apply, zero_sub] at hk
    rcases hi t with h1 | h1
    · have h2 : (36 : ℝ) * k = -1 := by linarith
      have h3 : (36 * k : ℤ) = -1 := by exact_mod_cast h2
      omega
    · have h2 : (36 : ℝ) * k = 1 := by linarith
      have h3 : (36 * k : ℤ) = 1 := by exact_mod_cast h2
      omega
  have h1 := hK₁ ψ hψ' hφ hc hc0 hout w hw _ (hline 1 (EuclideanSpace.single 1 1) 0 1
    (by simp) (by simp) (by simp [planeComplex])
    (hne 1 0 fun t => Or.inl (by norm_num [planePoint])))
  have h0 := hK₀ ψ hψ' hφ hc hc0 hout w hw _ (hline (-Complex.I) (EuclideanSpace.single 0 1) 1 0
    (by simp) (by simp) (by simp [planeComplex])
    (hne (-Complex.I) 1 fun t => Or.inr (by norm_num [planePoint])))
  rw [← hdisp] at h0 h1
  simp [planeComplex] at h0 h1
  exact ⟨by simp; linarith, by simp; linarith⟩

end Manifold
