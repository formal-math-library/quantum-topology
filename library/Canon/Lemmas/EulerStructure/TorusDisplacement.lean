/-
The displacement of singular one-chains of the two-torus.
-/
import Canon.Lemmas.EulerStructure.Quotient
import Canon.Lemmas.EulerStructure.TorusWinding
import Canon.Lemmas.EulerStructure.TriangulatedCircleUnique
import Canon.Lemmas.Manifold.TorusPeriod
import Canon.Lemmas.SingularHomology.ChainFunctional
import Canon.Lemmas.SingularHomology.PointChains

/-!
# Displacements of chains of the two-torus

The displacement of a singular 1-simplex of the torus `ℝ² / ℤ²` is the difference of the end
points of one of its lifts to the plane; it extends linearly to chains and vanishes on
boundaries.  A cycle of displacement `0` is a boundary, and a chain carried by a subspace with a
continuous lift to the plane has the signed sum of the lifted points of its boundary as its
displacement.

## Main results

* `Manifold.FlatTorus.exists_lift`: maps of vector spaces to the torus lift to the plane.
* `Manifold.FlatTorus.exists_isDisplacement`: the displacement, with these properties.
-/

open CategoryTheory Set Topology AlgebraicTopology Topology.CWComplex

noncomputable section

namespace Manifold.FlatTorus

/-- A map of a real topological vector space to the torus lifts to the plane. -/
theorem exists_lift {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    [ContinuousSMul ℝ W] (f : C(W, FlatTorus 2)) :
    ∃ ℓ : C(W, EuclideanSpace ℝ (Fin 2)), ∀ w, proj (ℓ w) = f w := by
  have hph : ∀ j : Fin 2, ∃ ℓ : C(W, ℝ), ∀ w, ((ℓ w : ℝ) : AddCircle (1 : ℝ)) = f w j := by
    intro j
    have hcont : Continuous (torusPhase (Pi.single j 1 : Fin 2 → ℤ)) :=
      (UnitAddTorus.mFourier _).continuous
    obtain ⟨L, hL⟩ := SmoothEulerStructure.exists_continuous_log (W := W)
      ⟨fun w => ⟨torusPhase (Pi.single j 1 : Fin 2 → ℤ) (f w), fun h => by
        simpa [h] using norm_torusPhase (Pi.single j 1 : Fin 2 → ℤ) (f w)⟩,
        (hcont.comp f.continuous).subtype_mk _⟩
    refine ⟨⟨fun w => (L w).im / (2 * Real.pi), by fun_prop⟩, fun w => ?_⟩
    have h1 : Complex.exp (L w) = torusPhase (Pi.single j 1 : Fin 2 → ℤ) (f w) := hL w
    obtain ⟨x, hx⟩ := proj_surjective (f w)
    rw [← hx, torusPhase_proj, Complex.exp_eq_exp_iff_exists_int] at h1
    obtain ⟨k, hk⟩ := h1
    have h3 := congrArg Complex.im hk
    have hsum' : ∑ l, (((Pi.single j 1 : Fin 2 → ℤ) l : ℤ) : ℂ) * (x l : ℂ) = x j := by
      rw [Finset.sum_eq_single j (fun l _ h => by simp [h]) fun h => absurd (Finset.mem_univ j) h]
      simp
    rw [hsum'] at h3
    simp at h3
    show (((L w).im / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) = f w j
    rw [← hx, h3]
    show _ = ((x j : ℝ) : AddCircle (1 : ℝ))
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    refine ⟨k, ?_⟩
    rw [zsmul_eq_mul, mul_one]
    field_simp
    ring
  choose ℓ hℓ using hph
  exact ⟨⟨fun w => WithLp.toLp 2 fun j => ℓ j w, (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun j => (ℓ j).continuous)⟩, fun w => funext fun j => hℓ j w⟩

/-- Every singular simplex of the torus lifts to the plane. -/
theorem exists_simplex_lift {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), FlatTorus 2)) :
    ∃ ℓ : C(stdSimplex ℝ (Fin (n + 1)), EuclideanSpace ℝ (Fin 2)), ∀ s, proj (ℓ s) = σ s := by
  let p : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ := fun w i =>
    max (w i) 0 + max 0 (1 - ∑ l, max (w l) 0) / (n + 1)
  have hp0 : ∀ w i, 0 ≤ p w i := fun w i =>
    add_nonneg (le_max_right _ _) (div_nonneg (le_max_left _ _) (by positivity))
  have hsum : ∀ w, ∑ i, p w i = max (∑ l, max (w l) 0) 1 := fun w => by
    simp only [p, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    rw [mul_div_cancel₀ _ (by positivity)]
    rcases le_total (∑ l, max (w l) 0) 1 with h | h
    · rw [max_eq_right (sub_nonneg.2 h), max_eq_right h]
      ring
    · rw [max_eq_left (sub_nonpos.2 h), max_eq_left h]
      ring
  have hpos : ∀ w, 0 < ∑ i, p w i := fun w => by
    rw [hsum]
    exact lt_of_lt_of_le one_pos (le_max_right _ _)
  let r : (Fin (n + 1) → ℝ) → stdSimplex ℝ (Fin (n + 1)) := fun w =>
    ⟨fun i => p w i / ∑ l, p w l, fun i => div_nonneg (hp0 w i) (hpos w).le,
      by rw [← Finset.sum_div, div_self (hpos w).ne']⟩
  have hrc : Continuous r := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact Continuous.div₀ (by fun_prop) (by fun_prop) fun w => (hpos w).ne'
  have hr : ∀ s : stdSimplex ℝ (Fin (n + 1)), r s.1 = s := fun s => by
    have h1 : p s.1 = s.1 := funext fun i => by
      simp only [p, max_eq_left (s.2.1 _), s.2.2, sub_self, max_self, zero_div, add_zero]
    refine Subtype.ext (funext fun i => ?_)
    show p s.1 i / ∑ l, p s.1 l = s.1 i
    rw [h1, s.2.2, div_one]
  obtain ⟨ℓ, hℓ⟩ := exists_lift (σ.comp ⟨r, hrc⟩)
  refine ⟨ℓ.comp ⟨Subtype.val, continuous_subtype_val⟩, fun s => ?_⟩
  show proj (ℓ s.1) = σ s
  rw [hℓ]
  exact congrArg σ (hr s)

/-- Two lifts of a map of a preconnected space to the torus differ by a constant vector. -/
theorem lift_sub_eq {W : Type*} [TopologicalSpace W] [PreconnectedSpace W]
    {ℓ ℓ' : W → EuclideanSpace ℝ (Fin 2)} (hℓ : Continuous ℓ) (hℓ' : Continuous ℓ')
    (h : ∀ s, proj (ℓ s) = proj (ℓ' s)) (a b : W) : ℓ' a - ℓ a = ℓ' b - ℓ b := by
  ext j
  choose k hk using fun s => proj_eq_proj_iff.1 (h s) j
  have hc : Continuous k := by
    rw [Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff]
    have : ((↑) : ℤ → ℝ) ∘ k = fun s => ℓ' s j - ℓ s j := funext fun s => (hk s).symm
    rw [this]
    exact ((EuclideanSpace.proj j).continuous.comp hℓ').sub
      ((EuclideanSpace.proj j).continuous.comp hℓ)
  show ℓ' a j - ℓ a j = ℓ' b j - ℓ b j
  rw [hk, hk, PreconnectedSpace.constant inferInstance hc]

/-- The projection of the segment of the plane from `a` to `b`. -/
def projSegment (a b : EuclideanSpace ℝ (Fin 2)) : C(stdSimplex ℝ (Fin 2), FlatTorus 2) :=
  ⟨fun s => proj (a + s.1 1 • (b - a)), continuous_proj.comp (continuous_const.add
    (((continuous_apply 1).comp continuous_subtype_val).smul continuous_const))⟩

/-- The chains which are boundaries, in the chains of the torus. -/
abbrev boundariesOne : Submodule ℤ ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 2))).X 1) :=
  LinearMap.range ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 2))).d 2 1).hom

/-- A closed triangle of lifts: if `ℓ` runs from `a` to `b`, its projection is, up to a boundary,
the difference of the projected segments from the origin to `b` and to `a`. -/
theorem simplexChain_sub_mem_boundariesOne
    (ℓ : C(stdSimplex ℝ (Fin 2), EuclideanSpace ℝ (Fin 2))) :
    simplexChain ((⟨proj, continuous_proj⟩ : C(EuclideanSpace ℝ (Fin 2), FlatTorus 2)).comp ℓ) -
      (simplexChain (projSegment 0 (ℓ (stdSimplex.vertex 1))) -
        simplexChain (projSegment 0 (ℓ (stdSimplex.vertex 0)))) ∈ boundariesOne := by
  let g : C(EuclideanSpace ℝ (Fin 2), FlatTorus 2) := ⟨proj, continuous_proj⟩
  let seg : EuclideanSpace ℝ (Fin 2) → C(stdSimplex ℝ (Fin 2), EuclideanSpace ℝ (Fin 2)) :=
    fun b => ⟨fun s => 0 + s.1 1 • (b - 0), continuous_const.add
      (((continuous_apply 1).comp continuous_subtype_val).smul continuous_const)⟩
  have hseg0 : ∀ b, seg b (stdSimplex.vertex 0) = 0 := fun b => by simp [seg]
  have hseg1 : ∀ b, seg b (stdSimplex.vertex 1) = b := fun b => by simp [seg]
  obtain ⟨w, hw⟩ := exists_d_eq_map_of_contractibleSpace g
    (simplexChain ℓ - (simplexChain (seg (ℓ (stdSimplex.vertex 1))) -
      simplexChain (seg (ℓ (stdSimplex.vertex 0))))) (by
      rw [map_sub, map_sub, d_simplexChain_one, d_simplexChain_one, d_simplexChain_one, hseg0,
        hseg0, hseg1, hseg1]
      abel)
  refine ⟨w, ?_⟩
  rw [hw, map_sub, map_sub, map_simplexChain, map_simplexChain, map_simplexChain]
  rfl

/-- The class of the segment from the origin to `a + k`, for an integer vector `k`, is the sum of
the classes of the segments to `a` and to `k`, up to a boundary. -/
theorem projSegment_add_mem_boundariesOne (a k : EuclideanSpace ℝ (Fin 2))
    (hk : proj k = 0) :
    simplexChain (projSegment 0 (a + k)) -
      (simplexChain (projSegment 0 a) + simplexChain (projSegment 0 k)) ∈ boundariesOne := by
  have h := simplexChain_sub_mem_boundariesOne
    ⟨fun s => k + s.1 1 • a, continuous_const.add
      (((continuous_apply 1).comp continuous_subtype_val).smul continuous_const)⟩
  have e : (⟨proj, continuous_proj⟩ : C(EuclideanSpace ℝ (Fin 2), FlatTorus 2)).comp
      ⟨fun s : stdSimplex ℝ (Fin 2) => k + s.1 1 • a, continuous_const.add
        (((continuous_apply 1).comp continuous_subtype_val).smul continuous_const)⟩ =
        projSegment 0 a := by
    ext s
    show proj (k + s.1 1 • a) = proj (0 + s.1 1 • (a - 0))
    rw [proj_add, hk, zero_add, zero_add, sub_zero]
  rw [e] at h
  simp only [ContinuousMap.coe_mk, Pi.single_eq_same, ne_eq, one_ne_zero,
    not_false_eq_true, Pi.single_eq_of_ne, one_smul, zero_smul, add_zero] at h
  have h2 := neg_mem h
  rw [add_comm k a] at h2
  convert h2 using 1
  abel

/-- A linear map `D` on the singular 1-chains of the torus is a displacement if it vanishes on
boundaries, takes the value `e j` on the coordinate loop `j`, takes integral values on the
cycles and vanishes on a cycle only if the cycle is a boundary, and sends a chain carried by a
subset with a continuous lift to the plane, whose boundary is a signed sum of points, to the
signed sum of their lifts. -/
structure IsDisplacement (D : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 2))).X 1 →ₗ[ℤ]
      EuclideanSpace ℝ (Fin 2)) : Prop where
  map_d : ∀ w, D (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 2))).d 2 1).hom w) = 0
  coordSimplex : ∀ j, D (simplexChain (coordSimplex j 0)) = EuclideanSpace.single j (1 : ℝ)
  exists_int : ∀ c, ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 2))).d 1 0).hom c = 0 →
      ∃ k : Fin 2 → ℤ, D c = WithLp.toLp 2 fun i => (k i : ℝ)
  mem_boundariesOne : ∀ c, ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 2))).d 1 0).hom c = 0 →
      D c = 0 → c ∈ boundariesOne
  map_eq_sum : ∀ {ι : Type} [Fintype ι] (U : Set (FlatTorus 2))
    (Ψ : C(U, EuclideanSpace ℝ (Fin 2))) (_ : ∀ y, proj (Ψ y) = y)
    (ζ : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of U)).X 1) (ε : ι → ℤ) (p : ι → U),
    ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 2))).d 1 0).hom
        (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom
            (⟨Subtype.val, continuous_subtype_val⟩ : C(U, FlatTorus 2)))).f 1).hom ζ) =
      ∑ i, ε i • simplexChain (ContinuousMap.const (stdSimplex ℝ (Fin 1)) (p i).1) →
    D (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom
        (⟨Subtype.val, continuous_subtype_val⟩ : C(U, FlatTorus 2)))).f 1).hom ζ) =
      ∑ i, ε i • Ψ (p i)

/-- **The displacement of chains of the two-torus.**  There is a displacement: the linear map
which sends a simplex to the difference of the end points of any of its lifts. -/
theorem exists_isDisplacement : ∃ D, IsDisplacement D := by
  classical
  choose ℓ hℓ using fun σ : C(stdSimplex ℝ (Fin 2), FlatTorus 2) => exists_simplex_lift σ
  obtain ⟨D, hD⟩ := exists_linearMap_simplexChain_of_addCommGroup (X := FlatTorus 2) (n := 1)
    (M := EuclideanSpace ℝ (Fin 2)) fun σ =>
      ℓ σ (stdSimplex.vertex 1) - ℓ σ (stdSimplex.vertex 0)
  have hconn : PreconnectedSpace (stdSimplex ℝ (Fin 2)) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin 2)).isPreconnected
  -- the displacement of a simplex is computed with any lift
  have hDlift : ∀ (σ : C(stdSimplex ℝ (Fin 2), FlatTorus 2))
      (g : C(stdSimplex ℝ (Fin 2), EuclideanSpace ℝ (Fin 2))), (∀ s, proj (g s) = σ s) →
      D (simplexChain σ) = g (stdSimplex.vertex 1) - g (stdSimplex.vertex 0) := by
    intro σ g hg
    rw [hD]
    have h := lift_sub_eq (ℓ σ).continuous g.continuous (fun s => (hℓ σ s).trans (hg s).symm)
      (stdSimplex.vertex 1) (stdSimplex.vertex 0)
    rw [sub_eq_sub_iff_sub_eq_sub] at h
    exact h.symm
  suffices hcyc : ∀ c, ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 2))).d 1 0).hom c = 0 →
      ∃ k : Fin 2 → ℤ, D c = WithLp.toLp 2 (fun i => (k i : ℝ)) ∧
        (k = 0 → c ∈ boundariesOne) by
    refine ⟨D, fun w => ?_, fun j => ?_, fun c hc => (hcyc c hc).imp fun _ h => h.1,
      fun c hc hc0 => ?_, fun {ι} _ U Ψ hΨ ζ ε p hζ => ?_⟩
    · suffices h : D ∘ₗ ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 2))).d 2 1).hom = 0 from
        LinearMap.congr_fun h w
      refine simplexChain_linearMap_ext fun τ => ?_
      obtain ⟨g, hg⟩ := exists_simplex_lift τ
      have key : ∀ i : Fin 3, D (simplexChain (τ.comp (stdFace i))) =
          g (stdFace i (stdSimplex.vertex 1)) - g (stdFace i (stdSimplex.vertex 0)) :=
        fun i => hDlift _ (g.comp (stdFace i)) fun s => hg _
      have hv : ∀ (i : Fin 3) (m : Fin 2),
          stdFace i (stdSimplex.vertex m) = stdSimplex.vertex (i.succAbove m) := fun i m =>
        stdSimplex.map_vertex _ _
      rw [LinearMap.comp_apply, d_simplexChain, map_sum]
      refine (Fin.sum_univ_three _).trans ?_
      rw [map_zsmul, map_zsmul, map_zsmul, key, key, key, hv, hv, hv, hv, hv, hv,
        show (0 : Fin 3).succAbove 0 = 1 by decide, show (0 : Fin 3).succAbove 1 = 2 by decide,
        show (1 : Fin 3).succAbove 0 = 0 by decide, show (1 : Fin 3).succAbove 1 = 2 by decide,
        show (2 : Fin 3).succAbove 0 = 0 by decide, show (2 : Fin 3).succAbove 1 = 1 by decide,
        LinearMap.zero_apply]
      simp
    · rw [hDlift _ ⟨fun s => s.1 1 • EuclideanSpace.single j (1 : ℝ),
        ((continuous_apply 1).comp continuous_subtype_val).smul continuous_const⟩
        fun s => by simp [coordSimplex]; rfl]
      simp
    · obtain ⟨k, hk, hk'⟩ := hcyc c hc
      refine hk' (funext fun i => ?_)
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v i) (hk.symm.trans hc0)
      simpa using h
    · obtain ⟨Λ, hΛ⟩ := exists_linearMap_simplexChain_of_addCommGroup (X := FlatTorus 2) (n := 0)
        (M := EuclideanSpace ℝ (Fin 2)) fun s =>
          if h : s (stdSimplex.vertex 0) ∈ U then Ψ ⟨_, h⟩ else 0
      have hΛ' : ∀ y : U,
          Λ (simplexChain (ContinuousMap.const (stdSimplex ℝ (Fin 1)) y.1)) = Ψ y := fun y => by
        rw [hΛ]
        exact dif_pos y.2
      have h : D ∘ₗ ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom
              (⟨Subtype.val, continuous_subtype_val⟩ : C(U, FlatTorus 2)))).f 1).hom =
          (Λ ∘ₗ ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 2))).d 1 0).hom) ∘ₗ
            ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
              (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom
                (⟨Subtype.val, continuous_subtype_val⟩ : C(U, FlatTorus 2)))).f 1).hom := by
        refine simplexChain_linearMap_ext fun τ => ?_
        rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, map_simplexChain,
          d_simplexChain_one, map_sub, hDlift _ (Ψ.comp τ) fun s => hΨ _]
        exact congrArg₂ (· - ·) (hΛ' (τ _)).symm (hΛ' (τ _)).symm
      have h2 := LinearMap.congr_fun h ζ
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, hζ] at h2
      rw [h2, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, hΛ']
  -- the class of a chain modulo boundaries
  obtain ⟨R, hR⟩ := exists_linearMap_simplexChain_of_addCommGroup (X := FlatTorus 2) (n := 0)
    (M := EuclideanSpace ℝ (Fin 2)) fun s => lift (s (stdSimplex.vertex 0))
  let F : EuclideanSpace ℝ (Fin 2) →
      (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 2))).X 1 ⧸ boundariesOne :=
    fun x => Submodule.Quotient.mk (simplexChain (projSegment 0 x))
  obtain ⟨Φ, hΦ⟩ := exists_linearMap_simplexChain_of_addCommGroup (X := FlatTorus 2) (n := 0)
    fun s => F (lift (s (stdSimplex.vertex 0)))
  let vec : (Fin 2 → ℤ) → EuclideanSpace ℝ (Fin 2) := fun k => WithLp.toLp 2 fun i => (k i : ℝ)
  have hvec : ∀ k, proj (vec k) = 0 := fun k => funext fun i =>
    show ((k i : ℝ) : AddCircle (1 : ℝ)) = 0 from
      (AddCircle.coe_eq_zero_iff _).2 ⟨k i, by simp⟩
  have hFadd : ∀ a k, F (a + vec k) = F a + F (vec k) := fun a k => by
    show _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
    rw [← Submodule.Quotient.mk_add, Submodule.Quotient.eq]
    exact projSegment_add_mem_boundariesOne a _ (hvec k)
  have hvadd : ∀ k l, vec (k + l) = vec k + vec l := fun k l => by
    ext i
    simp [vec]
  let G : (Fin 2 → ℤ) →+ (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 2))).X 1 ⧸ boundariesOne :=
    AddMonoidHom.mk' (fun k => F (vec k)) fun k l => by rw [hvadd, hFadd]
  -- the integral part of the displacement
  have hint : ∀ σ : C(stdSimplex ℝ (Fin 2), FlatTorus 2), ∃ k : Fin 2 → ℤ,
      D (simplexChain σ) - (lift (σ (stdSimplex.vertex 1)) - lift (σ (stdSimplex.vertex 0))) =
        vec k ∧ Submodule.Quotient.mk (simplexChain σ) =
          F (lift (σ (stdSimplex.vertex 1))) - F (lift (σ (stdSimplex.vertex 0))) + G k := by
    intro σ
    have hint' : ∀ s, ∃ k : Fin 2 → ℤ, ℓ σ s = lift (σ s) + vec k := fun s => by
      choose k hk using (proj_eq_proj_iff (x := lift (σ s)) (y := ℓ σ s)).1
        ((proj_lift _).trans (hℓ σ s).symm)
      exact ⟨k, by ext i; simp [vec, ← hk i]⟩
    obtain ⟨k₁, hk₁⟩ := hint' (stdSimplex.vertex 1)
    obtain ⟨k₀, hk₀⟩ := hint' (stdSimplex.vertex 0)
    refine ⟨k₁ - k₀, ?_, ?_⟩
    · have h2 : vec (k₁ - k₀) = vec k₁ - vec k₀ := by
        ext i
        simp [vec]
      rw [hD, hk₁, hk₀, h2]
      abel
    · have h1 := simplexChain_sub_mem_boundariesOne (ℓ σ)
      rw [show (⟨proj, continuous_proj⟩ : C(EuclideanSpace ℝ (Fin 2), FlatTorus 2)).comp (ℓ σ) = σ
        from ContinuousMap.ext (hℓ σ)] at h1
      rw [← Submodule.Quotient.eq, Submodule.Quotient.mk_sub] at h1
      rw [h1, map_sub]
      show F (ℓ σ _) - F (ℓ σ _) = _ + (F (vec k₁) - F (vec k₀))
      rw [hk₁, hk₀, hFadd, hFadd]
      abel
  choose kσ hkσ using hint
  obtain ⟨P, hP⟩ := exists_linearMap_simplexChain_of_addCommGroup (X := FlatTorus 2) (n := 1)
    (M := Fin 2 → ℤ) kσ
  let vecHom : (Fin 2 → ℤ) →+ EuclideanSpace ℝ (Fin 2) := AddMonoidHom.mk' vec hvadd
  let : Module ℤ ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 2))).X 1 ⧸ boundariesOne) :=
    AddCommGroup.toIntModule _
  let π : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 2))).X 1 →ₗ[ℤ]
        (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 2))).X 1 ⧸ boundariesOne :=
    { toFun := Submodule.Quotient.mk
      map_add' := fun _ _ => rfl
      map_smul' := fun m a => by
        have h := map_zsmul boundariesOne.mkQ.toAddMonoidHom m a
        rw [← int_smul_eq_zsmul (ModuleCat.isModule _) m a] at h
        exact h }
  have key1 : π = Φ ∘ₗ ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 2))).d 1 0).hom +
        G.toIntLinearMap ∘ₗ P := by
    refine simplexChain_linearMap_ext fun σ => ?_
    simp only [LinearMap.add_apply, LinearMap.comp_apply, π,
      AddMonoidHom.coe_toIntLinearMap, hP, d_simplexChain_one, map_sub, hΦ,
      ContinuousMap.const_apply]
    exact (hkσ σ).2
  have key2 : D = R ∘ₗ ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 2))).d 1 0).hom +
        vecHom.toIntLinearMap ∘ₗ P := by
    refine simplexChain_linearMap_ext fun σ => ?_
    simp only [LinearMap.add_apply, LinearMap.comp_apply, AddMonoidHom.coe_toIntLinearMap, hP,
      d_simplexChain_one, map_sub, hR, ContinuousMap.const_apply]
    have h := (hkσ σ).1
    rw [sub_eq_iff_eq_add] at h
    exact h.trans (add_comm _ _)
  intro c hc
  refine ⟨P c, ?_, fun hPc => ?_⟩
  · have h := LinearMap.congr_fun key2 c
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, hc, map_zero,
      zero_add] at h
    exact h
  · have h := LinearMap.congr_fun key1 c
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, hc, hPc, map_zero,
      map_zero, add_zero] at h
    exact (Submodule.Quotient.mk_eq_zero _).1 h

end Manifold.FlatTorus
