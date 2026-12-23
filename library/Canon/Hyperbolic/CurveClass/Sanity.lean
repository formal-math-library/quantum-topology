/-
Tests of closed curves that represent covering transformations.
-/
import Canon.FundamentalGroup.FreeLoop
import Canon.Hyperbolic.CurveClass
import Canon.Hyperbolic.Cusp
import Canon.Hyperbolic.Cusp.Sanity
import Canon.Hyperbolic.GeneralizedDehnSurgery.Sanity
import Canon.Hyperbolic.Manifold.Sanity
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Lemmas.Hyperbolic.BoundarylessModel
import Canon.Lemmas.Hyperbolic.CurveLift
import Canon.Lemmas.Hyperbolic.CuspModel
import Canon.Lemmas.Hyperbolic.HalfSpaceIsometry
import Canon.Lemmas.Hyperbolic.TruncatedTorus
import Canon.Lemmas.MarkedSurface.TorusLoop.Classify
import Canon.Lemmas.Topology.LoopHomotopyLift

/-!
# Closed curves, covering transformations and slopes: tests

* Slopes: the component of the boundary that carries a slope is a torus
  (`HasSlope.nonempty_homeomorph_torus`) and contains the curve (`HasSlope.mem_boundary`,
  `HasSlope.range_subset_connectedComponentIn`); every pair of integers is the slope of a curve
  on it (`HasSlope.exists_hasSlope`), a curve of slope `(p, q)` represents `m ^ p * l ^ q`
  (`HasSlope.represents`), and conversely a curve of this torus that represents `m ^ p * l ^ q`
  has slope `(p, q)` if the manifold deforms into its interior
  (`HasSlope.hasSlope_iff_represents`). The slope depends only on the free homotopy class in the
  boundary (`HasSlope.of_homotopy`); the reversed curve has slope `(-p, -q)`, the curve run `k`
  times has slope `(k p, k q)`, and exchanging the generators exchanges `p` and `q`
  (`HasSlope.neg`, `HasSlope.zpow`, `HasSlope.swap`). Non-examples: a curve through an interior
  point or on a component that is not compact has no slope (`not_hasSlope_of_mem_interior`,
  `not_hasSlope_of_not_isCompact`), so none in the model of a cusp without boundary
  (`not_hasSlope_boundaryless`), although its horocycles represent `m ^ p * l ^ q`
  (`represents_cuspModel_iff`); there is no slope with respect to a trivial element, in a
  manifold with compact hyperbolic interior, or through a map that is not injective
  (`not_hasSlope_one_left`, `not_hasSlope_of_compactSpace`, `not_hasSlope_of_not_injective`).
  The generators of a slope
  generate the whole group of the cusp: a covering transformation that commutes with `m` is a
  product of powers of `m` and `l` (`HasSlope.exists_eq_zpow_mul_zpow_of_commute`), and there is
  no slope with respect to a pair `(m ^ 2, l)` (`not_hasSlope_sq_left`).
* Representing a covering transformation, in `X` itself, is the correspondence between closed
  curves and covering transformations: a curve that represents `γ` has a lift from a point `p`
  to `γ p` (`Represents.exists_lift`), every closed curve represents some `γ`
  (`exists_represents`), and the elements that it represents form one conjugacy class
  (`Represents.conj`, `Represents.isConj`): the choice of the path and of the homotopy is
  harmless. A constant curve represents the identity and nothing else (`represents_const_one`,
  `Represents.eq_one_of_const`), and the reversed curve represents the inverse
  (`Represents.inv`).
* Examples and values: the closed curve of a path `b` with `b (s + 1) = γ (b s)` represents `γ`
  (`represents_circleLoop`), in particular the horocycle of a parabolic translation
  (`represents_of_translation`); in the model of a rank two cusp the horocycle of the translation
  by `m w₁ + n w₂` represents this translation and no other element
  (`represents_iff_of_translations`), so neither its square nor its inverse.
* Other spaces: representing depends only on the free homotopy class of the curve
  (`Represents.of_homotopy`) and passes to images under continuous maps (`Represents.comp`); in
  a collar `X × [0, 1]` of `X` a curve represents what its projection to `X` does
  (`represents_prod_iff`), while through a constant map the constant curve represents every
  element (`represents_const_of_const`).
* A closed curve with a length on the boundary of a cusp neighbourhood represents a parabolic
  translation of that length (`exists_represents_of_isCurveLength`); a closed curve of `X` has
  such a length exactly when it represents a parabolic translation of the cusp, and the length
  is the modulus of the translation vector (`isCurveLength_iff_exists_represents`).
* The correspondence is complete: every covering transformation is represented by a closed
  curve (`exists_curve_represents`), and two closed curves of `X` that represent the same
  covering transformation are freely homotopic (`Represents.homotopic`), so the free homotopy
  classes of closed curves of `X` correspond to the conjugacy classes of the group. The curve
  that runs `k` times around a curve representing `γ` represents `γ ^ k` (`Represents.zpow`).
* The fundamental group: a closed curve represents `γ` exactly when the class of the projection
  of a path from `p` to `γ p` represents it as a free loop (`represents_iff_representsLoop`).
* A space that deforms into `X`, like a manifold with interior `X`: there a closed curve
  represents at most one conjugacy class (`Represents.isConj_of_homotopy_leftInverse`), and has
  at most one slope, whatever the group (`HasSlope.unique_of_homotopy_leftInverse`): conjugate
  elements of the group of a cusp are equal (`IsCuspGenerators.eq_and_eq_of_isConj`).
* Models with nothing assumed: in the orbit space `cuspModel w₁ w₂ h` of the translations by
  `w₁` and `w₂` the horocycle of `p w₁ + q w₂` has the slope `(p, q)` and no other
  as a covering transformation (`represents_cuspModel_iff`); a slope with respect to `m` and `l`
  in a manifold with this interior forces them to generate the whole group (`exists_eq_zpow_mul_zpow_of_hasSlope_cuspModel`), and the
  translations by `2 w₁` and `w₂`, independent but generating a subgroup of index two, give no
  slope to any curve (`not_hasSlope_cuspModel_two_mul`); in the orbit space `rankOneModel` of
  the translation by `1` its horocycle represents it and not its inverse
  (`represents_rankOneModel`).
* A manifold with boundary, with nothing assumed: the model `cuspModel w₁ w₂ h` cut off along
  the torus of height one (`Hyperbolic.TruncatedCusp`) has this torus as its boundary, and its
  interior is the image of an embedding of the whole model. The closed curve
  `e^{2πis} ↦ (z₀ + s (p w₁ + q w₂), 1)` lies on the boundary torus
  (`circleLoop_notMem_interior_truncatedCusp`) and has the slope `(p, q)` and no other
  (`hasSlope_truncatedCusp_iff`). A closed curve of the truncated model has slope `(p, q)` with
  respect to the translations by `w₁` and `w₂` exactly when it lies on the boundary and, as a
  curve of the model of the cusp, represents the translation by `p w₁ + q w₂`
  (`hasSlope_truncatedCusp_iff_represents`).
-/

namespace Hyperbolic

open scoped unitInterval

open Real

namespace CompleteStructure

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] {S : CompleteStructure X}

/-! ### Closed curves of `X` -/

/-- A closed curve of `X` that represents a covering transformation `γ` has a lift to `H³` whose
end point is the image under `γ` of its starting point. -/
theorem Represents.exists_lift {c : Circle → X} {γ : S.Γ} (h : S.Represents id c γ) :
    ∃ b : C(I, UpperHalfSpace), (∀ s : I, S.proj (b s) = c (Circle.exp (2 * π * s))) ∧
      b 1 = (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (b 0) := by
  obtain ⟨a, H, ha, hH0, hH1⟩ := h
  let e : C(I, Circle) := ⟨fun s => Circle.exp (2 * π * s), by fun_prop⟩
  let K : C(I × I, X) := H.comp
    ((e.comp ContinuousMap.snd).prodMk
      ((⟨unitInterval.symm, unitInterval.continuous_symm⟩ : C(I, I)).comp ContinuousMap.fst))
  have hK : ∀ t s, K (t, s) = H (Circle.exp (2 * π * s), unitInterval.symm t) := fun t s => rfl
  obtain ⟨b, hb, hb1⟩ := S.isCoveringMap_proj.exists_lift_of_loop_homotopy K
    (fun t => by simp [hK]) a (fun s => by simp [hK, hH1])
    (g := γ.1) γ.1.continuous
    (fun p => S.proj_eq_proj_iff.2 ⟨γ.1, γ.2, rfl⟩) ha
  exact ⟨b, fun s => by rw [hb, hK]; simp [hH0], hb1⟩

/-- **Uniqueness up to conjugacy.** The covering transformations that a closed curve of `X`
represents are conjugate in the group: the choice of the path and of the homotopy is harmless. -/
theorem Represents.isConj {c : Circle → X} {γ γ' : S.Γ} (h : S.Represents id c γ)
    (h' : S.Represents id c γ') : IsConj γ γ' := by
  obtain ⟨b, hb, hb1⟩ := h.exists_lift
  obtain ⟨b', hb', hb1'⟩ := h'.exists_lift
  obtain ⟨δ, hδ⟩ : ∃ δ : S.Γ, δ.1 (b 0) = b' 0 := by
    obtain ⟨g, hg, hgb⟩ := S.proj_eq_proj_iff.1 ((hb' 0).trans (hb 0).symm)
    exact ⟨⟨g, hg⟩, hgb⟩
  have key : (fun s : I => δ.1 (b s)) = fun s : I => b' s := by
    refine S.isCoveringMap_proj.eq_of_comp_eq (by fun_prop) (by fun_prop) ?_ 0 hδ
    funext s
    simp only [Function.comp_apply, hb']
    rw [← hb s]
    exact S.proj_eq_proj_iff.2 ⟨δ.1, δ.2, rfl⟩
  have h1 : δ.1 (γ.1 (b 0)) = γ'.1 (δ.1 (b 0)) := by
    have := congr_fun key 1
    rw [hb1, hb1', ← hδ] at this
    exact this
  have h2 : δ * γ = γ' * δ := by
    have h3 : ((γ' * δ)⁻¹ * (δ * γ) : S.Γ) = 1 := by
      apply Subtype.ext
      refine S.free _ ((γ' * δ)⁻¹ * (δ * γ) : S.Γ).2 (b 0) ?_
      change (γ'.1 * δ.1)⁻¹ ((δ.1 * γ.1) (b 0)) = b 0
      have h4 : (δ.1 * γ.1) (b 0) = (γ'.1 * δ.1) (b 0) := h1
      rw [h4]
      exact (γ'.1 * δ.1).symm_apply_apply (b 0)
    exact (inv_mul_eq_one.1 h3).symm
  exact isConj_iff.2 ⟨δ, by rw [h2]; group⟩

/-- A closed curve that represents `γ` represents every conjugate of `γ`. -/
theorem Represents.conj {ι : X → M} {c : Circle → M} {γ : S.Γ} (h : S.Represents ι c γ)
    (δ : S.Γ) : S.Represents ι c (δ * γ * δ⁻¹) := by
  obtain ⟨a, H, ha, hH0, hH1⟩ := h
  refine ⟨⟨fun s => δ.1 (a s), by fun_prop⟩, H, ?_, hH0, fun s => ?_⟩
  · change δ.1 (a 1) = (δ.1 * γ.1 * δ.1⁻¹) (δ.1 (a 0))
    rw [ha]
    change _ = δ.1 (γ.1 (δ.1.symm (δ.1 (a 0))))
    rw [IsometryEquiv.symm_apply_apply]
  · rw [hH1]
    exact congrArg ι (S.proj_eq_proj_iff.2 ⟨δ.1, δ.2, rfl⟩).symm

/-- A closed curve that represents a covering transformation is continuous. -/
theorem Represents.continuous {ι : X → M} {c : Circle → M} {γ : S.Γ}
    (h : S.Represents ι c γ) : Continuous c := by
  obtain ⟨a, H, -, hH0, -⟩ := h
  have : c = fun w => H (w, 0) := funext fun w => (hH0 w).symm
  rw [this]
  fun_prop

/-- A constant curve at a point of the image of `ι` represents the identity. -/
theorem represents_const_one (S : CompleteStructure X) {ι : X → M} (x : X) :
    S.Represents ι (fun _ => ι x) 1 := by
  obtain ⟨p, rfl⟩ := S.proj_surjective x
  exact ⟨.const I p, .const _ (ι (S.proj p)), rfl, fun _ => rfl, fun _ => rfl⟩

/-- In `X` itself a constant curve represents the identity only. -/
theorem Represents.eq_one_of_const {x : X} {γ : S.Γ} (h : S.Represents id (fun _ => x) γ) :
    γ = 1 := by
  have h1 : S.Represents id (fun _ : Circle => id x) 1 := S.represents_const_one x
  exact isConj_one_right.1 (h1.isConj h)

/-- In `X` itself, if the group is commutative, a closed curve represents at most one covering
transformation. -/
theorem Represents.eq_of_commute (hS : ∀ g h : S.Γ, g * h = h * g) {c : Circle → X}
    {γ γ' : S.Γ} (h : S.Represents id c γ) (h' : S.Represents id c γ') : γ = γ' := by
  obtain ⟨δ, hδ⟩ := isConj_iff.1 (h.isConj h')
  rw [← hδ, hS δ γ, mul_inv_cancel_right]

/-- Every closed curve of `X` represents a covering transformation. -/
theorem exists_represents (S : CompleteStructure X) {c : Circle → X} (hc : Continuous c) :
    ∃ γ : S.Γ, S.Represents id c γ := by
  let e : C(I, Circle) := ⟨fun s => Circle.exp (2 * π * s), by fun_prop⟩
  obtain ⟨p, hp⟩ := S.proj_surjective (c 1)
  have h0 : ((⟨c, hc⟩ : C(Circle, X)).comp e) 0 = S.proj p := by
    simp [e, hp]
  obtain ⟨b, hb, hb0⟩ := S.isCoveringMap_proj.exists_path_lifts _ p h0
  have hb' : ∀ s : I, S.proj (b s) = c (Circle.exp (2 * π * s)) := fun s => congr_fun hb s
  obtain ⟨g, hg, hgb⟩ := S.proj_eq_proj_iff.1 (((hb' 1).trans (by simp)).trans (hb' 0).symm)
  exact ⟨⟨g, hg⟩, b, (⟨c, hc⟩ : C(Circle, X)).comp ContinuousMap.fst, hgb.symm, fun _ => rfl,
    fun s => (hb' s).symm⟩

/-- The reversed curve represents the inverse. -/
theorem Represents.inv {ι : X → M} {c : Circle → M} {γ : S.Γ} (h : S.Represents ι c γ) :
    S.Represents ι (fun w => c w⁻¹) γ⁻¹ := by
  obtain ⟨a, H, ha, hH0, hH1⟩ := h
  refine ⟨a.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩,
    H.comp ⟨fun x : Circle × I => (x.1⁻¹, x.2), by fun_prop⟩, ?_, fun w => hH0 w⁻¹,
    fun s => ?_⟩
  · change a (unitInterval.symm 1) = (γ.1⁻¹) (a (unitInterval.symm 0))
    rw [unitInterval.symm_one, unitInterval.symm_zero, ha]
    exact (γ.1.symm_apply_apply (a 0)).symm
  · change H ((Circle.exp (2 * π * s))⁻¹, 1) = ι (S.proj (a (unitInterval.symm s)))
    rw [← hH1 (unitInterval.symm s)]
    congr 2
    rw [← Circle.exp_neg, unitInterval.coe_symm_eq, mul_sub, mul_one, sub_eq_add_neg,
      add_comm, Circle.exp_add, Circle.exp_two_pi, mul_one]

/-! ### Free homotopy and other spaces -/

/-- The image of a curve that represents `γ` under a continuous map represents `γ` through the
composite. -/
theorem Represents.comp {M' : Type*} [TopologicalSpace M'] {ι : X → M} {c : Circle → M}
    {γ : S.Γ} (h : S.Represents ι c γ) {f : M → M'} (hf : Continuous f) :
    S.Represents (f ∘ ι) (f ∘ c) γ := by
  obtain ⟨a, H, ha, hH0, hH1⟩ := h
  exact ⟨a, (⟨f, hf⟩ : C(M, M')).comp H, ha, fun w => congrArg f (hH0 w),
    fun s => congrArg f (hH1 s)⟩

/-- A collar: the product `X × [0, 1]` receives `X` as `X × {0}`, and a closed curve
`w ↦ (c w, τ w)` of the product represents exactly the covering transformations that its
projection `c` to `X` represents. So a curve on the far side `X × {1}` of the collar, like a
curve on a boundary torus of a manifold with interior `X`, represents what the curve of `X`
beneath it does. -/
theorem represents_prod_iff {c : Circle → X} {τ : Circle → I} (hτ : Continuous τ) {γ : S.Γ} :
    S.Represents (fun x => (x, (0 : I))) (fun w => (c w, τ w)) γ ↔ S.Represents id c γ := by
  constructor
  · intro h
    exact h.comp continuous_fst
  · rintro ⟨a, H, ha, hH0, hH1⟩
    have hmem : ∀ x : Circle × I, (1 - (x.2 : ℝ)) * (τ x.1 : ℝ) ∈ I := fun x =>
      ⟨mul_nonneg (sub_nonneg.2 x.2.2.2) (τ x.1).2.1,
        mul_le_one₀ (by linarith [x.2.2.1]) (τ x.1).2.1 (τ x.1).2.2⟩
    refine ⟨a, ⟨fun x => (H x, ⟨(1 - (x.2 : ℝ)) * (τ x.1 : ℝ), hmem x⟩),
      H.continuous.prodMk (Continuous.subtype_mk (by fun_prop) _)⟩, ha, fun w => ?_,
      fun s => ?_⟩
    · refine Prod.ext (hH0 w) (Subtype.ext ?_)
      change (1 - ((0 : I) : ℝ)) * (τ w : ℝ) = τ w
      simp
    · refine Prod.ext (hH1 s) (Subtype.ext ?_)
      change (1 - ((1 : I) : ℝ)) * (τ (Circle.exp (2 * π * s)) : ℝ) = 0
      simp

/-- Through a constant map every covering transformation is represented by the constant curve:
outside `X` a curve may represent several conjugacy classes. -/
theorem represents_const_of_const (S : CompleteStructure X) (y : M) (γ : S.Γ) :
    S.Represents (fun _ : X => y) (fun _ => y) γ := by
  let p : UpperHalfSpace := UpperHalfSpace.mk 0 1 one_pos
  let a : Path p (γ.1 p) := PathConnectedSpace.somePath p (γ.1 p)
  exact ⟨a, .const _ y, by simp, fun _ => rfl, fun _ => rfl⟩

/-! ### Examples -/

/-- **Example.** The closed curve of a path that `γ` moves forward by one period: if `b` is a
continuous curve in `H³` with `b (s + 1) = γ (b s)`, then the closed curve of `X` that passes
through the projection of `b s` at `e^{2πis}` represents `γ`. -/
theorem represents_circleLoop {b : ℝ → UpperHalfSpace} (hb : Continuous b) {γ : S.Γ}
    (hbγ : ∀ s, b (s + 1) = (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (b s)) :
    S.Represents id (circleLoop fun s => S.proj (b s)) γ := by
  have hper : Function.Periodic (fun s : ℝ => S.proj (b s)) 1 := fun s => by
    change S.proj (b (s + 1)) = S.proj (b s)
    rw [hbγ]
    exact S.proj_eq_proj_iff.2 ⟨γ.1, γ.2, rfl⟩
  have hcont : Continuous fun s : ℝ => S.proj (b s) := S.continuous_proj.comp hb
  refine ⟨⟨fun s : I => b s, by fun_prop⟩,
    ⟨fun x => circleLoop (fun s => S.proj (b s)) x.1,
      (continuous_circleLoop hcont hper).comp continuous_fst⟩, ?_, fun _ => rfl, fun s => ?_⟩
  · change b ((1 : I) : ℝ) = γ.1 (b ((0 : I) : ℝ))
    rw [← hbγ]
    simp
  · exact circleLoop_exp hper s

/-- **Example.** The horocycle of a parabolic translation: if `γ` is the translation by `w` in
the coordinate `g`, a closed curve that passes through the point `g (z₀ + s w, 1)` at
`e^{2πis}`, for every `s`, represents `γ`. -/
theorem represents_of_translation {g : Matrix.SpecialLinearGroup (Fin 2) ℂ} {γ : S.Γ} {w : ℂ}
    (hγw : ∀ p, (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g • p) = g • UpperHalfSpace.shift w p)
    (z₀ : ℂ) (c : Circle → X)
    (hc : ∀ s : ℝ, c (Circle.exp (2 * π * s)) =
      S.proj (g • UpperHalfSpace.mk (z₀ + s * w) 1 one_pos)) :
    S.Represents id c γ := by
  rw [eq_circleLoop hc]
  exact represents_circleLoop ((continuous_const_smul g).comp (continuous_horizontalLine z₀ w))
    (smul_horizontalLine_add_one hγw z₀)

/-- **A slope with a length represents a parabolic translation of that length.** A closed curve
that has the length `ℓ` on the boundary of a cusp neighbourhood represents an element of the
group that is the translation by some `w` with `|w| = ℓ` in the coordinate of the horoball. -/
theorem exists_represents_of_isCurveLength {C : Set X} {ι : X → M} {c : Circle → M} {ℓ : ℝ}
    (hℓ : S.IsCurveLength C ι c ℓ) :
    ∃ (γ : S.Γ) (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (w : ℂ),
      (∀ p, (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g • p) = g • UpperHalfSpace.shift w p) ∧
      ‖w‖ = ℓ ∧ S.Represents ι c γ := by
  obtain ⟨g, γ, z₀, w, H, -, -, hγ, hγw, -, hH0, hH1, rfl⟩ := hℓ
  refine ⟨⟨γ, hγ⟩, g, w, hγw, rfl,
    ⟨fun s : I => g • UpperHalfSpace.mk (z₀ + (s : ℝ) * w) 1 one_pos,
      ((continuous_const_smul g).comp (continuous_horizontalLine z₀ w)).comp
        continuous_subtype_val⟩, H, ?_, hH0, fun s => hH1 s⟩
  have h := smul_horizontalLine_add_one hγw z₀ 0
  simpa using h

/-! ### Slopes -/

section Slope

open scoped Manifold

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]

/-- A slope is taken in a topological 3-manifold with boundary, so the manifold is Hausdorff
with countable basis. -/
theorem HasSlope.isTopologicalManifold {ι : X → N} {c : Circle → N} {m l : S.Γ} {p q : ℤ}
    (h : S.HasSlope ι c m l p q) : TopManifold.IsTopologicalManifold 3 N :=
  h.1

/-- A slope is taken in a manifold whose interior is `X`: the map is an embedding. -/
theorem HasSlope.isEmbedding {ι : X → N} {c : Circle → N} {m l : S.Γ} {p q : ℤ}
    (h : S.HasSlope ι c m l p q) : Topology.IsEmbedding ι :=
  h.2.1

/-- A slope is taken in a manifold whose interior is `X`: the image of the map is the
interior. -/
theorem HasSlope.range_eq {ι : X → N} {c : Circle → N} {m l : S.Γ} {p q : ℤ}
    (h : S.HasSlope ι c m l p q) : Set.range ι = (𝓡∂ 3).interior N :=
  h.2.2.1

/-- A slope is taken with respect to generators of the group of a cusp. -/
theorem HasSlope.isCuspGenerators {ι : X → N} {c : Circle → N} {m l : S.Γ} {p q : ℤ}
    (h : S.HasSlope ι c m l p q) : S.IsCuspGenerators m l :=
  h.2.2.2.1

/-- A closed curve with a slope is continuous. -/
theorem HasSlope.continuous {ι : X → N} {c : Circle → N} {m l : S.Γ} {p q : ℤ}
    (h : S.HasSlope ι c m l p q) : Continuous c :=
  h.represents.continuous

/-- A closed curve with a slope lies on one component of the boundary: in the sources, on one
of the boundary tori. -/
theorem HasSlope.range_subset_connectedComponentIn {ι : X → N} {c : Circle → N} {m l : S.Γ}
    {p q : ℤ} (h : S.HasSlope ι c m l p q) :
    Set.range c ⊆ connectedComponentIn ((𝓡∂ 3).boundary N) (c 1) :=
  (isPreconnected_range h.continuous).subset_connectedComponentIn ⟨1, rfl⟩
    (Set.range_subset_iff.2 h.mem_boundary)

/-- **Non-example.** A closed curve through an interior point has no slope: slopes are those of
the curves on the boundary. -/
theorem not_hasSlope_of_mem_interior {ι : X → N} {c : Circle → N} {w : Circle}
    (hw : c w ∈ (𝓡∂ 3).interior N) {m l : S.Γ} {p q : ℤ} : ¬ S.HasSlope ι c m l p q := fun h =>
  Set.disjoint_left.1 ((𝓡∂ 3).disjoint_interior_boundary (M := N)) hw (h.mem_boundary w)

/-- **Non-example.** No closed curve has a slope with respect to a trivial element: the slopes
are taken with respect to generators of the group of a cusp. -/
theorem not_hasSlope_one_left {ι : X → N} {c : Circle → N} {l : S.Γ} {p q : ℤ} :
    ¬ S.HasSlope ι c 1 l p q := fun h =>
  not_isCuspGenerators_one_left l h.isCuspGenerators

/-- **Non-example.** In a manifold whose interior is a compact hyperbolic manifold no closed
curve has a slope: there is no cusp. -/
theorem not_hasSlope_of_compactSpace [CompactSpace X] {ι : X → N} {c : Circle → N}
    {m l : S.Γ} {p q : ℤ} : ¬ S.HasSlope ι c m l p q := fun h =>
  not_isCuspGenerators_of_compactSpace m l h.isCuspGenerators

/-- **Non-example.** A map that is not injective, such as a constant map of a space with two
points, gives no slope: the map has to identify `X` with the interior of the manifold. -/
theorem not_hasSlope_of_not_injective {ι : X → N} (hι : ¬ Function.Injective ι)
    {c : Circle → N} {m l : S.Γ} {p q : ℤ} : ¬ S.HasSlope ι c m l p q := fun h =>
  hι h.isEmbedding.injective

/-- **Non-example.** No closed curve has a slope with respect to the square of a covering
transformation and another one: such a pair generates a proper subgroup of the group of a cusp,
of index two if the two are independent translations, and a slope is taken with respect to
generators of the whole group of the cusp. -/
theorem not_hasSlope_sq_left {ι : X → N} {c : Circle → N} {m l : S.Γ} {p q : ℤ} :
    ¬ S.HasSlope ι c (m ^ 2) l p q := fun h =>
  not_isCuspGenerators_sq m l h.isCuspGenerators

/-- The generators of a slope generate the whole group of the cusp: a covering transformation
that commutes with `m` is a product of powers of `m` and `l`. -/
theorem HasSlope.exists_eq_zpow_mul_zpow_of_commute {ι : X → N} {c : Circle → N} {m l : S.Γ}
    {p q : ℤ} (h : S.HasSlope ι c m l p q) {γ : S.Γ} (hγ : Commute γ m) :
    ∃ x y : ℤ, γ = m ^ x * l ^ y := by
  obtain ⟨g, a, b, hab, hm, hl, hsep⟩ := h.isCuspGenerators
  have hcomm : (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) * (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) =
      (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) * γ := congrArg Subtype.val hγ.eq
  have hmem := hsep γ γ.2 (image_horoball_inter_horoball_nonempty_of_mul_eq_mul (hab.ne_zero 0)
    (hab.ne_zero 0) hm hm hcomm)
  rw [mem_closure_pair_iff_of_shift hm hl] at hmem
  obtain ⟨x, y, hxy⟩ := hmem
  refine ⟨x, y, Subtype.ext (IsometryEquiv.ext fun r => ?_)⟩
  have hr : r = g • (g⁻¹ • r) := (smul_inv_smul g r).symm
  rw [hr, hxy]
  exact (zpow_mul_zpow_apply_smul hm hl x y _).symm

/-- **The boundary component of a slope is a torus.** -/
theorem HasSlope.nonempty_homeomorph_torus {ι : X → N} {c : Circle → N} {m l : S.Γ} {p q : ℤ}
    (h : S.HasSlope ι c m l p q) :
    Nonempty ((Circle × Circle) ≃ₜ ↥(connectedComponentIn ((𝓡∂ 3).boundary N) (c 1))) := by
  obtain ⟨-, -, -, -, f, hf, hT, -⟩ := h
  exact ⟨hf.toHomeomorph.trans (Homeomorph.setCongr hT)⟩

/-- **Non-example.** A curve on a boundary component that is not compact, so not a torus, has no
slope. -/
theorem not_hasSlope_of_not_isCompact {ι : X → N} {c : Circle → N}
    (hc : ¬ IsCompact (connectedComponentIn ((𝓡∂ 3).boundary N) (c 1))) {m l : S.Γ} {p q : ℤ} :
    ¬ S.HasSlope ι c m l p q := fun h => by
  obtain ⟨-, -, -, -, f, hf, hT, -⟩ := h
  exact hc (hT ▸ isCompact_range hf.continuous)

/-- A curve of slope `(1, 0)` represents `m`. -/
theorem HasSlope.represents_left {ι : X → N} {c : Circle → N} {m l : S.Γ}
    (h : S.HasSlope ι c m l 1 0) : S.Represents ι c m := by
  simpa using h.represents

/-- A curve of slope `(0, 1)` represents `l`. -/
theorem HasSlope.represents_right {ι : X → N} {c : Circle → N} {m l : S.Γ}
    (h : S.HasSlope ι c m l 0 1) : S.Represents ι c l := by
  simpa using h.represents

/-- **All slopes occur on the torus.** If some curve of a boundary torus has a slope, then for
all integers `a` and `b` some curve of the same torus has slope `(a, b)`, in particular some
curve represents `m` and some curve represents `l`. -/
theorem HasSlope.exists_hasSlope {ι : X → N} {c : Circle → N} {m l : S.Γ} {p q : ℤ}
    (h : S.HasSlope ι c m l p q) (a b : ℤ) :
    ∃ c' : Circle → N, Set.range c' ⊆ connectedComponentIn ((𝓡∂ 3).boundary N) (c 1) ∧
      S.HasSlope ι c' m l a b := by
  obtain ⟨h1, h2, h3, h4, f, hf, hT, hr, k, hk, -⟩ := h
  refine ⟨fun w => f (w ^ a, w ^ b), fun _ ⟨w, hw⟩ => hT ▸ hw ▸ Set.mem_range_self _,
    h1, h2, h3, h4, f, hf, ?_, hr, ⟨fun w => (w ^ a, w ^ b), by fun_prop⟩, fun _ => rfl,
    ContinuousMap.Homotopic.refl _⟩
  rw [hT, connectedComponentIn_eq
    (hT ▸ Set.mem_range_self _ : f ((1 : Circle) ^ a, (1 : Circle) ^ b) ∈ _)]

/-- The slope depends only on the free homotopy class of the curve on the boundary: a curve that
is freely homotopic within the boundary to a curve of slope `(p, q)` has slope `(p, q)`. -/
theorem HasSlope.of_homotopy {ι : X → N} {c c' : Circle → N} {m l : S.Γ} {p q : ℤ}
    (h : S.HasSlope ι c m l p q) (F : C(Circle × I, N))
    (hF : ∀ x, F x ∈ (𝓡∂ 3).boundary N) (hF0 : ∀ w, F (w, 0) = c w)
    (hF1 : ∀ w, F (w, 1) = c' w) : S.HasSlope ι c' m l p q := by
  obtain ⟨h1, h2, h3, h4, f, hf, hT, hr, k, hk, hK⟩ := h
  have hsub : Set.range F ⊆ Set.range f := by
    rw [hT]
    exact (isPreconnected_range F.continuous).subset_connectedComponentIn ⟨(1, 0), hF0 1⟩
      (Set.range_subset_iff.2 hF)
  let G : C(Circle × I, Circle × Circle) :=
    ⟨fun x => hf.toHomeomorph.symm ⟨F x, hsub (Set.mem_range_self x)⟩,
      hf.toHomeomorph.symm.continuous.comp (F.continuous.subtype_mk _)⟩
  have hG : ∀ x, f (G x) = F x := fun x =>
    congrArg Subtype.val
      (hf.toHomeomorph.apply_symm_apply ⟨F x, hsub (Set.mem_range_self x)⟩)
  have hmem : c' 1 ∈ connectedComponentIn ((𝓡∂ 3).boundary N) (c 1) :=
    hT ▸ hF1 1 ▸ hsub (Set.mem_range_self _)
  have hGk : k.Homotopic (G.comp ⟨fun w => (w, 1), by fun_prop⟩) :=
    ⟨{ toFun := fun x => G (x.2, x.1)
       continuous_toFun := G.continuous.comp (continuous_snd.prodMk continuous_fst)
       map_zero_left := fun w => hf.injective ((hG _).trans ((hF0 w).trans (hk w).symm))
       map_one_left := fun _ => rfl }⟩
  exact ⟨h1, h2, h3, h4, f, hf, hT.trans (connectedComponentIn_eq hmem), hr,
    G.comp ⟨fun w => (w, 1), by fun_prop⟩, fun w => (hG _).trans (hF1 w), hGk.symm.trans hK⟩

/-- The reversed curve has the opposite slope. -/
theorem HasSlope.neg {ι : X → N} {c : Circle → N} {m l : S.Γ} {p q : ℤ}
    (h : S.HasSlope ι c m l p q) : S.HasSlope ι (fun w => c w⁻¹) m l (-p) (-q) := by
  obtain ⟨h1, h2, h3, h4, f, hf, hT, hr, k, hk, hK⟩ := h
  let v : C(Circle, Circle) := ⟨fun w => w⁻¹, continuous_inv⟩
  refine ⟨h1, h2, h3, h4, f, hf, ?_, hr, k.comp v, fun w => hk w⁻¹, ?_⟩
  · simpa using hT
  · have e : (⟨fun w => (w ^ (-p), w ^ (-q)), by fun_prop⟩ : C(Circle, Circle × Circle)) =
        (⟨fun w => (w ^ p, w ^ q), by fun_prop⟩ : C(Circle, Circle × Circle)).comp v := by
      ext w : 1
      simp [v]
    rw [e]
    exact hK.comp (ContinuousMap.Homotopic.refl v)

/-- Exchanging the generators exchanges the two coordinates of the slope. -/
theorem HasSlope.swap {ι : X → N} {c : Circle → N} {m l : S.Γ} {p q : ℤ}
    (h : S.HasSlope ι c m l p q) : S.HasSlope ι c l m q p := by
  have hcomm := h.isCuspGenerators.commute
  obtain ⟨h1, h2, h3, h4, f, hf, hT, hr, k, hk, hK⟩ := h
  let v : C(Circle × Circle, Circle × Circle) := ⟨Prod.swap, continuous_swap⟩
  refine ⟨h1, h2, h3, h4.symm, fun z => f z.swap,
    hf.comp (Homeomorph.prodComm Circle Circle).isEmbedding, ?_, fun a b => ?_, v.comp k,
    fun w => by simpa [v] using hk w, ?_⟩
  · rw [← hT]
    exact Prod.swap_surjective.range_comp f
  · rw [← (hcomm.zpow_zpow b a).eq]
    exact hr b a
  · exact (ContinuousMap.Homotopic.refl v).comp hK

end Slope

end CompleteStructure

/-! ### The model of a rank two cusp -/

section Lattice

open CompleteStructure UpperHalfSpace

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {w₁ w₂ : ℂ}

/-- **Value.** In the model of a rank two cusp, whose group consists of the translations by
`m w₁ + n w₂` with `m`, `n` integers, a closed curve that passes through the point
`(z₀ + s (m w₁ + n w₂), a)` at `e^{2πis}`, for every `s`, represents the translation by
`m w₁ + n w₂` and no other element of the group: neither its square nor its inverse, unless the
translation is the identity. -/
theorem represents_iff_of_translations
    (hS : ∀ γ : UpperHalfSpace ≃ᵢ UpperHalfSpace,
      γ ∈ S.Γ ↔ ∃ m n : ℤ, γ = translation (m * w₁ + n * w₂))
    (a : ℝ) (ha : 0 < a) (m n : ℤ) (z₀ : ℂ) (c : Circle → X)
    (hc : ∀ s : ℝ, c (Circle.exp (2 * π * s)) =
      S.proj (UpperHalfSpace.mk (z₀ + s * (m * w₁ + n * w₂)) a ha)) (γ : S.Γ) :
    S.Represents id c γ ↔
      (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) = translation (m * w₁ + n * w₂) := by
  have hcomm : ∀ g h : S.Γ, g * h = h * g := by
    intro g h
    obtain ⟨m₁, n₁, h₁⟩ := (hS g.1).1 g.2
    obtain ⟨m₂, n₂, h₂⟩ := (hS h.1).1 h.2
    apply Subtype.ext
    change g.1 * h.1 = h.1 * g.1
    rw [h₁, h₂, ← translation_add, ← translation_add, add_comm]
  have hmem : translation (m * w₁ + n * w₂) ∈ S.Γ := (hS _).2 ⟨m, n, rfl⟩
  have key : S.Represents id c ⟨translation (m * w₁ + n * w₂), hmem⟩ := by
    have hb : Continuous fun s : ℝ =>
        UpperHalfSpace.mk (z₀ + s * (m * w₁ + n * w₂)) a ha :=
      Continuous.subtype_mk (by fun_prop) _
    rw [eq_circleLoop hc]
    refine represents_circleLoop hb fun s => ?_
    change _ = translation (m * w₁ + n * w₂) _
    apply UpperHalfSpace.ext
    · rw [translation_apply_z, mk_z, mk_z]
      push_cast
      ring
    · rw [translation_apply_t, mk_t, mk_t]
  constructor
  · intro h
    exact congrArg Subtype.val (h.eq_of_commute hcomm key)
  · intro h
    have e : γ = ⟨translation (m * w₁ + n * w₂), hmem⟩ := Subtype.ext h
    rw [e]
    exact key

/-- **Value.** In the model of a rank two cusp whose group is generated by the translations `m`
and `l` by `w₁` and `w₂`, linearly independent over `ℝ`, these generate the group of the cusp,
and a closed curve that passes through the point `(z₀ + s (p w₁ + q w₂), a)` at `e^{2πis}`, for
every `s`, represents `m ^ p * l ^ q` and no other product of powers of `m` and `l`. -/
theorem isCuspGenerators_and_represents_iff_of_translations (hli : LinearIndependent ℝ ![w₁, w₂])
    (hS : ∀ γ : UpperHalfSpace ≃ᵢ UpperHalfSpace,
      γ ∈ S.Γ ↔ ∃ m n : ℤ, γ = translation (m * w₁ + n * w₂))
    (a : ℝ) (ha : 0 < a) (p q : ℤ) (z₀ : ℂ) (c : Circle → X)
    (hc : ∀ s : ℝ, c (Circle.exp (2 * π * s)) =
      S.proj (UpperHalfSpace.mk (z₀ + s * (p * w₁ + q * w₂)) a ha))
    {m l : S.Γ} (hm : (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) = translation w₁)
    (hl : (l : UpperHalfSpace ≃ᵢ UpperHalfSpace) = translation w₂) (p' q' : ℤ) :
    S.IsCuspGenerators m l ∧
      (S.Represents id c (m ^ p' * l ^ q') ↔ p' = p ∧ q' = q) := by
  have hml : S.IsCuspGenerators m l := by
    refine isCuspGenerators_of_translations (a := w₁) (b := w₂) (fun x => ?_) (fun x => ?_) hli
      fun γ hγ => ?_
    · rw [hm, translation_apply]
    · rw [hl, translation_apply]
    · rw [hm, hl]
      obtain ⟨i, j, rfl⟩ := (hS γ).1 hγ
      exact mem_closure_pair_translation.2 ⟨i, j, rfl⟩
  refine ⟨hml, ?_⟩
  rw [represents_iff_of_translations hS a ha p q z₀ c hc]
  have e : ((m ^ p' * l ^ q' : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) =
      translation (p' * w₁ + q' * w₂) := by
    rw [Subgroup.coe_mul, Subgroup.coe_zpow, Subgroup.coe_zpow, hm, hl, translation_zpow,
      translation_zpow, ← translation_add]
  rw [e]
  constructor
  · intro h
    have h1 := congrArg (fun γ : UpperHalfSpace ≃ᵢ UpperHalfSpace =>
      (γ (UpperHalfSpace.mk 0 1 one_pos)).z) h
    simp only [translation_apply_z, mk_z, zero_add] at h1
    have h2 : ((p' : ℝ) - p) • w₁ + ((q' : ℝ) - q) • w₂ = 0 := by
      simp only [Complex.real_smul]
      push_cast
      linear_combination h1
    obtain ⟨h3, h4⟩ := LinearIndependent.pair_iff.1 hli _ _ h2
    exact ⟨by exact_mod_cast sub_eq_zero.1 h3, by exact_mod_cast sub_eq_zero.1 h4⟩
  · rintro ⟨rfl, rfl⟩
    rfl

end Lattice

/-! ### The correspondence with conjugacy classes, powers and other links -/

namespace CompleteStructure

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] {S : CompleteStructure X}

/-- Every covering transformation is represented by a closed curve of `X`: the projection of a
path of `H³` from a point `p` to `γ p`, closed up. -/
theorem exists_curve_represents (S : CompleteStructure X) (γ : S.Γ) :
    ∃ c : Circle → X, S.Represents id c γ := by
  let p : UpperHalfSpace := UpperHalfSpace.mk 0 1 one_pos
  let a : Path p (γ.1 p) := PathConnectedSpace.somePath p (γ.1 p)
  have ha : a.toContinuousMap 1 = γ.1 (a.toContinuousMap 0) := by simp
  exact ⟨_, represents_circleLoop (continuous_equivariantExtension ha)
    (equivariantExtension_add_one γ.1 a.toContinuousMap)⟩

/-- **Powers.** If the closed curve `c` represents `γ`, the closed curve `w ↦ c (w ^ k)`, which
runs `k` times around `c`, backwards if `k` is negative, represents `γ ^ k`. -/
theorem Represents.zpow {ι : X → M} {c : Circle → M} {γ : S.Γ} (h : S.Represents ι c γ)
    (k : ℤ) : S.Represents ι (fun w => c (w ^ k)) (γ ^ k) := by
  obtain ⟨b, H, hb, hbγ, hH0, hH1⟩ := S.represents_iff_exists_equivariant.1 h
  refine S.represents_iff_exists_equivariant.2 ⟨fun s => b (k * s),
    ⟨fun x => H (x.1 ^ k, x.2), H.continuous.comp
      (((continuous_zpow k).comp continuous_fst).prodMk continuous_snd)⟩,
    hb.comp (continuous_const.mul continuous_id), fun s => ?_, fun w => hH0 _, fun s => ?_⟩
  · change b (k * (s + 1)) = ((γ ^ k : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) (b (k * s))
    rw [show (k : ℝ) * (s + 1) = k * s + k by ring, apply_add_intCast_of_apply_add_one hbγ,
      Subgroup.coe_zpow]
  · change H (Circle.exp (2 * π * s) ^ k, 1) = _
    rw [← Circle.exp_intCast_mul, show (k : ℝ) * (2 * π * s) = 2 * π * (k * s) by ring, hH1]

/-- **The covering transformation determines the free homotopy class.** Two closed curves of
`X` that represent the same covering transformation are freely homotopic. With
`exists_represents`, `Represents.isConj`, `Represents.conj` and `Represents.of_homotopy`, the
free homotopy classes of closed curves of `X` correspond to the conjugacy classes of the
group. -/
theorem Represents.homotopic {c c' : C(Circle, X)} {γ : S.Γ} (h : S.Represents id c γ)
    (h' : S.Represents id c' γ) : c.Homotopic c' := by
  obtain ⟨a, H, ha, hH0, hH1⟩ := h
  obtain ⟨a', H', ha', hH0', hH1'⟩ := h'
  have e : c.Homotopic (H.comp ⟨fun w => (w, 1), by fun_prop⟩) :=
    ⟨{ toFun := fun x => H (x.2, x.1)
       continuous_toFun := H.continuous.comp (continuous_snd.prodMk continuous_fst)
       map_zero_left := hH0
       map_one_left := fun _ => rfl }⟩
  have e' : c'.Homotopic (H'.comp ⟨fun w => (w, 1), by fun_prop⟩) :=
    ⟨{ toFun := fun x => H' (x.2, x.1)
       continuous_toFun := H'.continuous.comp (continuous_snd.prodMk continuous_fst)
       map_zero_left := hH0'
       map_one_left := fun _ => rfl }⟩
  exact e.trans ((S.homotopic_of_apply_one_eq γ.2 ha ha' hH1 hH1').trans e'.symm)

/-- **A space that deforms into `X`.** Let `r : M → X` be a continuous map such that `r ∘ ι` is
homotopic to the identity of `X`, as for the inclusion `ι` of the interior `X` of a manifold
with boundary. Then `r` carries a closed curve of `M` that represents `γ` to a closed curve of
`X` that represents `γ`. -/
theorem Represents.comp_of_homotopy_leftInverse {ι : X → M} {c : Circle → M} {γ : S.Γ}
    (h : S.Represents ι c γ) (r : C(M, X)) (K : C(X × I, X))
    (hK0 : ∀ x, K (x, 0) = r (ι x)) (hK1 : ∀ x, K (x, 1) = x) :
    S.Represents id (fun w => r (c w)) γ := by
  obtain ⟨b, H, hb, hbγ, hH0, hH1⟩ := S.represents_iff_exists_equivariant.1 h
  have hper : Function.Periodic (fun s : ℝ => S.proj (b s)) 1 := fun s => by
    change S.proj (b (s + 1)) = S.proj (b s)
    rw [hbγ, S.proj_apply_of_mem γ.2]
  have hL : Continuous (circleLoop fun s : ℝ => S.proj (b s)) :=
    continuous_circleLoop (S.proj_continuous.comp hb) hper
  have hHL : ∀ w, H (w, 1) = ι (circleLoop (fun s : ℝ => S.proj (b s)) w) := by
    intro w
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
    have e : θ = 2 * π * (θ / (2 * π)) := by
      have := Real.pi_pos
      field_simp
    rw [e, hH1, circleLoop_exp hper]
  have h0 : S.Represents id (circleLoop fun s : ℝ => S.proj (b s)) γ :=
    represents_circleLoop hb hbγ
  have h1 : S.Represents id (fun w => r (ι (circleLoop (fun s : ℝ => S.proj (b s)) w))) γ :=
    h0.of_homotopy
      ⟨fun x => K (circleLoop (fun s : ℝ => S.proj (b s)) x.1, unitInterval.symm x.2),
        K.continuous.comp ((hL.comp continuous_fst).prodMk
          (unitInterval.continuous_symm.comp continuous_snd))⟩
      (fun w => by
        change K (_, unitInterval.symm 0) = _
        rw [unitInterval.symm_zero, hK1])
      (fun w => by
        change K (_, unitInterval.symm 1) = _
        rw [unitInterval.symm_one, hK0])
  exact h1.of_homotopy
    ⟨fun x => r (H (x.1, unitInterval.symm x.2)), r.continuous.comp (H.continuous.comp
      (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd)))⟩
    (fun w => by
      change r (H (w, unitInterval.symm 0)) = _
      rw [unitInterval.symm_zero, hHL])
    (fun w => by
      change r (H (w, unitInterval.symm 1)) = r (c w)
      rw [unitInterval.symm_one, hH0])

/-- In a space that deforms into `X` a closed curve represents the elements of at most one
conjugacy class: if `r : M → X` is continuous and `r ∘ ι` is homotopic to the identity of `X`,
the covering transformations that a closed curve of `M` represents are conjugate. -/
theorem Represents.isConj_of_homotopy_leftInverse {ι : X → M} {c : Circle → M} {γ γ' : S.Γ}
    (h : S.Represents ι c γ) (h' : S.Represents ι c γ') (r : C(M, X))
    (K : C(X × I, X)) (hK0 : ∀ x, K (x, 0) = r (ι x)) (hK1 : ∀ x, K (x, 1) = x) :
    IsConj γ γ' :=
  (h.comp_of_homotopy_leftInverse r K hK0 hK1).isConj
    (h'.comp_of_homotopy_leftInverse r K hK0 hK1)

/-- Two products of powers of the generators of the group of a cusp that are conjugate in `Γ`
have the same exponents: a covering transformation that conjugates a parabolic translation of
the cusp to another one maps a point of the horoball of the cusp into this horoball, so it lies
in the group of the cusp, which is commutative. -/
theorem IsCuspGenerators.eq_and_eq_of_isConj {m l : S.Γ} (h : S.IsCuspGenerators m l)
    {p q p' q' : ℤ} (hc : IsConj (m ^ p * l ^ q) (m ^ p' * l ^ q')) : p = p' ∧ q = q' := by
  obtain ⟨δ, hδ⟩ := isConj_iff.1 hc
  obtain ⟨g, a, b, hab, hm, hl, hsep⟩ := id h
  have hzero : ∀ x y : ℤ, (x : ℂ) * a + y * b = 0 → x = 0 ∧ y = 0 := by
    intro x y hxy
    rw [LinearIndependent.pair_iff] at hab
    obtain ⟨e1, e2⟩ := hab x y (by
      simp only [Complex.real_smul]
      push_cast
      exact hxy)
    exact ⟨by exact_mod_cast e1, by exact_mod_cast e2⟩
  have h1 := fun r => zpow_mul_zpow_apply_smul hm hl p q r
  have h2 := fun r => zpow_mul_zpow_apply_smul hm hl p' q' r
  have hconj : (δ : UpperHalfSpace ≃ᵢ UpperHalfSpace) *
      ((m : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ p * (l : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ q) =
      (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ p' * (l : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ q' *
        δ := by
    have := congrArg Subtype.val (mul_inv_eq_iff_eq_mul.1 hδ)
    simpa using this
  by_cases h0 : (p : ℂ) * a + q * b = 0
  · obtain ⟨rfl, rfl⟩ := hzero p q h0
    rw [zpow_zero, zpow_zero, mul_one, mul_one, mul_inv_cancel] at hδ
    obtain ⟨e1, e2⟩ := h.zpow_mul_zpow_eq_one hδ.symm
    exact ⟨e1.symm, e2.symm⟩
  · have h0' : (p' : ℂ) * a + q' * b ≠ 0 := by
      intro h0'
      obtain ⟨rfl, rfl⟩ := hzero p' q' h0'
      rw [zpow_zero, zpow_zero, mul_one, mul_inv_eq_one] at hδ
      obtain ⟨e1, e2⟩ := h.zpow_mul_zpow_eq_one (mul_eq_left.1 hδ)
      exact h0 (by rw [e1, e2]; simp)
    have hmem := hsep δ δ.2
      (image_horoball_inter_horoball_nonempty_of_mul_eq_mul h0 h0' h1 h2 hconj)
    rw [mem_closure_pair_iff_of_shift hm hl] at hmem
    obtain ⟨x, y, hxy⟩ := hmem
    have key : (δ : UpperHalfSpace ≃ᵢ UpperHalfSpace)
        (((m : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ p *
          (l : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ q) (g • UpperHalfSpace.mk 0 1 one_pos)) =
        ((m : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ p' *
          (l : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ q')
          ((δ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g • UpperHalfSpace.mk 0 1 one_pos)) :=
      congrFun (congrArg DFunLike.coe hconj) (g • UpperHalfSpace.mk 0 1 one_pos)
    rw [h1, hxy, hxy, h2] at key
    have hz := congrArg UpperHalfSpace.z (smul_left_cancel g key)
    simp only [UpperHalfSpace.shift, UpperHalfSpace.mk_z] at hz
    obtain ⟨e1, e2⟩ := hzero (p - p') (q - q') (by
      push_cast
      linear_combination hz)
    exact ⟨sub_eq_zero.1 e1, sub_eq_zero.1 e2⟩

/-- **The slope is unique.** In a manifold that deforms into its interior `X`, a closed curve
has at most one slope with respect to given generators of the group of a cusp, whatever the
group `Γ`: the two classes `m ^ p * l ^ q` and `m ^ p' * l ^ q'` are conjugate in `Γ`, and
conjugate elements of the group of a cusp are equal. -/
theorem HasSlope.unique_of_homotopy_leftInverse {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) N]
    {ι : X → N} {c : Circle → N} {m l : S.Γ} {p q p' q' : ℤ}
    (h : S.HasSlope ι c m l p q) (h' : S.HasSlope ι c m l p' q') (r : C(N, X))
    (K : C(X × I, X)) (hK0 : ∀ x, K (x, 0) = r (ι x)) (hK1 : ∀ x, K (x, 1) = x) :
    p = p' ∧ q = q' :=
  h.isCuspGenerators.eq_and_eq_of_isConj
    (h.represents.isConj_of_homotopy_leftInverse h'.represents r K hK0 hK1)

/-- The curve that runs `k` times around a curve of slope `(p, q)` has slope `(k p, k q)`. -/
theorem HasSlope.zpow {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) N] {ι : X → N} {c : Circle → N} {m l : S.Γ} {p q : ℤ}
    (h : S.HasSlope ι c m l p q) (k : ℤ) :
    S.HasSlope ι (fun w => c (w ^ k)) m l (k * p) (k * q) := by
  obtain ⟨h1, h2, h3, h4, f, hf, hT, hr, κ, hκ, hK⟩ := h
  let v : C(Circle, Circle) := ⟨fun w => w ^ k, continuous_zpow k⟩
  refine ⟨h1, h2, h3, h4, f, hf, ?_, hr, κ.comp v, fun w => hκ (w ^ k), ?_⟩
  · simpa using hT
  · have e : (⟨fun w => (w ^ (k * p), w ^ (k * q)), by fun_prop⟩ :
          C(Circle, Circle × Circle)) =
        (⟨fun w => (w ^ p, w ^ q), by fun_prop⟩ : C(Circle, Circle × Circle)).comp v := by
      ext w : 1
      simp [v, zpow_mul]
    rw [e]
    exact hK.comp (ContinuousMap.Homotopic.refl v)

/-- **Slopes read in the fundamental group of `X`.** On a boundary torus that has a slope with
respect to `m` and `l`, in a manifold that deforms into its interior, a closed curve of the torus
has slope `(p, q)` exactly when it represents `m ^ p * l ^ q`: every curve of a torus has one
class `(a, b)`, and the group of a cusp embeds in the group `Γ` up to conjugation. -/
theorem HasSlope.hasSlope_iff_represents {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) N] {ι : X → N} {c₀ : Circle → N} {m l : S.Γ}
    {p₀ q₀ : ℤ} (h₀ : S.HasSlope ι c₀ m l p₀ q₀) (r : C(N, X)) (K : C(X × I, X))
    (hK0 : ∀ x, K (x, 0) = r (ι x)) (hK1 : ∀ x, K (x, 1) = x) {c : Circle → N}
    (hc : Continuous c)
    (hcT : Set.range c ⊆ connectedComponentIn ((modelWithCornersEuclideanHalfSpace 3).boundary N)
      (c₀ 1))
    {p q : ℤ} : S.HasSlope ι c m l p q ↔ S.Represents ι c (m ^ p * l ^ q) := by
  refine ⟨HasSlope.represents, fun hrep => ?_⟩
  obtain ⟨h1, h2, h3, h4, f, hf, hT, hr, -⟩ := h₀
  rw [← hT] at hcT
  let k : C(Circle, Circle × Circle) :=
    ⟨fun w => hf.toHomeomorph.symm ⟨c w, hcT (Set.mem_range_self w)⟩,
      hf.toHomeomorph.symm.continuous.comp (hc.subtype_mk _)⟩
  have hk : ∀ w, f (k w) = c w := fun w =>
    congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply ⟨c w, hcT (Set.mem_range_self w)⟩)
  have hmem : c 1 ∈ connectedComponentIn ((modelWithCornersEuclideanHalfSpace 3).boundary N)
      (c₀ 1) := hT ▸ hcT (Set.mem_range_self 1)
  have hab : S.HasSlope ι c m l (Torus.loopClass k 0) (Torus.loopClass k 1) :=
    ⟨h1, h2, h3, h4, f, hf, hT.trans (connectedComponentIn_eq hmem), hr, k, hk,
      Torus.homotopic_powerLoop_iff.2 (by ext i; fin_cases i <;> rfl)⟩
  obtain ⟨ea, eb⟩ := h4.eq_and_eq_of_isConj
    (hab.represents.isConj_of_homotopy_leftInverse hrep r K hK0 hK1)
  rwa [ea, eb] at hab

/-- **The fundamental group.** Let `a` be a path of `H³` from a point `p` to `γ p`, so that its
projection is a loop of `X` at the point `S.proj p`. A closed curve of `X` represents the
covering transformation `γ` exactly when the class of this loop in the fundamental group of `X`
represents the closed curve as a free loop, in the sense of `FundamentalGroup.RepresentsLoop`. -/
theorem represents_iff_representsLoop {γ : S.Γ} {p : UpperHalfSpace}
    (a : Path p ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p)) (c : C(Circle, X)) :
    S.Represents id c γ ↔ FundamentalGroup.RepresentsLoop
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((a.map S.proj_continuous).cast rfl (S.proj_apply_of_mem γ.2 p).symm))) c := by
  have hA : a.toContinuousMap 1 =
      (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (a.toContinuousMap 0) := by
    change a 1 = (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (a 0)
    rw [a.target, a.source]
  constructor
  · rintro ⟨a', H', ha', hH0', hH1'⟩
    have e' : c.Homotopic (H'.comp ⟨fun w => (w, 1), by fun_prop⟩) :=
      ⟨{ toFun := fun x => H' (x.2, x.1)
         continuous_toFun := H'.continuous.comp (continuous_snd.prodMk continuous_fst)
         map_zero_left := hH0'
         map_one_left := fun _ => rfl }⟩
    obtain ⟨ℓ, hℓ⟩ := FundamentalGroup.exists_circleMap
      ((a.map S.proj_continuous).cast rfl (S.proj_apply_of_mem γ.2 p).symm)
    exact FundamentalGroup.representsLoop_iff_exists_homotopic.2 ⟨_, ℓ, rfl, fun t => (hℓ t).symm,
      (S.homotopic_of_apply_one_eq γ.2 hA ha' hℓ hH1').trans e'.symm⟩
  · intro h
    obtain ⟨l, ℓ, hg, hl, hℓc⟩ := FundamentalGroup.representsLoop_iff_exists_homotopic.1 h
    have hhom : l.Homotopic ((a.map S.proj_continuous).cast rfl
        (S.proj_apply_of_mem γ.2 p).symm) := Quotient.exact hg.symm
    have cov := S.proj_isCoveringMap
    have hend := cov.liftPath_apply_one_eq_of_homotopicRel hhom p l.source
      ((a.map S.proj_continuous).cast rfl (S.proj_apply_of_mem γ.2 p).symm).source
    have hlift : a.toContinuousMap = cov.liftPath
        ((a.map S.proj_continuous).cast rfl (S.proj_apply_of_mem γ.2 p).symm).toContinuousMap p
        ((a.map S.proj_continuous).cast rfl (S.proj_apply_of_mem γ.2 p).symm).source :=
      (cov.eq_liftPath_iff' _).mpr ⟨rfl, a.source⟩
    rw [← hlift] at hend
    obtain ⟨F⟩ := hℓc.symm
    refine ⟨cov.liftPath l.toContinuousMap p l.source,
      ⟨fun x => F (x.2, x.1), F.continuous.comp (continuous_snd.prodMk continuous_fst)⟩, ?_,
      fun w => F.apply_zero w, fun s => ?_⟩
    · rw [hend, cov.liftPath_zero]
      exact a.target
    · change F (1, Circle.exp (2 * π * s)) = S.proj (cov.liftPath l.toContinuousMap p l.source s)
      rw [F.apply_one, show S.proj (cov.liftPath l.toContinuousMap p l.source s) = l s from
        congrFun (cov.liftPath_lifts l.toContinuousMap p l.source) s, hl]
      rfl

/-- **Lengths of slopes through covering transformations.** A closed curve of `X` has length
`ℓ` on the boundary of the cusp neighbourhood `C` exactly when it represents an element of the
group that, in the coordinate `g` of a horoball of a cusp with image `C`, is the translation by
a complex number `w ≠ 0` of modulus `ℓ`. -/
theorem isCurveLength_iff_exists_represents {C : Set X} (c : C(Circle, X)) (ℓ : ℝ) :
    S.IsCurveLength C id c ℓ ↔
      ∃ (γ : S.Γ) (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (w : ℂ), S.Represents id c γ ∧
        S.IsCuspHoroball g ∧ C = S.proj '' closedHoroball g ∧
        (∀ p, (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g • p) = g • UpperHalfSpace.shift w p) ∧
        w ≠ 0 ∧ ℓ = ‖w‖ := by
  constructor
  · intro hℓ
    obtain ⟨g, γ, z₀, w, H, hg, hC, hγ, hγw, hw, hH0, hH1, rfl⟩ := hℓ
    exact ⟨⟨γ, hγ⟩, g, w, S.represents_iff_exists_equivariant.2
      ⟨fun s : ℝ => g • UpperHalfSpace.mk (z₀ + s * w) 1 one_pos, H,
        (continuous_const_smul g).comp (continuous_horizontalLine z₀ w),
        smul_horizontalLine_add_one hγw z₀, hH0, hH1⟩, hg, hC, hγw, hw, rfl⟩
  · rintro ⟨γ, g, w, hc, hg, rfl, hγw, hw, rfl⟩
    have hper : Function.Periodic
        (fun s : ℝ => S.proj (g • UpperHalfSpace.mk (0 + s * w) 1 one_pos)) 1 := by
      intro s
      change S.proj (g • UpperHalfSpace.mk (0 + ((s + 1 : ℝ) : ℂ) * w) 1 one_pos) = _
      rw [smul_horizontalLine_add_one hγw 0 s, S.proj_apply_of_mem γ.2]
    have hcont : Continuous fun s : ℝ => g • UpperHalfSpace.mk (0 + s * w) 1 one_pos :=
      (continuous_const_smul g).comp (continuous_horizontalLine 0 w)
    have hL : Continuous (circleLoop fun s : ℝ =>
        S.proj (g • UpperHalfSpace.mk (0 + s * w) 1 one_pos)) :=
      continuous_circleLoop (S.proj_continuous.comp hcont) hper
    have h0 : S.IsCurveLength (S.proj '' closedHoroball g) id
        (circleLoop fun s : ℝ => S.proj (g • UpperHalfSpace.mk (0 + s * w) 1 one_pos)) ‖w‖ :=
      isCurveLength_of_translation S hg γ.2 hγw hw 0 _ fun s => circleLoop_exp hper s
    have hr : S.Represents id (⟨_, hL⟩ : C(Circle, X)) γ :=
      represents_circleLoop hcont (smul_horizontalLine_add_one hγw 0)
    obtain ⟨F⟩ := hr.homotopic hc
    exact isCurveLength_of_homotopy S h0
      ⟨fun x => F (x.2, x.1), F.continuous.comp (continuous_snd.prodMk continuous_fst)⟩
      (fun w => F.apply_zero w) (fun w => F.apply_one w)

end CompleteStructure

/-! ### The models, with nothing assumed -/

section Models

open CompleteStructure UpperHalfSpace

/-- **Value, with nothing assumed.** In the model `cuspModel w₁ w₂ h` of a rank two cusp, with
`m` and `l` the translations by `w₁` and `w₂`, the horocycle
`e^{2πis} ↦ (z₀ + s (p w₁ + q w₂), a)` represents `m ^ p * l ^ q`, and no other product of
powers of `m` and `l`; these two generate the group of the cusp. -/
theorem represents_cuspModel_iff {w₁ w₂ : ℂ} (h : LinearIndependent ℝ ![w₁, w₂]) (a : ℝ)
    (ha : 0 < a) (z₀ : ℂ) (p q p' q' : ℤ) :
    (cuspModel w₁ w₂ h).IsCuspGenerators
        ⟨translation w₁, Subgroup.subset_closure (Set.mem_insert _ _)⟩
        ⟨translation w₂, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩ ∧
      ((cuspModel w₁ w₂ h).Represents id
          (circleLoop fun s : ℝ => (cuspModel w₁ w₂ h).proj
            (UpperHalfSpace.mk (z₀ + s * (p * w₁ + q * w₂)) a ha))
          (⟨translation w₁, Subgroup.subset_closure (Set.mem_insert _ _)⟩ ^ p' *
            ⟨translation w₂, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩ ^ q') ↔
        p' = p ∧ q' = q) := by
  have hS : ∀ γ : UpperHalfSpace ≃ᵢ UpperHalfSpace,
      γ ∈ (cuspModel w₁ w₂ h).Γ ↔ ∃ m n : ℤ, γ = translation (m * w₁ + n * w₂) :=
    fun γ => mem_closure_pair_translation
  have hper : Function.Periodic (fun s : ℝ => (cuspModel w₁ w₂ h).proj
      (UpperHalfSpace.mk (z₀ + s * (p * w₁ + q * w₂)) a ha)) 1 := fun s => by
    have e : UpperHalfSpace.mk (z₀ + ((s + 1 : ℝ) : ℂ) * (p * w₁ + q * w₂)) a ha =
        translation (p * w₁ + q * w₂)
          (UpperHalfSpace.mk (z₀ + (s : ℂ) * (p * w₁ + q * w₂)) a ha) := by
      apply UpperHalfSpace.ext
      · rw [translation_apply_z, mk_z, mk_z]
        push_cast
        ring
      · rw [translation_apply_t, mk_t, mk_t]
    change (cuspModel w₁ w₂ h).proj _ = (cuspModel w₁ w₂ h).proj _
    rw [e]
    exact (cuspModel w₁ w₂ h).proj_apply_of_mem ((hS _).2 ⟨p, q, rfl⟩) _
  exact isCuspGenerators_and_represents_iff_of_translations h hS a ha p q z₀ _
    (fun s => circleLoop_exp hper s) rfl rfl p' q'

/-- **Non-example: a curve off the boundary.** The model of a rank two cusp, seen as a manifold
with empty boundary, is its own interior: there the horocycles represent the elements of the
group of the cusp, but no closed curve has a slope. -/
theorem not_hasSlope_boundaryless {w₁ w₂ : ℂ} (h : LinearIndependent ℝ ![w₁, w₂])
    (c : Circle → (cuspModel w₁ w₂ h).Boundaryless) (m l : (cuspModel w₁ w₂ h).Γ) (p q : ℤ) :
    ¬ (cuspModel w₁ w₂ h).HasSlope (M := (cuspModel w₁ w₂ h).Boundaryless) id c m l p q :=
  not_hasSlope_of_mem_interior (w := 1) <| by
    rw [(cuspModel w₁ w₂ h).interior_boundaryless]
    trivial

/-- **The generators generate the whole group, with nothing assumed.** In the model of a rank
two cusp, if a closed curve of a manifold with this interior has a slope with respect to `m` and
`l`, then every covering transformation is a product of powers of `m` and `l`. -/
theorem exists_eq_zpow_mul_zpow_of_hasSlope_cuspModel {w₁ w₂ : ℂ}
    (h : LinearIndependent ℝ ![w₁, w₂]) {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) N] {ι : _ → N} {c : Circle → N}
    {m l : (cuspModel w₁ w₂ h).Γ} {p q : ℤ} (hs : (cuspModel w₁ w₂ h).HasSlope ι c m l p q)
    (γ : (cuspModel w₁ w₂ h).Γ) : ∃ x y : ℤ, γ = m ^ x * l ^ y := by
  refine hs.exists_eq_zpow_mul_zpow_of_commute (Subtype.ext ?_)
  obtain ⟨i, j, hi⟩ := mem_closure_pair_translation.1 γ.2
  obtain ⟨i', j', hm⟩ := mem_closure_pair_translation.1 m.2
  change (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) * (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) =
    (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) * γ
  rw [hi, hm, ← translation_add, ← translation_add, add_comm]

/-- **Non-example, with nothing assumed.** In the model of a rank two cusp the translations by
`2 w₁` and `w₂` are linearly independent over `ℝ`, but they generate a subgroup of index two of
the group of the cusp: no closed curve, in no manifold with this interior, has a slope with
respect to them. -/
theorem not_hasSlope_cuspModel_two_mul {w₁ w₂ : ℂ} (h : LinearIndependent ℝ ![w₁, w₂])
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] (ι : _ → N)
    (c : Circle → N) (p q : ℤ) :
    LinearIndependent ℝ ![2 * w₁, w₂] ∧
      ¬ (cuspModel w₁ w₂ h).HasSlope ι c
        ⟨translation (2 * w₁), mem_closure_pair_translation.2 ⟨2, 0, by simp⟩⟩
        ⟨translation w₂, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩ p q := by
  constructor
  · rw [LinearIndependent.pair_iff] at h ⊢
    intro s t hst
    obtain ⟨h1, h2⟩ := h (2 * s) t (by
      simp only [Complex.real_smul] at hst ⊢
      push_cast
      linear_combination hst)
    exact ⟨by linarith, h2⟩
  · have e : (⟨translation (2 * w₁), mem_closure_pair_translation.2 ⟨2, 0, by simp⟩⟩ :
        (cuspModel w₁ w₂ h).Γ) =
        ⟨translation w₁, Subgroup.subset_closure (Set.mem_insert _ _)⟩ ^ 2 := by
      apply Subtype.ext
      change translation (2 * w₁) = translation w₁ ^ 2
      rw [two_mul, translation_add, pow_two]
    rw [e]
    exact not_hasSlope_sq_left

/-- **Example and non-example, with nothing assumed.** In the orbit space of `H³` by the
translations by the integers, the closed curve `e^{2πis} ↦ (s, 1)` represents the translation by
`1`, and it does not represent its inverse, the translation by `-1`. -/
theorem represents_rankOneModel :
    rankOneModel.Represents id (circleLoop fun s : ℝ => rankOneModel.proj
        (UpperHalfSpace.mk (s : ℂ) 1 one_pos))
      ⟨translation 1, Subgroup.mem_zpowers _⟩ ∧
    ¬rankOneModel.Represents id (circleLoop fun s : ℝ => rankOneModel.proj
        (UpperHalfSpace.mk (s : ℂ) 1 one_pos))
      ⟨translation 1, Subgroup.mem_zpowers _⟩⁻¹ := by
  have key : rankOneModel.Represents id (circleLoop fun s : ℝ => rankOneModel.proj
      (UpperHalfSpace.mk (s : ℂ) 1 one_pos)) ⟨translation 1, Subgroup.mem_zpowers _⟩ := by
    refine represents_circleLoop (b := fun s : ℝ => UpperHalfSpace.mk (s : ℂ) 1 one_pos)
      (Continuous.subtype_mk (by fun_prop) _) fun s => ?_
    change _ = translation 1 _
    apply UpperHalfSpace.ext
    · rw [translation_apply_z, mk_z, mk_z]
      push_cast
      ring
    · rw [translation_apply_t, mk_t, mk_t]
  refine ⟨key, fun hinv => ?_⟩
  have hcomm : ∀ g h : rankOneModel.Γ, g * h = h * g := by
    intro g h
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 g.2
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 h.2
    apply Subtype.ext
    change g.1 * h.1 = h.1 * g.1
    rw [← hi, ← hj, ← zpow_add, ← zpow_add, add_comm]
  have e : translation 1 = (translation 1)⁻¹ :=
    congrArg Subtype.val (key.eq_of_commute hcomm hinv)
  have e2 : translation ((1 : ℂ) + 1) = 1 := by
    rw [translation_add]
    nth_rewrite 2 [e]
    exact mul_inv_cancel _
  have e3 := (translation_apply_eq_self_iff _ (UpperHalfSpace.mk 0 1 one_pos)).1
    (by rw [e2]; rfl)
  norm_num at e3

end Models

/-! ### The truncated model: a manifold with boundary -/

section TruncatedModel

open scoped Manifold

open CompleteStructure UpperHalfSpace

/-- **A manifold with boundary and its interior.** In the truncated model, whose interior is the
image of the model `cuspModel w₁ w₂ h` under `TruncatedCusp.incl`, a closed curve, on the
boundary torus or not, represents a covering transformation exactly when it represents it as a
curve of the model of the cusp, in which the truncated model lies. -/
theorem represents_truncatedCusp_iff {w₁ w₂ : ℂ} (h : LinearIndependent ℝ ![w₁, w₂])
    (c : Circle → TruncatedCusp w₁ w₂ h) (γ : (cuspModel w₁ w₂ h).Γ) :
    (cuspModel w₁ w₂ h).Represents TruncatedCusp.incl c γ ↔
      (cuspModel w₁ w₂ h).Represents id (fun u => (c u).val) γ := by
  constructor
  · intro hc
    exact hc.comp_of_homotopy_leftInverse ⟨TruncatedCusp.val, TruncatedCusp.continuous_val⟩
      TruncatedCusp.deformation TruncatedCusp.deformation_zero TruncatedCusp.deformation_one
  · intro hc
    have hcont : Continuous c := TruncatedCusp.continuous_iff.2 hc.continuous
    exact (hc.comp TruncatedCusp.continuous_incl).of_homotopy
      (TruncatedCusp.collapse.comp ⟨fun x => (c x.1, x.2),
        (hcont.comp continuous_fst).prodMk continuous_snd⟩)
      (fun w => TruncatedCusp.collapse_zero _) (fun w => TruncatedCusp.collapse_one _)

/-- **Example with boundary, with nothing assumed: the slope (0, 0).** In the truncated model,
with `m` and `l` the translations by `w₁` and `w₂`, a constant curve on the boundary torus has
slope `(0, 0)`: the torus is parametrised by `(e^{2πis}, e^{2πit}) ↦ (s w₁ + t w₂, 1)`. -/
theorem hasSlope_truncatedCusp_const {w₁ w₂ : ℂ} (h : LinearIndependent ℝ ![w₁, w₂]) :
    (cuspModel w₁ w₂ h).HasSlope (M := TruncatedCusp w₁ w₂ h) TruncatedCusp.incl
        (fun _ => TruncatedCusp.torus (1, 1))
        ⟨translation w₁, Subgroup.subset_closure (Set.mem_insert _ _)⟩
        ⟨translation w₂, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩ 0 0 := by
  refine ⟨TruncatedCusp.isTopologicalManifold, TruncatedCusp.isEmbedding_incl,
    TruncatedCusp.range_incl, (represents_cuspModel_iff h 1 one_pos 0 0 0 0 0).1,
    TruncatedCusp.torus, TruncatedCusp.isEmbedding_torus,
    TruncatedCusp.range_torus_eq_connectedComponentIn
      (TruncatedCusp.range_torus ▸ Set.mem_range_self _),
    fun a b => ?_, .const Circle (1, 1), fun _ => rfl, ?_⟩
  · obtain ⟨γ, H, hγ, hH0, hH1⟩ :=
      TruncatedCusp.exists_path_and_homotopy_torus_zpow (h := h) a b
    exact ⟨γ, H, by rwa [TruncatedCusp.coe_zpow_mul_zpow_translation], hH0, hH1⟩
  · have e : (ContinuousMap.const Circle ((1 : Circle), (1 : Circle))) =
        (⟨fun w => (w ^ (0 : ℤ), w ^ (0 : ℤ)), by fun_prop⟩ :
          C(Circle, Circle × Circle)) := by
      ext w : 1
      simp
    rw [e]

/-- **Slopes in a manifold with boundary.** In the truncated model a closed curve has slope
`(p, q)` with respect to the translations by `w₁` and `w₂` exactly when it lies on the boundary
torus and, seen in the model of the cusp, represents the translation by `p w₁ + q w₂`. -/
theorem hasSlope_truncatedCusp_iff_represents {w₁ w₂ : ℂ} (h : LinearIndependent ℝ ![w₁, w₂])
    (c : Circle → TruncatedCusp w₁ w₂ h) (p q : ℤ) :
    (cuspModel w₁ w₂ h).HasSlope TruncatedCusp.incl c
        ⟨translation w₁, Subgroup.subset_closure (Set.mem_insert _ _)⟩
        ⟨translation w₂, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩ p q ↔
      (∀ u, c u ∉ (𝓡∂ 3).interior (TruncatedCusp w₁ w₂ h)) ∧
        (cuspModel w₁ w₂ h).Represents id (fun u => (c u).val)
          (⟨translation w₁, Subgroup.subset_closure (Set.mem_insert _ _)⟩ ^ p *
            ⟨translation w₂, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩ ^ q) := by
  refine ⟨fun hs => ⟨fun _ hu => not_hasSlope_of_mem_interior hu hs,
    (represents_truncatedCusp_iff h c _).1 hs.represents⟩, fun hs => ?_⟩
  refine ((hasSlope_truncatedCusp_const h).hasSlope_iff_represents
    ⟨TruncatedCusp.val, TruncatedCusp.continuous_val⟩ TruncatedCusp.deformation
    TruncatedCusp.deformation_zero TruncatedCusp.deformation_one
    (TruncatedCusp.continuous_iff.2 hs.2.continuous) ?_).2
    ((represents_truncatedCusp_iff h c _).2 hs.2)
  rw [← TruncatedCusp.range_torus_eq_connectedComponentIn
    (TruncatedCusp.range_torus ▸ Set.mem_range_self _), TruncatedCusp.range_torus]
  rintro _ ⟨u, rfl⟩
  rw [← ModelWithCorners.compl_interior]
  exact hs.1 u

/-- **Example with boundary, with nothing assumed.** The model of a rank two cusp, cut off along
the torus of height one, is a 3-manifold whose boundary is this torus and whose interior is the
image of the whole model `cuspModel w₁ w₂ h` under the embedding `TruncatedCusp.incl`. With `m`
and `l` the translations by `w₁` and `w₂`, the closed curve
`e^{2πis} ↦ (z₀ + s (p w₁ + q w₂), 1)` on the boundary torus has slope `(p, q)`, and no other
slope. -/
theorem hasSlope_truncatedCusp_iff {w₁ w₂ : ℂ} (h : LinearIndependent ℝ ![w₁, w₂]) (z₀ : ℂ)
    (p q p' q' : ℤ) :
    (cuspModel w₁ w₂ h).HasSlope (M := TruncatedCusp w₁ w₂ h) TruncatedCusp.incl
        (circleLoop fun s : ℝ =>
          TruncatedCusp.mk (UpperHalfSpace.mk (z₀ + s * (p * w₁ + q * w₂)) 1 one_pos) le_rfl)
        ⟨translation w₁, Subgroup.subset_closure (Set.mem_insert _ _)⟩
        ⟨translation w₂, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩ p' q' ↔
      p' = p ∧ q' = q := by
  rw [hasSlope_truncatedCusp_iff_represents]
  exact ⟨fun hs => (represents_cuspModel_iff h 1 one_pos z₀ p q p' q').2.1 hs.2, fun e =>
    ⟨fun u => TruncatedCusp.mk_notMem_interior rfl,
      (represents_cuspModel_iff h 1 one_pos z₀ p q p' q').2.2 e⟩⟩

/-- The curve of `hasSlope_truncatedCusp_iff` lies on the boundary of the truncated model, which
is therefore not empty. -/
theorem circleLoop_notMem_interior_truncatedCusp {w₁ w₂ : ℂ} (h : LinearIndependent ℝ ![w₁, w₂])
    (z₀ v : ℂ) (u : Circle) :
    circleLoop (fun s : ℝ => (TruncatedCusp.mk
      (UpperHalfSpace.mk (z₀ + s * v) 1 one_pos) le_rfl : TruncatedCusp w₁ w₂ h)) u ∉
        (𝓡∂ 3).interior (TruncatedCusp w₁ w₂ h) :=
  TruncatedCusp.mk_notMem_interior rfl

open scoped unitInterval in
/-- The conventions that slopes read: a path that ends at the image of its start represents the
translation and not its inverse, a curve pushed along a collar represents what the curve beneath
it does, and so the horocycle along `w₁` on the boundary of a truncated cusp has slope `(1, 0)`
and no other. -/
theorem hasSlope_horocycle :
    (rankOneModel.Represents id (circleLoop fun s : ℝ => rankOneModel.proj
          (UpperHalfSpace.mk (s : ℂ) 1 one_pos))
        ⟨translation 1, Subgroup.mem_zpowers _⟩ ∧
      ¬rankOneModel.Represents id (circleLoop fun s : ℝ => rankOneModel.proj
          (UpperHalfSpace.mk (s : ℂ) 1 one_pos))
        ⟨translation 1, Subgroup.mem_zpowers _⟩⁻¹) ∧
    (∀ {X : Type} [TopologicalSpace X] {S : CompleteStructure X} {c : Circle → X}
      {τ : Circle → I}, Continuous τ → ∀ {γ : S.Γ},
      (S.Represents (fun x => (x, (0 : I))) (fun w => (c w, τ w)) γ ↔ S.Represents id c γ)) ∧
    ∀ {w₁ w₂ : ℂ} (h : LinearIndependent ℝ ![w₁, w₂]) (z₀ : ℂ) (p q : ℤ),
      (cuspModel w₁ w₂ h).HasSlope (M := TruncatedCusp w₁ w₂ h) TruncatedCusp.incl
          (circleLoop fun s : ℝ =>
            TruncatedCusp.mk (UpperHalfSpace.mk (z₀ + s * w₁) 1 one_pos) le_rfl)
          ⟨translation w₁, Subgroup.subset_closure (Set.mem_insert _ _)⟩
          ⟨translation w₂, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩ p q ↔
        p = 1 ∧ q = 0 := by
  refine ⟨represents_rankOneModel, fun hτ => represents_prod_iff hτ, fun h z₀ p q => ?_⟩
  simpa using hasSlope_truncatedCusp_iff h z₀ 1 0 p q

end TruncatedModel

end Hyperbolic
