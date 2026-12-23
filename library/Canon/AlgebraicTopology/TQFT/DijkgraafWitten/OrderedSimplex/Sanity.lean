import Canon.Lemmas.Topology.FiberBundle.UniversalPrincipalBundle
import Mathlib.Topology.EMetricSpace.Paracompact
import Canon.AlgebraicTopology.TQFT.DijkgraafWitten.OrderedSimplex
import Canon.Topology.FiberBundle.UniversalPrincipalBundle
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Tests for the local weight of an ordered tetrahedron

The weight `W(T) = α(σ_γ)` is computed for cochains that evaluate a singular simplex at a point
(the value is taken at the point of `T` with those barycentric coordinates, in particular at the
`i`-th vertex for the `i`-th standard vertex) and for a coboundary; the map `γ ↦ σ_γ` is shown to
be a bijection onto the singular simplices, coming from a homeomorphism of the standard simplex
with `T`; the weight of the standard tetrahedron is the value of `α` at `γ` itself; reordering
the vertices permutes the standard simplex, and changes the weight in an example.

The source's case is a finite group `G` and its classifying space: for `G = ℤ/2` the universal
bundle `S^∞ → ℝP^∞` is built (the unit sphere of `ℓ²` with the antipodal action), and the weight
of a tetrahedron in `ℝP^∞` is computed, under an evaluation cochain and under a coboundary, where
it is not `1`.
-/

namespace DijkgraafWitten

variable {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P] {X : Type*} [TopologicalSpace X]

/-! ### Values -/

/-- Value: under the cochain `τ ↦ f (τ w)`, which evaluates a singular simplex at the point `w`
of the standard simplex, the weight is `f` at the image under `γ` of the point of `T` with
barycentric coordinates `w`. -/
theorem localWeight_eval (f : X → Circle) (w : stdSimplex ℝ (Fin 4)) (T : Affine.Simplex ℝ P 3)
    (γ : C(T.closedInterior, X)) (p : T.closedInterior)
    (hp : (p : P) = Finset.univ.affineCombination ℝ T.points w) :
    localWeight (fun τ => f (τ w)) T γ = f (γ p) := by
  have h : localWeight.simplexMap T w = p := Subtype.ext hp.symm
  simp [localWeight, h]

/-- Value: the `i`-th standard vertex is read at the `i`-th vertex of `T`. -/
theorem localWeight_eval_vertex (f : X → Circle) (i : Fin 4) (T : Affine.Simplex ℝ P 3)
    (γ : C(T.closedInterior, X)) :
    localWeight (fun τ => f (τ (stdSimplex.vertex i))) T γ =
      f (γ ⟨T.points i, T.point_mem_closedInterior i⟩) :=
  localWeight_eval f _ T γ _
    (Finset.univ.affineCombination_piSingle ℝ T.points (Finset.mem_univ i)).symm

/-- The face of the standard `3`-simplex opposite to its `i`-th vertex. -/
noncomputable def face (i : Fin 4) : C(stdSimplex ℝ (Fin 3), stdSimplex ℝ (Fin 4)) :=
  ⟨stdSimplex.map (Fin.succAbove i), stdSimplex.continuous_map _⟩

/-- The coboundary `(δβ)(τ) = β(τ∂₀) β(τ∂₁)⁻¹ β(τ∂₂) β(τ∂₃)⁻¹` of a `U(1)`-valued
singular `2`-cochain, a `3`-cochain. -/
noncomputable def coboundary (β : C(stdSimplex ℝ (Fin 3), X) → Circle) :
    C(stdSimplex ℝ (Fin 4), X) → Circle :=
  fun τ => β (τ.comp (face 0)) * (β (τ.comp (face 1)))⁻¹ * β (τ.comp (face 2)) *
    (β (τ.comp (face 3)))⁻¹

/-- Value at a coboundary: for the `2`-cochain `β` that evaluates `f` at the first vertex of a
singular triangle, the weight under `δβ` is `f(γ(v₁)) f(γ(v₀))⁻¹`, with `v₀, v₁` the first two
vertices of `T`: the faces opposite to `v₁, v₂, v₃` begin at `v₀`, the one opposite to `v₀` at
`v₁`. -/
theorem localWeight_coboundary_eval (f : X → Circle) (T : Affine.Simplex ℝ P 3)
    (γ : C(T.closedInterior, X)) :
    localWeight (coboundary fun τ => f (τ (stdSimplex.vertex 0))) T γ =
      f (γ ⟨T.points 1, T.point_mem_closedInterior 1⟩) *
        (f (γ ⟨T.points 0, T.point_mem_closedInterior 0⟩))⁻¹ := by
  have h (i j : Fin 4) (hj : Fin.succAbove i 0 = j) :
      f ((γ.comp (localWeight.simplexMap T)).comp (face i) (stdSimplex.vertex 0)) =
        f (γ ⟨T.points j, T.point_mem_closedInterior j⟩) := by
    subst hj
    rw [← localWeight_eval_vertex f (Fin.succAbove i 0) T γ]
    simp [localWeight, face]
  change f _ * (f _)⁻¹ * f _ * (f _)⁻¹ = _
  rw [h 0 1 rfl, h 1 0 rfl, h 2 0 rfl, h 3 0 rfl]
  simp

/-! ### Properties -/

/-- Naturality: the weight of `γ` under the pullback of a cochain along `g` is the weight of
`g ∘ γ`. -/
theorem localWeight_comp {Y : Type*} [TopologicalSpace Y] (g : C(X, Y))
    (β : C(stdSimplex ℝ (Fin 4), Y) → Circle) (T : Affine.Simplex ℝ P 3)
    (γ : C(T.closedInterior, X)) :
    localWeight (fun τ => β (g.comp τ)) T γ = localWeight β T (g.comp γ) :=
  rfl

/-- The weight is multiplicative in the cochain. -/
theorem localWeight_mul (α β : C(stdSimplex ℝ (Fin 4), X) → Circle) (T : Affine.Simplex ℝ P 3)
    (γ : C(T.closedInterior, X)) :
    localWeight (α * β) T γ = localWeight α T γ * localWeight β T γ :=
  rfl

/-- The trivial cochain gives every tetrahedron the weight `1`. -/
theorem localWeight_one (T : Affine.Simplex ℝ P 3) (γ : C(T.closedInterior, X)) :
    localWeight (1 : C(stdSimplex ℝ (Fin 4), X) → Circle) T γ = 1 :=
  rfl

/-- The element `i` of the circle. -/
noncomputable def quarterTurn : Circle := ⟨Complex.I, by simp [Submonoid.unitSphere]⟩

/-- `i ≠ 1`. -/
theorem quarterTurn_ne_one : quarterTurn ≠ 1 := by
  intro h
  have := congrArg (fun z : Circle => (z : ℂ).re) h
  simp [quarterTurn] at this

/-- Barycentric coordinates are a bijection from the standard simplex to `T`. -/
theorem simplexMap_bijective (T : Affine.Simplex ℝ P 3) :
    Function.Bijective (localWeight.simplexMap T) := by
  constructor
  · intro w w' h
    have h' := congrArg Subtype.val h
    exact stdSimplex.ext
      ((affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ T.points).1 T.independent
        w w' (stdSimplex.sum_eq_one w) (stdSimplex.sum_eq_one w') h')
  · rintro ⟨p, w, hw, hI, rfl⟩
    exact ⟨⟨w, fun i => (hI i).1, hw⟩, rfl⟩

/-- Characterisation: the vertex order identifies the standard simplex with `T`. There is a
homeomorphism `e` from the standard simplex to `T` that sends the `i`-th standard vertex to the
`i`-th vertex of `T`, and the weight is the value of the cochain at `γ ∘ e`. -/
theorem exists_homeomorph_localWeight (T : Affine.Simplex ℝ P 3) :
    ∃ e : stdSimplex ℝ (Fin 4) ≃ₜ T.closedInterior,
      (∀ i, (e (stdSimplex.vertex i) : P) = T.points i) ∧
      ∀ (α : C(stdSimplex ℝ (Fin 4), X) → Circle) (γ : C(T.closedInterior, X)),
        localWeight α T γ = α (γ.comp e) := by
  have : CompactSpace T.closedInterior := isCompact_iff_compactSpace.1 T.isCompact_closedInterior
  refine ⟨(Equiv.ofBijective _ (simplexMap_bijective T)).toHomeomorphOfContinuousClosed
    (localWeight.simplexMap T).continuous (localWeight.simplexMap T).continuous.isClosedMap, ?_, ?_⟩
  · intro i
    exact Finset.univ.affineCombination_piSingle ℝ T.points (Finset.mem_univ i)
  · intro α γ
    rfl

/-- Characterisation: every singular simplex `σ` is `σ_γ` for exactly one map `γ` from `T`. So
the weight depends on the map `γ`, and every value of the cochain is a weight of `T`. -/
theorem existsUnique_localWeight_eq (T : Affine.Simplex ℝ P 3)
    (σ : C(stdSimplex ℝ (Fin 4), X)) :
    ∃! γ : C(T.closedInterior, X),
      ∀ α : C(stdSimplex ℝ (Fin 4), X) → Circle, localWeight α T γ = α σ := by
  classical
  obtain ⟨e, -, he⟩ := exists_homeomorph_localWeight (X := X) T
  refine ⟨σ.comp e.symm, fun α => ?_, fun γ hγ => ?_⟩
  · rw [he]
    congr 1
    ext w
    simp
  · have h := hγ fun τ => if τ = σ then 1 else quarterTurn
    rw [he] at h
    simp only [if_true] at h
    have h' : γ.comp (e : C(stdSimplex ℝ (Fin 4), T.closedInterior)) = σ := by
      by_contra hne
      rw [if_neg hne] at h
      exact quarterTurn_ne_one h
    ext p
    rw [← h']
    simp

/-! ### The standard tetrahedron -/

/-- The standard tetrahedron in `ℝ⁴`: the vertices are the standard basis vectors, in their
order. -/
noncomputable def stdTetrahedron : Affine.Simplex ℝ (Fin 4 → ℝ) 3 :=
  ⟨fun i => Pi.single i 1, by
    have h := (Pi.basisFun ℝ (Fin 4)).linearIndependent.affineIndependent
    have e : (⇑(Pi.basisFun ℝ (Fin 4)) : Fin 4 → Fin 4 → ℝ) = fun i => Pi.single i 1 :=
      funext fun i => Pi.basisFun_apply ℝ (Fin 4) i
    rwa [e] at h⟩

/-- The point of the standard tetrahedron with barycentric coordinates `w` is `w`. -/
theorem affineCombination_stdTetrahedron (w : Fin 4 → ℝ) (hw : ∑ i, w i = 1) :
    Finset.univ.affineCombination ℝ stdTetrahedron.points w = w := by
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw]
  ext j
  simp [stdTetrahedron, Pi.single_apply]

/-- The standard tetrahedron is the standard simplex. -/
theorem closedInterior_stdTetrahedron :
    stdTetrahedron.closedInterior = stdSimplex ℝ (Fin 4) := by
  ext p
  constructor
  · rintro ⟨w, hw, hI, rfl⟩
    rw [affineCombination_stdTetrahedron w hw]
    exact ⟨fun i => (hI i).1, hw⟩
  · intro hp
    have := (Affine.Simplex.affineCombination_mem_closedInterior_iff (s := stdTetrahedron) hp.2).2
      fun i => ⟨hp.1 i, stdSimplex.le_one ⟨p, hp⟩ i⟩
    rwa [affineCombination_stdTetrahedron p hp.2] at this

/-- The notion given back: on the standard tetrahedron, which is the standard simplex, `σ_γ` is
`γ`, and the weight is the value of the cochain at `γ`. -/
theorem localWeight_stdTetrahedron (α : C(stdSimplex ℝ (Fin 4), X) → Circle)
    (γ : C(stdTetrahedron.closedInterior, X)) :
    localWeight α stdTetrahedron γ =
      α (γ.comp (ContinuousMap.inclusion closedInterior_stdTetrahedron.ge)) := by
  unfold localWeight
  congr 1
  ext w
  simp only [ContinuousMap.comp_apply]
  congr 1
  exact Subtype.ext (affineCombination_stdTetrahedron w (stdSimplex.sum_eq_one w))

/-! ### Dependence on the order of the vertices -/

/-- Reordering the vertices by `e` precomposes barycentric coordinates with the
permutation of the standard simplex induced by `e⁻¹`. -/
theorem simplexMap_reindex (e : Equiv.Perm (Fin 4)) (T : Affine.Simplex ℝ P 3)
    (w : stdSimplex ℝ (Fin 4)) :
    (localWeight.simplexMap (T.reindex e) w : P) =
      localWeight.simplexMap T (stdSimplex.map e.symm w) := by
  change Finset.univ.affineCombination ℝ (T.points ∘ e.symm) w =
    Finset.univ.affineCombination ℝ T.points (stdSimplex.map e.symm w)
  have h1 : (⇑(stdSimplex.map (⇑e.symm) w) : Fin 4 → ℝ) = ⇑w ∘ ⇑e := by
    funext j
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_eq_single (e j)]
    · rfl
    · intro b hb hbe
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      exact absurd (by rw [← hb, Equiv.apply_symm_apply]) hbe
    · intro h
      simp at h
  rw [h1]
  have := Finset.affineCombination_map (k := ℝ) (s₂ := Finset.univ) e.symm.toEmbedding
    (⇑w ∘ ⇑e) T.points
  rw [Finset.map_univ_equiv] at this
  rw [this]
  congr 1
  funext i
  simp

/-- The same tetrahedron with its vertices reordered by a permutation `e`, and the same map
`γ`: the weight is that of the cochain precomposed with the permutation of the standard simplex
induced by `e⁻¹`. -/
theorem localWeight_reindex (e : Equiv.Perm (Fin 4))
    (α : C(stdSimplex ℝ (Fin 4), X) → Circle) (T : Affine.Simplex ℝ P 3)
    (γ : C(T.closedInterior, X)) :
    localWeight α (T.reindex e)
        (γ.comp (ContinuousMap.inclusion (T.closedInterior_reindex e).le)) =
      localWeight
        (fun τ => α (τ.comp ⟨stdSimplex.map e.symm, stdSimplex.continuous_map _⟩)) T γ := by
  unfold localWeight
  congr 1
  ext w
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  congr 1
  exact Subtype.ext (simplexMap_reindex e T w)

/-- The weight is not determined by the bare tetrahedron and the map: on the standard
tetrahedron with the first coordinate as map to `ℝ`, exchanging the first two vertices changes
the weight under the cochain that asks whether the first vertex of a singular simplex goes
to `1`. -/
theorem localWeight_reindex_swap_ne :
    ∃ (α : C(stdSimplex ℝ (Fin 4), ℝ) → Circle) (γ : C(stdTetrahedron.closedInterior, ℝ)),
      localWeight α (stdTetrahedron.reindex (Equiv.swap 0 1))
          (γ.comp (ContinuousMap.inclusion (stdTetrahedron.closedInterior_reindex _).le)) ≠
        localWeight α stdTetrahedron γ := by
  let f : ℝ → Circle := fun x => if x = 1 then quarterTurn else 1
  let γ : C(stdTetrahedron.closedInterior, ℝ) :=
    ⟨fun p => (p : Fin 4 → ℝ) 0, (continuous_apply 0).comp continuous_subtype_val⟩
  refine ⟨fun τ => f (τ (stdSimplex.vertex 0)), γ, ?_⟩
  rw [localWeight_eval_vertex f 0 (stdTetrahedron.reindex (Equiv.swap 0 1)),
    localWeight_eval_vertex f 0 stdTetrahedron γ]
  have h2 : γ (ContinuousMap.inclusion (stdTetrahedron.closedInterior_reindex _).le
      ⟨(stdTetrahedron.reindex (Equiv.swap 0 1)).points 0,
        (stdTetrahedron.reindex (Equiv.swap 0 1)).point_mem_closedInterior 0⟩) = 0 := by
    change (Pi.single (1 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) 0 = 0
    simp
  have h3 : γ ⟨stdTetrahedron.points 0, stdTetrahedron.point_mem_closedInterior 0⟩ = 1 := by
    change (Pi.single (0 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) 0 = 1
    simp
  rw [ContinuousMap.comp_apply, h2, h3]
  simp [f, Ne.symm quarterTurn_ne_one]

/-! ### The source's case: the classifying space of `ℤ/2` -/

noncomputable section

namespace RP

open Topology

/-- The Hilbert sequence space `ℓ²(ℕ, ℝ)`. -/
abbrev L2 : Type := lp (fun _ : ℕ ↦ ℝ) 2

/-- The exponent `2` of `ℓ²` is a positive real. -/
theorem two_toReal_pos : 0 < (2 : ENNReal).toReal := by norm_num

/-- The right shift of a sequence, `(x₀, x₁, …) ↦ (0, x₀, x₁, …)`. -/
def shiftFun (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  Nat.rec (motive := fun _ ↦ ℝ) 0 (fun m _ ↦ x m) n

/-- The shifted sequence starts with `0`. -/
@[simp] theorem shiftFun_zero (x : ℕ → ℝ) : shiftFun x 0 = 0 := rfl

/-- The shifted sequence at `n + 1` is the sequence at `n`. -/
@[simp] theorem shiftFun_succ (x : ℕ → ℝ) (n : ℕ) : shiftFun x (n + 1) = x n := rfl

/-- The shift of a square-summable sequence is square-summable. -/
theorem memℓp_shiftFun (x : L2) : Memℓp (shiftFun x) 2 := by
  rw [memℓp_gen_iff two_toReal_pos]
  have hx := (memℓp_gen_iff two_toReal_pos).1 x.2
  exact (summable_nat_add_iff 1).1 (by simpa [shiftFun_succ] using hx)

/-- The right shift on `ℓ²`, a linear isometry. -/
def shift : L2 →ₗ[ℝ] L2 where
  toFun x := ⟨shiftFun x, memℓp_shiftFun x⟩
  map_add' x y := by
    ext n; change shiftFun _ n = shiftFun _ n + shiftFun _ n
    rcases n with _ | n
    · exact (add_zero 0).symm
    · exact rfl
  map_smul' c x := by
    ext n; change shiftFun _ n = c • shiftFun _ n
    cases n <;> simp [shiftFun_zero, shiftFun_succ]

/-- The shift has `0`-th coordinate `0`. -/
theorem shift_apply_zero (x : L2) : shift x 0 = 0 := rfl

/-- The shift at `n + 1` is the sequence at `n`. -/
theorem shift_apply_succ (x : L2) (n : ℕ) : shift x (n + 1) = x n := rfl

/-- The shift preserves the norm. -/
theorem norm_shift (x : L2) : ‖shift x‖ = ‖x‖ := by
  have h1 := lp.norm_rpow_eq_tsum two_toReal_pos (shift x)
  have h2 := lp.norm_rpow_eq_tsum two_toReal_pos x
  have hs : Summable fun i ↦ ‖shift x i‖ ^ (2 : ENNReal).toReal :=
    (memℓp_gen_iff two_toReal_pos).1 (shift x).2
  rw [hs.tsum_eq_zero_add] at h1
  simp only [shift_apply_zero, shift_apply_succ, norm_zero] at h1
  rw [Real.zero_rpow two_toReal_pos.ne', zero_add, ← h2] at h1
  exact (Real.rpow_left_injOn two_toReal_pos.ne' |>.eq_iff (norm_nonneg _) (norm_nonneg _)).1 h1

/-- The shift is continuous. -/
theorem continuous_shift : Continuous shift :=
  AddMonoidHomClass.continuous_of_bound shift 1 fun x ↦ by rw [norm_shift, one_mul]

/-- The shift at `0` is `0`, as a sequence. -/
@[simp] theorem shift_apply_zero' (x : L2) : (shift x : ℕ → ℝ) 0 = 0 := rfl

/-- The shift at `n + 1` is the sequence at `n`, as a sequence. -/
@[simp] theorem shift_apply_succ' (x : L2) (n : ℕ) : (shift x : ℕ → ℝ) (n + 1) = x n := rfl

/-- The basis vector `e k` of `ℓ²`. -/
def e (k : ℕ) : L2 := lp.single 2 k (1 : ℝ)

/-- The basis vectors have norm `1`. -/
theorem norm_e (k : ℕ) : ‖e k‖ = 1 := by
  rw [e, lp.norm_single (by norm_num), norm_one]

/-- The coordinates of a basis vector. -/
theorem e_apply (k n : ℕ) : (e k : ℕ → ℝ) n = if n = k then 1 else 0 := by
  rw [e, lp.single_apply]
  split_ifs with h
  · subst h; exact Pi.single_eq_same _ _
  · exact Pi.single_eq_of_ne h _

/-- Every coordinate of `ℓ²` is continuous. -/
theorem continuous_apply_L2 (n : ℕ) : Continuous fun x : L2 ↦ (x : ℕ → ℝ) n := by
  let f : L2 →+ ℝ :=
    { toFun x := x n, map_zero' := rfl, map_add' x y := rfl }
  exact AddMonoidHomClass.continuous_of_bound f 1 fun x ↦ by
    rw [one_mul]; exact lp.norm_apply_le_norm two_ne_zero x n

/-- The infinite sphere `S^∞`, the unit sphere of `ℓ²`. -/
abbrev Sphere : Type := Metric.sphere (0 : L2) 1

/-- A point of `S^∞` has norm `1`. -/
theorem norm_sphere (x : Sphere) : ‖(x : L2)‖ = 1 :=
  mem_sphere_zero_iff_norm.1 x.2

/-- A point of `S^∞` is not `0`. -/
theorem sphere_ne_zero (x : Sphere) : (x : L2) ≠ 0 := by
  intro h; have := norm_sphere x; rw [h, norm_zero] at this; exact zero_ne_one this

/-- The normalisation `v ↦ v / ‖v‖`. -/
def nrm (v : L2) : L2 := ‖v‖⁻¹ • v

/-- A nonzero vector normalises into `S^∞`. -/
theorem nrm_mem {v : L2} (hv : v ≠ 0) : nrm v ∈ Metric.sphere (0 : L2) 1 := by
  rw [mem_sphere_zero_iff_norm, nrm, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]

/-- Normalisation fixes the points of `S^∞`. -/
theorem nrm_of_sphere (x : Sphere) : nrm x = x := by
  rw [nrm, norm_sphere, inv_one, one_smul]

/-- Normalisation of a continuous nowhere-zero map is continuous. -/
theorem continuous_nrm {X : Type*} [TopologicalSpace X] {v : X → L2} (hv : Continuous v)
    (hne : ∀ x, v x ≠ 0) : Continuous fun x ↦ nrm (v x) :=
  (hv.norm.inv₀ fun x ↦ norm_ne_zero_iff.2 (hne x)).smul hv

/-- A straight-line homotopy of maps to `S^∞`, normalised, when the segments avoid `0`. -/
theorem homotopic_of_ne_zero {X : Type*} [TopologicalSpace X] (f g : C(X, Sphere))
    (h : ∀ x, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 - t) • (f x : L2) + t • (g x : L2) ≠ 0) :
    f.Homotopic g := by
  let v : unitInterval × X → L2 := fun p ↦
    (1 - (p.1 : ℝ)) • (f p.2 : L2) + (p.1 : ℝ) • (g p.2 : L2)
  have hv : Continuous v := by
    have hf : Continuous fun p : unitInterval × X ↦ (f p.2 : L2) :=
      continuous_subtype_val.comp (f.continuous.comp continuous_snd)
    have hg : Continuous fun p : unitInterval × X ↦ (g p.2 : L2) :=
      continuous_subtype_val.comp (g.continuous.comp continuous_snd)
    have ht : Continuous fun p : unitInterval × X ↦ (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub ht).smul hf).add (ht.smul hg)
  have hne : ∀ p, v p ≠ 0 := fun p ↦ h p.2 p.1 p.1.2.1 p.1.2.2
  exact ⟨{ toFun := fun p ↦ ⟨nrm (v p), nrm_mem (hne p)⟩
           continuous_toFun := (continuous_nrm hv hne).subtype_mk _
           map_zero_left := fun x ↦ by
             ext1; simp only [v, Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
             exact nrm_of_sphere (f x)
           map_one_left := fun x ↦ by
             ext1; simp only [v, Set.Icc.coe_one, sub_self, one_smul, zero_smul, zero_add]
             exact nrm_of_sphere (g x) }⟩

/-- The base point `e₀ ∈ S^∞`. -/
def e₀ : Sphere := ⟨e 0, by rw [mem_sphere_zero_iff_norm, norm_e]⟩

/-- The shift restricted to `S^∞`. -/
def shiftS : C(Sphere, Sphere) :=
  ⟨fun x ↦ ⟨shift x, by rw [mem_sphere_zero_iff_norm, norm_shift, norm_sphere]⟩,
    continuous_induced_rng.2 (continuous_shift.comp continuous_subtype_val)⟩

/-- The shift on `S^∞` is the shift of `ℓ²`. -/
@[simp] theorem shiftS_apply (x : Sphere) : (shiftS x : L2) = shift x := rfl

/-- Equal vectors have equal coordinates. -/
theorem coord_eq {v w : L2} (h : v = w) (n : ℕ) : (v : ℕ → ℝ) n = (w : ℕ → ℝ) n := by rw [h]

/-- A vector with `(1 - t) x + t shift(x) = 0` for some `t < 1` is `0`. -/
theorem eq_zero_of_shift (x : L2) (t : ℝ) (ht : t < 1) (h : (1 - t) • x + t • shift x = 0) :
    x = 0 := by
  have hc : ∀ n, (1 - t) * x n + t * (shift x : ℕ → ℝ) n = 0 := fun n ↦ by
    have := coord_eq h n
    simpa only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      lp.coeFn_zero, Pi.zero_apply] using this
  have h1 : (1 - t) ≠ 0 := by linarith
  have hx : ∀ n, x n = 0 := by
    intro n
    induction n with
    | zero => simpa [h1] using hc 0
    | succ n ih => simpa [ih, h1] using hc (n + 1)
  ext n; exact hx n

/-- `S^∞` is contractible: `id ≃ shift ≃ const e₀`. -/
scoped instance : ContractibleSpace Sphere := by
  refine (contractible_iff_id_nullhomotopic _).2 ⟨e₀, ?_⟩
  refine (homotopic_of_ne_zero (ContinuousMap.id _) shiftS fun x t _ ht h ↦ ?_).trans
    (homotopic_of_ne_zero shiftS _ fun x t _ _ h ↦ ?_)
  · rcases ht.lt_or_eq with ht | rfl
    · simp only [ContinuousMap.id_apply, shiftS_apply] at h
      exact sphere_ne_zero x (eq_zero_of_shift x t ht h)
    · simp only [sub_self, zero_smul, one_smul, zero_add, shiftS_apply] at h
      have := norm_shift (x : L2)
      rw [show shift (x : L2) = 0 from h, norm_zero, norm_sphere] at this
      exact zero_ne_one this
  · have h0 := coord_eq h 0
    simp only [shiftS_apply, e₀, ContinuousMap.const_apply, lp.coeFn_add,
      lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, shift_apply_zero', e_apply, if_pos,
      smul_eq_mul, mul_zero, mul_one, zero_add, lp.coeFn_zero, Pi.zero_apply] at h0
    subst h0
    simp only [sub_zero, one_smul, zero_smul, add_zero, shiftS_apply] at h
    have := norm_shift (x : L2)
    rw [h, norm_zero, norm_sphere] at this
    exact zero_ne_one this

/-- The sign `±1 ∈ ℝ` of a unit of `ℤ`. -/
def sgn (u : ℤˣ) : ℝ := ((u : ℤ) : ℝ)

/-- The sign is multiplicative. -/
theorem sgn_mul (u v : ℤˣ) : sgn (u * v) = sgn u * sgn v := by simp [sgn]

/-- The sign squares to `1`. -/
theorem sgn_mul_self (u : ℤˣ) : sgn u * sgn u = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [sgn]

/-- The sign has absolute value `1`. -/
theorem abs_sgn (u : ℤˣ) : |sgn u| = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [sgn]

/-- `ℤˣ = {±1}` acts on `S^∞` by `x ↦ ±x`. -/
scoped instance : MulAction ℤˣ Sphere where
  smul u x := ⟨sgn u • (x : L2), by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_sgn, one_mul, norm_sphere]⟩
  one_smul x := Subtype.ext (by change sgn 1 • (x : L2) = x; simp [sgn])
  mul_smul u v x := Subtype.ext (by
    change sgn (u * v) • (x : L2) = sgn u • sgn v • (x : L2)
    rw [sgn_mul, mul_smul])

/-- The action of a unit is multiplication by its sign. -/
@[simp] theorem coe_smul (u : ℤˣ) (x : Sphere) : ((u • x : Sphere) : L2) = sgn u • (x : L2) :=
  rfl

/-- The antipodal action is continuous. -/
scoped instance : ContinuousSMul ℤˣ Sphere :=
  ⟨continuous_prod_of_discrete_left.2 fun u ↦
    continuous_induced_rng.2 (continuous_subtype_val.const_smul (sgn u))⟩

/-- `ℝP^∞ = S^∞ / ±1`. -/
abbrev Q : Type := Quotient (MulAction.orbitRel ℤˣ Sphere)

/-- Two points of `S^∞` have the same image in `ℝP^∞` iff they agree up to sign. -/
theorem mk_eq_iff {x y : Sphere} :
    (Quotient.mk _ x : Q) = Quotient.mk _ y ↔ ∃ u : ℤˣ, u • y = x := by
  rw [Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]

/-- Points of `S^∞` that agree up to sign have the same image in `ℝP^∞`. -/
theorem mk_of_coe_eq {x y : Sphere} (u : ℤˣ) (h : (x : L2) = sgn u • (y : L2)) :
    (Quotient.mk _ x : Q) = Quotient.mk _ y :=
  mk_eq_iff.2 ⟨u, Subtype.ext h.symm⟩

/-- Normalising `c • y` (`c ≠ 0`, `y ∈ S^∞`) gives `±y`. -/
theorem nrm_smul_sphere {c : ℝ} (hc : c ≠ 0) (y : Sphere) :
    ∃ u : ℤˣ, nrm (c • (y : L2)) = sgn u • (y : L2) := by
  rw [nrm, norm_smul, norm_sphere, mul_one, smul_smul, Real.norm_eq_abs]
  rcases hc.lt_or_gt with hc | hc
  · refine ⟨-1, ?_⟩
    rw [abs_of_neg hc, inv_neg, neg_mul, inv_mul_cancel₀ hc.ne]; simp [sgn]
  · refine ⟨1, ?_⟩
    rw [abs_of_pos hc, inv_mul_cancel₀ hc.ne']; simp [sgn]

/-- The antipodal action is free. -/
theorem free (u : ℤˣ) (x : Sphere) (h : u • x = x) : u = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rfl
  exfalso
  have h' : -(x : L2) = x := by simpa [sgn] using congrArg Subtype.val h
  have h2 : (2 : ℝ) • (x : L2) = 0 := by
    rw [two_smul]; nth_rewrite 1 [← h']; exact neg_add_cancel _
  exact sphere_ne_zero x ((smul_eq_zero.1 h2).resolve_left two_ne_zero)

/-- `S^∞ → ℝP^∞` has local sections. -/
theorem exists_localSection (b : Q) : ∃ U : Set Q, IsOpen U ∧ b ∈ U ∧
    ∃ s : U → Sphere, Continuous s ∧ ∀ y, Quotient.mk _ (s y) = y.1 := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep b
  obtain ⟨n, hn⟩ : ∃ n, (x : L2) n ≠ 0 := by
    by_contra! h
    exact sphere_ne_zero x (lp.ext (funext h))
  let Φ : Q → L2 := Quotient.lift (fun y : Sphere ↦ (y : L2) n • (y : L2)) (by
    rintro y z hyz
    obtain ⟨u, rfl⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 hyz)
    simp only [coe_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, smul_smul]
    congr 1
    linear_combination ((z : L2) n) * sgn_mul_self u)
  have hΦ : Continuous Φ := Continuous.quotient_lift
    (((continuous_apply_L2 n).comp continuous_subtype_val).smul continuous_subtype_val) _
  refine ⟨{b | Φ b ≠ 0}, isOpen_ne_fun hΦ continuous_const,
    smul_ne_zero hn (sphere_ne_zero x), fun b ↦ ⟨nrm (Φ b), nrm_mem b.2⟩,
    continuous_induced_rng.2 (continuous_nrm (hΦ.comp continuous_subtype_val) fun b ↦ b.2), ?_⟩
  rintro ⟨b, hb⟩
  obtain ⟨y, rfl⟩ := Quotient.exists_rep b
  have hy : (y : L2) n ≠ 0 := fun h ↦ hb (by simp [Φ, h])
  obtain ⟨u, hu⟩ := nrm_smul_sphere hy y
  exact mk_of_coe_eq u hu

/-- `S^∞ → ℝP^∞` has a continuous translation function. -/
theorem exists_translation : ∃ τ : {p : Sphere × Sphere //
    (Quotient.mk (MulAction.orbitRel ℤˣ Sphere) p.1 : Q) = Quotient.mk _ p.2} → ℤˣ,
    Continuous τ ∧ ∀ p, τ p • p.1.1 = p.1.2 := by
  let d : {p : Sphere × Sphere // (Quotient.mk _ p.1 : Q) = Quotient.mk _ p.2} → ℝ :=
    fun p ↦ ‖(p.1.1 : L2) - p.1.2‖
  have hd : Continuous d := continuous_norm.comp
    ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).sub
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))
  have hcases : ∀ p, (p.1.1 = p.1.2 ∧ d p = 0) ∨ (p.1.2 = (-1 : ℤˣ) • p.1.1 ∧ d p = 2) := by
    rintro ⟨⟨x, y⟩, hxy⟩
    obtain ⟨u, hu⟩ := mk_eq_iff.1 hxy
    dsimp only at hu
    subst hu
    rcases Int.units_eq_one_or u with rfl | rfl
    · left; simp [d]
    · right
      refine ⟨by rw [smul_smul]; simp, ?_⟩
      simp only [d, coe_smul, sgn, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
        neg_smul, one_smul]
      rw [← neg_add', ← two_smul ℝ, norm_neg, norm_smul, norm_sphere]
      norm_num
  refine ⟨fun p ↦ if d p < 1 then 1 else -1, continuous_iff_continuousAt.2 fun p ↦ ?_, ?_⟩
  · refine (continuousAt_const (y := if d p < 1 then (1 : ℤˣ) else -1)).congr ?_
    by_cases h : d p < 1
    · filter_upwards [hd.continuousAt.eventually (Iio_mem_nhds h)] with q hq
      simp [h, show d q < 1 from hq]
    · have h' : 1 < d p := by rcases hcases p with h0 | h0 <;> linarith [h0.2]
      filter_upwards [hd.continuousAt.eventually (Ioi_mem_nhds h')] with q hq
      simp [h, (show 1 < d q from hq).not_gt]
  · intro p
    rcases hcases p with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [h2, h1]
    · show (if d p < 1 then (1 : ℤˣ) else -1) • p.1.1 = p.1.2
      rw [h2, if_neg (by norm_num), h1]

/-- The vector `c₀ e₀ + c₁ e₁ + c₂ e₂ + c₃ e₃`. -/
def vec (c₀ c₁ c₂ c₃ : ℝ) : L2 := c₀ • e 0 + c₁ • e 1 + c₂ • e 2 + c₃ • e 3

/-- `vec` of continuous coefficients is continuous. -/
theorem continuous_vec {X : Type*} [TopologicalSpace X] {c₀ c₁ c₂ c₃ : X → ℝ}
    (h₀ : Continuous c₀) (h₁ : Continuous c₁) (h₂ : Continuous c₂) (h₃ : Continuous c₃) :
    Continuous fun x ↦ vec (c₀ x) (c₁ x) (c₂ x) (c₃ x) :=
  (((h₀.smul continuous_const).add (h₁.smul continuous_const)).add
    (h₂.smul continuous_const)).add (h₃.smul continuous_const)

/-- `vec c₀ c₁ c₂ c₃ = 0` only for `c₀ = c₁ = c₂ = c₃ = 0`. -/
theorem vec_eq_zero {c₀ c₁ c₂ c₃ : ℝ} (h : vec c₀ c₁ c₂ c₃ = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
  have hc := fun n ↦ coord_eq h n
  simp only [vec, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    e_apply, lp.coeFn_zero, Pi.zero_apply] at hc
  exact ⟨by simpa using hc 0, by simpa using hc 1, by simpa using hc 2, by simpa using hc 3⟩

/-- The universal `ℤ/2`-bundle `S^∞ → ℝP^∞`: the antipodal action of `ℤˣ = {±1}` on the unit
sphere of `ℓ²`. A universal principal bundle of a finite discrete group that is
not trivial. -/
def bundle : UniversalPrincipalBundle ℤˣ where
  E := Sphere
  free := free
  isNumerable :=
    haveI := MulAction.t2Space_quotient_of_finite ℤˣ Sphere
    haveI := MulAction.paracompactSpace_quotient_of_finite ℤˣ Sphere
    .of_paracompactSpace free exists_localSection exists_translation


/-- The classifying space `BG = ℝP^∞` of the test. -/
abbrev B : TopCat := bundle.base

/-- The point `[e_k]` of `ℝP^∞`. -/
def pt (k : Fin 4) : B :=
  (Quotient.mk _ (⟨e k, by rw [mem_sphere_zero_iff_norm, norm_e]⟩ : Sphere) : Q)

/-- The four points `[e₀], [e₁], [e₂], [e₃]` of `ℝP^∞` are distinct. -/
theorem pt_injective {i j : Fin 4} (h : pt i = pt j) : i = j := by
  obtain ⟨u, hu⟩ := mk_eq_iff.1 h
  have hc := coord_eq (congrArg Subtype.val hu) i
  simp only [coe_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, e_apply, if_true] at hc
  by_contra hij
  have hne : (i : ℕ) ≠ j := fun h' ↦ hij (Fin.ext h')
  simp [hne] at hc

/-- The linear map `p ↦ p₀ e₀ + p₁ e₁ + p₂ e₂ + p₃ e₃` of the standard `3`-simplex. -/
def lin (p : stdSimplex ℝ (Fin 4)) : L2 := vec (p 0) (p 1) (p 2) (p 3)

/-- The linear map of the simplex avoids `0`. -/
theorem lin_ne_zero (p : stdSimplex ℝ (Fin 4)) : lin p ≠ 0 := by
  intro h
  obtain ⟨h₀, h₁, h₂, h₃⟩ := vec_eq_zero h
  have hs := stdSimplex.sum_eq_one p
  rw [Fin.sum_univ_four, h₀, h₁, h₂, h₃] at hs
  norm_num at hs

/-- The linear map of the simplex is continuous. -/
theorem continuous_lin : Continuous lin :=
  continuous_vec (continuous_apply_fin 0) (continuous_apply_fin 1) (continuous_apply_fin 2)
    (continuous_apply_fin 3)
where
  /-- A barycentric coordinate is continuous. -/
  continuous_apply_fin (i : Fin 4) : Continuous fun p : stdSimplex ℝ (Fin 4) ↦ p i :=
    (continuous_apply i).comp continuous_subtype_val

/-- The ordered tetrahedron `γ : Δ³ → ℝP^∞`, `p ↦ [p₀ e₀ + ⋯ + p₃ e₃]`, vertex `k` going to
`[e_k]`. -/
def γ : C(stdSimplex ℝ (Fin 4), B) :=
  ⟨fun p ↦ (Quotient.mk _ (⟨nrm (lin p), nrm_mem (lin_ne_zero p)⟩ : Sphere) : Q),
    continuous_quotient_mk'.comp
      (continuous_induced_rng.2 (continuous_nrm continuous_lin lin_ne_zero))⟩

/-- The tetrahedron `γ` sends vertex `k` to `[e_k]`. -/
theorem γ_vertex (k : Fin 4) : γ (stdSimplex.vertex k) = pt k := by
  have hv : lin (stdSimplex.vertex k) = e k := by
    fin_cases k <;> simp [lin, vec]
  show (Quotient.mk _ _ : Q) = Quotient.mk _ _
  congr 1
  apply Subtype.ext
  change nrm (lin (stdSimplex.vertex k)) = e k
  rw [hv]
  exact nrm_of_sphere ⟨e k, by rw [mem_sphere_zero_iff_norm, norm_e]⟩

end RP

end

/-- The tetrahedron `RP.γ` of `ℝP^∞ = B(ℤ/2)`, read as a map from the standard tetrahedron. -/
noncomputable def rpMap : C(stdTetrahedron.closedInterior, RP.B) :=
  RP.γ.comp (ContinuousMap.inclusion closedInterior_stdTetrahedron.le)

/-- Value in the source's setting: for the finite group `ℤ/2`, whose classifying space is
`ℝP^∞` (the base of the universal bundle `RP.bundle`), the weight of the tetrahedron with
vertices `[e₀], [e₁], [e₂], [e₃]` under the cochain evaluating `f` at the `k`-th vertex of a
singular simplex is `f [e_k]`. -/
theorem localWeight_rp_eval_vertex (f : RP.B → Circle) (k : Fin 4) :
    localWeight (fun τ => f (τ (stdSimplex.vertex k))) stdTetrahedron rpMap = f (RP.pt k) := by
  rw [localWeight_eval_vertex, ← RP.γ_vertex]
  congr 1

/-- Value of a cocycle in the source's setting: under the coboundary of the `2`-cochain
evaluating `f` at the first vertex, the tetrahedron of `ℝP^∞` has weight `f [e₁] f [e₀]⁻¹`. -/
theorem localWeight_rp_coboundary (f : RP.B → Circle) :
    localWeight (coboundary fun τ => f (τ (stdSimplex.vertex 0))) stdTetrahedron rpMap =
      f (RP.pt 1) * (f (RP.pt 0))⁻¹ := by
  rw [localWeight_coboundary_eval, ← RP.γ_vertex, ← RP.γ_vertex]
  congr 2

/-- A coboundary on `ℝP^∞ = B(ℤ/2)` that gives the tetrahedron a weight other than `1`: the
weight is not an invariant of the cohomology class of the cocycle. -/
theorem localWeight_rp_coboundary_ne_one :
    ∃ β : C(stdSimplex ℝ (Fin 3), RP.B) → Circle,
      localWeight (coboundary β) stdTetrahedron rpMap ≠ 1 := by
  classical
  let f : RP.B → Circle := fun x => if x = RP.pt 1 then quarterTurn else 1
  refine ⟨fun τ => f (τ (stdSimplex.vertex 0)), ?_⟩
  rw [localWeight_rp_coboundary f]
  have h : RP.pt 0 ≠ RP.pt 1 := fun h => absurd (RP.pt_injective h) (by decide)
  simp [f, h, quarterTurn_ne_one]

end DijkgraafWitten
