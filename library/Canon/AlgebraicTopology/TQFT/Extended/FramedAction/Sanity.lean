import Canon.AlgebraicTopology.TQFT.Extended.FramedAction
import Canon.Geometry.Manifold.Bordism.FullyExtended
import Canon.Geometry.Manifold.Bordism.Cubical
import Canon.Geometry.Manifold.Bordism.Collar
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Star.Real
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.Instances.Matrix

open Bundle ContinuousMap
open scoped Manifold ContDiff

namespace FramedActionSanity

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- Homotopic maps into a discrete space are equal. -/
theorem eq_of_homotopic_of_discrete {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y]
    [DiscreteTopology Y] {f g : C(Z, Y)} (h : f.Homotopic g) : f = g := by
  obtain ⟨F⟩ := h
  ext z
  have := PreconnectedSpace.constant (Y := Y) inferInstance
    (f := fun t : unitInterval => F (t, z)) (by fun_prop) (x := 0) (y := 1)
  simpa using this

/-- No homotopy action of an H-space on `Bool` is the constant map `false`: the unit `e` must act
by a map homotopic to the identity. -/
theorem not_homotopyAction_const_false (G : Type) [TopologicalSpace G] [HSpace G] :
    ¬ ∃ a : HomotopyAction G Bool, ∀ p, a.act p = false := by
  rintro ⟨a, ha⟩
  have := congrArg (fun f : C(Bool, Bool) => f true) (eq_of_homotopic_of_discrete a.one_act)
  simp [ha] at this

/-- The discrete symmetric group `S₃`, a helper for the non-instance below. -/
abbrev S3 : Type := Equiv.Perm (Fin 3)

local instance : TopologicalSpace S3 := ⊥

local instance : DiscreteTopology S3 := ⟨rfl⟩

/-- `S₃` is an H-space through its group law (`IsTopologicalGroup.toHSpace`). -/
noncomputable local instance : HSpace S3 := IsTopologicalGroup.toHSpace S3

/-- Right multiplication `(g, y) ↦ y g` of `S₃` on itself is not a (left) homotopy action. -/
theorem not_homotopyAction_rightMul :
    ¬ ∃ a : HomotopyAction S3 S3, ∀ p, a.act p = p.2 * p.1 := by
  rintro ⟨a, ha⟩
  have := congrArg (fun f : C(S3 × S3 × S3, S3) => f (Equiv.swap 0 1, Equiv.swap 1 2, 1))
    (eq_of_homotopic_of_discrete a.mul_act)
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, ha, one_mul] at this
  revert this
  decide

/-- Translation `(g, y) ↦ g + y` of `ℝ` (an H-space under addition) on itself, a homotopy action. -/
noncomputable def addAction : HomotopyAction ℝ ℝ where
  act := ⟨fun p => p.1 + p.2, by fun_prop⟩
  one_act := by
    convert ContinuousMap.Homotopic.refl (ContinuousMap.id ℝ) using 1
    ext y
    exact zero_add y
  mul_act := by
    convert ContinuousMap.Homotopic.refl _ using 1
    ext p
    exact (add_assoc p.1 p.2.1 p.2.2).symm

/-- Any two maps into `ℝ` are homotopic (straight-line homotopy). -/
theorem homotopic_of_real {Z : Type*} [TopologicalSpace Z] (f g : C(Z, ℝ)) : f.Homotopic g :=
  ⟨{ toFun := fun p => (1 - (p.1 : ℝ)) * f p.2 + (p.1 : ℝ) * g p.2
     map_zero_left := fun z => by simp
     map_one_left := fun z => by simp }⟩

/-- Evaluation of a loop of `ℝ` at the time `½`, an H-map `ΩX → ℝ` (it sends the
constant loop at `0` to `0`, and every map into `ℝ` is homotopic to every other). -/
noncomputable def evalHalf {x : ℝ} : C(LoopSpace ℝ x, ℝ) :=
  ⟨fun γ => γ ⟨1 / 2, by norm_num, by norm_num⟩, continuous_eval_const _⟩

/-- Reading loops of the line at time `½` is a homotopy equivalence `Ωℝ ≃ ℝ`, both
being contractible. -/
noncomputable def evalHalfEquiv {x : ℝ} : LoopSpace ℝ x ≃ₕ ℝ where
  toFun := evalHalf
  invFun := ContinuousMap.const ℝ (Path.refl x)
  left_inv := ⟨
    { toFun := fun q => ⟨(q.1 : ℝ) • q.2.toContinuousMap +
          (1 - (q.1 : ℝ)) • ContinuousMap.const unitInterval x, by simp; ring, by simp; ring⟩
      continuous_toFun := continuous_induced_rng.2
        ((((continuous_subtype_val.comp continuous_fst).smul
          (continuous_induced_dom.comp continuous_snd))).add
          ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul continuous_const))
      map_zero_left := fun γ => Path.ext (funext fun t => by simp)
      map_one_left := fun γ => Path.ext (funext fun t => by simp) }⟩
  right_inv := homotopic_of_real _ _

/-- The loop of `ℝ` at `0` running out to `2` and back. -/
noncomputable def outAndBack : LoopSpace ℝ (0 : ℝ) :=
  let p : Path (0 : ℝ) 2 := ⟨⟨fun t => 2 * (t : ℝ), by fun_prop⟩, by simp, by simp⟩
  p.trans p.symm

/-- The doubling map `x ↦ 2 x` of the line. -/
noncomputable def double : C(ℝ, ℝ) := ⟨fun x => 2 * x, by fun_prop⟩

/-- Pulled back along the doubling map `ξ` of the line, with loops of the target read at time `½`,
the loop that runs out to `2` and back translates `3` by `ξ 2 = 4`: `γ · 3 = 7`. -/
theorem loopRestrict_double_outAndBack :
    (addAction.loopRestrict double 0 evalHalfEquiv (PathConnectedSpace.joined _ _)
      (homotopic_of_real _ _)).act (outAndBack, 3) = 7 := by
  change evalHalf (outAndBack.map double.continuous) + 3 = 7
  norm_num [evalHalf, outAndBack, double, Path.trans_apply]

/-- The real line has a combing, the constant field `1`. -/
theorem nonempty_combing_real : Nonempty (Manifold.Combing 𝓘(ℝ, ℝ) ℝ) :=
  ⟨{ toFun := fun _ => (1 : ℝ)
     continuous_toFun := by
       have h : Continuous fun m : ℝ => ((m, (1 : ℝ)) : ModelProd ℝ ℝ) :=
         continuous_id.prodMk continuous_const
       exact (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp h
     ne_zero := fun _ => (one_ne_zero : (1 : ℝ) ≠ 0) }⟩

/-- A nonempty `0`-manifold (the point `ℝ⁰`) has no combing: its tangent spaces are zero. -/
theorem isEmpty_combing_point :
    IsEmpty (Manifold.Combing 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) (EuclideanSpace ℝ (Fin 0))) :=
  ⟨fun c => c.ne_zero 0 (PiLp.ext fun i => i.elim0 : (c.toFun 0 : EuclideanSpace ℝ (Fin 0)) = 0)⟩

/-- The real line `ℝ` with the constant unit vector field `v(m) = 1`: a combed `1`-manifold, the
smallest genuine combing (a nonempty `0`-manifold has none, `isEmpty_combing_point`). The term
of `nonempty_combing_real`, named. DSPS p. 9 defines a combing in terms of a nonvanishing
vector field. -/
noncomputable def realCombing : Manifold.Combing 𝓘(ℝ, ℝ) ℝ where
  toFun _ := (1 : ℝ)
  continuous_toFun := by
    have h : Continuous fun m : ℝ => ((m, (1 : ℝ)) : ModelProd ℝ ℝ) :=
      continuous_id.prodMk continuous_const
    exact (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp h
  ne_zero _ := (one_ne_zero : (1 : ℝ) ≠ 0)

/-- The field of `realCombing` is the constant `1`. -/
theorem realCombing_toFun (m : ℝ) : @Eq ℝ (realCombing.toFun m) 1 := rfl

/-- The field of `realCombing` vanishes nowhere (in particular the carrier `ℝ` is not a
nonempty `0`-manifold, cf. `isEmpty_combing_point`). -/
theorem realCombing_ne_zero (m : ℝ) : (realCombing.toFun m : ℝ) ≠ 0 := realCombing.ne_zero m

/-- The plane `ℝ²` with the constant vector field `e₀ = (1, 0)`: a combed `2`-manifold. -/
noncomputable def planeCombing :
    Manifold.Combing 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) where
  toFun _ := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  continuous_toFun := by
    have h : Continuous fun m : EuclideanSpace ℝ (Fin 2) =>
        ((m, EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) :
          ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))) :=
      continuous_id.prodMk continuous_const
    exact (tangentBundleModelSpaceHomeomorph
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).symm.continuous.comp h
  ne_zero _ h := by
    have h' : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = (0 : EuclideanSpace ℝ (Fin 2)) := h
    exact one_ne_zero ((PiLp.single_eq_zero_iff 2 (0 : Fin 2)).1 h')

/-- The field of `planeCombing` is the constant `e₀`. -/
theorem planeCombing_toFun (m : EuclideanSpace ℝ (Fin 2)) :
    planeCombing.toFun m = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := rfl

/-- The trivial homotopy action of `(ℝ, +)` on `ℝ`: `a(g, y) = y`. Degenerate — every element
acts by the identity; it only shows the fields are jointly satisfiable. -/
noncomputable def trivialAction : HomotopyAction ℝ ℝ where
  act := ⟨fun p => p.2, by fun_prop⟩
  one_act := homotopic_of_real _ _
  mul_act := homotopic_of_real _ _

/-- The trivial action moves nothing. -/
theorem trivialAction_act (g y : ℝ) : trivialAction.act (g, y) = y := rfl

/-- In `addAction` the element `1` moves `0` to `1` — the action is not trivial (DSPS
p. 83: the `O(n)`-action on framings, restricted along `Ωξ`, is a genuine action). -/
theorem addAction_act_one_zero : addAction.act (1, 0) = 1 := by
  change (1 : ℝ) + 0 = 1
  exact add_zero 1

/-- `addAction` and `trivialAction` differ at `(1, 0)`. -/
theorem addAction_ne_trivialAction : addAction.act (1, 0) ≠ trivialAction.act (1, 0) := by
  change (1 : ℝ) + 0 ≠ 0
  norm_num

end FramedActionSanity

namespace FramedActionSanity

/-- Agreement: a `D`-framing of a manifold `M` of dimension `k` (Freed's footnote: a
trivialization of `TM` after it is made `D`-dimensional by adding a trivial bundle) exists exactly
when `k ≤ D` and the bundle `ℝ^{D-k} ⊕ TM` admits a global fibrewise-linear trivialization with
fibre `ℝ^{D-k} × E ≅ ℝ^D`.
Catalogue: qt-def-framing-of-a-manifold. -/
theorem dFraming_nonempty_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] (D : ℕ) :
    Nonempty (Manifold.DFraming I M D) ↔ Module.finrank ℝ E ≤ D ∧
      Nonempty (Bundle.Framing ℝ (EuclideanSpace ℝ (Fin (D - Module.finrank ℝ E)) × E)
        (Bundle.Trivial M (EuclideanSpace ℝ (Fin (D - Module.finrank ℝ E))) ×ᵇ
          TangentSpace I)) :=
  ⟨fun ⟨φ⟩ => ⟨φ.finrank_le, ⟨φ.toFraming⟩⟩, fun ⟨h, ⟨f⟩⟩ => ⟨⟨h, f⟩⟩⟩

/-- Agreement: a manifold of dimension `k > D` has no `D`-framing (`TM` cannot be stabilised
down to dimension `D`). Catalogue: qt-def-framing-of-a-manifold. -/
theorem isEmpty_dFraming_of_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {D : ℕ}
    (h : D < Module.finrank ℝ E) : IsEmpty (Manifold.DFraming I M D) :=
  ⟨fun φ => absurd φ.finrank_le (not_le.2 h)⟩

/-- Agreement: the objects of `Bord⟨0···n⟩` are compact `0`-manifolds, i.e. finite sets of points:
the carrier of a `0`-dimensional cubical `0`-bordism `CubicalBordism 0 0` is finite (every chart
lands in the one-point model `ℝ⁰₊`, so points are open, and a compact discrete space is finite).
Catalogue: qt-def-n-category-of-bordisms-with-corners-bord-0-n. -/
theorem finite_carrier_of_cubicalBordism_zero (W : CubicalBordism 0 0) : Finite W.carrier := by
  have hsub : ∀ a b : EuclideanQuadrant 0, a = b := fun a b =>
    Subtype.ext (PiLp.ext fun i => i.elim0)
  have : DiscreteTopology W.carrier := by
    refine discreteTopology_iff_isOpen_singleton.2 fun x => ?_
    have hx := mem_chart_source (EuclideanQuadrant 0) x
    convert (chartAt (EuclideanQuadrant 0) x).open_source
    ext y
    constructor
    · rintro rfl
      exact hx
    · intro hy
      exact (chartAt (EuclideanQuadrant 0) x).injOn hy hx (hsub _ _)
  exact finite_of_compact_of_discrete

end FramedActionSanity

namespace FramedActionSanity

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- The action pulled back along `ξ` sends a loop `γ` and a point `y` to the image of `y` under
the element of `G` that the loop `ξ ∘ γ` of `B` stands for. -/
theorem loopRestrict_act {G Y : Type*} [TopologicalSpace G] [HSpace G] [TopologicalSpace Y]
    (a : HomotopyAction G Y) {X B : Type*} [TopologicalSpace X] [TopologicalSpace B] (ξ : C(X, B))
    (x₀ : X) (θ : LoopSpace B (ξ x₀) ≃ₕ G) (map_e : Joined (θ (Path.refl (ξ x₀))) HSpace.e)
    (map_hmul : (θ.toFun.comp HSpace.hmul).Homotopic (HSpace.hmul.comp (θ.toFun.prodMap θ.toFun)))
    (γ : LoopSpace X x₀) (y : Y) :
    (a.loopRestrict ξ x₀ θ map_e map_hmul).act (γ, y) = a.act (θ (γ.map ξ.continuous), y) :=
  rfl

end FramedActionSanity

namespace FramedActionSanity

/-! ### Homotopy actions: examples, the two laws, transport -/

/-- A continuous action of a topological group on a space is a homotopy action, both laws
holding on the nose. -/
theorem exists_homotopyAction_of_continuousSMul (G Y : Type*) [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] :
    ∃ a : HomotopyAction G Y, ∀ g y, a.act (g, y) = g • y :=
  ⟨{ act := ⟨fun p => p.1 • p.2, continuous_smul⟩
     one_act := by
       convert ContinuousMap.Homotopic.refl (ContinuousMap.id Y) using 1
       ext y
       exact one_smul G y
     mul_act := by
       convert ContinuousMap.Homotopic.refl _ using 1
       ext p
       exact (mul_smul p.1 p.2.1 p.2.2).symm }, fun _ _ => rfl⟩

/-- The orthogonal group `O(n)` acts on `ℝⁿ` by rotating vectors: a homotopy action, the matrix
`g` sending `v` to the product `g v`. -/
theorem exists_homotopyAction_orthogonalGroup_mulVec (n : ℕ) :
    ∃ a : HomotopyAction (Matrix.orthogonalGroup (Fin n) ℝ) (Fin n → ℝ),
      ∀ g v, a.act (g, v) = Matrix.mulVec (g : Matrix (Fin n) (Fin n) ℝ) v :=
  ⟨{ act := ⟨fun p => Matrix.mulVec (p.1 : Matrix (Fin n) (Fin n) ℝ) p.2,
       (continuous_subtype_val.comp continuous_fst).matrix_mulVec continuous_snd⟩
     one_act := by
       convert ContinuousMap.Homotopic.refl (ContinuousMap.id (Fin n → ℝ)) using 1
       ext1 v
       exact Matrix.one_mulVec v
     mul_act := by
       convert ContinuousMap.Homotopic.refl _ using 1
       ext1 p
       exact Matrix.mulVec_mulVec p.2.2 (p.1 : Matrix (Fin n) (Fin n) ℝ)
         (p.2.1 : Matrix (Fin n) (Fin n) ℝ) }, fun _ _ => rfl⟩

/-- The translation `(g, y) ↦ g + y` of the real line, an H-space under addition, is a homotopy
action of the line on itself. -/
theorem exists_homotopyAction_real_add :
    ∃ a : HomotopyAction ℝ ℝ, ∀ g y, a.act (g, y) = g + y :=
  ⟨addAction, fun _ _ => rfl⟩

/-- The laws are asked up to homotopy only: `(g, y) ↦ g + y + 1` is a homotopy action of the
real line on itself, although `0` does not act by the identity and
`(g + h) + y + 1 ≠ g + (h + y + 1) + 1`. -/
theorem exists_homotopyAction_real_add_one :
    ∃ a : HomotopyAction ℝ ℝ, ∀ g y, a.act (g, y) = g + y + 1 :=
  ⟨{ act := ⟨fun p => p.1 + p.2 + 1, by fun_prop⟩
     one_act := homotopic_of_real _ _
     mul_act := homotopic_of_real _ _ }, fun _ _ => rfl⟩

/-- On a discrete space the unit of the H-space acts by the identity. -/
theorem act_e_of_discreteTopology {G Y : Type*} [TopologicalSpace G] [HSpace G]
    [TopologicalSpace Y] [DiscreteTopology Y] (a : HomotopyAction G Y) (y : Y) :
    a.act (HSpace.e, y) = y :=
  congrArg (fun f : C(Y, Y) => f y) (eq_of_homotopic_of_discrete a.one_act)

/-- On a discrete space a product `g ⋀ h` acts as `h` followed by `g`. -/
theorem act_hmul_of_discreteTopology {G Y : Type*} [TopologicalSpace G] [HSpace G]
    [TopologicalSpace Y] [DiscreteTopology Y] (a : HomotopyAction G Y) (g h : G) (y : Y) :
    a.act (HSpace.hmul (g, h), y) = a.act (g, a.act (h, y)) :=
  congrArg (fun f : C(G × G × Y, Y) => f (g, h, y)) (eq_of_homotopic_of_discrete a.mul_act)

/-- The action is a left action: right multiplication `(g, y) ↦ y g` of the discrete group
`SL(2, ℤ)` on itself is not a homotopy action, since its generators `S` and `T` do not
commute. -/
theorem not_exists_homotopyAction_specialLinearGroup_rightMul :
    ¬ ∃ a : HomotopyAction (Matrix.SpecialLinearGroup (Fin 2) ℤ)
        (Matrix.SpecialLinearGroup (Fin 2) ℤ), ∀ p, a.act p = p.2 * p.1 := by
  rintro ⟨a, ha⟩
  have h := act_hmul_of_discreteTopology a ModularGroup.S ModularGroup.T 1
  simp only [ha, one_mul] at h
  have h' : ModularGroup.S * ModularGroup.T = ModularGroup.T * ModularGroup.S := h
  have h'' := congrArg (fun A : Matrix.SpecialLinearGroup (Fin 2) ℤ =>
    (A : Matrix (Fin 2) (Fin 2) ℤ) 0 0) h'
  simp [ModularGroup.coe_S, ModularGroup.coe_T, Matrix.mul_apply, Fin.sum_univ_two] at h''

/-- A homotopy action is carried across a homotopy equivalence: if `G` acts up to homotopy on
`X` and `e : X → Y` is a homotopy equivalence with homotopy inverse `e'`, then
`(g, y) ↦ e (a (g, e' y))` is a homotopy action of `G` on `Y`. This is how the source obtains
its action on the space of fully dualizable objects; a strict action is not carried across. -/
theorem exists_homotopyAction_of_homotopyEquiv {G X Y : Type*} [TopologicalSpace G] [HSpace G]
    [TopologicalSpace X] [TopologicalSpace Y] (a : HomotopyAction G X)
    (e : ContinuousMap.HomotopyEquiv X Y) :
    ∃ b : HomotopyAction G Y, ∀ g y, b.act (g, y) = e.toFun (a.act (g, e.invFun y)) := by
  refine ⟨{ act := e.toFun.comp (a.act.comp ((ContinuousMap.id G).prodMap e.invFun))
            one_act := ?_, mul_act := ?_ }, fun _ _ => rfl⟩
  · have h1 : (e.toFun.comp ((a.act.comp ⟨fun x => (HSpace.e, x), by fun_prop⟩).comp
        e.invFun)).Homotopic (e.toFun.comp ((ContinuousMap.id X).comp e.invFun)) :=
      (ContinuousMap.Homotopic.refl e.toFun).comp
        (a.one_act.comp (ContinuousMap.Homotopic.refl e.invFun))
    exact h1.trans e.right_inv
  · let T : C(G × G × Y, G × G × X) :=
      (ContinuousMap.id G).prodMap ((ContinuousMap.id G).prodMap e.invFun)
    let U : C(G × G × Y, G × X) :=
      ⟨fun p => (p.1, a.act (p.2.1, e.invFun p.2.2)), by fun_prop⟩
    have h1 : (e.toFun.comp ((a.act.comp ⟨fun p : G × G × X =>
        (HSpace.hmul (p.1, p.2.1), p.2.2), by fun_prop⟩).comp T)).Homotopic
        (e.toFun.comp ((a.act.comp ⟨fun p : G × G × X => (p.1, a.act (p.2.1, p.2.2)),
          by fun_prop⟩).comp T)) :=
      (ContinuousMap.Homotopic.refl e.toFun).comp
        (a.mul_act.comp (ContinuousMap.Homotopic.refl T))
    have h2 : (e.toFun.comp ((a.act.comp ((ContinuousMap.id G).prodMap
        (e.invFun.comp e.toFun))).comp U)).Homotopic
        (e.toFun.comp ((a.act.comp ((ContinuousMap.id G).prodMap
          (ContinuousMap.id X))).comp U)) :=
      (ContinuousMap.Homotopic.refl e.toFun).comp
        (((ContinuousMap.Homotopic.refl a.act).comp
          ((ContinuousMap.Homotopic.refl (ContinuousMap.id G)).prodMap e.left_inv)).comp
          (ContinuousMap.Homotopic.refl U))
    exact h1.trans h2.symm

/-! ### The action of a loop space pulled back along a map -/

/-- Pulled back along a map `ξ` of the line, the translation action makes a loop `γ` translate by
the number that stands for the loop `ξ ∘ γ`. -/
theorem loopRestrict_act_of_add (a : HomotopyAction ℝ ℝ) (ha : ∀ g y, a.act (g, y) = g + y)
    (ξ : C(ℝ, ℝ)) (θ : LoopSpace ℝ (ξ 0) ≃ₕ ℝ)
    (h1 : Joined (θ (Path.refl (ξ 0))) HSpace.e)
    (h2 : (θ.toFun.comp HSpace.hmul).Homotopic (HSpace.hmul.comp (θ.toFun.prodMap θ.toFun)))
    (γ : LoopSpace ℝ (0 : ℝ)) (y : ℝ) :
    (a.loopRestrict ξ 0 θ h1 h2).act (γ, y) = θ (γ.map ξ.continuous) + y :=
  ha _ y

/-- A map `ξ` may be used with `θ` the identity: every homotopy action of the loops of `B` pulls
back to one of the loops of `X`, the loop `γ` of `X` acting as the loop `ξ ∘ γ` of `B`. -/
theorem exists_loopRestrict_map {X B Y : Type*} [TopologicalSpace X] [TopologicalSpace B]
    [TopologicalSpace Y] (ξ : C(X, B)) (x₀ : X) (a : HomotopyAction (LoopSpace B (ξ x₀)) Y) :
    ∀ γ y, (a.loopRestrict ξ x₀ (ContinuousMap.HomotopyEquiv.refl _) (Joined.refl _)
      (ContinuousMap.Homotopic.refl _)).act (γ, y) = a.act (γ.map ξ.continuous, y) :=
  fun _ _ => rfl

/-- Pulled back along the identity, a homotopy action of the loops of `X` is unchanged. -/
theorem loopRestrict_id_act {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X}
    (a : HomotopyAction (LoopSpace X x₀) Y) (γ : LoopSpace X x₀) (y : Y) :
    (a.loopRestrict (ContinuousMap.id X) x₀ (ContinuousMap.HomotopyEquiv.refl _) (Joined.refl _)
      (ContinuousMap.Homotopic.refl _)).act (γ, y) = a.act (γ, y) :=
  congrArg (fun g => a.act (g, y)) (Path.ext rfl)

/-- Along a constant map every loop acts by a map homotopic to the identity. -/
theorem loopRestrict_const_act_homotopic {G Y X B : Type*} [TopologicalSpace G] [HSpace G]
    [TopologicalSpace Y] [TopologicalSpace X] [TopologicalSpace B] (a : HomotopyAction G Y)
    (b : B) (x₀ : X) (θ : LoopSpace B b ≃ₕ G) (h1 : Joined (θ (Path.refl b)) HSpace.e)
    (h2 : (θ.toFun.comp HSpace.hmul).Homotopic (HSpace.hmul.comp (θ.toFun.prodMap θ.toFun)))
    (γ : LoopSpace X x₀) :
    let c := a.loopRestrict (ContinuousMap.const X b) x₀ θ h1 h2
    (c.act.comp ⟨fun y => (γ, y), by fun_prop⟩).Homotopic (ContinuousMap.id Y) := by
  intro c
  convert c.one_act using 1
  ext y
  exact congrArg (fun g => a.act (θ g, y)) (Path.ext rfl)

end FramedActionSanity
