import Canon.FactorizationHomology.FramedManifold
import Canon.Lemmas.Bordism.Higher.TangentPreimage
import Canon.Lemmas.FactorizationHomology.FramedCircle
import Canon.Lemmas.FactorizationHomology.FramingGraph
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Tests for framed manifolds

* examples: `ℝ^n` with a constant invertible framing (`exists_framedManifold_lin`), in particular
  the point for `n = 0` (`support_lin_zero_subsingleton`); the empty manifold
  (`exists_framedManifold_empty`); an open part of a framed manifold
  (`exists_framedManifold_halfSpace`), which need not be connected
  (`exists_not_isPreconnected_support`); the unit circle framed by its counterclockwise unit
  tangent vector, which is compact (`exists_isCompact_framedManifold`); any finite number of
  points, for `n = 0` (`exists_ncard_support_eq`);
* non-examples: `ℝ^n` with a constant framing that is not invertible
  (`isFramingGraph_lin_iff`); the closed half-line, which has a boundary
  (`not_isFramingGraph_ray`); the line with the framing that changes its sign at `0`, which is
  not continuous (`not_isFramingGraph_signFlip`); a line with a normal vector in place of its
  tangent vector (`not_isFramingGraph_normal`); a single triple (`not_isFramingGraph_singleton`);
* values: the counterclockwise unit vector at a point of the circle has the coordinate `1`
  (`graph_circle_unit`), and the radial vector is not tangent (`not_mem_graph_circle_radial`);
  different constant framings give different framed manifolds (`lin_injective`);
* properties: at every point the coordinates are a linear bijection between the tangent vectors
  and `ℝ^n` (`existsUnique_vector`, `coord_unique`, `mem_graph_add`, `mem_graph_smul`); they and
  their inverses are continuous (`continuous_coord`, `continuous_vector`); the points form a
  submanifold of dimension `n` of some `ℝ^r × ℝ^n` (`isSubmanifold_support`), and the vectors at a
  point are its tangent vectors there (`exists_mem_graph_iff_mem_tangentSpace`);
* framings of stabilised tangent bundles: the trivialisations of `TM ⊕ ℝ^k`, for a manifold `M`
  of dimension `m`, are the framings of `M × ℝ^k` that do not depend on the last coordinates
  (`isFramingGraph_cylinder_iff`); the sphere `S^m` has one for `k = 1`
  (`exists_framedManifold_sphere_cylinder`).
-/

namespace FactorizationHomology

open Topology Set
open HigherBord
open scoped ContDiff

variable {n : ℕ}

/-! ### Examples -/

/-- `ℝ^n` with a constant invertible framing is a framed manifold with these coordinates. -/
theorem exists_framedManifold_lin (A : GLn n) :
    ∃ M : FramedManifold n, (∀ y : Inf n, y ∈ M.support ↔ y.1 = 0) ∧ ∀ x v : Fin n → ℝ,
      (((0, x) : Inf n), ((0, v) : Inf n), (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) v) ∈ M.graph :=
  ⟨FramedManifold.lin A, fun _ => FrGraph.mem_support_lin_iff, fun _ _ => ⟨rfl, rfl, rfl⟩⟩

/-- In dimension `0` the space with a constant framing is a point. -/
theorem support_lin_zero_subsingleton (A : GLn 0) :
    (FramedManifold.lin A).support.Subsingleton ∧ (FramedManifold.lin A).support.Nonempty :=
  ⟨fun _ hy _ hz => Prod.ext ((FrGraph.mem_support_lin_iff.1 hy).trans
      (FrGraph.mem_support_lin_iff.1 hz).symm) (Subsingleton.elim _ _),
    (0, 0), FrGraph.mem_support_lin_iff.2 rfl⟩

/-- The open half-space of `ℝ^(n+1)` with the standard framing is a framed manifold. -/
theorem exists_framedManifold_halfSpace :
    ∃ M : FramedManifold (n + 1), ∀ y : Inf (n + 1),
      y ∈ M.support ↔ y.1 = 0 ∧ 0 < y.2 0 := by
  refine ⟨(FramedManifold.lin 1).restrict {y | 0 < y.2 0}
    (isOpen_lt continuous_const ((continuous_apply 0).comp continuous_snd)), fun y => ?_⟩
  rw [FramedManifold.mem_support_restrict_iff]
  exact and_congr_left' FrGraph.mem_support_lin_iff

/-- The empty set is a framed manifold. -/
theorem exists_framedManifold_empty : ∃ M : FramedManifold n, M.support = ∅ :=
  ⟨(FramedManifold.lin 1).restrict ∅ isOpen_empty, Set.ext fun y => by
    rw [FramedManifold.mem_support_restrict_iff]
    simp⟩

/-- A framed manifold need not be connected, as the line without the origin shows. -/
theorem exists_not_isPreconnected_support : ∃ M : FramedManifold 1, ¬ IsPreconnected M.support := by
  have hc : Continuous fun y : Inf 1 => y.2 0 := (continuous_apply 0).comp continuous_snd
  refine ⟨(FramedManifold.lin 1).restrict {y | y.2 0 ≠ 0} (isOpen_ne_fun hc continuous_const),
    fun h => ?_⟩
  have hmem (t : ℝ) (ht : t ≠ 0) : ((0, fun _ => t) : Inf 1) ∈
      ((FramedManifold.lin 1).restrict {y : Inf 1 | y.2 0 ≠ 0}
        (isOpen_ne_fun hc continuous_const)).support :=
    (FramedManifold.mem_support_restrict_iff ..).2 ⟨FrGraph.mem_support_lin_iff.2 rfl, ht⟩
  obtain ⟨y, hy, h0⟩ := h.intermediate_value (hmem (-1) (by norm_num)) (hmem 1 one_ne_zero)
    hc.continuousOn (show (0 : ℝ) ∈ Icc (-1) 1 by norm_num)
  exact ((FramedManifold.mem_support_restrict_iff ..).1 hy).2 h0

/-- There is a compact framed manifold of dimension one that is not empty: the circle. -/
theorem exists_isCompact_framedManifold :
    ∃ M : FramedManifold 1, IsCompact M.support ∧ M.support.Nonempty :=
  ⟨FramedManifold.circle, isCompact_support_circle, by
    rw [support_circle]
    exact ⟨_, planePoint 1 0, by simp [planeCircle, planePoint], rfl⟩⟩

/-- In dimension `0` every finite number of points is a framed manifold. -/
theorem exists_ncard_support_eq (k : ℕ) : ∃ M : FramedManifold 0, M.support.ncard = k := by
  let p (i : Fin k) : (Fin 1 → ℝ) × (Fin 0 → ℝ) := (fun _ => i, 0)
  have hp : Function.Injective p := fun i j h => by
    have : (i : ℝ) = j := congrFun (congrArg Prod.fst h) 0
    exact Fin.ext (by exact_mod_cast this)
  have hF (x) (hx : x ∈ range p) : IsLocalEquation (range p) x fun q => q.1 - x.1 := by
    refine ⟨by fun_prop, ?_, {q | |q.1 0 - x.1 0| < 1},
      isOpen_lt (by fun_prop) continuous_const, by simp, ?_⟩
    · rw [(hasFDerivAt_fst.sub_const x.1).fderiv]
      exact Prod.fst_surjective
    · ext q
      refine and_congr_left fun hq => ⟨?_, fun h => ?_⟩
      · obtain ⟨i, rfl⟩ := hx
        rintro ⟨j, rfl⟩
        have h : |(j : ℝ) - i| < 1 := hq
        have h' : |((j : ℕ) : ℤ) - ((i : ℕ) : ℤ)| < 1 := by exact_mod_cast h
        rw [show j = i from Fin.ext (by have := Int.abs_lt_one_iff.1 h'; omega)]
        exact sub_self _
      · rwa [show q = x from Prod.ext (sub_eq_zero.1 h) (Subsingleton.elim _ _)]
  have hT (x) (hx : x ∈ range p) (u) (hu : u ∈ tangentSpace (range p) x) : u = 0 := by
    rw [tangentSpace_eq_ker (hF x hx) hx, (hasFDerivAt_fst.sub_const x.1).fderiv] at hu
    exact Prod.ext hu (Subsingleton.elim _ _)
  have hG := isFramingGraph_of_continuous (M := range p)
    (fun x hx => ⟨1, _, by simp, hF x hx⟩) (fun _ => 0) (fun _ _ => 0) (fun _ _ => zero_mem _)
    (fun _ _ => Subsingleton.elim _ _) (fun x u hu => (hT x x.2 u hu).symm) continuous_const
    continuous_const
  refine ⟨⟨_, hG⟩, ?_⟩
  rw [show FramedManifold.support ⟨_, hG⟩ = (toInf 1 0 ∘ p) '' univ from Set.ext fun z =>
      ⟨fun ⟨_, _, ⟨_, i, rfl⟩, _, _, h⟩ => ⟨i, trivial, (congrArg Prod.fst h).symm⟩,
        fun ⟨i, _, h⟩ => h ▸ ⟨_, _, ⟨p i, i, rfl⟩, 0, zero_mem _, rfl⟩⟩,
    ncard_image_of_injective _ ((toInf_injective 1 0).comp hp), ncard_univ, Nat.card_fin]

/-! ### Values -/

/-- At the point `(a, b)` of the circle the counterclockwise unit vector `(-b, a)` has the
coordinate `1`. -/
theorem graph_circle_unit {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    (toInf 1 1 (planePoint a b), toInf 1 1 (planePoint (-b) a), (1 : Fin 1 → ℝ)) ∈
      FramedManifold.circle.graph := by
  simpa using mem_graph_circle h 1

/-- The radial vector at the point `(1, 0)` of the circle is not a tangent vector. -/
theorem not_mem_graph_circle_radial (v : Fin 1 → ℝ) :
    (toInf 1 1 (planePoint 1 0), toInf 1 1 (planePoint 1 0), v) ∉
      FramedManifold.circle.graph := by
  rintro ⟨y, u, hu, h⟩
  simp only [Prod.mk.injEq] at h
  have hy := toInf_injective 1 1 h.1
  have hu' := toInf_injective 1 1 h.2.1
  rw [mem_tangentSpace_planeCircle y.2, ← hy, ← hu'] at hu
  simp [planePoint] at hu

/-- Different constant framings give different framed manifolds. -/
theorem lin_injective : Function.Injective (FramedManifold.lin : GLn n → FramedManifold n) := by
  intro A B h
  refine Units.ext (ContinuousLinearMap.ext fun v => ?_)
  have hA : (((0, 0) : Inf n), ((0, v) : Inf n), (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) v) ∈
      (FramedManifold.lin A).graph := ⟨rfl, rfl, rfl⟩
  rw [h] at hA
  exact hA.2.2

/-! ### Properties -/

/-- At every point of a framed manifold every vector of `ℝ^n` is the vector of coordinates of
exactly one tangent vector. -/
theorem existsUnique_vector (M : FramedManifold n) {y : Inf n} (hy : y ∈ M.support)
    (v : Fin n → ℝ) : ∃! u, (y, u, v) ∈ M.graph := by
  obtain ⟨u, hu⟩ := M.exists_mem hy v
  exact ⟨u, hu, fun u' hu' => M.eq_of_mem hu' hu⟩

/-- A tangent vector has only one vector of coordinates. -/
theorem coord_unique (M : FramedManifold n) {y u : Inf n} {v v' : Fin n → ℝ}
    (h : (y, u, v) ∈ M.graph) (h' : (y, u, v') ∈ M.graph) : v = v' :=
  M.coord_eq_of_mem h h'

theorem toInf_add (r : ℕ) (p q : (Fin r → ℝ) × (Fin n → ℝ)) :
    toInf r n (p + q) = toInf r n p + toInf r n q := by
  refine Prod.ext (funext fun i => ?_) rfl
  by_cases hi : i < r <;> simp [toInf, extendZero, hi]

theorem toInf_smul (r : ℕ) (c : ℝ) (p : (Fin r → ℝ) × (Fin n → ℝ)) :
    toInf r n (c • p) = c • toInf r n p := by
  refine Prod.ext (funext fun i => ?_) rfl
  by_cases hi : i < r <;> simp [toInf, extendZero, hi]

/-- Coordinates are additive. -/
theorem mem_graph_add (M : FramedManifold n) {y u u' : Inf n} {v v' : Fin n → ℝ}
    (h : (y, u, v) ∈ M.graph) (h' : (y, u', v') ∈ M.graph) :
    (y, u + u', v + v') ∈ M.graph := by
  obtain ⟨r, S, φ, -, -, hG⟩ := M.isFramingGraph
  rw [hG] at h h' ⊢
  obtain ⟨x, a, ha⟩ := h
  obtain ⟨x', b, hb⟩ := h'
  simp only [Prod.mk.injEq] at ha hb
  obtain rfl : x = x' := Subtype.ext (toInf_injective r n (ha.1.symm.trans hb.1))
  refine ⟨x, a + b, Prod.ext ha.1 (Prod.ext ?_ ?_)⟩
  · show u + u' = toInf r n ((a + b : tangentSpace S (x : (Fin r → ℝ) × (Fin n → ℝ))) : _)
    rw [ha.2.1, hb.2.1, Submodule.coe_add, toInf_add]
  · show v + v' = φ x (a + b)
    rw [ha.2.2, hb.2.2, map_add]

/-- Coordinates commute with multiplication by numbers. -/
theorem mem_graph_smul (M : FramedManifold n) {y u : Inf n} {v : Fin n → ℝ}
    (h : (y, u, v) ∈ M.graph) (c : ℝ) : (y, c • u, c • v) ∈ M.graph := by
  obtain ⟨r, S, φ, -, -, hG⟩ := M.isFramingGraph
  rw [hG] at h ⊢
  obtain ⟨x, a, ha⟩ := h
  simp only [Prod.mk.injEq] at ha
  refine ⟨x, c • a, Prod.ext ha.1 (Prod.ext ?_ ?_)⟩
  · show c • u = toInf r n ((c • a : tangentSpace S (x : (Fin r → ℝ) × (Fin n → ℝ))) : _)
    rw [ha.2.1, Submodule.coe_smul, toInf_smul]
  · show c • v = φ x (c • a)
    rw [ha.2.2, map_smul]

/-- The coordinates of a tangent vector depend continuously on the point and the vector. -/
theorem continuous_coord (M : FramedManifold n) {X : Type*} [TopologicalSpace X]
    {y u : X → Inf n} {v : X → Fin n → ℝ} (hy : Continuous y) (hu : Continuous u)
    (h : ∀ x, (y x, u x, v x) ∈ M.graph) : Continuous v := by
  obtain ⟨r, S, φ, -, hφ, hG⟩ := M.isFramingGraph
  simp only [hG] at h
  choose a b hab using h
  simp only [Prod.mk.injEq] at hab
  have ha : Continuous a := by
    refine continuous_induced_rng.2 ((isEmbedding_toInf r n).continuous_iff.2 ?_)
    exact hy.congr fun x => (hab x).1
  have hb : Continuous fun x => (b x : (Fin r → ℝ) × (Fin n → ℝ)) :=
    (isEmbedding_toInf r n).continuous_iff.2 (hu.congr fun x => (hab x).2.1)
  exact ((continuous_snd.comp hφ.continuous).comp ((ha.prodMk hb).subtype_mk
    fun x => (b x).2)).congr fun x => (hab x).2.2.symm

/-- The tangent vector with given coordinates depends continuously on the point and the
coordinates. -/
theorem continuous_vector (M : FramedManifold n) {X : Type*} [TopologicalSpace X]
    {y u : X → Inf n} {v : X → Fin n → ℝ} (hy : Continuous y) (hv : Continuous v)
    (h : ∀ x, (y x, u x, v x) ∈ M.graph) : Continuous u := by
  obtain ⟨r, S, φ, -, hφ, hG⟩ := M.isFramingGraph
  simp only [hG] at h
  choose a b hab using h
  simp only [Prod.mk.injEq] at hab
  have ha : Continuous a := by
    refine continuous_induced_rng.2 ((isEmbedding_toInf r n).continuous_iff.2 ?_)
    exact hy.congr fun x => (hab x).1
  let e := hφ.homeomorph
  have key : ∀ x, e.symm (a x, v x) = ⟨(a x, b x), (b x).2⟩ := fun x =>
    e.symm_apply_eq.2 (Prod.ext rfl (hab x).2.2)
  have h1 : Continuous fun x => (e.symm (a x, v x)).1.2 :=
    continuous_snd.comp (continuous_subtype_val.comp (e.symm.continuous.comp (ha.prodMk hv)))
  refine ((continuous_toInf r n).comp h1).congr fun x => ?_
  rw [Function.comp_apply, key x]
  exact (hab x).2.1.symm

/-- The points of a framed manifold are a submanifold of dimension `n` of some `ℝ^r × ℝ^n`. -/
theorem isSubmanifold_support (M : FramedManifold n) :
    ∃ (r : ℕ) (S : Set ((Fin r → ℝ) × (Fin n → ℝ))),
      IsSubmanifold n S ∧ M.support = toInf r n '' S :=
  M.exists_support_eq_image

/-- The linear map that cuts or extends the first coordinates. -/
noncomputable def recast (r r' n : ℕ) :
    ((Fin r → ℝ) × (Fin n → ℝ)) →L[ℝ] (Fin r' → ℝ) × (Fin n → ℝ) :=
  (ContinuousLinearMap.pi fun i => if h : i.1 < r then ContinuousLinearMap.proj ⟨i.1, h⟩
    else 0).prodMap (ContinuousLinearMap.id ℝ (Fin n → ℝ))

theorem recast_eq {r r' : ℕ} {p : (Fin r → ℝ) × (Fin n → ℝ)} {q : (Fin r' → ℝ) × (Fin n → ℝ)}
    (h : toInf r n p = toInf r' n q) : recast r r' n p = q := by
  refine Prod.ext (funext fun i => ?_) (show p.2 = q.2 from congrArg Prod.snd h)
  have hi : extendZero r p.1 i = q.1 i := by
    rw [show extendZero r p.1 = extendZero r' q.1 from congrArg Prod.fst h]
    simp [extendZero]
  rw [← hi]
  by_cases hi : i.1 < r <;> simp [recast, extendZero, hi]

/-- Tangent vectors do not depend on the space `ℝ^r × ℝ^n` around a submanifold. -/
theorem exists_tangent_of_image_eq {r r' : ℕ} {S : Set ((Fin r → ℝ) × (Fin n → ℝ))}
    {S' : Set ((Fin r' → ℝ) × (Fin n → ℝ))} (hS : IsSubmanifold n S)
    (h : toInf r n '' S = toInf r' n '' S') {y} (hy : y ∈ S) {u} (hu : u ∈ tangentSpace S y) :
    ∃ u' ∈ tangentSpace S' (recast r r' n y), toInf r' n u' = toInf r n u := by
  have key : ∀ p ∈ S, recast r r' n p ∈ S' ∧ toInf r' n (recast r r' n p) = toInf r n p :=
    fun p hp => by
      obtain ⟨q, hq, e⟩ := h ▸ mem_image_of_mem _ hp
      rw [recast_eq e.symm]
      exact ⟨hq, e⟩
  obtain ⟨c, F, -, hF⟩ := hS y hy
  rw [tangentSpace_eq_ker hF hy, LinearMap.mem_ker] at hu
  obtain ⟨γ, hγ, h0, hM⟩ := hF.exists_curve hy hu
  refine ⟨recast r r' n u, mem_tangentSpace_of_hasDerivAt
    ((recast r r' n).hasFDerivAt.comp_hasDerivAt 0 hγ) (congrArg _ h0)
    (hM.mono fun t ht => (key _ ht).1), ?_⟩
  refine Prod.ext (funext fun i => ?_) rfl
  by_cases hi : i < r'
  · by_cases hi' : i < r <;> simp [toInf, extendZero, recast, hi, hi']
  · by_cases hi' : i < r
    · let c := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) ⟨i, hi'⟩).comp
        (ContinuousLinearMap.fst ℝ _ (Fin n → ℝ))
      have hz : ∀ᶠ t in 𝓝 (0 : ℝ), c (γ t) = 0 := hM.mono fun t ht => by
        simpa [c, toInf, extendZero, hi, hi', eq_comm] using
          congrFun (congrArg Prod.fst (key _ ht).2) i
      simpa [c, toInf, extendZero, hi, hi', eq_comm] using
        (c.hasFDerivAt.comp_hasDerivAt 0 hγ).unique
          ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hz)
    · simp [toInf, extendZero, hi, hi']

/-- The vectors that occur in the graph at a point of a framed manifold are its tangent vectors
there. -/
theorem exists_mem_graph_iff_mem_tangentSpace (M : FramedManifold n) {r : ℕ}
    {S : Set ((Fin r → ℝ) × (Fin n → ℝ))} (hS : IsSubmanifold n S)
    (h : M.support = toInf r n '' S) {y u : (Fin r → ℝ) × (Fin n → ℝ)} (hy : y ∈ S) :
    (∃ v, (toInf r n y, toInf r n u, v) ∈ M.graph) ↔ u ∈ tangentSpace S y := by
  obtain ⟨r', S', φ, hS', -, hG⟩ := M.isFramingGraph
  have h' : M.support = toInf r' n '' S' := by
    ext z
    simp only [FramedManifold.support, FrGraph.support, hG]
    constructor
    · rintro ⟨_, _, y, _, h⟩
      exact ⟨y, y.2, (congrArg Prod.fst h).symm⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨_, _, ⟨y, hy⟩, 0, rfl⟩
  constructor
  · rintro ⟨v, hv⟩
    rw [hG] at hv
    obtain ⟨y', u', e⟩ := hv
    simp only [Prod.mk.injEq] at e
    obtain ⟨w, hw, e'⟩ := exists_tangent_of_image_eq hS' (h'.symm.trans h) y'.2 u'.2
    rw [recast_eq e.1.symm] at hw
    rwa [← toInf_injective r n (e'.trans e.2.1.symm)]
  · intro hu
    obtain ⟨w, hw, e⟩ := exists_tangent_of_image_eq hS (h.symm.trans h') hy hu
    obtain ⟨y', hy', e'⟩ := (h.symm.trans h') ▸ mem_image_of_mem _ hy
    rw [recast_eq e'.symm] at hw
    rw [hG]
    exact ⟨_, ⟨y', hy'⟩, ⟨w, hw⟩, by rw [e', e]⟩

/-! ### Framings of stabilised tangent bundles -/

/-- The projection of `ℝ^r × ℝ^(m + k)` onto `ℝ^r × ℝ^m` that forgets the last `k`
coordinates. -/
noncomputable def forgetLast (r m k : ℕ) :
    ((Fin r → ℝ) × (Fin (m + k) → ℝ)) →L[ℝ] (Fin r → ℝ) × (Fin m → ℝ) :=
  (ContinuousLinearMap.id ℝ (Fin r → ℝ)).prodMap
    (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castAdd k i))

/-- The vector of `ℝ^r × ℝ^(m + k)` with the last coordinates `t`. -/
def appendLast {r m k : ℕ} (p : (Fin r → ℝ) × (Fin m → ℝ)) (t : Fin k → ℝ) :
    (Fin r → ℝ) × (Fin (m + k) → ℝ) := (p.1, Fin.append p.2 t)

theorem forgetLast_appendLast {r m k : ℕ} (p : (Fin r → ℝ) × (Fin m → ℝ)) (t : Fin k → ℝ) :
    forgetLast r m k (appendLast p t) = p :=
  Prod.ext rfl (funext fun i => Fin.append_left p.2 t i)

theorem appendLast_forgetLast {r m k : ℕ} (p : (Fin r → ℝ) × (Fin (m + k) → ℝ)) :
    appendLast (forgetLast r m k p) (fun i => p.2 (Fin.natAdd m i)) = p :=
  Prod.ext rfl (Fin.append_castAdd_natAdd ..)

theorem continuous_toInf_appendLast {r m k : ℕ} {X : Type*} [TopologicalSpace X]
    {p : X → (Fin r → ℝ) × (Fin m → ℝ)} {t : X → Fin k → ℝ} (hp : Continuous p)
    (ht : Continuous t) : Continuous fun x => toInf r (m + k) (appendLast (p x) (t x)) := by
  refine (continuous_toInf _ _).comp ((continuous_fst.comp hp).prodMk (continuous_pi fun i => ?_))
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [Fin.append_left]
    fun_prop
  · simp only [Fin.append_right]
    fun_prop

theorem isSubmanifold_cylinder {r m : ℕ} {M : Set ((Fin r → ℝ) × (Fin m → ℝ))}
    (hM : IsSubmanifold m M) (k : ℕ) : IsSubmanifold (m + k) (forgetLast r m k ⁻¹' M) := by
  intro x hx
  obtain ⟨c, F, hc, hF⟩ := hM _ hx
  refine ⟨c, F ∘ forgetLast r m k, ?_, hF.comp_linear _ fun y => ?_⟩
  · simp at hc ⊢
    omega
  · obtain ⟨e, he⟩ := hF.2.1 y
    exact ⟨appendLast e 0, by rw [forgetLast_appendLast, he]⟩

theorem mem_tangentSpace_cylinder {r m k : ℕ} {M : Set ((Fin r → ℝ) × (Fin m → ℝ))}
    (hM : IsSubmanifold m M) {x : (Fin r → ℝ) × (Fin (m + k) → ℝ)}
    (hx : forgetLast r m k x ∈ M) {u : (Fin r → ℝ) × (Fin (m + k) → ℝ)} :
    u ∈ tangentSpace (forgetLast r m k ⁻¹' M) x ↔
      forgetLast r m k u ∈ tangentSpace M (forgetLast r m k x) := by
  obtain ⟨c, F, hc, hF⟩ := hM _ hx
  have hs : LinearMap.range (fderiv ℝ (forgetLast r m k) x :
      (Fin r → ℝ) × (Fin (m + k) → ℝ) →ₗ[ℝ] (Fin r → ℝ) × (Fin m → ℝ)) = ⊤ := by
    rw [ContinuousLinearMap.fderiv]
    exact LinearMap.range_eq_top.2 fun y => ⟨appendLast y 0, forgetLast_appendLast y 0⟩
  rw [tangentSpace_preimage_of_transverse (forgetLast r m k).contDiff hx hF
    (by rw [hs, top_sup_eq]), ContinuousLinearMap.fderiv]
  rfl

/-- **Framings of stabilised tangent bundles.**  Let `M` be an `m`-dimensional submanifold, and
let linear isomorphisms `φ y` from `T_yM ⊕ ℝ^k` onto `ℝ^(m + k)` be given.  They form a
trivialisation of the stabilised tangent bundle, an `(m + k)`-framing of `M`, exactly when
`M × ℝ^k` with these coordinates, the same at all points over one point of `M`, is a framed
manifold of dimension `m + k`. -/
theorem isFramingGraph_cylinder_iff {r m k : ℕ} {M : Set ((Fin r → ℝ) × (Fin m → ℝ))}
    (hM : IsSubmanifold m M)
    (φ : ∀ y : M, (tangentSpace M (y : (Fin r → ℝ) × (Fin m → ℝ)) × (Fin k → ℝ)) ≃ₗ[ℝ]
      (Fin (m + k) → ℝ)) :
    IsFramingGraph {g : Inf (m + k) × Inf (m + k) × (Fin (m + k) → ℝ) |
      ∃ (y : M) (t : Fin k → ℝ) (u : tangentSpace M (y : (Fin r → ℝ) × (Fin m → ℝ)))
        (s : Fin k → ℝ), g = (toInf r (m + k) (appendLast y t), toInf r (m + k) (appendLast u s),
          φ y (u, s))} ↔
    IsHomeomorph (fun p : {p : M × (((Fin r → ℝ) × (Fin m → ℝ)) × (Fin k → ℝ)) //
        p.2.1 ∈ tangentSpace M (p.1 : (Fin r → ℝ) × (Fin m → ℝ))} =>
      ((p.1.1, φ p.1.1 (⟨p.1.2.1, p.2⟩, p.1.2.2)) : M × (Fin (m + k) → ℝ))) := by
  let T := {p : M × (((Fin r → ℝ) × (Fin m → ℝ)) × (Fin k → ℝ)) //
    p.2.1 ∈ tangentSpace M (p.1 : (Fin r → ℝ) × (Fin m → ℝ))}
  constructor
  · intro h
    have hT : Continuous fun p : T => φ p.1.1 (⟨p.1.2.1, p.2⟩, p.1.2.2) := by
      have h1 : Continuous fun p : T => toInf r (m + k) (appendLast p.1.1 (0 : Fin k → ℝ)) :=
        continuous_toInf_appendLast (by fun_prop) continuous_const
      have h2 : Continuous fun p : T => toInf r (m + k) (appendLast p.1.2.1 p.1.2.2) :=
        continuous_toInf_appendLast (by fun_prop) (by fun_prop)
      exact continuous_coord ⟨_, h⟩ h1 h2 fun p => ⟨p.1.1, 0, ⟨p.1.2.1, p.2⟩, p.1.2.2, rfl⟩
    refine isHomeomorph_iff_exists_inverse.2 ⟨(continuous_fst.comp continuous_subtype_val).prodMk
      hT, fun z => ⟨(z.1, ((φ z.1).symm z.2).1, ((φ z.1).symm z.2).2), ((φ z.1).symm z.2).1.2⟩,
      fun p => by simp, fun z => by simp, ?_⟩
    have h1 : Continuous fun z : M × (Fin (m + k) → ℝ) =>
        toInf r (m + k) (appendLast z.1 (0 : Fin k → ℝ)) :=
      continuous_toInf_appendLast (by fun_prop) continuous_const
    have h2 : Continuous fun z : M × (Fin (m + k) → ℝ) =>
        appendLast (((φ z.1).symm z.2).1 : (Fin r → ℝ) × (Fin m → ℝ)) ((φ z.1).symm z.2).2 :=
      (isEmbedding_toInf r (m + k)).continuous_iff.2 (continuous_vector ⟨_, h⟩ h1 continuous_snd
        fun z => ⟨z.1, 0, ((φ z.1).symm z.2).1, ((φ z.1).symm z.2).2, by simp⟩)
    have h3 : Continuous fun z : M × (Fin (m + k) → ℝ) => ((φ z.1).symm z.2).2 :=
      (continuous_pi fun i => (continuous_apply (Fin.natAdd m i)).comp
        (continuous_snd.comp h2)).congr fun z => funext fun i => Fin.append_right ..
    exact (continuous_fst.prodMk ((((forgetLast r m k).continuous.comp h2).congr
      fun z => forgetLast_appendLast _ _).prodMk h3)).subtype_mk _
  · intro h
    let φ' (y : forgetLast r m k ⁻¹' M) : tangentSpace (forgetLast r m k ⁻¹' M)
        (y : (Fin r → ℝ) × (Fin (m + k) → ℝ)) ≃ₗ[ℝ] (Fin (m + k) → ℝ) :=
      LinearEquiv.trans
        { toFun := fun u => (⟨forgetLast r m k u, (mem_tangentSpace_cylinder hM y.2).1 u.2⟩,
            fun i => u.1.2 (Fin.natAdd m i))
          map_add' := fun u v => Prod.ext (Subtype.ext (map_add _ _ _)) rfl
          map_smul' := fun c v => Prod.ext (Subtype.ext (map_smul _ _ _)) rfl
          invFun := fun w => ⟨appendLast w.1 w.2, (mem_tangentSpace_cylinder hM y.2).2 (by
            rw [forgetLast_appendLast]
            exact w.1.2)⟩
          left_inv := fun u => Subtype.ext (appendLast_forgetLast _)
          right_inv := fun w => Prod.ext (Subtype.ext (forgetLast_appendLast _ _))
            (funext fun i => Fin.append_right ..) } (φ ⟨forgetLast r m k y, y.2⟩)
    let π (y : forgetLast r m k ⁻¹' M) : M := ⟨forgetLast r m k y, y.2⟩
    have hπ : Continuous π := by fun_prop
    let T' := {p : (forgetLast r m k ⁻¹' M) × ((Fin r → ℝ) × (Fin (m + k) → ℝ)) //
      p.2 ∈ tangentSpace (forgetLast r m k ⁻¹' M) (p.1 : (Fin r → ℝ) × (Fin (m + k) → ℝ))}
    let g (p : T') : T := ⟨(π p.1.1, forgetLast r m k p.1.2, fun i => p.1.2.2 (Fin.natAdd m i)),
      (mem_tangentSpace_cylinder hM p.1.1.2).1 p.2⟩
    have hg : Continuous g := by fun_prop
    have h1 : Continuous fun p : T' => φ' p.1.1 ⟨p.1.2, p.2⟩ :=
      continuous_snd.comp (h.continuous.comp hg)
    have h2 (z : M × (Fin (m + k) → ℝ)) : h.homeomorph.symm z =
        ⟨(z.1, ((φ z.1).symm z.2).1, ((φ z.1).symm z.2).2), ((φ z.1).symm z.2).1.2⟩ :=
      h.homeomorph.symm_apply_eq.2 (Prod.ext rfl (by simp))
    have h3 : Continuous fun z : (forgetLast r m k ⁻¹' M) × (Fin (m + k) → ℝ) =>
        (((φ' z.1).symm z.2 : tangentSpace _ _) : (Fin r → ℝ) × (Fin (m + k) → ℝ)) := by
      have hc : Continuous fun z : (forgetLast r m k ⁻¹' M) × (Fin (m + k) → ℝ) =>
          (h.homeomorph.symm (π z.1, z.2)).1.2 := by fun_prop
      refine (isEmbedding_toInf r (m + k)).continuous_iff.2
        ((continuous_toInf_appendLast hc.fst hc.snd).congr fun z => ?_)
      rw [h2]
      rfl
    refine ⟨r, forgetLast r m k ⁻¹' M, φ', isSubmanifold_cylinder hM k,
      isHomeomorph_iff_exists_inverse.2 ⟨(continuous_fst.comp continuous_subtype_val).prodMk h1,
        fun z => ⟨(z.1, (φ' z.1).symm z.2), ((φ' z.1).symm z.2).2⟩, fun p => by simp,
        fun z => by simp, (continuous_fst.prodMk h3).subtype_mk _⟩, Set.ext fun g => ⟨?_, ?_⟩⟩
    · rintro ⟨y, t, u, s, rfl⟩
      have key (y₁ : M) (hy : y₁ = y) : appendLast (((φ y₁).symm (φ y (u, s))).1 :
          (Fin r → ℝ) × (Fin m → ℝ)) ((φ y₁).symm (φ y (u, s))).2 = appendLast u s := by
        subst hy
        simp
      have hy : forgetLast r m k (appendLast y t) ∈ M := by
        rw [forgetLast_appendLast]
        exact y.2
      refine ⟨⟨appendLast y t, hy⟩, (φ' ⟨_, hy⟩).symm (φ y (u, s)), Prod.ext rfl (Prod.ext
        (congrArg (toInf r (m + k)) ?_) (LinearEquiv.apply_symm_apply _ _).symm)⟩
      exact (key ⟨_, hy⟩ (Subtype.ext (forgetLast_appendLast _ _))).symm
    · rintro ⟨y, u, rfl⟩
      refine ⟨π y, fun i => y.1.2 (Fin.natAdd m i), ⟨forgetLast r m k u,
        (mem_tangentSpace_cylinder hM y.2).1 u.2⟩, fun i => u.1.2 (Fin.natAdd m i), ?_⟩
      rw [appendLast_forgetLast, appendLast_forgetLast]
      rfl

/-- The inner product of `ℝ^1 × ℝ^m`. -/
def dot {m : ℕ} (p q : (Fin 1 → ℝ) × (Fin m → ℝ)) : ℝ := p.1 ⬝ᵥ q.1 + p.2 ⬝ᵥ q.2

theorem dot_add_smul {m : ℕ} (u v y : (Fin 1 → ℝ) × (Fin m → ℝ)) (c : ℝ) :
    dot (u + c • v) y = dot u y + c * dot v y := by
  simp only [dot, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, add_dotProduct,
    smul_dotProduct, smul_eq_mul]
  ring

theorem dot_comm {m : ℕ} (u v : (Fin 1 → ℝ) × (Fin m → ℝ)) : dot u v = dot v u := by
  simp only [dot, dotProduct_comm]

/-- The unit sphere of dimension `m`, in `ℝ^1 × ℝ^m`. -/
def unitSphere (m : ℕ) : Set ((Fin 1 → ℝ) × (Fin m → ℝ)) := {p | dot p p = 1}

theorem contDiff_dot (m : ℕ) :
    ContDiff ℝ ∞ (fun p _ => dot p p - 1 : (Fin 1 → ℝ) × (Fin m → ℝ) → Fin 1 → ℝ) := by
  unfold dot dotProduct
  fun_prop

theorem fderiv_dot {m : ℕ} (y u : (Fin 1 → ℝ) × (Fin m → ℝ)) :
    fderiv ℝ (fun p _ => dot p p - 1 : _ → Fin 1 → ℝ) y u = fun _ => 2 * dot u y := by
  have h (t : ℝ) : dot (y + t • u) (y + t • u) = dot y y + t * (2 * dot u y) + t ^ 2 * dot u u := by
    rw [dot_add_smul, dot_comm y, dot_comm u, dot_add_smul, dot_add_smul, dot_comm y u]
    ring
  rw [← (((contDiff_dot m).differentiable (by simp)) y).lineDeriv_eq_fderiv, lineDeriv]
  simp only [h]
  refine (hasDerivAt_pi.2 fun _ => ?_).deriv
  have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const (2 * dot u y)).const_add (dot y y)
  have h2 := ((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (dot u u)
  simpa using (h1.add h2).sub_const 1

theorem isLocalEquation_unitSphere {m : ℕ} {y : (Fin 1 → ℝ) × (Fin m → ℝ)}
    (hy : y ∈ unitSphere m) :
    IsLocalEquation (unitSphere m) y (fun p _ => dot p p - 1 : _ → Fin 1 → ℝ) := by
  refine ⟨contDiff_dot m, fun w => ⟨(w 0 / 2) • y, ?_⟩, univ, isOpen_univ, trivial, ?_⟩
  · funext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have h := dot_add_smul 0 y y (w 0 / 2)
    rw [zero_add, hy] at h
    rw [fderiv_dot, h]
    simp [dot, mul_div_cancel₀]
  · ext p
    simp [unitSphere, funext_iff, sub_eq_zero]

theorem mem_tangentSpace_unitSphere {m : ℕ} {y u : (Fin 1 → ℝ) × (Fin m → ℝ)}
    (hy : y ∈ unitSphere m) : u ∈ tangentSpace (unitSphere m) y ↔ dot u y = 0 := by
  rw [tangentSpace_eq_ker (isLocalEquation_unitSphere hy) hy]
  simp [fderiv_dot, funext_iff]

/-- The unit sphere `S^m` has an `(m + 1)`-framing, in which a tangent vector `u` at `y` and a
number `s` have the coordinates of the vector `u + s y`: so `S^m × ℝ` is a framed manifold. -/
theorem exists_framedManifold_sphere_cylinder (m : ℕ) :
    ∃ G : FramedManifold (m + 1), G.support = {z | ∃ y ∈ unitSphere m, ∃ t : Fin 1 → ℝ,
      z = toInf 1 (m + 1) (appendLast y t)} := by
  let L : ((Fin 1 → ℝ) × (Fin m → ℝ)) ≃L[ℝ] (Fin (m + 1) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [add_comm])
  have hd (v y : (Fin 1 → ℝ) × (Fin m → ℝ)) (hy : y ∈ unitSphere m) :
      dot (v + -dot v y • y) y = 0 := by
    rw [dot_add_smul, show dot y y = 1 from hy]
    ring
  let φ (y : unitSphere m) : (tangentSpace (unitSphere m) (y : (Fin 1 → ℝ) × (Fin m → ℝ)) ×
      (Fin 1 → ℝ)) ≃ₗ[ℝ] (Fin (m + 1) → ℝ) :=
    { toFun := fun p => L (p.1 + p.2 0 • y.1)
      map_add' := fun p q => by
        rw [← map_add]
        congr 1
        simp only [Prod.fst_add, Submodule.coe_add, Prod.snd_add, Pi.add_apply, add_smul]
        abel
      map_smul' := fun c p => by
        rw [RingHom.id_apply, ← map_smul]
        congr 1
        simp [smul_smul]
      invFun := fun w => (⟨L.symm w + -dot (L.symm w) y.1 • y.1,
        (mem_tangentSpace_unitSphere y.2).2 (hd _ _ y.2)⟩, fun _ => dot (L.symm w) y.1)
      left_inv := fun p => by
        have h : dot ((p.1 : (Fin 1 → ℝ) × (Fin m → ℝ)) + p.2 0 • y.1) y.1 = p.2 0 := by
          rw [dot_add_smul, (mem_tangentSpace_unitSphere y.2).1 p.1.2,
            show dot y.1 y.1 = 1 from y.2]
          ring
        refine Prod.ext (Subtype.ext ?_) (funext fun i => ?_)
        · simp [h]
        · obtain rfl : i = 0 := Subsingleton.elim _ _
          simp [h]
      right_inv := fun w => by simp }
  have hM : IsSubmanifold m (unitSphere m) := fun y hy =>
    ⟨1, _, by simp, isLocalEquation_unitSphere hy⟩
  have hc : Continuous fun z : unitSphere m × (Fin (m + 1) → ℝ) => dot (L.symm z.2) z.1.1 := by
    unfold dot dotProduct
    fun_prop
  have hc' : Continuous fun z : unitSphere m × (Fin (m + 1) → ℝ) =>
      L.symm z.2 + -dot (L.symm z.2) z.1.1 • z.1.1 := by fun_prop
  refine ⟨⟨_, (isFramingGraph_cylinder_iff hM φ).2 (isHomeomorph_iff_exists_inverse.2 ⟨?_,
    fun z => ⟨(z.1, ((φ z.1).symm z.2).1, ((φ z.1).symm z.2).2), ((φ z.1).symm z.2).1.2⟩,
    fun p => by simp, fun z => by simp, ?_⟩)⟩, Set.ext fun z => ⟨?_, ?_⟩⟩
  · exact (continuous_fst.comp continuous_subtype_val).prodMk (L.continuous.comp (by fun_prop))
  · exact (continuous_fst.prodMk (hc'.prodMk (continuous_pi fun _ => hc))).subtype_mk _
  · rintro ⟨u, v, y, t, w, s, h⟩
    exact ⟨y, y.2, t, congrArg Prod.fst h⟩
  · rintro ⟨y, hy, t, rfl⟩
    exact ⟨_, _, ⟨y, hy⟩, t, 0, 0, rfl⟩

/-! ### Non-examples -/

/-- A constant framing of `ℝ^n` gives a framed manifold exactly when it is invertible. -/
theorem isFramingGraph_lin_iff (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :
    IsFramingGraph (FrGraph.lin A) ↔ Function.Bijective A := by
  constructor
  · intro h
    have hi : Function.Injective (A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) := fun v w hvw => by
      have hv : (((0, 0) : Inf n), ((0, v) : Inf n), A v) ∈ FrGraph.lin A := ⟨rfl, rfl, rfl⟩
      have hw : (((0, 0) : Inf n), ((0, w) : Inf n), A v) ∈ FrGraph.lin A := ⟨rfl, rfl, hvw⟩
      exact congrArg Prod.snd (FramedManifold.eq_of_mem ⟨_, h⟩ hv hw)
    exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩
  · intro h
    let e := (LinearEquiv.ofBijective (A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) h)
      |>.toContinuousLinearEquiv
    exact isFramingGraph_lin e.toUnit

/-- A single triple is not a framing graph in positive dimension: every vector of `ℝ^n` has to
occur at the point. -/
theorem not_isFramingGraph_singleton :
    ¬ IsFramingGraph ({(0, 0, 0)} : FrGraph 1) := fun h => by
  obtain ⟨u, hu⟩ := FramedManifold.exists_mem ⟨_, h⟩ (y := 0) ⟨0, 0, rfl⟩ 1
  have h1 : (1 : Fin 1 → ℝ) = 0 := congrArg (fun g => g.2.2) (mem_singleton_iff.1 hu)
  exact one_ne_zero (congrFun h1 0)

/-- The closed half-line with the standard framing is not a framed manifold: it has a boundary
point. -/
theorem not_isFramingGraph_ray :
    ¬ IsFramingGraph {g : Inf 1 × Inf 1 × (Fin 1 → ℝ) |
      g.1.1 = 0 ∧ g.2.1.1 = 0 ∧ g.2.2 = g.2.1.2 ∧ 0 ≤ g.1.2 0} := fun h => by
  obtain ⟨r, S, hS, hsupp⟩ := FramedManifold.exists_support_eq_image ⟨_, h⟩
  have hmem : ∀ p, p ∈ S → p.1 = 0 ∧ 0 ≤ p.2 0 := fun p hp => by
    obtain ⟨u, v, h1, -, -, h2⟩ :
        toInf r 1 p ∈ (FramedManifold.mk _ h).support := hsupp ▸ mem_image_of_mem _ hp
    refine ⟨funext fun i => ?_, h2⟩
    simpa [toInf, extendZero] using congrFun h1 i
  have h0 : (0 : (Fin r → ℝ) × (Fin 1 → ℝ)) ∈ S := by
    have : (0 : Inf 1) ∈ (FramedManifold.mk _ h).support :=
      ⟨0, 0, rfl, rfl, rfl, le_rfl⟩
    rw [hsupp, ← toInf_map_zero r 1] at this
    exact (toInf_injective r 1).mem_set_image.1 this
  have hd : Module.finrank ℝ (tangentSpace S (0 : (Fin r → ℝ) × (Fin 1 → ℝ))) = 1 :=
    finrank_tangentSpace hS h0
  obtain ⟨c, F, -, hF⟩ := hS _ h0
  have hbot : tangentSpace S (0 : (Fin r → ℝ) × (Fin 1 → ℝ)) = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rw [tangentSpace_eq_ker hF h0, LinearMap.mem_ker] at hv
    obtain ⟨γ, hγ, hγ0, hγS⟩ := hF.exists_curve h0 hv
    have h1 : ∀ i, v.1 i = 0 := fun i => by
      have hd1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) i).comp
        (ContinuousLinearMap.fst ℝ _ (Fin 1 → ℝ))).hasFDerivAt.comp_hasDerivAt 0 hγ
      refine IsLocalMin.hasDerivAt_eq_zero (Filter.Eventually.mono hγS fun t ht => ?_) hd1
      simp [hγ0, (hmem _ ht).1]
    have h2 : v.2 0 = 0 := by
      have hd2 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp
        (ContinuousLinearMap.snd ℝ (Fin r → ℝ) _)).hasFDerivAt.comp_hasDerivAt 0 hγ
      refine IsLocalMin.hasDerivAt_eq_zero (Filter.Eventually.mono hγS fun t ht => ?_) hd2
      simpa [hγ0] using (hmem _ ht).2
    exact Prod.ext (funext h1) (funext fun i => by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact h2)
  rw [hbot, finrank_bot] at hd
  exact zero_ne_one hd

/-- The line in the plane with a normal vector in place of its tangent vector is not a framed
manifold. -/
theorem not_isFramingGraph_normal :
    ¬ IsFramingGraph {g : Inf 1 × Inf 1 × (Fin 1 → ℝ) | ∃ x t : Fin 1 → ℝ,
      g = (toInf 1 1 (0, x), toInf 1 1 (t, 0), t)} := fun h => by
  let S : Set ((Fin 1 → ℝ) × (Fin 1 → ℝ)) := {p | p.1 = 0}
  have hF (p) : IsLocalEquation S p Prod.fst := ⟨contDiff_fst, by
    rw [fderiv_fst]
    exact Prod.fst_surjective, univ, isOpen_univ, trivial, (inter_univ _).trans (inter_univ _).symm⟩
  have hs : (FramedManifold.mk _ h).support = toInf 1 1 '' S := by
    ext z
    constructor
    · rintro ⟨_, _, x, _, h⟩
      exact ⟨(0, x), rfl, (congrArg Prod.fst h).symm⟩
    · rintro ⟨⟨_, x⟩, rfl, rfl⟩
      exact ⟨_, _, x, 0, rfl⟩
  have hu := (exists_mem_graph_iff_mem_tangentSpace _ (fun p _ => ⟨1, _, by simp, hF p⟩) hs
    (y := 0) (u := (1, 0)) rfl).1 ⟨1, 0, 1, rfl⟩
  rw [tangentSpace_eq_ker (hF 0) rfl, LinearMap.mem_ker, fderiv_fst] at hu
  exact one_ne_zero hu

/-- The line with the framing that changes its sign at `0` is not a framed manifold: the framing
is not continuous. -/
theorem not_isFramingGraph_signFlip :
    ¬ IsFramingGraph {g : Inf 1 × Inf 1 × (Fin 1 → ℝ) |
      g.1.1 = 0 ∧ g.2.1.1 = 0 ∧
        g.2.2 = (if 0 ≤ g.1.2 0 then (1 : ℝ) else -1) • g.2.1.2} := fun h => by
  have hc := continuous_coord ⟨_, h⟩ (X := ℝ) (y := fun t => (0, fun _ => t))
    (u := fun _ => (0, 1)) (v := fun t => (if 0 ≤ t then (1 : ℝ) else -1) • 1)
    (by fun_prop) continuous_const fun t => ⟨rfl, rfl, rfl⟩
  have hc' : Continuous fun t : ℝ => if 0 ≤ t then (1 : ℝ) else -1 := by
    exact ((continuous_apply (0 : Fin 1)).comp hc).congr fun t => by
      by_cases ht : 0 ≤ t <;> simp [ht]
  obtain ⟨t, ht⟩ := intermediate_value_univ (-1) 1 hc'
    (show (0 : ℝ) ∈ Icc _ _ by norm_num)
  simp only at ht
  split_ifs at ht <;> norm_num at ht

/-- No framed manifold is the closed half-line: framed manifolds have no boundary. -/
theorem framedManifold_graph_ne_ray :
    ∀ M : FramedManifold 1, M.graph ≠ {g : Inf 1 × Inf 1 × (Fin 1 → ℝ) |
      g.1.1 = 0 ∧ g.2.1.1 = 0 ∧ g.2.2 = g.2.1.2 ∧ 0 ≤ g.1.2 0} :=
  fun M h => not_isFramingGraph_ray (h ▸ M.isFramingGraph)

/-- No framed manifold is the line whose framing changes its sign at `0`: framings are
continuous. -/
theorem framedManifold_graph_ne_signFlip :
    ∀ M : FramedManifold 1, M.graph ≠ {g : Inf 1 × Inf 1 × (Fin 1 → ℝ) |
      g.1.1 = 0 ∧ g.2.1.1 = 0 ∧
        g.2.2 = (if 0 ≤ g.1.2 0 then (1 : ℝ) else -1) • g.2.1.2} :=
  fun M h => not_isFramingGraph_signFlip (h ▸ M.isFramingGraph)

/-- No framed manifold has a single triple for its graph: the graph holds every tangent vector. -/
theorem framedManifold_graph_ne_singleton :
    ∀ M : FramedManifold 1, M.graph ≠ ({(0, 0, 0)} : FrGraph 1) :=
  fun M h => not_isFramingGraph_singleton (h ▸ M.isFramingGraph)

end FactorizationHomology
