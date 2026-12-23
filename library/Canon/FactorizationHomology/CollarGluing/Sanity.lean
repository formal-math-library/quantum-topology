/-
Tests for collar-gluings: the product example, non-examples, and first properties.
-/
import Canon.FactorizationHomology.CollarGluing
import Canon.FactorizationHomology.Manifold.Sanity
import Canon.Lemmas.FactorizationHomology.CollarSlide
import Canon.Lemmas.Topology.BundleOverLine
import Canon.Lemmas.Topology.DoubledPoint
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Geometry.Manifold.HasGroupoid
import Mathlib.Topology.Algebra.Module.Equiv
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Tests for collar-gluings

Topological manifolds, the helper `IsCollarGluing.IsManifold`:

* Euclidean space, the empty space, the circle, every finitary manifold, and the product of a
  manifold with the real line are manifolds (`IsCollarGluing.isManifold_euclidean`,
  `IsFinitaryManifold.isManifold`, `IsCollarGluing.IsManifold.prod_real`);
* the manifolds of dimension `0` are the countable discrete spaces
  (`IsCollarGluing.isManifold_zero_iff`);
* a point is not a manifold of dimension `1`, the line is not one of dimension `0`, an
  uncountable discrete space is not one of dimension `0`, and the line with a doubled point is
  not one of dimension `1`.

Collar-gluings:

* the product `M₀ × ℝ` of a manifold with the real line, cut along the real coordinate, is a
  collar-gluing (`isCollarGluing_clampSnd`), in particular Euclidean space
  (`isCollarGluing_euclidean`) and the real line (`isCollarGluing_line`);
* the circle, cut by its height function into two open arcs that overlap in two open arcs
  (`isCollarGluing_circleHeight`);
* a function on a manifold with the two values `-1` and `1` only, in particular a disjoint
  union of two manifolds cut into its summands, is a collar-gluing with empty collar
  (`isCollarGluing_of_forall_eq_or`, `isCollarGluing_sumElim`);
* the fibre of the bundle may be any manifold of dimension `n - 1`, not only the level set over
  `0` (`isCollarGluing_of_trivialization`);
* the constant map `0`, the identity of the line, the plane regarded as a `1`-manifold, the
  product of an uncountable discrete space with the line, and the line with a doubled point
  are not;
* in a collar-gluing all level sets over the open interval are homeomorphic, the two pieces
  form an open cover meeting in the collar, the reversed map is again a collar-gluing, and a
  discrete space has empty collar;
* for a finitary manifold the condition is the one on the function alone
  (`isCollarGluing_iff_of_isFinitaryManifold`);
* the collar of a collar-gluing is the product `M₀ × ℝ` of the level set `M₀` over `0` with
  the line (`IsCollarGluing.exists_homeomorph_prod_Ioo`,
  `IsCollarGluing.nonempty_homeomorph_prod_real`): a locally trivial map to an open interval
  is a trivial bundle.  Hence the collar is a finitary manifold exactly when `M₀ × ℝ` is one
  (`IsCollarGluing.isFinitaryManifold_prod_real_iff`);
* the pieces do not depend on where the collar is cut: the piece below a height `a` is
  homeomorphic to the piece below the height `1`, the part of the collar over an open
  subinterval is homeomorphic to the collar, and the inclusions between two pieces of the same
  kind are bijections on connected components
  (`IsCollarGluing.nonempty_homeomorph_preimage_Ico`,
  `IsCollarGluing.nonempty_homeomorph_preimage_Ioo`,
  `IsCollarGluing.bijective_connectedComponentsMap_Ico`, `..._Ioc`, `..._Ioo`).
-/

namespace FactorizationHomology

section Manifolds

variable {d n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Example: Euclidean space `ℝ^d` is a topological manifold of dimension `d`. -/
theorem IsCollarGluing.isManifold_euclidean (d : ℕ) :
    IsCollarGluing.IsManifold d (EuclideanSpace ℝ (Fin d)) :=
  ⟨inferInstance, inferInstance, ⟨chartedSpaceSelf _⟩⟩

/-- The empty space is a topological manifold of every dimension. -/
theorem IsCollarGluing.isManifold_of_isEmpty (d : ℕ) (X : Type*) [TopologicalSpace X]
    [IsEmpty X] : IsCollarGluing.IsManifold d X :=
  ⟨inferInstance, inferInstance, ⟨ChartedSpace.empty _ _⟩⟩

/-- A space homeomorphic to a topological manifold of dimension `d` is one. -/
theorem IsCollarGluing.IsManifold.of_homeomorph (h : IsCollarGluing.IsManifold d X)
    (e : X ≃ₜ Y) : IsCollarGluing.IsManifold d Y := by
  obtain ⟨h1, h2, ⟨c⟩⟩ := h
  exact ⟨e.t2Space, e.symm.secondCountableTopology, ⟨e.chartedSpace⟩⟩

/-- A subspace of a topological manifold that has an atlas of charts in `ℝ^d` is a topological
manifold of dimension `d`: it is Hausdorff and second countable as a subspace. -/
theorem IsCollarGluing.IsManifold.subtype {s : Set X} (h : IsCollarGluing.IsManifold n X)
    (c : Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin d)) s)) :
    IsCollarGluing.IsManifold d s := by
  obtain ⟨h1, h2, -⟩ := h
  exact ⟨inferInstance, inferInstance, c⟩

/-- A space in which every point has an open neighbourhood homeomorphic to `H` has an atlas of
charts with values in `H`. -/
theorem nonempty_chartedSpace_of_forall_exists_homeomorph {H : Type*} [TopologicalSpace H]
    (h : ∀ x : X, ∃ U : TopologicalSpace.Opens X, x ∈ U ∧ Nonempty (U ≃ₜ H)) :
    Nonempty (ChartedSpace H X) := by
  choose U hxU hφ using h
  let e : X → OpenPartialHomeomorph X H := fun x =>
    ((U x).openPartialHomeomorphSubtypeCoe ⟨⟨x, hxU x⟩⟩).symm.trans
      (hφ x).some.toOpenPartialHomeomorph
  exact ⟨{
    atlas := Set.range e
    chartAt := e
    mem_chart_source := fun x => by simp [e, hxU x]
    chart_mem_atlas := fun x => Set.mem_range_self x }⟩

/-- A finitary manifold of dimension `n`, the kind of manifold on which factorization homology
is defined, is a topological manifold of dimension `n`. -/
theorem IsFinitaryManifold.isManifold (h : IsFinitaryManifold n X) :
    IsCollarGluing.IsManifold n X :=
  ⟨h.t2Space, h.secondCountableTopology,
    nonempty_chartedSpace_of_forall_exists_homeomorph h.exists_chart⟩

/-- Example: the circle `ℝ/ℤ` is a topological manifold of dimension `1`. -/
theorem IsCollarGluing.isManifold_addCircle :
    IsCollarGluing.IsManifold 1 (AddCircle (1 : ℝ)) :=
  isFinitaryManifold_addCircle.isManifold

/-- The topological manifolds of dimension `0` are the countable discrete spaces. -/
theorem IsCollarGluing.isManifold_zero_iff :
    IsCollarGluing.IsManifold 0 X ↔ DiscreteTopology X ∧ Countable X := by
  constructor
  · rintro ⟨-, h2, ⟨c⟩⟩
    have hd : DiscreteTopology X := ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin 0)) X
    exact ⟨hd, countable_of_Lindelof_of_discrete⟩
  · rintro ⟨hd, hc⟩
    exact ⟨inferInstance, inferInstance, ⟨ChartedSpace.ofDiscreteTopology⟩⟩

/-- The homeomorphism `ℝ^d × ℝ ≃ ℝ^(d + 1)` that puts the real coordinate first. -/
noncomputable def euclideanProdReal (d : ℕ) :
    EuclideanSpace ℝ (Fin d) × ℝ ≃ₜ EuclideanSpace ℝ (Fin (d + 1)) :=
  ((((EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.prodCongr (Homeomorph.refl ℝ)).trans
    (Homeomorph.prodComm _ _)).trans
      (Fin.consEquivL ℝ (fun _ : Fin (d + 1) => ℝ)).toHomeomorph).trans
        (EuclideanSpace.equiv (Fin (d + 1)) ℝ).toHomeomorph.symm

/-- The product of a topological manifold of dimension `d` with the real line is a topological
manifold of dimension `d + 1`. -/
theorem IsCollarGluing.IsManifold.prod_real (h : IsCollarGluing.IsManifold d X) :
    IsCollarGluing.IsManifold (d + 1) (X × ℝ) := by
  obtain ⟨h1, h2, ⟨c⟩⟩ := h
  refine ⟨inferInstance, inferInstance, ⟨?_⟩⟩
  letI : ChartedSpace (EuclideanSpace ℝ (Fin (d + 1)))
      (ModelProd (EuclideanSpace ℝ (Fin d)) ℝ) := (euclideanProdReal d).symm.chartedSpace
  exact ChartedSpace.comp (EuclideanSpace ℝ (Fin (d + 1)))
    (ModelProd (EuclideanSpace ℝ (Fin d)) ℝ) (X × ℝ)

/-- The disjoint union of two topological manifolds of dimension `d` is one. -/
theorem IsCollarGluing.IsManifold.sum (hX : IsCollarGluing.IsManifold d X)
    (hY : IsCollarGluing.IsManifold d Y) : IsCollarGluing.IsManifold d (X ⊕ Y) := by
  obtain ⟨h1, h2, ⟨c⟩⟩ := hX
  obtain ⟨h1', h2', ⟨c'⟩⟩ := hY
  exact ⟨inferInstance, inferInstance, ⟨inferInstance⟩⟩

/-- An open subset of a topological manifold of dimension `d` is one. -/
theorem IsCollarGluing.IsManifold.of_isOpen {s : Set X} (h : IsCollarGluing.IsManifold d X)
    (hs : IsOpen s) : IsCollarGluing.IsManifold d s := by
  obtain ⟨h1, h2, ⟨c⟩⟩ := h
  exact ⟨inferInstance, inferInstance,
    ⟨inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin d)) (⟨s, hs⟩ : TopologicalSpace.Opens X))⟩⟩

/-- In a space with an atlas of charts in `ℝ^(d + 1)` no point is open: the dimension of a
non-empty manifold is determined in the lowest case. -/
theorem not_isOpen_singleton_of_chartedSpace_succ
    (c : ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) X) (x : X) : ¬ IsOpen ({x} : Set X) := by
  intro hx
  have h1 : IsOpen ((c.chartAt x) '' {x}) :=
    (c.chartAt x).isOpen_image_of_subset_source hx
      (Set.singleton_subset_iff.2 (c.mem_chart_source x))
  rw [Set.image_singleton] at h1
  have : Nontrivial (EuclideanSpace ℝ (Fin (d + 1))) :=
    ⟨⟨0, EuclideanSpace.single 0 1, fun h => by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) => v 0) h
      simp at this⟩⟩
  exact not_isOpen_singleton _ h1

/-- Non-example: a point is not a topological manifold of dimension `1`. -/
theorem IsCollarGluing.not_isManifold_one_punit : ¬ IsCollarGluing.IsManifold 1 PUnit := by
  rintro ⟨-, -, ⟨c⟩⟩
  exact not_isOpen_singleton_of_chartedSpace_succ c PUnit.unit (isOpen_discrete _)

/-- Non-example: the real line is not a topological manifold of dimension `0`. -/
theorem IsCollarGluing.not_isManifold_zero_real : ¬ IsCollarGluing.IsManifold 0 ℝ := by
  intro h
  have := (IsCollarGluing.isManifold_zero_iff.1 h).1
  exact not_isOpen_singleton (0 : ℝ) (isOpen_discrete _)

/-- Non-example: an uncountable discrete space is locally Euclidean of dimension `0` and
Hausdorff, but it has no countable basis, so it is not a topological manifold. -/
theorem IsCollarGluing.not_isManifold_zero_of_uncountable [Uncountable X] :
    ¬ IsCollarGluing.IsManifold 0 X := by
  intro h
  exact not_countable (IsCollarGluing.isManifold_zero_iff.1 h).2

/-- Non-example: the real line with the origin doubled is locally Euclidean of dimension `1`,
but it is not Hausdorff, so it is not a topological manifold. -/
theorem IsCollarGluing.not_isManifold_one_doubledPoint :
    ¬ IsCollarGluing.IsManifold 1 (DoubledPoint ℝ (0 : ℝ)) := by
  intro h
  exact DoubledPoint.not_t2Space (not_isOpen_singleton (0 : ℝ)) h.1

end Manifolds

/-- A homeomorphism onto a product that commutes with the projections is a trivialisation
over the whole base. -/
def trivializationOfHomeomorph {B F Z : Type*} [TopologicalSpace B] [TopologicalSpace F]
    [TopologicalSpace Z] (proj : Z → B) (τ : Z ≃ₜ B × F) (hτ : ∀ z, (τ z).1 = proj z) :
    Bundle.Trivialization F proj where
  toOpenPartialHomeomorph := τ.toOpenPartialHomeomorph
  baseSet := Set.univ
  open_baseSet := isOpen_univ
  source_eq := rfl
  target_eq := by simp
  proj_toFun z _ := hτ z

/-- A map from a manifold of dimension `n` into `[-1, 1]` whose restriction over `(-1, 1)` is
globally a product with the level set over `0`, that level set being locally Euclidean of
dimension `n - 1`, is a collar-gluing. -/
theorem isCollarGluing_of_homeomorph {n : ℕ} {M : Type*} [TopologicalSpace M] (f : C(M, ℝ))
    (hM : IsCollarGluing.IsManifold n M) (h1 : ∀ x, f x ∈ Set.Icc (-1 : ℝ) 1)
    (h2 : Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin (n - 1))) (f ⁻¹' {(0 : ℝ)})))
    (τ : (f ⁻¹' Set.Ioo (-1 : ℝ) 1) ≃ₜ Set.Ioo (-1 : ℝ) 1 × (f ⁻¹' {(0 : ℝ)}))
    (hτ : ∀ x, ((τ x).1 : ℝ) = f x) : IsCollarGluing n f :=
  ⟨hM, h1, hM.subtype h2, fun _ =>
    ⟨trivializationOfHomeomorph _ τ fun z => Subtype.ext (hτ z), Set.mem_univ _⟩⟩

/-- The fibre of the bundle may be any manifold: a map `f` from a manifold of dimension `n` into
`[-1, 1]` whose restriction over `(-1, 1)` is locally trivial with fibre a manifold `F` of
dimension `n - 1` is a collar-gluing, because the level set over `0` is homeomorphic to `F`.
So taking the level set over `0` as the fibre is no restriction. -/
theorem isCollarGluing_of_trivialization {n : ℕ} {M F : Type*} [TopologicalSpace M]
    [TopologicalSpace F] (f : C(M, ℝ)) (hM : IsCollarGluing.IsManifold n M)
    (h1 : ∀ x, f x ∈ Set.Icc (-1 : ℝ) 1) (hF : IsCollarGluing.IsManifold (n - 1) F)
    (h3 : ∀ t : Set.Ioo (-1 : ℝ) 1,
      ∃ e : Bundle.Trivialization F ((Set.Ioo (-1 : ℝ) 1).restrictPreimage f), t ∈ e.baseSet) :
    IsCollarGluing n f := by
  obtain ⟨e₀, he₀⟩ := h3 ⟨0, by constructor <;> norm_num⟩
  have φ : F ≃ₜ (f ⁻¹' {(0 : ℝ)}) :=
    ((e₀.preimageSingletonHomeomorph he₀).symm).trans
      { toFun := fun y => ⟨y.1.1, congrArg Subtype.val y.2⟩
        invFun := fun x => ⟨⟨x.1, by rw [Set.mem_preimage, x.2]; constructor <;> norm_num⟩,
          Subtype.ext x.2⟩
        left_inv := fun y => rfl
        right_inv := fun x => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
  refine ⟨hM, h1, hF.of_homeomorph φ, fun t => ?_⟩
  obtain ⟨e, he⟩ := h3 t
  exact ⟨e.transFiberHomeomorph φ, he⟩

/-- The clamp `t ↦ max (-1) (min t 1)` of the second coordinate of a product `M₀ × ℝ`. -/
def clampSnd (M₀ : Type*) [TopologicalSpace M₀] : C(M₀ × ℝ, ℝ) :=
  ⟨fun p => max (-1) (min p.2 1), by fun_prop⟩

theorem clamp_mem_Icc (t : ℝ) : max (-1 : ℝ) (min t 1) ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

theorem clamp_mem_Ioo_iff (t : ℝ) :
    max (-1 : ℝ) (min t 1) ∈ Set.Ioo (-1 : ℝ) 1 ↔ t ∈ Set.Ioo (-1 : ℝ) 1 := by
  simp only [Set.mem_Ioo, lt_max_iff, lt_self_iff_false, lt_min_iff, false_or, max_lt_iff,
    min_lt_iff]
  constructor
  · rintro ⟨⟨h1, -⟩, -, h2 | h2⟩
    · exact ⟨h1, h2⟩
    · exact h2.elim
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, by norm_num⟩, by norm_num, Or.inl h2⟩

theorem clamp_eq_self {t : ℝ} (h : t ∈ Set.Ioo (-1 : ℝ) 1) :
    max (-1 : ℝ) (min t 1) = t := by
  rw [min_eq_left h.2.le, max_eq_right h.1.le]

theorem clamp_eq_zero_iff (t : ℝ) : max (-1 : ℝ) (min t 1) = 0 ↔ t = 0 := by
  constructor
  · intro h
    have h' : max (-1 : ℝ) (min t 1) ∈ Set.Ioo (-1 : ℝ) 1 := by
      rw [h]; constructor <;> norm_num
    rw [clamp_mem_Ioo_iff] at h'
    rwa [clamp_eq_self h'] at h
  · rintro rfl
    norm_num

/-- The level set over `0` of the clamped second coordinate is a copy of `M₀`. -/
def fibreHomeo (M₀ : Type*) [TopologicalSpace M₀] :
    (clampSnd M₀ ⁻¹' {(0 : ℝ)}) ≃ₜ M₀ where
  toFun p := p.1.1
  invFun x := ⟨(x, 0), by simp [clampSnd]⟩
  left_inv := by
    rintro ⟨⟨x, t⟩, ht⟩
    have : t = 0 := (clamp_eq_zero_iff t).1 ht
    subst this
    rfl
  right_inv x := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Example: the product collar-gluing `M₀ × ℝ = M₀ × (-∞, 1) ∪ M₀ × (-1, ∞)` of a manifold
`M₀` of dimension `n` with the real line, a manifold of dimension `n + 1`. -/
theorem isCollarGluing_clampSnd (n : ℕ) (M₀ : Type*) [TopologicalSpace M₀]
    (hM₀ : IsCollarGluing.IsManifold n M₀) :
    IsCollarGluing (n + 1) (clampSnd M₀) := by
  have hP := hM₀.prod_real
  obtain ⟨-, -, ⟨c⟩⟩ := hM₀
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (n + 1 - 1))) M₀ := c
  refine isCollarGluing_of_homeomorph _ hP (fun p => clamp_mem_Icc p.2)
    ⟨(fibreHomeo M₀).symm.chartedSpace⟩
    { toFun := fun p =>
        (⟨p.1.2, (clamp_mem_Ioo_iff _).1 p.2⟩, ⟨(p.1.1, 0), by simp [clampSnd]⟩)
      invFun := fun q => ⟨(q.2.1.1, q.1.1), (clamp_mem_Ioo_iff _).2 q.1.2⟩
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop } ?_
  · rintro ⟨⟨x, t⟩, ht⟩
    rfl
  · rintro ⟨s, ⟨⟨x, t⟩, ht⟩⟩
    have : t = 0 := (clamp_eq_zero_iff t).1 ht
    subst this
    rfl
  · rintro ⟨⟨x, t⟩, ht⟩
    exact (clamp_eq_self ((clamp_mem_Ioo_iff _).1 ht)).symm

/-- Example: Euclidean space `ℝⁿ × ℝ` of dimension `n + 1`, cut along the last coordinate. -/
theorem isCollarGluing_euclidean (n : ℕ) :
    IsCollarGluing (n + 1) (clampSnd (EuclideanSpace ℝ (Fin n))) :=
  isCollarGluing_clampSnd n (EuclideanSpace ℝ (Fin n)) (IsCollarGluing.isManifold_euclidean n)

/-- Example: the real line, as a point times `ℝ`, glued from the rays `(-∞, 1)` and
`(-1, ∞)` along an interval; it is a collar-gluing of a `1`-manifold. -/
theorem isCollarGluing_line : IsCollarGluing 1 (clampSnd (EuclideanSpace ℝ (Fin 0))) :=
  isCollarGluing_euclidean 0

/-- Example (the circle as the union of two hemispheres): the height function on the circle
`ℝ/ℤ` is a collar-gluing of the circle, a manifold of dimension `1`.  The two pieces are the
complements of the top point and of the bottom point, two open arcs; the level set over `0`
consists of two points. -/
theorem isCollarGluing_circleHeight :
    IsCollarGluing 1 circleHeight ∧
      circleHeight ⁻¹' Set.Ico (-1 : ℝ) 1 = {((1 / 2 : ℝ) : AddCircle (1 : ℝ))}ᶜ ∧
      circleHeight ⁻¹' Set.Ioc (-1 : ℝ) 1 = {(0 : AddCircle (1 : ℝ))}ᶜ ∧
      circleHeight ⁻¹' {(0 : ℝ)} =
        {((1 / 4 : ℝ) : AddCircle (1 : ℝ)), ((-1 / 4 : ℝ) : AddCircle (1 : ℝ))} :=
  ⟨isCollarGluing_of_homeomorph circleHeight IsCollarGluing.isManifold_addCircle
      circleHeight_mem_Icc nonempty_chartedSpace_circleHeight_zero circleHeightHomeomorph
      circleHeightHomeomorph_fst,
    circleHeight_preimage_Ico, circleHeight_preimage_Ioc, circleHeight_preimage_zero⟩

/-- Example with empty collar: a continuous function on a manifold of dimension `n` with the
two values `-1` and `1` only is a collar-gluing.  The two pieces `f ⁻¹' {-1}` and `f ⁻¹' {1}`
are disjoint and open, and the manifold is their disjoint union. -/
theorem isCollarGluing_of_forall_eq_or {M : Type*} [TopologicalSpace M] (n : ℕ) (f : C(M, ℝ))
    (hM : IsCollarGluing.IsManifold n M) (h : ∀ x, f x = -1 ∨ f x = 1) :
    IsCollarGluing n f := by
  have h0 : IsEmpty (f ⁻¹' {(0 : ℝ)}) := ⟨fun x => by
    have hx : f x.1 = 0 := x.2
    rcases h x.1 with h' | h' <;> rw [h'] at hx <;> norm_num at hx⟩
  have h1 : IsEmpty (f ⁻¹' Set.Ioo (-1 : ℝ) 1) := ⟨fun x => by
    have hx : -1 < f x.1 ∧ f x.1 < 1 := x.2
    rcases h x.1 with h' | h' <;> rw [h'] at hx <;> norm_num at hx⟩
  exact isCollarGluing_of_homeomorph f hM
    (fun x => by rcases h x with h' | h' <;> rw [h'] <;> constructor <;> norm_num)
    ⟨ChartedSpace.empty _ _⟩ Homeomorph.empty fun x => h1.elim x

/-- Example: the disjoint union of two manifolds of dimension `n`, cut into its two summands.
The function with value `-1` on the first summand and `1` on the second is a
collar-gluing. -/
theorem isCollarGluing_sumElim (n : ℕ) (M N : Type*) [TopologicalSpace M] [TopologicalSpace N]
    (hM : IsCollarGluing.IsManifold n M) (hN : IsCollarGluing.IsManifold n N) :
    IsCollarGluing n (⟨Sum.elim (fun _ : M => (-1 : ℝ)) fun _ : N => 1,
      continuous_sumElim.2 ⟨continuous_const, continuous_const⟩⟩ : C(M ⊕ N, ℝ)) :=
  isCollarGluing_of_forall_eq_or n _ (hM.sum hN) fun x => by
    rcases x with x | x
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- The two pieces of the product collar-gluing are `M₀ × (-∞, 1)` and `M₀ × (-1, ∞)`. -/
theorem clampSnd_preimage_Ico (M₀ : Type*) [TopologicalSpace M₀] :
    clampSnd M₀ ⁻¹' Set.Ico (-1 : ℝ) 1 = Set.univ ×ˢ Set.Iio (1 : ℝ) := by
  ext ⟨x, t⟩
  simp only [clampSnd, ContinuousMap.coe_mk, Set.mem_preimage, Set.mem_Ico, le_max_iff, le_refl,
    true_or, max_lt_iff, min_lt_iff, lt_self_iff_false, or_false, true_and, Set.mem_prod,
    Set.mem_univ, Set.mem_Iio]
  exact ⟨fun h => h.2, fun h => ⟨by norm_num, h⟩⟩

theorem clampSnd_preimage_Ioc (M₀ : Type*) [TopologicalSpace M₀] :
    clampSnd M₀ ⁻¹' Set.Ioc (-1 : ℝ) 1 = Set.univ ×ˢ Set.Ioi (-1 : ℝ) := by
  ext ⟨x, t⟩
  simp only [clampSnd, ContinuousMap.coe_mk, Set.mem_preimage, Set.mem_Ioc, lt_max_iff,
    lt_self_iff_false, lt_min_iff, false_or, max_le_iff, min_le_iff, le_refl, or_true, and_true,
    Set.mem_prod, Set.mem_univ, Set.mem_Ioi, true_and]
  exact ⟨fun h => h.1.1, fun h => ⟨⟨h, by norm_num⟩, by norm_num⟩⟩

/-- Non-example: a constant map on a non-empty space is no collar-gluing, since over
`(-1, 1)` it does not project onto the interval. -/
theorem not_isCollarGluing_zero (n : ℕ) (M : Type*) [TopologicalSpace M] [Nonempty M] :
    ¬ IsCollarGluing n (0 : C(M, ℝ)) := by
  rintro ⟨-, -, -, h⟩
  obtain ⟨x₀⟩ := ‹Nonempty M›
  have h0 : x₀ ∈ (0 : C(M, ℝ)) ⁻¹' {(0 : ℝ)} := by simp
  obtain ⟨e, he⟩ := h ⟨1 / 2, by constructor <;> norm_num⟩
  have hmem : ((⟨1 / 2, by constructor <;> norm_num⟩ : Set.Ioo (-1 : ℝ) 1),
      (⟨x₀, h0⟩ : (0 : C(M, ℝ)) ⁻¹' {(0 : ℝ)})) ∈ e.target := by
    rw [e.target_eq]
    exact ⟨he, Set.mem_univ _⟩
  have h1 := e.proj_symm_apply hmem
  have h2 := congrArg Subtype.val h1
  simp at h2

/-- Non-example: the identity of the real line leaves `[-1, 1]`. -/
theorem not_isCollarGluing_id (n : ℕ) : ¬ IsCollarGluing n (ContinuousMap.id ℝ) := by
  rintro ⟨-, h, -⟩
  have := (h 2).2
  norm_num at this

/-- Non-example: the identity of the real line is not a collar-gluing of the line as a
`1`-manifold, although it is a bundle with one-point fibres over `(-1, 1)`. -/
theorem not_isCollarGluing_one_id : ¬ IsCollarGluing 1 (ContinuousMap.id ℝ) :=
  not_isCollarGluing_id 1

/-- Non-example: the dimension of the level set is one less than that of the total space:
the plane cut along a line is not a collar-gluing of a `1`-manifold. -/
theorem not_isCollarGluing_one_clampSnd_real : ¬ IsCollarGluing 1 (clampSnd ℝ) := by
  rintro ⟨-, -, ⟨-, -, ⟨c⟩⟩, -⟩
  have hs : Subsingleton (EuclideanSpace ℝ (Fin (1 - 1))) :=
    ⟨fun a b => by ext i; exact i.elim0⟩
  have hd : DiscreteTopology (clampSnd ℝ ⁻¹' {(0 : ℝ)}) :=
    ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin (1 - 1))) _
  have hd' : DiscreteTopology ℝ :=
    (fibreHomeo ℝ).symm.isEmbedding.discreteTopology
  have : IsOpen ({0} : Set ℝ) := isOpen_discrete _
  exact not_isOpen_singleton (0 : ℝ) this

/-- Non-example: the product of an uncountable discrete space with the real line, cut along the
real coordinate.  The level set is locally Euclidean of dimension `0` and the map is a product
over the open interval, but the total space has no countable basis: it is not a manifold, and
the map is not a collar-gluing. -/
theorem not_isCollarGluing_one_clampSnd_of_uncountable (X : Type*) [TopologicalSpace X]
    [DiscreteTopology X] [Uncountable X] : ¬ IsCollarGluing 1 (clampSnd X) := by
  rintro ⟨⟨-, h2, -⟩, -⟩
  have h3 : SecondCountableTopology X :=
    (isEmbedding_prodMkLeft (0 : ℝ)).secondCountableTopology
  exact not_countable (countable_of_Lindelof_of_discrete (X := X))

/-- Non-example: the constant function `-1` on the real line with the origin doubled.  The
collar and the level set over `0` are empty and the space is locally Euclidean of dimension
`1` with a countable basis, but it is not Hausdorff: the function is not a collar-gluing. -/
theorem not_isCollarGluing_one_const_doubledPoint :
    ¬ IsCollarGluing 1 (ContinuousMap.const (DoubledPoint ℝ (0 : ℝ)) (-1 : ℝ)) := by
  intro h
  exact IsCollarGluing.not_isManifold_one_doubledPoint h.1

/-- Example: the constant function `-1` on the line `ℝ^1` is a collar-gluing, with empty
collar: the line is glued from itself and the empty manifold. -/
theorem isCollarGluing_one_const_euclidean :
    IsCollarGluing 1 (ContinuousMap.const (EuclideanSpace ℝ (Fin 1)) (-1 : ℝ)) :=
  isCollarGluing_of_forall_eq_or 1 _ (IsCollarGluing.isManifold_euclidean 1) fun _ => Or.inl rfl

/-- On a finitary manifold of dimension `n`, the kind of manifold that the source considers, a
collar-gluing is a condition on the function alone: its values lie in `[-1, 1]`, its level set
over `0` is locally Euclidean of dimension `n - 1`, and it is locally trivial over `(-1, 1)`
with this level set as fibre. -/
theorem isCollarGluing_iff_of_isFinitaryManifold {n : ℕ} {M : Type*} [TopologicalSpace M]
    (hM : IsFinitaryManifold n M) (f : C(M, ℝ)) :
    IsCollarGluing n f ↔ (∀ x, f x ∈ Set.Icc (-1 : ℝ) 1) ∧
      Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin (n - 1))) (f ⁻¹' {(0 : ℝ)})) ∧
      ∀ t : Set.Ioo (-1 : ℝ) 1,
        ∃ e : Bundle.Trivialization (f ⁻¹' {(0 : ℝ)})
          ((Set.Ioo (-1 : ℝ) 1).restrictPreimage f), t ∈ e.baseSet :=
  ⟨fun h => ⟨h.2.1, h.2.2.1.2.2, h.2.2.2⟩,
    fun h => ⟨hM.isManifold, h.1, hM.isManifold.subtype h.2.1, h.2.2⟩⟩

/-- In a collar-gluing every level set over the open interval is homeomorphic to the level
set over `0`. -/
theorem IsCollarGluing.nonempty_fibre_homeomorph {n : ℕ} {M : Type*} [TopologicalSpace M]
    {f : C(M, ℝ)} (h : IsCollarGluing n f) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    Nonempty ((f ⁻¹' {t}) ≃ₜ (f ⁻¹' {(0 : ℝ)})) := by
  obtain ⟨e, he⟩ := h.2.2.2 ⟨t, ht⟩
  refine ⟨Homeomorph.trans ?_ (e.preimageSingletonHomeomorph he)⟩
  exact
    { toFun := fun x => ⟨⟨x.1, by rw [Set.mem_preimage, x.2]; exact ht⟩, Subtype.ext x.2⟩
      invFun := fun y => ⟨y.1.1, congrArg Subtype.val y.2⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

/-- The two pieces `f ⁻¹ [-1, 1)` and `f ⁻¹ (-1, 1]` of a collar-gluing are open, cover the
space, and meet in the collar `f ⁻¹ (-1, 1)`. -/
theorem IsCollarGluing.isOpen_preimage_Ico {n : ℕ} {M : Type*} [TopologicalSpace M]
    {f : C(M, ℝ)} (h : IsCollarGluing n f) : IsOpen (f ⁻¹' Set.Ico (-1 : ℝ) 1) := by
  have : f ⁻¹' Set.Ico (-1 : ℝ) 1 = f ⁻¹' Set.Iio 1 := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ico, Set.mem_Iio, and_iff_right_iff_imp]
    exact fun _ => (h.2.1 x).1
  rw [this]
  exact isOpen_Iio.preimage f.continuous

theorem IsCollarGluing.isOpen_preimage_Ioc {n : ℕ} {M : Type*} [TopologicalSpace M]
    {f : C(M, ℝ)} (h : IsCollarGluing n f) : IsOpen (f ⁻¹' Set.Ioc (-1 : ℝ) 1) := by
  have : f ⁻¹' Set.Ioc (-1 : ℝ) 1 = f ⁻¹' Set.Ioi (-1) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_Ioi, and_iff_left_iff_imp]
    exact fun _ => (h.2.1 x).2
  rw [this]
  exact isOpen_Ioi.preimage f.continuous

theorem IsCollarGluing.preimage_Ico_union_preimage_Ioc {n : ℕ} {M : Type*} [TopologicalSpace M]
    {f : C(M, ℝ)} (h : IsCollarGluing n f) :
    f ⁻¹' Set.Ico (-1 : ℝ) 1 ∪ f ⁻¹' Set.Ioc (-1 : ℝ) 1 = Set.univ := by
  ext x
  have := h.2.1 x
  simp only [Set.mem_union, Set.mem_preimage, Set.mem_Ico, Set.mem_Ioc, Set.mem_univ, iff_true]
  rcases lt_or_ge (f x) 1 with h1 | h1
  · exact Or.inl ⟨this.1, h1⟩
  · exact Or.inr ⟨by linarith, this.2⟩

theorem preimage_Ico_inter_preimage_Ioc {M : Type*} [TopologicalSpace M] (f : C(M, ℝ)) :
    f ⁻¹' Set.Ico (-1 : ℝ) 1 ∩ f ⁻¹' Set.Ioc (-1 : ℝ) 1 =
      f ⁻¹' Set.Ioo (-1 : ℝ) 1 := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico, Set.mem_Ioc, Set.mem_Ioo]
  exact ⟨fun h => ⟨h.2.1, h.1.2⟩, fun h => ⟨⟨h.1.le, h.2⟩, h.1, h.2.le⟩⟩

/-- Negation as a homeomorphism of the open interval `(-1, 1)`. -/
def negIoo : Set.Ioo (-1 : ℝ) 1 ≃ₜ Set.Ioo (-1 : ℝ) 1 where
  toFun t := ⟨-t.1, by constructor <;> linarith [t.2.1, t.2.2]⟩
  invFun t := ⟨-t.1, by constructor <;> linarith [t.2.1, t.2.2]⟩
  left_inv t := by ext; simp
  right_inv t := by ext; simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Reversing the interval turns a collar-gluing into a collar-gluing (the two pieces are
exchanged). -/
theorem IsCollarGluing.neg {n : ℕ} {M : Type*} [TopologicalSpace M]
    {f : C(M, ℝ)} (h : IsCollarGluing n f) : IsCollarGluing n (-f) := by
  obtain ⟨hM, h1, hF, h3⟩ := h
  have e0 : (f ⁻¹' {(0 : ℝ)}) ≃ₜ ((-f) ⁻¹' {(0 : ℝ)}) :=
    Homeomorph.setCongr (by ext x; simp)
  let e1 : ((-f) ⁻¹' Set.Ioo (-1 : ℝ) 1) ≃ₜ (f ⁻¹' Set.Ioo (-1 : ℝ) 1) :=
    Homeomorph.setCongr (by
      ext x
      simp only [Set.mem_preimage, ContinuousMap.coe_neg, Pi.neg_apply, Set.mem_Ioo]
      constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith)
  refine ⟨hM, fun x => ?_, hF.of_homeomorph e0, fun t => ?_⟩
  · have := h1 x
    simp only [ContinuousMap.coe_neg, Pi.neg_apply, Set.mem_Icc] at this ⊢
    constructor <;> linarith [this.1, this.2]
  · obtain ⟨e, he⟩ := h3 (negIoo.symm t)
    have hp : (Set.Ioo (-1 : ℝ) 1).restrictPreimage (-f) =
        negIoo ∘ ((Set.Ioo (-1 : ℝ) 1).restrictPreimage f ∘ e1) := by
      funext x
      apply Subtype.ext
      rfl
    rw [hp]
    exact ⟨((e.transFiberHomeomorph e0).compHomeomorph e1).homeomorphComp negIoo, he⟩

/-- On a discrete space (a `0`-manifold) a collar-gluing has empty collar: the space is the
disjoint union of the two pieces `f ⁻¹ {-1}` and `f ⁻¹ {1}`. In particular the truncated
subtraction in the dimension `0 - 1` of the level set does no harm. -/
theorem IsCollarGluing.collar_eq_empty_of_discrete {n : ℕ} {M : Type*} [TopologicalSpace M]
    [DiscreteTopology M] {f : C(M, ℝ)} (h : IsCollarGluing n f) :
    f ⁻¹' Set.Ioo (-1 : ℝ) 1 = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 hne
  obtain ⟨e, he⟩ := h.2.2.2 ⟨f x, hx⟩
  have hxs : (⟨x, hx⟩ : f ⁻¹' Set.Ioo (-1 : ℝ) 1) ∈ e.source := by
    rw [e.source_eq]
    exact he
  have hd : DiscreteTopology (e.baseSet × (f ⁻¹' {(0 : ℝ)})) :=
    e.sourceHomeomorphBaseSetProd.symm.isEmbedding.discreteTopology
  have hd2 : DiscreteTopology e.baseSet :=
    (isEmbedding_prodMkLeft (e ⟨x, hx⟩).2).discreteTopology
  have h1 : IsOpen ({⟨⟨f x, hx⟩, he⟩} : Set e.baseSet) := isOpen_discrete _
  have h2 := e.open_baseSet.isOpenMap_subtype_val _ h1
  have h3 := isOpen_Ioo.isOpenMap_subtype_val _ h2
  simp only [Set.image_singleton] at h3
  exact not_isOpen_singleton (f x) h3

/-- The collar-gluings of manifolds of dimension `0`: the space is countable and discrete, and
the function takes the values `-1` and `1` only.  So the truncation of `0 - 1` to `0` in the
dimension of the level set has no effect. -/
theorem isCollarGluing_zero_iff {M : Type*} [TopologicalSpace M] (f : C(M, ℝ)) :
    IsCollarGluing 0 f ↔
      (DiscreteTopology M ∧ Countable M) ∧ ∀ x, f x = -1 ∨ f x = 1 := by
  constructor
  · intro h
    have hM := IsCollarGluing.isManifold_zero_iff.1 h.1
    have hd := hM.1
    refine ⟨hM, fun x => ?_⟩
    have hx : x ∉ f ⁻¹' Set.Ioo (-1 : ℝ) 1 := by
      rw [h.collar_eq_empty_of_discrete]
      exact Set.notMem_empty x
    have h1 := h.2.1 x
    rcases eq_or_lt_of_le h1.1 with h2 | h2
    · exact Or.inl h2.symm
    · rcases eq_or_lt_of_le h1.2 with h3 | h3
      · exact Or.inr h3
      · exact (hx ⟨h2, h3⟩).elim
  · rintro ⟨hM, h⟩
    exact isCollarGluing_of_forall_eq_or 0 f (IsCollarGluing.isManifold_zero_iff.2 hM) h

/-- In a collar-gluing of a manifold of dimension `n` every level set over the open interval
is a manifold of dimension `n - 1`, and the two pieces and the collar are manifolds of
dimension `n`. -/
theorem IsCollarGluing.isManifold_levelSet {n : ℕ} {M : Type*} [TopologicalSpace M]
    {f : C(M, ℝ)} (h : IsCollarGluing n f) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    IsCollarGluing.IsManifold (n - 1) (f ⁻¹' {t}) := by
  obtain ⟨e⟩ := h.nonempty_fibre_homeomorph ht
  exact h.2.2.1.of_homeomorph e.symm

theorem IsCollarGluing.isManifold_pieces {n : ℕ} {M : Type*} [TopologicalSpace M]
    {f : C(M, ℝ)} (h : IsCollarGluing n f) :
    IsCollarGluing.IsManifold n (f ⁻¹' Set.Ico (-1 : ℝ) 1) ∧
      IsCollarGluing.IsManifold n (f ⁻¹' Set.Ioc (-1 : ℝ) 1) ∧
      IsCollarGluing.IsManifold n (f ⁻¹' Set.Ioo (-1 : ℝ) 1) :=
  ⟨h.1.of_isOpen h.isOpen_preimage_Ico, h.1.of_isOpen h.isOpen_preimage_Ioc,
    h.1.of_isOpen (isOpen_Ioo.preimage f.continuous)⟩

/-- The open interval `(-1, 1)` is the unit ball of the real line. -/
theorem Ioo_eq_ball : Set.Ioo (-1 : ℝ) 1 = Metric.ball (0 : ℝ) 1 := by
  rw [Real.ball_eq_Ioo]
  norm_num

/-- In a collar-gluing the collar `f ⁻¹' (-1, 1)` is the product of the level set over `0` with
the open interval, and `f` is the projection to the interval: the bundle over the open interval
is trivial, since a locally trivial map to the line is a trivial bundle. -/
theorem IsCollarGluing.exists_homeomorph_prod_Ioo {n : ℕ} {M : Type*} [TopologicalSpace M]
    {f : C(M, ℝ)} (h : IsCollarGluing n f) :
    ∃ φ : (f ⁻¹' Set.Ioo (-1 : ℝ) 1) ≃ₜ (f ⁻¹' {(0 : ℝ)}) × Set.Ioo (-1 : ℝ) 1,
      ∀ x, ((φ x).2 : ℝ) = f x := by
  let σ : Set.Ioo (-1 : ℝ) 1 ≃ₜ ℝ :=
    (Homeomorph.setCongr Ioo_eq_ball).trans Homeomorph.unitBall.symm
  have hloc : ∀ b : ℝ, ∃ e : Bundle.Trivialization (f ⁻¹' {(0 : ℝ)})
      (σ ∘ (Set.Ioo (-1 : ℝ) 1).restrictPreimage f), b ∈ e.baseSet := fun b => by
    obtain ⟨e, he⟩ := h.2.2.2 (σ.symm b)
    exact ⟨e.homeomorphComp σ, he⟩
  obtain ⟨φ, hφ⟩ := Bundle.Trivialization.exists_homeomorph_of_forall_exists_mem_baseSet hloc
  refine ⟨φ.trans ((Homeomorph.prodComm _ _).trans ((Homeomorph.refl _).prodCongr σ.symm)),
    fun x => ?_⟩
  change ((σ.symm (φ x).1 : Set.Ioo (-1 : ℝ) 1) : ℝ) = f x
  rw [hφ x, Function.comp_apply, Homeomorph.symm_apply_apply]
  rfl

/-- In a collar-gluing the collar `f ⁻¹' (-1, 1)` is homeomorphic to the product of the level
set over `0` with the real line: it is the collar `M₀ × ℝ` of the source. -/
theorem IsCollarGluing.nonempty_homeomorph_prod_real {n : ℕ} {M : Type*} [TopologicalSpace M]
    {f : C(M, ℝ)} (h : IsCollarGluing n f) :
    Nonempty ((f ⁻¹' Set.Ioo (-1 : ℝ) 1) ≃ₜ (f ⁻¹' {(0 : ℝ)}) × ℝ) := by
  obtain ⟨φ, -⟩ := h.exists_homeomorph_prod_Ioo
  exact ⟨φ.trans ((Homeomorph.refl _).prodCongr
    ((Homeomorph.setCongr Ioo_eq_ball).trans Homeomorph.unitBall.symm))⟩

/-- For a collar-gluing the product of the level set over `0` with the real line is a finitary
`n`-manifold exactly when the collar `f ⁻¹' (-1, 1)` is one: the two are homeomorphic. -/
theorem IsCollarGluing.isFinitaryManifold_prod_real_iff {n : ℕ} {M : Type*}
    [TopologicalSpace M] {f : C(M, ℝ)} (h : IsCollarGluing n f) :
    IsFinitaryManifold n ((f ⁻¹' {(0 : ℝ)}) × ℝ) ↔
      IsFinitaryManifold n (f ⁻¹' Set.Ioo (-1 : ℝ) 1) := by
  obtain ⟨φ⟩ := h.nonempty_homeomorph_prod_real
  exact ⟨fun hp => hp.of_homeomorph φ.symm, fun hc => hc.of_homeomorph φ⟩

section Pieces

open Set

variable {n : ℕ} {M : Type*} [TopologicalSpace M] {f : C(M, ℝ)}

/-- In a collar-gluing the inclusion of the piece below a height `a` in the piece below a
greater height `b` is a bijection on connected components. -/
theorem IsCollarGluing.bijective_connectedComponentsMap_Ico (hf : IsCollarGluing n f) {a b : ℝ}
    (ha : -1 < a) (hab : a ≤ b) (hb : b ≤ 1)
    (h : f ⁻¹' Ico (-1 : ℝ) a ⊆ f ⁻¹' Ico (-1 : ℝ) b) :
    Function.Bijective (continuous_inclusion h).connectedComponentsMap := by
  obtain ⟨φ, hφ⟩ := hf.exists_homeomorph_prod_Ioo
  refine bijective_connectedComponentsMap_of_collarSlide hφ ordConnected_Ico ordConnected_Ico
    (Ico_subset_Ico_right hab) (κ := fun t => min t ((a - 1) / 2)) (by fun_prop)
    (W := Iio ((a - 1) / 2)) isOpen_Iio (fun t ht => min_eq_left (le_of_lt ht)) ?_ ?_ h
  · intro t ht htW
    have h1 : (a - 1) / 2 ≤ t := not_lt.1 htW
    rw [min_eq_right h1]
    exact ⟨⟨by linarith, by linarith [ht.2]⟩, by linarith, by linarith⟩
  · intro t ht
    exact ⟨le_min ht.1 (by linarith), lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩

/-- In a collar-gluing the inclusion of the piece above a height `b` in the piece above a
smaller height `a` is a bijection on connected components. -/
theorem IsCollarGluing.bijective_connectedComponentsMap_Ioc (hf : IsCollarGluing n f) {a b : ℝ}
    (ha : -1 ≤ a) (hab : a ≤ b) (hb : b < 1)
    (h : f ⁻¹' Ioc b (1 : ℝ) ⊆ f ⁻¹' Ioc a (1 : ℝ)) :
    Function.Bijective (continuous_inclusion h).connectedComponentsMap := by
  obtain ⟨φ, hφ⟩ := hf.exists_homeomorph_prod_Ioo
  refine bijective_connectedComponentsMap_of_collarSlide hφ ordConnected_Ioc ordConnected_Ioc
    (Ioc_subset_Ioc_left hab) (κ := fun t => max t ((b + 1) / 2)) (by fun_prop)
    (W := Ioi ((b + 1) / 2)) isOpen_Ioi (fun t ht => max_eq_left (le_of_lt ht)) ?_ ?_ h
  · intro t ht htW
    have h1 : t ≤ (b + 1) / 2 := not_lt.1 htW
    rw [max_eq_right h1]
    exact ⟨⟨by linarith [ht.1], by linarith⟩, by linarith, by linarith⟩
  · intro t ht
    exact ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _), max_le ht.2 (by linarith)⟩

/-- In a collar-gluing the inclusion of the part of the collar over an open interval in the
part over a larger open interval is a bijection on connected components. -/
theorem IsCollarGluing.bijective_connectedComponentsMap_Ioo (hf : IsCollarGluing n f)
    {a a' b' b : ℝ} (ha : -1 ≤ a) (haa : a ≤ a') (hab : a' < b') (hbb : b' ≤ b) (hb : b ≤ 1)
    (h : f ⁻¹' Ioo a' b' ⊆ f ⁻¹' Ioo a b) :
    Function.Bijective (continuous_inclusion h).connectedComponentsMap := by
  obtain ⟨φ, hφ⟩ := hf.exists_homeomorph_prod_Ioo
  refine bijective_connectedComponentsMap_of_collarSlide hφ ordConnected_Ioo ordConnected_Ioo
    (Ioo_subset_Ioo haa hbb) (κ := fun _ => (a' + b') / 2) (by fun_prop)
    (W := ∅) isOpen_empty (fun t ht => ht.elim) ?_ ?_ h
  · intro t ht _
    exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, by linarith, by linarith⟩
  · intro t _
    exact ⟨by linarith, by linarith⟩

/-- In a collar-gluing the part of the collar over an open subinterval `(a, b)` of `[-1, 1]` is
homeomorphic to the whole collar: the interval `(-1, 1)` is stretched onto `(a, b)`. -/
theorem IsCollarGluing.nonempty_homeomorph_preimage_Ioo (hf : IsCollarGluing n f) {a b : ℝ}
    (ha : -1 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    Nonempty (f ⁻¹' Ioo (-1 : ℝ) 1 ≃ₜ f ⁻¹' Ioo a b) := by
  obtain ⟨φ, hφ⟩ := hf.exists_homeomorph_prod_Ioo
  have hba : 0 < b - a := by linarith
  have key : ∀ t ∈ Ioo (-1 : ℝ) 1, a + (b - a) * ((t + 1) / 2) ∈ Ioo a b := fun t ht => by
    have h1 : 0 < (t + 1) / 2 := by linarith [ht.1]
    have h2 : (t + 1) / 2 < 1 := by linarith [ht.2]
    exact ⟨by nlinarith, by nlinarith⟩
  have key' : ∀ s ∈ Ioo a b, 2 * ((s - a) / (b - a)) - 1 ∈ Ioo (-1 : ℝ) 1 := fun s hs => by
    have h1 : 0 < (s - a) / (b - a) := div_pos (by linarith [hs.1]) hba
    have h2 : (s - a) / (b - a) < 1 := (div_lt_one hba).2 (by linarith [hs.2])
    exact ⟨by linarith, by linarith⟩
  have hsub : Ioo a b ⊆ Ioo (-1 : ℝ) 1 := Ioo_subset_Ioo ha hb
  refine nonempty_homeomorph_preimage_of_collarSlide hφ
    (ρ := fun t => a + (b - a) * ((t + 1) / 2)) (σ := fun s => 2 * ((s - a) / (b - a)) - 1)
    ?_ ?_ ?_ ?_ ?_
  · exact continuousOn_collarSlide _ hφ (by fun_prop) isOpen_empty (fun t ht => ht.elim)
      fun t ht _ => ⟨ht, hsub (key t ht)⟩
  · exact continuousOn_collarSlide _ hφ (by fun_prop) isOpen_empty (fun t ht => ht.elim)
      fun s hs _ => ⟨hsub hs, key' s hs⟩
  · intro t ht _
    refine ⟨hsub (key t ht), key t ht, ?_⟩
    field_simp
    ring
  · intro s hs _
    refine ⟨key' s hs, key' s hs, ?_⟩
    field_simp
    ring
  · intro t ht
    exact ⟨fun h => (ht h).elim, fun h => (ht (hsub h)).elim⟩

/-- In a collar-gluing the piece below a height `a` is homeomorphic to the piece below the
height `1`: the collar is stretched, away from the level `-1`. -/
theorem IsCollarGluing.nonempty_homeomorph_preimage_Ico (hf : IsCollarGluing n f) {a : ℝ}
    (ha : -1 < a) (ha1 : a ≤ 1) :
    Nonempty (f ⁻¹' Ico (-1 : ℝ) 1 ≃ₜ f ⁻¹' Ico (-1 : ℝ) a) := by
  obtain ⟨φ, hφ⟩ := hf.exists_homeomorph_prod_Ioo
  set c : ℝ := (a - 1) / 2 with hc
  set l : ℝ := (a + 1) / (3 - a) with hl
  set m : ℝ := (3 - a) / (a + 1) with hm
  have hc1 : -1 < c := by rw [hc]; linarith
  have hca : c < a := by rw [hc]; linarith
  have hl0 : 0 < l := div_pos (by linarith) (by linarith)
  have hl1 : l ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have hm1 : 1 ≤ m := (one_le_div (by linarith)).2 (by linarith)
  have h3 : (3 : ℝ) - a ≠ 0 := fun h => by linarith
  have h1' : a + 1 ≠ 0 := fun h => by linarith
  have hlm : l * m = 1 := by
    rw [hl, hm]
    field_simp
  have hml : m * l = 1 := by rw [mul_comm, hlm]
  have hlc : l * (1 - c) = a - c := by
    rw [hl, hc]
    field_simp
    ring
  have hmc : m * (a - c) = 1 - c := by
    rw [← hlc, ← mul_assoc, hml, one_mul]
  -- the two functions
  have ρlow : ∀ t, t ≤ c → min t (c + l * (t - c)) = t := fun t ht =>
    min_eq_left (by nlinarith)
  have ρhigh : ∀ t, c ≤ t → min t (c + l * (t - c)) = c + l * (t - c) := fun t ht =>
    min_eq_right (by nlinarith)
  have σlow : ∀ s, s ≤ c → max s (c + m * (s - c)) = s := fun s hs =>
    max_eq_left (by nlinarith)
  have σhigh : ∀ s, c ≤ s → max s (c + m * (s - c)) = c + m * (s - c) := fun s hs =>
    max_eq_right (by nlinarith)
  have hρ : ∀ t ∈ Ioo (-1 : ℝ) 1, min t (c + l * (t - c)) ∈ Ioo (-1 : ℝ) a := fun t ht => by
    refine ⟨lt_min ht.1 ?_, lt_of_le_of_lt (min_le_right _ _) ?_⟩
    · nlinarith [ht.1]
    · nlinarith [ht.2]
  have hσ : ∀ s ∈ Ioo (-1 : ℝ) a, max s (c + m * (s - c)) ∈ Ioo (-1 : ℝ) 1 := fun s hs => by
    refine ⟨lt_of_lt_of_le hs.1 (le_max_left _ _), max_lt (by linarith [hs.2]) ?_⟩
    nlinarith [hs.2]
  have hσρ : ∀ t, max (min t (c + l * (t - c))) (c + m * (min t (c + l * (t - c)) - c)) = t :=
    fun t => by
      rcases le_total t c with ht | ht
      · rw [ρlow t ht, σlow t ht]
      · rw [ρhigh t ht, σhigh _ (by nlinarith)]
        have : m * (c + l * (t - c) - c) = (m * l) * (t - c) := by ring
        rw [this, hml]
        ring
  have hρσ : ∀ s, min (max s (c + m * (s - c))) (c + l * (max s (c + m * (s - c)) - c)) = s :=
    fun s => by
      rcases le_total s c with hs | hs
      · rw [σlow s hs, ρlow s hs]
      · rw [σhigh s hs, ρhigh _ (by nlinarith)]
        have : l * (c + m * (s - c) - c) = (l * m) * (s - c) := by ring
        rw [this, hlm]
        ring
  refine nonempty_homeomorph_preimage_of_collarSlide hφ
    (ρ := fun t => min t (c + l * (t - c))) (σ := fun s => max s (c + m * (s - c)))
    ?_ ?_ ?_ ?_ ?_
  · refine continuousOn_collarSlide _ hφ (by fun_prop) isOpen_Iio
      (fun t (ht : t < c) => ρlow t ht.le) fun t ht htW => ?_
    have h1 : t ∈ Ioo (-1 : ℝ) 1 := ⟨lt_of_lt_of_le hc1 (not_lt.1 htW), ht.2⟩
    exact ⟨h1, Ioo_subset_Ioo_right ha1 (hρ t h1)⟩
  · refine continuousOn_collarSlide _ hφ (by fun_prop) isOpen_Iio
      (fun s (hs : s < c) => σlow s hs.le) fun s hs hsW => ?_
    have h1 : s ∈ Ioo (-1 : ℝ) a := ⟨lt_of_lt_of_le hc1 (not_lt.1 hsW), hs.2⟩
    exact ⟨Ioo_subset_Ioo_right ha1 h1, hσ s h1⟩
  · intro t _ ht
    exact ⟨Ioo_subset_Ioo_right ha1 (hρ t ht), Ioo_subset_Ico_self (hρ t ht), hσρ t⟩
  · intro s hs hs1
    have h1 : s ∈ Ioo (-1 : ℝ) a := ⟨hs1.1, hs.2⟩
    exact ⟨hσ s h1, Ioo_subset_Ico_self (hσ s h1), hρσ s⟩
  · intro t ht
    constructor
    · intro h
      have : t = -1 := le_antisymm (not_lt.1 fun h' => ht ⟨h', h.2⟩) h.1
      exact ⟨h.1, by rw [this]; exact ha⟩
    · intro h
      exact ⟨h.1, lt_of_lt_of_le h.2 ha1⟩

end Pieces

end FactorizationHomology
