import Canon.Lemmas.SSet.RealizationComponents
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Groupoid.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Sets.Opens

/-!
# Step data of points of a realisation with values in a groupoid

A point `z` of the topological `n`-simplex cuts `(0, 1]` into `n + 1` intervals of lengths `z i`.
A map `f` from a simplicial set `X` to the nerve of a groupoid `A` turns a point of the
realisation of `X`, written by a simplex and a point `z`, into a step function on `(0, 1]` with
values in the morphisms of `A` out of the object of the last step; this does not depend on the
simplex. Step functions are compared by the measure of the set where they disagree.

## Main definitions

* `CobordismGeneral.Monodromy.stepIndex z t`: the step of `z` in which `t` lies.
* `CobordismGeneral.Monodromy.StepFunction α`: step functions with the disagreement distance.
* `CobordismGeneral.Monodromy.pointData f p`: the step data of a point of the realisation.
-/

universe u v

open CategoryTheory Opposite MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace CobordismGeneral.Monodromy

/-- The half open interval on which step functions are defined. -/
abbrev StepTime : Type := Ioc (0 : ℝ) 1

/-- The last time. -/
def lastTime : StepTime :=
  ⟨1, one_pos, le_rfl⟩

variable {n m : ℕ}

/-- The right end of a step. -/
def stepEnd (z : stdSimplex ℝ (Fin (n + 1))) (i : Fin (n + 1)) : ℝ :=
  ∑ j with j ≤ i, z j

/-- Every time is below the right end of the last step. -/
theorem exists_le_stepEnd (z : stdSimplex ℝ (Fin (n + 1))) (t : StepTime) :
    (Finset.univ.filter fun i => (t : ℝ) ≤ stepEnd z i).Nonempty := by
  refine ⟨Fin.last n, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
  rw [stepEnd, Finset.filter_true_of_mem fun j _ => Fin.le_last j]
  exact t.2.2.trans (stdSimplex.sum_eq_one z).ge

/-- The step in which a time lies: the least one whose right end is not below it. -/
def stepIndex (z : stdSimplex ℝ (Fin (n + 1))) (t : StepTime) : Fin (n + 1) :=
  (Finset.univ.filter fun i => (t : ℝ) ≤ stepEnd z i).min' (exists_le_stepEnd z t)

/-- A time is not above the right end of its step. -/
theorem le_stepEnd_stepIndex (z : stdSimplex ℝ (Fin (n + 1))) (t : StepTime) :
    (t : ℝ) ≤ stepEnd z (stepIndex z t) :=
  (Finset.mem_filter.1 (Finset.min'_mem _ (exists_le_stepEnd z t))).2

/-- A time is above the right ends of the earlier steps. -/
theorem stepEnd_lt_of_lt (z : stdSimplex ℝ (Fin (n + 1))) {t : StepTime} {i : Fin (n + 1)}
    (h : i < stepIndex z t) : stepEnd z i < t :=
  lt_of_not_ge fun hi =>
    (Finset.min'_le _ i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)).not_gt h

/-- A step is the index of a time when it satisfies the two bounds. -/
theorem stepIndex_eq (z : stdSimplex ℝ (Fin (n + 1))) {t : StepTime} {i : Fin (n + 1)}
    (h : (t : ℝ) ≤ stepEnd z i) (h' : ∀ j < i, stepEnd z j < t) : stepIndex z t = i :=
  le_antisymm (Finset.min'_le _ i (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
    (le_of_not_gt fun hi => (h' _ hi).not_ge (le_stepEnd_stepIndex z t))

/-- The step of a time is monotone in the time. -/
theorem stepIndex_le_last (z : stdSimplex ℝ (Fin (n + 1))) (t : StepTime) :
    stepIndex z t ≤ stepIndex z lastTime :=
  le_of_not_gt fun h => (stepEnd_lt_of_lt z h).not_ge
    (t.2.2.trans (le_stepEnd_stepIndex z lastTime))

/-- A monotone map of indices carries steps to steps. -/
theorem stepIndex_map (θ : Fin (m + 1) →o Fin (n + 1)) (z : stdSimplex ℝ (Fin (m + 1)))
    (t : StepTime) : stepIndex (stdSimplex.map θ z) t = θ (stepIndex z t) := by
  have hend : ∀ i, stepEnd (stdSimplex.map θ z) i = ∑ j with θ j ≤ i, z j := by
    intro i
    simp only [stepEnd, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    exact Finset.sum_fiberwise_eq_sum_filter Finset.univ (Finset.univ.filter fun k => k ≤ i)
      θ (fun j => z j) |>.trans (by simp)
  refine stepIndex_eq _ ?_ fun i hi => ?_
  · rw [hend]
    refine (le_stepEnd_stepIndex z t).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
      fun j _ _ => stdSimplex.zero_le z j)
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact θ.monotone hj
  · rw [hend]
    rcases (Finset.univ.filter fun j => θ j ≤ i).eq_empty_or_nonempty with h | h
    · rw [h, Finset.sum_empty]
      exact t.2.1
    · have hlast := (Finset.mem_filter.1 (Finset.max'_mem _ h)).2
      have hlt : (Finset.univ.filter fun j => θ j ≤ i).max' h < stepIndex z t :=
        lt_of_not_ge fun hle => hi.not_ge ((θ.monotone hle).trans hlast)
      refine lt_of_le_of_lt (Finset.sum_le_sum_of_subset_of_nonneg ?_
        fun j _ _ => stdSimplex.zero_le z j) (stepEnd_lt_of_lt z hlt)
      intro j hj
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.le_max' _ j hj⟩

/-- The step at the last time of a vertex is that vertex. -/
theorem stepIndex_vertex (k : Fin (n + 1)) (t : StepTime) :
    stepIndex (stdSimplex.vertex k) t = k := by
  refine stepIndex_eq _ ?_ fun j hj => ?_
  · refine t.2.2.trans ?_
    rw [stepEnd, Finset.sum_eq_single k] <;> simp [stdSimplex.vertex, Pi.single_apply]
  · refine lt_of_eq_of_lt ?_ t.2.1
    refine Finset.sum_eq_zero fun i hi => ?_
    have : i ≠ k := ((Finset.mem_filter.1 hi).2.trans_lt hj).ne
    simp [stdSimplex.vertex, this]

/-- Step functions, compared by the measure of the set of times where they disagree. -/
@[ext]
structure StepFunction (α : Type u) : Type u where
  /-- The value at a time. -/
  val : StepTime → α

/-- The measure of the set of times where two step functions disagree. -/
def disagreement {α : Type u} (s s' : StepFunction α) : ℝ≥0∞ :=
  volume (Subtype.val '' {t : StepTime | s.val t ≠ s'.val t})

instance (α : Type u) : PseudoEMetricSpace (StepFunction α) where
  edist := disagreement
  edist_self s := by simp [disagreement]
  edist_comm s s' := by simp only [disagreement, ne_comm]
  edist_triangle s s' s'' := by
    refine (measure_mono (image_mono fun t ht => ?_)).trans
      ((Set.image_union (f := Subtype.val) (s := {t : StepTime | s.val t ≠ s'.val t})
        (t := {t : StepTime | s'.val t ≠ s''.val t})).symm ▸ measure_union_le _ _)
    by_contra h
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at h
    exact ht (h.1.trans h.2)

/-- The distance of step functions is their disagreement. -/
theorem edist_stepFunction {α : Type u} (s s' : StepFunction α) :
    edist s s' = volume (Subtype.val '' {t : StepTime | s.val t ≠ s'.val t}) :=
  rfl

/-- Composition of step functions with a map does not increase their distance. -/
theorem edist_comp_le {α β : Type u} (φ : α → β) (s s' : StepFunction α) :
    edist (⟨φ ∘ s.val⟩ : StepFunction β) ⟨φ ∘ s'.val⟩ ≤ edist s s' :=
  measure_mono (μ := (volume : Measure ℝ))
    (s := Subtype.val '' {t : StepTime | φ (s.val t) ≠ φ (s'.val t)})
    (t := Subtype.val '' {t : StepTime | s.val t ≠ s'.val t})
    (image_mono fun _ ht h => ht (congrArg φ h))

/-- Step functions that disagree at all times have distance one. -/
theorem edist_eq_one_of_forall_ne {α : Type u} {s s' : StepFunction α}
    (h : ∀ t, s.val t ≠ s'.val t) : edist s s' = 1 := by
  rw [edist_stepFunction, eq_univ_of_forall (s := {t : StepTime | s.val t ≠ s'.val t}) h,
    image_univ, Subtype.range_coe_subtype, Set.ofPred_mem_eq, Real.volume_Ioc]
  simp

/-- Step functions with values read off the step of a time vary continuously with the point of
the simplex. -/
theorem continuous_stepFunction {α : Type u} (φ : Fin (n + 1) → α) :
    Continuous fun z : stdSimplex ℝ (Fin (n + 1)) =>
      (⟨fun t => φ (stepIndex z t)⟩ : StepFunction α) := by
  rw [continuous_iff_continuousAt]
  intro w
  have hcont : ∀ i, Continuous fun z : stdSimplex ℝ (Fin (n + 1)) => stepEnd z i := fun i =>
    continuous_finsetSum _ fun j _ => (continuous_apply j).comp continuous_subtype_val
  have hlim : Filter.Tendsto (fun z : stdSimplex ℝ (Fin (n + 1)) =>
      ∑ i, ENNReal.ofReal |stepEnd z i - stepEnd w i|) (nhds w) (nhds 0) := by
    have h := (continuous_finsetSum Finset.univ fun i _ => ENNReal.continuous_ofReal.comp
      ((hcont i).sub (continuous_const (y := stepEnd w i))).abs).tendsto w
    simpa using h
  rw [ContinuousAt, tendsto_iff_edist_tendsto_0]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le)
    fun z => ?_
  refine (measure_mono (μ := (volume : Measure ℝ))
    (?_ : _ ⊆ ⋃ i, uIoc (stepEnd w i) (stepEnd z i))).trans
    ((measure_iUnion_fintype_le _ _).trans_eq ?_)
  · rintro _ ⟨t, ht, rfl⟩
    have hne : stepIndex z t ≠ stepIndex w t := fun h => ht (congrArg φ h)
    rcases hne.lt_or_gt with h | h
    · exact mem_iUnion.2 ⟨_, mem_uIoc.2 (Or.inl ⟨stepEnd_lt_of_lt w h,
        le_stepEnd_stepIndex z t⟩)⟩
    · exact mem_iUnion.2 ⟨_, mem_uIoc.2 (Or.inr ⟨stepEnd_lt_of_lt z h,
        le_stepEnd_stepIndex w t⟩)⟩
  · simp only [Real.volume_uIoc]

open Simplicial

variable {X : SSet.{u}}

/-- A compatible family of continuous maps of the simplices of `X` gives a continuous map of the
realisation. -/
theorem exists_continuousMap_toTopSimplexMap (T : TopCat.{u})
    (φ : ∀ {n : SimplexCategory}, X.obj (op n) → C(stdSimplex ℝ (Fin (n.len + 1)), T))
    (hφ : ∀ {n m : SimplexCategory} (θ : n ⟶ m) (x : X.obj (op m))
      (z : stdSimplex ℝ (Fin (n.len + 1))),
        φ (X.map θ.op x) z = φ x (stdSimplex.map θ z)) :
    ∃ g : C(|X|, T), ∀ (n : SimplexCategory) (x : X.obj (op n)) (z),
      g (SSet.toTopSimplexMap x z) = φ x z := by
  let σ : X ⟶ TopCat.toSSet.obj T :=
    { app := fun n => ↾fun x => (TopCat.toSSetObjEquiv T n).symm (φ x)
      naturality := fun n m θ => ConcreteCategory.hom_ext _ _ fun x => by
        apply (TopCat.toSSetObjEquiv T m).injective
        ext z
        change TopCat.toSSetObjEquiv T m
            ((TopCat.toSSetObjEquiv T m).symm (φ (X.map θ x))) z =
          TopCat.toSSetObjEquiv T (op m.unop) ((TopCat.toSSet.obj T).map θ.unop.op
            ((TopCat.toSSetObjEquiv T n).symm (φ x))) z
        rw [TopCat.toSSetObjEquiv_naturality_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact hφ θ.unop x z }
  refine ⟨((sSetTopAdj.homEquiv X T).symm σ).hom, fun n x z => ?_⟩
  have h : sSetTopAdj.unit.app X ≫ TopCat.toSSet.map ((sSetTopAdj.homEquiv X T).symm σ) = σ :=
    (Adjunction.homEquiv_unit sSetTopAdj X _ _).symm.trans (Equiv.apply_symm_apply _ _)
  have h' := ConcreteCategory.congr_hom (NatTrans.congr_app h (op n)) x
  exact (congrArg (fun s => TopCat.toSSetObjEquiv _ _ s z) h').trans
    (congrArg (fun s => s z) ((TopCat.toSSetObjEquiv T (op n)).apply_symm_apply (φ x)))

/-- A set of points of the realisation is open when all its preimages in simplices are open. -/
theorem isOpen_of_forall_preimage (U : Set |X|)
    (h : ∀ (n : SimplexCategory) (x : X.obj (op n)),
      IsOpen (SSet.toTopSimplexMap x ⁻¹' U)) : IsOpen U := by
  obtain ⟨g, hg⟩ := exists_continuousMap_toTopSimplexMap (X := X) (TopCat.of (ULift.{u} Prop))
    (fun {n} x => ⟨fun z => ULift.up (SSet.toTopSimplexMap x z ∈ U),
      continuous_uliftUp.comp (isOpen_iff_continuous_mem.1 (h n x))⟩)
    (fun θ x z => congrArg (fun p => ULift.up (p ∈ U)) (SSet.toTopSimplexMap_map θ x z))
  refine isOpen_iff_continuous_mem.2 ?_
  refine Continuous.congr (continuous_uliftDown.comp g.continuous) fun p => ?_
  obtain ⟨n, x, z, rfl⟩ := SSet.exists_toTopSimplexMap_eq p
  exact congrArg ULift.down (hg n x z)

variable {A : Type u} [Groupoid.{u} A]

/-- The data of a point: the object of the last step, and at every time a morphism out of it. -/
abbrev StepDatum (A : Type u) [Groupoid.{u} A] : Type u :=
  Σ a : A, StepTime → Σ b : A, a ⟶ b

/-- The data read off a chain of morphisms along a function of times bounded by a last step. -/
def chainData (c : ComposableArrows A n) (i : StepTime → Fin (n + 1)) (k : Fin (n + 1))
    (h : ∀ t, i t ≤ k) : StepDatum A :=
  ⟨c.obj k, fun t => ⟨c.obj (i t), Groupoid.inv (c.map (homOfLE (h t)))⟩⟩

/-- The data of equal functions of times are equal. -/
theorem chainData_congr (c : ComposableArrows A n) {i i' : StepTime → Fin (n + 1)}
    {k k' : Fin (n + 1)} (h : ∀ t, i t ≤ k) (h' : ∀ t, i' t ≤ k') (hi : i = i') (hk : k = k') :
    chainData c i k h = chainData c i' k' h' := by
  subst hi hk
  rfl

/-- The data of a point of a simplex in the nerve. -/
def simplexData (c : ComposableArrows A n) (z : stdSimplex ℝ (Fin (n + 1))) : StepDatum A :=
  chainData c (stepIndex z) (stepIndex z lastTime) (stepIndex_le_last z)

/-- The data of a point do not depend on the simplex that carries it. -/
theorem simplexData_map {n m : SimplexCategory} (θ : n ⟶ m)
    (c : (nerve A).obj (op m)) (z : stdSimplex ℝ (Fin (n.len + 1))) :
    simplexData ((nerve A).map θ.op c) z = simplexData c (stdSimplex.map θ z) :=
  (show _ = chainData c (fun t => θ.toOrderHom (stepIndex z t))
      (θ.toOrderHom (stepIndex z lastTime))
      (fun t => θ.toOrderHom.monotone (stepIndex_le_last z t)) from rfl).trans
    (chainData_congr c _ _ (funext fun t => (stepIndex_map θ.toOrderHom z t).symm)
      (stepIndex_map θ.toOrderHom z lastTime).symm)

variable (f : X ⟶ nerve A)

/-- The step data of the points of the realisation exist. -/
theorem exists_pointData : ∃ g : |X| → StepDatum A,
    ∀ (n : SimplexCategory) (x : X.obj (op n)) (z : stdSimplex ℝ (Fin (n.len + 1))),
      g (SSet.toTopSimplexMap x z) = simplexData (f.app (op n) x) z := by
  let : TopologicalSpace (StepDatum A) := ⊤
  obtain ⟨g, hg⟩ := exists_continuousMap_toTopSimplexMap (X := X) (TopCat.of (StepDatum A))
    (fun {n} x => ⟨fun z => simplexData (f.app (op n) x) z, continuous_top⟩)
    (fun θ x z => (congrArg (fun c => simplexData c z)
      (NatTrans.naturality_apply f θ.op x)).trans (simplexData_map θ _ z))
  exact ⟨g, hg⟩

/-- The step data of a point of the realisation. -/
def pointData : |X| → StepDatum A :=
  (exists_pointData f).choose

/-- The step data of a point on a simplex. -/
theorem pointData_toTopSimplexMap {n : SimplexCategory} (x : X.obj (op n))
    (z : stdSimplex ℝ (Fin (n.len + 1))) :
    pointData f (SSet.toTopSimplexMap x z) = simplexData (f.app (op n) x) z :=
  (exists_pointData f).choose_spec n x z

end CobordismGeneral.Monodromy
