import Canon.Lemmas.CobordismGeneral.ClassifyingSpace.StepData
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.Topology.Homotopy.Lifting

/-!
# Monodromy of a map to the nerve of a groupoid

Let `f` be a map from a simplicial set `X` to the nerve of a groupoid `A`. For an object `a` of
`A` the points of `|X|` with a morphism from `a` to the object of their last step form a covering
space of `|X|`, topologised by the step functions that these morphisms give. Monodromy in these
coverings is a functor from the fundamental groupoid of `|X|` to `A`, which takes the path along
an edge to the value of `f` on it.

## Main definitions and results

* `CobordismGeneral.Monodromy.isCoveringMap_point`: the covering.
* `CobordismGeneral.Monodromy.monodromyFunctor f`: the functor.
* `CobordismGeneral.Monodromy.monodromyFunctor_map_edgePath`: its value on edges.
-/

universe u

open CategoryTheory Opposite Set Topology

noncomputable section

namespace CobordismGeneral.Monodromy

variable {X : SSet.{u}} {A : Type u} [Groupoid.{u} A]

/-- The object of the last step of a point of the realisation. -/
abbrev endObj (f : X ⟶ nerve A) (p : SSet.toTop.obj X) : A :=
  (pointData f p).1

/-- The step function of a step datum and a morphism to its object. -/
def datumSteps (D : StepDatum A) {a : A} (ψ : a ⟶ D.1) : StepFunction (Σ b : A, a ⟶ b) :=
  ⟨fun t => ⟨(D.2 t).1, ψ ≫ (D.2 t).2⟩⟩

/-- Morphisms to the object of a datum with one step function are equal. -/
theorem ne_datumSteps {D : StepDatum A} {a : A} {ψ ψ' : a ⟶ D.1} (h : ψ ≠ ψ') (t : StepTime) :
    (datumSteps D ψ).val t ≠ (datumSteps D ψ').val t := by
  intro e
  have e' := eq_of_heq (Sigma.mk.inj_iff.1 e).2
  exact h ((cancel_mono (D.2 t).2).1 e')

/-- The step function of a morphism and a point of a simplex in the nerve. -/
def chartSteps {n : ℕ} (c : ComposableArrows A n) {a : A} (χ : a ⟶ c.obj 0)
    (z : stdSimplex ℝ (Fin (n + 1))) : StepFunction (Σ b : A, a ⟶ b) :=
  ⟨fun t => ⟨c.obj (stepIndex z t), χ ≫ c.map (homOfLE (Fin.zero_le _))⟩⟩

/-- The step function of a morphism to the object of the last step of a point of a simplex is
that of a morphism to the first object. -/
theorem datumSteps_simplexData {n : ℕ} (c : ComposableArrows A n) {a : A} (χ : a ⟶ c.obj 0)
    (z : stdSimplex ℝ (Fin (n + 1))) :
    datumSteps (simplexData c z) (χ ≫ c.map (homOfLE (Fin.zero_le (stepIndex z lastTime)))) =
      chartSteps c χ z := by
  refine StepFunction.ext (funext fun t => Sigma.ext rfl (heq_of_eq ?_))
  have key : ∀ {y w : A} (p : c.obj 0 ⟶ y) (q : y ⟶ w) (r : c.obj 0 ⟶ w), p ≫ q = r →
      (χ ≫ r) ≫ Groupoid.inv q = χ ≫ p := by
    rintro y w p q _ rfl
    simp [Groupoid.inv_eq_inv]
  exact key _ _ _ (c.map_comp (homOfLE (Fin.zero_le (stepIndex z t)))
    (homOfLE (stepIndex_le_last z t))).symm

variable (f : X ⟶ nerve A) (a : A)

/-- The value of `f` on a simplex, as a chain of morphisms. -/
abbrev chain {n : SimplexCategory} (x : X.obj (op n)) : ComposableArrows A n.len :=
  f.app (op n) x

/-- A point of the realisation with a morphism from `a` to the object of its last step. -/
@[ext]
structure Lift : Type u where
  /-- The point. -/
  point : SSet.toTop.obj X
  /-- The morphism. -/
  hom : a ⟶ endObj f point

variable {f a}

/-- The step function of a lift. -/
def Lift.steps (e : Lift f a) : StepFunction (Σ b : A, a ⟶ b) :=
  datumSteps (pointData f e.point) e.hom

instance : TopologicalSpace (Lift f a) :=
  TopologicalSpace.induced (fun e => (e.point, e.steps)) inferInstance

/-- The pair of the point and the step function of a lift is continuous. -/
theorem continuous_point_steps : Continuous fun e : Lift f a => (e.point, e.steps) :=
  continuous_induced_dom

/-- The point of a lift is continuous. -/
theorem continuous_point : Continuous (Lift.point : Lift f a → SSet.toTop.obj X) :=
  continuous_fst.comp continuous_point_steps

/-- The step function of a lift is continuous. -/
theorem continuous_steps : Continuous (Lift.steps : Lift f a → StepFunction (Σ b : A, a ⟶ b)) :=
  continuous_snd.comp continuous_point_steps

/-- Two lifts of one point at distance less than one are equal. -/
theorem Lift.eq_of_edist_lt {e e' : Lift f a} (hp : e.point = e'.point)
    (h : edist e.steps e'.steps < 1) : e = e' := by
  obtain ⟨p, ψ⟩ := e
  obtain ⟨p', ψ'⟩ := e'
  obtain rfl : p = p' := hp
  by_contra hne
  exact h.ne (edist_eq_one_of_forall_ne fun t =>
    ne_datumSteps (fun e => hne (congrArg (Lift.mk p) e)) t)

/-- Two lifts of one point within a quarter of one step function are equal. -/
theorem Lift.eq_of_close {e e' : Lift f a} (hp : e.point = e'.point)
    {s : StepFunction (Σ b : A, a ⟶ b)} (h : edist s e.steps < 1 / 4)
    (h' : edist s e'.steps < 1 / 4) : e = e' := by
  refine e.eq_of_edist_lt hp ((edist_triangle_left _ _ s).trans_lt ?_)
  refine (ENNReal.add_lt_add h h').trans_le ?_
  rw [ENNReal.div_add_div_same]
  exact ENNReal.div_le_of_le_mul (by norm_num)

/-- The lift of a point of a simplex given by a morphism to the first object. -/
theorem exists_lift_chartSteps {n : SimplexCategory} (x : X.obj (op n))
    (χ : a ⟶ (chain f x).obj 0) (z : stdSimplex ℝ (Fin (n.len + 1))) :
    ∃ e : Lift f a, e.point = SSet.toTopSimplexMap x z ∧
      e.steps = chartSteps (chain f x) χ z := by
  have key : ∀ D : StepDatum A, pointData f (SSet.toTopSimplexMap x z) = D →
      ∀ ψ : a ⟶ D.1, ∃ e : Lift f a, e.point = SSet.toTopSimplexMap x z ∧
        e.steps = datumSteps D ψ := by
    rintro D rfl ψ
    exact ⟨⟨_, ψ⟩, rfl, rfl⟩
  obtain ⟨e, hp, hs⟩ := key (simplexData (chain f x) z) (pointData_toTopSimplexMap f x z)
    (χ ≫ (chain f x).map (homOfLE (Fin.zero_le (stepIndex z lastTime))))
  exact ⟨e, hp, hs.trans (datumSteps_simplexData _ χ z)⟩

/-- A lift of a point of a simplex is given by a morphism to the first object. -/
theorem exists_chartSteps_eq {n : SimplexCategory} (x : X.obj (op n))
    (z : stdSimplex ℝ (Fin (n.len + 1))) (e : Lift f a)
    (he : e.point = SSet.toTopSimplexMap x z) :
    ∃ χ, e.steps = chartSteps (chain f x) χ z := by
  have key : ∀ (p : SSet.toTop.obj X) (D : StepDatum A), pointData f p = D →
      ∀ ψ : a ⟶ (pointData f p).1, ∃ ψ' : a ⟶ D.1,
        datumSteps (pointData f p) ψ = datumSteps D ψ' := by
    rintro p D rfl ψ
    exact ⟨ψ, rfl⟩
  obtain ⟨ψ', h⟩ := key e.point (simplexData (chain f x) z) ((congrArg (pointData f) he).trans
    (pointData_toTopSimplexMap f x z)) e.hom
  refine ⟨ψ' ≫ Groupoid.inv ((chain f x).map (homOfLE (Fin.zero_le (stepIndex z lastTime)))),
    h.trans (Eq.trans (congrArg (datumSteps _) ?_) (datumSteps_simplexData (chain f x) _ z))⟩
  have key' : ∀ {y w : A} (q : y ⟶ w) (ψ : a ⟶ w), ψ = (ψ ≫ Groupoid.inv q) ≫ q := by
    simp [Groupoid.inv_eq_inv]
  exact key' _ _

/-- The morphism of the data of a point at the last time is an identity. -/
theorem pointData_lastTime (p : SSet.toTop.obj X) :
    (pointData f p).2 lastTime = ⟨(pointData f p).1, 𝟙 _⟩ := by
  obtain ⟨n, x, z, rfl⟩ := SSet.exists_toTopSimplexMap_eq p
  rw [pointData_toTopSimplexMap]
  refine Sigma.ext rfl (heq_of_eq ?_)
  have key : ∀ {m : ℕ} (c : ComposableArrows A m) (k : Fin (m + 1)) (h : k ≤ k),
      Groupoid.inv (c.map (homOfLE h)) = 𝟙 (c.obj k) := fun c k h => by
    simp [Groupoid.inv_eq_inv]
  exact key _ _ _

/-- The value of the step function of a lift at the last time is its morphism. -/
theorem Lift.steps_lastTime (e : Lift f a) :
    e.steps.val lastTime = ⟨endObj f e.point, e.hom⟩ :=
  (congrArg (fun w : Σ b : A, endObj f e.point ⟶ b => (⟨w.1, e.hom ≫ w.2⟩ : Σ b : A, a ⟶ b))
    (pointData_lastTime e.point)).trans
      (Sigma.ext rfl (heq_of_eq (Category.comp_id e.hom)))

/-- Lifts of one point with one morphism are equal. -/
theorem Lift.eq_of_sigma_eq {e e' : Lift f a} (hp : e.point = e'.point)
    (h : (⟨endObj f e.point, e.hom⟩ : Σ b : A, a ⟶ b) = ⟨endObj f e'.point, e'.hom⟩) :
    e = e' :=
  Lift.ext hp (Sigma.mk.inj_iff.1 h).2

/-- A morphism `b ⟶ a` carries lifts from `a` to lifts from `b`. -/
def Lift.translate {b : A} (χ : b ⟶ a) (e : Lift f a) : Lift f b :=
  ⟨e.point, χ ≫ e.hom⟩

/-- Translation does not increase the distance of step functions. -/
theorem edist_translate_le {b : A} (χ : b ⟶ a) (e e' : Lift f a) :
    edist (e.translate χ).steps (e'.translate χ).steps ≤ edist e.steps e'.steps := by
  have h : ∀ e : Lift f a, (e.translate χ).steps =
      ⟨(fun w => ⟨w.1, χ ≫ w.2⟩) ∘ e.steps.val⟩ := fun e =>
    StepFunction.ext (funext fun t => Sigma.ext rfl (heq_of_eq (Category.assoc χ _ _)))
  rw [h, h]
  exact edist_comp_le _ _ _

/-- Translation is continuous. -/
theorem continuous_translate {b : A} (χ : b ⟶ a) :
    Continuous (Lift.translate χ : Lift f a → Lift f b) := by
  have h : ∀ e : Lift f a, (e.translate χ).steps =
      ⟨(fun w => ⟨w.1, χ ≫ w.2⟩) ∘ e.steps.val⟩ := fun e =>
    StepFunction.ext (funext fun t => Sigma.ext rfl (heq_of_eq (Category.assoc χ _ _)))
  refine continuous_induced_rng.2 (continuous_point.prodMk ?_)
  have hl : LipschitzWith 1 fun s : StepFunction (Σ c : A, a ⟶ c) =>
      (⟨(fun w => ⟨w.1, χ ≫ w.2⟩) ∘ s.val⟩ : StepFunction (Σ c : A, b ⟶ c)) := fun s s' => by
    simpa using edist_comp_le (fun w : Σ c : A, a ⟶ c => (⟨w.1, χ ≫ w.2⟩ : Σ c : A, b ⟶ c)) s s'
  exact (hl.continuous.comp continuous_steps).congr fun e => (h e).symm

variable (f a)

/-- The points near a point `p`: those with a lift from the last object of `p` whose step
function is within a quarter of that of the identity at `p`. -/
def ballAt (p : SSet.toTop.obj X) : Set (SSet.toTop.obj X) :=
  {q | ∃ e : Lift f (endObj f p), e.point = q ∧
    edist (Lift.steps (⟨p, 𝟙 _⟩ : Lift f (endObj f p))) e.steps < 1 / 4}

variable {f a}

/-- A set of points given by an open condition on a lift near a step function is open. -/
theorem isOpen_lifts (s : StepFunction (Σ b : A, a ⟶ b))
    {O : Set (StepFunction (Σ b : A, a ⟶ b))} (hO : IsOpen O) :
    IsOpen {q | ∃ e : Lift f a, e.point = q ∧ edist s e.steps < 1 / 4 ∧ e.steps ∈ O} := by
  refine isOpen_of_forall_preimage _ fun n x => ?_
  have hball : IsOpen {s' : StepFunction (Σ b : A, a ⟶ b) | edist s s' < 1 / 4} :=
    isOpen_lt (continuous_const.edist continuous_id) continuous_const
  let c : ComposableArrows A n.len := chain f x
  have heq : SSet.toTopSimplexMap x ⁻¹'
      {q | ∃ e : Lift f a, e.point = q ∧ edist s e.steps < 1 / 4 ∧ e.steps ∈ O} =
        ⋃ χ : a ⟶ c.obj 0, chartSteps c χ ⁻¹' ({s' | edist s s' < 1 / 4} ∩ O) := by
    refine Set.ext fun z => ⟨?_, fun hz => ?_⟩
    · rintro ⟨e, hp, hd, hm⟩
      obtain ⟨χ, hχ⟩ := exists_chartSteps_eq x z e hp
      exact mem_iUnion.2 ⟨χ, hχ ▸ hd, hχ ▸ hm⟩
    · obtain ⟨χ, hd, hm⟩ := mem_iUnion.1 hz
      obtain ⟨e, hp, hs⟩ := exists_lift_chartSteps x χ z
      exact ⟨e, hp, hs.symm ▸ hd, hs.symm ▸ hm⟩
  rw [heq]
  exact isOpen_iUnion fun χ =>
    (hball.inter hO).preimage (continuous_stepFunction fun i : Fin (n.len + 1) =>
      (⟨c.obj i, χ ≫ c.map (homOfLE (Fin.zero_le i))⟩ : Σ b : A, a ⟶ b))

/-- The points near a point form an open set. -/
theorem isOpen_ballAt (p : SSet.toTop.obj X) : IsOpen (ballAt f p) := by
  simpa [ballAt] using isOpen_lifts (f := f) (Lift.steps (⟨p, 𝟙 _⟩ : Lift f (endObj f p)))
    isOpen_univ

/-- Over a point near `p` each morphism to the last object of `p` has a close lift. -/
theorem exists_close {p q : SSet.toTop.obj X} (hq : q ∈ ballAt f p) (ψ : a ⟶ endObj f p) :
    ∃ e : Lift f a, e.point = q ∧
      edist (Lift.steps (⟨p, ψ⟩ : Lift f a)) e.steps < 1 / 4 := by
  obtain ⟨e, hp, hd⟩ := hq
  have h := (edist_translate_le ψ ⟨p, 𝟙 _⟩ e).trans_lt hd
  refine ⟨e.translate ψ, hp, ?_⟩
  simpa only [Lift.translate, Category.comp_id] using h

/-- A lift over a point near `p` is close to that of a morphism to the last object of `p`. -/
theorem exists_close_hom {p : SSet.toTop.obj X} (e : Lift f a) (he : e.point ∈ ballAt f p) :
    ∃ ψ : a ⟶ endObj f p, edist (Lift.steps (⟨p, ψ⟩ : Lift f a)) e.steps < 1 / 4 := by
  obtain ⟨e₀, hp, hd⟩ := he
  obtain ⟨q, g⟩ := e₀
  obtain ⟨q', ψ'⟩ := e
  obtain rfl : q = q' := hp
  refine ⟨ψ' ≫ Groupoid.inv g, ?_⟩
  have h := (edist_translate_le (ψ' ≫ Groupoid.inv g) ⟨p, 𝟙 _⟩ ⟨q, g⟩).trans_lt hd
  simpa only [Lift.translate, Category.comp_id, Category.assoc, Groupoid.inv_comp] using h

variable (f a)

/-- The points with a morphism from `a` to their last object cover the realisation. -/
theorem isCoveringMap_point : IsCoveringMap (Lift.point : Lift f a → SSet.toTop.obj X) := by
  intro p
  let : TopologicalSpace (a ⟶ endObj f p) := ⊥
  have : DiscreteTopology (a ⟶ endObj f p) := ⟨rfl⟩
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := a ⟶ endObj f p) ⟨inferInstance,
    ballAt f p, (⟨⟨p, 𝟙 _⟩, rfl, by simp⟩ : p ∈ ballAt f p), isOpen_ballAt p,
    (isOpen_ballAt p).preimage continuous_point, ?_, ?_⟩
  · let fwd : Lift.point ⁻¹' ballAt f p → ballAt f p × (a ⟶ endObj f p) := fun e =>
      (⟨e.1.point, e.2⟩, (exists_close_hom e.1 e.2).choose)
    let bwd : ballAt f p × (a ⟶ endObj f p) → Lift.point ⁻¹' ballAt f p := fun w =>
      ⟨(exists_close w.1.2 w.2).choose, by
        change (exists_close w.1.2 w.2).choose.point ∈ ballAt f p
        rw [(exists_close w.1.2 w.2).choose_spec.1]
        exact w.1.2⟩
    refine
      { toFun := fwd
        invFun := bwd
        left_inv := fun e => Subtype.ext ?_
        right_inv := fun w => ?_
        continuous_toFun := ?_
        continuous_invFun := ?_ }
    · exact Lift.eq_of_close (exists_close (fwd e).1.2 (fwd e).2).choose_spec.1
        (exists_close (fwd e).1.2 (fwd e).2).choose_spec.2
        (exists_close_hom e.1 e.2).choose_spec
    · refine Prod.ext (Subtype.ext (exists_close w.1.2 w.2).choose_spec.1) ?_
      have hψ : (⟨p, (fwd (bwd w)).2⟩ : Lift f a) = ⟨p, w.2⟩ :=
        Lift.eq_of_close rfl (s := (bwd w).1.steps)
          ((edist_comm _ _).trans_lt (exists_close_hom (bwd w).1 (bwd w).2).choose_spec)
          ((edist_comm _ _).trans_lt (exists_close w.1.2 w.2).choose_spec.2)
      exact eq_of_heq (Lift.mk.inj hψ).2
    · refine ((continuous_point.comp continuous_subtype_val).subtype_mk _).prodMk
        (continuous_discrete_rng.2 fun ψ => ?_)
      have heq : (fun e => (exists_close_hom e.1 e.2).choose) ⁻¹' {ψ} =
          {e : Lift.point ⁻¹' ballAt f p |
            edist (Lift.steps (⟨p, ψ⟩ : Lift f a)) e.1.steps < 1 / 4} := by
        refine Set.ext fun e => ⟨fun h => ?_, fun h => ?_⟩
        · obtain rfl : _ = ψ := h
          exact (exists_close_hom e.1 e.2).choose_spec
        · have hψ : (⟨p, (exists_close_hom e.1 e.2).choose⟩ : Lift f a) = ⟨p, ψ⟩ :=
            Lift.eq_of_close rfl (s := e.1.steps)
              ((edist_comm _ _).trans_lt (exists_close_hom e.1 e.2).choose_spec)
              ((edist_comm _ _).trans_lt h)
          exact eq_of_heq (Lift.mk.inj hψ).2
      rw [heq]
      exact isOpen_lt (continuous_const.edist (continuous_steps.comp continuous_subtype_val))
        continuous_const
    · refine Continuous.subtype_mk (continuous_induced_rng.2 ?_) _
      refine continuous_prod_of_discrete_right.2 fun ψ => ?_
      refine (continuous_subtype_val.congr fun q =>
        (exists_close q.2 ψ).choose_spec.1.symm).prodMk (continuous_def.2 fun O hO => ?_)
      have heq : (fun q : ballAt f p => (exists_close q.2 ψ).choose.steps) ⁻¹' O =
          Subtype.val ⁻¹' {q | ∃ e : Lift f a, e.point = q ∧
            edist (Lift.steps (⟨p, ψ⟩ : Lift f a)) e.steps < 1 / 4 ∧ e.steps ∈ O} := by
        refine Set.ext fun q => ⟨fun h => ?_, fun h => ?_⟩
        · exact ⟨_, (exists_close q.2 ψ).choose_spec.1, (exists_close q.2 ψ).choose_spec.2, h⟩
        · obtain ⟨e, hp, hd, hm⟩ := h
          obtain rfl := Lift.eq_of_close (hp.trans (exists_close q.2 ψ).choose_spec.1.symm) hd
            (exists_close q.2 ψ).choose_spec.2
          exact hm
      rw [heq]
      exact (isOpen_lifts _ hO).preimage continuous_subtype_val
  · exact fun _ => rfl

/-- The lift that monodromy along a path class reaches from the identity. -/
def transportLift {p q : SSet.toTop.obj X} (γ : Path.Homotopic.Quotient p q) :
    Lift f (endObj f p) :=
  ((isCoveringMap_point f (endObj f p)).monodromy γ ⟨⟨p, 𝟙 _⟩, rfl⟩).1

/-- The reached lift lies over the end of the path. -/
theorem point_transportLift {p q : SSet.toTop.obj X} (γ : Path.Homotopic.Quotient p q) :
    (transportLift f γ).point = q :=
  ((isCoveringMap_point f (endObj f p)).monodromy γ ⟨⟨p, 𝟙 _⟩, rfl⟩).2

/-- The morphism along a path class. -/
def transport {p q : SSet.toTop.obj X} (γ : Path.Homotopic.Quotient p q) :
    endObj f p ⟶ endObj f q :=
  (transportLift f γ).hom ≫ eqToHom (congrArg (endObj f) (point_transportLift f γ))

/-- The reached lift is that of the morphism along the path. -/
theorem transportLift_eq {p q : SSet.toTop.obj X} (γ : Path.Homotopic.Quotient p q) :
    transportLift f γ = ⟨q, transport f γ⟩ := by
  have key : ∀ (e : Lift f (endObj f p)) (h : e.point = q),
      e = ⟨q, e.hom ≫ eqToHom (congrArg (endObj f) h)⟩ := by
    rintro e rfl
    simp
  exact key _ (point_transportLift f γ)

/-- Monodromy commutes with translation. -/
theorem monodromy_translate {b : A} (χ : b ⟶ a) {p q : SSet.toTop.obj X}
    (γ : Path.Homotopic.Quotient p q) (e : Lift.point ⁻¹' {p}) :
    ((isCoveringMap_point f b).monodromy γ ⟨(e : Lift f a).translate χ, e.2⟩).1 =
      ((isCoveringMap_point f a).monodromy γ e).1.translate χ := by
  obtain ⟨γ⟩ := γ
  have h : (⟨Lift.translate χ, continuous_translate χ⟩ : C(Lift f a, Lift f b)).comp
      ((isCoveringMap_point f a).liftPath γ e (γ.source.trans e.2.symm)) =
        (isCoveringMap_point f b).liftPath γ ((e : Lift f a).translate χ)
          (γ.source.trans e.2.symm) :=
    ((isCoveringMap_point f b).eq_liftPath_iff' _).2
      ⟨funext fun t => congrFun ((isCoveringMap_point f a).liftPath_lifts γ e
        (γ.source.trans e.2.symm)) t,
        congrArg (Lift.translate χ) ((isCoveringMap_point f a).liftPath_zero γ e
          (γ.source.trans e.2.symm))⟩
  exact congrArg (fun g : C(unitInterval, Lift f b) => g 1) h.symm

/-- Monodromy of a map to the nerve of a groupoid: a functor from the fundamental groupoid of the
realisation. -/
def monodromyFunctor : FundamentalGroupoid (SSet.toTop.obj X) ⥤ A where
  obj p := endObj f p.as
  map γ := transport f γ
  map_id p := by
    have h : transportLift f (Path.Homotopic.Quotient.refl p.as) = ⟨p.as, 𝟙 _⟩ :=
      congrArg (fun g => (g ⟨⟨p.as, 𝟙 _⟩, rfl⟩).1)
        (isCoveringMap_point f (endObj f p.as)).monodromy_refl
    exact eq_of_heq (Lift.mk.inj ((transportLift_eq f _).symm.trans h)).2
  map_comp {p q r} γ γ' := by
    have h : transportLift f (γ.trans γ') = (transportLift f γ').translate (transport f γ) := by
      refine Eq.trans (congrArg Subtype.val ((isCoveringMap_point f
        (endObj f p.as)).monodromy_trans_apply γ γ' ⟨⟨p.as, 𝟙 _⟩, rfl⟩)) ?_
      refine Eq.trans (congrArg (fun e =>
        ((isCoveringMap_point f (endObj f p.as)).monodromy γ' e).1) (Subtype.ext ?_))
        (monodromy_translate f (endObj f q.as) (transport f γ) γ' ⟨⟨q.as, 𝟙 _⟩, rfl⟩)
      exact (transportLift_eq f γ).trans
        (Lift.ext rfl (heq_of_eq (Category.comp_id _).symm))
    rw [transportLift_eq f γ', transportLift_eq f (γ.trans γ')] at h
    exact eq_of_heq (Lift.mk.inj h).2

open Simplicial

/-- The straight path along an edge, in the topological simplex. -/
def intervalPath : Path (stdSimplex.vertex (0 : Fin 2) : stdSimplex ℝ (Fin 2))
    (stdSimplex.vertex 1) where
  toFun t := stdSimplexHomeomorphUnitInterval.symm t
  continuous_toFun := stdSimplexHomeomorphUnitInterval.symm.continuous
  source' := stdSimplexHomeomorphUnitInterval.symm_apply_eq.2 (Subtype.ext (by
    simp [stdSimplexHomeomorphUnitInterval, stdSimplexEquivIcc]))
  target' := stdSimplexHomeomorphUnitInterval.symm_apply_eq.2 (Subtype.ext (by
    simp [stdSimplexHomeomorphUnitInterval, stdSimplexEquivIcc]))

/-- The end points of the straight path are the points at the faces of an edge. -/
theorem toTopSimplexMap_vertex (s : X _⦋1⦌) (i : Fin 2) :
    SSet.toTopSimplexMap s (stdSimplex.vertex i) = X.toTopVertex (HigherCat.vertex s i) := by
  rw [SSet.toTopVertex_vertex]
  refine congrArg _ ?_
  rw [Subsingleton.elim (default : stdSimplex ℝ (Fin (⦋0⦌.len + 1))) (stdSimplex.vertex 0),
    stdSimplex.map_vertex]
  rfl

/-- The path in the realisation along an edge, between the points at its ends. -/
def edgePath (s : X _⦋1⦌) :
    Path (X.toTopVertex (HigherCat.vertex s 0)) (X.toTopVertex (HigherCat.vertex s 1)) :=
  (intervalPath.map (SSet.toTopSimplexMap s).continuous).cast
    (toTopSimplexMap_vertex s 0).symm (toTopSimplexMap_vertex s 1).symm

/-- The object of the last step at a vertex is the value of the map there. -/
theorem endObj_vertex {n : SimplexCategory} (x : X.obj (op n)) (i : Fin (n.len + 1)) :
    endObj f (SSet.toTopSimplexMap x (stdSimplex.vertex i)) =
      (f.app (op n) x : ComposableArrows A n.len).obj i := by
  rw [endObj, pointData_toTopSimplexMap]
  exact congrArg (f.app (op n) x : ComposableArrows A n.len).obj (stepIndex_vertex i lastTime)

/-- Along the straight path of an edge monodromy is the value of the map on the edge. -/
theorem monodromyFunctor_map_edgePath (s : X _⦋1⦌) :
    ∃ h₀ h₁, (monodromyFunctor f).map (X := ⟨X.toTopVertex (HigherCat.vertex s 0)⟩)
        (Y := ⟨X.toTopVertex (HigherCat.vertex s 1)⟩) (Path.Homotopic.Quotient.mk (edgePath s)) =
      eqToHom h₀ ≫ (f.app (op ⦋1⦌) s : ComposableArrows A 1).hom ≫ eqToHom h₁ := by
  let c : ComposableArrows A 1 := f.app (op ⦋1⦌) s
  let p := X.toTopVertex (HigherCat.vertex s 0)
  let q := X.toTopVertex (HigherCat.vertex s 1)
  have hp : SSet.toTopSimplexMap s (stdSimplex.vertex 0) = p := toTopSimplexMap_vertex s 0
  have hq : SSet.toTopSimplexMap s (stdSimplex.vertex 1) = q := toTopSimplexMap_vertex s 1
  have h₀ : endObj f p = c.obj 0 := hp ▸ endObj_vertex f s 0
  have h₁ : c.obj 1 = endObj f q := hq ▸ (endObj_vertex f s 1).symm
  refine ⟨h₀, h₁, ?_⟩
  choose lift hlift using fun z => exists_lift_chartSteps s (eqToHom h₀) z
  have hcont : Continuous lift := continuous_induced_rng.2
    (((SSet.toTopSimplexMap s).continuous.congr fun z => (hlift z).1.symm).prodMk
      ((continuous_stepFunction fun i : Fin 2 =>
        (⟨c.obj i, eqToHom h₀ ≫ c.map (homOfLE (Fin.zero_le i))⟩ :
          Σ b : A, endObj f p ⟶ b)).congr fun z => (hlift z).2.symm))
  have sigma_eq : ∀ {a b b' : A} (φ : a ⟶ b) (h : b = b'),
      (⟨b', φ ≫ eqToHom h⟩ : Σ b : A, a ⟶ b) = ⟨b, φ⟩ := by
    rintro _ _ _ φ rfl
    simp
  have hval : ∀ i, (⟨endObj f (lift (stdSimplex.vertex i)).point,
      (lift (stdSimplex.vertex i)).hom⟩ : Σ b : A, endObj f p ⟶ b) =
        ⟨c.obj i, eqToHom h₀ ≫ c.map (homOfLE (Fin.zero_le i))⟩ := fun i =>
    ((lift _).steps_lastTime.symm.trans (congrArg (fun S => S.val lastTime) (hlift _).2)).trans
      (congrArg (fun j : Fin 2 =>
        (⟨c.obj j, eqToHom h₀ ≫ c.map (homOfLE (Fin.zero_le j))⟩ : Σ b : A, endObj f p ⟶ b))
          (stepIndex_vertex i lastTime))
  have hstart : lift (stdSimplex.vertex 0) = ⟨p, 𝟙 _⟩ := by
    refine Lift.eq_of_sigma_eq ((hlift _).1.trans hp) ((hval 0).trans ?_)
    refine Eq.trans ?_ (sigma_eq (𝟙 (endObj f p)) h₀)
    simp
  let γ : Path p q := edgePath s
  let Γ : C(unitInterval, Lift f (endObj f p)) := ⟨fun t => lift (intervalPath t),
    hcont.comp intervalPath.continuous⟩
  have hΓ : Γ = (isCoveringMap_point f (endObj f p)).liftPath γ ⟨p, 𝟙 _⟩ γ.source :=
    ((isCoveringMap_point f (endObj f p)).eq_liftPath_iff' _).2
      ⟨funext fun t => (hlift (intervalPath t)).1,
        (congrArg lift intervalPath.source).trans hstart⟩
  have hend : lift (stdSimplex.vertex 1) = ⟨q, transport f (Path.Homotopic.Quotient.mk γ)⟩ := by
    rw [← transportLift_eq]
    exact (congrArg lift intervalPath.target.symm).trans
      (congrArg (fun g : C(unitInterval, Lift f (endObj f p)) => g 1) hΓ)
  have h : (⟨endObj f q, transport f (Path.Homotopic.Quotient.mk γ)⟩ :
      Σ b : A, endObj f p ⟶ b) = ⟨endObj f q, (eqToHom h₀ ≫ c.hom) ≫ eqToHom h₁⟩ :=
    ((congrArg (fun e : Lift f (endObj f p) =>
      (⟨endObj f e.point, e.hom⟩ : Σ b : A, endObj f p ⟶ b)) hend).symm.trans (hval 1)).trans
        (sigma_eq _ h₁).symm
  exact (eq_of_heq (Sigma.mk.inj_iff.1 h).2).trans (Category.assoc _ _ _)

end CobordismGeneral.Monodromy
