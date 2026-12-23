import Canon.Lemmas.ComplementaryLemmas.OperadHomotopy.LineSum
import Mathlib.GroupTheory.EckmannHilton
import Mathlib.Topology.Homotopy.HSpaces

/-!
# Homotopy classes of maps to the spaces of a spectrum

For a spectrum `X`, a subspace `V` of the universe and a space `Y` the homotopy classes of maps
`Y → X(V)` form an abelian group, the cohomology of `Y` with coefficients in `X` in the degree
`dim V`. Two classes are added by adding the values of the maps along a line orthogonal to `V`. The
sum does not depend on the line, by the argument of Eckmann and Hilton.

## Main definitions

* `ComplementaryLemmas.SpaceClasses`: the homotopy classes.
* `ComplementaryLemmas.SpaceClasses.addCommGroup`: the group structure.

## Main results

* `ComplementaryLemmas.SpaceClasses.mk_add_mk`: every line gives this sum.
-/

universe u v w

open CategoryTheory CoordinateFree OnePoint Topology unitInterval

noncomputable section

namespace ComplementaryLemmas

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {V W : (IndexingSet.univ : IndexingSet U)}

namespace LineStep

/-- The line through a nonzero vector orthogonal to `V`. -/
def ofVector (V : (IndexingSet.univ : IndexingSet U)) {a : U} (ha : a ≠ 0) (hV : a ∈ V.1ᗮ) :
    LineStep V ⟨Submodule.span ℝ {a} ⊔ V.1,
      have : FiniteDimensional ℝ V.1 := V.2
      (inferInstance : FiniteDimensional ℝ ↥(Submodule.span ℝ {a} ⊔ V.1))⟩ where
  le := le_sup_right
  equiv := ((LinearEquiv.toSpanNonzeroSingleton ℝ U a ha).trans (LinearEquiv.ofEq _ _ (by
    rw [sup_inf_assoc_of_le _ ((Submodule.span_singleton_le_iff_mem _ _).2 hV),
      Submodule.inf_orthogonal_eq_bot, sup_bot_eq]))).toContinuousLinearEquiv

/-- The coordinate of the line through `a`. -/
theorem equiv_ofVector {a : U} (ha : a ≠ 0) (hV : a ∈ V.1ᗮ) (r : ℝ) :
    ((ofVector V ha hV).equiv r : U) = r • a :=
  rfl

/-- There is a nonzero vector orthogonal to `V`. -/
theorem exists_mem_orthogonal [IsUniverse U] (V : (IndexingSet.univ : IndexingSet U)) :
    ∃ a ∈ V.1ᗮ, a ≠ 0 := by
  have : FiniteDimensional ℝ V.1 := V.2
  by_contra! h
  have hV : V.1 = ⊤ := Submodule.orthogonal_eq_bot_iff.1 ((Submodule.eq_bot_iff _).2 h)
  have h' : Module.rank ℝ V.1 < Cardinal.aleph0 := Module.rank_lt_aleph0 ℝ V.1
  rw [hV, rank_top, IsUniverse.rank_eq_aleph0] at h'
  exact h'.false

section Homotopies

variable (L : LineStep V W) (X : Spectrum.{u, v} (IndexingSet.univ : IndexingSet U))

/-- The loop of the base point is constant. -/
theorem loopHomeomorph_base : L.loopHomeomorph X (X.obj.base V) = Path.refl (X.obj.base W) :=
  Path.ext (funext fun _ => X.obj.structureMap_base _ _ _ _)

/-- The negative of a point of `X(V)`: its loop is reversed. -/
def neg : C(X.obj.space V, X.obj.space V) where
  toFun x := (L.loopHomeomorph X).symm (L.loopHomeomorph X x).symm
  continuous_toFun := (L.loopHomeomorph X).symm.continuous.comp
    (Path.continuous_symm.comp (L.loopHomeomorph X).continuous)

/-- A homotopy between continuous operations on the loops gives one between maps to `X(V)`. -/
theorem homotopic_of_loops {f g : C(X.obj.space V, X.obj.space V)}
    (F : I × Path (X.obj.base W) (X.obj.base W) → Path (X.obj.base W) (X.obj.base W))
    (hF : Continuous F) (h₀ : ∀ x, L.loopHomeomorph X (f x) = F (0, L.loopHomeomorph X x))
    (h₁ : ∀ x, L.loopHomeomorph X (g x) = F (1, L.loopHomeomorph X x)) : f.Homotopic g :=
  ⟨{ toFun := fun p => (L.loopHomeomorph X).symm (F (p.1, L.loopHomeomorph X p.2))
     continuous_toFun := (L.loopHomeomorph X).symm.continuous.comp
      (hF.comp (continuous_id.prodMap (L.loopHomeomorph X).continuous))
     map_zero_left := fun x => by rw [← h₀, Homeomorph.symm_apply_apply]
     map_one_left := fun x => by rw [← h₁, Homeomorph.symm_apply_apply] }⟩

/-- The base point is a unit on the left, up to homotopy. -/
theorem homotopic_base_sum : ((L.sum X).comp ((ContinuousMap.const _ (X.obj.base V)).prodMk
    (ContinuousMap.id _))).Homotopic (ContinuousMap.id _) :=
  L.homotopic_of_loops X _ Path.continuous_delayReflLeft
    (fun x => (L.loopHomeomorph_sum X _ x).trans (by
      rw [ContinuousMap.const_apply, loopHomeomorph_base, Path.delayReflLeft_zero]))
    fun _ => (Path.delayReflLeft_one _).symm

/-- The base point is a unit on the right, up to homotopy. -/
theorem homotopic_sum_base : ((L.sum X).comp ((ContinuousMap.id _).prodMk
    (ContinuousMap.const _ (X.obj.base V)))).Homotopic (ContinuousMap.id _) :=
  L.homotopic_of_loops X _ Path.continuous_delayReflRight
    (fun x => (L.loopHomeomorph_sum X x _).trans (by
      rw [ContinuousMap.const_apply, loopHomeomorph_base, Path.delayReflRight_zero]))
    fun _ => (Path.delayReflRight_one _).symm

/-- The sum of the negative of a point and the point is the base point, up to homotopy. -/
theorem homotopic_neg_sum : (ContinuousMap.const _ (X.obj.base V)).Homotopic
    ((L.sum X).comp ((L.neg X).prodMk (ContinuousMap.id _))) := by
  refine L.homotopic_of_loops X (fun p => (Path.Homotopy.reflTransSymm p.2.symm).eval p.1) ?_
    (fun x => ?_) fun x => ?_
  · refine Path.continuous_uncurry_iff.1 ?_
    have h : Continuous fun p : (I × Path (X.obj.base W) (X.obj.base W)) × I =>
        (⟨Path.Homotopy.reflTransSymmAux (p.1.1, p.2),
          Path.Homotopy.reflTransSymmAux_mem_I _⟩ : I) := by fun_prop
    exact (Path.continuous_symm.comp (continuous_snd.comp continuous_fst)).eval h
  · rw [ContinuousMap.const_apply, loopHomeomorph_base, Path.Homotopy.eval_zero]
  · rw [Path.Homotopy.eval_one, Path.symm_symm]
    refine (L.loopHomeomorph_sum X _ x).trans (congrArg (fun γ => Path.trans γ _) ?_)
    exact (L.loopHomeomorph X).apply_symm_apply _

end Homotopies

end LineStep

/-- The homotopy classes of maps from a space `Y` to the space `X(V)` of a spectrum `X`. -/
def SpaceClasses (X : Spectrum.{u, v} (IndexingSet.univ : IndexingSet U))
    (V : (IndexingSet.univ : IndexingSet U)) (Y : Type w) [TopologicalSpace Y] : Type (max v w) :=
  Quot fun f g : C(Y, X.obj.space V) => f.Homotopic g

namespace SpaceClasses

variable {X : Spectrum.{u, v} (IndexingSet.univ : IndexingSet U)} {Y : Type w} [TopologicalSpace Y]

/-- The class of a map. -/
def mk (f : C(Y, X.obj.space V)) : SpaceClasses X V Y :=
  Quot.mk _ f

/-- Two maps have the same class if and only if they are homotopic. -/
theorem mk_eq_mk_iff {f g : C(Y, X.obj.space V)} : mk f = mk g ↔ f.Homotopic g :=
  ContinuousMap.Homotopic.equivalence.quot_mk_eq_iff f g

/-- The sum of two classes along a line. -/
def lineAdd (L : LineStep V W) : SpaceClasses X V Y → SpaceClasses X V Y → SpaceClasses X V Y :=
  Quot.map₂ (fun f g => (L.sum X).comp (f.prodMk g))
    (fun _ _ _ h => (ContinuousMap.Homotopic.refl _).comp
      ((ContinuousMap.Homotopic.refl _).prodMk h))
    fun _ _ _ h => (ContinuousMap.Homotopic.refl _).comp (h.prodMk (ContinuousMap.Homotopic.refl _))

/-- The class of the constant map to the base point is neutral for the sum along a line. -/
theorem isUnital_lineAdd (L : LineStep V W) : EckmannHilton.IsUnital
    (lineAdd (X := X) (Y := Y) L) (mk (ContinuousMap.const Y (X.obj.base V))) where
  left_id x := by
    induction x using Quot.ind with | mk f =>
    exact mk_eq_mk_iff.2 ((L.homotopic_base_sum X).comp (ContinuousMap.Homotopic.refl f))
  right_id x := by
    induction x using Quot.ind with | mk f =>
    exact mk_eq_mk_iff.2 ((L.homotopic_sum_base X).comp (ContinuousMap.Homotopic.refl f))

section Interchange

variable {W' : (IndexingSet.univ : IndexingSet U)} (L : LineStep V W)

/-- The sums along orthogonal lines commute with each other. -/
theorem lineAdd_lineAdd {a : U} (ha : a ≠ 0) (hW : a ∈ W.1ᗮ) (x y x' y' : SpaceClasses X V Y) :
    lineAdd (LineStep.ofVector V ha (Submodule.orthogonal_le L.le hW)) (lineAdd L x y)
        (lineAdd L x' y') =
      lineAdd L (lineAdd (LineStep.ofVector V ha (Submodule.orthogonal_le L.le hW)) x x')
        (lineAdd (LineStep.ofVector V ha (Submodule.orthogonal_le L.le hW)) y y') := by
  induction x using Quot.ind with | mk f =>
  induction y using Quot.ind with | mk g =>
  induction x' using Quot.ind with | mk f' =>
  induction y' using Quot.ind with | mk g' =>
  exact congrArg (Quot.mk _) (ContinuousMap.ext fun p => LineStep.sum_sum X
    (LineStep.ofVector V ha (Submodule.orthogonal_le L.le hW)) (LineStep.ofVector W ha hW)
      (fun _ => rfl) _ _ _ _)

/-- The sums along two orthogonal lines are equal. -/
theorem lineAdd_ofVector {a : U} (ha : a ≠ 0) (hW : a ∈ W.1ᗮ) :
    lineAdd (X := X) (Y := Y) (LineStep.ofVector V ha (Submodule.orthogonal_le L.le hW)) =
      lineAdd L :=
  EckmannHilton.mul (isUnital_lineAdd _) (isUnital_lineAdd _) (lineAdd_lineAdd L ha hW)

variable [IsUniverse U]

/-- The sum does not depend on the line. -/
theorem lineAdd_eq (L' : LineStep V W') :
    lineAdd (X := X) (Y := Y) L = lineAdd L' := by
  have : FiniteDimensional ℝ W.1 := W.2
  have : FiniteDimensional ℝ W'.1 := W'.2
  obtain ⟨a, h, ha⟩ := LineStep.exists_mem_orthogonal (U := U)
    ⟨W.1 ⊔ W'.1, (inferInstance : FiniteDimensional ℝ ↥(W.1 ⊔ W'.1))⟩
  rw [← lineAdd_ofVector L ha (Submodule.orthogonal_le le_sup_left h),
    ← lineAdd_ofVector L' ha (Submodule.orthogonal_le le_sup_right h)]

end Interchange

/-- The class of the constant map to the base point. -/
instance : Zero (SpaceClasses X V Y) :=
  ⟨mk (ContinuousMap.const Y (X.obj.base V))⟩

/-- The class zero. -/
theorem zero_eq : (0 : SpaceClasses X V Y) = mk (ContinuousMap.const Y (X.obj.base V)) :=
  rfl

variable [IsUniverse U]

variable (V) in
/-- A line orthogonal to `V`. -/
def someLine : Σ W, LineStep V W :=
  ⟨_, LineStep.ofVector V (LineStep.exists_mem_orthogonal V).choose_spec.2
    (LineStep.exists_mem_orthogonal V).choose_spec.1⟩

/-- The sum of classes along some line. -/
instance : Add (SpaceClasses X V Y) :=
  ⟨lineAdd (someLine V).2⟩

/-- The negative of a class along some line. -/
instance : Neg (SpaceClasses X V Y) :=
  ⟨Quot.map (fun f => ((someLine V).2.neg X).comp f) fun _ _ h =>
    (ContinuousMap.Homotopic.refl _).comp h⟩

/-- The homotopy classes of maps `Y → X(V)` are an abelian group. -/
instance addCommGroup : AddCommGroup (SpaceClasses X V Y) :=
  have hW := LineStep.exists_mem_orthogonal (someLine V).1
  have hd := lineAdd_lineAdd (X := X) (Y := Y) (someLine V).2 hW.choose_spec.2 hW.choose_spec.1
  { nsmul := nsmulRec
    zsmul := zsmulRec
    add_assoc := (EckmannHilton.mul_assoc (isUnital_lineAdd _) (isUnital_lineAdd _) hd).assoc
    add_comm := (EckmannHilton.mul_comm (isUnital_lineAdd _) (isUnital_lineAdd _) hd).comm
    zero_add := (isUnital_lineAdd _).left_id
    add_zero := (isUnital_lineAdd _).right_id
    neg_add_cancel := fun x => by
      induction x using Quot.ind with | mk f =>
      exact (mk_eq_mk_iff.2 (((someLine V).2.homotopic_neg_sum X).comp
        (ContinuousMap.Homotopic.refl f))).symm }

/-- The sum of two classes is the class of the sum of the maps along any line. -/
theorem mk_add_mk (L : LineStep V W) (f g : C(Y, X.obj.space V)) :
    mk f + mk g = mk ((L.sum X).comp (f.prodMk g)) :=
  congrFun (congrFun (lineAdd_eq (someLine V).2 L) (mk f)) (mk g)

variable {Y' : Type*} [TopologicalSpace Y']
  {X' : Spectrum.{u, v} (IndexingSet.univ : IndexingSet U)}

/-- Composition with a map `Y' → Y`. -/
def comap (g : C(Y', Y)) : SpaceClasses X V Y →+ SpaceClasses X V Y' where
  toFun := Quot.map (fun f => f.comp g) fun _ _ h => h.comp (ContinuousMap.Homotopic.refl g)
  map_zero' := rfl
  map_add' x y := by
    induction x using Quot.ind with | mk f =>
    induction y using Quot.ind with | mk f' =>
    exact (congrArg (Quot.map _ _) (mk_add_mk (someLine V).2 f f')).trans
      (mk_add_mk (someLine V).2 (f.comp g) (f'.comp g)).symm

/-- The class of a map goes to the class of its composite with `Y' → Y`. -/
theorem comap_mk (g : C(Y', Y)) (f : C(Y, X.obj.space V)) : comap g (mk f) = mk (f.comp g) :=
  rfl

/-- Composition with a map of spectra. -/
def map (φ : X ⟶ X') : SpaceClasses X V Y →+ SpaceClasses X' V Y where
  toFun := Quot.map (fun f => (φ.hom.map V).comp f) fun _ _ h =>
    (ContinuousMap.Homotopic.refl _).comp h
  map_zero' := congrArg mk (ContinuousMap.ext fun _ => φ.hom.map_base V)
  map_add' x y := by
    induction x using Quot.ind with | mk f =>
    induction y using Quot.ind with | mk g =>
    refine (congrArg (Quot.map _ _) (mk_add_mk (someLine V).2 f g)).trans (Eq.trans ?_
      (mk_add_mk (someLine V).2 ((φ.hom.map V).comp f) ((φ.hom.map V).comp g)).symm)
    exact congrArg mk (ContinuousMap.ext fun s => (someLine V).2.hom_sum φ (f s) (g s))

/-- The class of a map goes to the class of its composite with `X(V) → X'(V)`. -/
theorem map_mk (φ : X ⟶ X') (f : C(Y, X.obj.space V)) :
    map φ (mk f) = mk ((φ.hom.map V).comp f) :=
  rfl

end SpaceClasses

end ComplementaryLemmas
