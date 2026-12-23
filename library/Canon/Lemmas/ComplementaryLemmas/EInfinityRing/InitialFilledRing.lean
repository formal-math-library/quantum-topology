import Canon.AlgebraicTopology.Spectrum.EInfinityRing.FilledRing
import Canon.Lemmas.ComplementaryLemmas.EInfinityRing.Embedded
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.Logic.Small.Basic

/-!
# The initial filled `E∞` ring space

The filled `E∞` ring spaces over an `E∞` ring space `A` have an initial object. Its points are the
values of the formal expressions built from the operations of the two operads and from the chosen
lifts, two expressions being identified if they have the same value in every filled ring.

## Main results

* `ComplementaryLemmas.EInfinityRing.FilledRing.hasInitial`: the initial object exists.
-/

universe u

open scoped Topology Topology.Homotopy unitInterval

open CategoryTheory.Limits

namespace ComplementaryLemmas.EInfinityRing.FilledRing

variable {P : Operad.EInfinityPair.{u}} (A : EInfinityRingSpace P)

/-- `A` itself, with the only possible fillers. -/
def terminal : FilledRing A where
  ring := A
  proj := .id A
  fill _ c _ := c
  fill_boundary _ _ h s := (h s).symm
  proj_fill _ _ _ _ := rfl

/-- Formal expressions in the operations and the fillers of a filled ring over `A`. -/
inductive Expr : Type u
  | add {k : ℕ} (o : P.add.ops k) (x : Fin k → Expr)
  | mul {k : ℕ} (o : P.mul.ops k) (x : Fin k → Expr)
  | fill {n : ℕ} (b : Cube.boundary (Fin n) → Expr) (c : C(I^(Fin n), A.carrier)) (t : I^(Fin n))

variable {A}

/-- The expression `τ` has the value `x E` in every filled ring `E`. -/
inductive Expr.Value : Expr A → (∀ E : FilledRing A, E.ring.carrier) → Prop
  | add {k : ℕ} (o : P.add.ops k) (x : Fin k → Expr A)
      (y : Fin k → ∀ E : FilledRing A, E.ring.carrier)
      (h : ∀ i, Value (x i) (y i)) : Value (.add o x) fun E => E.ring.addAct.act o fun i => y i E
  | mul {k : ℕ} (o : P.mul.ops k) (x : Fin k → Expr A)
      (y : Fin k → ∀ E : FilledRing A, E.ring.carrier)
      (h : ∀ i, Value (x i) (y i)) : Value (.mul o x) fun E => E.ring.mulAct.act o fun i => y i E
  | fill {n : ℕ} (b : Cube.boundary (Fin n) → Expr A) (c : C(I^(Fin n), A.carrier)) (t : I^(Fin n))
      (β : ∀ E : FilledRing A, C(Cube.boundary (Fin n), E.ring.carrier))
      (h : ∀ s, Value (b s) fun E => β E s)
      (hc : ∀ E (s : Cube.boundary (Fin n)), E.proj.toContinuousMap (β E s) = c s) :
      Value (.fill b c t) fun E => E.fill (β E) c (hc E) t

theorem Expr.Value.unique {τ : Expr A} {x y : ∀ E : FilledRing A, E.ring.carrier}
    (hx : Value τ x) (hy : Value τ y) : x = y := by
  induction hx generalizing y with
  | add o x a h ih =>
    cases hy with
    | add _ _ b h' => 
      obtain rfl : a = b := funext fun i => ih i (h' i)
      rfl
  | mul o x a h ih =>
    cases hy with
    | mul _ _ b h' => 
      obtain rfl : a = b := funext fun i => ih i (h' i)
      rfl
  | fill b c t β h hc ih =>
    cases hy with
    | fill _ _ _ β' h' hc' => 
      obtain rfl : β = β' := funext fun E => ContinuousMap.ext fun s => congrFun (ih s (h' s)) E
      rfl

/-- Values lie over the same point of `A` in every filled ring. -/
theorem Expr.Value.proj {τ : Expr A} {x : ∀ E : FilledRing A, E.ring.carrier}
    (hx : Value τ x) (E : FilledRing A) : E.proj.toContinuousMap (x E) = x (terminal A) := by
  induction hx with
  | add o x a h ih => exact (E.proj.isHom_add o _).trans (congrArg _ (funext ih))
  | mul o x a h ih => exact (E.proj.isHom_mul o _).trans (congrArg _ (funext ih))
  | fill b c t β h hc ih => exact E.proj_fill _ _ _ _

variable (A) in
/-- The values of expressions, one in every filled ring. -/
def Values : Type (u + 1) := {x : ∀ E : FilledRing A, E.ring.carrier // ∃ τ : Expr A, τ.Value x}

instance : Small.{u} (Values A) :=
  small_of_injective (β := Expr A) (f := fun x => x.2.choose) fun x y h => Subtype.ext
    (x.2.choose_spec.unique (by
      change x.2.choose = y.2.choose at h
      exact h ▸ y.2.choose_spec))

/-- The value of an expression. -/
noncomputable def Expr.Value.point {τ : Expr A} {x : ∀ E : FilledRing A, E.ring.carrier}
    (h : τ.Value x) : Shrink.{u} (Values A) := equivShrink (Values A) ⟨x, τ, h⟩

/-- The coordinates of a value. -/
noncomputable def coord (E : FilledRing A) (q : Shrink.{u} (Values A)) : E.ring.carrier :=
  ((equivShrink (Values A)).symm q).1 E

theorem coord_point (E : FilledRing A) {τ : Expr A} {x : ∀ E : FilledRing A, E.ring.carrier}
    (h : τ.Value x) : coord E h.point = x E :=
  congrArg (fun y : Values A => y.1 E) (Equiv.symm_apply_apply _ _)

theorem coord_ext {q r : Shrink.{u} (Values A)} (h : ∀ E, coord E q = coord E r) : q = r :=
  (equivShrink (Values A)).symm.injective (Subtype.ext (funext h))

theorem exists_value (q : Shrink.{u} (Values A)) :
    ∃ τ : Expr A, τ.Value fun E => coord E q := ((equivShrink (Values A)).symm q).2

theorem proj_coord (E : FilledRing A) (q : Shrink.{u} (Values A)) :
    E.proj.toContinuousMap (coord E q) = coord (terminal A) q :=
  (exists_value q).choose_spec.proj E

variable (A) in
/-- The ring of values. -/
noncomputable def valueRing : EInfinityRingSpace P :=
  embedded (fun E : FilledRing A => E.ring) coord (fun _ _ => coord_ext)
    (fun o y => (Expr.Value.add o _ _ fun i => (exists_value (y i)).choose_spec).point)
    (fun _ _ E => coord_point E _)
    (fun o y => (Expr.Value.mul o _ _ fun i => (exists_value (y i)).choose_spec).point)
    (fun _ _ E => coord_point E _)

/-- The coordinates are maps of `E∞` ring spaces. -/
noncomputable def coordHom (E : FilledRing A) : EInfinityRingSpace.Hom (valueRing A) E.ring where
  toContinuousMap := ⟨coord E, continuous_iInf_dom (i := E) continuous_induced_dom⟩
  isHom_add o y := coord_point E (.add o _ _ fun i => (exists_value (y i)).choose_spec)
  isHom_mul o y := coord_point E (.mul o _ _ fun i => (exists_value (y i)).choose_spec)

theorem continuous_toValueRing {X : Type*} [TopologicalSpace X] {f : X → (valueRing A).carrier}
    (h : ∀ E, Continuous fun x => coord E (f x)) : Continuous f :=
  continuous_iInf_rng.2 fun E => continuous_induced_rng.2 (h E)

theorem value_fill {n : ℕ} (b : C(Cube.boundary (Fin n), (valueRing A).carrier))
    (c : C(I^(Fin n), A.carrier)) (h : ∀ s, coord (terminal A) (b s) = c s) (t : I^(Fin n)) :
    (Expr.fill (fun s => (exists_value (b s)).choose) c t).Value fun E =>
      E.fill ((coordHom E).toContinuousMap.comp b) c
        (fun s => (proj_coord E (b s)).trans (h s)) t :=
  .fill _ c t (fun E => (coordHom E).toContinuousMap.comp b)
    (fun s => (exists_value (b s)).choose_spec) fun E s => (proj_coord E (b s)).trans (h s)

variable (A) in
/-- The ring of values, with the fillers of all filled rings. -/
noncomputable def values : FilledRing A where
  ring := valueRing A
  proj := coordHom (terminal A)
  fill b c h := ⟨fun t => (value_fill b c h t).point, continuous_toValueRing fun E => by
    simp_rw [coord_point]
    exact ContinuousMap.continuous _⟩
  fill_boundary b c h s := coord_ext fun E =>
    (coord_point E (value_fill b c h s)).trans (E.fill_boundary _ _ _ s)
  proj_fill b c h t := coord_point (terminal A) (value_fill b c h t)

/-- The coordinates are maps of filled rings. -/
noncomputable def fromValues (E : FilledRing A) : values A ⟶ E where
  hom := coordHom E
  proj_hom := proj_coord E
  hom_fill b c h t := coord_point E (value_fill b c h t)

theorem fromValues_unique (E : FilledRing A) (f : values A ⟶ E) : f = fromValues E := by
  have key : ∀ {τ : Expr A} {x : ∀ E : FilledRing A, E.ring.carrier} (h : τ.Value x),
      f.hom.toContinuousMap h.point = x E := by
    intro τ x h
    induction h with
    | add o x a h ih => 
      have : (Expr.Value.add o x a h).point =
          (valueRing A).addAct.act o fun i => (h i).point := 
        coord_ext fun E => by
          rw [coord_point]
          exact (((coordHom E).isHom_add o _).trans
            (congrArg _ (funext fun i => coord_point E (h i)))).symm
      rw [this]
      exact (f.hom.isHom_add o _).trans (congrArg _ (funext ih))
    | mul o x a h ih => 
      have : (Expr.Value.mul o x a h).point =
          (valueRing A).mulAct.act o fun i => (h i).point := 
        coord_ext fun E => by
          rw [coord_point]
          exact (((coordHom E).isHom_mul o _).trans
            (congrArg _ (funext fun i => coord_point E (h i)))).symm
      rw [this]
      exact (f.hom.isHom_mul o _).trans (congrArg _ (funext ih))
    | @fill n b c t β h hc ih => 
      let b' : C(Cube.boundary (Fin n), (valueRing A).carrier) :=
        ⟨fun s => (h s).point, continuous_toValueRing fun E => by
          simp_rw [coord_point]
          exact ContinuousMap.continuous _⟩
      have hb' : ∀ E, (coordHom E).toContinuousMap.comp b' = β E := fun E =>
        ContinuousMap.ext fun s => coord_point E (h s)
      have h' : ∀ s, (values A).proj.toContinuousMap (b' s) = c s := fun s => 
        (coord_point (terminal A) (h s)).trans (hc (terminal A) s)
      have : (Expr.Value.fill b c t β h hc).point = (values A).fill b' c h' t :=
        coord_ext fun E => by
          rw [coord_point]
          refine Eq.trans ?_ (coord_point E (value_fill b' c h' t)).symm
          congr 1
          simp only [hb']
      rw [this]
      refine (f.hom_fill b' c h' t).trans ?_
      have : f.hom.toContinuousMap.comp b' = β E := ContinuousMap.ext ih
      congr 1
      simp only [this]
      rfl
  refine HomOver.ext fun q => ?_
  obtain ⟨⟨x, τ, h⟩, rfl⟩ := (equivShrink (Values A)).surjective q
  exact (key h).trans (coord_point E h).symm

/-- The filled rings over `A` have an initial object. -/
instance hasInitial : HasInitial (FilledRing A) :=
  (IsInitial.ofUniqueHom fromValues fromValues_unique).hasInitial

variable {B : EInfinityRingSpace P} (f : EInfinityRingSpace.Hom A B) (F : FilledRing B)

/-- The pairs of points of `A` and `F` with the same image in `B`. -/
def pullbackSet : Subproduct A F.ring where
  set := {x | f.toContinuousMap x.1 = F.proj.toContinuousMap x.2}
  add_mem c y := (f.isHom_add c _).trans ((congrArg _ (funext fun i => (y i).2)).trans
    (F.proj.isHom_add c _).symm)
  mul_mem c y := (f.isHom_mul c _).trans ((congrArg _ (funext fun i => (y i).2)).trans
    (F.proj.isHom_mul c _).symm)

/-- The pullback of a filled ring over `B` along `f : A → B`. -/
def pullback : FilledRing A where
  ring := (pullbackSet f F).ring
  proj := (pullbackSet f F).fst
  fill b c h :=
    have h' : ∀ s, F.proj.toContinuousMap (((pullbackSet f F).snd.toContinuousMap.comp b) s) =
      f.toContinuousMap.comp c s := fun s => (b s).2.symm.trans (congrArg f.toContinuousMap (h s))
    ⟨fun t => ⟨(c t, F.fill ((pullbackSet f F).snd.toContinuousMap.comp b)
        (f.toContinuousMap.comp c) h' t), (F.proj_fill _ _ h' t).symm⟩,
      Subproduct.continuous_of_coordinates c.continuous (ContinuousMap.continuous _)⟩
  fill_boundary _ _ h s := Subtype.ext (Prod.ext (h s).symm (F.fill_boundary _ _ _ s))
  proj_fill _ _ _ _ := rfl

variable {f F}

/-- The initial filled ring over `A` has exactly one map over `f : A → B` to each filled ring over
`B`. -/
theorem exists_unique_homOver :
    ∃ g : HomOver f (⊥_ (FilledRing A)) F, ∀ h, h = g := by
  let k : ⊥_ (FilledRing A) ⟶ pullback f F := initial.to _
  refine ⟨⟨(pullbackSet f F).snd.comp k.hom, fun x => ?_, fun b c h t => ?_⟩, fun h => ?_⟩
  · exact (k.hom.toContinuousMap x).2.symm.trans (congrArg f.toContinuousMap (k.proj_hom x))
  · exact congrArg (fun x => x.1.2) (k.hom_fill b c h t)
  · let h' : ⊥_ (FilledRing A) ⟶ pullback f F :=
      { hom :=
          { toContinuousMap := ⟨fun x => ⟨((⊥_ (FilledRing A)).proj.toContinuousMap x,
              h.hom.toContinuousMap x), (h.proj_hom x).symm⟩, Subproduct.continuous_of_coordinates
                (ContinuousMap.continuous _) (ContinuousMap.continuous _)⟩
            isHom_add := fun c y => Subtype.ext (Prod.ext
              ((⊥_ (FilledRing A)).proj.isHom_add c y) (h.hom.isHom_add c y))
            isHom_mul := fun c y => Subtype.ext (Prod.ext
              ((⊥_ (FilledRing A)).proj.isHom_mul c y) (h.hom.isHom_mul c y)) }
        proj_hom := fun _ => rfl
        hom_fill := fun b c hc t => Subtype.ext (Prod.ext
          ((⊥_ (FilledRing A)).proj_fill b c hc t) (h.hom_fill b c hc t)) }
    refine HomOver.ext fun x => ?_
    exact congrArg (fun g : ⊥_ (FilledRing A) ⟶ pullback f F => (g.hom.toContinuousMap x).1.2)
      (initial.hom_ext h' k)

end ComplementaryLemmas.EInfinityRing.FilledRing
