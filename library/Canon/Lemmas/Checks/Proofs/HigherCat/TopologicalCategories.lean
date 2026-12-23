/-
The nerve of a topological category as a Segal space, with its spaces of arrows.
-/
import Canon.Analysis.InnerProductSpace.UnitaryGroupoid
import Canon.Lemmas.HigherCat.Contractible
import Canon.Lemmas.HigherCat.StrictSegalGlue
import Canon.Lemmas.HigherCat.Suspension
import Canon.Lemmas.InfinityCat.SingularKan
import Mathlib.Topology.ContinuousMap.Sigma
import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy

/-!
# Topological categories as Segal spaces

Calaque and Scheimbauer, Example 1.8, take the nerve of a small topological category, whose level
`n` is the coproduct, over all strings of `n + 1` objects, of the products of the spaces of arrows
between neighbours.

## Main statements

* `Checks.TopologicalCategories.stringHomeomorph`: the levels of the nerve.
* `Checks.TopologicalCategories.isSegalSpace_singNerve`: the nerve is a Segal space.
* `Checks.TopologicalCategories.isIso_toMapSpace`: its spaces of arrows are those of the category.
-/

universe u v

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat

namespace Checks.TopologicalCategories

/-- The space of arrows between two objects. -/
abbrev arrowSpace {C : Type u} [SmallCategory C] [TopologicalCategory C] (x y : C) :
    TopologicalSpace (x ⟶ y) :=
  TopologicalCategory.topHom x y

attribute [local instance] arrowSpace

/-- The objects of the category of families of arrows of `C` with parameters in `T`. -/
@[ext]
structure Families (C : Type u) (T : Type v) where
  /-- An object of `C`. -/
  obj : C

variable {C : Type u} [SmallCategory C] [TopologicalCategory C] {T : Type v} [TopologicalSpace T]
  {n : ℕ}

/-- Families of arrows compose at every parameter. -/
instance : Category (Families C T) where
  Hom x y := C(T, x.obj ⟶ y.obj)
  id x := .const T (𝟙 x.obj)
  comp f g := ⟨fun t => f t ≫ g t,
    (TopologicalCategory.continuous_comp _ _ _).comp (f.continuous.prodMk g.continuous)⟩

variable (C) in
/-- The value of a family at a parameter. -/
def ev (t : T) : Families C T ⥤ C where
  obj x := x.obj
  map f := f.1 t

/-! ### The nerve -/

/-- The product of the spaces of arrows between neighbours. -/
abbrev Arrows (x : Fin (n + 1) → C) : Type u := ∀ i : Fin n, x i.castSucc ⟶ x i.succ

variable (C n) in
/-- Strings of `n` composable arrows, by their objects and their arrows. -/
noncomputable def stringEquiv : (Σ x : Fin (n + 1) → C, Arrows x) ≃ ComposableArrows C n where
  toFun c := ComposableArrows.mkOfObjOfMapSucc c.1 c.2
  invFun F := ⟨F.obj, fun i => F.map' i (i + 1)⟩
  left_inv c := Sigma.ext rfl (heq_of_eq (funext fun i =>
    ComposableArrows.mkOfObjOfMapSucc_map_succ c.1 c.2 i i.2))
  right_inv F := ComposableArrows.ext (fun _ => rfl) fun i hi =>
    (ComposableArrows.mkOfObjOfMapSucc_map_succ F.obj (fun i => F.map' i (i + 1)) i hi).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The space of strings of `n` composable arrows. -/
noncomputable abbrev stringSpace : TopologicalSpace (ComposableArrows C n) :=
  .coinduced (stringEquiv C n) inferInstance

attribute [local instance] stringSpace

variable (C n) in
/-- **The levels of the nerve** are the coproducts of the products of spaces of arrows. -/
noncomputable def stringHomeomorph :
    (Σ x : Fin (n + 1) → C, Arrows x) ≃ₜ ComposableArrows C n where
  toEquiv := stringEquiv C n
  continuous_toFun := continuous_coinduced_rng
  continuous_invFun := continuous_coinduced_dom.2 (by
    convert continuous_id
    ext1 c
    exact (stringEquiv C n).symm_apply_apply c)

/-- A string of families of arrows is a family of strings. -/
theorem continuous_ev (F : ComposableArrows (Families C T) n) :
    Continuous fun t : T => (F ⋙ ev C t : ComposableArrows C n) := by
  rw [← (stringHomeomorph C n).symm.comp_continuous_iff]
  exact (continuous_sigmaMk (σ := fun x : Fin (n + 1) → C => Arrows x)
    (i := fun i => (F.obj i).obj)).comp
      (continuous_pi fun i : Fin n => (F.map' i (i + 1)).continuous)

/-- An arrow of the family of all the strings with given objects. -/
def tautologicalArrow (x : Fin (n + 1) → C) (i : Fin n) :
    (⟨x i.castSucc⟩ : Families C (Arrows x)) ⟶ ⟨x i.succ⟩ :=
  ⟨fun f => f i, continuous_apply i⟩

/-- The family of all the strings with given objects. -/
noncomputable def tautological (x : Fin (n + 1) → C) :
    ComposableArrows (Families C (Arrows x)) n :=
  ComposableArrows.mkOfObjOfMapSucc (fun i => ⟨x i⟩) (tautologicalArrow x)

/-- Its values are the strings. -/
theorem tautological_ev (x : Fin (n + 1) → C) (f : Arrows x) :
    tautological x ⋙ ev C f = stringEquiv C n ⟨x, f⟩ := by
  rw [← (stringEquiv C n).symm_apply_eq]
  refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
  exact congrArg (ev C f).map (ComposableArrows.mkOfObjOfMapSucc_map_succ
    (fun i => (⟨x i⟩ : Families C (Arrows x))) (tautologicalArrow x) i i.2)

/-- Composing arrows, forgetting arrows and inserting identities are continuous. -/
theorem continuous_whiskerLeft {m : ℕ} (φ : Fin (m + 1) ⥤ Fin (n + 1)) :
    Continuous fun F : ComposableArrows C n => F.whiskerLeft φ := by
  rw [← (stringHomeomorph C n).comp_continuous_iff']
  refine continuous_sigma fun x => ?_
  refine (continuous_ev ((tautological x).whiskerLeft φ)).congr fun f => ?_
  exact congrArg (fun F : ComposableArrows C n => F.whiskerLeft φ) (tautological_ev x f)

variable (C) in
/-- The nerve of a topological category, a simplicial topological space. -/
noncomputable def topNerve : SimplicialObject TopCat.{u} where
  obj d := TopCat.of (ComposableArrows C d.unop.len)
  map f := TopCat.ofHom ⟨(nerve C).map f, continuous_whiskerLeft _⟩

variable (C) in
/-- The nerve of a topological category, with singular complexes as spaces. -/
noncomputable abbrev singNerve : SimplicialObject SSet.{u} := topNerve C ⋙ TopCat.toSSet

/-- A change of parameters. -/
def reparametrise {T' : Type*} [TopologicalSpace T'] (g : C(T, T')) :
    Families C T' ⥤ Families C T where
  obj x := ⟨x.obj⟩
  map f := ContinuousMap.comp f g

/-- **Families of strings** with parameters in a connected space are strings of families. -/
theorem bijective_ev [ConnectedSpace T] : Function.Bijective
    fun F : ComposableArrows (Families C T) n =>
      (⟨fun t => F ⋙ ev C t, continuous_ev F⟩ : C(T, ComposableArrows C n)) := by
  refine ⟨fun F G h => ?_, fun h => ?_⟩
  · have h' (t : T) : F ⋙ ev C t = G ⋙ ev C t := congrArg (fun g : C(T, _) => g t) h
    obtain ⟨t₀⟩ : Nonempty T := inferInstance
    refine CategoryTheory.Functor.ext (fun i => Families.ext (Functor.congr_obj (h' t₀) i))
      fun i j f => ContinuousMap.ext fun t => ?_
    refine (Functor.congr_hom (h' t) f).trans (Eq.symm ?_)
    refine ((ev C t).map_comp _ _).trans ?_
    rw [Functor.map_comp, eqToHom_map, eqToHom_map]
    rfl
  · obtain ⟨x, g, hg⟩ := ((ContinuousMap.mk _ (stringHomeomorph C n).symm.continuous).comp
      h).exists_lift_sigma
    refine ⟨tautological x ⋙ reparametrise g, ContinuousMap.ext fun t => ?_⟩
    refine (tautological_ev x (g t)).trans ?_
    exact ((stringHomeomorph C n).symm_apply_eq.1 (congrArg (fun k : C(T, _) => k t) hg)).symm

/-- The topological simplex. -/
abbrev simplex (k : SimplexCategoryᵒᵖ) : Type := stdSimplex ℝ (Fin (k.unop.len + 1))

variable (C) in
/-- In every degree the nerve is that of the category of families with parameters in a simplex. -/
noncomputable def degree (k : SimplexCategoryᵒᵖ) :
    nerve (Families C (simplex k)) ≅ singNerve C ⋙ (evaluation _ _).obj k :=
  NatIso.ofComponents (fun n => (Equiv.ofBijective _ bijective_ev |>.trans
    (TopCat.toSSetObjEquiv ((topNerve C).obj n) k).symm).toIso)

instance (d : SimplexCategoryᵒᵖ) : SSet.KanComplex ((singNerve C).obj d) :=
  TopCat.kanComplex_toSSet_obj _

/-- The space of objects is discrete. -/
theorem hasConstantPaths_singNerve : HasConstantPaths (singNerve C _⦋0⦌) := by
  have : TotallyDisconnectedSpace ((topNerve C) _⦋0⦌) :=
    (stringHomeomorph C 0).totallyDisconnectedSpace
  exact hasConstantPaths_of_iso (TopCat.toSSetIsoConst _)

/-- **Example 1.8.** The nerve of a topological category is a Segal space. -/
theorem isSegalSpace_singNerve : IsSegalSpace (singNerve C) := by
  refine ⟨fun n => inferInstance, fun m n => ?_⟩
  have h : IsPullback
      ((singNerve C).map (SimplexCategory.subinterval (n := m + n) 0 m (by omega)).op)
      ((singNerve C).map (SimplexCategory.subinterval (n := m + n) m n le_rfl).op)
      ((singNerve C).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
      ((singNerve C).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op) :=
    .of_forall_isPullback_app fun k => by
      refine .of_iso ((isStrictSegal_iff_forall_isPullback (nerve (Families C (simplex k)))).1
        inferInstance m n) ((degree C k).app _) ((degree C k).app _) ((degree C k).app _)
        ((degree C k).app _) ?_ ?_ ?_ ?_ <;> exact ((degree C k).hom.naturality _)
  have := isIso_hoPullback_lift_of_isPullback hasConstantPaths_singNerve h
  exact .of_isWeakEquivalence_lift h.w (isWeakEquivalence_of_isIso _)

/-! ### Spaces of arrows -/

/-- A single arrow as a string. -/
theorem mk₁_comp_ev {x y : C} (f : (⟨x⟩ : Families C T) ⟶ ⟨y⟩) (t : T) :
    ComposableArrows.mk₁ f ⋙ ev C t = ComposableArrows.mk₁ (f.1 t) :=
  ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The space of arrows from `x` to `y` maps to the space of all arrows. -/
noncomputable def arrows (x y : C) : TopCat.of (x ⟶ y) ⟶ (topNerve C) _⦋1⦌ :=
  TopCat.ofHom ⟨fun f => ComposableArrows.mk₁ f,
    (continuous_ev (ComposableArrows.mk₁ (C := Families C (x ⟶ y)) (X₀ := ⟨x⟩) (X₁ := ⟨y⟩)
      (.id _))).congr fun f => mk₁_comp_ev _ f⟩

/-- A point of a space as a point of its singular complex. -/
noncomputable def singPoint {Y : TopCat.{u}} (p : Y) : (TopCat.toSSet.obj Y) _⦋0⦌ :=
  TopCat.toSSetObj₀Equiv.symm p

/-- A string as a point of the nerve. -/
noncomputable abbrev string (F : ComposableArrows C n) : (singNerve C _⦋n⦌) _⦋0⦌ :=
  singPoint (Y := (topNerve C) _⦋n⦌) F

/-- An object as a point of the nerve. -/
noncomputable abbrev point (x : C) : (singNerve C _⦋0⦌) _⦋0⦌ := string (.mk₀ x)

/-- The arrows from `x` to `y` have the source `x`. -/
theorem arrows_source (x y : C) : TopCat.toSSet.map (arrows x y) ≫
    (singNerve C).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op = SSet.const (point x) := by
  have h : arrows x y ≫ (topNerve C).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op =
      TopCat.ofHom (.const _ (ComposableArrows.mk₀ x)) := by
    ext f
    exact ComposableArrows.ext₀ rfl
  exact (TopCat.toSSet.map_comp _ _).symm.trans (congrArg TopCat.toSSet.map h)

/-- The arrows from `x` to `y` have the target `y`. -/
theorem arrows_target (x y : C) : TopCat.toSSet.map (arrows x y) ≫
    (singNerve C).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op = SSet.const (point y) := by
  have h : arrows x y ≫ (topNerve C).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op =
      TopCat.ofHom (.const _ (ComposableArrows.mk₀ y)) := by
    ext f
    exact ComposableArrows.ext₀ rfl
  exact (TopCat.toSSet.map_comp _ _).symm.trans (congrArg TopCat.toSSet.map h)

/-- The arrows from `x` to `y` are the fibre over `x` and `y`. -/
theorem isPullback_arrows (x y : C) : IsPullback (TopCat.toSSet.map (arrows x y))
    (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : _ ⟶ Δ[0])
    (lift ((singNerve C).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      ((singNerve C).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
    (lift (SSet.const (point x)) (SSet.const (point y))) := by
  refine isPullback_of_forall_app ?_ ?_ ?_
  · refine (comp_lift _ _ _).trans (Eq.trans ?_ (comp_lift _ _ _).symm)
    rw [arrows_source, arrows_target, SSet.comp_const, SSet.comp_const]
  · intro k s t h _
    refine (TopCat.toSSetObjEquiv _ k).injective (ContinuousMap.ext fun p => ?_)
    have h' := congrArg (fun r => TopCat.toSSetObjEquiv _ k r p) h
    exact (Functor.congr_hom h' (homOfLE (zero_le_one (α := Fin 2)))).trans
      ((Category.id_comp _).trans (Category.comp_id _))
  · intro k s p h
    obtain ⟨F, rfl⟩ := (((degree C k).app (op ⦋1⦌)).toEquiv).surjective s
    obtain ⟨⟨a⟩, ⟨b⟩, f, rfl⟩ := ComposableArrows.mk₁_surjective F
    obtain ⟨q⟩ : Nonempty (simplex k) := inferInstance
    let o (r : (singNerve C _⦋0⦌).obj k) : C :=
      (TopCat.toSSetObjEquiv ((topNerve C) _⦋0⦌) k r q).obj 0
    obtain rfl : a = x := congrArg (fun r : (singNerve C _⦋0⦌).obj k × _ => o r.1) h
    obtain rfl : b = y := congrArg (fun r : _ × (singNerve C _⦋0⦌).obj k => o r.2) h
    refine ⟨(TopCat.toSSetObjEquiv _ k).symm f, ?_,
      SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)⟩
    refine (TopCat.toSSetObjEquiv _ k).injective (ContinuousMap.ext fun p => ?_)
    exact (mk₁_comp_ev f p).symm

/-- The arrows of `C` from `x` to `y` as arrows of the nerve, with constant paths. -/
noncomputable def toMapSpace (x y : C) :
    TopCat.toSSet.obj (TopCat.of (x ⟶ y)) ⟶ mapSpace (singNerve C) (point x) (point y) :=
  hoPullback.lift (isPullback_arrows x y).w

/-- **The space of arrows** of the nerve from `x` to `y` is that of the topological category. -/
instance isIso_toMapSpace (x y : C) : IsIso (toMapSpace x y) :=
  isIso_hoPullback_lift_of_isPullback (hasConstantPaths_singNerve.tensor hasConstantPaths_singNerve)
    (isPullback_arrows x y)

end Checks.TopologicalCategories
