import Canon.Lemmas.DerivedGeometry.DGExamples.OddClosedGenerator
import Canon.Lemmas.DerivedGeometry.DeRhamPoint
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.VanishingValues
import Canon.Lemmas.InfinityCat.ElementsOver
import Canon.Lemmas.InfinityCat.UniqueLiftsHomotopy
import Mathlib.CategoryTheory.Category.Pointed

/-!
# A prestack that is not affine, with the point as classical truncation

The classes of free loops in an animated algebra, with the constant ones as base point, are a
pointed set.  It is trivial exactly if the homotopy group of degree one vanishes.  The pairs of such
classes of which one is constant are the points of a prestack.  Over an ordinary algebra there is
only one pair, so the classical truncation is the point.  But a point of the prestack maps to points
of one axis only, so over the rationals the prestack is not affine.

## Main definitions and results

* `DerivedGeometry.LoopAxes.loopAxes k`: the prestack.
* `DerivedGeometry.LoopAxes.exists_isStronglyInitial`: its classical truncation is affine.
* `DerivedGeometry.LoopAxes.exists_isEmpty_edge`: no dg point maps to all others.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet InfinityCat Limits

noncomputable section

/-- Let the vertices in `P` be the only ones over their images, for a map with unique lifts from the
first vertex.  One of them over a strongly initial vertex is strongly initial among them. -/
theorem InfinityCat.IsDiscreteLeftFibration.isStronglyInitial_fullSubcomplex {X S : SSet.{u}}
    {p : X ⟶ S} (hp : IsDiscreteLeftFibration p) {P : Set (X _⦋0⦌)}
    (hP : ∀ y ∈ P, ∀ z, p.app _ z = p.app _ y → z = y)
    (x : (InfinityCat.fullSubcomplex X P : SSet.{u}) _⦋0⦌) (hx : IsStronglyInitial (p.app _ x.1)) :
    IsStronglyInitial x := fun n σ hσ => by
  let ι := (InfinityCat.fullSubcomplex X P).ι
  obtain ⟨τ, hτ⟩ := hx n (σ ≫ ι ≫ p) (congrArg (fun y => p.app _ (ι.app _ y)) hσ)
  obtain ⟨t, ⟨ht, -⟩, -⟩ := hp (n + 1) (SSet.yonedaEquiv τ) x.1 (by
    rw [vertexOf_yonedaEquiv, ← hσ]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hτ _) (boundaryVertex n 0)).symm)
  have hl : SSet.yonedaEquiv.symm t ≫ p = τ := SSet.yonedaEquiv.injective (by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, ht])
  have h : (∂Δ[n + 1].ι ≫ SSet.yonedaEquiv.symm t) ≫ p = (σ ≫ ι) ≫ p := by
    rw [Category.assoc, hl, hτ, Category.assoc]
  have hv (v : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌) :
      (SSet.yonedaEquiv.symm t).app _ v.1 = ι.app _ (σ.app _ v) :=
    hP _ ((vertex_mem_fullSubcomplex_iff _).1 (σ.app _ v).2) _
      (ConcreteCategory.congr_hom (NatTrans.congr_app h _) v)
  refine ⟨Subcomplex.lift (SSet.yonedaEquiv.symm t) (range_le_fullSubcomplex _ fun v => ?_), ?_⟩
  · have hb : v ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
      rw [boundary_obj_eq_univ 0 (n + 1) (by omega)]
      trivial
    rw [hv ⟨v, hb⟩]
    exact (vertex_mem_fullSubcomplex_iff _).1 (σ.app _ ⟨v, hb⟩).2
  · rw [← cancel_mono ι, Category.assoc, Subcomplex.lift_ι]
    exact hp.hom_ext h hv

namespace DerivedGeometry.LoopAxes

/-! ### Free loops up to constant ones -/

/-- The circle. -/
abbrev circle : SSet.{u} :=
  animatedAlgebras.sphere.{u} 1

/-- The classes of free loops in a Kan complex, with a base point added. -/
abbrev Loop (X : InfinityCat.Kan.{u}) : Type u :=
  Option ((homotopyClassesFunctor circle).obj X)

/-- The trivial classes are the base point and those of constant loops. -/
def IsTrivial {X : InfinityCat.Kan.{u}} (a : Loop X) : Prop :=
  ∀ c ∈ a, c ∈ Set.range ((constantClasses circle).app X)

/-- Maps of Kan complexes keep trivial classes. -/
theorem IsTrivial.map {X Y : InfinityCat.Kan.{u}} (f : X ⟶ Y) {a : Loop X} (ha : IsTrivial a) :
    IsTrivial (a.map ((homotopyClassesFunctor circle).map f)) := fun d hd => by
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hd
  obtain ⟨x, rfl⟩ := ha c hc
  exact ⟨_, NatTrans.naturality_apply (constantClasses circle) f x⟩

/-- The pointed set of classes of free loops in a Kan complex, in which the trivial ones are the
base point. -/
def loops : InfinityCat.Kan.{u} ⥤ Pointed.{u} where
  obj X := ⟨Quot fun a b : Loop X => IsTrivial a ∧ IsTrivial b, Quot.mk _ none⟩
  map f := ⟨Quot.map (Option.map ((homotopyClassesFunctor circle).map f))
    fun _ _ h => ⟨h.1.map f, h.2.map f⟩, rfl⟩
  map_id X := Pointed.Hom.ext (funext (Quot.ind fun a => congrArg (Quot.mk _) (by
    cases a with
    | none => rfl
    | some c => exact congrArg some (Functor.map_id_apply (homotopyClassesFunctor circle) X c))))
  map_comp f g := Pointed.Hom.ext (funext (Quot.ind fun a => congrArg (Quot.mk _) (by
    cases a with
    | none => rfl
    | some c =>
      exact congrArg some (Functor.map_comp_apply (homotopyClassesFunctor circle) f g c))))

/-- Homotopic maps of Kan complexes agree on the loops. -/
theorem isConstantOnEdges_loops : CoherentNerve.IsConstantOnEdges loops.{u} := fun X Y e =>
  Pointed.Hom.ext (funext (Quot.ind fun a => congrArg
    (fun f : (homotopyClassesFunctor circle).obj X ⟶ (homotopyClassesFunctor circle).obj Y =>
      Quot.mk _ (a.map f)) (isConstantOnEdges_homotopyClassesFunctor circle e)))

/-- A class gives the base point exactly if it is trivial. -/
theorem mk_eq_point_iff {X : InfinityCat.Kan.{u}} (a : Loop X) :
    (show (loops.obj X).X from Quot.mk _ a) = (loops.obj X).point ↔ IsTrivial a := by
  have h₀ : IsTrivial (none : Loop X) := fun _ h => nomatch h
  refine ⟨fun h => ?_, fun h => Quot.sound ⟨h, h₀⟩⟩
  exact (congrArg (Quot.lift (fun b : Loop X => IsTrivial b) fun _ _ h => propext
    (iff_of_true h.1 h.2)) h).mpr h₀

/-- All loops are trivial exactly if the component of a loop determines its class. -/
theorem subsingleton_loops_iff (X : InfinityCat.Kan.{u}) : Subsingleton (loops.obj X).X ↔
    Function.Injective (evaluateClass (animatedAlgebras.basePoint.{u} 1) (X := X.obj)) := by
  have h (x : π₀ X.obj) : evaluateClass (animatedAlgebras.basePoint.{u} 1)
      (constantClass circle x) = x := by
    induction x using π₀.rec with
    | mk x => exact (evaluateClass_classOf _ _).trans (congrArg π₀.mk (SSet.const_app_vertex _ _))
  refine ⟨fun hs c c' hc => ?_, fun hi => ⟨fun a b => ?_⟩⟩
  · obtain ⟨x, rfl⟩ := (mk_eq_point_iff (X := X) (some c)).1 (Subsingleton.elim _ _) c rfl
    obtain ⟨x', rfl⟩ := (mk_eq_point_iff (X := X) (some c')).1 (Subsingleton.elim _ _) c' rfl
    exact congrArg (constantClass circle) ((h x).symm.trans (hc.trans (h x')))
  · have key (a : (loops.obj X).X) : a = (loops.obj X).point := by
      induction a using Quot.ind with
      | mk a => exact (mk_eq_point_iff a).2 fun c _ => ⟨_, hi (h _)⟩
    exact (key a).trans (key b).symm

/-- The loops as a map from the infinity-category of spaces. -/
def spaceLoops : SSet.infinityCategoryOfSpaces.{u} ⟶ nerve Pointed.{u} where
  app d := ↾fun S => CoherentNerve.toNerveApp isConstantOnEdges_loops d.unop.len S
  naturality _ _ g := by
    ext S
    exact CoherentNerve.toNerveApp_naturality isConstantOnEdges_loops g.unop S

variable (k : Type u) [CommRing k]

/-- The loops in an animated algebra, in its value at one variable. -/
def algebraLoops : animatedAlgebras k ⟶ nerve Pointed.{u} :=
  animatedAlgebras.ι k ≫ SSet.evalAt _ (opVertex ⟨1⟩) ≫ spaceLoops

/-! ### The prestack -/

/-- The two axes in the square of a pointed set. -/
def axes : Pointed.{u} ⥤ Type (u + 1) where
  obj T := ULift.{u + 1} {p : Bool → T.X // ∃ i, p i = T.point}
  map f := ↾fun p => ⟨fun i => f.toFun (p.down.1 i), p.down.2.imp fun _ h =>
    (congrArg f.toFun h).trans f.map_point⟩

/-- The prestack of pairs of loops of which one is constant. -/
def loopAxes : Prestack k :=
  ⟨nerveElements (algebraLoops k) axes, leftFibrations_elementsOver _ _⟩

variable {k}

/-- The loops in an animated algebra are trivial exactly if its homotopy group of degree one is. -/
theorem subsingleton_algebraLoops_iff (v : (animatedAlgebras k) _⦋0⦌) :
    Subsingleton (((algebraLoops k).app _ v).obj (0 : Fin 1)).X ↔
      Subsingleton (animatedAlgebras.homotopyGroup 1 v (0 : Fin 1)) := by
  have h : ((algebraLoops k).app _ v).obj (0 : Fin 1) = loops.obj (animatedAlgebras.value v ⟨1⟩) :=
    congrArg (fun S : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌ =>
      (spaceLoops.app (op ⦋0⦌) S).obj (0 : Fin 1)) (evalAt_app_eq_homOfVertex_app _ _)
  rw [h, subsingleton_loops_iff, ← animatedAlgebras.kanObj_simplexValues]
  exact (animatedAlgebras.subsingleton_homotopyGroup_iff v 1).symm

/-- The pair of loops that a point of the prestack is. -/
def pair (y : (loopAxes k).points _⦋0⦌) : axes.{u}.Elements :=
  nerveEquiv ((pullback.snd (algebraLoops k) (nerveMap (CategoryOfElements.π axes))).app _ y)

/-- The points to which a point maps lie on one axis. -/
theorem exists_forall_edge (x : (loopAxes k).points _⦋0⦌) :
    ∃ i, ∀ y, Edge x y → (pair y).2.down.1 i = (pair y).1.point := by
  obtain ⟨i, hi⟩ := (pair x).2.down.2
  refine ⟨i, fun y e => ?_⟩
  let f : pair x ⟶ pair y := nerve.homEquiv
    (e.map (pullback.snd (algebraLoops k) (nerveMap (CategoryOfElements.π axes))))
  rw [← f.2]
  exact (congrArg f.1.toFun hi).trans f.1.map_point

/-- Over an animated algebra with a homotopy group in degree one there are points off each axis. -/
theorem exists_pair_ne (v : (animatedAlgebras k) _⦋0⦌)
    (hv : Nontrivial (animatedAlgebras.homotopyGroup 1 v (0 : Fin 1))) (i : Bool) :
    ∃ y : (loopAxes k).points _⦋0⦌, (loopAxes k).proj.app _ y = v ∧
      (pair y).2.down.1 i ≠ (pair y).1.point := by
  rw [← not_subsingleton_iff_nontrivial, ← subsingleton_algebraLoops_iff,
    not_subsingleton_iff_nontrivial] at hv
  let T := ((algebraLoops k).app _ v).obj (0 : Fin 1)
  obtain ⟨c, hc⟩ := exists_ne T.point
  let a : axes.obj T := ⟨Function.update (fun _ => T.point) i c, !i, by simp⟩
  have h : pair (elementsOverMk (algebraLoops k) axes v a) = ⟨T, a⟩ :=
    (congrArg nerveEquiv (snd_elementsOverMk _ _ _)).trans (liftElements_obj_zero _ _ _)
  refine ⟨elementsOverMk (algebraLoops k) axes v a, fst_elementsOverMk _ _ _, ?_⟩
  rw [h]
  simpa [a] using hc

/-- Over the rationals no dg point of the prestack maps to all its dg points. -/
theorem exists_isEmpty_edge (x : (Prestack.dgPoints (loopAxes ℚ) : SSet.{1}) _⦋0⦌) :
    ∃ y : (Prestack.dgPoints (loopAxes ℚ) : SSet.{1}) _⦋0⦌, IsEmpty (Edge x y) := by
  obtain ⟨i, hi⟩ := exists_forall_edge x.1.1
  obtain ⟨y, hy, hyi⟩ := exists_pair_ne _ DGExamples.nontrivial_homotopyGroup_one i
  exact ⟨⟨(y, DGExamples.closedOddAlgebra), hy⟩,
    ⟨fun e => hyi (hi y (e.map ((Prestack.dgPoints (loopAxes ℚ)).ι ≫ fst _ _)))⟩⟩

/-! ### The classical truncation -/

variable [Algebra ℚ k]

/-- A dg algebra without homology in degree one has only one pair of loops. -/
theorem subsingleton_axes {R : (DGAlgebra k) _⦋0⦌}
    (hR : (DGModule.self (algebraOf R).1.obj).HomologyVanishes 1) : Subsingleton
      (axes.obj (((algebraLoops k).app _ ((toAnimated k).app _ R)).obj (0 : Fin 1))) := by
  have h (x : animatedAlgebras.homotopyGroup 1 ((toAnimated k).app _ R) (0 : Fin 1)) : x = 0 := by
    obtain ⟨c, rfl⟩ := surjective_homotopyClass R (0 : Fin 1) 1 x
    exact (homotopyClass_eq_zero_iff R (0 : Fin 1) 1 c).2 (hR c.2)
  have := (subsingleton_algebraLoops_iff _).2 ⟨fun x y => (h x).trans (h y).symm⟩
  exact ⟨fun a b => ULift.ext _ _ (Subtype.ext (Subsingleton.elim _ _))⟩

variable (k) in
/-- Among the dg points over algebras with homology in degree zero only, the points of the classical
truncation, there is an initial one, over the ground ring. -/
theorem exists_isStronglyInitial :
    ∃ y : (InfinityCat.fullSubcomplex (Prestack.dgPoints (loopAxes k) : SSet.{u + 1})
        {y | ∀ i : ℤ, i ≠ 0 → (DGModule.self (algebraOf ((Prestack.dgPoints.algebra _).app _
          y)).1.obj).HomologyVanishes i} : SSet.{u + 1}) _⦋0⦌,
      (Prestack.dgPoints.algebra _).app _ y.1 = algebraVertex (groundSemifree k) ∧
        IsStronglyInitial y := by
  let T (R : (DGAlgebra k) _⦋0⦌) :=
    ((algebraLoops k).app _ ((toAnimated k).app _ R)).obj (0 : Fin 1)
  let a (R) : axes.obj (T R) := ⟨fun _ => (T R).point, true, rfl⟩
  let y (R : (DGAlgebra k) _⦋0⦌) : (Prestack.dgPoints (loopAxes k) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨(elementsOverMk (algebraLoops k) axes _ (a R), R), fst_elementsOverMk _ _ _⟩
  have hy (z : (Prestack.dgPoints (loopAxes k) : SSet.{u + 1}) _⦋0⦌)
      (hz : (DGModule.self (algebraOf z.1.2).1.obj).HomologyVanishes 1) : z = y z.1.2 := by
    obtain ⟨⟨z, R⟩, h⟩ := z
    obtain ⟨v, b, rfl⟩ := exists_elementsOverMk (algebraLoops k) z
    obtain rfl : v = (toAnimated k).app _ R := (fst_elementsOverMk _ v b).symm.trans h
    have := subsingleton_axes hz
    exact Subtype.ext (Prod.ext (congrArg (elementsOverMk (algebraLoops k) axes _)
      (Subsingleton.elim b (a R))) rfl)
  have hp := (isDiscreteLeftFibration_nerveElements (algebraLoops k) axes).of_isPullback
    (Prestack.isPullback_dgPoints (loopAxes k))
  refine ⟨⟨y (algebraVertex (groundSemifree k)), (vertex_mem_fullSubcomplex_iff _).2 ?_⟩, rfl,
    hp.isStronglyInitial_fullSubcomplex (fun z hz w hw => ?_) _
      (isStronglyInitial_groundSemifree k)⟩
  · intro i hi x hx
    rw [show x = 0 from eq_zero_of_mem_groundDeg k hi hx.1]
    exact zero_mem _
  · have hw' : w.1.2 = z.1.2 := hw
    rw [hy z (hz 1 one_ne_zero), hy w (hw' ▸ hz 1 one_ne_zero), hw']

end DerivedGeometry.LoopAxes
