import Canon.LanglandsStatement.ExponentialCrystal
import Canon.LanglandsStatement.ExponentialCrystal.Witnesses.AdditionLaw
import Canon.DerivedGeometry.DG.GroundAlgebra
import Canon.DerivedGeometry.DG.ZeroHomologyMap
import Canon.DerivedGeometry.DGPointRing
import Canon.Lemmas.ClassicalLanglands.Exponential.Action
import Canon.Lemmas.ClassicalLanglands.Exponential.Line
import Canon.Lemmas.ClassicalLanglands.Exponential.Pullback
import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.DerivedGeometry.DG.UnitLevelZero
import Canon.Lemmas.DerivedGeometry.DGExamples.OriginFibre
import Canon.Lemmas.DerivedGeometry.IndCoherent.CoherentRetract
import Canon.Lemmas.DerivedGeometry.LineDeRhamPoints
import Canon.Lemmas.DerivedGeometry.QCohPointValues
import Canon.Lemmas.DerivedGeometry.SingularSupport.ZeroLocusClasses
import Canon.Lemmas.InfinityCat.Operators.TensorIso
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.InfinityCat.TensorOfUnit
import Canon.Lemmas.InfinityTwo.HoVertex
import Canon.Lemmas.LanglandsStatement.PointSheaves
import Canon.Lemmas.LanglandsStatement.Whittaker.ExponentialClasses
import Canon.Lemmas.LanglandsStatement.Whittaker.PairInverse
import Canon.Lemmas.LanglandsStatement.Whittaker.TorusExponential
import Canon.Lemmas.LanglandsStatement.Whittaker.TorusPullback
import Canon.Lemmas.MainEquivalence.Exponential.Frames
import Canon.Lemmas.FurtherNotions.SelfModule.Sheaves
import Mathlib.Algebra.MvPolynomial.Nilpotent

/-!
# Tests of the exponential crystal

There is an exponential D-module over every ring containing `ℚ`.  It satisfies the addition law, so
over a field it is the exponential crystal, and so is every sheaf isomorphic to it.  The pullback of
an exponential crystal along a sum of functions is the tensor product of its pullbacks along the
functions.  It is not the pullback of its fibre at a point.

The values of an exponential D-module turn sums into tensor products, naturally in the algebra.  Its
value at the coordinate of the line is `(O, d + dt)`, whose vector field moves it to first order: no
other D-module is given by the transport.  So it sits in one degree, and is holonomic and simple.
Any two exponential D-modules have the same values.

An exponential D-module amounts to one frame, at the coordinate of the line, that changes by the
exponential of the displacement between two maps with one class: the line with the descent datum
`exp (y - x)` on the infinitesimal neighbourhood of the diagonal.  So a sheaf equivalent to an
exponential D-module is one.

A sheaf has one module at every dg point, and the point has lifts, so an exponential D-module has a
line there.  Over a nontrivial ring the zero sheaf is therefore none.  Nor is the structure sheaf,
with the trivial connection: its frame at the coordinate of the line is a constant, so over
`ℚ[x]/x²` the frames at the lifts `0` and `x` of the origin agree, while the transport multiplies by
`1 + x`.  The exponential turns sums into products and is `1 + n` when `n` has square zero: this
fixes the sign of the transport.

The class in the reduced algebra of a dg point is the component of the cycle modulo nilpotents.  It
is a surjective map of algebras, zero exactly on the cycles whose homology class is nilpotent; at
the derived zero locus of polynomials `f` a polynomial has class zero exactly when it lies in the
radical of the ideal of `f`.

A cycle is a frame exactly when the map from the algebra that takes `1` to it is a
quasi-isomorphism.  So `1` frames the algebra, `0` does not, and a generator of a free module of
rank two frames nothing.
-/

noncomputable section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open DerivedGeometry CommDGAlgCat InfinityCat DerivedGeometry.LinePoints

namespace LanglandsStatement.ExponentialCrystalSanity

variable {k : Type u} [CommRing k]

section Class

variable {X : ClassicalPrestack k}

/-- The class is the component modulo the nilradical, transported to the algebra of the point. -/
theorem exists_reducedClass_eq (y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌) :
    ∃ h : (CommAlgCat.nilradicalReduction k).obj
        ((animatedAlgebras.piZeroChain ((toAnimated k).app _ y.1.2)).obj 0) =
          X.p.obj ((y.1.1.1.1 : ComposableArrows X.obj 0).obj 0),
      ∀ a, reducedClass y a = (eqToHom h).hom (Ideal.Quotient.mk _ (piZeroClass y.1.2 0 a)) := by
  refine ⟨?_, fun _ => rfl⟩
  rw [show (toAnimated k).app _ y.1.2 = y.1.1.1.2 from y.2.symm]
  exact (congrArg (fun z : ComposableArrows (CommAlgCat.{u} k) 0 => z.obj 0) y.1.1.2).symm

/-- The map of equal algebras is bijective. -/
theorem bijective_eqToHom {A B : CommAlgCat.{u} k} (h : A = B) :
    Function.Bijective (eqToHom h).hom := by
  subst h
  exact Function.bijective_id

/-- The class of `1` is `1`. -/
theorem reducedClass_one (y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌) :
    reducedClass y 1 = 1 := by
  obtain ⟨h, hy⟩ := exists_reducedClass_eq y
  exact (hy 1).trans (by rw [map_one]; exact map_one (eqToHom h).hom)

/-- The class of a scalar is the scalar. -/
theorem reducedClass_algebraMap (y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌) (r : k) :
    reducedClass y (algebraMap k _ r) = algebraMap k _ r := by
  obtain ⟨h, hy⟩ := exists_reducedClass_eq y
  exact (hy _).trans (by rw [AlgHom.commutes]; exact (eqToHom h).hom.commutes r)

/-- The class is additive. -/
theorem reducedClass_add (y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌)
    (a b : zeroCycles (simplexAlgebra y.1.2 0).1) :
    reducedClass y (a + b) = reducedClass y a + reducedClass y b := by
  obtain ⟨h, hy⟩ := exists_reducedClass_eq y
  rw [hy, hy, hy, map_add]
  exact (congrArg (eqToHom h).hom (map_add (Ideal.Quotient.mk _) _ _)).trans
    (map_add (eqToHom h).hom _ _)

/-- The class is multiplicative. -/
theorem reducedClass_mul (y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌)
    (a b : zeroCycles (simplexAlgebra y.1.2 0).1) :
    reducedClass y (a * b) = reducedClass y a * reducedClass y b := by
  obtain ⟨h, hy⟩ := exists_reducedClass_eq y
  rw [hy, hy, hy, map_mul]
  exact (congrArg (eqToHom h).hom (map_mul (Ideal.Quotient.mk _) _ _)).trans
    (map_mul (eqToHom h).hom _ _)

/-- Every element of the reduced algebra of a point lifts. -/
theorem reducedClass_surjective (y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌) :
    Function.Surjective (reducedClass y) := by
  intro x
  obtain ⟨h, hy⟩ := exists_reducedClass_eq y
  obtain ⟨z, rfl⟩ := (bijective_eqToHom h).2 x
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨a, rfl⟩ := surjective_piZeroClass y.1.2 0 c
  exact ⟨a, hy a⟩

variable [Algebra ℚ k] in
/-- The class is zero exactly on the cycles with nilpotent homology class. -/
theorem reducedClass_eq_zero_iff (y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌)
    (a : zeroCycles (simplexAlgebra y.1.2 0).1) :
    reducedClass y a = 0 ↔ IsNilpotent (toZeroHomology (simplexAlgebra y.1.2 0).1 a) := by
  obtain ⟨h, hy⟩ := exists_reducedClass_eq y
  rw [hy, ← map_zero (eqToHom h).hom]
  refine (bijective_eqToHom h).1.eq_iff.trans
    (Ideal.Quotient.eq_zero_iff_mem.trans (mem_nilradical.trans ?_))
  rw [← zeroHomologyEquiv_toZeroHomology]
  exact IsNilpotent.map_iff (zeroHomologyEquiv y.1.2 0).injective

/-- The class is the component of the cycle in the ring of the point, modulo nilpotents. -/
theorem reducedClass_heq_cycleComponent (y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌)
    (a : zeroCycles (simplexAlgebra y.1.2 0).1) :
    reducedClass y a ≍
      Ideal.Quotient.mk (nilradical _) (Prestack.dgPoints.cycleComponent y a) := by
  obtain ⟨h, hy⟩ := exists_reducedClass_eq y
  exact (heq_of_eq (hy a)).trans ((heq_eqToHom_apply h _).trans (heq_quotientMk
    (congrArg (fun z => nerveEquiv ((animatedAlgebras.piZero k).app (op ⦋0⦌) z))
      (show (toAnimated k).app _ ((Prestack.dgPoints.algebra X.deRham).app _ y) =
        X.deRham.proj.app _ ((Prestack.dgPoints.point X.deRham).app _ y) from y.2.symm))
    _ (cast_heq _ _).symm))

variable [Algebra ℚ k] in
/-- At a point of the line over the derived zero locus of polynomials `f`, the class of a
polynomial is zero exactly when one of its powers lies in the ideal of `f`. -/
theorem reducedClass_koszul_eq_zero_iff {n m : ℕ} (f : Fin m → MvPolynomial (Fin n) k)
    (z : (Koszul.algebra f).zeroCycles) (p : MvPolynomial (Fin n) k) :
    reducedClass (pointAt ⟨Koszul.algebra f, DG.isSemifree_koszul f⟩ z)
        (MvPolynomial.aeval (Koszul.coordinate f) p) = 0 ↔
      p ∈ (Ideal.span (Set.range f)).radical := by
  rw [← Koszul.ker_classMap]
  refine (reducedClass_eq_zero_iff _ _).trans (exists_congr fun i => ?_)
  exact Eq.congr_left (map_pow (Presentation.classMap (Koszul.coordinate f)) p i).symm

end Class

/-- The unit cycle of the algebra as a module over itself. -/
def oneCycle (R : CommDGAlgCat.{u} k) : (SemifreeModule.unit R.obj).toDGModule.cycles 0 :=
  ⟨((SemifreeModule.unit R.obj).gen PUnit.unit).val, SemifreeModule.gen_mem _ _,
    SemifreeModule.d_gen _ _⟩

/-- A cycle is a frame exactly when the map from the algebra that takes `1` to it is a
quasi-isomorphism. -/
theorem isFrame_iff_exists_quasiIsomorphism {R : CommDGAlgCat.{u} k} {N : DGModule R.obj}
    (v : N.cycles 0) : IsFrame N v ↔ ∃ f : (SemifreeModule.unit R.obj).toDGModule ⟶ N,
      DGModule.quasiIsomorphisms R.obj f ∧ f.toLinearMap (oneCycle R).1 = v.1 := by
  have hv := (cycleLift_single v 1).trans (one_smul _ _)
  refine (isFrame_iff_quasiIsomorphisms_cycleLift v).trans
    ⟨fun h => ⟨_, h, hv⟩, fun ⟨f, h, hf⟩ => ?_⟩
  exact (SemifreeModule.hom_ext _ fun _ => hf.trans hv.symm : f = cycleLift v) ▸ h

/-- The algebra is framed by `1`. -/
theorem isFrame_oneCycle (R : CommDGAlgCat.{u} k) :
    IsFrame (SemifreeModule.unit R.obj).toDGModule (oneCycle R) :=
  (isFrame_iff_exists_quasiIsomorphism _).2
    ⟨𝟙 _, fun _ => ⟨fun z hz => ⟨z, hz, (sub_self z).symm ▸ zero_mem _⟩, fun _ _ h => h⟩, rfl⟩

/-- Every algebra has a frame as a module over itself, whether or not its differential is zero. -/
theorem exists_isFrame_unit (R : CommDGAlgCat.{u} k) :
    ∃ v, IsFrame (SemifreeModule.unit R.obj).toDGModule v :=
  ⟨oneCycle R, isFrame_oneCycle R⟩

/-- Zero frames no module over an algebra whose homology is not zero. -/
theorem not_isFrame_zero {R : CommDGAlgCat.{u} k} (N : DGModule R.obj)
    (h : (1 : R.obj.carrier) ∉ (R.obj.deg 1).toAddSubgroup.map R.obj.d.toAddMonoidHom) :
    ¬ IsFrame N 0 := by
  intro h0
  obtain ⟨b, hb, e⟩ := (h0 0).2 1 (SetLike.one_mem_graded _) (DGAlgCat.d_unit _)
    (by simp)
  exact h ⟨b, hb, e⟩

variable [Algebra ℚ k]

/-- For an element of square zero the exponential is `1 + n`. -/
theorem nilpotentExp_of_sq_eq_zero {R : Type u} [CommRing R] [Algebra k R] (n : R)
    (h : n ^ 2 = 0) : nilpotentExp (k := k) n = 1 + n := by
  let : Module ℚ R := Module.compHom R (algebraMap ℚ k)
  change IsNilpotent.exp n = _
  rw [IsNilpotent.exp_eq_sum h, Finset.sum_range_succ, Finset.sum_range_one]
  simp

/-- The exponential of zero is one. -/
theorem nilpotentExp_zero {R : Type u} [CommRing R] [Algebra k R] :
    nilpotentExp (k := k) (0 : R) = 1 := by
  rw [nilpotentExp_of_sq_eq_zero (k := k) (0 : R) (by simp), add_zero]

/-- The exponential turns sums of nilpotent elements into products. -/
theorem nilpotentExp_add {R : Type u} [CommRing R] [Algebra k R] {m n : R} (hm : IsNilpotent m)
    (hn : IsNilpotent n) :
    nilpotentExp (k := k) (m + n) = nilpotentExp (k := k) m * nilpotentExp (k := k) n :=
  let : Module ℚ R := Module.compHom R (algebraMap ℚ k)
  IsNilpotent.exp_add_of_commute (Commute.all m n) hm hn

/-- Every cycle of the algebra of a point is one of the algebra of the value there. -/
theorem tupleCycle_surjective {Y : Prestack k} (F : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌)
    (y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌) {M : SemifreeTuple k}
    (hM : tupleOf ((Prestack.sectionMap Y F).app _ y) = M) :
    Function.Surjective (tupleCycle F y hM) := by
  intro a
  have hA : M.alg.1 = (simplexAlgebra y.1.2 0).1 := by
    rw [← hM]
    exact congrArg (fun σ => (simplexAlgebra σ 0).1)
      (show (moduleFamilyToAlgebra k).app _ ((Prestack.sectionMap Y F).app _ y) = y.1.2 from
        ConcreteCategory.congr_hom
          (NatTrans.congr_app (sectionMap_moduleFamilyToAlgebra F) _) y)
  refine ⟨((degreeZeroCycles (k := k)).mapIso (eqToIso hA)).inv.hom a, ?_⟩
  exact ((degreeZeroCycles (k := k)).mapIso (eqToIso hA)).inv_hom_id_apply a

/-- A sheaf has one module at every dg point. -/
theorem card_index_eq_one {Y : Prestack k} (F : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌)
    (y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌) {M : SemifreeTuple k}
    (hM : tupleOf ((Prestack.sectionMap Y F).app _ y) = M) : M.index.card = 1 := by
  rw [← hM]
  exact congrArg (fun o : ComposableArrows FinPtd.{u + 1} 0 => (o.obj 0).card)
    (ConcreteCategory.congr_hom
      (NatTrans.congr_app (Prestack.sectionMap_comp_toNFin F) (op ⦋0⦌)) y)

/-- Every dg point of the de Rham prestack of the line has a lift. -/
theorem exists_lift
    (e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌)
    (y : (Prestack.dgPoints (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌)
    {M : SemifreeTuple k} (hM : tupleOf ((Prestack.sectionMap _ e).app _ y) = M) :
    ∃ a, reducedClass y (tupleCycle e y hM a) = ClassicalPrestack.affineLine.coord k
      ((y.1.1.1.1 : ComposableArrows (ClassicalPrestack.affineLine k).obj 0).obj 0) :=
  ((reducedClass_surjective y).comp (tupleCycle_surjective e y hM)) _

variable (k) in
/-- There is an exponential D-module over every ring containing `ℚ`. -/
theorem exists_isExponentialDModule :
    ∃ e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌,
      IsExponentialDModule e :=
  ⟨exponentialCrystal k, isExponentialDModule_exponentialCrystal k⟩

/-- An exponential D-module has a frame at every dg point. -/
theorem exists_isFrame
    {e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}
    (he : IsExponentialDModule e)
    (y : (Prestack.dgPoints (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌)
    (M : SemifreeTuple k) (hM : tupleOf ((Prestack.sectionMap _ e).app _ y) = M)
    (j : Fin M.index.card) : ∃ v, IsFrame (levelModule M j) v := by
  obtain ⟨s, hs, -⟩ := he
  obtain ⟨a, ha⟩ := exists_lift e y hM
  exact ⟨_, (hs y M hM j).1 ⟨a, ha⟩⟩

/-- The lifts of the element given by a dg point of the de Rham prestack of the line, as cycles of
the algebra of the value of a sheaf there. -/
abbrev PointLift (e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌)
    (y : (Prestack.dgPoints (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌)
    {M : SemifreeTuple k} (hM : tupleOf ((Prestack.sectionMap _ e).app _ y) = M) : Type u :=
  {a : zeroCycles M.alg.1 //
    reducedClass y (tupleCycle e y hM a) = ClassicalPrestack.affineLine.coord k _}

/-- The class of a cycle of the algebra of a tuple, at level zero of the forms. -/
abbrev levelClass (M : SemifreeTuple k) (a : zeroCycles M.alg.1) :
    zeroHomology ((tensorForms M.alg.1).obj (op ⦋0⦌)) :=
  toZeroHomology _ (((degreeZeroCycles (k := k)).map ((constIncl M.alg.1).app (op ⦋0⦌))).hom a)

variable (k) in
/-- **The sign of the transport**: the exponential of an `n` of square zero is `1 + n`, so the
frames of an exponential D-module at two lifts that differ by `n` differ by the factor `1 + n`. -/
theorem exists_frames_of_sq_eq_zero :
    (∀ {R : Type u} [CommRing R] [Algebra k R] (n : R), n ^ 2 = 0 →
      nilpotentExp (k := k) n = 1 + n) ∧
    ∀ e, IsExponentialDModule (k := k) e → ∀ y M (hM : tupleOf (_ : moduleFamily k _⦋0⦌) = M) j,
      ∃ s : PointLift e y hM → (levelModule M j).cycles 0, (∀ a, IsFrame (levelModule M j) (s a)) ∧
        ∀ a b, levelClass M (b.1 - a.1) ^ 2 = 0 →
          (QuotientAddGroup.mk (s b) : (levelModule M j).homology 0) =
            (1 + levelClass M (b.1 - a.1)) • QuotientAddGroup.mk (s a) := by
  refine ⟨fun n h => nilpotentExp_of_sq_eq_zero n h, fun e he y M hM j => ?_⟩
  obtain ⟨s, hs, -⟩ := he
  refine ⟨s y M hM j, (hs y M hM j).1, fun a b h => ?_⟩
  rw [← nilpotentExp_of_sq_eq_zero (k := k) _ h]
  exact (hs y M hM j).2 a b ((IsNilpotent.map_iff
    (f := zeroHomologyMap ((constIncl M.alg.1).app (op ⦋0⦌)))
      (zeroHomologyMap_constIncl_bijective M.alg.1).1).1 ⟨2, h⟩)

/-- Over a nontrivial ring some sheaf on the de Rham prestack of the line, the zero sheaf, is no
exponential D-module. -/
theorem exists_not_isExponentialDModule [Nontrivial k] :
    ∃ e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌,
      ¬ IsExponentialDModule e := by
  let a := algebraVertex (groundSemifree k)
  let A : CommAlgCat.{u} k :=
    ComposableArrows.obj' ((animatedAlgebras.reducedPiZero k).app _ ((toAnimated k).app _ a)) 0
  let q : (ClassicalPrestack.affineLine k).deRham.points _⦋0⦌ :=
    ⟨(ComposableArrows.mk₀ (ClassicalPrestack.affineLine.point k A 0), (toAnimated k).app _ a),
      ComposableArrows.ext₀ rfl⟩
  let y : (Prestack.dgPoints (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌ :=
    ⟨(q, a), rfl⟩
  obtain ⟨e, he⟩ := Prestack.exists_zero_value _ y rfl
  refine ⟨e, fun h => ?_⟩
  obtain ⟨v, hv⟩ := exists_isFrame h y _ he (0 : Fin 1)
  have hv0 : v = 0 := Subtype.ext (Finsupp.ext fun i : PEmpty.{u + 1} => i.elim)
  subst hv0
  refine not_isFrame_zero _ ?_ hv
  rintro ⟨b, -, hb⟩
  have hι := DGModule.constIncl_zero_bijective (R := groundAlgebra k)
  obtain ⟨c, rfl⟩ := hι.2 b
  have h := hι.1 ((((constIncl (groundAlgebra k)).app (op ⦋0⦌)).hom.map_d c).trans
    (hb.trans (map_one _).symm))
  exact zero_ne_one (α := k) h

section RankTwo

/-- The differential of the free module of rank two over the ground field vanishes. -/
theorem d_rankTwo (x : Bool →₀ (groundAlgebra ℚ).obj.carrier) :
    SemifreeModule.extendD (groundAlgebra ℚ).obj
      (fun _ : Bool => (0 : Bool →₀ (groundAlgebra ℚ).obj.carrier)) x = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => exact map_zero _
  | add x y hx hy => rw [map_add, hx, hy, add_zero]
  | single i c =>
    rw [SemifreeModule.extendD_single, smul_zero, add_zero,
      show (groundAlgebra ℚ).obj.d c = 0 from rfl, Finsupp.single_zero]

/-- The first generator of a free module of rank two is not a frame. -/
theorem not_isFrame_of_rank_two
    (v : (SemifreeModule.free (groundAlgebra ℚ).obj (ι := Bool) fun _ => 0).toDGModule.cycles 0)
    (hv : ∀ i, DFunLike.coe (F := Bool →₀ (groundAlgebra ℚ).obj.carrier) v.1 i =
      if i = true then 1 else 0) :
    ¬ IsFrame (SemifreeModule.free (groundAlgebra ℚ).obj (ι := Bool) fun _ => 0).toDGModule v :=
  fun h => by
    have hz : (Finsupp.single false 1 : Bool →₀ (groundAlgebra ℚ).obj.carrier) ∈
        (SemifreeModule.free (groundAlgebra ℚ).obj (ι := Bool) fun _ => 0).toDGModule.cycles 0 := by
      refine ⟨fun i => ?_, d_rankTwo _⟩
      show (Finsupp.single false (1 : (groundAlgebra ℚ).obj.carrier)) i ∈ _
      cases i
      · rw [Finsupp.single_eq_same]
        exact (sub_zero (0 : ℤ)).symm ▸ SetLike.one_mem_graded (groundAlgebra ℚ).obj.deg
      · rw [Finsupp.single_eq_of_ne (by decide)]
        exact zero_mem _
    obtain ⟨r, _, _, w, _, hw⟩ := (h 0).1 _ hz
    have h' := congrArg (fun x : Bool →₀ (groundAlgebra ℚ).obj.carrier => x false)
      ((d_rankTwo w).symm.trans hw)
    change (0 : (groundAlgebra ℚ).obj.carrier) =
      r * DFunLike.coe (F := Bool →₀ (groundAlgebra ℚ).obj.carrier) v.1 false -
        (Finsupp.single false (1 : (groundAlgebra ℚ).obj.carrier)) false at h'
    rw [hv, if_neg (by decide), mul_zero, Finsupp.single_eq_same, zero_sub] at h'
    exact one_ne_zero (α := ℚ) (neg_eq_zero.1 h'.symm)

end RankTwo

section StructureSheaf

/-- The affine line over `ℚ`. -/
abbrev line : ClassicalPrestack ℚ := ClassicalPrestack.affineLine ℚ

variable (R : {R : CommDGAlgCat.{0} ℚ // IsSemifree R}) (z : R.1.zeroCycles)

/-- The class of a lift at the point of a cycle is its class in the reduced ring. -/
theorem reducedClass_pointAt (a : R.1.zeroCycles) :
    reducedClass (pointAt R z) a = residue R a := rfl

/-- The section of the structure sheaf is that of the unit tuples. -/
theorem sectionMap_structureSheaf (Y : Prestack ℚ) :
    Prestack.sectionMap Y (Prestack.structureSheaf Y) =
      Prestack.dgPoints.algebra Y ≫ unitSection ℚ :=
  (homVertexEquiv _ _).symm_apply_apply _

/-- Its tuple at a point of the line is the unit tuple. -/
theorem tupleOf_structureSheaf :
    tupleOf ((Prestack.sectionMap line.deRham (Prestack.structureSheaf line.deRham)).app _
      (pointAt R z)) = unitTuple R := by
  rw [sectionMap_structureSheaf]
  rfl

variable {R}

/-- The polynomials in one variable. -/
abbrev linePoly : {R : CommDGAlgCat.{0} ℚ // IsSemifree R} := polynomialDGAlgebra ℚ 1

/-- The equation of a double origin. -/
abbrev doubleEquation : Fin 1 → MvPolynomial (Fin 1) ℚ := fun _ => MvPolynomial.X 0 ^ 2

/-- The algebra of a double origin, semifree. -/
abbrev doublePoint : {R : CommDGAlgCat.{0} ℚ // IsSemifree R} :=
  ⟨Koszul.algebra doubleEquation, CellExtension.isSemifree_total _
    (CellExtension.isSemifree_total _ (isSemifree_groundAlgebra ℚ))⟩

/-- Its coordinate. -/
abbrev nilCoordinate : doublePoint.1.zeroCycles := Koszul.coordinate doubleEquation 0

/-- The coordinate squares to zero. -/
theorem nilCoordinate_sq : toZeroHomology _ nilCoordinate ^ 2 = 0 := by
  have h : Presentation.classMap (Koszul.coordinate doubleEquation) (MvPolynomial.X 0) =
      toZeroHomology _ nilCoordinate := congrArg _ (MvPolynomial.aeval_X _ _)
  rw [← h, ← map_pow, ← RingHom.mem_ker, Koszul.ker_classMap]
  exact Ideal.subset_span ⟨0, rfl⟩

/-- The coordinate is not zero. -/
theorem nilCoordinate_ne_zero : toZeroHomology _ nilCoordinate ≠ 0 := by
  have h : Presentation.classMap (Koszul.coordinate doubleEquation) (MvPolynomial.X 0) =
      toZeroHomology _ nilCoordinate := congrArg _ (MvPolynomial.aeval_X _ _)
  rw [← h, Ne, ← RingHom.mem_ker, Koszul.ker_classMap, Set.range_unique,
    Ideal.mem_span_singleton']
  rintro ⟨a, ha⟩
  have := congrArg (MvPolynomial.coeff (Finsupp.single 0 1)) ha
  rw [show (doubleEquation default : MvPolynomial (Fin 1) ℚ) =
    MvPolynomial.monomial (Finsupp.single 0 2) 1 from MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.coeff_mul_monomial', if_neg (by simp [Finsupp.single_le_iff])] at this
  simp at this

/-- Its class in the reduced algebra is zero. -/
theorem reducedClass_nilCoordinate :
    reducedClass (pointAt doublePoint nilCoordinate) nilCoordinate = 0 :=
  (reducedClass_eq_zero_iff (pointAt doublePoint nilCoordinate) nilCoordinate).2
    ⟨2, nilCoordinate_sq⟩

/-- The constants of a cycle that bounds bound. -/
theorem level_mem_zeroBoundaries {T : {R : CommDGAlgCat.{0} ℚ // IsSemifree R}}
    {x : T.1.zeroCycles} (h : toZeroHomology _ x = 0) :
    toZeroHomology _ (((degreeZeroCycles (k := ℚ)).map ((constIncl T.1).app (op ⦋0⦌))).hom x) =
      0 := by
  obtain ⟨w, hw, e⟩ := Ideal.Quotient.eq_zero_iff_mem.1 h
  exact Ideal.Quotient.eq_zero_iff_mem.2 ⟨((constIncl T.1).app (op ⦋0⦌)).hom.toAlgHom w,
    ((constIncl T.1).app (op ⦋0⦌)).hom.map_mem hw,
    (((constIncl T.1).app (op ⦋0⦌)).hom.map_d w).symm.trans (congrArg _ e)⟩

/-- An equation between classes of the unit module gives one in the algebra. -/
theorem exists_boundary_coefficient (T : {R : CommDGAlgCat.{0} ℚ // IsSemifree R})
    (va vb : (UnitLevel.module T).cycles 0) (c : (UnitLevel.algebraZero T).zeroCycles)
    (h : (QuotientAddGroup.mk vb : (UnitLevel.module T).homology 0) =
      toZeroHomology _ c • (QuotientAddGroup.mk va : (UnitLevel.module T).homology 0)) :
    ∃ q ∈ T.1.obj.deg 1, T.1.obj.d q = UnitLevel.coefficient T vb.1 -
      (pointValue T.1).hom.toAlgHom c.1 * UnitLevel.coefficient T va.1 := by
  obtain ⟨q, hq, e⟩ := UnitLevel.coefficient_mem_boundaries T (x := vb.1 - c.1 • va.1)
    (AddSubgroup.mem_addSubgroupOf.1 (QuotientAddGroup.eq_iff_sub_mem.1 h))
  exact ⟨q, hq, e.trans ((map_sub _ _ _).trans
    (congrArg₂ (· - ·) rfl (UnitLevel.coefficient_smul T c.1 va.1)))⟩

set_option maxHeartbeats 1000000 in
/-- The structure sheaf, with the trivial connection, is not the exponential D-module. -/
theorem not_isExponentialDModule_structureSheaf :
    ¬ IsExponentialDModule (k := ℚ) (Prestack.structureSheaf line.deRham) := by
  rintro ⟨s, hs, he⟩
  have pv : ∀ (T : {R : CommDGAlgCat.{0} ℚ // IsSemifree R}) (w : T.1.obj.carrier),
      (pointValue T.1).hom.toAlgHom (((constIncl T.1).app (op ⦋0⦌)).hom.toAlgHom w) = w :=
    fun T w => (AlgEquiv.ofBijective _ (bijective_constants_zero T.1)).symm_apply_apply w
  -- the frame of a lift, read in the algebra
  let σ : ∀ (T : {R : CommDGAlgCat.{0} ℚ // IsSemifree R}) (w a : T.1.zeroCycles),
      residue T a = residue T w → T.1.zeroCycles := fun T w a h =>
    UnitLevel.cycleCoefficient T
      (s (pointAt T w) (unitTuple T) (tupleOf_structureSheaf T w) (0 : Fin 1) ⟨a, h⟩)
  have unit : ∀ T w a h, IsUnit (toZeroHomology _ (σ T w a h)) := by
    intro T w a h
    obtain ⟨r, hr, hdr, hb⟩ := ((hs (pointAt T w) (unitTuple T) (tupleOf_structureSheaf T w)
      (0 : Fin 1)).1 ⟨a, h⟩ 0).1 _ (UnitLevel.gen T).2
    obtain ⟨q, hq, e⟩ := UnitLevel.coefficient_mem_boundaries T hb
    have e := e.trans ((map_sub _ _ _).trans (congrArg₂ (· - ·) (UnitLevel.coefficient_smul T r _)
      (UnitLevel.coefficient_gen T)))
    refine IsUnit.of_mul_eq_one_right (toZeroHomology _ ⟨(pointValue T.1).hom.toAlgHom r,
      (pointValue T.1).hom.map_mem hr, ((pointValue T.1).hom.map_d r).symm.trans
        ((congrArg _ hdr).trans (map_zero _))⟩) ?_
    rw [← map_mul, ← map_one (toZeroHomology T.1)]
    exact Ideal.Quotient.eq.2 ⟨q, hq, e⟩
  -- the transport
  have trans : ∀ T w a b ha hb, CommDGAlgCat.toZeroHomology _ (b - a) ^ 2 = 0 →
      CommDGAlgCat.toZeroHomology _ (σ T w b hb) =
        (1 + CommDGAlgCat.toZeroHomology _ (b - a)) *
          CommDGAlgCat.toZeroHomology _ (σ T w a ha) := by
    intro T w a b ha hb hn
    let n : (UnitLevel.algebraZero T).zeroCycles :=
      ((degreeZeroCycles (k := ℚ)).map ((constIncl T.1).app (op ⦋0⦌))).hom
        (show T.1.zeroCycles from b - a)
    have h := (hs (pointAt T w) (unitTuple T) (tupleOf_structureSheaf T w) (0 : Fin 1)).2
      ⟨a, ha⟩ ⟨b, hb⟩ ⟨2, hn⟩
    have hn' : CommDGAlgCat.toZeroHomology _ n ^ 2 = 0 :=
      (map_pow (CommDGAlgCat.toZeroHomology _) n 2).symm.trans
        ((congrArg _ (map_pow _ _ 2).symm).trans
          (level_mem_zeroBoundaries ((map_pow _ _ 2).trans hn)))
    obtain ⟨q, hq, e⟩ := exists_boundary_coefficient T _ _ (1 + n) (h.trans (congrArg (· • _)
      ((nilpotentExp_of_sq_eq_zero (k := ℚ) _ hn').trans
        ((congrArg (· + _) (map_one (CommDGAlgCat.toZeroHomology _)).symm).trans
          (map_add (CommDGAlgCat.toZeroHomology _) 1 n).symm))))
    rw [← map_one (CommDGAlgCat.toZeroHomology T.1), ← map_add, ← map_mul]
    refine Ideal.Quotient.eq.2 ?_
    refine ⟨q, hq, e.trans ?_⟩
    show _ - _ = _ - (1 + (b - a : T.1.zeroCycles).1) * _
    rw [show (1 + n).1 = 1 + n.1 from rfl, map_add, map_one,
      show (pointValue T.1).hom.toAlgHom n.1 = (b - a : T.1.zeroCycles).1 from pv T _]
    rfl
  -- along a map of algebras
  have pin : ∀ (T : {R : CommDGAlgCat.{0} ℚ // IsSemifree R}) (w : T.1.zeroCycles) y
      (hy : y = pointAt T w) (hM : tupleOf ((Prestack.sectionMap line.deRham
        (Prestack.structureSheaf line.deRham)).app _ y) = unitTuple T) (a : T.1.zeroCycles)
      (h : residue T a = residue T w), ∃ h', UnitLevel.cycleCoefficient T
        (s y (unitTuple T) hM (0 : Fin 1) ⟨a, h'⟩) = σ T w a h := by
    rintro T w y rfl hM a h
    exact ⟨h, rfl⟩
  have edge : ∀ (T U : {R : CommDGAlgCat.{0} ℚ // IsSemifree R}) (ψ : T.1 ⟶ U.1) w a b h h',
      b = zeroCyclesMap ψ a →
      CommDGAlgCat.toZeroHomology _ (σ U (zeroCyclesMap ψ w) b h') =
        CommDGAlgCat.toZeroHomology _ (zeroCyclesMap ψ (σ T w a h)) := by
    intro T U ψ w a b h h' hab
    let ε := pointEdge w ψ
    have hM := (congrArg (fun y => tupleOf ((Prestack.sectionMap line.deRham
      (Prestack.structureSheaf line.deRham)).app _ y)) (δ_one_pointEdge w ψ)).trans
        (tupleOf_structureSheaf T w)
    have hM' := (congrArg (fun y => tupleOf ((Prestack.sectionMap line.deRham
      (Prestack.structureSheaf line.deRham)).app _ y)) (δ_zero_pointEdge w ψ)).trans
        (tupleOf_structureSheaf U (zeroCyclesMap ψ w))
    obtain ⟨pa, ea⟩ := pin T w _ (δ_one_pointEdge w ψ) hM a h
    obtain ⟨pb, eb⟩ := pin U (zeroCyclesMap ψ w) _ (δ_zero_pointEdge w ψ) hM' b h'
    have hf : moduleEdgeMap ((Prestack.sectionMap line.deRham
        (Prestack.structureSheaf line.deRham)).app _ ε) =
          unitLevelHom (formsMap ψ (op ⦋0⦌)) := UnitLevel.moduleEdgeMap_algebraEdge ψ
    have hb := he ε hM hM' (0 : Fin 1) (0 : Fin 1) ((congrArg (fun g => g.indexHom (0 : Fin 1))
      hf).trans rfl) ⟨a, pa⟩ ⟨b, pb⟩ (by
        refine Eq.trans ?_ (congrArg (fun g => ((degreeZeroCycles (k := ℚ)).map g).hom
          (((degreeZeroCycles (k := ℚ)).map ((constIncl T.1).app (op ⦋0⦌))).hom a))
            (congrArg (fun F => F.algHom) hf).symm)
        subst hab
        exact (Subtype.ext (congrArg (fun g : T.1 ⟶ (tensorForms U.1).obj (op ⦋0⦌) =>
          g.hom.toAlgHom a.1) (constIncl_formsMap ψ (op ⦋0⦌)))).symm)
    obtain ⟨q, hq, e⟩ := UnitLevel.coefficient_mem_boundaries U hb
    rw [← ea, ← eb]
    refine Eq.symm ?_
    refine Ideal.Quotient.eq.2 ?_
    refine ⟨q, hq, ?_⟩
    refine e.trans ((map_sub _ _ _).trans ?_)
    rw [hf]
    exact congrArg₂ (· - ·) (UnitLevel.coefficient_map ψ (0 : Fin 1) (0 : Fin 1) _ _) rfl
  let X : linePoly.1.zeroCycles :=
    ⟨(MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ), mem_degreeZeroDeg_zero _, rfl⟩
  let c := σ linePoly X X rfl
  have hc : MvPolynomial.totalDegree (DGExamples.lineIso (CommDGAlgCat.toZeroHomology _ c)) = 0 :=
    ((MvPolynomial.isUnit_iff_totalDegree_of_isReduced).1
      ((unit linePoly X X rfl).map DGExamples.lineIso)).2
  obtain ⟨r, hr⟩ : ∃ r : ℚ, CommDGAlgCat.toZeroHomology _ c = algebraMap ℚ _ r := ⟨_,
    DGExamples.lineIso.injective ((MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 hc).trans
      (DGExamples.lineIso.commutes _).symm)⟩
  have hx : ∀ (v : doublePoint.1.zeroCycles), zeroCyclesMap (polyMap v) X = v := fun v =>
    Subtype.ext (Presentation.substitution_X _ 0)
  have h0 : residue doublePoint (0 : doublePoint.1.zeroCycles) =
      residue doublePoint nilCoordinate := residue_eq (by
    rw [sub_zero]; exact ⟨2, nilCoordinate_sq⟩)
  have const : ∀ (v : doublePoint.1.zeroCycles) (hv : residue doublePoint v =
      residue doublePoint (zeroCyclesMap (polyMap v) X)),
      CommDGAlgCat.toZeroHomology _ (σ doublePoint _ v hv) = algebraMap ℚ _ r := fun v hv => by
    rw [edge linePoly doublePoint (polyMap v) X X v rfl hv (hx v).symm]
    exact ((zeroHomologyMap (polyMap v)).congr_arg hr).trans
      ((zeroHomologyMap (polyMap v)).commutes r)
  let w₀ := zeroCyclesMap (polyMap (0 : doublePoint.1.zeroCycles)) X
  let w₁ := zeroCyclesMap (polyMap nilCoordinate) X
  have hw : residue doublePoint w₀ = residue doublePoint w₁ := by
    rw [show w₀ = 0 from hx 0, show w₁ = nilCoordinate from hx _]
    exact h0
  have h₀ : residue doublePoint 0 = residue doublePoint w₀ := congrArg _ (hx 0).symm
  have h₁ : residue doublePoint nilCoordinate = residue doublePoint w₁ :=
    congrArg _ (hx nilCoordinate).symm
  obtain ⟨h', e⟩ := pin doublePoint w₁ _ (pointAt_eq hw) (tupleOf_structureSheaf doublePoint w₀) 0
    (h₀.trans hw)
  have key := trans doublePoint w₁ 0 nilCoordinate (h₀.trans hw) h₁
    (by rw [sub_zero]; exact nilCoordinate_sq)
  rw [← e] at key
  have key' : CommDGAlgCat.toZeroHomology _ (σ doublePoint w₁ nilCoordinate h₁) =
      (1 + CommDGAlgCat.toZeroHomology _ nilCoordinate) *
        CommDGAlgCat.toZeroHomology _ (σ doublePoint w₀ 0 h₀) := by
    rw [sub_zero] at key
    exact key
  rw [const _ h₁, const _ h₀, add_mul, one_mul, left_eq_add] at key'
  have hr0 : r ≠ 0 := fun h => by
    have hu := (unit linePoly X X rfl).map DGExamples.lineIso
    rw [show CommDGAlgCat.toZeroHomology _ c = _ from hr, h, map_zero, map_zero] at hu
    exact not_isUnit_zero hu
  exact nilCoordinate_ne_zero ((((Ne.isUnit hr0).map (algebraMap ℚ _)).mul_left_eq_zero).1 key')

end StructureSheaf

section Values

open scoped TensorProduct

section Bases

variable {A M N P I J K : Type*} [CommRing A] [AddCommGroup M] [Module A M] [AddCommGroup N]
  [Module A N] [AddCommGroup P] [Module A P] [Nonempty I] {v : I → M}
  (hv : ∀ i, Function.Bijective fun r : A => r • v i)
include hv

/-- Modules with bases that change by the same factors are isomorphic. -/
theorem exists_equiv_of_bases {w : I → N} (hw : ∀ i, Function.Bijective fun r : A => r • w i)
    (h : ∀ i i', ∃ r : A, v i' = r • v i ∧ w i' = r • w i) :
    ∃ θ : M ≃ₗ[A] N, ∀ i, θ (v i) = w i := by
  obtain ⟨i⟩ := ‹Nonempty I›
  let a : A ≃ₗ[A] M := .ofBijective (LinearMap.toSpanSingleton A M (v i)) (hv i)
  let b : A ≃ₗ[A] N := .ofBijective (LinearMap.toSpanSingleton A N (w i)) (hw i)
  refine ⟨a.symm.trans b, fun i' => ?_⟩
  obtain ⟨r, hr, e⟩ := h i i'
  exact (congrArg b (a.symm_apply_eq.2 hr)).trans e.symm

/-- A module whose bases change by the products of the factors of two others is their tensor
product. -/
theorem exists_tensorEquiv_of_bases [Nonempty J] {w : J → N} {u : K → P} {s : I → J → K}
    (hw : ∀ j, Function.Bijective fun r : A => r • w j)
    (hu : ∀ l, Function.Bijective fun r : A => r • u l)
    (h : ∀ i i' j j', ∃ r c : A, v i' = r • v i ∧ w j' = c • w j ∧
      u (s i' j') = (r * c) • u (s i j)) :
    ∃ μ : M ⊗[A] N ≃ₗ[A] P, ∀ i j, μ (v i ⊗ₜ w j) = u (s i j) := by
  have hvw (p : I × J) : Function.Bijective fun r : A => r • (v p.1 ⊗ₜ[A] w p.2) := by
    let a : A ≃ₗ[A] M := .ofBijective (LinearMap.toSpanSingleton A M (v p.1)) (hv p.1)
    let b : A ≃ₗ[A] N := .ofBijective (LinearMap.toSpanSingleton A N (w p.2)) (hw p.2)
    refine (congrArg Function.Bijective (funext fun r => ?_)).mp
      ((TensorProduct.lid A A).symm.trans (TensorProduct.congr a b)).bijective
    change ((1 : A) • v p.1) ⊗ₜ[A] (r • w p.2) = _
    rw [one_smul, TensorProduct.tmul_smul]
  obtain ⟨μ, hμ⟩ := exists_equiv_of_bases hvw (w := fun p => u (s p.1 p.2)) (fun _ => hu _)
    fun p q => by
      obtain ⟨r, c, hr, hc, e⟩ := h p.1 q.1 p.2 q.2
      exact ⟨r * c, by rw [hr, hc, TensorProduct.smul_tmul_smul], e⟩
  exact ⟨μ, fun i j => hμ (i, j)⟩

end Bases

/-- Lifts of a class differ by a nilpotent. -/
theorem isNilpotent_sub {p : (semifreeClasses k).Elements} (a b : ClassLift p) :
    IsNilpotent (toZeroHomology p.1.1 (b.1 - a.1)) := by
  refine (reducedClass_eq_zero_iff ((linePoints k).app _ (nerveEquiv.symm p)) (b.1 - a.1)).1
    ((reducedClass_linePoints p _).trans ?_)
  exact (map_sub (((CommAlgCat.toReduction k).app _).hom.comp (RanContractible.cycleClass p.1))
    b.1 a.1).trans (sub_eq_zero.2 (b.2.trans a.2.symm))

/-- The image of a lift along a map of semifree algebras with classes. -/
def mapLift {p q : (semifreeClasses k).Elements} (f : p ⟶ q) (a : ClassLift p) : ClassLift q :=
  ⟨zeroCyclesMap (underlyingAlgMap f.val) a.1,
    (congrArg ((CommAlgCat.toReduction k).app _).hom
      (RanContractible.semifreePiZero_map_cycleClass f.val a.1).symm).trans
        ((congrArg ((reducedSemifreePiZero k).map f.val).hom a.2).trans f.property)⟩

/-- The homology of degree zero of the value of a sheaf at a semifree algebra with a class. -/
abbrev Value (e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌)
    (p : (semifreeClasses k).Elements) : Type u :=
  (classesPair e p).module.toDGModule.homology 0

omit [Algebra ℚ k] in
/-- Every dg point of the de Rham prestack of the line is a semifree algebra with a class. -/
theorem exists_linePoints_eq
    (y : (Prestack.dgPoints (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌) :
    ∃ p : (semifreeClasses k).Elements, (linePoints k).app (op ⦋0⦌) (nerveEquiv.symm p) = y :=
  exists_linePoints_vertex y

/-- The pair of a semifree algebra with a class is what the sheaf gives at that dg point. -/
theorem tupleOf_linePoints
    (e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌)
    (p : (semifreeClasses k).Elements) :
    tupleOf ((Prestack.sectionMap _ e).app _ ((linePoints k).app (op ⦋0⦌) (nerveEquiv.symm p))) =
      (classesPair e p).tuple :=
  tupleOf_classesFamily e p

variable {e e' : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}

/-- Two exponential D-modules have the same values on homology of degree zero, naturally in the
point. -/
theorem exists_valueEquiv (he : IsExponentialDModule e) (he' : IsExponentialDModule e') :
    ∃ θ : ∀ p : (semifreeClasses k).Elements, Value e p ≃ₗ[p.1.1.zeroHomology] Value e' p,
      ∀ {p q} (f : p ⟶ q) v, classesPush e' f (θ p v) = θ q (classesPush e f v) := by
  obtain ⟨v, hv, hexp, hpush⟩ := he.exists_classes
  obtain ⟨v', hv', hexp', hpush'⟩ := he'.exists_classes
  have H (p : (semifreeClasses k).Elements) :=
    have := nonempty_classLift p
    exists_equiv_of_bases (hv p) (hv' p) fun a b =>
      ⟨_, hexp p a b (isNilpotent_sub a b), hexp' p a b (isNilpotent_sub a b)⟩
  choose θ hθ using H
  refine ⟨θ, fun {p q} f x => ?_⟩
  obtain ⟨a⟩ := nonempty_classLift p
  obtain ⟨r, rfl⟩ := (hv p a).2 x
  have h : zeroCyclesMap (underlyingAlgMap f.val) a.1 = (mapLift f a).1 := rfl
  simp only [map_smul, map_smulₛₗ, hθ, hpush f a _ h, hpush' f a _ h]

/-- A semifree algebra `R` with a class `x` in its reduced components. -/
abbrev ofClass (R : (semifreeAlgebras k).Obj) (x : (reducedSemifreePiZero k).obj R) :
    (semifreeClasses k).Elements :=
  ⟨R, x⟩

/-- The sum of lifts of two classes, as a lift of the sum. -/
def addLift {R : (semifreeAlgebras k).Obj} {x y : (reducedSemifreePiZero k).obj R}
    (a : ClassLift (ofClass R x)) (b : ClassLift (ofClass R y)) : ClassLift (ofClass R (x + y)) :=
  ⟨a.1 + b.1, (map_add (((CommAlgCat.toReduction k).app _).hom.comp
    (RanContractible.cycleClass R)) a.1 b.1).trans (congrArg₂ (· + ·) a.2 b.2)⟩

/-- The factors between frames at sums of lifts are the products of the factors. -/
theorem nilpotentExp_addLift {R : (semifreeAlgebras k).Obj}
    {x y : (reducedSemifreePiZero k).obj R} (a a' : ClassLift (ofClass R x))
    (b b' : ClassLift (ofClass R y)) :
    nilpotentExp (k := k) (toZeroHomology R.1 ((addLift a' b').1 - (addLift a b).1)) =
      nilpotentExp (k := k) (toZeroHomology R.1 (a'.1 - a.1)) *
        nilpotentExp (k := k) (toZeroHomology R.1 (b'.1 - b.1)) := by
  rw [← nilpotentExp_add (isNilpotent_sub a a') (isNilpotent_sub b b'), ← map_add]
  exact congrArg (fun z => nilpotentExp (k := k) (toZeroHomology R.1 z))
    (add_sub_add_comm a'.1 b'.1 a.1 b.1)

/-- A product of the values of a sheaf at classes, with values at their sum, that commutes with the
maps of semifree algebras. -/
def IsNaturalProduct (μ : ∀ (R : (semifreeAlgebras k).Obj) (x y : (reducedSemifreePiZero k).obj R),
    Value e (ofClass R x) ⊗[R.1.zeroHomology] Value e (ofClass R y) ≃ₗ[R.1.zeroHomology]
      Value e (ofClass R (x + y))) : Prop :=
  ∀ {R S : (semifreeAlgebras k).Obj} {x y : (reducedSemifreePiZero k).obj R}
    {x' y' : (reducedSemifreePiZero k).obj S} (f : ofClass R x ⟶ ofClass S x')
    (g : ofClass R y ⟶ ofClass S y') (h : ofClass R (x + y) ⟶ ofClass S (x' + y')),
    f.val = h.val → g.val = h.val → ∀ v w,
      classesPush e h (μ R x y (v ⊗ₜ w)) = μ S x' y' (classesPush e f v ⊗ₜ classesPush e g w)

/-- The value of an exponential D-module `e` at a sum of classes is the tensor product of its values
at the classes, naturally in the algebra: on homology of degree zero, where its values are lines,
this is `add^* e ≃ e ⊠ e`. -/
theorem exists_isNaturalProduct (he : IsExponentialDModule e) :
    ∃ μ : ∀ (R : (semifreeAlgebras k).Obj) (x y : (reducedSemifreePiZero k).obj R),
        Value e (ofClass R x) ⊗[R.1.zeroHomology] Value e (ofClass R y) ≃ₗ[R.1.zeroHomology]
          Value e (ofClass R (x + y)), IsNaturalProduct μ := by
  obtain ⟨v, hv, hexp, hpush⟩ := he.exists_classes
  have H (R : (semifreeAlgebras k).Obj) (x y : (reducedSemifreePiZero k).obj R) :=
    have := nonempty_classLift (ofClass R x)
    have := nonempty_classLift (ofClass R y)
    exists_tensorEquiv_of_bases (s := addLift) (hv (ofClass R x)) (hv (ofClass R y))
      (hv (ofClass R (x + y))) fun a a' b b' =>
        ⟨_, _, hexp _ a a' (isNilpotent_sub a a'), hexp _ b b' (isNilpotent_sub b b'),
          (hexp _ (addLift a b) (addLift a' b') (isNilpotent_sub _ _)).trans
            (congrArg (fun r : R.1.zeroHomology => r • v (ofClass R (x + y)) (addLift a b))
              (nilpotentExp_addLift a a' b b'))⟩
  choose μ hμ using H
  refine ⟨μ, ?_⟩
  rintro R S x y x' y' ⟨φ, hf⟩ ⟨_, hg⟩ ⟨_, hh⟩ rfl rfl s t
  obtain ⟨a⟩ := nonempty_classLift (ofClass R x)
  obtain ⟨b⟩ := nonempty_classLift (ofClass R y)
  obtain ⟨r, rfl⟩ := (hv _ a).2 s
  obtain ⟨c, rfl⟩ := (hv _ b).2 t
  simp only [map_smul, map_smulₛₗ, TensorProduct.smul_tmul_smul, hμ, hpush _ a (mapLift _ a) rfl,
    hpush _ b (mapLift _ b) rfl, map_mul]
  exact congrArg (_ • ·) (hpush _ _ _ (map_add _ _ _))

end Values

section Equivalence

variable (k) in
/-- The coordinate, as a lift of its class at the universal point of the line. -/
abbrev universalLift : ClassLift (linePoint k) := ⟨lineCycle k, rfl⟩

/-- A sheaf on the de Rham prestack of the line is an exponential D-module exactly when it has a
frame at the coordinate of the line that changes, between two maps of points with one class, by the
exponential of the difference of the images of the coordinate. -/
theorem isExponentialDModule_iff
    {e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} :
    IsExponentialDModule e ↔
      ∃ g, IsFrame (R := (linePoint k).1.1) (classesPair e (linePoint k)).module.toDGModule g ∧
        ∀ (p : (semifreeClasses k).Elements) (f₀ f₁ : linePoint k ⟶ p),
          classesPush e f₁ (QuotientAddGroup.mk g) =
            nilpotentExp (k := k) (toZeroHomology p.1.1
              ((mapLift f₁ (universalLift k)).1 - (mapLift f₀ (universalLift k)).1)) •
                classesPush e f₀ (QuotientAddGroup.mk g) := by
  refine ⟨fun he => ?_, fun ⟨g, hg, h⟩ => isExponentialDModule_of_relation hg
    fun A f₀ f₁ x F₀ F₁ _ _ => h _ F₀ F₁⟩
  obtain ⟨s, hs, hexp, hpush⟩ := he.exists_frames
  let a := universalLift k
  refine ⟨s _ a.1 a.2, hs _ _ _, fun p f₀ f₁ => ?_⟩
  exact (hpush f₁ a.1 a.2 (mapLift f₁ a).2).trans ((hexp p _ _ (mapLift f₀ a).2 (mapLift f₁ a).2
    (isNilpotent_sub (mapLift f₀ a) (mapLift f₁ a))).trans
      (congrArg (_ • ·) (hpush f₀ a.1 a.2 (mapLift f₀ a).2).symm))

variable {e e' : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}

/-- The family of a sheaf is the family of all sheaves at it. -/
theorem classesFamily_eq
    (e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌) :
    classesFamily e = lift (linePoints k) (SSet.const e) ≫
      Prestack.qcohFamily (ClassicalPrestack.affineLine k).deRham := by
  have h : Prestack.sectionMap _ e = lift (𝟙 _) (SSet.const e) ≫ Prestack.qcohFamily _ :=
    homVertexEquiv_symm_app_eq_lift_comp_uncurry
      ((Prestack.QCoh _).ι ≫ (Prestack.QCohTensor _).ι ≫ fst _ _) e
  rw [classesFamily, h, comp_lift_assoc, Category.comp_id, SSet.comp_const]

/-- An equivalence of sheaves gives an invertible map of their families. -/
theorem exists_edgeFamily (r : Edge e e')
    (hr : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}).IsInvertibleEdge
      r.edge) :
    ∃ H : nerve (semifreeClasses k).Elements ⊗ Δ[1] ⟶ moduleFamily k,
      ι₀ ≫ H = classesFamily e ∧ ι₁ ≫ H = classesFamily e' ∧
        H ≫ moduleFamilyProj k = fst _ _ ≫ linePoints k ≫
          lift (Prestack.dgPoints.algebra _) (SSet.const (NFin.pt.{u + 1} 1)) ∧
        IsInvertibleTransformation H := by
  let Y := (ClassicalPrestack.affineLine k).deRham
  let c := SSet.yonedaEquiv.symm r.edge
  have h₀ : c.app _ (stdSimplex.obj₀Equiv.symm 0) = e := by
    rw [← stdSimplex_δ_one_id, SSet.δ_naturality_apply, ← SSet.yonedaEquiv_comp, Category.id_comp,
      Equiv.apply_symm_apply, r.src_eq]
  have h₁ : c.app _ (stdSimplex.obj₀Equiv.symm 1) = e' := by
    rw [← stdSimplex_δ_zero_id, SSet.δ_naturality_apply, ← SSet.yonedaEquiv_comp, Category.id_comp,
      Equiv.apply_symm_apply, r.tgt_eq]
  refine ⟨(linePoints k ⊗ₘ c) ≫ Prestack.qcohFamily Y, ?_, ?_, ?_, fun v => ?_⟩
  · refine (lift_map_assoc (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) _ _ _).trans ?_
    rw [Category.id_comp, SSet.const_comp, h₀, classesFamily_eq]
  · refine (lift_map_assoc (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) _ _ _).trans ?_
    rw [Category.id_comp, SSet.const_comp, h₁, classesFamily_eq]
  · rw [Category.assoc, Prestack.qcohFamily_comp_proj]
    exact tensorHom_fst_assoc _ _ _
  · let ψ := lift (SSet.const ((linePoints k).app _ v)) (𝟙 _) ≫ Prestack.qcohFamily Y
    have h : lift (const v) (𝟙 Δ[1]) ≫ (linePoints k ⊗ₘ c) ≫ Prestack.qcohFamily Y = c ≫ ψ := by
      rw [lift_map_assoc, Category.id_comp, SSet.const_comp, comp_lift_assoc, SSet.comp_const,
        Category.comp_id]
    have h' : SSet.yonedaEquiv (c ≫ ψ) = ψ.app _ r.edge :=
      (SSet.yonedaEquiv_comp c ψ).trans (congrArg (ψ.app _) (Equiv.apply_symm_apply _ _))
    have := quasicategory_moduleFamily (k := k)
    obtain ⟨I⟩ := hr
    exact (isInvertibleEdge_iff_edge _).2 ((h ▸ h') ▸ ⟨(I.map ψ).ofEq rfl⟩)

/-- A sheaf equivalent to an exponential D-module is one. -/
theorem isExponentialDModule_of_isInvertibleEdge (he : IsExponentialDModule e) (r : Edge e e')
    (hr : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}).IsInvertibleEdge
      r.edge) : IsExponentialDModule e' := by
  have := quasicategory_moduleFamily (k := k)
  obtain ⟨H, hH₀, hH₁, hp, hI⟩ := exists_edgeFamily r hr
  have hN : H ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1) := by
    have h := hp =≫ snd _ _
    rw [moduleFamilyProj, Category.assoc, lift_snd] at h
    rw [h, Category.assoc, Category.assoc, lift_snd, SSet.comp_const, SSet.comp_const]
  have hA : H ≫ moduleFamilyToAlgebra k = fst _ _ ≫
      nerveMap (CategoryOfElements.π (semifreeClasses k)) ≫ CoherentNerve.ofNerve _ := by
    have h := hp =≫ fst _ _
    rw [moduleFamilyProj, Category.assoc, lift_fst] at h
    rw [h, Category.assoc, Category.assoc, lift_fst]
    exact congrArg (fst _ _ ≫ ·) (linePoints_algebra k)
  have key (p : (semifreeClasses k).Elements) : ∃ t : classesPair e p ⟶ classesPair e' p,
      SemifreePair.edge t = SSet.yonedaEquiv (lift (const (nerveEquiv.symm p)) (𝟙 Δ[1]) ≫ H) ∧
        ∀ a, zeroHomologyMap (SemifreePair.algMap t) a = a := by
    let v : (nerve (semifreeClasses k).Elements) _⦋0⦌ := nerveEquiv.symm p
    let L : (Δ[1] : SSet.{u + 1}) ⟶ moduleFamily k := lift (const v) (𝟙 Δ[1]) ≫ H
    have hL : L ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1) := by
      rw [Category.assoc, hN, SSet.comp_const]
    let ε : (Δ[1] : SSet.{u + 1}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 Δ[1])
    have hc : SSet.yonedaEquiv L = L.app _ ε :=
      (congrArg SSet.yonedaEquiv (Category.id_comp L).symm).trans (SSet.yonedaEquiv_comp _ _)
    obtain ⟨t, ht⟩ := SemifreePair.exists_edgeMap L hL ε
      (X := classesPair e p) (Y := classesPair e' p)
      ((congrArg tupleOf ((SSet.δ_naturality_apply L 1 ε).trans ((congrArg _ hc.symm).trans
        ((δ_one_component H v).trans (ConcreteCategory.congr_hom
          (NatTrans.congr_app hH₀ (op ⦋0⦌)) v))))).trans (tupleOf_classesFamily e p))
      ((congrArg tupleOf ((SSet.δ_naturality_apply L 0 ε).trans ((congrArg _ hc.symm).trans
        ((δ_zero_component H v).trans (ConcreteCategory.congr_hom
          (NatTrans.congr_app hH₁ (op ⦋0⦌)) v))))).trans (tupleOf_classesFamily e' p))
    have ht' : SemifreePair.edge t = SSet.yonedaEquiv L := ht.trans hc.symm
    refine ⟨t, ht', fun a => ?_⟩
    have hid : underlyingAlgMap (𝟙 p.1) = 𝟙 p.1.1 :=
      (congrArg underlyingAlgMap homOfMap_id.symm).trans (underlyingAlgMap_homOfMap _)
    have halg : SemifreePair.algMap t = underlyingAlgMap (𝟙 p.1) := by
      refine SemifreePair.algMap_eq_of_edge t ?_
      refine Eq.trans ?_ (algebraEdge_underlyingAlgMap (𝟙 p.1)).symm
      refine (congrArg _ ht').trans ((SSet.yonedaEquiv_comp L _).symm.trans ?_)
      have hLA : L ≫ moduleFamilyToAlgebra k =
          SSet.const ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋0⦌)
            (nerveEquiv.symm p.1)) := by
        refine (Category.assoc _ _ _).trans ((congrArg (lift _ _ ≫ ·) hA).trans ?_)
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (lift_fst _ _)).trans ?_)
        refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
        exact congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋0⦌))
          (ComposableArrows.ext₀ rfl)
      refine (congrArg SSet.yonedaEquiv hLA).trans ((SSet.yonedaEquiv_const_one _).trans ?_)
      refine (SSet.σ_naturality_apply _ 0 _).symm.trans ?_
      exact congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌))
        (Edge.ext_iff.1 (nerve.edgeMk_id p.1)).symm
    refine (congrArg (fun φ => zeroHomologyMap φ a) (halg.trans hid)).trans ?_
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    rfl
  choose t ht ha using key
  obtain ⟨g, hg, h⟩ := isExponentialDModule_iff.1 he
  have hpush (p : (semifreeClasses k).Elements) (f : linePoint k ⟶ p) :
      classesPush e' f (QuotientAddGroup.mk (pushCycle (t (linePoint k)) g)) =
        SemifreePair.pushClass (t p) (classesPush e f (QuotientAddGroup.mk g)) := by
    refine (congrArg (classesPush e' f) (SemifreePair.pushClass_mk _ g).symm).trans
      (SemifreePair.pushClass_naturality hN f ?_ ?_ (ht _) (ht p) _).symm
    · exact (edge_classesEdge e f).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hH₀ (op ⦋1⦌)) _).symm
    · exact (edge_classesEdge e' f).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hH₁ (op ⦋1⦌)) _).symm
  refine isExponentialDModule_iff.2 ⟨pushCycle (t (linePoint k)) g, ?_, fun p f₀ f₁ => ?_⟩
  · refine IsFrame.apply_pair ((SemifreePair.isCoCartesianEdge_edge_proj_iff _).1 ?_) hg
    have := quasicategory_dgAlgebra k
    have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
    have := quasicategory_tensorObj (DGAlgebra k) NFin.{u + 1}
    exact isCoCartesianEdge_of_isInvertibleEdge (innerFibration_moduleFamilyProj k)
      (Edge.mk' (SemifreePair.edge (t (linePoint k))))
      ((ht (linePoint k)).symm ▸ (isInvertibleEdge_iff_edge _).1 (hI _))
  · rw [hpush, hpush, h p f₀ f₁]
    exact ((SemifreePair.pushClass (t p)).map_smulₛₗ _ _).trans (congrArg (· • _) (ha p _))

end Equivalence

section DModule

variable (k) in
/-- The line `Spec k[x]`, as the derived zero locus of no equations. -/
abbrev freeLine : (semifreeAlgebras k).Obj :=
  ⟨Koszul.algebra (k := k) (n := 1) Fin.elim0, DG.isSemifree_koszul _⟩

variable (k) in
/-- Its coordinate. -/
abbrev coordinateCycle : (freeLine k).1.zeroCycles := Koszul.coordinate Fin.elim0 0

variable (k) in
/-- The functions on the line are the polynomials. -/
def functionsIso : MvPolynomial (Fin 1) k ≃ₐ[k] (freeLine k).1.zeroHomology :=
  AlgEquiv.ofBijective (Presentation.classMap (Koszul.coordinate Fin.elim0))
    ⟨(RingHom.injective_iff_ker_eq_bot _).2 ((Koszul.ker_classMap _).trans (by simp)),
      Koszul.classMap_surjective _⟩

/-- The coordinate is the variable. -/
theorem functionsIso_X (i : Fin 1) :
    functionsIso k (MvPolynomial.X i) = toZeroHomology _ (coordinateCycle k) := by
  rw [Subsingleton.elim i 0]
  exact congrArg (CommDGAlgCat.toZeroHomology _) (MvPolynomial.aeval_X _ _)

variable (k) in
/-- The line with the class of its coordinate. -/
abbrev coordinatePoint : (semifreeClasses k).Elements :=
  ofClass (freeLine k) (((CommAlgCat.toReduction k).app _).hom
    (RanContractible.cycleClass (freeLine k) (coordinateCycle k)))

omit [Algebra ℚ k] in
/-- Taylor's formula to first order. -/
theorem aeval_add_of_sq_eq_zero {A : Type*} [CommRing A] [Algebra k A] {x n : A} (hn : n ^ 2 = 0)
    (q : MvPolynomial (Fin 1) k) : MvPolynomial.aeval (fun _ => x + n) q =
      MvPolynomial.aeval (fun _ => x) q +
        n * MvPolynomial.aeval (fun _ => x) (MvPolynomial.pderiv 0 q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p i hp =>
    obtain rfl := Subsingleton.elim i 0
    simp only [map_mul, MvPolynomial.aeval_X, hp, MvPolynomial.pderiv_mul, map_add,
      MvPolynomial.pderiv_X_self, map_one]
    linear_combination MvPolynomial.aeval (fun _ => x) (MvPolynomial.pderiv 0 p) * hn

/-- The value of an exponential D-module at the coordinate of the line is the exponential D-module:
if two maps of points send the coordinate to `x` and to `x + n` with `n² = 0`, they send a section
`m` to values that differ by `n` times that of `∂ m`. -/
theorem exists_equiv_exponential
    {e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}
    (he : IsExponentialDModule e) :
    ∃ φ : AffineDModule.exponential k ≃+ Value e (coordinatePoint k),
      (∀ q m, φ (WeylAlgebra.ofPolynomial q • m) = functionsIso k q • φ m) ∧
        ∀ (p : (semifreeClasses k).Elements) (f g : coordinatePoint k ⟶ p)
          (n : p.1.1.zeroHomology),
          toZeroHomology p.1.1 (mapLift g ⟨coordinateCycle k, rfl⟩).1 =
            toZeroHomology p.1.1 (mapLift f ⟨coordinateCycle k, rfl⟩).1 + n →
          n ^ 2 = 0 → ∀ m, classesPush e g (φ m) =
            classesPush e f (φ m) +
              n • classesPush e f (φ ((WeylAlgebra.D 0 : WeylAlgebra k (Fin 1)) • m)) := by
  obtain ⟨v, hv, hexp, hpush⟩ := he.exists_classes
  let a : ClassLift (coordinatePoint k) := ⟨coordinateCycle k, rfl⟩
  let b : (freeLine k).1.zeroHomology ≃ₗ[(freeLine k).1.zeroHomology] Value e (coordinatePoint k) :=
    .ofBijective (LinearMap.toSpanSingleton _ _ (v _ a)) (hv _ a)
  let φ : AffineDModule.exponential k ≃+ Value e (coordinatePoint k) :=
    (show AffineDModule.exponential k ≃+ (freeLine k).1.zeroHomology from
      (functionsIso k).toRingEquiv.toAddEquiv).trans b.toAddEquiv
  have hφ (q : MvPolynomial (Fin 1) k) :
      φ (AffineDModule.expSection q) = functionsIso k q • v _ a := rfl
  have hlin (q m : MvPolynomial (Fin 1) k) :
      φ (WeylAlgebra.ofPolynomial q • AffineDModule.expSection m) =
        functionsIso k q • φ (AffineDModule.expSection m) := by
    rw [AffineDModule.ofPolynomial_smul_expSection, hφ, hφ, map_mul, mul_smul]
  refine ⟨φ, hlin, fun p f g n hn hn2 => ?_⟩
  have hpoly (h : coordinatePoint k ⟶ p) (q : MvPolynomial (Fin 1) k) :
      (zeroHomologyMap (underlyingAlgMap h.val)).toRingHom (functionsIso k q) =
        MvPolynomial.aeval (fun _ => toZeroHomology p.1.1 (mapLift h a).1) q := by
    refine DFunLike.congr_fun (MvPolynomial.algHom_ext (f := (zeroHomologyMap
      (underlyingAlgMap h.val)).comp (functionsIso k).toAlgHom) fun i => ?_) q
    refine (congrArg (zeroHomologyMap (underlyingAlgMap h.val)) (functionsIso_X i)).trans ?_
    rw [zeroHomologyMap_toZeroHomology, MvPolynomial.aeval_X]
    rfl
  have hexp' : v p (mapLift g a) = (1 + n) • v p (mapLift f a) := by
    have e : toZeroHomology p.1.1 ((mapLift g a).1 - (mapLift f a).1) = n :=
      (map_sub _ _ _).trans (sub_eq_of_eq_add' hn)
    rw [hexp p (mapLift f a) (mapLift g a) (isNilpotent_sub _ _), e,
      nilpotentExp_of_sq_eq_zero n hn2]
  have key (q : MvPolynomial (Fin 1) k) : classesPush e g (φ (AffineDModule.expSection q)) =
      classesPush e f (φ (AffineDModule.expSection q)) + n • classesPush e f
        (φ ((WeylAlgebra.D 0 : WeylAlgebra k (Fin 1)) • AffineDModule.expSection q)) := by
    rw [AffineDModule.D_smul_expSection, hφ, hφ, map_smulₛₗ, map_smulₛₗ, map_smulₛₗ,
      hpush g a (mapLift g a) rfl, hpush f a (mapLift f a) rfl, hpoly, hpoly, hpoly, hn,
      aeval_add_of_sq_eq_zero hn2, hexp', map_add, smul_smul, smul_smul, ← add_smul]
    congr 1
    linear_combination (MvPolynomial.aeval (fun _ => toZeroHomology p.1.1 (mapLift f a).1)
      (MvPolynomial.pderiv 0 q)) * hn2
  exact key

end DModule

section Degree

omit [Algebra ℚ k] in
/-- A module with a frame has no homology in a degree in which the algebra has none. -/
theorem subsingleton_homology_of_isFrame {R : CommDGAlgCat.{u} k} {N : DGModule R.obj}
    {v : N.cycles 0} (hv : IsFrame N v) {n : ℤ}
    (h : ∀ r ∈ R.obj.deg n, R.obj.d r = 0 → ∃ b ∈ R.obj.deg (n + 1), R.obj.d b = r) :
    Subsingleton (N.homology n) := by
  refine subsingleton_of_forall_eq 0 fun z => ?_
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective z
  refine (QuotientAddGroup.eq_zero_iff z).2 (AddSubgroup.mem_addSubgroupOf.2 ?_)
  obtain ⟨r, hr, hd, hz⟩ := (hv n).1 z.1 z.2
  obtain ⟨b, hb, rfl⟩ := h r hr hd
  have hbv : R.obj.d b • v.1 ∈ N.boundaries n := by
    refine ⟨b • v.1, ?_, ?_⟩
    · simpa using N.smul_mem hb v.2.1
    · rw [N.d_smul _ hb, v.2.2, smul_zero, smul_zero, add_zero]
  simpa using sub_mem hbv hz

variable {e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}

/-- The value of an exponential D-module at a point has no homology in a degree in which the algebra
of the point has none. -/
theorem subsingleton_homology (he : IsExponentialDModule e) (p : (semifreeClasses k).Elements)
    {n : ℤ} (h : ∀ r ∈ p.1.1.obj.deg n, p.1.1.obj.d r = 0 →
      ∃ b ∈ p.1.1.obj.deg (n + 1), p.1.1.obj.d b = r) :
    Subsingleton ((classesPair e p).module.toDGModule.homology n) := by
  obtain ⟨s, hs, -⟩ := he.exists_frames
  obtain ⟨a⟩ := nonempty_classLift p
  exact subsingleton_homology_of_isFrame (hs p a.1 a.2) h

variable (k) in
/-- The functions on the line all have degree zero. -/
theorem freeLine_mem_deg_zero (r : (freeLine k).1.obj.carrier) : r ∈ (freeLine k).1.obj.deg 0 := by
  let E := Koszul.equationCells (k := k) (n := 1) Fin.elim0
  let _ := E.order
  refine FreeExtension.induction_on (C := fun a => a ∈ FreeExtension.deg _ E.degree 0)
    (SetLike.one_mem_graded _) (fun _ _ => add_mem) (fun c p hp => ?_) (fun i => i.down.elim0) r
  have h := SetLike.mul_mem_graded
    (FreeExtension.monomial_mem_deg (Koszul.mem_deg_zero c) (e := 0) (by simp) :
      FreeExtension.monomial _ E.degree 0 c ∈ FreeExtension.deg _ _ 0) hp
  rwa [add_zero] at h

/-- On the line an exponential D-module sits in one degree. -/
theorem subsingleton_homology_line (he : IsExponentialDModule e) {n : ℤ} (hn : n ≠ 0) :
    Subsingleton ((classesPair e (coordinatePoint k)).module.toDGModule.homology n) :=
  subsingleton_homology he _ fun r hr _ => ⟨0, zero_mem _, (map_zero _).trans (not_ne_iff.1 fun h =>
    hn (DirectSum.degree_eq_of_mem_mem _ hr (freeLine_mem_deg_zero k r) h.symm))⟩

/-- `φ` makes a D-module on the line the value of a crystal at the coordinate: functions act by
multiplication, and `∂` is the transport to first order. -/
def IsDModuleOf (e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌)
    {M : ModuleCat.{u} (WeylAlgebra k (Fin 1))} (φ : M ≃+ Value e (coordinatePoint k)) : Prop :=
  (∀ q m, φ (WeylAlgebra.ofPolynomial q • m) = functionsIso k q • φ m) ∧
    ∀ (p : (semifreeClasses k).Elements) (f g : coordinatePoint k ⟶ p) (n : p.1.1.zeroHomology),
      toZeroHomology p.1.1 (mapLift g ⟨coordinateCycle k, rfl⟩).1 =
        toZeroHomology p.1.1 (mapLift f ⟨coordinateCycle k, rfl⟩).1 + n →
      n ^ 2 = 0 → ∀ m, classesPush e g (φ m) =
        classesPush e f (φ m) +
          n • classesPush e f (φ ((WeylAlgebra.D 0 : WeylAlgebra k (Fin 1)) • m))

/-- A lift of a class is the image of the coordinate under a map from the line. -/
theorem exists_mapLift_eq {p : (semifreeClasses k).Elements} (a : ClassLift p) :
    ∃ f : coordinatePoint k ⟶ p, mapLift f ⟨coordinateCycle k, rfl⟩ = a := by
  obtain ⟨φ, hφ, -⟩ := Koszul.exists_hom (k := k) (n := 1) (m := 0) Fin.elim0 (fun _ => a.1)
    (fun j => j.elim0) (fun j => j.elim0) fun j => j.elim0
  have h : zeroCyclesMap (underlyingAlgMap (homOfMap φ)) (coordinateCycle k) = a.1 := by
    rw [underlyingAlgMap_homOfMap]
    exact Subtype.ext (hφ 0)
  exact ⟨⟨homOfMap φ, (congrArg ((CommAlgCat.toReduction k).app _).hom
    ((RanContractible.semifreePiZero_map_cycleClass _ _).trans (congrArg _ h))).trans a.2⟩,
    Subtype.ext h⟩

/-- A map from the line substitutes the image of the coordinate into the functions. -/
theorem zeroHomologyMap_functionsIso {p : (semifreeClasses k).Elements} (f : coordinatePoint k ⟶ p)
    (q : MvPolynomial (Fin 1) k) :
    zeroHomologyMap (underlyingAlgMap f.val) (functionsIso k q) =
      MvPolynomial.aeval (fun _ => toZeroHomology p.1.1 (mapLift f ⟨coordinateCycle k, rfl⟩).1)
        q := by
  refine DFunLike.congr_fun (MvPolynomial.algHom_ext (f := (zeroHomologyMap
    (underlyingAlgMap f.val)).comp (functionsIso k).toAlgHom) fun i => ?_) q
  refine (congrArg (zeroHomologyMap (underlyingAlgMap f.val)) (functionsIso_X i)).trans ?_
  rw [zeroHomologyMap_toZeroHomology, MvPolynomial.aeval_X]
  rfl

variable (k) in
/-- There are two maps from the line that differ by an element `n` of square zero such that
no function but zero is killed by `n`. -/
theorem exists_displacement :
    ∃ (p : (semifreeClasses k).Elements) (f g : coordinatePoint k ⟶ p) (n : p.1.1.zeroHomology),
      toZeroHomology p.1.1 (mapLift g ⟨coordinateCycle k, rfl⟩).1 =
        toZeroHomology p.1.1 (mapLift f ⟨coordinateCycle k, rfl⟩).1 + n ∧ n ^ 2 = 0 ∧
      ∀ r, n * zeroHomologyMap (underlyingAlgMap f.val) r = 0 → r = 0 := by
  let F : Fin 1 → MvPolynomial (Fin 2) k := fun _ => MvPolynomial.X 1 ^ 2
  let R : (semifreeAlgebras k).Obj := ⟨Koszul.algebra F, DG.isSemifree_koszul _⟩
  let c : Fin 2 → R.1.zeroCycles := Koszul.coordinate F
  let χ := Presentation.classMap c
  have hχ (i) : χ (MvPolynomial.X i) = toZeroHomology R.1 (c i) :=
    congrArg (toZeroHomology R.1) (MvPolynomial.aeval_X _ _)
  have hker (q) : χ q = 0 ↔ MvPolynomial.X 1 ^ 2 ∣ q := by
    rw [← RingHom.mem_ker, Koszul.ker_classMap, Set.range_const, Ideal.mem_span_singleton]
  have hn : toZeroHomology R.1 (c 1) ^ 2 = 0 := by
    rw [← hχ, ← map_pow, hker]
  let p : (semifreeClasses k).Elements :=
    ofClass R (((CommAlgCat.toReduction k).app _).hom (RanContractible.cycleClass R (c 0)))
  have h₁ : ((CommAlgCat.toReduction k).app _).hom (RanContractible.cycleClass R (c 1)) = 0 :=
    (reducedClass_linePoints p (c 1)).symm.trans ((reducedClass_eq_zero_iff _ _).2 ⟨2, hn⟩)
  obtain ⟨f, hf⟩ := exists_mapLift_eq (p := p) ⟨c 0, rfl⟩
  obtain ⟨g, hg⟩ := exists_mapLift_eq (p := p) ⟨c 0 + c 1, (map_add
    (((CommAlgCat.toReduction k).app _).hom.comp (RanContractible.cycleClass R)) _ _).trans
      ((congrArg _ h₁).trans (add_zero _))⟩
  refine ⟨p, f, g, toZeroHomology R.1 (c 1), ?_, hn, fun r hr => ?_⟩
  · rw [hf, hg]
    exact map_add (toZeroHomology R.1) _ _
  · obtain ⟨q, rfl⟩ := (functionsIso k).surjective r
    rw [zeroHomologyMap_functionsIso, hf] at hr
    have hq : χ.comp (MvPolynomial.rename fun _ => 0) =
        MvPolynomial.aeval fun _ : Fin 1 => toZeroHomology R.1 (c 0) :=
      MvPolynomial.algHom_ext fun i => by
        rw [AlgHom.comp_apply, MvPolynomial.rename_X, MvPolynomial.aeval_X, hχ]
    have h : χ (MvPolynomial.X 1 * MvPolynomial.rename (fun _ => 0) q) = 0 :=
      (map_mul χ _ _).trans ((congrArg₂ (· * ·) (hχ 1) (DFunLike.congr_fun hq q)).trans hr)
    obtain ⟨t, ht⟩ := (hker _).1 h
    rw [pow_two, mul_assoc, MvPolynomial.X_mul_cancel_left_iff] at ht
    have h' := congrArg (MvPolynomial.aeval ![(MvPolynomial.X 0 : MvPolynomial (Fin 1) k), 0]) ht
    rw [MvPolynomial.aeval_rename, map_mul, MvPolynomial.aeval_X] at h'
    have : q = 0 := by
      refine Eq.trans (DFunLike.congr_fun (MvPolynomial.algHom_ext (f := AlgHom.id k _)
        (g := MvPolynomial.aeval _) fun i => ?_) q) (h'.trans (zero_mul _))
      simp [Subsingleton.elim i 0]
    rw [this, map_zero]

/-- The D-module of an exponential D-module on the line is `(O, d + dt)`. -/
theorem nonempty_iso_exponential (he : IsExponentialDModule e)
    {M : ModuleCat.{u} (WeylAlgebra k (Fin 1))} {φ : M ≃+ Value e (coordinatePoint k)}
    (hφ : IsDModuleOf e φ) : Nonempty (M ≅ AffineDModule.exponential k) := by
  obtain ⟨ψ, hψ⟩ := exists_equiv_exponential he
  obtain ⟨v, hv, -, hpush⟩ := he.exists_classes
  obtain ⟨p, f, g, n, hfg, hn, hinj⟩ := exists_displacement k
  have key (x : Value e (coordinatePoint k)) (hx : n • classesPush e f x = 0) : x = 0 := by
    let a : ClassLift (coordinatePoint k) := ⟨coordinateCycle k, rfl⟩
    obtain ⟨r, rfl⟩ := (hv _ a).2 x
    change n • classesPush e f (r • v _ a) = 0 at hx
    rw [map_smulₛₗ, hpush f a (mapLift f a) rfl, smul_smul] at hx
    have hi : Function.Injective (LinearMap.toSpanSingleton p.1.1.zeroHomology (Value e p)
      (v p (mapLift f a))) := (hv p _).1
    have h0 := hinj r ((map_eq_zero_iff _ hi).1 hx)
    exact (congrArg (· • v _ a) h0).trans (zero_smul _ _)
  let θ : M ≃+ AffineDModule.exponential k := φ.trans ψ.symm
  have hθ (m) : ψ (θ m) = φ m := ψ.apply_symm_apply _
  have hlin := ExponentialPullback.map_smul_of_generators θ.toAddMonoidHom
    (fun q m => ψ.injective ((hθ _).trans ((hφ.1 q m).trans ((congrArg _ (hθ m)).symm.trans
      (hψ.1 q _).symm)))) fun i m => ψ.injective ((hθ _).trans (sub_eq_zero.1 (key _ ?_)))
  · exact ⟨({ θ with map_smul' := hlin } :
      M ≃ₗ[WeylAlgebra k (Fin 1)] AffineDModule.exponential k).toModuleIso⟩
  · obtain rfl := Subsingleton.elim i 0
    have h := hφ.2 p f g n hfg hn m
    have h' := hψ.2 p f g n hfg hn (θ m)
    rw [hθ] at h'
    rw [map_sub, smul_sub, sub_eq_zero]
    exact add_left_cancel (h.symm.trans h')

/-- The D-module of an exponential crystal on the line is holonomic and simple. -/
theorem exists_holonomic {k : Type u} [Field k] [CharZero k]
    {e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}
    (he : IsExponentialCrystal e) :
    ∃ (M : ModuleCat.{u} (WeylAlgebra k (Fin 1))) (φ : M ≃+ Value e (coordinatePoint k)),
      IsDModuleOf e φ ∧ WeylAlgebra.holonomic k (Fin 1) M ∧
        IsSimpleModule (WeylAlgebra k (Fin 1)) M :=
  let ⟨φ, h⟩ := exists_equiv_exponential he.1
  ⟨_, φ, h, AffineDModule.holonomic_exponential k, AffineDModule.isSimpleModule_exponential k⟩

end Degree

section Addition

open DerivedGeometry.Prestack (QCoh underlyingPullback qcohProj)
open DerivedGeometry.ClassicalPrestack (affineLine base deRhamMap ofFunctorMap)

omit [Algebra ℚ k] in
/-- The addition of the line is commutative. -/
theorem addition_swap (A : CommAlgCat.{u} k) (x y : A) :
    (addition k).app A (x, y) = (addition k).app A (y, x) :=
  add_comm x y

omit [Algebra ℚ k] in
/-- Zero is neutral for the addition of the line. -/
theorem addition_zero (A : CommAlgCat.{u} k) (x : A) : (addition k).app A (x, (0 : A)) = x :=
  add_zero x

/-- Isomorphic sheaves are joined by an equivalence. -/
theorem exists_isInvertibleEdge {Z : Prestack k} {x y : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
    (i : hoObj x ≅ hoObj y) : ∃ r : Edge x y, (QCoh Z : SSet.{u + 1}).IsInvertibleEdge r.edge := by
  have := quasicategory_dgAlgebra k
  have := Prestack.quasicategory_qcoh Z
  obtain ⟨r, hr⟩ := Operators.exists_isInvertibleEdge_of_iso (C := FurtherNotions.sheafTensor Z) i
  exact ⟨r, (isInvertibleEdge_iff_edge r).1 hr⟩

/-- A pullback of a pullback is the pullback along the composite. -/
theorem pullback_comp_pullback {X Y Z : ClassicalPrestack k}
    (f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) (g : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory)
    (e : (QCoh Z.deRham : SSet.{u + 1}) _⦋0⦌) :
    (underlyingPullback (deRhamMap f)).app _ ((underlyingPullback (deRhamMap g)).app _ e) =
      (underlyingPullback (deRhamMap (BasedFunctor.comp f g))).app _ e := by
  refine Eq.symm ?_
  rw [← NatTrans.comp_app_apply, ← Prestack.underlyingPullback_comp]
  rfl

/-- The pullback of an exponential D-module along a constant function is the structure sheaf. -/
theorem nonempty_iso_of_constant {e : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}
    (he : IsExponentialDModule e) (X : ClassicalPrestack k)
    (o : (base k).toBasedCategory ⥤ᵇ (affineLine k).toBasedCategory) :
    Nonempty (hoObj ((underlyingPullback (deRhamMap (BasedFunctor.comp X.toFinal o))).app _ e) ≅
      hoObj (Prestack.structureSheaf X.deRham)) := by
  have : (base k).p.IsEquivalence := inferInstanceAs (𝟭 (CommAlgCat.{u} k)).IsEquivalence
  obtain ⟨j⟩ := he.nonempty_iso_structureSheaf
    ((base k).trivialFibrations_deRham_proj fun R => ⟨R, rfl⟩) o
  have h : (underlyingPullback (deRhamMap X.toFinal)).app _ (Prestack.structureSheaf _) =
      Prestack.structureSheaf _ :=
    Subtype.ext (Prestack.pullback_structureSheaf (deRhamMap X.toFinal))
  rw [← pullback_comp_pullback X.toFinal o e, ← h]
  exact nonempty_hoIso_map _ ⟨j⟩

variable {k : Type u} [Field k] [CharZero k] {e : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}

variable (k) in
/-- There is an exponential crystal over every field of characteristic zero. -/
theorem exists_isExponentialCrystal :
    ∃ e : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌, IsExponentialCrystal e :=
  ⟨exponentialCrystal k, isExponentialDModule_exponentialCrystal k,
    LanglandsStatement.isTensorOf_pullback_add _ _ _ fun _ _ => rfl⟩

/-- A sheaf isomorphic to an exponential crystal is one. -/
theorem isExponentialCrystal_of_iso (he : IsExponentialCrystal e)
    {e' : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} (i : hoObj e ≅ hoObj e') :
    IsExponentialCrystal e' := by
  obtain ⟨r, hr⟩ := exists_isInvertibleEdge i
  refine ⟨isExponentialDModule_of_isInvertibleEdge he.1 r hr, ?_⟩
  let P := FunctorToTypes.prod (forget (CommAlgCat.{u} k)) (forget (CommAlgCat.{u} k))
  let C := FurtherNotions.sheafTensor (ClassicalPrestack.ofFunctor P).deRham
  have h (f : P ⟶ forget (CommAlgCat.{u} k)) :=
    nonempty_hoIso_map (underlyingPullback (deRhamMap (ofFunctorMap f))) ⟨i⟩
  obtain ⟨a⟩ := h FunctorToTypes.prod.fst
  obtain ⟨b⟩ := h FunctorToTypes.prod.snd
  obtain ⟨c⟩ := h (addition k)
  obtain ⟨j⟩ := (Operators.isTensorOf_pair_iff (C := C)).1 he.2
  let U := Operators.underlyingToColours C
  exact (Operators.isTensorOf_pair_iff (C := C)).2
    ⟨(U.mapIso c).symm ≪≫ j ≪≫ (U.mapIso a ⊗ᵢ U.mapIso b)⟩

/-- The structure sheaf is its own square, as the addition law wants, but no exponential crystal. -/
theorem not_isExponentialCrystal_structureSheaf :
    ¬ IsExponentialCrystal (k := ℚ) (Prestack.structureSheaf (affineLine ℚ).deRham) := fun h =>
  not_isExponentialDModule_structureSheaf h.1

/-- An exponential crystal is not constant: it is not the pullback of its fibre at a point. -/
theorem exists_isEmpty_iso_constant :
    ∃ e : (QCoh (affineLine ℚ).deRham : SSet.{1}) _⦋0⦌, IsExponentialCrystal e ∧
      ∀ o : (base ℚ).toBasedCategory ⥤ᵇ (affineLine ℚ).toBasedCategory, IsEmpty (hoObj e ≅
        hoObj ((underlyingPullback (deRhamMap
          (BasedFunctor.comp (affineLine ℚ).toFinal o))).app _ e)) := by
  obtain ⟨e, he⟩ := exists_isExponentialCrystal ℚ
  refine ⟨e, he, fun o => ⟨fun i => ?_⟩⟩
  obtain ⟨j⟩ := nonempty_iso_of_constant he.1 (affineLine ℚ) o
  obtain ⟨r, hr⟩ := exists_isInvertibleEdge (i ≪≫ j)
  exact not_isExponentialDModule_structureSheaf (isExponentialDModule_of_isInvertibleEdge he.1 r hr)

/-- The pullback of an exponential crystal along a sum of functions is the tensor product of its
pullbacks along the functions. -/
theorem isTensorOf_pullback_add (he : IsExponentialCrystal e) {F : CommAlgCat.{u} k ⥤ Type u}
    (f g : F ⟶ forget (CommAlgCat.{u} k)) :
    IsTensorOf (qcohProj _) ![((underlyingPullback (deRhamMap (ofFunctorMap f))).app _ e).1,
        ((underlyingPullback (deRhamMap (ofFunctorMap g))).app _ e).1]
      ((underlyingPullback (deRhamMap (ofFunctorMap
        (FunctorToTypes.prod.lift f g ≫ addition k)))).app _ e).1 := by
  have := quasicategory_dgAlgebra k
  let l := ofFunctorMap (FunctorToTypes.prod.lift f g)
  have h (m : FunctorToTypes.prod (forget (CommAlgCat.{u} k)) (forget (CommAlgCat.{u} k)) ⟶
      forget (CommAlgCat.{u} k)) :
      (Prestack.pullback (deRhamMap l)).app _
          ((underlyingPullback (deRhamMap (ofFunctorMap m))).app _ e).1 =
        ((underlyingPullback (deRhamMap (ofFunctorMap
          (FunctorToTypes.prod.lift f g ≫ m)))).app _ e).1 :=
    congrArg Subtype.val (pullback_comp_pullback l (ofFunctorMap m) e)
  exact (congrArg₂ (IsTensorOf (qcohProj _)) (funext (Fin.forall_fin_two.2
    ⟨h FunctorToTypes.prod.fst, h FunctorToTypes.prod.snd⟩)) (h (addition k))).mp
      (he.2.map (Prestack.isSymMonFunctor_pullback (isCoCartesianFamily_moduleFamilyProj k) _))

/-- The order of the summands plays no part: `f + g` is `g + f`, and the pullback of an exponential
crystal along it is the tensor product of its pullbacks along `g` and `f`. -/
theorem isTensorOf_pullback_add_swap {F : CommAlgCat.{u} k ⥤ Type u}
    (f g : F ⟶ forget (CommAlgCat.{u} k)) :
    FunctorToTypes.prod.lift f g ≫ addition k = FunctorToTypes.prod.lift g f ≫ addition k ∧
      ∀ e : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌, IsExponentialCrystal e →
        IsTensorOf (qcohProj _) ![((underlyingPullback (deRhamMap (ofFunctorMap g))).app _ e).1,
            ((underlyingPullback (deRhamMap (ofFunctorMap f))).app _ e).1]
          ((underlyingPullback (deRhamMap (ofFunctorMap
            (FunctorToTypes.prod.lift f g ≫ addition k)))).app _ e).1 := by
  have h : FunctorToTypes.prod.lift f g ≫ addition k =
      FunctorToTypes.prod.lift g f ≫ addition k := by
    ext A x
    exact addition_swap A (f.app A x) (g.app A x)
  exact ⟨h, fun e he => h ▸ isTensorOf_pullback_add he g f⟩

end Addition

end LanglandsStatement.ExponentialCrystalSanity

end
