import Canon.AlgebraicGeometry.Spectral.FormalGroup.Orientation
import Canon.Lemmas.ComplementaryLemmas.EInfinityRing.Corepresented
import Canon.Lemmas.ComplementaryLemmas.TreePair
import Canon.Lemmas.FurtherNotions.SphereSuspension
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Tests for preorientations

* Over a discrete ring every preorientation is constant.
* Over the zero ring there are examples; over any other ring the existence of the `E∞`-ring of
  functions is a theorem.
-/

universe u

namespace FormalGroupOrientationSanity

open CategoryTheory TensorProduct

/-- The two-sphere is connected. -/
theorem preconnectedSpace_sphere : PreconnectedSpace (TopCat.sphere.{u} 2) := by
  have h := isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by norm_num : 1 < 3)) (0 : EuclideanSpace ℝ (Fin 3)) 1)
  exact Homeomorph.ulift.symm.surjective.denseRange.preconnectedSpace
    Homeomorph.ulift.{u}.symm.continuous

/-- A point is a CW complex. -/
theorem hasCWHomotopyType_point : (TopCat.of PUnit.{u + 1}).HasCWHomotopyType :=
  ⟨PUnit, inferInstance, inferInstance, ⟨Topology.CWComplex.ofDiscreteTopology⟩,
    ⟨ContinuousMap.HomotopyEquiv.refl _⟩⟩

/-- A tensor product with a trivial module is trivial. -/
theorem subsingleton_tensorProduct (k M N : Type*) [CommRing k] [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] [Subsingleton N] : Subsingleton (M ⊗[k] N) :=
  subsingleton_of_forall_eq 0 fun x => by
    induction x with
    | zero => rfl
    | tmul m n => rw [Subsingleton.elim n 0, tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]

end FormalGroupOrientationSanity

namespace EInfinityRingSpace

open CategoryTheory Opposite TopPair TensorProduct FormalGroupOrientationSanity
open ComplementaryLemmas.EInfinityRing
open scoped Topology

variable {P : Operad.EInfinityPair.{u}} {R : EInfinityRingSpace P} {R₀ : R.Pi0Ring}
  {X : PointedFormalHyperplaneCat R₀} {O : HyperplaneFunctions X}

/-- Maps of `E∞` ring spaces that agree at every point are equal. -/
theorem Hom.eq_of_apply {A B : EInfinityRingSpace P} {f g : Hom A B}
    (h : ∀ x, f.toContinuousMap x = g.toContinuousMap x) : f = g := by
  obtain ⟨f, _, _⟩ := f
  obtain ⟨g, _, _⟩ := g
  obtain rfl : f = g := ContinuousMap.ext h
  rfl

namespace HyperplaneFunctions.Preorientation

section Algebra

variable {A B C : Under R}

/-- The map `O_X → A` at a point of the sphere depends continuously on the point. -/
theorem continuous_hom (e : O.Preorientation A) :
    Continuous fun s => Hom.toContinuousMap (e.1 s).1.1.1 :=
  continuous_induced_dom.comp ((continuous_formalSpectrum_hom _ _).comp e.1.continuous)

/-- So does the path of maps `R → A` at a point of the sphere. -/
theorem continuous_path (e : O.Preorientation A) :
    Continuous fun p : TopCat.sphere.{u} 2 × unitInterval =>
      Hom.toContinuousMap ((e.1 p.1).1.1.2 p.2) := by
  have h : Continuous fun f : O.formalSpectrum.obj A => f.1 := continuous_subtype_val
  exact continuous_induced_dom.comp (ContinuousEval.continuous_eval.comp
    ((continuous_spec_path.comp ((h.comp e.1.continuous).comp continuous_fst)).prodMk
      continuous_snd))

/-- Example 4.3.5 for an ordinary ring: over a discrete `A` every preorientation is constant. -/
theorem eq_const_of_discrete [DiscreteTopology A.right.carrier]
    (e : O.Preorientation A) (s : TopCat.sphere.{u} 2) : e.1 s = O.point A := by
  have := preconnectedSpace_sphere.{u}
  refine Eq.trans (Subtype.ext (Subtype.ext (Prod.ext (Hom.eq_of_apply fun x => ?_)
    (ContinuousMap.ext fun t => Hom.eq_of_apply fun x => ?_)))) e.2
  · exact PreconnectedSpace.constant inferInstance ((continuous_eval_const x).comp e.continuous_hom)
  · exact PreconnectedSpace.constant inferInstance
      ((continuous_eval_const x).comp (e.continuous_path.comp (Continuous.prodMk_left t)))

/-- `f_*` is functorial. -/
theorem push_id (e : O.Preorientation A) : e.push (𝟙 A) = e := rfl

/-- `f_*` is functorial. -/
theorem push_comp (e : O.Preorientation A) (f : A ⟶ B) (g : B ⟶ C) :
    e.push (f ≫ g) = (e.push f).push g := rfl

end Algebra

variable (h1 : Coalgebra.IsFormalHyperplaneOfDim R₀.ring 1 (X.obj ⋙ forget Pointed))

end HyperplaneFunctions.Preorientation

end EInfinityRingSpace

namespace FormalGroupOrientationSanity

noncomputable section

open CategoryTheory TensorProduct
open scoped BigOperators Topology Topology.Homotopy

/-- An `E∞` operad pair. -/
abbrev pair : Operad.EInfinityPair.{0} := ComplementaryLemmas.treePair

/-- The zero theory `E = 0`. -/
def zeroTheory : MultiplicativeCohomologyTheory.{0} where
  A := fun _ => (Functor.const _).obj (AddCommGrpCat.of PUnit.{1})
  δ := fun _ => { app := fun _ => AddCommGrpCat.ofHom 0, naturality := fun _ _ _ => rfl }
  homotopy := by intros; rfl
  exact_left := fun _ _ _ => ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
  exact_mid := fun _ _ _ => ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
  exact_right := fun _ _ _ => ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
  weakEquiv := fun _ _ _ _ _ => inferInstanceAs (IsIso (𝟙 (AddCommGrpCat.of PUnit.{1})))
  excision := fun _ _ _ _ _ => inferInstanceAs (IsIso (𝟙 (AddCommGrpCat.of PUnit.{1})))
  additive := fun _ _ _ => ⟨fun _ _ _ => rfl, fun _ => ⟨0, rfl⟩⟩
  mul := fun _ _ _ _ _ => 0
  one := fun _ => 0
  one_mul := by intros; rfl
  mul_one := by intros; rfl
  mul_assoc := by intros; rfl
  mul_comm := by intros; rfl
  map_mul := by intros; rfl
  map_one := by intros; rfl

/-- An ordinary ring is discrete as an `E∞` ring space. -/
instance ofCommRing_discrete (R : Type) [CommRing R] :
    DiscreteTopology (EInfinityRingSpace.ofCommRing pair R).carrier := ⟨rfl⟩

/-- In a discrete space, joined points are equal. -/
theorem eq_of_joined {X : Type} [TopologicalSpace X] [DiscreteTopology X] {a b : X}
    (h : Joined a b) : a = b := by
  obtain ⟨γ⟩ := h
  simpa using PreconnectedSpace.constant inferInstance γ.continuous (x := 0) (y := 1)

/-- `π₀` of a discrete ring `R` is `R`. -/
def discretePi0Equiv (R : Type) [CommRing R] :
    ZerothHomotopy (EInfinityRingSpace.ofCommRing pair R).carrier ≃ R where
  toFun := ZerothHomotopy.lift (fun x => (show R from x)) fun _ _ h =>
    eq_of_joined (X := (EInfinityRingSpace.ofCommRing pair R).carrier) ⟨h⟩
  invFun x := ZerothHomotopy.mk (show (EInfinityRingSpace.ofCommRing pair R).carrier from x)
  left_inv x := by induction x; rfl
  right_inv _ := rfl

/-- The commutative ring `π₀R = R` of an ordinary ring `R`, as a discrete `E∞`-ring. -/
def discretePi0 (R : Type) [CommRing R] : (EInfinityRingSpace.ofCommRing pair R).Pi0Ring where
  ring := CommRingCat.of R
  equiv := (discretePi0Equiv R).symm
  map_add x y := congrArg (ZerothHomotopy.mk (X := (EInfinityRingSpace.ofCommRing pair R).carrier))
    (by simp [Fin.sum_univ_two] : (x + y : R) = ∑ i, ![x, y] i)
  map_mul x y := congrArg (ZerothHomotopy.mk (X := (EInfinityRingSpace.ofCommRing pair R).carrier))
    (by simp [Fin.prod_univ_two] : (x * y : R) = ∏ i, ![x, y] i)

/-- The zero ring as a discrete `E∞` ring space over `pair`. -/
abbrev zeroRing : EInfinityRingSpace pair :=
  EInfinityRingSpace.ofCommRing pair PUnit

/-- `π₀` of the zero ring. -/
abbrev zeroPi0 : zeroRing.Pi0Ring :=
  discretePi0 PUnit

instance : Subsingleton zeroPi0.ring :=
  inferInstanceAs (Subsingleton PUnit)

instance : Subsingleton zeroRing.carrier :=
  inferInstanceAs (Subsingleton PUnit)

/-- The one-point infinite loop sequence. -/
abbrev zeroSeq : InfiniteLoopSequence.{0} where
  space _ := PUnit
  base _ := PUnit.unit
  toLoop _ := @Homeomorph.homeomorphOfUnique _ _ _ _ _
    ⟨⟨⟨⟨fun _ => PUnit.unit, continuous_const⟩, rfl, rfl⟩⟩, fun _ => Path.ext rfl⟩
  toLoop_base _ := Path.ext rfl

/-- Equal maps are homotopic. -/
theorem homotopic_of_eq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f g : C(X, Y)}
    (h : f = g) : f.Homotopic g := by
  subst h; exact .refl f

/-- Every homotopy group of a subsingleton space is trivial. -/
theorem subsingleton_pi_of_subsingleton {X : Type} [TopologicalSpace X] [Subsingleton X] (n : ℕ)
    (x : X) : Subsingleton (π_ n X x) :=
  ⟨fun a b => by
    obtain ⟨a, rfl⟩ := Quot.exists_rep a
    obtain ⟨b, rfl⟩ := Quot.exists_rep b
    exact congrArg (Quot.mk _) (Subtype.ext (ContinuousMap.ext fun _ => Subsingleton.elim _ _))⟩

/-- The zero module over the zero ring. -/
abbrev zeroModule : zeroRing.RingSpaceHomotopyModule where
  seq := zeroSeq
  act _ := ContinuousMap.const _ PUnit.unit
  act_base _ _ := rfl
  toLoop_act _ _ _ _ := rfl
  act_one _ := homotopic_of_eq (ContinuousMap.ext fun _ => rfl)
  act_zero _ := homotopic_of_eq (ContinuousMap.ext fun _ => rfl)
  act_mul _ _ := homotopic_of_eq (ContinuousMap.ext fun _ => rfl)
  act_add _ _ := homotopic_of_eq (ContinuousMap.ext fun _ => Path.ext (funext fun _ => rfl))

/-- The zero coalgebra structure on `0` (`Δ = 0`, `ε = 0`). -/
@[instance_reducible]
def zeroCoalgebra (R : Type) [CommRing R] : Coalgebra R PUnit.{1} where
  comul := 0
  counit := 0
  coassoc := LinearMap.ext fun x => by simp only [Subsingleton.elim x 0, map_zero]
  rTensor_counit_comp_comul := LinearMap.ext fun x => by simp only [Subsingleton.elim x 0, map_zero]
  lTensor_counit_comp_comul := LinearMap.ext fun x => by simp only [Subsingleton.elim x 0, map_zero]

/-- The zero coalgebra. -/
def zeroCoalg (R : Type) [CommRing R] : CoalgCat.{0} R where
  toModuleCat := ModuleCat.of R PUnit.{1}
  instCoalgebra := zeroCoalgebra R

instance (R : Type) [CommRing R] : Subsingleton (zeroCoalg R) :=
  inferInstanceAs (Subsingleton PUnit)

instance (R : Type) [CommRing R] : Coalgebra.IsCocomm R (zeroCoalg R) :=
  ⟨LinearMap.ext fun x => by simp only [Subsingleton.elim x 0, map_zero]⟩

/-- The zero flat coalgebra over the zero ring, `π₀C = 0`. -/
abbrev zeroFlat : zeroRing.FlatCoalgebra where
  pi0Ring := zeroPi0
  toModule := zeroModule
  coalg := ⟨zeroCoalg zeroPi0.ring, inferInstance, inferInstance⟩
  pi0Equiv :=
    haveI := subsingleton_pi_of_subsingleton (X := PUnit) 2 PUnit.unit
    { toFun := fun _ => 1, invFun := fun _ => 0,
      left_inv := fun _ => rfl,
      right_inv := fun _ => Subsingleton.elim _ _ }
  pi0Equiv_add _ _ := (subsingleton_pi_of_subsingleton (X := PUnit) 2 PUnit.unit).elim _ _
  pi0Equiv_smul _ _ _ _ := (subsingleton_pi_of_subsingleton (X := PUnit) 2 PUnit.unit).elim _ _
  higher n :=
    { mod := ModuleCat.of zeroPi0.ring PUnit.{1}
      equiv :=
        haveI := subsingleton_pi_of_subsingleton (X := zeroRing.carrier) (n + 1) zeroRing.zero
        { toFun := fun _ => 1, invFun := fun _ => PUnit.unit, left_inv := fun _ => rfl,
          right_inv := fun _ => Subsingleton.elim _ _ }
      map_add := fun _ _ =>
        (subsingleton_pi_of_subsingleton (X := zeroRing.carrier) (n + 1) zeroRing.zero).elim _ _
      map_smul := fun _ _ _ _ _ =>
        (subsingleton_pi_of_subsingleton (X := zeroRing.carrier) (n + 1) zeroRing.zero).elim _ _ }
  homotopyModule _ := ModuleCat.of zeroPi0.ring PUnit.{1}
  homotopyEquiv n :=
    haveI := subsingleton_pi_of_subsingleton (X := PUnit) (n + 3) PUnit.unit
    { toFun := fun _ => 1, invFun := fun _ => PUnit.unit, left_inv := fun _ => rfl,
      right_inv := fun _ => Subsingleton.elim _ _ }
  homotopyEquiv_add n _ _ :=
    (subsingleton_pi_of_subsingleton (X := PUnit) (n + 3) PUnit.unit).elim _ _
  homotopyEquiv_smul n _ _ _ _ :=
    (subsingleton_pi_of_subsingleton (X := PUnit) (n + 3) PUnit.unit).elim _ _
  tensorEquiv _ :=
    haveI := Module.subsingleton zeroPi0.ring
      ((ModuleCat.of zeroPi0.ring PUnit.{1}) ⊗[zeroPi0.ring] zeroCoalg zeroPi0.ring)
    LinearEquiv.ofSubsingleton _ _
  tensorEquiv_tmul n _ _ _ _ :=
    (subsingleton_pi_of_subsingleton (X := PUnit) (n + 3) PUnit.unit).elim _ _
  connective _ := subsingleton_pi_of_subsingleton (X := PUnit) _ _

/-- Over the zero ring the zero coalgebra is smooth of dimension `1` (rank is measured at
primes and `0` has none). -/
theorem isSmoothOfDim_zeroFlat : Coalgebra.IsSmoothOfDim zeroPi0.ring zeroFlat.coalg.obj 1 := by
  let S := zeroPi0.ring
  have : Subsingleton (DividedPowerCoalgebra S (Fin 0 → S)) := Module.subsingleton S _
  have : Subsingleton zeroFlat.coalg.obj := Module.subsingleton S _
  refine ⟨Fin 0 → S, inferInstance, inferInstance, inferInstance, inferInstance,
    funext fun p => isEmptyElim p, LinearEquiv.ofSubsingleton _ _, ?_⟩
  exact ⟨fun _ _ _ => (Module.subsingleton S _).elim _ _,
    fun _ _ _ _ _ => (Module.subsingleton S _).elim _ _,
    fun _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _⟩

/-- The zero coalgebra over the zero ring is smooth. -/
theorem isSmooth_zeroFlat : zeroFlat.IsSmooth :=
  let ⟨M, i₁, i₂, i₃, i₄, _, e, he⟩ := isSmoothOfDim_zeroFlat
  ⟨M, i₁, i₂, i₃, i₄, e, he⟩

/-- The point-valued functor on discrete algebras over `π₀ = 0`, pointed at `*`. -/
def zeroPointed : CommAlgCat.{0} zeroPi0.ring ⥤ Pointed.{0} :=
  (Functor.const _).obj (Pointed.of PUnit.unit)

/-- Over `π₀ = 0` the constant point is `cSpec(0)`. -/
def zeroPointedIso : zeroPointed ⋙ forget Pointed ≅ zeroFlat.cospectrum := by
  have hS : ∀ S : CommAlgCat.{0} zeroPi0.ring, Subsingleton S :=
    fun S => Module.subsingleton zeroPi0.ring S
  refine NatIso.ofComponents (fun S => Equiv.toIso
    { toFun := fun _ => ⟨0, @Subsingleton.elim _ (hS S) _ _,
        @Subsingleton.elim _ (Module.subsingleton S _) _ _⟩
      invFun := fun _ => PUnit.unit
      left_inv := fun _ => rfl
      right_inv := fun _ => ?_ }) ?_
  · exact GroupLike.ext (@Subsingleton.elim _ (Module.subsingleton S _) _ _)
  · intro S T f
    ext x
    exact GroupLike.ext (@Subsingleton.elim _ (Module.subsingleton T _) _ _)

/-- Over `π₀ = 0` the constant point is a pointed formal hyperplane. -/
theorem isPointedFormalHyperplane_zeroPointed :
    EInfinityRingSpace.IsPointedFormalHyperplane zeroPi0 zeroPointed :=
  ⟨zeroFlat, rfl, isSmooth_zeroFlat, ⟨zeroPointedIso⟩⟩

/-- Over `π₀ = 0` the constant point is a formal hyperplane of dimension `1`. -/
theorem isFormalHyperplaneOfDim_zeroPointed :
    Coalgebra.IsFormalHyperplaneOfDim zeroPi0.ring 1 (zeroPointed ⋙ forget Pointed) :=
  ⟨⟨zeroFlat.coalg, isSmooth_zeroFlat⟩, isSmoothOfDim_zeroFlat, ⟨zeroPointedIso⟩⟩

end

end FormalGroupOrientationSanity

namespace EInfinityRingSpace

open CategoryTheory TensorProduct FormalGroupOrientationSanity ComplementaryLemmas.EInfinityRing

/-- There is one map from the zero ring to each algebra over it. -/
theorem subsingleton_hom_zeroRing (A : EInfinityRingSpace pair) :
    Subsingleton (Hom zeroRing A) := by
  refine ⟨fun f g => Hom.eq_of_apply fun x => ?_⟩
  have h (f : Hom zeroRing A) : f.toContinuousMap x = A.zero := by
    rw [Subsingleton.elim x zeroRing.zero]
    exact (f.isHom_add default Fin.elim0).trans
      (congrArg _ (funext fun i => i.elim0))
  rw [h, h]

/-- The one-point pointed formal hyperplane `cSpec(0)` over the discrete `E∞`-ring `0`. -/
noncomputable abbrev zeroHyperplane : PointedFormalHyperplaneCat zeroPi0 :=
  ⟨zeroPointed, isPointedFormalHyperplane_zeroPointed⟩

/-- The functions on the one-point hyperplane are zero. -/
instance : Subsingleton zeroHyperplane.functions :=
  Module.subsingleton zeroPi0.ring _

/-- The discrete `E∞`-ring `0` as an adic algebra over itself. -/
noncomputable def zeroAdic : AdicEInfinityAlgebra zeroRing where
  ring := zeroRing
  pi0 := zeroPi0
  top := ⊥
  isAdicTopology := by
    let _ : TopologicalSpace zeroPi0.ring := ⊥
    have : DiscreteTopology zeroPi0.ring := ⟨rfl⟩
    exact ⟨⊥, ⟨∅, by simp⟩, is_bot_adic_iff.2 ⟨rfl⟩⟩
  unit := Hom.id zeroRing

instance : Subsingleton zeroAdic.pi0.ring := inferInstanceAs (Subsingleton PUnit)

/-- Degenerate case (the zero ring): the ring of functions of the one-point pointed formal
hyperplane `cSpec(0)` over the discrete `E∞`-ring `0` is `0`. -/
noncomputable def functionsDegenerate : HyperplaneFunctions zeroHyperplane where
  toAdicEInfinityAlgebra := zeroAdic
  pi0Equiv :=
    { toFun := fun _ => 0, invFun := fun _ => 0, left_inv := fun _ => Subsingleton.elim _ _,
      right_inv := fun _ => Subsingleton.elim _ _, map_mul' := fun _ _ => Subsingleton.elim _ _,
      map_add' := fun _ _ => Subsingleton.elim _ _ }
  isHomeomorph_pi0Equiv := isHomeomorph_iff_exists_inverse.2
    ⟨continuous_of_const fun _ _ => Subsingleton.elim _ _, fun _ => 0,
      fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _, continuous_const⟩
  pi0Equiv_pi0Map _ := Subsingleton.elim _ _
  η := ⟨⟨((cofibrantReplacement zeroRing).proj, ContinuousMap.const _
      (cofibrantReplacement zeroRing).proj), Hom.eq_of_apply fun _ =>
      Subsingleton.elim (α := zeroRing.carrier) _ _, rfl⟩,
    fun _ => isOpen_discrete _⟩
  pi0Map_η _ := Subsingleton.elim _ _
  flat n := ⟨zeroFlat.higher n, zeroFlat.higher n, inferInstance, fun k => ⟨
    haveI : Subsingleton (zeroFlat.higher n).mod := inferInstanceAs (Subsingleton PUnit)
    haveI := Module.subsingleton zeroPi0.ring
      ((zeroHyperplane.functions ⧸ RingHom.ker zeroHyperplane.augmentation ^ k) ⊗[zeroPi0.ring]
        (zeroFlat.higher n).mod)
    ⟨⟨0, 0, fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩,
      fun _ _ => Subsingleton.elim _ _⟩, fun _ _ _ _ => Subsingleton.elim _ _⟩⟩

/-- Degenerate case (the zero ring): the one-point pointed formal hyperplane over the discrete
`E∞`-ring `0`, with the constant preorientation. Not the source's object, whose `R` is not zero. -/
noncomputable def preorientedDegenerate : PreorientedFormalHyperplane zeroPi0 where
  X := zeroHyperplane
  functions := functionsDegenerate
  e := ⟨.const _ (functionsDegenerate.point _), rfl⟩

end EInfinityRingSpace
