import Canon.AlgebraicGeometry.Spectral.Cospectrum
import Canon.AlgebraicTopology.HomotopyColimit.Basic
import Mathlib.Algebra.Category.Grp.Basic

/-!
# Functors from algebras over a ring spectrum to modules over the integers

A formal group or a `p`-divisible group over a connective `E∞`-ring `R` is a functor from the
connective `E∞`-algebras over `R` to the connective modules over the integers. Here such a functor
is an ordinary functor from `E∞` ring spaces under `R` to simplicial abelian groups which takes
equivalences to weak equivalences.

An ordinary algebra over `π₀R` has to be an algebra over `R`. For this the path components of `R`
must be open, as they are in a CW complex. So `R` is replaced by `openComponents R`, which has the
same points and operations, and in which the path components have been made open.
-/

universe u v w

open CategoryTheory

namespace ComplementaryLemmas.ModuleFunctor

variable {X : Type u} [TopologicalSpace X]

/-- Two operations of an `E∞` operad with the same number of arguments, applied to arguments in the
same path components, give points of the same path component. -/
theorem mk_act_eq {C : Operad.{u}} (hC : C.IsEInfinity) (θ : C.UnbasedAlgebra X) {n : ℕ}
    (c c' : C.ops n) {y y' : Fin n → X}
    (h : ∀ i, ZerothHomotopy.mk (y i) = ZerothHomotopy.mk (y' i)) :
    ZerothHomotopy.mk (θ.act c y) = ZerothHomotopy.mk (θ.act c' y') := by
  obtain ⟨g, ⟨H⟩, -⟩ := hC.2 n
  have hc : ∀ c : C.ops n, Joined (g PUnit.unit) c := fun c =>
    ⟨(H.evalAt c : Path _ _)⟩
  obtain ⟨p⟩ := (hc c).symm.trans (hc c')
  have hq : ∀ i, Joined (y i) (y' i) := fun i => Quotient.exact (h i)
  exact ZerothHomotopy.sound (((p.prod (Path.pi fun i => (hq i).somePath)).map
    (θ.continuous_act n)))

/-- A surjection from the path components to a commutative monoid which takes one binary operation
of an `E∞` operad to the product takes every operation to the product. -/
theorem map_act_eq_prod {C : Operad.{u}} (hC : C.IsEInfinity) (θ : C.UnbasedAlgebra X) {M : Type w}
    [CommMonoid M] (q : ZerothHomotopy X → M) (hq : Function.Surjective q) (c₂ : C.ops 2)
    (h₂ : ∀ a b, q (.mk (θ.act c₂ ![a, b])) = q (.mk a) * q (.mk b)) {n : ℕ} (c : C.ops n)
    (y : Fin n → X) : q (.mk (θ.act c y)) = ∏ i, q (.mk (y i)) := by
  choose g _ using hC.2
  have split {n : ℕ} (js : Fin 2 → ℕ) (h : ∑ i, js i = n) (c : C.ops n) (y : Fin n → X) :
      q (.mk (θ.act c y)) = ∏ i, q (.mk (θ.act (g (js i) PUnit.unit) fun l =>
        y (finCongr h (finSigmaFinEquiv ⟨i, l⟩)))) := by
    rw [mk_act_eq hC θ c (C.relabel (finCongr h) (C.comp js c₂ fun i => g (js i) PUnit.unit))
      fun _ => rfl, θ.act_relabel, θ.act_comp, Fin.prod_univ_two, ← h₂]
    refine congrArg (fun z => q (.mk (θ.act c₂ z))) (funext fun i => ?_)
    fin_cases i <;> rfl
  have one (c : C.ops 1) (y : Fin 1 → X) : q (.mk (θ.act c y)) = q (.mk (y 0)) := by
    rw [mk_act_eq hC θ c C.one fun _ => rfl, θ.act_one]
  induction n with
  | zero =>
    obtain ⟨a, ha⟩ := hq 1
    obtain ⟨a, rfl⟩ := ZerothHomotopy.mk_surjective a
    have h := split (n := 1) ![1, 0] (by simp) C.one fun _ => a
    rw [one, ha, Fin.prod_univ_two] at h
    have h₀ := (one (g 1 PUnit.unit) fun _ => a).trans ha
    rw [Fin.prod_univ_zero, mk_act_eq hC θ c (g 0 PUnit.unit) (y' := fun _ => a) fun i => i.elim0]
    exact (one_mul _).symm.trans ((congrArg (· * _) h₀.symm).trans h.symm)
  | succ n ih =>
    have h : ∑ i, ![n, 1] i = n + 1 := by simp
    let f (p : Σ i, Fin (![n, 1] i)) : M := q (.mk (y (finCongr h (finSigmaFinEquiv p))))
    have h' (i : Fin 2) : q (.mk (θ.act (g (![n, 1] i) PUnit.unit) fun l =>
        y (finCongr h (finSigmaFinEquiv ⟨i, l⟩)))) = ∏ l, f ⟨i, l⟩ := by
      fin_cases i
      · exact ih _ _
      · exact (one _ _).trans (Fin.prod_univ_one fun l : Fin 1 => f ⟨1, l⟩).symm
    rw [split ![n, 1] h c y, Finset.prod_congr rfl fun i _ => h' i, ← Fintype.prod_sigma]
    exact Equiv.prod_comp (finSigmaFinEquiv.trans (finCongr h)) fun k => q (.mk (y k))

/-- A space with its path components made open: the coarsest topology that is finer than the given
one and for which every path component is open. -/
def OpenComponents (X : Type u) : Type u := X

namespace OpenComponents

/-- A point of the given space. -/
def of (x : X) : OpenComponents X := x

/-- The point of the given space. -/
def val (x : OpenComponents X) : X := x

instance : TopologicalSpace (OpenComponents X) :=
  .induced val ‹_› ⊓ .induced (fun x => ZerothHomotopy.mk x.val) ⊥

/-- A map is continuous for the topology with open path components if it is continuous for the given
topology and the path component of the image is a locally constant function. -/
theorem continuous_iff {Y : Type v} [TopologicalSpace Y] {f : Y → OpenComponents X} :
    Continuous f ↔ Continuous (fun y => (f y).val) ∧
      IsLocallyConstant fun y => ZerothHomotopy.mk (f y).val := by
  refine continuous_inf_rng.trans
    (and_congr continuous_induced_rng (continuous_induced_rng.trans ?_))
  let _ : TopologicalSpace (ZerothHomotopy X) := ⊥
  have : DiscreteTopology (ZerothHomotopy X) := ⟨rfl⟩
  exact (IsLocallyConstant.iff_continuous _).symm

theorem continuous_val : Continuous (val : OpenComponents X → X) :=
  (continuous_iff.1 continuous_id).1

theorem isLocallyConstant_mk :
    IsLocallyConstant fun x : OpenComponents X => ZerothHomotopy.mk x.val :=
  (continuous_iff.1 continuous_id).2

/-- A continuous map, on the spaces with their path components made open. -/
def map {Y : Type v} [TopologicalSpace Y] (f : C(X, Y)) :
    C(OpenComponents X, OpenComponents Y) where
  toFun x := of (f x.val)
  continuous_toFun := continuous_iff.2 ⟨f.continuous.comp continuous_val,
    isLocallyConstant_mk.comp (ZerothHomotopy.lift (ZerothHomotopy.mk ∘ f) fun _ _ p =>
      ZerothHomotopy.sound (p.map f.continuous))⟩

end OpenComponents

/-- An operation of an `E∞` operad acts continuously for the topology with open path components. -/
theorem continuous_act_openComponents {C : Operad.{u}} (hC : C.IsEInfinity) (θ : C.UnbasedAlgebra X)
    (n : ℕ) : Continuous fun p : C.ops n × (Fin n → OpenComponents X) =>
      OpenComponents.of (θ.act p.1 fun i => (p.2 i).val) := by
  have h (i : Fin n) := OpenComponents.continuous_iff.1
    ((continuous_apply i).comp continuous_snd : Continuous fun p : C.ops n ×
      (Fin n → OpenComponents X)
      => p.2 i)
  have hv : Continuous fun p : C.ops n × (Fin n → OpenComponents X) =>
    (p.1, fun i => (p.2 i).val) :=
    Continuous.prodMk continuous_fst (continuous_pi fun i => (h i).1)
  exact OpenComponents.continuous_iff.2 ⟨(θ.continuous_act n).comp hv,
    (IsLocallyConstant.iff_eventually_eq _).2 fun p => (Filter.eventually_all.2 fun i =>
      (h i).2.eventually_eq p).mono fun q hq => mk_act_eq hC θ _ _ hq⟩

/-- An action of an `E∞` operad on a space is one on the space with its path components made
open. -/
def actOpenComponents {C : Operad.{u}} (hC : C.IsEInfinity) (θ : C.UnbasedAlgebra X) :
    C.UnbasedAlgebra (OpenComponents X) where
  base := θ.base
  toAlgebra :=
    { act := fun c y => .of (θ.act c fun i => (y i).val)
      continuous_act := continuous_act_openComponents hC θ
      act_zero := (congrArg (θ.act default) (Subsingleton.elim _ _)).trans θ.act_zero
      act_one := fun y => θ.act_one y
      act_comp := fun js c d y => θ.act_comp js c d y
      act_relabel := fun e c y => θ.act_relabel e c y }

variable {P : Operad.EInfinityPair.{u}}

/-- The `E∞` ring space `R` with its path components made open: the same points and operations, and
a finer topology with the same path components. -/
def openComponents (R : EInfinityRingSpace P) : EInfinityRingSpace P where
  carrier := OpenComponents R.carrier
  addAct := actOpenComponents P.isEInfinity_add R.addAct
  mulAct := actOpenComponents P.isEInfinity_mul R.mulAct
  act_distrib i g c x y := by
    have h (z : R.carrier) : (fun l => (Function.update x i (OpenComponents.of z) l).val) =
        Function.update (fun l => (x l).val) i z := funext fun l => by
      by_cases hl : l = i
      · subst hl
        simp only [Function.update_self]
        rfl
      · simp only [Function.update_of_ne hl]
    refine (congrArg (R.mulAct.act g) (h _)).trans ((R.act_distrib i g c _ _).trans ?_)
    exact congrArg (R.addAct.act (P.distrib i g c)) (funext fun l => (congrArg (R.mulAct.act g)
      (h (y l))).symm)

/-- A map of `E∞` ring spaces is determined by its underlying continuous map. -/
theorem hom_ext {R S : EInfinityRingSpace P} {f g : R.Hom S}
    (h : f.toContinuousMap = g.toContinuousMap) : f = g := by
  cases f
  cases g
  cases h
  rfl

/-- The identity, as a map to `R` from `R` with its path components made open. -/
def openComponentsTo (R : EInfinityRingSpace P) : (openComponents R).Hom R where
  toContinuousMap := ⟨OpenComponents.val, OpenComponents.continuous_val⟩
  isHom_add _ _ := rfl
  isHom_mul _ _ := rfl

/-- A map of `E∞` ring spaces, on the spaces with their path components made open. -/
def openComponentsMap {R S : EInfinityRingSpace P} (f : R.Hom S) :
    (openComponents R).Hom (openComponents S) where
  toContinuousMap := OpenComponents.map (X := R.carrier) (Y := S.carrier) f.toContinuousMap
  isHom_add c y := f.isHom_add c y
  isHom_mul c y := f.isHom_mul c y

section Pi0

variable {R : EInfinityRingSpace P} (R₀ : R.Pi0Ring)

/-- Every additive operation induces the sum in `π₀R`. -/
theorem equiv_symm_mk_addAct {n : ℕ} (c : P.add.ops n) (y : Fin n → R.carrier) :
    R₀.equiv.symm (.mk (R.addAct.act c y)) = ∑ i, R₀.equiv.symm (.mk (y i)) := by
  have h := map_act_eq_prod P.isEInfinity_add R.addAct
    (fun x => Multiplicative.ofAdd (R₀.equiv.symm x))
    (Multiplicative.ofAdd.surjective.comp R₀.equiv.symm.surjective) _
    (fun a b => congrArg Multiplicative.ofAdd (R₀.equiv.symm_apply_eq.2 ((R₀.map_add _ _).trans
      (congrArg₂ R.pi0Add (R₀.equiv.apply_symm_apply (.mk a))
        (R₀.equiv.apply_symm_apply (.mk b)))).symm)) c y
  exact Multiplicative.ofAdd.injective (h.trans (ofAdd_sum _ _).symm)

/-- Every multiplicative operation induces the product in `π₀R`. -/
theorem equiv_symm_mk_mulAct {n : ℕ} (c : P.mul.ops n) (y : Fin n → R.carrier) :
    R₀.equiv.symm (.mk (R.mulAct.act c y)) = ∏ i, R₀.equiv.symm (.mk (y i)) :=
  map_act_eq_prod P.isEInfinity_mul R.mulAct R₀.equiv.symm R₀.equiv.symm.surjective _
    (fun a b => R₀.equiv.symm_apply_eq.2 ((R₀.map_mul _ _).trans
      (congrArg₂ R.pi0Mul (R₀.equiv.apply_symm_apply (.mk a))
        (R₀.equiv.apply_symm_apply (.mk b)))).symm) c y

/-- A ring map from `π₀R` to an ordinary ring, as a map of `E∞` ring spaces from `R` with its path
components made open. -/
def homOfPi0 {S : Type u} [CommRing S] (φ : R₀.ring →+* S) :
    (openComponents R).Hom (.ofCommRing P S) where
  toContinuousMap := ⟨fun x => φ (R₀.equiv.symm (.mk (OpenComponents.val x))),
    @IsLocallyConstant.continuous _ _ _ ⊥ _
      (OpenComponents.isLocallyConstant_mk.comp fun x => φ (R₀.equiv.symm x))⟩
  isHom_add c _ := (congrArg φ (equiv_symm_mk_addAct R₀ c _)).trans (map_sum φ _ _)
  isHom_mul c _ := (congrArg φ (equiv_symm_mk_mulAct R₀ c _)).trans (map_prod φ _ _)

/-- The ordinary algebras over `π₀R`, with the discrete topology, as algebras over `R` with its path
components made open. -/
def ordinaryAlgebras : CommAlgCat.{u} R₀.ring ⥤ Under (openComponents R) where
  obj S := Under.mk (homOfPi0 R₀ (algebraMap R₀.ring S))
  map {S T} f := Under.homMk
    ({ toContinuousMap := ⟨f.hom, continuous_bot⟩
       isHom_add := fun _ y => map_sum f.hom (M := S) y Finset.univ
       isHom_mul := fun _ y => map_prod f.hom (M := S) y Finset.univ } :
        (EInfinityRingSpace.ofCommRing P S).Hom (.ofCommRing P T)) <| hom_ext <| by
      exact ContinuousMap.ext fun x => f.hom.commutes _
  map_id S := rfl
  map_comp f g := rfl

end Pi0

open Simplicial in
/-- The group of path components of a simplicial abelian group: the vertices modulo the differences
of the two ends of an edge. -/
def pi0 : SimplicialObject AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u} where
  obj A := .of (A _⦋0⦌ ⧸ ((A.δ 0).hom - (A.δ 1).hom : A _⦋1⦌ →+ A _⦋0⦌).range)
  map {A B} f := AddCommGrpCat.ofHom <| QuotientAddGroup.map _ _ (f.app (.op ⦋0⦌)).hom <| by
    rintro _ ⟨x, rfl⟩
    refine ⟨(f.app (.op ⦋1⦌)).hom x, ?_⟩
    have h (i : Fin 2) := ConcreteCategory.congr_hom (SimplicialObject.δ_naturality f i) x
    exact (congrArg₂ (· - ·) (h 0).symm (h 1).symm).trans (map_sub (f.app (.op ⦋0⦌)).hom _ _).symm
  map_id A := by
    ext x
    rfl
  map_comp f g := by
    ext x
    rfl

/-- The functor of underlying spaces of a functor to simplicial abelian groups. -/
abbrev underlyingSpaces {C : Type v} [Category.{w} C] (G : C ⥤ SimplicialObject AddCommGrpCat.{u}) :
    C ⥤ SSet.{u} :=
  G ⋙ (SimplicialObject.whiskering _ _).obj (forget AddCommGrpCat)

/-- Two functors to spaces are equivalent if they are joined by a chain of natural transformations,
in either direction, all of whose components are weak equivalences. -/
def AreEquivalent {C : Type v} [Category.{w} C] (F G : C ⥤ SSet.{u}) : Prop :=
  Relation.EqvGen (fun F G : C ⥤ SSet.{u} => ∃ α : F ⟶ G, ∀ X, SSet.IsWeakEquivalence (α.app X)) F G

variable {R : EInfinityRingSpace P}

/-- A functor from `E∞` algebras over `R` to simplicial abelian groups *represents* a functor from
the `∞`-category of connective `E∞` algebras over `R` to that of connective modules over the
integers if it takes equivalences to weak equivalences. -/
def IsHomotopical (G : Under (openComponents R) ⥤ SimplicialObject AddCommGrpCat.{u}) : Prop :=
  ∀ ⦃A B : Under (openComponents R)⦄ (f : A ⟶ B), EInfinityRingSpace.Hom.IsEquivalence f.right →
    SSet.IsWeakEquivalence ((underlyingSpaces G).map f)

/-- The restriction of `G` to ordinary algebras over `π₀R`, and to the groups of path components:
`S ↦ π₀G(S)`. -/
def discrete (R₀ : R.Pi0Ring)
    (G : Under (openComponents R) ⥤ SimplicialObject AddCommGrpCat.{u}) :
    CommAlgCat.{u} R₀.ring ⥤ AddCommGrpCat.{u} :=
  ordinaryAlgebras R₀ ⋙ G ⋙ pi0

/-- An adic `E∞` algebra over `R`, as an algebra over `R` with its path components made open. -/
def restrictAdic (O : AdicEInfinityAlgebra R) : AdicEInfinityAlgebra (openComponents R) :=
  { O with unit := O.unit.comp (openComponentsTo R) }

/-- The formal spectrum of an adic `E∞` algebra over `R`, as a functor to simplicial sets on the
algebras over `R` with its path components made open. -/
noncomputable def formalSpectrumSSet (O : AdicEInfinityAlgebra R) :
    Under (openComponents R) ⥤ SSet.{u} :=
  (restrictAdic O).formalSpectrum ⋙ TopCat.toSSet

end ComplementaryLemmas.ModuleFunctor
