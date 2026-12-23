import Canon.AlgebraicGeometry.Spectral.FormalGroup
import Canon.Lemmas.ComplementaryLemmas.EInfinityRing.Corepresented
import Canon.Lemmas.ComplementaryLemmas.EilenbergMacLaneModule.FlatCoalgebra
import Canon.Lemmas.ComplementaryLemmas.SmoothCoalgebra.Points
import Canon.Lemmas.CobordismProgram.Realization.UnitEquivalence
import Canon.Lemmas.SSet.CommaNerve
import Canon.Lemmas.SSet.UliftWeakEquivalence
import Mathlib.Topology.UnitInterval

/-!
# The formal group of dimension zero

Over every commutative ring `k`, as a discrete ring space, the zero functor is a formal group. Its
ring of functions is `k`.

## Main results

* `ComplementaryLemmas.TrivialFormalGroup.isFormalGroup`: the zero functor is a formal group.
-/

universe u

open CategoryTheory EInfinityRingSpace TensorProduct Simplicial
open ComplementaryLemmas.ModuleFunctor ComplementaryLemmas.EilenbergMacLane ComplementaryLemmas.EInfinityRing
open scoped unitInterval Topology

noncomputable section

namespace ComplementaryLemmas.TrivialFormalGroup

variable (P : Operad.EInfinityPair.{u}) (k : Type u) [CommRing k]

section Contraction

variable {P k} in
/-- The path components of a discrete ring are open. -/
def toOpenComponents : (ofCommRing P k).Hom (openComponents (ofCommRing P k)) where
  toContinuousMap := ⟨fun x => OpenComponents.of x, continuous_of_discreteTopology⟩
  isHom_add _ _ := rfl
  isHom_mul _ _ := rfl

/-- The discrete ring `k` as an adic algebra over itself. -/
def selfAlgebra : AdicEInfinityAlgebra (ofCommRing P k) where
  ring := ofCommRing P k
  pi0 := pi0Ring P k
  top := ⊥
  isAdicTopology := by
    let _ : TopologicalSpace (pi0Ring P k).ring := ⊥
    have : DiscreteTopology (pi0Ring P k).ring := ⟨rfl⟩
    exact ⟨⊥, Submodule.fg_bot, is_bot_adic_iff.2 this⟩
  unit := Hom.id _

/-- The path `t ↦ s + t - s t` from `s` to one in the unit interval. -/
def pushToOne (s : I) : C(I, I) := ⟨fun t => σ (σ s * σ t), by fun_prop⟩

/-- The path depends continuously on its starting point. -/
theorem continuous_pushToOne : Continuous pushToOne :=
  ContinuousMap.continuous_of_continuous_uncurry _ (by
    change Continuous fun p : I × I => σ (σ p.1 * σ p.2)
    fun_prop)

/-- The inverse, on cofibrant replacements, of the structure map of `k` as an algebra over itself. -/
def structureInverse : (cofibrantReplacement (ofCommRing P k)).ring.Hom
    (cofibrantReplacement (openComponents (ofCommRing P k))).ring :=
  (cofibrantReplacementMap toOpenComponents).hom

variable {P k} in
theorem comp_structureInverse_comp {B : EInfinityRingSpace P}
    (f : (cofibrantReplacement (openComponents (ofCommRing P k))).ring.Hom B) :
    (f.comp (structureInverse P k)).comp
      (cofibrantReplacementMap (restrictAdic (selfAlgebra P k)).unit).hom = f :=
  congrArg f.comp ((cofibrantReplacementMap_comp toOpenComponents
    (restrictAdic (selfAlgebra P k)).unit).symm.trans (cofibrantReplacementMap_id _))

variable {P k} in
theorem comp_comp_structureInverse {B : EInfinityRingSpace P}
    (f : (cofibrantReplacement (ofCommRing P k)).ring.Hom B) :
    (f.comp (cofibrantReplacementMap (restrictAdic (selfAlgebra P k)).unit).hom).comp
      (structureInverse P k) = f :=
  congrArg f.comp ((cofibrantReplacementMap_comp (restrictAdic (selfAlgebra P k)).unit
    toOpenComponents).symm.trans (cofibrantReplacementMap_id _))

variable (B : Under (openComponents (ofCommRing P k)))

/-- The value at an algebra of the formal spectrum of `k` over `k` is a path space: it is contracted
to the structure map of the algebra. -/
def contraction : C(I × (restrictAdic (selfAlgebra P k)).formalSpectrum.obj B,
    (restrictAdic (selfAlgebra P k)).formalSpectrum.obj B) where
  toFun p := ⟨⟨((p.2.1.1.2 p.1).comp (structureInverse P k), p.2.1.1.2.comp (pushToOne p.1)), by
    have h : pushToOne p.1 0 = p.1 := by simp [pushToOne]
    exact (congrArg p.2.1.1.2 h).trans (comp_structureInverse_comp _).symm, by
    have h : pushToOne p.1 1 = 1 := by simp [pushToOne]
    exact (congrArg p.2.1.1.2 h).trans p.2.1.2.2⟩, by
    have : DiscreteTopology (restrictAdic (selfAlgebra P k)).pi0.ring := ⟨rfl⟩
    exact IsLocallyConstant.of_discrete _⟩
  continuous_toFun := by
    have h := (continuous_formalSpectrum_path (restrictAdic (selfAlgebra P k)) B).comp
      (continuous_snd (X := I))
    exact continuous_toFormalSpectrum ((continuous_precomp_hom (structureInverse P k)).comp
      (continuous_eval.comp (h.prodMk continuous_fst)))
        (h.compCM (continuous_pushToOne.comp continuous_fst))

/-- The formal spectrum of `k` over `k` has contractible values. -/
theorem isHomotopyEquiv_const :
    (.const _ PUnit.unit : C((restrictAdic (selfAlgebra P k)).formalSpectrum.obj B,
      PUnit.{u + 1})).IsHomotopyEquiv := by
  have hd : DiscreteTopology (restrictAdic (selfAlgebra P k)).pi0.ring := ⟨rfl⟩
  let g := EInfinityRingSpace.Hom.comp B.hom (cofibrantReplacement (openComponents _)).proj
  let x : (restrictAdic (selfAlgebra P k)).formalSpectrum.obj B :=
    ⟨⟨(g.comp (structureInverse P k), .const _ g), (comp_structureInverse_comp _).symm, rfl⟩,
      IsLocallyConstant.of_discrete _⟩
  let H : ContinuousMap.Homotopy (.id _) (.const _ x) :=
    { toContinuousMap := contraction P k B
      map_zero_left := fun y => by
        have h (t : I) : pushToOne 0 t = t := by simp [pushToOne]
        exact Subtype.ext (Subtype.ext (Prod.ext
          ((congrArg (EInfinityRingSpace.Hom.comp · (structureInverse P k)) y.1.2.1).trans
            (comp_comp_structureInverse _))
          (ContinuousMap.ext fun t => congrArg y.1.1.2 (h t))))
      map_one_left := fun y => by
        have h (t : I) : pushToOne 1 t = 1 := by simp [pushToOne]
        exact Subtype.ext (Subtype.ext (Prod.ext
          (congrArg (EInfinityRingSpace.Hom.comp · (structureInverse P k)) y.1.2.2)
          (ContinuousMap.ext fun t => (congrArg y.1.1.2 (h t)).trans y.1.2.2))) }
  exact ⟨.const _ x, ⟨H.symm⟩, ⟨.refl _⟩⟩

end Contraction

/-- The zero functor from the algebras over `k` to the simplicial abelian groups. -/
def zeroFunctor : Under (openComponents (ofCommRing P k)) ⥤ SimplicialObject AddCommGrpCat.{u} :=
  (Functor.const _).obj ((SimplicialObject.const _).obj (.of PUnit))

/-- The map from the formal spectrum of `k` over `k` to the zero functor. -/
def toZeroFunctor : formalSpectrumSSet (selfAlgebra P k) ⟶ underlyingSpaces (zeroFunctor P k) where
  app _ := { app := fun _ => ↾fun _ => PUnit.unit }

/-- The zero functor is the formal spectrum of `k` over `k`. -/
theorem isWeakEquivalence_toZeroFunctor (B : Under (openComponents (ofCommRing P k))) :
    SSet.IsWeakEquivalence ((toZeroFunctor P k).app B) := by
  let i : TopCat.toSSet.obj (TopCat.of PUnit.{u + 1}) ⟶
      (underlyingSpaces (zeroFunctor P k)).obj B :=
    { app := fun _ => ↾fun _ => PUnit.unit }
  have hi : IsIso i := by
    have (n : SimplexCategoryᵒᵖ) : IsIso (i.app n) := (isIso_iff_bijective _).2
      ⟨fun a b _ => (TopCat.toSSetObjEquiv _ _).injective (ContinuousMap.ext fun _ => rfl),
        fun _ => ⟨(TopCat.toSSetObjEquiv _ _).symm (.const _ PUnit.unit), rfl⟩⟩
    exact NatIso.isIso_of_isIso_app _
  have h := CobordismProgram.Realization.isWeakEquivalence_toSSet_map_of_isHomotopyEquiv
    (TopCat.ofHom _) (isHomotopyEquiv_const P k B)
  exact (SSet.Ulift.isWeakEquivalence_iff_higherCat _).2
    (h.comp (HigherCat.isWeakEquivalence_of_isIso i))

/-- The ground ring as a flat coalgebra over itself. -/
def selfCoalgebra : FlatCocommCoalgCat.{u, u} k :=
  ⟨CoalgCat.of k k, inferInstanceAs (Module.Flat k k), inferInstanceAs (Coalgebra.IsCocomm k k)⟩

instance (S : CommAlgCat.{u} (pi0Ring P k).ring) :
    Subsingleton ((underlyingHyperplane (pi0Ring P k) (zeroFunctor P k)).obj S) :=
  ⟨fun a b => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective b
    rfl⟩

/-- The point is a formal hyperplane, of dimension zero. -/
theorem isFormalHyperplane :
    IsFormalHyperplane (pi0Ring P k) (underlyingHyperplane (pi0Ring P k) (zeroFunctor P k)) := by
  have h (S : CommAlgCat.{u} k) : Unique ((Coalgebra.cospectrum k k).obj S) :=
    have := SmoothCoalgebra.subsingleton_groupLike_self (R := k) S
    ⟨⟨⟨_, SmoothCoalgebra.isGroupLikeElem_one_tmul_one S⟩⟩, fun a => this.elim _ _⟩
  have h' (S : CommAlgCat.{u} (pi0Ring P k).ring) :
      Unique ((underlyingHyperplane (pi0Ring P k) (zeroFunctor P k)).obj S) :=
    ⟨⟨QuotientAddGroup.mk PUnit.unit⟩, fun _ => Subsingleton.elim _ _⟩
  exact ⟨flatCoalgebra P (selfCoalgebra k), rfl, SmoothCoalgebra.isSmooth_self,
    ⟨NatIso.ofComponents (fun S => (@Equiv.ofUnique _ _ (h' S) (h S)).toIso) fun {S T} f => by
      ext a
      exact (h T).instSubsingleton.elim _ _⟩⟩

section Functions

variable {P} {R : EInfinityRingSpace P} {R₀ : R.Pi0Ring} {X : CommAlgCat.{u} R₀.ring ⥤ Type u}

/-- A smooth coalgebra whose cospectrum has a single point over the dual numbers is the ground
ring. -/
theorem bijective_counit_coalg (C : R.FlatCoalgebra) (hC : C.pi0Ring = R₀)
    (hs : C.IsSmooth ∧ Nonempty (X ≅ hC ▸ C.cospectrum))
    [h : Subsingleton (X.obj (.of R₀.ring (DualNumber R₀.ring)))] :
    Function.Bijective (Coalgebra.counit : C.coalg.obj →ₗ[C.pi0Ring.ring] C.pi0Ring.ring) := by
  subst hC
  obtain ⟨hs, ⟨e⟩⟩ := hs
  have := C.coalg.property.1
  have : Subsingleton (GroupLike (DualNumber C.pi0Ring.ring)
      (DualNumber C.pi0Ring.ring ⊗[C.pi0Ring.ring] C.coalg.obj)) :=
    (e.app (.of _ (DualNumber C.pi0Ring.ring))).toEquiv.symm.subsingleton
  exact SmoothCoalgebra.bijective_counit hs

/-- The ring of functions of a formal hyperplane with a single point over the dual numbers is the
ground ring. -/
theorem bijective_algebraMap (h : IsFormalHyperplane R₀ X)
    [Subsingleton (X.obj (.of R₀.ring (DualNumber R₀.ring)))] :
    Function.Bijective (algebraMap R₀.ring h.ringOfFunctions) :=
  (SmoothCoalgebra.bijective_algebraMap_dual
    (bijective_counit_coalg h.choose h.choose_spec.fst h.choose_spec.snd)).comp
      (ConcreteCategory.bijective_of_isIso (eqToHom
        (congrArg Pi0Ring.ring h.choose_spec.fst.symm)))

/-- The ring of functions of a formal hyperplane with a single point over the dual numbers is
discrete. -/
theorem discreteTopology (h : IsFormalHyperplane R₀ X)
    [Subsingleton (X.obj (.of R₀.ring (DualNumber R₀.ring)))] :
    DiscreteTopology h.ringOfFunctions :=
  SmoothCoalgebra.discreteTopology_dual
    (bijective_counit_coalg h.choose h.choose_spec.fst h.choose_spec.snd)

end Functions

/-- The ring `k` is the ring of functions of the point. -/
def functionRing : FunctionRing (isFormalHyperplane P k) :=
  have hd := discreteTopology (isFormalHyperplane P k)
  have hb := bijective_algebraMap (isFormalHyperplane P k)
  { toAdicEInfinityAlgebra := selfAlgebra P k
    pi0Equiv := RingEquiv.ofBijective
      (algebraMap (pi0Ring P k).ring (isFormalHyperplane P k).ringOfFunctions) hb
    isHomeomorph_pi0Equiv :=
      have : DiscreteTopology (selfAlgebra P k).pi0.ring := ⟨rfl⟩
      ⟨continuous_of_discreteTopology, fun _ _ => isOpen_discrete _, hb⟩
    pi0Equiv_pi0Map := fun r => rfl
    ideal := ⊥
    isIdealOfDefinition := ⟨Submodule.fg_bot, is_bot_adic_iff.2 hd⟩
    flat := fun n => by
      have h : Subsingleton (higherHomotopy P k n).mod := inferInstanceAs (Subsingleton PUnit)
      have h' (S : Submodule (pi0Ring P k).ring (higherHomotopy P k n).mod) :
          Subsingleton ((higherHomotopy P k n).mod ⧸ S) := inferInstance
      exact ⟨higherHomotopy P k n, higherHomotopy P k n, .of_subsingleton _ _, fun j =>
        ⟨⟨equivOfSubsingletonOfSubsingleton (fun _ => 0) fun _ => 0, fun _ _ => (h' _).elim _ _⟩,
          fun _ _ _ _ => (h' _).elim _ _⟩⟩ }

/-- **The zero functor is a formal group**, of dimension zero, over every commutative ring. -/
theorem isFormalGroup : IsFormalGroup (pi0Ring P k) (zeroFunctor P k) where
  isHomotopical _ _ f _ :=
    have : IsIso ((underlyingSpaces (zeroFunctor P k)).map f) := inferInstanceAs
      (IsIso (((SimplicialObject.whiskering _ _).obj (forget AddCommGrpCat)).map (𝟙 _)))
    SSet.isWeakEquivalence_of_isIso _
  isFormalHyperplane := isFormalHyperplane P k
  exists_functionRing := ⟨functionRing P k,
    .symm _ _ (.rel _ _ ⟨toZeroFunctor P k, isWeakEquivalence_toZeroFunctor P k⟩)⟩

end ComplementaryLemmas.TrivialFormalGroup
