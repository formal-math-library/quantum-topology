/-
Bundles of a trivial group.
-/
import Canon.Lemmas.ClassicalLanglands.Semistable.Commutative
import Canon.Lemmas.ClassicalLanglands.Semistable.Parabolic
import Canon.Lemmas.Hopf.UnipotentPoints
import Canon.Lemmas.StatementNotions.AmpleGeneratorProduct.EmptyCurve
import Canon.RingTheory.HopfAlgebra.SpecialLinearGroup
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono

/-!
# Bundles of a trivial group

A torsor under a trivial group is its base, so all families of bundles of such a group come from one
family over a point, and the stack of these bundles is a point.

## Main definitions

* `ComplementaryLemmas.isTerminalOfTrivialGroup`: the universal family.

## Main results

* `ComplementaryLemmas.isIso_proj`: torsors under a trivial group.
* `ComplementaryLemmas.isReductive_of_counit`: a trivial group is reductive.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry
open ClassicalLanglands HopfAlgebra
open scoped TensorProduct MonObj

namespace ComplementaryLemmas

section Torsor

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] (hG : IsTerminal G)

include hG in
/-- The action of a trivial group is trivial. -/
theorem act_eq_fst {Y : Over B} (P : SchemeTorsor G Y) : P.act = fst P.tot G := by
  have h : fst P.tot G ≫ lift (𝟙 P.tot) 1 = 𝟙 _ :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (hG.hom_ext _ _)
  rw [← Category.id_comp P.act, ← h, Category.assoc, P.action.act_one_point, Category.comp_id]

include hG in
/-- **A torsor under a trivial group is its base.** -/
theorem isIso_proj {Y : Over B} (P : SchemeTorsor G Y) : IsIso P.proj := by
  have h : IsPullback (fst P.tot G) (fst P.tot G) P.proj P.proj :=
    act_eq_fst hG P ▸ P.isPullback
  have : IsIso (fst P.tot G) := ⟨lift (𝟙 P.tot) 1,
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (hG.hom_ext _ _), lift_fst _ _⟩
  have : Mono P.proj := IsKernelPair.mono_of_isIso_fst h
  have : Mono P.proj.left := inferInstance
  have := P.flat
  have := P.surjective
  have := P.locallyOfFinitePresentation
  have := IsOpenImmersion.of_flat_of_mono P.proj.left
  have : IsIso ((Over.forget B).map P.proj) :=
    isIso_of_isOpenImmersion_of_opensRange_eq_top P.proj.left
      (top_unique fun x _ => P.proj.left.surjective x)
  exact isIso_of_reflects_iso P.proj (Over.forget B)

/-- A family of bundles of a trivial group over the base itself is universal. -/
def isTerminalOfTrivialGroup {C : Over B} (P : SchemeTorsor G (C ⊗ 𝟙_ (Over B))) :
    IsTerminal (⟨𝟙_ (Over B), P⟩ : Bun C G) := by
  have hP := isIso_proj hG P
  refine IsTerminal.ofUniqueHom (fun a => ⟨toUnit a.base, ?_⟩) fun a m => ?_
  · have := isIso_proj hG a.torsor
    exact ⟨a.torsor.proj ≫ (C ◁ toUnit a.base) ≫ inv P.proj,
      IsPullback.of_vert_isIso ⟨by simp⟩, by
        rw [act_eq_fst hG, act_eq_fst hG, lift_fst]⟩
  · refine Bun.Hom.ext' (toUnit_unique _ _) ?_
    rw [← cancel_mono P.proj]
    exact (m.map.isPullback.w.trans (congrArg (fun f => a.torsor.proj ≫ C ◁ f)
      (toUnit_unique m.base (toUnit a.base)))).trans (by simp)

end Torsor

section Functions

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  (hH : ∀ h : H, algebraMap k H (Coalgebra.counit h) = h)

include hH in
/-- **A group without functions other than constants is reductive.** -/
theorem isReductive_of_counit : IsReductive k H := by
  let K := AlgebraicClosure k
  let e : k ≃ₐ[k] H := AlgEquiv.ofBijective (Algebra.ofId k H)
    ⟨fun a b h => by
      have := congrArg (Coalgebra.counit (R := k)) h
      simpa [Algebra.ofId_apply] using this, fun h => ⟨_, hH h⟩⟩
  have : Algebra.Smooth k k := ⟨inferInstance, inferInstance⟩
  refine ⟨.of_equiv e, ⟨⟨?_, fun h hh b => ?_⟩, ?_⟩⟩
  · exact
      { isHopfIdeal := HopfPoint.isHopfIdeal_ker_counit _ _
        smooth := HopfPoint.smooth_quotient_ker_counit _ _
        connected := HopfPoint.connectedSpace_quotient_ker_counit _ _
        normal := fun R _ _ g h hh => by
          rw [(HopfPoint.forall_mem_ker_counit_iff h).1 hh, mul_one, mul_inv_cancel]
          exact (HopfPoint.forall_mem_ker_counit_iff 1).2 rfl }
  · refine ⟨1, ?_⟩
    rw [HopfPoint.eq_counitAlgHom_of_forall_mem_ker hh, pow_one]
    exact sub_eq_zero.2 (DFunLike.congr_fun HopfPoint.translate_counit b)
  rintro J - c hc
  suffices c = 0 from this ▸ J.zero_mem
  have key : ∀ x : K ⊗[k] H, x = (Coalgebra.counit (R := K) x) ⊗ₜ[k] (1 : H) := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [TensorProduct.counit_tmul, CommSemiring.counit_apply, TensorProduct.smul_tmul,
        ← Algebra.algebraMap_eq_smul_one, hH]
    | add p q hp hq => rw [map_add, TensorProduct.add_tmul, ← hp, ← hq]
  rw [key c, show Coalgebra.counit (R := K) c = 0 from hc, TensorProduct.zero_tmul]

include hH in
/-- The Lie algebra of a trivial group is zero. -/
theorem subsingleton_pointDerivation : Subsingleton (PointDerivation k H) :=
  ⟨fun x y => PointDerivation.ext fun a => by
    rw [← hH a, Algebra.algebraMap_eq_smul_one, map_smul, map_smul, PointDerivation.toForm_one,
      PointDerivation.toForm_one]⟩

include hH in
/-- A trivial group is commutative. -/
theorem isCocomm_of_counit : Coalgebra.IsCocomm k H where
  comm_comp_comul := LinearMap.ext fun h => by
    rw [LinearMap.comp_apply, ← hH h, Bialgebra.comul_algebraMap]
    simp [Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def]

include hH in
/-- A trivial group is connected. -/
theorem connectedSpace_of_counit : ConnectedSpace (PrimeSpectrum H) := by
  let e : k ≃+* H := RingEquiv.ofBijective (algebraMap k H)
    ⟨fun a b h => by
      have := congrArg (Coalgebra.counit (R := k)) h
      simpa using this, fun h => ⟨_, hH h⟩⟩
  have : IsDomain H := e.symm.toMulEquiv.isDomain k
  infer_instance

include hH in
/-- **All bundles of a trivial group are semistable.** -/
theorem isSemistable_of_counit [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H]
    {C : Over (Spec (CommRingCat.of k))}
    (a : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :
    a.IsSemistable := by
  intro K _ _ _ _ s _ P _
  have key : ∀ x : K ⊗[k] H, x = (Coalgebra.counit (R := K) x) ⊗ₜ[k] (1 : H) := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [TensorProduct.counit_tmul, CommSemiring.counit_apply, TensorProduct.smul_tmul,
        ← Algebra.algebraMap_eq_smul_one, hH]
    | add p q hp hq => rw [map_add, TensorProduct.add_tmul, ← hp, ← hq]
  have hK : ∀ x : K ⊗[k] H, algebraMap K (K ⊗[k] H) (Coalgebra.counit (R := K) x) = x :=
    fun x => (key x).symm
  have : Algebra.FiniteType K (K ⊗[k] H) := ⟨⟨∅, Algebra.eq_top_iff.2 fun x => by
    rw [← hK x]
    exact Subalgebra.algebraMap_mem _ _⟩⟩
  have := isCocomm_of_counit hK
  have := subsingleton_pointDerivation hK
  refine SchemeTorsor.HasSemistableAdjoint.isSemistable ?_
  exact P.hasSemistableAdjoint_of_isCocomm (isReductive_of_counit hK) _ zero_le_one
    (Module.Basis.empty (PointDerivation K (K ⊗[k] H)))

end Functions

section Moduli

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  (hH : ∀ h : H, algebraMap k H (Coalgebra.counit h) = h)

include hH in
/-- A group without functions other than constants is a point. -/
def isTerminalOfCounit : IsTerminal ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) :=
  have h : IsIso (CommRingCat.ofHom (algebraMap k H)) :=
    (ConcreteCategory.isIso_iff_bijective _).2 ⟨fun a b h => by
      have := congrArg (Coalgebra.counit (R := k)) h
      simpa using this, fun h => ⟨_, hH h⟩⟩
  have : IsIso ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom :=
    inferInstanceAs (IsIso (Spec.map (CommRingCat.ofHom (algebraMap k H))))
  IsTerminal.ofIso Over.mkIdTerminal (Over.isoMk (asIso
    ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom).symm (asIso _).inv_hom_id)

attribute [local instance] StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver

variable [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H] (C : Over (Spec (CommRingCat.of k)))

/-- The family of bundles over a point. -/
def pointFamily : (StatementNotions.semistableBundles C H).FullSubcategory :=
  ⟨⟨𝟙_ _, SchemeTorsor.trivial _ _⟩, isSemistable_of_counit hH _⟩

/-- It is universal. -/
def isTerminalPointFamily : IsTerminal (pointFamily hH C) :=
  IsTerminal.ofUniqueHom (fun a => ObjectProperty.homMk
    ((isTerminalOfTrivialGroup (isTerminalOfCounit hH) _).from a.obj))
    fun _ _ => ObjectProperty.hom_ext _
      ((isTerminalOfTrivialGroup (isTerminalOfCounit hH) _).hom_ext _ _)

include hH in
/-- Any two bundles over a field are S-equivalent. -/
theorem isSEquivalent_of_counit {K : Type u} [Field K]
    {b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k)}
    (x y : CostructuredArrow ((StatementNotions.semistableBundles C H).ι ⋙ Bun.toBase) (Over.mk b))
    [IsIso x.hom] [IsIso y.hom] : StatementNotions.IsSEquivalent x y := by
  have h {z z' : (StatementNotions.semistableBundles C H).FullSubcategory} (f : z ⟶ z') :
      ((StatementNotions.semistableBundles C H).ι ⋙ Bun.toBase).IsStronglyCartesian
        (((StatementNotions.semistableBundles C H).ι ⋙ Bun.toBase).map f) f :=
    StatementNotions.isStronglyCartesian_ι_comp f
  let t := isTerminalPointFamily hH C
  exact StatementNotions.isSEquivalent_of_eq (t.from x.left) (t.from y.left) (toUnit_unique _ _)

/-- **The moduli space of bundles of a trivial group is a point.** -/
theorem isModuliSpace_point : StatementNotions.IsModuliSpace (coconeOfDiagramTerminal
    (isTerminalPointFamily hH C) ((StatementNotions.semistableBundles C H).ι ⋙ Bun.toBase)) where
  nonempty_isColimit := ⟨colimitOfDiagramTerminal _ _⟩
  exists_lift _ _ _ b _ :=
    ⟨⟨⟨Over.mk b, SchemeTorsor.trivial _ _⟩, isSemistable_of_counit hH _⟩, Iso.refl _,
      toUnit_unique _ _⟩
  eq_iff _ _ _ _ x y _ _ := iff_of_true (toUnit_unique _ _) (isSEquivalent_of_counit hH C x y)

end Moduli

/-- All functions on `SL₁` are constant. -/
theorem algebraMap_counit_specialLinear {k : Type u} [Field k] (h : SpecialLinearFunctions k 1) :
    algebraMap k (SpecialLinearFunctions k 1) (Coalgebra.counit h) = h := by
  have key : (Algebra.ofId k (SpecialLinearFunctions k 1)).comp
      (Bialgebra.counitAlgHom k (SpecialLinearFunctions k 1)) = AlgHom.id k _ := by
    refine SpecialLinearFunctions.algHom_ext fun i j => ?_
    have h1 := SpecialLinearFunctions.det_generic k 1
    rw [Matrix.det_fin_one] at h1
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
    rw [show SpecialLinearFunctions.entry k 1 0 0 = 1 from h1, map_one, map_one]
  exact DFunLike.congr_fun key h

end ComplementaryLemmas
