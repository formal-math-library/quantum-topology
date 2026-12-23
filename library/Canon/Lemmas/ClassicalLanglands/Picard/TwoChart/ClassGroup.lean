import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.TensorIso

/-!
# The group of bundles up to isomorphism

The isomorphism classes of bundles on two charts over `R` form a commutative group under the
tensor product, functorial in `R` by pullback.

## Main results

* `TwoChartCurve.BundleClass` with its `CommGroup` instance.
* `TwoChartCurve.BundleClass.baseChange`, `BundleClass.baseChange_baseChange`.
-/

universe u

namespace ClassicalLanglands.Picard.TwoChartCurve

variable {k : Type u} [Field k] (C : TwoChartCurve k) (R : Type u) [CommRing R] [Algebra k R]

/-- Bundles are identified when they are isomorphic. -/
instance bundleSetoid : Setoid (C.Bundle R) where
  r L L' := Nonempty (Bundle.Iso L L')
  iseqv := ⟨fun L ↦ ⟨.refl L⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e⟩ ⟨g⟩ ↦ ⟨e.trans g⟩⟩

/-- The isomorphism classes of bundles on two charts over `R`. -/
def BundleClass : Type (u + 1) :=
  Quotient (bundleSetoid C R)

namespace BundleClass

variable {C R}

/-- The class of a bundle. -/
def mk (L : C.Bundle R) : C.BundleClass R :=
  Quotient.mk _ L

theorem mk_surjective : Function.Surjective (mk : C.Bundle R → C.BundleClass R) :=
  Quotient.exists_rep

theorem mk_eq_mk_iff {L L' : C.Bundle R} : mk L = mk L' ↔ Nonempty (Bundle.Iso L L') :=
  ⟨Quotient.exact (s := bundleSetoid C R), fun h ↦ Quotient.sound (s := bundleSetoid C R) h⟩

noncomputable instance : One (C.BundleClass R) :=
  ⟨mk (Bundle.trivial C R)⟩

noncomputable instance : Mul (C.BundleClass R) :=
  ⟨Quotient.map₂ Bundle.tensor fun _ _ ⟨e⟩ _ _ ⟨g⟩ ↦ ⟨e.tensor g⟩⟩

noncomputable instance : Inv (C.BundleClass R) :=
  ⟨Quotient.map Bundle.dual fun _ _ ⟨e⟩ ↦ ⟨e.dual.symm⟩⟩

noncomputable instance : CommGroup (C.BundleClass R) where
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun L N P ↦
    mk_eq_mk_iff.2 ⟨L.tensorAssoc N P⟩
  one_mul a := Quotient.inductionOn a fun L ↦
    mk_eq_mk_iff.2 ⟨((Bundle.trivial C R).tensorComm L).trans L.tensorTrivial⟩
  mul_one a := Quotient.inductionOn a fun L ↦ mk_eq_mk_iff.2 ⟨L.tensorTrivial⟩
  inv_mul_cancel a := Quotient.inductionOn a fun L ↦ mk_eq_mk_iff.2 ⟨(L.dual.tensorComm L).trans L.tensorDual⟩
  mul_comm a b := Quotient.inductionOn₂ a b fun L N ↦ mk_eq_mk_iff.2 ⟨L.tensorComm N⟩

theorem mk_trivial : mk (Bundle.trivial C R) = 1 :=
  rfl

theorem mk_tensor (L N : C.Bundle R) : mk (L.tensor N) = mk L * mk N :=
  rfl

theorem mk_dual (L : C.Bundle R) : mk L.dual = (mk L)⁻¹ :=
  rfl

variable (R' : Type u) [CommRing R'] [Algebra k R'] [Algebra R R'] [IsScalarTower k R R']

/-- Pullback of classes along `R → R'`. -/
noncomputable def baseChange : C.BundleClass R →* C.BundleClass R' where
  toFun := Quotient.map (fun L ↦ L.baseChange R') fun _ _ ⟨e⟩ ↦ ⟨e.baseChange R'⟩
  map_one' := mk_eq_mk_iff.2 ⟨Bundle.trivialBaseChange C R R'⟩
  map_mul' a b := Quotient.inductionOn₂ a b fun L N ↦
    mk_eq_mk_iff.2 ⟨L.baseChangeTensor N R'⟩

theorem baseChange_mk (L : C.Bundle R) : baseChange R' (mk L) = mk (L.baseChange R') :=
  rfl

/-- Pullback of classes along a composite. -/
theorem baseChange_baseChange (R'' : Type u) [CommRing R''] [Algebra k R''] [Algebra R R'']
    [IsScalarTower k R R''] [Algebra R' R''] [IsScalarTower k R' R''] [IsScalarTower R R' R'']
    (a : C.BundleClass R) : baseChange R'' (baseChange R' a) = baseChange R'' a := by
  obtain ⟨L, rfl⟩ := mk_surjective a
  rw [baseChange_mk, baseChange_mk, baseChange_mk, mk_eq_mk_iff]
  exact ⟨L.baseChangeBaseChange R' R''⟩

end BundleClass

end ClassicalLanglands.Picard.TwoChartCurve
