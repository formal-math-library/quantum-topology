import Canon.AlgebraicGeometry.Group.Unipotent
import Canon.Lemmas.AlgebraicGroup.DerivedSeries
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.AdjoinRoot


open CategoryTheory AlgebraicGeometry.FunctorOfPoints Polynomial

namespace AlgebraicGeometry.RadicalWidening

open AffineGroupScheme

theorem add_sq_of_zmod_two {R : Type*} [CommRing R] [Algebra (ZMod 2) R] (a b : R) :
    (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  have h2 : (2 : R) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 2) R) 2]
    exact (congrArg _ (show (2 : ZMod 2) = 0 from rfl)).trans (map_zero _)
  rw [add_sq, h2, zero_mul, zero_mul, add_zero]

def sqZeroSubgroup (R : Type*) [CommRing R] [Algebra (ZMod 2) R] : AddSubgroup R where
  carrier := {r | r ^ 2 = 0}
  add_mem' {a b} (ha : a ^ 2 = 0) (hb : b ^ 2 = 0) :=
    show (a + b) ^ 2 = 0 by rw [add_sq_of_zmod_two, ha, hb, add_zero]
  zero_mem' := show (0 : R) ^ 2 = 0 by rw [sq, zero_mul]
  neg_mem' {a} (ha : a ^ 2 = 0) := show (-a) ^ 2 = 0 by rw [neg_sq, ha]

def alphaTwo : CommAlgCat.{0} (ZMod 2) ⥤ GrpCat.{0} where
  obj R := GrpCat.of (Multiplicative (sqZeroSubgroup R))
  map {R S} φ := GrpCat.ofHom
    { toFun := fun x => Multiplicative.ofAdd ⟨φ.hom (Multiplicative.toAdd x).1,
        show (φ.hom (Multiplicative.toAdd x).1) ^ 2 = 0 by
          rw [← map_pow]
          exact (congrArg φ.hom (show ((Multiplicative.toAdd x).1) ^ 2 = 0 from
            (Multiplicative.toAdd x).2)).trans (map_zero _)⟩
      map_one' := Multiplicative.toAdd.injective (Subtype.ext (map_zero φ.hom))
      map_mul' := fun x y => Multiplicative.toAdd.injective (Subtype.ext (map_add φ.hom _ _)) }
  map_id _ := rfl
  map_comp _ _ := rfl

theorem root_sq : (AdjoinRoot.root (X ^ 2 : (ZMod 2)[X])) ^ 2 = 0 := by
  rw [← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]

theorem root_ne_zero : AdjoinRoot.root (X ^ 2 : (ZMod 2)[X]) ≠ 0 := by
  rw [← AdjoinRoot.mk_X, Ne, AdjoinRoot.mk_eq_zero]
  intro h
  have := natDegree_le_of_dvd h X_ne_zero
  rw [natDegree_X_pow, natDegree_X] at this
  omega

noncomputable def alphaTwoCorep : (alphaTwo ⋙ forget GrpCat).CorepresentableBy
    (CommAlgCat.of (ZMod 2) (AdjoinRoot (X ^ 2 : (ZMod 2)[X]))) where
  homEquiv {Y} :=
    { toFun := fun f => (Multiplicative.ofAdd ⟨f.hom (AdjoinRoot.root _), show _ ^ 2 = 0 by
          rw [← map_pow, root_sq, map_zero]⟩ : Multiplicative (sqZeroSubgroup Y))
      invFun := fun y => CommAlgCat.ofHom (AdjoinRoot.liftAlgHom _ (Algebra.ofId (ZMod 2) Y)
        (Multiplicative.toAdd y).1 (by
          rw [eval₂_X_pow]
          exact (Multiplicative.toAdd y).2))
      left_inv := fun f => CommAlgCat.hom_ext (AdjoinRoot.algHom_ext (by
        simp only [CommAlgCat.hom_ofHom, AdjoinRoot.liftAlgHom_root]
        rfl))
      right_inv := fun y => Multiplicative.toAdd.injective (Subtype.ext (by
        simp only [CommAlgCat.hom_ofHom, AdjoinRoot.liftAlgHom_root]
        rfl)) }
  homEquiv_comp _ _ := rfl

instance : (alphaTwo ⋙ forget GrpCat).IsCorepresentable :=
  alphaTwoCorep.isCorepresentable

theorem not_isSmooth_alphaTwo : ¬ AffineGroupScheme.IsSmooth alphaTwo := by
  intro h
  have := h.2
  have hred : _root_.IsReduced (ringOfFunctions (C := CommAlgCat.{0} (ZMod 2))
      (alphaTwo ⋙ forget GrpCat)) :=
    Algebra.isReduced_of_isGeometricallyReduced (ZMod 2)
  let e := CommAlgCat.algEquivOfIso alphaTwoCorep.isoCoreprX
  have hred' : _root_.IsReduced (CommAlgCat.of (ZMod 2) (AdjoinRoot (X ^ 2 : (ZMod 2)[X]))) :=
    isReduced_of_injective e e.injective
  exact root_ne_zero (hred'.eq_zero _ ⟨2, root_sq⟩)

def trivialGroup : CommAlgCat.{0} (ZMod 2) ⥤ GrpCat.{0} :=
  (Functor.const _).obj (GrpCat.of PUnit.{1})

def trivialGroupCorep :
    (trivialGroup ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of (ZMod 2) (ZMod 2)) where
  homEquiv {Y} :=
    { toFun := fun _ => (PUnit.unit : PUnit.{1})
      invFun := fun _ => CommAlgCat.ofHom (Algebra.ofId (ZMod 2) Y)
      left_inv := fun _ => CommAlgCat.hom_ext (Subsingleton.elim _ _)
      right_inv := fun _ => rfl }
  homEquiv_comp _ _ := rfl

instance : (trivialGroup ⋙ forget GrpCat).IsCorepresentable :=
  trivialGroupCorep.isCorepresentable

def unitHom (G : CommAlgCat.{0} (ZMod 2) ⥤ GrpCat.{0}) : trivialGroup ⟶ G where
  app R := GrpCat.ofHom 1
  naturality _ _ _ := by ext; simp [trivialGroup]

theorem surjective_hom_ringOfFunctions_trivialGroup {A : CommAlgCat.{0} (ZMod 2)}
    (f : A ⟶ ringOfFunctions (trivialGroup ⋙ forget GrpCat)) : Function.Surjective f.hom := by
  intro b
  let e := trivialGroupCorep.isoCoreprX
  refine ⟨algebraMap (ZMod 2) A (e.inv.hom b), ?_⟩
  rw [AlgHom.commutes]
  conv_rhs => rw [← CommAlgCat.hom_inv_apply e b]
  exact (e.hom.hom.commutes _).symm

theorem isSmooth_trivialGroup : AffineGroupScheme.IsSmooth trivialGroup := by
  refine ⟨Algebra.FiniteType.equiv (inferInstanceAs (Algebra.FiniteType (ZMod 2) (ZMod 2)))
    (CommAlgCat.algEquivOfIso trivialGroupCorep.isoCoreprX), ?_⟩
  have : Algebra.IsGeometricallyReduced (ZMod 2) (ZMod 2) := by
    rw [Algebra.isGeometricallyReduced_field_iff]
    exact isReduced_of_injective
      (Algebra.TensorProduct.rid (ZMod 2) (ZMod 2) (AlgebraicClosure (ZMod 2)))
      (Algebra.TensorProduct.rid (ZMod 2) (ZMod 2) (AlgebraicClosure (ZMod 2))).injective
  let e := CommAlgCat.algEquivOfIso trivialGroupCorep.isoCoreprX
  exact Algebra.IsGeometricallyReduced.of_injective e.symm.toAlgHom e.symm.injective

theorem isConnected_trivialGroup : AffineGroupScheme.IsConnected trivialGroup := by
  let e := PrimeSpectrum.homeomorphOfRingEquiv
    (CommAlgCat.algEquivOfIso trivialGroupCorep.isoCoreprX).toRingEquiv
  have : ConnectedSpace (PrimeSpectrum (ZMod 2)) := by
    rw [connectedSpace_iff_clopen]
    refine ⟨inferInstance, fun s _ => ?_⟩
    rcases s.eq_empty_or_nonempty with hs | ⟨x, hx⟩
    · exact Or.inl hs
    · exact Or.inr (Set.eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx)
  exact e.connectedSpace_iff.mp this

theorem isDerivedSubgroup_id_trivialGroup : IsDerivedSubgroup (𝟙 trivialGroup) := by
  refine ⟨surjective_hom_ringOfFunctions_trivialGroup _, isSmooth_trivialGroup, ?_⟩
  have : Subsingleton (trivialGroup.obj (CommAlgCat.of (ZMod 2) (AlgebraicClosure (ZMod 2)))) :=
    inferInstanceAs (Subsingleton PUnit)
  exact (Subgroup.eq_bot_of_subsingleton _).trans (Subgroup.eq_bot_of_subsingleton _).symm

theorem isSolvable_trivialGroup : AffineGroupScheme.IsSolvable trivialGroup :=
  AffineGroupScheme.isSolvable_of_comm isSmooth_trivialGroup
    fun _ _ _ => Subsingleton.elim (α := PUnit) _ _

def trivialSubgroup : SmoothConnectedNormalSubgroup alphaTwo where
  group := trivialGroup
  ι := unitHom alphaTwo
  isClosedEmbedding := surjective_hom_ringOfFunctions_trivialGroup _
  isSmooth := isSmooth_trivialGroup
  isConnected := isConnected_trivialGroup
  normal R := by
    change ((1 : trivialGroup.obj R →* alphaTwo.obj R).range).Normal
    rw [MonoidHom.range_one]
    infer_instance

theorem range_le_trivialSubgroup (N' : SmoothConnectedNormalSubgroup alphaTwo)
    (R : CommAlgCat.{0} (ZMod 2)) :
    (N'.ι.app R).hom.range ≤ (trivialSubgroup.ι.app R).hom.range := by
  rintro _ ⟨h, rfl⟩
  have := N'.isSmooth.2
  have hred : _root_.IsReduced (ringOfFunctions (C := CommAlgCat.{0} (ZMod 2))
      (N'.group ⋙ forget GrpCat)) :=
    Algebra.isReduced_of_isGeometricallyReduced (ZMod 2)
  let A := (N'.group ⋙ forget GrpCat).coreprX
  let φ : A ⟶ R := (N'.group ⋙ forget GrpCat).corepresentableBy.homEquiv.symm h
  let u : N'.group.obj A := (N'.group ⋙ forget GrpCat).corepresentableBy.homEquiv (𝟙 A)
  have hu : h = (N'.group.map φ).hom u := by
    have := (N'.group ⋙ forget GrpCat).corepresentableBy.homEquiv_comp φ (𝟙 A)
    rw [Category.id_comp, Equiv.apply_symm_apply] at this
    exact this
  have hnat := congrArg (fun f => GrpCat.Hom.hom f u) (N'.ι.naturality φ)
  simp only [GrpCat.hom_comp, MonoidHom.comp_apply] at hnat
  have h1 : (N'.ι.app A).hom u = 1 := by
    apply Multiplicative.toAdd.injective
    refine SetLike.coe_eq_coe.mp ?_
    exact hred.eq_zero _ ⟨2, (Multiplicative.toAdd ((N'.ι.app A).hom u)).2⟩
  refine ⟨1, ?_⟩
  rw [hu, hnat, h1, map_one, map_one]

theorem trivialSubgroup_isSolvableRadical : trivialSubgroup.IsSolvableRadical :=
  ⟨isSolvable_trivialGroup, fun N' _ R => range_le_trivialSubgroup N' R⟩

theorem isSolvableRadical_widening :
    trivialSubgroup.IsSolvableRadical ∧ ¬ AffineGroupScheme.IsSmooth alphaTwo :=
  ⟨trivialSubgroup_isSolvableRadical, not_isSmooth_alphaTwo⟩

end AlgebraicGeometry.RadicalWidening
