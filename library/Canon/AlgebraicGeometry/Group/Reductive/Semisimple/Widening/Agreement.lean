import Canon.AlgebraicGeometry.Group.Reductive.Semisimple
import Canon.Lemmas.AlgebraicGroup.DerivedSeries


universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FunctorOfPoints

noncomputable section

namespace AlgebraicGroup

namespace SemisimpleAgreement

open AffineGroupScheme

variable (k : Type u) [Field k]

def unitGroup : CommAlgCat.{u} k ⥤ GrpCat.{u} :=
  (Functor.const _).obj (GrpCat.of PUnit.{u + 1})

def unitGroupCorep :
    (unitGroup k ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of k k) where
  homEquiv {Y} :=
    { toFun := fun _ => (PUnit.unit : PUnit.{u + 1})
      invFun := fun _ => CommAlgCat.ofHom (Algebra.ofId k Y)
      left_inv := fun _ => CommAlgCat.hom_ext (Subsingleton.elim _ _)
      right_inv := fun _ => rfl }
  homEquiv_comp _ _ := rfl

instance : (unitGroup k ⋙ forget GrpCat).IsCorepresentable :=
  (unitGroupCorep k).isCorepresentable

def unitGroupHom (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) : unitGroup k ⟶ G where
  app _ := GrpCat.ofHom 1
  naturality _ _ _ := by ext; simp [unitGroup]

theorem surjective_hom_ringOfFunctions_unitGroup {A : CommAlgCat.{u} k}
    (f : A ⟶ ringOfFunctions (unitGroup k ⋙ forget GrpCat)) : Function.Surjective f.hom := by
  intro b
  let e := (unitGroupCorep k).isoCoreprX
  refine ⟨algebraMap k A (e.inv.hom b), ?_⟩
  rw [AlgHom.commutes]
  conv_rhs => rw [← CommAlgCat.hom_inv_apply e b]
  exact (e.hom.hom.commutes _).symm

theorem isClosedEmbedding_unitGroupHom (G : CommAlgCat.{u} k ⥤ GrpCat.{u})
    [(G ⋙ forget GrpCat).IsCorepresentable] : IsClosedEmbedding (unitGroupHom k G) :=
  surjective_hom_ringOfFunctions_unitGroup k _

theorem isClosedEmbedding_id_unitGroup : IsClosedEmbedding (𝟙 (unitGroup k)) :=
  surjective_hom_ringOfFunctions_unitGroup k _

theorem isSmooth_unitGroup : IsSmooth (unitGroup k) := by
  refine ⟨Algebra.FiniteType.equiv (inferInstanceAs (Algebra.FiniteType k k))
    (CommAlgCat.algEquivOfIso (unitGroupCorep k).isoCoreprX), ?_⟩
  have : Algebra.IsGeometricallyReduced k k := by
    rw [Algebra.isGeometricallyReduced_field_iff]
    exact isReduced_of_injective (Algebra.TensorProduct.rid k k (AlgebraicClosure k))
      (Algebra.TensorProduct.rid k k (AlgebraicClosure k)).injective
  let e := CommAlgCat.algEquivOfIso (unitGroupCorep k).isoCoreprX
  exact Algebra.IsGeometricallyReduced.of_injective e.symm.toAlgHom e.symm.injective

theorem isConnected_unitGroup : IsConnected (unitGroup k) := by
  let e := PrimeSpectrum.homeomorphOfRingEquiv
    (CommAlgCat.algEquivOfIso (unitGroupCorep k).isoCoreprX).toRingEquiv
  have : ConnectedSpace (PrimeSpectrum k) := by
    rw [connectedSpace_iff_clopen]
    refine ⟨inferInstance, fun s _ => ?_⟩
    rcases s.eq_empty_or_nonempty with hs | ⟨x, hx⟩
    · exact Or.inl hs
    · exact Or.inr (Set.eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx)
  exact e.connectedSpace_iff.mp this

theorem isSolvable_unitGroup : IsSolvable (unitGroup k) :=
  isSolvable_of_comm (isSmooth_unitGroup k) fun _ _ _ => Subsingleton.elim (α := PUnit) _ _

def unitSubgroup (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) [(G ⋙ forget GrpCat).IsCorepresentable] :
    SmoothConnectedNormalSubgroup G where
  group := unitGroup k
  ι := unitGroupHom k G
  isClosedEmbedding := isClosedEmbedding_unitGroupHom k G
  isSmooth := isSmooth_unitGroup k
  isConnected := isConnected_unitGroup k
  normal R := by
    have : ((unitGroupHom k G).app R).hom.range = ⊥ := MonoidHom.range_one
    rw [this]
    infer_instance

theorem range_unitSubgroup (G : CommAlgCat.{u} k ⥤ GrpCat.{u})
    [(G ⋙ forget GrpCat).IsCorepresentable] (R : CommAlgCat.{u} k) :
    ((unitSubgroup k G).ι.app R).hom.range = ⊥ :=
  MonoidHom.range_one

theorem isSolvable_unitSubgroup (G : CommAlgCat.{u} k ⥤ GrpCat.{u})
    [(G ⋙ forget GrpCat).IsCorepresentable] : IsSolvable (unitSubgroup k G).group :=
  isSolvable_unitGroup k

end SemisimpleAgreement

open AffineGroupScheme SemisimpleAgreement

variable {K : Type u} [Field K]

def IsSemisimpleByRadical (G : CommAlgCat.{u} K ⥤ GrpCat.{u})
    [(G ⋙ forget GrpCat).IsCorepresentable] : Prop :=
  IsSmooth G ∧
    ∃ N : SmoothConnectedNormalSubgroup (restrictBase (AlgebraicClosure K) G),
      N.IsSolvableRadical ∧ ∀ R, (N.ι.app R).hom.range = ⊥

theorem isSolvableRadical_range_eq_bot_iff
    {G : CommAlgCat.{u} K ⥤ GrpCat.{u}} [(G ⋙ forget GrpCat).IsCorepresentable]
    {N : SmoothConnectedNormalSubgroup (restrictBase (AlgebraicClosure K) G)}
    (hN : N.IsSolvableRadical) :
    (∀ R, (N.ι.app R).hom.range = ⊥) ↔
      ∀ M : SmoothConnectedNormalSubgroup (restrictBase (AlgebraicClosure K) G),
        IsSolvable M.group → ∀ R, (M.ι.app R).hom.range = ⊥ :=
  ⟨fun h M hM R => le_bot_iff.mp ((h R) ▸ hN.2 M hM R), fun h => h N hN.1⟩

theorem exists_isSolvableRadical_range_eq_bot_iff (G : CommAlgCat.{u} K ⥤ GrpCat.{u})
    [(G ⋙ forget GrpCat).IsCorepresentable] :
    (∃ N : SmoothConnectedNormalSubgroup (restrictBase (AlgebraicClosure K) G),
      N.IsSolvableRadical ∧ ∀ R, (N.ι.app R).hom.range = ⊥) ↔
      ∀ M : SmoothConnectedNormalSubgroup (restrictBase (AlgebraicClosure K) G),
        IsSolvable M.group → ∀ R, (M.ι.app R).hom.range = ⊥ := by
  refine ⟨fun ⟨N, hN, h⟩ => (isSolvableRadical_range_eq_bot_iff hN).mp h, fun h => ?_⟩
  refine ⟨unitSubgroup _ _, ⟨isSolvable_unitSubgroup _ _, fun M hM R => ?_⟩,
    range_unitSubgroup _ _⟩
  rw [h M hM R]
  exact bot_le

theorem isSemisimple_iff_exists_isSolvableRadical (G : CommAlgCat.{u} K ⥤ GrpCat.{u})
    [(G ⋙ forget GrpCat).IsCorepresentable] :
    IsSemisimple G ↔
      IsSmooth G ∧
        ∃ N : SmoothConnectedNormalSubgroup (restrictBase (AlgebraicClosure K) G),
          N.IsSolvableRadical ∧ ∀ R, (N.ι.app R).hom.range = ⊥ :=
  and_congr_right fun _ => (exists_isSolvableRadical_range_eq_bot_iff G).symm

theorem isSemisimple_iff_isSemisimpleByRadical (G : CommAlgCat.{u} K ⥤ GrpCat.{u})
    [(G ⋙ forget GrpCat).IsCorepresentable] : IsSemisimple G ↔ IsSemisimpleByRadical G :=
  isSemisimple_iff_exists_isSolvableRadical G

end AlgebraicGroup
