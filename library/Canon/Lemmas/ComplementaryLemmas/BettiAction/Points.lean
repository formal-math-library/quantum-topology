import Canon.RepresentationTheory.GeometricLanglands.SpectralDecomposition

/-!
# Representations of a group functor and of the group of its points

A representation of a group functor `G` over `k` is a representation of the group `G(k)` on the same
module. This gives a monoidal functor, compatible with restriction. So an action of the
representations of the powers of `G(k)` gives one of the representations of the powers of `G`.

## Main definitions

* `ComplementaryLemmas.pointsFunctor`: the functor from the representations of `G` to those of `G(k)`. It
  is an equivalence if `G` is constant.
* `ComplementaryLemmas.DiagramAction.ofPoints`: the action of the representations of `G`.
-/

universe u v w

open CategoryTheory MonoidalCategory Limits Published2 TensorProduct GeometricLanglands

noncomputable section

namespace ComplementaryLemmas

section Paste

variable {R R' S S' T T' : Type*} [Category* R] [Category* R'] [Category* S] [Category* S']
  [Category* T] [Category* T'] [MonoidalCategory R] [MonoidalCategory R'] [MonoidalCategory S]
  [MonoidalCategory S'] [MonoidalCategory T] [MonoidalCategory T'] {r : R ⥤ R'} {s : S ⥤ S'}
  {t : T ⥤ T'} {P : R ⥤ S} {P' : R' ⥤ S'} {A : S ⥤ T} {A' : S' ⥤ T'} [r.Monoidal] [s.Monoidal]
  [t.Monoidal] [P.Monoidal] [P'.Monoidal] [A.Monoidal] [A'.Monoidal]

/-- The pasting of two squares of monoidal functors, filled by monoidal transformations, is filled
by a monoidal transformation. -/
theorem isMonoidal_paste (c : r ⋙ P' ⟶ P ⋙ s) (n : s ⋙ A' ⟶ A ⋙ t) [NatTrans.IsMonoidal c]
    [NatTrans.IsMonoidal n] (τ : r ⋙ P' ⋙ A' ⟶ (P ⋙ A) ⋙ t)
    (h : ∀ V, τ.app V = A'.map (c.app V) ≫ n.app (P.obj V)) : NatTrans.IsMonoidal τ := by
  have e : τ = (Functor.associator r P' A').inv ≫ Functor.whiskerRight c A' ≫
      (Functor.associator P s A').hom ≫ Functor.whiskerLeft P n ≫
        (Functor.associator P A t).inv := by
    ext V
    simp [h]
  rw [e]
  infer_instance

end Paste

variable {k : Type u} [CommRing k] {G H : CommAlgCat.{u} k ⥤ GrpCat.{u}}

/-- The group `G(k)` of the `k`-points of a group functor `G`. -/
abbrev PointGroup (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) : Type u := G.obj (CommAlgCat.of k k)

/-- The representation of `G(k)` on a representation `V` of `G`: a point `g` sends `v` to `w` if it
sends `1 ⊗ v` to `1 ⊗ w` in `k ⊗ V`. -/
def pointsRepresentation (V : GroupFunctor.Rep G) : Representation k (PointGroup G) V where
  toFun g := (TensorProduct.lid k V).toLinearMap ∘ₗ V.act (CommAlgCat.of k k) g ∘ₗ
    (TensorProduct.lid k V).symm.toLinearMap
  map_one' := by
    rw [map_one]
    exact LinearMap.ext fun v => (TensorProduct.lid k V).apply_symm_apply v
  map_mul' g h := by
    rw [map_mul]
    refine LinearMap.ext fun v => ?_
    exact congrArg (fun t => TensorProduct.lid k V (V.act (CommAlgCat.of k k) g t))
      ((TensorProduct.lid k V).symm_apply_apply _).symm

/-- A morphism of representations of `G` commutes with the actions of `G(k)`. -/
theorem pointsRepresentation_map {V W : GroupFunctor.Rep G} (f : V ⟶ W) (g : PointGroup G) (v : V) :
    GroupFunctor.Rep.Hom.toLinearMap f (pointsRepresentation V g v) =
      pointsRepresentation W g (GroupFunctor.Rep.Hom.toLinearMap f v) := by
  have h := LinearMap.congr_fun (f.2 (CommAlgCat.of k k) g) (1 ⊗ₜ v)
  have h' : ∀ t : k ⊗[k] V, GroupFunctor.Rep.Hom.toLinearMap f (TensorProduct.lid k V t) =
      TensorProduct.lid k W ((GroupFunctor.Rep.Hom.toLinearMap f).baseChange k t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul r v => simp
  exact (h' _).trans (congrArg (TensorProduct.lid k W) h.symm)

variable (G) in
/-- The functor from the representations of a group functor `G` over `k` to those of the group
`G(k)` of its `k`-points. -/
def pointsFunctor : GroupFunctor.Rep G ⥤ Rep.{u} k (PointGroup G) where
  obj V := Rep.of (pointsRepresentation V)
  map f := Rep.ofHom ⟨GroupFunctor.Rep.Hom.toLinearMap f, fun g => LinearMap.ext fun v =>
    pointsRepresentation_map f g v⟩

instance pointsFunctor_additive : (pointsFunctor G).Additive := ⟨rfl⟩

instance pointsFunctor_linear : (pointsFunctor G).Linear k := ⟨fun _ _ => rfl⟩

instance pointsFunctor_preservesColimits :
    PreservesColimitsOfSize.{u, u} (pointsFunctor G) :=
  have : PreservesColimitsOfSize.{u, u} (pointsFunctor G ⋙ forget₂ _ (ModuleCat.{u} k)) :=
    inferInstanceAs (PreservesColimitsOfSize.{u, u} (GroupFunctor.Rep.forget G))
  preservesColimits_of_reflects_of_preserves _ (forget₂ _ (ModuleCat.{u} k))

/-- The points act on a tensor product through both factors. -/
theorem pointsRepresentation_tensor (V W : GroupFunctor.Rep G) (g : PointGroup G) :
    pointsRepresentation (V ⊗ W) g =
      TensorProduct.map (pointsRepresentation V g) (pointsRepresentation W g) := by
  have h : ∀ (x : k ⊗[k] V) (y : k ⊗[k] W), TensorProduct.lid k (V ⊗[k] W)
      (GroupFunctor.baseMul x y) = TensorProduct.lid k V x ⊗ₜ TensorProduct.lid k W y := by
    intro x y
    obtain ⟨v, rfl⟩ := (TensorProduct.lid k V).symm.surjective x
    obtain ⟨w, rfl⟩ := (TensorProduct.lid k W).symm.surjective y
    rw [TensorProduct.lid_symm_apply, TensorProduct.lid_symm_apply, GroupFunctor.baseMul_tmul]
    simp
  refine TensorProduct.ext' fun v w => ?_
  have e : (1 : k) ⊗ₜ[k] (v ⊗ₜ[k] w) = GroupFunctor.baseMul (R := k) (1 ⊗ₜ v) (1 ⊗ₜ w) := by
    rw [GroupFunctor.baseMul_tmul, one_mul]
  exact (congrArg (fun t => TensorProduct.lid k (V ⊗[k] W)
    ((V ⊗ W).act (CommAlgCat.of k k) g t)) e).trans ((congrArg (TensorProduct.lid k (V ⊗[k] W))
      (GroupFunctor.Rep.tensorObj_act V W (CommAlgCat.of k k) g (1 ⊗ₜ v) (1 ⊗ₜ w))).trans
        (h _ _))

/-- The tensor product of the representations of the points. -/
def pointsTensor (V W : GroupFunctor.Rep G) :
    (pointsFunctor G).obj V ⊗ (pointsFunctor G).obj W ≅ (pointsFunctor G).obj (V ⊗ W) where
  hom := Rep.ofHom ⟨LinearMap.id, fun g => (pointsRepresentation_tensor V W g).symm⟩
  inv := Rep.ofHom ⟨LinearMap.id, fun g => pointsRepresentation_tensor V W g⟩

/-- The unit representation of the points. -/
def pointsUnit :
    𝟙_ (Rep.{u} k (PointGroup G)) ≅ (pointsFunctor G).obj (𝟙_ (GroupFunctor.Rep G)) where
  hom := Rep.ofHom ⟨LinearMap.id, fun g => LinearMap.ext fun v => (one_smul k v).symm⟩
  inv := Rep.ofHom ⟨LinearMap.id, fun g => LinearMap.ext fun v => one_smul k v⟩

instance pointsFunctorMonoidal : (pointsFunctor G).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := pointsUnit
      μIso := pointsTensor
      μIso_hom_natural_left f V := by
        ext : 2
        exact TensorProduct.ext' fun _ _ => rfl
      μIso_hom_natural_right V f := by
        ext : 2
        exact TensorProduct.ext' fun _ _ => rfl
      associativity U V W := by
        ext : 2
        exact TensorProduct.ext_threefold fun _ _ _ => rfl
      left_unitality V := by
        ext : 2
        exact TensorProduct.ext' fun _ _ => rfl
      right_unitality V := by
        ext : 2
        exact TensorProduct.ext' fun _ _ => rfl }

attribute [local instance] resFunctorMonoidal

/-- Taking points commutes with restriction along a homomorphism of group functors. -/
def pointsRestrict (α : H ⟶ G) : GroupFunctor.Rep.restrict α ⋙ pointsFunctor H ≅
    pointsFunctor G ⋙ Rep.resFunctor (α.app (CommAlgCat.of k k)).hom :=
  Iso.refl _

instance isMonoidal_pointsRestrict (α : H ⟶ G) : NatTrans.IsMonoidal (pointsRestrict α).hom where
  unit := by
    ext : 2
    rfl
  tensor V W := by
    ext : 2
    exact TensorProduct.ext' fun _ _ => rfl

section Constant

variable {Γ : Type u} [Group Γ]

/-- The constant group functor with value `Γ`. -/
abbrev constantGroup (k : Type u) [CommRing k] (Γ : Type u) [Group Γ] :
    CommAlgCat.{u} k ⥤ GrpCat.{u} :=
  (Functor.const _).obj (GrpCat.of Γ)

/-- A representation of a group `Γ` as a representation of the constant group functor. -/
def constantRep (V : Rep.{u} k Γ) : GroupFunctor.Rep (constantGroup k Γ) where
  carrier := V
  ρ := GroupFunctor.representationOfEnd (G := constantGroup k Γ)
    (fun R => (Module.End.baseChangeHom k R V).toMonoidHom.comp V.ρ) fun {R S} φ (g : Γ) v => by
      change (V.ρ g).baseChange S (1 ⊗ₜ v) =
        φ.hom.toLinearMap.rTensor V ((V.ρ g).baseChange R (1 ⊗ₜ v))
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, LinearMap.rTensor_tmul]
      exact congrArg (· ⊗ₜ V.ρ g v) (map_one φ.hom).symm

theorem pointsRepresentation_constantRep (V : Rep.{u} k Γ) (g : Γ) :
    pointsRepresentation (constantRep V) g = V.ρ g :=
  LinearMap.ext fun v => one_smul k (V.ρ g v)

/-- Over a constant group functor the action of the points on `R ⊗ V` comes from that on `V`. -/
theorem act_one_tmul_of_constant (V : GroupFunctor.Rep (constantGroup k Γ)) (R : CommAlgCat.{u} k)
    (g : Γ) (v : V) : V.act R g (1 ⊗ₜ v) = 1 ⊗ₜ pointsRepresentation V g v := by
  have h : V.act (CommAlgCat.of k k) g (1 ⊗ₜ v) = 1 ⊗ₜ pointsRepresentation V g v :=
    ((TensorProduct.lid k V).symm_apply_apply _).symm
  have h' := V.act_map (CommAlgCat.ofHom (Algebra.ofId k R)) g v
  rw [h] at h'
  exact h'.trans (congrArg (· ⊗ₜ pointsRepresentation V g v) (map_one (Algebra.ofId k R)))

/-- A linear map that commutes with the points is a morphism of representations of a constant group
functor. -/
theorem mem_homSubmodule_of_constant {V W : GroupFunctor.Rep (constantGroup k Γ)} (f : V →ₗ[k] W)
    (h : ∀ (g : Γ) (v : V), f (pointsRepresentation V g v) = pointsRepresentation W g (f v)) :
    f ∈ GroupFunctor.Rep.homSubmodule V W := fun R g => GroupFunctor.hom_ext_one_tmul fun v => by
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.baseChange_tmul]
  refine (act_one_tmul_of_constant W R g _).trans (Eq.trans ?_
    (congrArg (f.baseChange R) (act_one_tmul_of_constant V R g v)).symm)
  exact congrArg (1 ⊗ₜ ·) (h g v).symm

/-- **All representations of an abstract group `Γ` are algebraic for the constant group functor**:
taking points is an equivalence. -/
instance isEquivalence_pointsFunctor_constant : (pointsFunctor (constantGroup k Γ)).IsEquivalence
    where
  faithful := ⟨fun h => GroupFunctor.Rep.hom_ext
    (congrArg (fun f => Representation.IntertwiningMap.toLinearMap (Rep.Hom.hom f)) h)⟩
  full := ⟨fun f => ⟨⟨f.hom.toLinearMap, mem_homSubmodule_of_constant _ fun g v =>
    Rep.hom_comm_apply f g v⟩, rfl⟩⟩
  essSurj := ⟨fun V => ⟨constantRep V, ⟨
    { hom := Rep.ofHom ⟨LinearMap.id, fun g => pointsRepresentation_constantRep V g⟩
      inv := Rep.ofHom ⟨LinearMap.id, fun g => (pointsRepresentation_constantRep V g).symm⟩ }⟩⟩⟩

end Constant

variable (G) in
/-- The functor from the representations of `G ^ I` to those of `G(k) ^ I`. -/
def pointsPowers (I : LocallyDiscrete FintypeCat.{0}) :
    (algebraicRepPowers k G).obj I ⥤ (repPowers.{0} k (PointGroup G)).obj I :=
  pointsFunctor (LParameter.power G I.as)

instance pointsPowers_additive (I : LocallyDiscrete FintypeCat.{0}) :
    (pointsPowers G I).Additive :=
  inferInstanceAs (pointsFunctor (LParameter.power G I.as)).Additive

instance pointsPowers_linear (I : LocallyDiscrete FintypeCat.{0}) :
    (pointsPowers G I).Linear k :=
  inferInstanceAs ((pointsFunctor (LParameter.power G I.as)).Linear k)

instance pointsPowers_preservesColimits (I : LocallyDiscrete FintypeCat.{0}) :
    PreservesColimitsOfSize.{u, u} (pointsPowers G I) :=
  inferInstanceAs (PreservesColimitsOfSize.{u, u} (pointsFunctor (LParameter.power G I.as)))

instance pointsPowersMonoidal (I : LocallyDiscrete FintypeCat.{0}) :
    (pointsPowers G I).Monoidal :=
  inferInstanceAs (pointsFunctor (LParameter.power G I.as)).Monoidal

/-- Taking points commutes with the transition functors. -/
def pointsPowersNaturality {I J : LocallyDiscrete FintypeCat.{0}} (f : I ⟶ J) :
    ((algebraicRepPowers k G).map f).toFunctor ⋙ pointsPowers G J ≅
      pointsPowers G I ⋙ ((repPowers.{0} k (PointGroup G)).map f).toFunctor :=
  pointsRestrict (LParameter.reindex G f.as.hom)

instance isMonoidal_pointsPowersNaturality {I J : LocallyDiscrete FintypeCat.{0}} (f : I ⟶ J) :
    NatTrans.IsMonoidal (pointsPowersNaturality (G := G) f).hom :=
  isMonoidal_pointsRestrict (LParameter.reindex G f.as.hom)

section Action

variable {T : Pseudofunctor (LocallyDiscrete FintypeCat.{0}) Cat.{v, w}}
  [∀ I, Preadditive (T.obj I)] [∀ I, Linear k (T.obj I)] [IsLinearDiagram k T]
  [∀ I, MonoidalCategory (T.obj I)] [∀ I, MonoidalPreadditive (T.obj I)]
  [∀ I, MonoidalLinear k (T.obj I)]
  [∀ {I J : LocallyDiscrete FintypeCat.{0}} (f : I ⟶ J), (T.map f).toFunctor.Monoidal]

/-- **An action of the representations of `G(k)` gives one of the representations of `G`**: a
representation of `G ^ I` acts as the representation of `G(k) ^ I` on the same module. -/
def DiagramAction.ofPoints (A : DiagramAction k (repPowers.{0} k (PointGroup G)) T) :
    DiagramAction k (algebraicRepPowers k G) T where
  app I := pointsPowers G I ⋙ A.app I
  additive _ := inferInstance
  linear _ := inferInstance
  preservesColimits _ := inferInstance
  naturality f := Functor.isoWhiskerLeft (pointsPowers G _) (A.naturality f)
  naturality_id I V := A.naturality_id I ((pointsPowers G I).obj V)
  naturality_comp {I _ _} f g V := A.naturality_comp f g ((pointsPowers G I).obj V)
  monoidal I :=
    letI := A.monoidal I
    inferInstanceAs (pointsPowers G I ⋙ A.app I).Monoidal
  naturality_isMonoidal {I J} f := by
    let := A.monoidal I
    let := A.monoidal J
    have := A.naturality_isMonoidal f
    refine isMonoidal_paste (pointsPowersNaturality f).hom (A.naturality f).hom _ fun V => ?_
    exact ((congrArg (· ≫ _) ((A.app J).map_id _)).trans (Category.id_comp _)).symm

end Action

end ComplementaryLemmas
