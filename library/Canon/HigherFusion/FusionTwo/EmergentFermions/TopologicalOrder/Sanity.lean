import Canon.HigherFusion.FusionTwo.EmergentFermions.TopologicalOrder
import Canon.HigherFusion.FusionTwo.EmergentFermions.PointParticles.Sanity
import Canon.Lemmas.Bicategory.HomomorphismUnitTwist
import Canon.Lemmas.Bicategory.LocallyDiscreteMonoidal
import Canon.Lemmas.Bicategory.Presemisimple.ThinZero
import Canon.Lemmas.TopologicalTheories.Fusion.TwistedGaugeTheory
import Canon.Lemmas.HigherFusion.FusionTwo.BraidedEquivalenceRefl
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVectCentre
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.Fusion
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.PointParticles
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVectSelfCentreHom
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Obstruction.Invertible
import Canon.Lemmas.FurtherNotions.FusionTwo.DegenerateGraded
import Canon.Lemmas.FurtherNotions.FusionTwo.GaugeTheory
import Canon.Lemmas.FurtherProofs.EmergentFermions.Orders.PointParticles
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.CategoryTheory.Monoidal.Discrete
import Canon.HigherFusion.FusionTwo.Nondegenerate
import Canon.Lemmas.Supplements.FusionTwo.CentreUnitGraded
import Canon.Lemmas.Supplements.FusionTwo.LineEquivalence
import Canon.Lemmas.Supplements.FusionTwo.Nondegenerate
import Canon.Lemmas.HigherFusion.CentreNondegenerate.Nondegenerate

/-!
# Tests for topological orders

The trivial order is `2Vect`. For every finite supergroup there is a gauge theory, a topological
order with its representations as point particles, and every fusion 2-category is the boundary of an
order. So a braided monoidal 2-category has a gapped boundary exactly when it is equivalent to a
topological order with one, and an order with only bosons has one.
Graded 2-vector spaces with the trivial braiding form a braided fusion 2-category that is no
topological order, as it is degenerate, and so it has no gapped boundary. No topological order is
zero. The operators of an order compose linearly, and those at a point are the scalars.
In a braided fusion 2-category the tensor product is commutative up to equivalence. So the 2-vector
spaces graded by a noncommutative finite group underlie none, and those graded by an infinite
commutative group are none, having infinitely many simple objects.
-/

namespace HigherFusion.TopologicalOrderSanity

open CategoryTheory Bicategory Limits

variable {Z : Type 1} [Bicategory.{0, 1} Z] [∀ a b : Z, Preadditive (a ⟶ b)]
  [∀ a b : Z, Linear ℂ (a ⟶ b)] {MZ : MonoidalBicategory Z}
  {Bz : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}
  {C : Type 1} [Bicategory.{0, 1} C] [∀ a b : C, Preadditive (a ⟶ b)]
  [∀ a b : C, Linear ℂ (a ⟶ b)] {MC : MonoidalBicategory C}

/-! ### Braided fusion 2-categories -/

/-- A braided fusion 2-category over `ℂ`: a braided monoidal 2-category whose underlying monoidal
2-category is a fusion 2-category. -/
structure BraidedFusionTwoCategory where
  /-- The objects. -/
  carrier : Type 1
  /-- The 2-category. -/
  [bicategory : Bicategory.{0, 1} carrier]
  /-- The 2-morphisms add up. -/
  [preadditive : ∀ a b : carrier, Preadditive (a ⟶ b)]
  /-- The 2-morphisms form complex vector spaces. -/
  [linear : ∀ a b : carrier, Linear ℂ (a ⟶ b)]
  /-- The tensor product. -/
  monoidal : MonoidalBicategory carrier
  /-- The braiding. -/
  braiding : BraidedMonoidalBicategory monoidal.toTensorAssociator monoidal.pentagonator
    monoidal.associahedron monoidal.tensorUnit monoidal.twoUnitors
  /-- The monoidal 2-category is fusion. -/
  isFusionTwoCategory : IsFusionTwoCategory ℂ monoidal

namespace BraidedFusionTwoCategory

instance (A : BraidedFusionTwoCategory) : Bicategory.{0, 1} A.carrier := A.bicategory

instance (A : BraidedFusionTwoCategory) (a b : A.carrier) : Preadditive (a ⟶ b) :=
  A.preadditive a b

instance (A : BraidedFusionTwoCategory) (a b : A.carrier) : Linear ℂ (a ⟶ b) := A.linear a b

end BraidedFusionTwoCategory

/-- A braided monoidal 2-category has a gapped boundary when it is the Drinfeld centre of a fusion
2-category. -/
def HasGappedBoundary.{w, v, u} {B : Type u} [Bicategory.{w, v} B]
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear ℂ (a ⟶ b)] {MB : MonoidalBicategory B}
    (Br : BraidedMonoidalBicategory MB.toTensorAssociator MB.pentagonator MB.associahedron
      MB.tensorUnit MB.twoUnitors) : Prop :=
  ∃ (C : Type 1) (_ : Bicategory.{0, 1} C) (_ : ∀ a b : C, Preadditive (a ⟶ b))
    (_ : ∀ a b : C, Linear ℂ (a ⟶ b)) (MC : MonoidalBicategory C),
    IsFusionTwoCategory ℂ MC ∧ IsLinearDrinfeldCentre Br ℂ MC

/-- The topological order of a braided fusion 2-category with trivial centre and a gapped
boundary. -/
noncomputable abbrev orderOfBoundary (hZ : IsFusionTwoCategory ℂ MZ) (hn : IsNondegenerate ℂ Bz)
    (hb : HasGappedBoundary Bz) : TopologicalOrder := by
  -- the boundary is a field only when orders are required to have one
  first
  | exact
      { carrier := Z
        monoidal := MZ
        braiding := Bz
        isFusionTwoCategory := hZ
        isNondegenerate := hn
        exists_isLinearDrinfeldCentre := hb }
  | exact
      { carrier := Z
        monoidal := MZ
        braiding := Bz
        isFusionTwoCategory := hZ
        isNondegenerate := hn }

/-- Graded 2-vector spaces with the trivial braiding form a braided fusion 2-category. -/
noncomputable def gradedTwoVect (G : Type) [CommGroup G] [Finite G] : BraidedFusionTwoCategory where
  carrier := GradedTwoVect ℂ G
  monoidal := GradedTwoVect.untwisted ℂ G
  braiding := GradedTwoVect.braided ℂ G
  isFusionTwoCategory := GradedTwoVect.isFusionTwoCategory _
    (GradedTwoVect.isNormalizedCocycle_one ℂ G)

/-- The spaces of 2-morphisms of a braided fusion 2-category are finite-dimensional. -/
theorem finite_hom (A : BraidedFusionTwoCategory) {a b : A.carrier} (f g : a ⟶ b) :
    Module.Finite ℂ (f ⟶ g) :=
  (A.isFusionTwoCategory.isLinear.homFinite a b).finiteDimensional_hom f g

/-- **Deligne's theorem**: the endomorphisms of the unit of a braided fusion 2-category are the
representations of a finite supergroup. -/
theorem exists_supergroup (A : BraidedFusionTwoCategory) :
    ∃ S : FiniteSupergroup.{0}, HasPointParticles ℂ A.monoidal S :=
  have := A.isFusionTwoCategory.isLinear.toLocallyLinear
  FurtherProofs.EmergentFermions.exists_hasPointParticles_of_isFusion A.braiding
    (isFusion_endUnit A.isFusionTwoCategory)

/-- Equivalent graded 2-vector spaces have the same degrees. -/
theorem range_deg_subset {G : Type} {X Y : GradedTwoVect ℂ G} {f : X ⟶ Y} {g : Y ⟶ X}
    (η : 𝟙 X ≅ f ≫ g) : Set.range X.deg ⊆ Set.range Y.deg := by
  rintro _ ⟨x, rfl⟩
  by_contra h
  have h1 : (𝟙 (𝟙 X) : 𝟙 X ⟶ 𝟙 X).mat x x = 0 := by
    rw [← η.hom_inv_id, GradedTwoVect.comp_mat]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [η.hom.mat_eq_zero x p fun hp => h ⟨f.tgt p.fst, (f.deg_tgt p.fst).trans
      (congrArg X.deg hp.1.symm)⟩, zero_mul]
  rw [GradedTwoVect.id_mat, if_pos rfl] at h1
  exact one_ne_zero h1

/-- An equivalence of graded 2-vector spaces keeps the set of degrees. -/
theorem range_deg_eq {G : Type} {X Y : GradedTwoVect ℂ G} {f : X ⟶ Y}
    (h : Bicategory.IsEquivalence f) : Set.range X.deg = Set.range Y.deg :=
  let ⟨_, ⟨η⟩, ⟨ε⟩⟩ := h
  (range_deg_subset η).antisymm (range_deg_subset ε.symm)

/-- **The braiding**: in a braided fusion 2-category the tensor product is commutative up to
equivalence. -/
theorem nonempty_tensor_equivalence (A : BraidedFusionTwoCategory) (X Y : A.carrier) :
    Nonempty (Bicategory.Equivalence (A.monoidal.tensorObj X Y) (A.monoidal.tensorObj Y X)) := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := (TensorComparison.isEquivalence_app A.braiding.braiding (X, Y)).1
  exact ⟨.mkOfAdjointifyCounit η ε⟩

open scoped Pointwise in
/-- **Not every fusion 2-category is braided**: the 2-vector spaces graded by a noncommutative finite
group and twisted by a cocycle form a fusion 2-category, but underlie no braided one. -/
theorem not_exists_braided_of_noncommutative {G : Type} [Group G] [Finite G] {x y : G}
    (hxy : x * y ≠ y * x) {α : (Fin 4 → G) → ℂˣ} (hα : IsNormalizedCocycle α) :
    IsFusionTwoCategory ℂ (GradedTwoVect.monoidal α hα) ∧ ¬ ∃ A : BraidedFusionTwoCategory,
      AreMonoidallyEquivalent ℂ A.monoidal (GradedTwoVect.monoidal α hα) := by
  refine ⟨GradedTwoVect.isFusionTwoCategory _ hα, ?_⟩
  rintro ⟨A, H, hH⟩
  have hs := (Pseudofunctor.IsEquivalence.isBiequivalence hH.isEquivalence).1
  obtain ⟨X, ⟨eX⟩⟩ := hs ⟨Unit, fun _ => x⟩
  obtain ⟨Y, ⟨eY⟩⟩ := hs ⟨Unit, fun _ => y⟩
  have hX : Set.range (H.obj X).deg = {x} :=
    (range_deg_eq ⟨eX.inv, ⟨eX.unit⟩, ⟨eX.counit⟩⟩).trans (Set.range_const (ι := Unit))
  have hY : Set.range (H.obj Y).deg = {y} :=
    (range_deg_eq ⟨eY.inv, ⟨eY.unit⟩, ⟨eY.counit⟩⟩).trans (Set.range_const (ι := Unit))
  have ht (P Q : GradedTwoVect ℂ G) : Set.range ((GradedTwoVect.monoidal α hα).tensorObj P Q).deg =
      Set.range P.deg * Set.range Q.deg := by
    ext g
    constructor
    · rintro ⟨p, rfl⟩
      exact Set.mul_mem_mul ⟨p.1, rfl⟩ ⟨p.2, rfl⟩
    · rintro ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩, rfl⟩
      exact ⟨(p, q), rfl⟩
  have h := (ht (H.obj X) (H.obj Y)).symm.trans
    ((range_deg_eq (TensorComparison.isEquivalence_app H.χ (X, Y)).1).trans
      ((range_deg_eq (isEquivalence_map H.toPseudofunctor
        (TensorComparison.isEquivalence_app A.braiding.braiding (X, Y)).1)).trans
          ((range_deg_eq (TensorComparison.isEquivalence_app H.χ (Y, X)).1).symm.trans
            (ht (H.obj Y) (H.obj X)))))
  rw [hX, hY, Set.singleton_mul_singleton, Set.singleton_mul_singleton] at h
  exact hxy (Set.singleton_injective h)

/-- **Finiteness**: the 2-vector spaces graded by an infinite commutative group, with the trivial
braiding, are no braided fusion 2-category. -/
theorem not_exists_braided_of_infinite (G : Type) [CommGroup G] [Infinite G] :
    ¬ ∃ A : BraidedFusionTwoCategory,
      AreBraidedEquivalent ℂ A.braiding (GradedTwoVect.braided ℂ G) := by
  rintro ⟨A, H, hH⟩
  have hF := Pseudofunctor.IsEquivalence.isBiequivalence hH.isEquivalence
  have := A.isFusionTwoCategory.isLinear.toLocallyLinear
  have := A.isFusionTwoCategory.isFiniteSemisimpleTwoCategory.finite_equivalenceClasses
  choose X hX using fun g : G => hF.1 ⟨Unit, fun _ => g⟩
  have hr (g : G) : Set.range (H.obj (X g)).deg = {g} :=
    let ⟨e⟩ := hX g
    (range_deg_eq ⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩).trans (Set.range_const (ι := Unit))
  have hs (g : G) : Simple (𝟙 (X g)) :=
    let ⟨e⟩ := hX g
    (simple_id_obj_iff hF).1 (@Reduction.simple_id_of_equivalent _ _ _ _ _
      (@GradedTwoVect.simple_id_of_unique ℂ _ G ⟨Unit, fun _ => g⟩ (inferInstanceAs (Unique Unit)))
      ⟨e.hom, e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩)
  let d : (Quot fun X Y : {X : A.carrier // Simple (𝟙 X)} =>
      Nonempty (Bicategory.Equivalence X.1 Y.1)) → Set G :=
    Quot.lift (fun X => Set.range (H.obj X.1).deg) fun X Y ⟨e⟩ => range_deg_eq
      (isEquivalence_map H.toPseudofunctor ⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩)
  exact not_finite_iff_infinite.2 ‹_› (.of_injective (fun g => Quot.mk _ ⟨X g, hs g⟩) fun g g' h =>
    Set.singleton_injective ((hr g).symm.trans ((congrArg d h).trans (hr g'))))

/-! ### Operators -/

/-- No topological order has a zero unit. -/
theorem topologicalOrder_unit_ne_zero (A : TopologicalOrder) :
    ¬ IsZero (𝟙 A.monoidal.tensorUnit.unit) :=
  have := A.isFusionTwoCategory.simple_unit
  Simple.not_isZero _

/-- The operators of a topological order form a linear monoidal 2-category. -/
theorem topologicalOrder_isLinear (A : TopologicalOrder) : A.monoidal.IsLinear ℂ :=
  A.isFusionTwoCategory.isLinear

/-- The spaces of operators at points of a topological order are finite-dimensional. -/
theorem topologicalOrder_finite_hom (A : TopologicalOrder) {a b : A.carrier} (f g : a ⟶ b) :
    Module.Finite ℂ (f ⟶ g) :=
  (A.isFusionTwoCategory.isLinear.homFinite a b).finiteDimensional_hom f g

/-- **The local ground state is nondegenerate**: the operators at a point are the scalars. -/
theorem finrank_hom_unit (A : TopologicalOrder) :
    Module.finrank ℂ (𝟙 A.monoidal.tensorUnit.unit ⟶ 𝟙 A.monoidal.tensorUnit.unit) = 1 := by
  let I := A.monoidal.tensorUnit.unit
  have := (topologicalOrder_isLinear A).toLocallyLinear
  have : Simple (𝟙 I) := A.isFusionTwoCategory.simple_unit
  have hs := A.isFusionTwoCategory.isFiniteSemisimpleTwoCategory.isFiniteSemisimple I I
  have := hs.1
  have := SemisimpleAbelian.hasKernels_of_regular (I ⟶ I) hs.exists_regular
  have := topologicalOrder_finite_hom A (𝟙 I) (𝟙 I)
  exact finrank_endomorphism_simple_eq_one ℂ (𝟙 I)

/-! ### The trivial order -/

/-- The trivial order: 2-vector spaces are the centre of themselves, and their own centre is
trivial. -/
noncomputable def twoVectOrder : TopologicalOrder :=
  orderOfBoundary (Z := GradedTwoVect ℂ PUnit.{1}) (MZ := GradedTwoVect.untwisted ℂ PUnit.{1})
    (Bz := GradedTwoVect.braided ℂ PUnit.{1})
    (GradedTwoVect.isFusionTwoCategory _ (GradedTwoVect.isNormalizedCocycle_one ℂ PUnit.{1}))
    (isNondegenerate_iff_exists_line.2 ⟨GradedTwoVect.monoidal_isLinear _ _,
      GradedTwoVect.forgetCentre, _, GradedTwoVect.forgetCentre_isLinearBiequivalence,
      Supplements.isUnitObject_gradedTwoVect ℂ PUnit.{1}, ⟨show Unique Unit from inferInstance⟩⟩)
    ⟨GradedTwoVect ℂ PUnit.{1}, inferInstance, fun _ _ => inferInstance, fun _ _ => inferInstance,
      GradedTwoVect.untwisted ℂ PUnit.{1}, GradedTwoVect.isFusionTwoCategory _
        (GradedTwoVect.isNormalizedCocycle_one ℂ PUnit.{1}),
      GradedTwoVect.isLinearDrinfeldCentre_self ℂ PUnit.{1}⟩

/-- The trivial order has a gapped boundary, the trivial one. -/
theorem hasGappedBoundary_twoVectOrder : HasGappedBoundary twoVectOrder.braiding :=
  ⟨GradedTwoVect ℂ PUnit.{1}, inferInstance, fun _ _ => inferInstance, fun _ _ => inferInstance,
    GradedTwoVect.untwisted ℂ PUnit.{1}, GradedTwoVect.isFusionTwoCategory _
      (GradedTwoVect.isNormalizedCocycle_one ℂ PUnit.{1}),
    GradedTwoVect.isLinearDrinfeldCentre_self ℂ PUnit.{1}⟩

/-- The trivial order has no emergent fermions: its point particles are vector spaces. -/
theorem not_hasEmergentFermions_twoVectOrder :
    ¬ HasEmergentFermions ℂ twoVectOrder.monoidal :=
  not_hasEmergentFermions_of_tannakian ℂ _ (GradedTwoVect.hasTannakianPointParticles _
    (GradedTwoVect.isNormalizedCocycle_one ℂ PUnit.{1}))

/-! ### Gauge theories -/

/-- **Gauge theories**: the representations of every finite supergroup are the point particles of a
topological order.  It has emergent fermions exactly when the supergroup is fermionic. -/
theorem exists_hasPointParticles (S : FiniteSupergroup.{0}) :
    ∃ A : TopologicalOrder, HasPointParticles ℂ A.monoidal S ∧
      (HasEmergentFermions ℂ A.monoidal ↔ S.IsFermionic) :=
  let ⟨A, h⟩ := FurtherNotions.FusionTwo.exists_topologicalOrder_hasPointParticles S
  ⟨A, h, FurtherProofs.EmergentFermions.hasEmergentFermions_iff_isFermionic h⟩

/-! ### Boundaries -/

/-- **Boundaries**: every fusion 2-category is the boundary of a topological order. -/
theorem exists_isLinearDrinfeldCentre (hC : IsFusionTwoCategory ℂ MC) :
    ∃ A : TopologicalOrder, IsLinearDrinfeldCentre A.braiding ℂ MC :=
  FurtherProofs.EmergentFermions.exists_topologicalOrder hC

/-- **The bulk of a boundary**: a braided monoidal 2-category with a gapped boundary is fusion, and
its own centre is trivial. -/
theorem isFusionTwoCategory_and_isNondegenerate (h : HasGappedBoundary Bz) :
    IsFusionTwoCategory ℂ MZ ∧ IsNondegenerate ℂ Bz :=
  let ⟨_, _, _, _, _, hC, h⟩ := h
  ⟨FurtherProofs.EmergentFermions.isFusionTwoCategory_of_isLinearDrinfeldCentre hC h,
    CentreNondegenerate.isNondegenerate_of_isLinearDrinfeldCentre hC h⟩

/-- **The orders**: every braided fusion 2-category over `ℂ` with trivial centre is one. -/
theorem exists_order_of_isNondegenerate (hZ : IsFusionTwoCategory ℂ MZ)
    (hn : IsNondegenerate ℂ Bz) (hb : HasGappedBoundary Bz) :
    ∃ A : TopologicalOrder, AreBraidedEquivalent ℂ A.braiding Bz :=
  ⟨orderOfBoundary hZ hn hb, areBraidedEquivalent_refl ℂ _ _⟩

/-- **The order of a boundary**: a braided monoidal 2-category has a gapped boundary exactly when it
is equivalent to a topological order with one. -/
theorem hasGappedBoundary_iff_exists_order :
    HasGappedBoundary Bz ↔ ∃ A : TopologicalOrder,
      HasGappedBoundary A.braiding ∧ AreBraidedEquivalent ℂ Bz A.braiding := by
  constructor
  · intro h
    obtain ⟨hZ, hn⟩ := isFusionTwoCategory_and_isNondegenerate h
    exact ⟨orderOfBoundary hZ hn h, h, areBraidedEquivalent_refl ℂ _ _⟩
  · rintro ⟨A, ⟨C, _, _, _, MC, hC, h⟩, hA⟩
    exact ⟨C, _, _, _, MC, hC,
      FurtherProofs.EmergentFermions.isLinearDrinfeldCentre_of_areBraidedEquivalent hC h hA⟩

/-- **Bosonic orders**: a topological order all of whose point particles are bosons has a gapped
boundary. -/
theorem hasGappedBoundary_of_tannakian (A : TopologicalOrder)
    (hT : HasTannakianPointParticles ℂ A.monoidal) : HasGappedBoundary A.braiding :=
  let ⟨G, _, _, _, hω, h⟩ := FarTopology.Fusion.exists_centre_gradedTwoVect A.monoidal A.braiding
    A.isFusionTwoCategory A.isNondegenerate hT
  ⟨GradedTwoVect ℂ G, inferInstance, fun _ _ => inferInstance, fun _ _ => inferInstance,
    GradedTwoVect.monoidal _ hω, GradedTwoVect.isFusionTwoCategory _ hω, h⟩

/-! ### Degenerate fusion 2-categories -/

/-- A topological order that is equivalent to graded 2-vector spaces has only bosons. -/
theorem hasTannakianPointParticles_of_gradedTwoVect {G : Type} [CommGroup G] [Finite G]
    {A : TopologicalOrder} (h : AreBraidedEquivalent ℂ A.braiding (GradedTwoVect.braided ℂ G)) :
    HasTannakianPointParticles ℂ A.monoidal := by
  obtain ⟨H, hH⟩ := h
  obtain ⟨S, hS, hp⟩ := exists_hasPointParticles_of_tannakian ℂ _
    (GradedTwoVect.hasTannakianPointParticles _ (GradedTwoVect.isNormalizedCocycle_one ℂ G))
  let J := A.monoidal.tensorUnit.unit
  have : (H.toPseudofunctor.endFunctor J).IsEquivalence := hH.isEquivalence.isBiequivalence.2 J J
  have : H.ι.endFunctor.IsEquivalence := endFunctor_isEquivalence H.ι
  exact hasTannakianPointParticles_of_parity_eq_one ℂ _ hS
    (FurtherNotions.FusionTwo.hasPointParticles_of_unitFunctor H.toMonoidalHomomorphism hH.isLinear
      inferInstance hp)

/-- **Not every braided fusion 2-category is a topological order**: the 2-vector spaces graded by a
nontrivial finite commutative group, with the trivial braiding, are degenerate. -/
theorem not_exists_order_gradedTwoVect (G : Type) [CommGroup G] [Finite G] [Nontrivial G] :
    IsFusionTwoCategory ℂ (GradedTwoVect.untwisted ℂ G) ∧
      ¬ ∃ A : TopologicalOrder,
        AreBraidedEquivalent ℂ A.braiding (GradedTwoVect.braided ℂ G) :=
  ⟨GradedTwoVect.isFusionTwoCategory _ (GradedTwoVect.isNormalizedCocycle_one ℂ G),
    fun ⟨A, h⟩ => by
      first
      | exact FurtherNotions.FusionTwo.not_areBraidedEquivalent_gradedTwoVect A G h
      | exact FurtherNotions.FusionTwo.not_areBraidedEquivalent_gradedTwoVect
          (hasGappedBoundary_of_tannakian A (hasTannakianPointParticles_of_gradedTwoVect h)) G h⟩

/-- **Not every braided fusion 2-category has a gapped boundary**: these have none. -/
theorem not_hasGappedBoundary_gradedTwoVect (G : Type) [CommGroup G] [Finite G] [Nontrivial G] :
    ¬ HasGappedBoundary (GradedTwoVect.braided ℂ G) := fun h =>
  let ⟨hZ, hn⟩ := isFusionTwoCategory_and_isNondegenerate h
  (not_exists_order_gradedTwoVect G).2 (exists_order_of_isNondegenerate hZ hn h)

section Zero

open CategoryTheory.LocallyDiscrete

attribute [local instance] unique2Hom preadditiveHomPUnit linearHomPUnit discreteSymmetricCategory

/-- The zero 2-category with its symmetric braiding is the centre of no fusion 2-category. -/
theorem not_centre_zero (hC : IsFusionTwoCategory ℂ MC) :
    ¬ IsLinearDrinfeldCentre (Z := LocallyDiscrete (Discrete PUnit.{1}))
      (MZ := LocallyDiscrete.monoidalBicategory (Discrete PUnit.{1}))
      (symmetricMonoidalBicategory (Discrete PUnit.{1})).toBraidedMonoidalBicategory ℂ MC :=
  fun h => @Simple.not_isZero _ _ _ _
    (FurtherProofs.EmergentFermions.isFusionTwoCategory_of_isLinearDrinfeldCentre
      hC h).simple_unit
    (isZero_hom _)

/-- No braided fusion 2-category is equivalent to the zero 2-category. -/
theorem not_exists_braidedFusion_zero : ¬ ∃ A : BraidedFusionTwoCategory,
    AreLinearlyBiequivalent ℂ A.carrier (LocallyDiscrete (Discrete PUnit.{1})) := by
  rintro ⟨A, F, hF⟩
  have := (Pseudofunctor.IsEquivalence.isBiequivalence hF.isEquivalence).2
    A.monoidal.tensorUnit.unit A.monoidal.tensorUnit.unit
  have := A.isFusionTwoCategory.simple_unit
  exact Simple.not_isZero (𝟙 A.monoidal.tensorUnit.unit) ((IsZero.iff_id_eq_zero _).2
    ((F.mapFunctor _ _).map_injective (Subsingleton.elim _ _)))

/-- No topological order is equivalent to the zero 2-category. -/
theorem not_exists_order_zero : ¬ ∃ A : TopologicalOrder,
    AreLinearlyBiequivalent ℂ A.carrier (LocallyDiscrete (Discrete PUnit.{1})) :=
  fun ⟨A, h⟩ => not_exists_braidedFusion_zero
    ⟨{ carrier := A.carrier
       monoidal := A.monoidal
       braiding := A.braiding
       isFusionTwoCategory := A.isFusionTwoCategory }, h⟩

end Zero

end HigherFusion.TopologicalOrderSanity
