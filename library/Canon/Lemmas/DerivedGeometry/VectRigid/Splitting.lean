import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.CategoryTheory.Abelian.Projective.Basic
import Mathlib.CategoryTheory.GradedObject
import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-!
# Complexes in an abelian category in which all objects are projective

In an abelian category all of whose objects are projective, such as vector spaces over a field,
every complex is homotopy equivalent to its homology with the zero differential, naturally in the
homotopy category, so the homotopy category is that of graded objects and quasi-isomorphisms are
homotopy equivalences.

## Main results

* `HomologicalComplex.homotopyEquivHomology`: a complex is homotopy equivalent to its homology.
* `HomotopyCategory.gradedHomology_isEquivalence`: taking homology in all degrees is an
  equivalence from the homotopy category to the category of graded objects.
-/

universe v u w

open CategoryTheory Category Limits Preadditive

variable {V : Type u} [Category.{v} V] [Abelian V] [∀ X : V, Projective X]
  {ι : Type w} {c : ComplexShape ι}

namespace HomologicalComplex

variable (K L : HomologicalComplex V c) (i : ι)

/-- The complex with given objects and zero differential. -/
@[simps, implicit_reducible]
def zeroDifferential (c : ComplexShape ι) (M : GradedObject ι V) : HomologicalComplex V c where
  X := M
  d _ _ := 0

/-- The inclusion of the cycles is a split monomorphism. -/
theorem exists_retraction_iCycles : ∃ r, K.iCycles i ≫ r = 𝟙 (K.cycles i) := by
  have hS : (ShortComplex.mk (K.iCycles i) (cokernel.π _) (cokernel.condition _)).ShortExact :=
    { exact := ShortComplex.exact_cokernel _ }
  exact ⟨_, hS.splittingOfProjective.f_r⟩

/-- A chosen projection of a complex onto its cycles. -/
noncomputable def cyclesRetraction : K.X i ⟶ K.cycles i :=
  (K.exists_retraction_iCycles i).choose

@[reassoc (attr := simp)]
theorem iCycles_cyclesRetraction : K.iCycles i ≫ K.cyclesRetraction i = 𝟙 _ :=
  (K.exists_retraction_iCycles i).choose_spec

/-- A chosen section of the projection of the cycles onto the homology. -/
noncomputable def homologySection : K.homology i ⟶ K.cycles i :=
  Projective.factorThru (𝟙 _) (K.homologyπ i)

@[reassoc (attr := simp)]
theorem homologySection_homologyπ : K.homologySection i ≫ K.homologyπ i = 𝟙 _ :=
  Projective.factorThru_comp _ _

/-- The homology in all degrees, as a graded object. -/
@[reducible] noncomputable def homologyObjects : GradedObject ι V := fun i => K.homology i

/-- The map from the homology, with zero differential, to the complex. -/
noncomputable def fromHomology : zeroDifferential c K.homologyObjects ⟶ K where
  f i := K.homologySection i ≫ K.iCycles i
  comm' i j _ := by
    change (K.homologySection i ≫ K.iCycles i) ≫ K.d i j = 0 ≫ _
    simp

/-- The map from the complex to its homology with zero differential. -/
noncomputable def toHomology : K ⟶ zeroDifferential c K.homologyObjects where
  f i := K.cyclesRetraction i ≫ K.homologyπ i
  comm' i j _ := by
    change _ ≫ 0 = _
    simp only [comp_zero]
    rw [← K.toCycles_i i j, assoc,
      K.iCycles_cyclesRetraction_assoc, toCycles_comp_homologyπ]

@[reassoc (attr := simp)]
theorem fromHomology_toHomology : K.fromHomology ≫ K.toHomology = 𝟙 _ := by
  ext i
  change (K.homologySection i ≫ K.iCycles i) ≫ K.cyclesRetraction i ≫ K.homologyπ i = 𝟙 _
  simp only [assoc, iCycles_cyclesRetraction_assoc, homologySection_homologyπ]

/-- The part of a cycle with zero homology class lifts to a chain whose projection to the cycles
vanishes. -/
theorem exists_boundaryLift {i j : ι} (h : c.Rel i j) :
    ∃ ψ : K.cycles j ⟶ K.X i,
      ψ ≫ K.toCycles i j = 𝟙 _ - K.homologyπ j ≫ K.homologySection j ∧
        ψ ≫ K.cyclesRetraction i = 0 := by
  have hex : (ShortComplex.mk _ _ (K.toCycles_comp_homologyπ i j)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (K.homologyIsCokernel i j (c.prev_eq' h))
  have hz : (𝟙 (K.cycles j) - K.homologyπ j ≫ K.homologySection j) ≫ K.homologyπ j = 0 := by simp
  let ψ₀ : K.cycles j ⟶ K.X i :=
    hex.liftFromProjective (𝟙 (K.cycles j) - K.homologyπ j ≫ K.homologySection j) hz
  have hψ₀ : ψ₀ ≫ K.toCycles i j = 𝟙 _ - K.homologyπ j ≫ K.homologySection j :=
    hex.liftFromProjective_comp _ hz
  refine ⟨ψ₀ ≫ (𝟙 _ - K.cyclesRetraction i ≫ K.iCycles i), ?_, by simp⟩
  have hi : K.iCycles i ≫ K.toCycles i j = 0 := by
    rw [← cancel_mono (K.iCycles j), assoc, toCycles_i, iCycles_d, zero_comp]
  rw [assoc, sub_comp, assoc, hi, comp_zero, sub_zero, id_comp, hψ₀]

open scoped Classical in
/-- The contracting homotopy of the complement of the homology. -/
noncomputable def splittingHomotopyMap (j i : ι) : K.X j ⟶ K.X i :=
  if h : c.Rel i j then K.cyclesRetraction j ≫ (K.exists_boundaryLift h).choose else 0

/-- The composite through the homology is homotopic to the identity. -/
noncomputable def toHomologyFromHomologyHomotopy :
    Homotopy (𝟙 K) (K.toHomology ≫ K.fromHomology) where
  hom := K.splittingHomotopyMap
  zero i j h := dif_neg h
  comm i := by
    have hd : dNext i K.splittingHomotopyMap =
        𝟙 (K.X i) - K.cyclesRetraction i ≫ K.iCycles i := by
      by_cases h : c.Rel i (c.next i)
      · rw [dNext_eq _ h, splittingHomotopyMap, dif_pos h]
        obtain ⟨hψ, hρ⟩ := (K.exists_boundaryLift h).choose_spec
        generalize (K.exists_boundaryLift h).choose = ψ at hψ hρ
        rw [← toCycles_i, assoc, K.iCycles_cyclesRetraction_assoc]
        have hi : K.iCycles i ≫ K.toCycles i (c.next i) = 0 := by
          rw [← cancel_mono (K.iCycles _), assoc, toCycles_i, iCycles_d, zero_comp]
        let x : K.X i ⟶ K.X i :=
          K.toCycles i (c.next i) ≫ ψ - (𝟙 _ - K.cyclesRetraction i ≫ K.iCycles i)
        have hx : x ≫ K.d i (c.next i) = 0 := by
          simp only [x, ← K.toCycles_i i (c.next i), sub_comp, assoc, id_comp,
            reassoc_of% hψ, reassoc_of% hi, zero_comp, comp_zero, sub_zero]
          simp
        have hx' : K.liftCycles x _ rfl hx = 0 := by
          have : x ≫ K.cyclesRetraction i = 0 := by simp [x, hρ]
          rw [← K.liftCycles_i x _ rfl hx, assoc, iCycles_cyclesRetraction, comp_id] at this
          exact this
        have := K.liftCycles_i x _ rfl hx
        rw [hx', zero_comp] at this
        exact sub_eq_zero.1 this.symm
      · rw [dNext_eq_zero _ i h]
        have : IsIso (K.iCycles i) := K.isIso_iCycles i _ rfl (K.shape _ _ h)
        rw [show K.cyclesRetraction i = inv (K.iCycles i) by
          rw [← cancel_epi (K.iCycles i), iCycles_cyclesRetraction, IsIso.hom_inv_id],
          IsIso.inv_hom_id, sub_self]
    have hp : prevD i K.splittingHomotopyMap =
        K.cyclesRetraction i ≫ K.iCycles i - (K.toHomology ≫ K.fromHomology).f i := by
      have key : ∀ a : K.cycles i ⟶ K.X i, a = (𝟙 _ - K.homologyπ i ≫ K.homologySection i) ≫
          K.iCycles i → K.cyclesRetraction i ≫ a =
            K.cyclesRetraction i ≫ K.iCycles i - (K.toHomology ≫ K.fromHomology).f i := by
        intro a ha
        simp only [ha, sub_comp, id_comp, assoc, comp_sub, comp_f, toHomology, fromHomology]
      by_cases h : c.Rel (c.prev i) i
      · rw [prevD_eq _ h, splittingHomotopyMap, dif_pos h, assoc]
        obtain ⟨hψ, -⟩ := (K.exists_boundaryLift h).choose_spec
        generalize (K.exists_boundaryLift h).choose = ψ at hψ
        refine key _ ?_
        rw [← hψ, assoc, toCycles_i]
      · rw [prevD_eq_zero _ i h]
        have : IsIso (K.homologyπ i) := K.isIso_homologyπ _ i rfl (K.shape _ _ h)
        rw [← key 0, comp_zero]
        rw [show K.homologySection i = inv (K.homologyπ i) by
          rw [← cancel_mono (K.homologyπ i), homologySection_homologyπ, IsIso.inv_hom_id],
          IsIso.hom_inv_id, sub_self, zero_comp]
    rw [hd, hp, id_f]
    abel

/-- A complex is homotopy equivalent to its homology with zero differential. -/
noncomputable def homotopyEquivHomology : HomotopyEquiv K (zeroDifferential c K.homologyObjects) where
  hom := K.toHomology
  inv := K.fromHomology
  homotopyHomInvId := K.toHomologyFromHomologyHomotopy.symm
  homotopyInvHomId := Homotopy.ofEq K.fromHomology_toHomology

/-- A graded map, as a map of complexes with zero differential. -/
@[simps]
def zeroDifferentialMap {M N : GradedObject ι V} (φ : M ⟶ N) :
    zeroDifferential c M ⟶ zeroDifferential c N where
  f i := φ i
  comm' i j _ := (comp_zero (f := φ i)).trans (zero_comp (f := φ j)).symm

variable {K L}

/-- On homology, a chain map is the composite through the two splittings. -/
theorem fromHomology_comp_toHomology (φ : K ⟶ L) :
    K.fromHomology ≫ φ ≫ L.toHomology = zeroDifferentialMap (fun i => homologyMap φ i) := by
  ext i
  simp only [fromHomology, toHomology, comp_f, zeroDifferentialMap_f, assoc]
  rw [← cyclesMap_i_assoc, iCycles_cyclesRetraction_assoc, ← homologyπ_naturality,
    homologySection_homologyπ_assoc]

/-- A graded map is the map on homology of the chain map that it gives. -/
theorem homologyMap_ofGradedMap (ψ : K.homologyObjects ⟶ L.homologyObjects) (i : ι) :
    homologyMap (K.toHomology ≫ zeroDifferentialMap ψ ≫ L.fromHomology) i = ψ i := by
  have h := congrArg (fun t => HomologicalComplex.Hom.f t i)
    (fromHomology_comp_toHomology (K.toHomology ≫ zeroDifferentialMap ψ ≫ L.fromHomology))
  simp only [assoc, fromHomology_toHomology, fromHomology_toHomology_assoc, comp_id] at h
  exact h.symm

/-- A chain map is homotopic to the one that its map on homology gives. -/
noncomputable def homotopyHomologyMap (φ : K ⟶ L) :
    Homotopy φ (K.toHomology ≫ zeroDifferentialMap (fun i => homologyMap φ i) ≫ L.fromHomology) := by
  have e := fromHomology_comp_toHomology φ
  have h₁ := K.toHomologyFromHomologyHomotopy.compRight φ
  have h₂ := L.toHomologyFromHomologyHomotopy.compLeft (K.toHomology ≫ K.fromHomology ≫ φ)
  rw [id_comp, assoc] at h₁
  rw [comp_id] at h₂
  refine (h₁.trans h₂).trans (Homotopy.ofEq ?_)
  rw [← e]
  simp only [assoc]

end HomologicalComplex

namespace HomotopyCategory

/-- Homology in all degrees, as a functor on the homotopy category. -/
noncomputable def gradedHomology (V : Type u) [Category.{v} V] [Abelian V]
    {ι : Type w} (c : ComplexShape ι) : HomotopyCategory V c ⥤ GradedObject ι V :=
  Functor.pi' fun i => homologyFunctor V c i

/-- The homotopy category is equivalent to the category of graded objects. -/
instance gradedHomology_isEquivalence : (gradedHomology V c).IsEquivalence where
  faithful.map_injective {X Y f g} h := by
    obtain ⟨K, rfl⟩ := quotient_obj_surjective X
    obtain ⟨L, rfl⟩ := quotient_obj_surjective Y
    obtain ⟨f, rfl⟩ := (quotient V c).map_surjective f
    obtain ⟨g, rfl⟩ := (quotient V c).map_surjective g
    have e : ∀ i, HomologicalComplex.homologyMap f i = HomologicalComplex.homologyMap g i := by
      intro i
      have hf := NatIso.naturality_1 (homologyFunctorFactors V c i) f
      have hg := NatIso.naturality_1 (homologyFunctorFactors V c i) g
      have hi : (homologyFunctor V c i).map ((quotient V c).map f) =
          (homologyFunctor V c i).map ((quotient V c).map g) := congrFun h i
      exact hf.symm.trans ((congrArg (fun t => (homologyFunctorFactors V c i).inv.app K ≫ t ≫
        (homologyFunctorFactors V c i).hom.app L) hi).trans hg)
    exact eq_of_homotopy _ _ ((HomologicalComplex.homotopyHomologyMap f).trans
      ((Homotopy.ofEq (by rw [funext e])).trans (HomologicalComplex.homotopyHomologyMap g).symm))
  full.map_surjective {X Y} φ := by
    obtain ⟨K, rfl⟩ := quotient_obj_surjective X
    obtain ⟨L, rfl⟩ := quotient_obj_surjective Y
    let ψ : K.homologyObjects ⟶ L.homologyObjects := fun i =>
      (homologyFunctorFactors V c i).inv.app K ≫ φ i ≫ (homologyFunctorFactors V c i).hom.app L
    refine ⟨(quotient V c).map
      (K.toHomology ≫ HomologicalComplex.zeroDifferentialMap ψ ≫ L.fromHomology), ?_⟩
    funext i
    refine (NatIso.naturality_2 (homologyFunctorFactors V c i)
      (K.toHomology ≫ HomologicalComplex.zeroDifferentialMap ψ ≫ L.fromHomology)).symm.trans ?_
    change (homologyFunctorFactors V c i).hom.app K ≫ HomologicalComplex.homologyMap _ i ≫ _ = _
    rw [HomologicalComplex.homologyMap_ofGradedMap]
    exact (show ∀ {A A' B B' : V} (a : A ≅ A') (b : B ≅ B') (g : A ⟶ B),
      a.hom ≫ (a.inv ≫ g ≫ b.hom) ≫ b.inv = g from fun a b g => by simp)
        ((homologyFunctorFactors V c i).app K) ((homologyFunctorFactors V c i).app L) (φ i)
  essSurj.mem_essImage M := by
    refine ⟨(quotient V c).obj (HomologicalComplex.zeroDifferential c M), ⟨GradedObject.isoMk _ _
      fun i => (homologyFunctorFactors V c i).app _ ≪≫ ?_⟩⟩
    exact (ShortComplex.LeftHomologyData.ofZeros _ rfl rfl).homologyIso

end HomotopyCategory
