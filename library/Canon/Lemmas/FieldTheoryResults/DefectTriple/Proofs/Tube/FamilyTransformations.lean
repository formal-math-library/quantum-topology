/-
Transformations of functors of families with homotopy inverses.
-/
import Canon.Lemmas.FactorizationHomology.SurfaceExcision.IsotopyEquivalence
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Proofs.Biproduct.FamilyNerve
import Canon.Lemmas.FieldTheoryResults.DefectTriple.FamilyHomEquivalence
import Canon.Lemmas.FieldTheoryResults.DefectTriple.FamilyProduct
import Canon.Lemmas.FieldTheoryResults.DefectTriple.FormalUnion

/-!
# Transformations with homotopy inverses

Endomorphisms of formal unions and of families that are joined to the identity member by member
are joined to it.  A transformation of functors of families whose components have homotopy
inverses and keep the indices gives naturally equivalent maps of operadic nerves.  A product with
one variable held fixed is such a functor of families.

See more: Lurie, *Higher topos theory*, 1.2.7.3.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.FormalUnion.joined_id_of_atoms`, `joined_id_of_members`
* `FieldTheoryResults.DefectTriple.areNaturallyEquivalentOver_famNerveMap_of_joined`
* `FieldTheoryResults.DefectTriple.PairingData.fixLeft`, `lift_const_comp_nerveProd`
-/

universe u

open CategoryTheory CategoryTheory.SimplicialThickening SSet Simplicial MonoidalCategory
  CartesianMonoidalCategory Opposite Topology InfinityCat InfinityCat.OperadicNerve
  ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

attribute [local instance] indexQuasicategory

/-- Paths in each coordinate give a path in a product. -/
theorem joined_pi {ι : Type*} {T : ι → Type*} [∀ i, TopologicalSpace (T i)] {x y : ∀ i, T i}
    (h : ∀ i, Joined (x i) (y i)) : Joined x y :=
  ⟨{ toFun := fun t i => (h i).somePath t
     continuous_toFun := continuous_pi fun i => (h i).somePath.continuous
     source' := funext fun i => (h i).somePath.source
     target' := funext fun i => (h i).somePath.target }⟩

namespace FormalUnion

variable {A : Type 1} [Category.{0} A] [∀ X Y : A, TopologicalSpace (X ⟶ Y)] {UA : A ⥤ Type}

/-- An endomorphism joined to the identity at each object is joined to the identity. -/
theorem joined_id_of_atoms (hinj : ∀ {x y : A} (f : x ⟶ y), Function.Injective (UA.map f))
    {a : FormalUnion UA} (F : a ⟶ a) (g : ∀ i, a.atom i ⟶ a.atom i)
    (hF : ∀ i, F.1 i = ⟨i, g i⟩) (hg : ∀ i, Joined (g i) (𝟙 _)) : Joined F (𝟙 a) := by
  let φ : (∀ i, a.atom i ⟶ a.atom i) → (a ⟶ a) := fun g =>
    ⟨fun i => ⟨i, g i⟩, fun p q h => by
      obtain ⟨i, x⟩ := p
      obtain ⟨j, y⟩ := q
      obtain rfl : i = j := congrArg Sigma.fst h
      exact congrArg (Sigma.mk i) (hinj (g i) (eq_of_heq (Sigma.mk.inj h).2))⟩
  have hφ : Continuous φ := continuous_induced_rng.2
    (continuous_pi fun i => continuous_sigmaMk.comp (continuous_apply i))
  rw [show F = φ g from Subtype.ext (funext hF)]
  exact (joined_pi hg).map hφ

end FormalUnion

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {C' : Type (u + 1)} [Category.{u} C'] [∀ X Y : C', TopologicalSpace (X ⟶ Y)]
  {U' : C' ⥤ Type u} {hC' : ∀ X Y Z : C', Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}

/-- An endomorphism of a family joined to the identity at each member is joined to the
identity. -/
theorem joined_id_of_members (hinj : ∀ {a b : C} (f : a ⟶ b), Function.Injective (U.map f))
    {X : Fam U hC} (F : X ⟶ X) (g : ∀ i, X.2 i ⟶ X.2 i) (hF : ∀ i, F.1 i = Sum.inr ⟨i, g i⟩)
    (hg : ∀ i, Joined (g i) (𝟙 _)) : Joined F (𝟙 X) := by
  rw [show F = memberwise (Y := X) hinj g from Subtype.ext (funext hF)]
  exact (joined_pi hg).map (continuous_memberwise (hC := hC) (Y := X) hinj)

/-- The edge of a morphism that keeps the indices, up to renaming their set. -/
theorem proj_app_edge_of_index {X Y : Fam U hC} (F : X ⟶ Y) (h : X.1 = Y.1)
    (hF : ∀ i, Fam.Hom.index F i = some (Fin.cast h i)) :
    (proj U hC).app _ (edge F) = ComposableArrows.mk₁ (𝟙 (FinPtd.of.{u + 1} X.1)) := by
  refine (proj_app_edge F).trans ?_
  obtain ⟨m, S⟩ := X
  obtain ⟨m', T⟩ := Y
  obtain rfl : m = m' := h
  exact congrArg (fun f => ComposableArrows.mk₁ (C := FinPtd.{u + 1}) (X₀ := FinPtd.of m)
    (X₁ := FinPtd.of m) f) (funext hF)

variable {G₀ G₁ : Fam U hC ⥤ Fam U' hC'}

/-- **A transformation with homotopy inverses that keeps the indices gives naturally equivalent
maps over pointed finite sets.** -/
theorem areNaturallyEquivalentOver_famNerveMap_of_joined (hG₀ : IsContinuousOnHoms G₀)
    (hG₁ : IsContinuousOnHoms G₁) (η : G₀ ⟶ G₁) {Φ : FinPtd.{u + 1} ⥤ FinPtd.{u + 1}}
    (h₀ : famNerveMap hG₀ ≫ proj U' hC' = proj U hC ≫ indexMap Φ)
    (h₁ : famNerveMap hG₁ ≫ proj U' hC' = proj U hC ≫ indexMap Φ)
    (hη : ∀ X : Fam U hC, (proj U' hC').app _ (edge (η.app X)) =
      ComposableArrows.mk₁ (𝟙 (Φ.obj (FinPtd.of X.1))))
    (hinv : ∀ X : Fam U hC, ∃ θ : G₁.obj X ⟶ G₀.obj X,
      Joined (η.app X ≫ θ) (𝟙 _) ∧ Joined (θ ≫ η.app X) (𝟙 _)) :
    AreNaturallyEquivalentOver (proj U' hC') (famNerveMap hG₀) (famNerveMap hG₁) := by
  have : InnerFibration (proj U' hC') :=
    innerFibration_of_quasicategory_nerve (D := FinPtd.{u + 1}) _
  refine areNaturallyEquivalentOver_of_transformation (famNerveHomotopy hG₀ hG₁ η)
    (ι₀_famNerveHomotopy _ _ _) (ι₁_famNerveHomotopy _ _ _) ?_ fun v => ?_
  · rw [famNerveHomotopy_comp_proj hG₀ hG₁ η (𝟙 Φ) h₀ h₁ hη, indexHomotopy_id,
      whiskerRight_fst_assoc, h₀]
  · obtain ⟨θ, hθ₀, hθ₁⟩ := hinv (family v)
    exact isInvertibleEdge_of_edge_eq
      (f := Edge.mk (edge (η.app (family v))) (δ_one_edge _) (δ_zero_edge _))
      (component_famNerveHomotopy hG₀ hG₁ η v).symm (isInvertibleEdge_of_joined _ θ hθ₀ hθ₁)

/-- There is one simplex of paths in each dimension from a point to itself. -/
theorem subsingleton_path_point (k : SimplexCategoryᵒᵖ) :
    Subsingleton ((nerve ((⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin 1))) ⟶ ⟨⟨0⟩⟩)).obj k) := by
  refine ⟨fun a b => CategoryTheory.Functor.ext (fun m => ?_) fun _ _ _ => ?_⟩
  · refine SimplicialThickening.hom_ext _ _ _ _ fun s => ?_
    obtain rfl : s = ⟨0⟩ := Subsingleton.elim _ _
    exact iff_of_true (a.obj m).left (b.obj m).left
  · exact InducedCategory.hom_ext (Subsingleton.elim _ _)

namespace PairingData

variable {D : Type (u + 1)} [Category.{u} D] [∀ X Y : D, TopologicalSpace (X ⟶ Y)]
  {W : D ⥤ Type u} {hD : ∀ X Y Z : D, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  (P : PairingData U U' W)

/-- The products with a fixed left family, as a functor of families. -/
def fixLeft (X : Fam U hC) : Fam U' hC' ⥤ Fam W hD where
  obj Y := P.famObj X Y
  map G := P.famHom (𝟙 X) G
  map_id Y := P.famHom_id X Y
  map_comp G G' := (congrArg (P.famHom · (G ≫ G')) (Category.id_comp (𝟙 X)).symm).trans
    (P.famHom_comp _ _ _ _)

/-- It is continuous. -/
theorem isContinuousOnHoms_fixLeft (X : Fam U hC) :
    IsContinuousOnHoms (P.fixLeft (hC' := hC') (hD := hD) X) := fun Y Y' =>
  (P.continuous_famHom X X Y Y').comp (continuous_const.prodMk continuous_id)

/-- **The product of nerves at a vertex of the first is that functor.** -/
theorem lift_const_comp_nerveProd (v : (OperadicNerve U hC) _⦋0⦌) :
    lift (SSet.const v) (𝟙 (OperadicNerve U' hC')) ≫ P.nerveProd (hE := hD) =
      famNerveMap (P.isContinuousOnHoms_fixLeft (hC' := hC') (hD := hD) (family v)) := by
  ext Δ T
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => ?_
  refine (Category.comp_id _).trans ?_
  ext k e
  refine Fam.simplexMap_injective (ContinuousMap.ext fun t => ?_)
  refine (P.simplexMap_prodPath _ _ t).trans ?_
  refine congrArg (P.famHom · (Fam.simplexMap ((T.map i j).app k e) t)) ?_
  have h := congrArg (fun φ => Fam.simplexMap (φ.app k PUnit.unit) t) (v.map_id ⟨⟨0⟩⟩)
  refine Eq.trans ?_ (h.trans rfl)
  exact congrArg (fun x => Fam.simplexMap ((v.map ⟨⟨0⟩⟩ ⟨⟨0⟩⟩).app k x) t)
    ((subsingleton_path_point k).elim _ _)

end PairingData

end FieldTheoryResults.DefectTriple

end
