import Canon.Bridge.Proofs.HigherCat.Completion.Replacement
import Canon.CobordismLurie.AnyUniverse.Proofs.Descent.Equivalences
import Canon.CobordismLurie.AnyUniverse.Proofs.Descent.Products
import Canon.CobordismLurie.AnyUniverse.Proofs.Small.Arrows
import Canon.CobordismLurie.AnyUniverse.Proofs.Small.Generated
import Canon.HigherCat.GammaComplete
import Canon.Lemmas.HigherCat.SegalSpaceInvariance
import Canon.Lemmas.HigherCat.UnderlyingSegalNUple

/-!
# Symmetric monoidality descends to retracting subdiagrams

A `Γ`-object in n-uple simplicial spaces is a diagram on pairs of an object of `Γ` and a
multi-index.  The Segal conditions, essential constancy, completeness and the conditions on the
Segal maps of such a diagram ask natural maps of constructions with countable support to be weak
equivalences, so they descend to a subdiagram onto which countable diagrams retract.

## Main results

* `CobordismLurie.AnyUniverse.RetractsCountable.isNFoldSegal_curry`
* `CobordismLurie.AnyUniverse.RetractsCountable.satisfiesCSS_curry`
* `CobordismLurie.AnyUniverse.RetractsCountable.isSymmetricMonoidal_curried`
* `CobordismLurie.AnyUniverse.RetractsCountable.isSymmetricMonoidalComplete_curried`
* `CobordismLurie.AnyUniverse.RetractsCountable.isSymmetricMonoidal_curried_of_pos`
-/

universe u

open CategoryTheory Simplicial Opposite Limits HigherCat

noncomputable section

namespace CobordismLurie.AnyUniverse

variable {n : ℕ}

section Diagram

variable {U : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u}} {S : SubDiagram U}

/-- The indices of the slice at `m`, in direction `i`, through `k`. -/
def sliceIndex (m : SegalGamma) (i : Fin n) (k : Fin n → SimplexCategory) :
    SimplexCategoryᵒᵖ ⥤ SegalGamma × (Fin n → SimplexCategory)ᵒᵖ :=
  (sliceFunctor i k).op ⋙ Prod.sectR m _

/-- The two ways from a chain to the vertex between its two parts agree. -/
theorem sliceIndex_map_square (m : SegalGamma) (i : Fin n) (k : Fin n → SimplexCategory)
    (a b : ℕ) :
    (sliceIndex m i k).map (SimplexCategory.subinterval (n := a + b) 0 a (by omega)).op ≫
        (sliceIndex m i k).map (SimplexCategory.const ⦋0⦌ ⦋a⦌ (Fin.last a)).op =
      (sliceIndex m i k).map (SimplexCategory.subinterval (n := a + b) a b le_rfl).op ≫
        (sliceIndex m i k).map (SimplexCategory.const ⦋0⦌ ⦋b⦌ 0).op := by
  rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp]
  congr 2
  ext x
  fin_cases x
  simp [SimplexCategory.subinterval]
  exact (Nat.zero_add a).symm

/-- The maps along the Segal morphisms into the `m`-fold product of the level at `⟨1⟩`, as a
natural map of constructions. -/
def segalLevels (m : ℕ) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    (evaluation (SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) SSet.{u}).obj ((m : ℕ), k) ⟶
      piLevels fun _ : Fin m ↦ (((1 : ℕ), k) : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) where
  app Z :=
    { app := fun l ↦ ↾fun x β ↦
        (Z.map (X := ((m : ℕ), k)) (Y := ((1 : ℕ), k))
          (SegalGamma.segalMorphism m β, 𝟙 k)).app l x
      naturality := fun _ _ φ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
        funext fun β ↦ NatTrans.naturality_apply (Z.map (X := ((m : ℕ), k)) (Y := ((1 : ℕ), k))
          (SegalGamma.segalMorphism m β, 𝟙 k)) φ x }
  naturality Z Z' p := SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    funext fun β ↦ (congrArg (fun q : Z.obj ((m : ℕ), k) ⟶ Z'.obj ((1 : ℕ), k) ↦ q.app l x)
      (p.naturality (X := ((m : ℕ), k)) (Y := ((1 : ℕ), k))
        (SegalGamma.segalMorphism m β, 𝟙 k))).symm

/-- The Segal map at a level is a weak equivalence exactly when the natural map to the product of
levels is one. -/
theorem isWeakEquivalence_segalLevels_iff (m : ℕ) (k : (Fin n → SimplexCategory)ᵒᵖ)
    (Z : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u}) :
    IsWeakEquivalence ((segalLevels m k).app Z) ↔ IsWeakEquivalence (Pi.lift fun β : Fin m ↦
      ((Functor.curry.obj Z).map (SegalGamma.segalMorphism m β)).app k) := by
  have g : ∀ β : Fin m, (segalLevels m k).app Z ≫
      (piSpaceIso fun _ : Fin m ↦ Z.obj ((1 : ℕ), k)).hom ≫ Pi.π _ β =
        ((Functor.curry.obj Z).map (SegalGamma.segalMorphism m β)).app k := fun β ↦
    (congrArg ((segalLevels m k).app Z ≫ ·)
      (Pi.lift_π (piSpace.proj fun _ : Fin m ↦ Z.obj ((1 : ℕ), k)) β)).trans
        (SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)
  have e : (segalLevels m k).app Z ≫ (piSpaceIso fun _ : Fin m ↦ Z.obj ((1 : ℕ), k)).hom =
      Pi.lift fun β : Fin m ↦ ((Functor.curry.obj Z).map (SegalGamma.segalMorphism m β)).app k :=
    Pi.hom_ext _ _ fun β ↦ (Category.assoc _ _ _).trans
      ((g β).trans (Pi.lift_π (fun β : Fin m ↦
        ((Functor.curry.obj Z).map (SegalGamma.segalMorphism m β)).app k) β).symm)
  rw [← e]
  exact ⟨fun h ↦ h.comp (isWeakEquivalence_of_isIso _),
    fun h ↦ IsWeakEquivalence.of_comp_right (isWeakEquivalence_of_isIso _) h⟩

/-- **The n-fold Segal condition descends.** -/
theorem RetractsCountable.isNFoldSegal_curry (hS : RetractsCountable S)
    (hK : ∀ d, SSet.KanComplex (U.obj d)) {m : SegalGamma}
    (h : IsNFoldSegal ((Functor.curry.obj U).obj m)) :
    IsNFoldSegal ((Functor.curry.obj S.diagram).obj m) := by
  refine ⟨fun i k ↦ ⟨fun _ ↦ hS.kanComplex hK _, fun a b ↦ ?_⟩,
    fun i k l ↦ hS.isWeakEquivalence_map hK _ (h.2 i k l)⟩
  refine hS.isHomotopyPullback_map hK (K := (sliceIndex m i k).obj (op ⦋a + b⦌))
    (A := (sliceIndex m i k).obj (op ⦋a⦌)) (B := (sliceIndex m i k).obj (op ⦋b⦌))
    (C := (sliceIndex m i k).obj (op ⦋0⦌))
    (a := (sliceIndex m i k).map (SimplexCategory.subinterval (n := a + b) 0 a (by omega)).op)
    (b := (sliceIndex m i k).map (SimplexCategory.subinterval (n := a + b) a b le_rfl).op)
    (f := (sliceIndex m i k).map (SimplexCategory.const ⦋0⦌ ⦋a⦌ (Fin.last a)).op)
    (g := (sliceIndex m i k).map (SimplexCategory.const ⦋0⦌ ⦋b⦌ 0).op)
    (sliceIndex_map_square m i k a b) ((h.1 i k).2 a b)

/-- **Completeness descends.** -/
theorem RetractsCountable.satisfiesCSS_curry (hS : RetractsCountable S)
    (hK : ∀ d, SSet.KanComplex (U.obj d)) {m : SegalGamma}
    (hm : IsNFoldSegal ((Functor.curry.obj U).obj m)) {i : Fin n}
    (h : SatisfiesCSS ((Functor.curry.obj U).obj m) i) :
    SatisfiesCSS ((Functor.curry.obj S.diagram).obj m) i := fun k ↦ by
  refine ⟨(hS.isNFoldSegal_curry hK hm).1 i (zeroAfter i k), ?_⟩
  let L : (SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u}) ⥤ SimplicialObject SSet.{u} :=
    (Functor.whiskeringLeft _ _ _).obj (sliceIndex m i (zeroAfter i k))
  have hL : ∀ a, IsCountablySupportedSpace (levelAt L a) := fun a ↦
    isCountablySupportedSpace_evaluation.{u} ((sliceIndex m i (zeroAfter i k)).obj a)
  exact (hL (op ⦋0⦌)).isWeakEquivalence_app (isCountablySupportedSpace_invArrows hL)
    (toInvArrows L) hS (hK _) (kanComplex_invSpace fun _ ↦ hK _) (h k).2

/-- **The conditions on the Segal maps descend.** -/
theorem RetractsCountable.isWeakEquivalence_segalMap_curry (hS : RetractsCountable S)
    (hK : ∀ d, SSet.KanComplex (U.obj d)) (m : ℕ) (k : (Fin n → SimplexCategory)ᵒᵖ)
    (h : IsWeakEquivalence (Pi.lift fun β : Fin m ↦
      ((Functor.curry.obj U).map (SegalGamma.segalMorphism m β)).app k)) :
    IsWeakEquivalence (Pi.lift fun β : Fin m ↦
      ((Functor.curry.obj S.diagram).map (SegalGamma.segalMorphism m β)).app k) :=
  (isWeakEquivalence_segalLevels_iff m k S.diagram).1
    ((isCountablySupportedSpace_evaluation _).isWeakEquivalence_app
      (isCountablySupportedSpace_piLevels _) (segalLevels m k) hS (hK _)
      (kanComplex_piLevels _ U fun _ ↦ hK _) ((isWeakEquivalence_segalLevels_iff m k U).2 h))

/-- **Symmetric monoidality descends.** -/
theorem RetractsCountable.isSymmetricMonoidal_curry (hS : RetractsCountable S)
    (hK : ∀ d, SSet.KanComplex (U.obj d)) (h : IsSymmetricMonoidal (Functor.curry.obj U)) :
    IsSymmetricMonoidal (Functor.curry.obj S.diagram) :=
  ⟨fun m ↦ hS.isNFoldSegal_curry hK (h.1 m),
    fun m k ↦ hS.isWeakEquivalence_segalMap_curry hK m k (h.2 m k)⟩

end Diagram

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} {Y : SubDiagram (Functor.uncurry.obj C)}

/-- A retracting subdiagram of a `Γ`-object with Kan levels has Kan levels. -/
theorem RetractsCountable.kanComplex_curried (hY : RetractsCountable Y)
    (hK : ∀ m k, SSet.KanComplex ((C.obj m).obj k)) (m : SegalGamma)
    (k : (Fin n → SimplexCategory)ᵒᵖ) : SSet.KanComplex ((Y.curried.obj m).obj k) :=
  hY.kanComplex (fun d ↦ hK d.1 d.2) (m, k)

/-- **A retracting subdiagram of a symmetric monoidal n-fold Segal space with Kan levels is
one.** -/
theorem RetractsCountable.isSymmetricMonoidal_curried (hY : RetractsCountable Y)
    (hK : ∀ m k, SSet.KanComplex ((C.obj m).obj k)) (h : IsSymmetricMonoidal C) :
    IsSymmetricMonoidal Y.curried :=
  hY.isSymmetricMonoidal_curry (fun d ↦ hK d.1 d.2)
    ((isSymmetricMonoidal_iff_of_levelwise (Functor.currying.unitIso.app C).hom hK
      (fun m k ↦ hK m k) fun _ _ ↦ isWeakEquivalence_of_isIso _).1 h)

/-- **A retracting subdiagram of a symmetric monoidal n-fold Segal space is one**, in positive
dimension, where the Segal conditions make every level a Kan complex. -/
theorem RetractsCountable.isSymmetricMonoidal_curried_of_pos (hY : RetractsCountable Y)
    (hn : 0 < n) (h : IsSymmetricMonoidal C) : IsSymmetricMonoidal Y.curried :=
  hY.isSymmetricMonoidal_curried (fun m k ↦ (h.1 m).1.kanComplex_obj ⟨0, hn⟩ k.unop) h

/-- **A retracting subdiagram of a symmetric monoidal complete n-fold Segal space is one.** -/
theorem RetractsCountable.isSymmetricMonoidalComplete_curried (hY : RetractsCountable Y)
    (h : IsSymmetricMonoidalComplete C) : IsSymmetricMonoidalComplete Y.curried := by
  have hK : ∀ m k, SSet.KanComplex ((C.obj m).obj k) := fun m k ↦ (h.2 m).2.1 k.unop
  refine ⟨hY.isSymmetricMonoidal_curried hK h.1, fun m ↦ ?_⟩
  have hU : IsCompleteNFoldSegal ((Functor.curry.obj (Functor.uncurry.obj C)).obj m) :=
    (isCompleteNFoldSegal_iff_of_isWeakEquivalence ((Functor.currying.unitIso.app C).hom.app m)
      (fun _ ↦ isWeakEquivalence_of_isIso _) (hK m) fun k ↦ hK m k).1 (h.2 m)
  exact ⟨hY.isNFoldSegal_curry (fun d ↦ hK d.1 d.2) hU.1,
    fun k ↦ hY.kanComplex_curried hK m (op k),
    fun i ↦ hY.satisfiesCSS_curry (fun d ↦ hK d.1 d.2) hU.1 (hU.2.2 i)⟩

end CobordismLurie.AnyUniverse
