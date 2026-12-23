import Canon.Lemmas.DerivedGeometry.SimplicialModules.FreeSheaves
import Canon.Lemmas.DerivedGeometry.SimplicialModules.QCohMonoidal
import Canon.Lemmas.InfinityCat.CoreflectionCoCartesian
import Canon.Lemmas.InfinityCat.Limits.StronglyFinalOp
import Canon.Lemmas.InfinityCat.UnitVertexUnique

/-!
# The zero sheaf is no unit and the structure sheaf is not terminal

Evaluated at a simplicial point, free sheaves are the free modules over its algebra.  On the
spectrum of a constant nonzero algebra, total homology then separates the structure sheaf from
the zero sheaf and its identity from its zero endomorphism.

## Main results

* `DerivedGeometry.SimplicialModuleTuple.not_isUnitVertex_zeroSheaf`.
* `DerivedGeometry.SimplicialModuleTuple.not_isHomTerminal_structureSheaf`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  InfinityCat.RelativeLocalization
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace DerivedGeometry.SimplicialModuleTuple

variable {k : Type u} [CommRing k]

/-- The free tuple on one set over an algebra, in the fibre over one position. -/
abbrev freeObj (σ : Type u) (B : SimplicialObject (CommAlgCat.{u} k)) :
    (base k).Fiber (B, FinPtd.of.{u + 1} 1) :=
  ⟨(freeTuples fun _ : Fin 1 => σ).obj B, rfl⟩

/-- The free tuple on one set, as a vertex of the nerve of the fibre. -/
abbrev freeVertex (σ : Type u) (B : SimplicialObject (CommAlgCat.{u} k)) :
    (nerve ((base k).Fiber (B, FinPtd.of.{u + 1} 1)) : SSet.{u + 1}) _⦋0⦌ :=
  nerveEquiv.symm (freeObj σ B)

/-- The generator of the unit at level zero and nothing elsewhere. -/
def generatorFamily (A : CommAlgCat.{u} k) (p : ℕ) :
    (freeModule A PUnit.{u + 1}).toDGModule.carrier :=
  Nat.casesOn p ((freeModule A PUnit.{u + 1}).gen PUnit.unit).val fun _ => 0

/-- The generator of the unit over a constant algebra, as a chain of degree zero. -/
def generatorChain (A : CommAlgCat.{u} k) :
    ((freeObj PUnit.{u + 1} ((Functor.const SimplexCategoryᵒᵖ).obj A)).1).TotalChain
      (fibrePos (freeObj PUnit.{u + 1} ((Functor.const SimplexCategoryᵒᵖ).obj A)) 0) 0 :=
  ⟨generatorFamily A, fun p => by
      cases p with
      | zero => exact ((freeModule A PUnit.{u + 1}).gen PUnit.unit).mem
      | succ q => exact zero_mem _,
    1, fun p hp => by
      obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
      rfl⟩

/-- The value of a map of free modules at one slot. -/
theorem single_freeModuleTuples {A B : CommAlgCat.{u} k} (φ : A ⟶ B) (σ : Type u) (j : Fin 1)
    (n : ℤ) (v : (freeModule A σ).toDGModule.carrier)
    (hv : v ∈ (freeModule A σ).toDGModule.deg n) :
    (((freeModuleTuples fun _ : Fin 1 => σ).map φ).maps j).single j n v hv =
      coefficientMap φ σ v := by
  simp [MultilinearMap.single, freeModuleTuples, MultilinearMap.ofSemilinear]

/-- A signed sum of zeros is zero. -/
theorem signed_sum_zero {G : Type u} [AddCommGroup G] {m : ℕ} (f : Fin m → G) (d : G) (c : ℤ)
    (h : ∀ i, f i = 0) (hd : d = 0) :
    (∑ i : Fin m, ((-1 : ℤ) ^ (i : ℕ)) • f i) + c • d = 0 := by
  simp [h, hd]

/-- An alternating sum of two equal terms cancels. -/
theorem signed_sum_two {G : Type u} [AddCommGroup G] (f : Fin 2 → G) (d v : G)
    (h : ∀ i, f i = v) (hd : d = 0) :
    (∑ i : Fin 2, ((-1 : ℤ) ^ (i : ℕ)) • f i) + ((-1 : ℤ) ^ 0) • d = 0 := by
  simp [Fin.sum_univ_two, h, hd]

/-- The generator is a cycle. -/
theorem generatorChain_boundary (A : CommAlgCat.{u} k) (p : ℕ) :
    (generatorChain A).boundary p = 0 :=
  signed_sum_zero (G := (freeModule A PUnit.{u + 1}).toDGModule.carrier) _ _ _
    (fun _ => (single_freeModuleTuples (𝟙 A) PUnit.{u + 1} _ _ _ _).trans (map_zero _))
    (freeModule_d A _)

/-- Over a nonzero constant algebra the generator is no boundary. -/
theorem generatorChain_ne_boundary (A : CommAlgCat.{u} k) [Nontrivial A]
    (w : ((freeObj PUnit.{u + 1} ((Functor.const SimplexCategoryᵒᵖ).obj A)).1).TotalChain
      (fibrePos (freeObj PUnit.{u + 1} ((Functor.const SimplexCategoryᵒᵖ).obj A)) 0) (0 + 1)) :
    ∃ p, w.boundary p ≠ (generatorChain A).1 p := by
  refine ⟨0, fun h => ?_⟩
  have h0 : w.boundary 0 = 0 :=
    signed_sum_two (G := (freeModule A PUnit.{u + 1}).toDGModule.carrier) _ _ (w.1 1 :)
      (fun i => (single_freeModuleTuples (𝟙 A) PUnit.{u + 1} _ _ _ _).trans
        (Finsupp.ext fun _ => rfl))
      (freeModule_d A _)
  exact Finsupp.single_ne_zero.2 (one_ne_zero (α := A))
    ((h0.symm.trans h).symm : (Finsupp.single PUnit.unit 1 : PUnit.{u + 1} →₀ A) = 0)

/-- The free sheaf on a set. -/
def freeSheaf (σ : Type u) (Y : Prestack k) : (Prestack.QC Y : SSet.{u + 1}) _⦋0⦌ :=
  ⟨SSet.yonedaEquiv (freeSheaves (fun _ : Fin 1 => σ) Y),
    (vertex_mem_fibre_iff _ _ _).2 ((SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (freeSheaves_proj _ Y)).trans (SSet.yonedaEquiv_const _)))⟩

variable {Y : Prestack k} (y : (Prestack.simplicialPointsOf Y : SSet.{u + 1}) _⦋0⦌)
  {B : SimplicialObject (CommAlgCat.{u} k)}
  (hy : (Prestack.simplicialPointsOf.algebra Y).app _ y = nerveEquiv.symm B)

/-- Evaluation at a simplicial point, to the modules over its algebra. -/
def evalFibre : (Prestack.QC Y : SSet.{u + 1}) ⟶
    (fibre (simplicialModuleFamilyProj k) (fibreVertex B) : SSet.{u + 1}) :=
  Subcomplex.lift ((Prestack.QC Y).ι ≫ coCartesianSectionsEval (simplicialModuleFamilyProj k)
      (Prestack.simplicialPointsOf.algebra Y ▷ NFin.{u + 1}) y) <|
    range_le_fibre _ _ _ <| by
      refine (Category.assoc _ _ _).trans ((congrArg ((Prestack.QC Y).ι ≫ ·)
        (coCartesianSectionsEval_comp _ _ y)).trans ?_)
      have e : lift (SSet.const y) (Prestack.qcProj Y) ≫
          Prestack.simplicialPointsOf.algebra Y ▷ NFin.{u + 1} =
          lift (SSet.const (nerveEquiv.symm B)) (Prestack.qcProj Y) := by
        rw [lift_whiskerRight, SSet.const_comp, hy]
      refine (congrArg ((Prestack.QC Y).ι ≫ ·) e).trans ?_
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_fst _ _)).trans
          ((comp_const _ _).trans (Eq.trans ?_ (const_comp _ _).symm)))
        exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
      · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_snd _ _)).trans
          (Eq.trans ?_ (const_comp _ _).symm))
        refine (fibre_ι_comp _ _).trans ?_
        exact congrArg SSet.const (ComposableArrows.ext₀ rfl)

theorem evalFibre_freeSheaf (σ : Type u) :
    (evalFibre y hy).app _ (freeSheaf σ Y) =
      (fibreUnit B).app _ (freeVertex σ B) := by
  refine Subtype.ext ?_
  let h := freeSheaves (fun _ : Fin 1 => σ) Y
  change (coCartesianSectionsEval (simplicialModuleFamilyProj k)
      (Prestack.simplicialPointsOf.algebra Y ▷ NFin.{u + 1}) y).app _ (SSet.yonedaEquiv h) =
    (nerveMap Functor.Fiber.fiberInclusion ≫
      relativeLocalization.unit (proj k) (quasiIsoEdges k)).app _ (freeVertex σ B)
  refine (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
      ((comp_lift_const_assoc y h _).trans (congrArg (_ ≫ ·)
        (MonoidalClosed.uncurry_natural_left _ _).symm))).trans ?_)
  refine (congrArg (fun m => SSet.yonedaEquiv (lift (SSet.const y) (𝟙 _) ≫ m))
    (exists_freeSheaves (fun _ : Fin 1 => σ) Y).choose_spec.1).trans ?_
  refine (congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (lift_fst _ _)))).trans ?_
  rw [SSet.const_comp]
  refine (SSet.yonedaEquiv_const _).trans ?_
  change (freeSection fun _ : Fin 1 => σ).app _
    ((Prestack.simplicialPointsOf.algebra Y).app _ y) = _
  rw [hy]
  exact congrArg ((relativeLocalization.unit (proj k) (quasiIsoEdges k)).app (op ⦋0⦌))
    (ComposableArrows.ext₀ rfl)

include hy

/-- **The zero sheaf is no unit**, when some point has a nonzero constant algebra. -/
theorem not_isUnitVertex_zeroSheaf {A : CommAlgCat.{u} k} [Nontrivial A]
    (hB : B = (Functor.const SimplexCategoryᵒᵖ).obj A) :
    ¬ IsUnitVertex (Prestack.qcProj Y) (freeSheaf PEmpty.{u + 1} Y).1 := by
  subst hB
  intro h
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have : IsIso (nerveBase k) := isIso_lift_nerveMap_fst_nerveSnd
  have := quasicategory_of_iso (asIso (nerveBase k))
  obtain ⟨e⟩ := IsUnitVertex.nonempty_iso (Prestack.isSymmetricMonoidal_qcProj hq Y)
    (x := freeSheaf PUnit.{u + 1} Y) (isUnitVertex_freeSheaves Y) h
  refine not_nonempty_iso_fibreUnit (Y := freeObj PEmpty.{u + 1} _) (generatorChain A)
    (generatorChain_boundary A) (generatorChain_ne_boundary A)
    (fun p => subsingleton_freeModule A PEmpty.{u + 1}) ⟨?_⟩
  have hobj : ∀ σ : Type u,
      (mapHomotopyCategory ((truncation 2).map (evalFibre y hy))).obj
          (hoObj (freeSheaf σ Y)) =
        (fibreHo ((Functor.const SimplexCategoryᵒᵖ).obj A)).obj
          (HomotopyCategory.mk (freeVertex σ ((Functor.const SimplexCategoryᵒᵖ).obj A))) :=
    fun σ => congrArg hoObj (evalFibre_freeSheaf y hy σ)
  exact eqToIso (hobj _).symm ≪≫
    (mapHomotopyCategory ((truncation 2).map (evalFibre y hy))).mapIso e ≪≫ eqToIso (hobj _)

/-- **The structure sheaf is not terminal**, when some point has a nonzero constant algebra: its
identity and its zero endomorphism differ. -/
theorem not_isHomTerminal_structureSheaf {A : CommAlgCat.{u} k} [Nontrivial A]
    (hB : B = (Functor.const SimplexCategoryᵒᵖ).obj A) :
    ¬ IsHomTerminal (Prestack.QC Y : SSet.{u + 1}) (freeSheaf PUnit.{u + 1} Y) := by
  subst hB
  intro h
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have : IsIso (nerveBase k) := isIso_lift_nerveMap_fst_nerveSnd
  have := quasicategory_of_iso (asIso (nerveBase k))
  have hp := (Prestack.isSymmetricMonoidal_qcProj hq Y).isCoCartesianFibration.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (Prestack.QC Y : SSet.{u + 1}) :=
    quasicategory_fibre (Prestack.qcProj Y) _
  have := hq.1.1
  have hX := quasicategory_fibre (simplicialModuleFamilyProj k)
    (fibreVertex ((Functor.const SimplexCategoryᵒᵖ).obj A))
  let ι : Fin 1 → Type u := fun _ => PUnit.{u + 1}
  obtain ⟨e, he, he₁, he₀, hev⟩ := exists_edge_freeSheaves (zeroEnd (k := k) ι)
    (𝟙 (FinPtd.of.{u + 1} 1)) rfl (fun _ => rfl) Y
  let O := freeSheaf PUnit.{u + 1} Y
  have hmem : e ∈ (Prestack.QC Y).obj (op ⦋1⦌) :=
    (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.σ 0,
      (he.trans (congrArg Edge.edge (nerve.edgeMk_id _))).symm⟩
  let ε : Edge O O := Edge.mk ⟨e, hmem⟩ (Subtype.ext he₁) (Subtype.ext he₀)
  obtain ⟨c⟩ := ((isStronglyFinal_iff_isHomTerminal O).2 h).nonempty_compStruct ε (Edge.id O)
    (Edge.id O)
  have hε : HomotopyCategory.homMk ε.toTruncated =
      𝟙 (HomotopyCategory.mk (V := (truncation 2).obj (Prestack.QC Y : SSet.{u + 1})) O) := by
    have := HomotopyCategory.homMk_comp_homMk c.toTruncated
    exact (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·)
      (HomotopyCategory.homMk_id _).symm).trans (this.trans (HomotopyCategory.homMk_id _)))
  let X := freeObj PUnit.{u + 1} ((Functor.const SimplexCategoryᵒᵖ).obj A)
  let f : X ⟶ X := ⟨(zeroEnd (k := k) ι).app _, by
    have := IsHomLift.map (base k) ((zeroEnd (k := k) ι).app ((Functor.const _).obj A))
    exact this⟩
  refine homMk_fibreUnit_ne_id (generatorChain A) (generatorChain_boundary A)
    (generatorChain_ne_boundary A) f (fun p => rfl) ?_
  have hedge : ((ε.map (evalFibre y hy)).ofEq (evalFibre_freeSheaf y hy _)
      (evalFibre_freeSheaf y hy _)).edge = ((nerve.edgeMk f).map (fibreUnit _)).edge := by
    refine Subtype.ext ((hev y _ hy).trans ?_)
    exact (congrArg ((relativeLocalization.unit (proj k) (quasiIsoEdges k)).app (op ⦋1⦌))
      (nerveMap_app_mk₁ (F := Functor.Fiber.fiberInclusion) f)).symm
  have key : ∀ {a b : (fibre (simplicialModuleFamilyProj k)
      (fibreVertex ((Functor.const SimplexCategoryᵒᵖ).obj A)) : SSet.{u + 1}) _⦋0⦌}
      (hab : a = b) (d : Edge a a) (d' : Edge b b), d.edge = d'.edge →
      HomotopyCategory.homMk d.toTruncated = 𝟙 _ →
      HomotopyCategory.homMk d'.toTruncated = 𝟙 _ := by
    rintro a _ rfl d d' hd h
    rwa [← Edge.ext hd]
  refine (Truncated.mapHomotopyCategory_homMk _ _).trans ?_
  refine key (evalFibre_freeSheaf y hy _) (ε.map (evalFibre y hy)) _ ?_ ?_
  · exact hedge
  · exact (Truncated.mapHomotopyCategory_homMk _ _).symm.trans
      ((congrArg (mapHomotopyCategory ((truncation 2).map (evalFibre y hy))).map hε).trans
        (CategoryTheory.Functor.map_id _ _))

end DerivedGeometry.SimplicialModuleTuple

end
