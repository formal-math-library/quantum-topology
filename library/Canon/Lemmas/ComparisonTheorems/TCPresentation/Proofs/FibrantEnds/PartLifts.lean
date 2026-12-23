import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.FibrantEnds.EquivalenceLifts
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.FibrantEnds.ZeroMembership
import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.CoreFibre

/-!
# Lifts of equivalences of algebras along restriction to a part

Equivalences of algebras in a row of a bicategory lift along restriction to any part of their
domain.

## Main definitions and results

* `ComparisonTheorems.TCPresentation.partSections`
* `ComparisonTheorems.TCPresentation.liftsEquivalences_restrictPart`
-/

universe w v u

open CategoryTheory Simplicial MonoidalCategory Opposite InfinityCat HigherCat HigherCat.Bridge
open CartesianMonoidalCategory (fst snd lift)
open Checks.MoritaMapping
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

noncomputable section

namespace ComparisonTheorems.TCPresentation

section

variable {n m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}} {k : SegalGamma} (h : KeepsAlgebras π n k)
  {I : Fin n → SimplexCategory} (A : (algDomain.{u} k I).Subcomplex)

/-- The sections of a row over a part of the domain of its algebras that are constant in the
direction of the row. -/
abbrev partSections (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}) (A : (algDomain.{u} k I).Subcomplex)
    (l : Fin m → SimplexCategory) : ((ihom (A : SSet.{u})).obj (𝒱.obj (op l))).Subcomplex :=
  fullSections (π.app (op l) : 𝒱.obj (op l) ⟶ NFin.{u}) (A.ι ≫ algBase k I)
    (Set.range (((ihom (A : SSet.{u})).map (𝒱.map (toZero l).op)).app (op ⦋0⦌)))

include h in
/-- Algebras of a row restrict to sections over a part that are constant in the direction of the
row. -/
theorem pre_mem_range_toZero {l : Fin m → SimplexCategory}
    {x : ((ihom (algDomain k I)).obj (𝒱.obj (op l))) _⦋0⦌}
    (hx : x ∈ ((rowImage π n k I l).image (toRow 𝒱 k I l)).obj (op ⦋0⦌)) :
    ((MonoidalClosed.pre A.ι).app (𝒱.obj (op l))).app _ x ∈
      Set.range (((ihom (A : SSet.{u})).map (𝒱.map (toZero l).op)).app (op ⦋0⦌)) := by
  obtain ⟨c, rfl⟩ := exists_map_toZero_eq h hx
  exact ⟨((MonoidalClosed.pre A.ι).app _).app _ c.1, congrArg (fun t => t.app (op ⦋0⦌) c.1)
    ((MonoidalClosed.pre A.ι).naturality (𝒱.map (toZero l).op)).symm⟩

/-- Restriction of the algebras of a row to a part of their domain. -/
def restrictPart (l : Fin m → SimplexCategory) :
    (rowSections π k I l : SSet.{u}) ⟶ (partSections π A l : SSet.{u}) :=
  SectionKan.restrict (q := (π.app (op l) : 𝒱.obj (op l) ⟶ NFin.{u})) A.ι rfl
    fun _ hx _ => pre_mem_range_toZero h A hx

/-- Restriction to a part is precomposition with its inclusion. -/
theorem restrictPart_ι (l : Fin m → SimplexCategory) :
    restrictPart h A l ≫ (partSections π A l).ι =
      (rowSections π k I l).ι ≫ (MonoidalClosed.pre A.ι).app _ :=
  SectionKan.restrict_ι _ _ _

variable {l l' : Fin m → SimplexCategory} (w : l ⟶ l')

/-- Maps of rows take sections over a part to such sections. -/
theorem range_part_map_le : Subcomplex.range ((partSections π A l').ι ≫
    (ihom (A : SSet.{u})).map (𝒱.map w.op)) ≤ partSections π A l := by
  have hπ : 𝒱.map w.op ≫ (π.app (op l) : 𝒱.obj (op l) ⟶ NFin.{u}) = π.app (op l') :=
    (π.naturality w.op).trans (Category.comp_id _)
  refine le_inf (range_le_fibre _ _ _ ?_) (range_le_fullSubcomplex _ fun x => ?_)
  · rw [Category.assoc, ← Functor.map_comp, hπ,
      ← Subcomplex.homOfLE_ι (inf_le_left : partSections π A l' ≤ InfinityCat.sections _ _),
      Category.assoc, fibre_ι_comp, comp_const]
    rfl
  · obtain ⟨c, hc⟩ := (vertex_mem_fullSubcomplex_iff _).1 x.2.2
    have e : toZero l = w ≫ toZero l' := funext fun _ => SimplexCategory.isTerminalZero.hom_ext _ _
    refine ⟨c, ?_⟩
    rw [e, op_comp, Functor.map_comp, Functor.map_comp]
    exact congrArg (((ihom (A : SSet.{u})).map (𝒱.map w.op)).app _) hc

/-- The map of the sections over a part given by a map of rows. -/
def partMap : (partSections π A l' : SSet.{u}) ⟶ (partSections π A l : SSet.{u}) :=
  Subcomplex.lift _ (range_part_map_le A w)

/-- On the sections over a part, a map of rows is composition with the map between the rows. -/
theorem partMap_ι : partMap A w ≫ (partSections π A l).ι =
    (partSections π A l').ι ≫ (ihom (A : SSet.{u})).map (𝒱.map w.op) :=
  Subcomplex.lift_ι _ _

variable (𝒱) in
/-- The start of a constant chain of a row. -/
theorem map_toZero_fromZero (l : Fin m → SimplexCategory) :
    𝒱.map (toZero l).op ≫ 𝒱.map (fromZero l).op = 𝟙 _ := by
  rw [← Functor.map_comp, ← op_comp, fromZero_toZero, op_id, CategoryTheory.Functor.map_id]

/-- Sections over a part that are constant in the direction of the row are determined by their
starts. -/
theorem partMap_toZero_fromZero (l : Fin m → SimplexCategory)
    (x : (partSections π A l : SSet.{u}) _⦋0⦌) :
    (partMap A (toZero l)).app _ ((partMap A (fromZero l)).app _ x) = x := by
  obtain ⟨c, hc⟩ := (vertex_mem_fullSubcomplex_iff _).1 x.2.2
  have e := congrArg (fun t => ((ihom (A : SSet.{u})).map (t ≫ 𝒱.map (toZero l).op)).app _ c)
    (map_toZero_fromZero 𝒱 l)
  rw [Category.id_comp, Functor.map_comp, Functor.map_comp] at e
  refine Subtype.ext (Eq.trans ?_ (e.trans hc))
  exact congrArg (fun y => ((ihom (A : SSet.{u})).map (𝒱.map (toZero l).op)).app _
    (((ihom (A : SSet.{u})).map (𝒱.map (fromZero l).op)).app _ y)) hc.symm

/-- Restriction to a part commutes with maps of rows. -/
theorem restrictPart_partMap :
    restrictPart h A l' ≫ partMap A w = rowSectionsMap h (𝟙 I) w ≫ restrictPart h A l := by
  rw [← cancel_mono (partSections π A l).ι, Category.assoc, Category.assoc, partMap_ι,
    restrictPart_ι, ← Category.assoc, restrictPart_ι, ← Category.assoc, rowSectionsMap_ι,
    rowMap_id_left, Category.assoc, Category.assoc, (MonoidalClosed.pre A.ι).naturality]

/-- Equivalences of algebras of the row at `(0, …, 0)` lift along restriction to any part. -/
theorem liftsEquivalences_restrictPart_zero (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l)) :
    LiftsEquivalences (restrictPart h A (zeroIndex m)) := by
  have : InnerFibration (π.app (op (zeroIndex m)) : 𝒱.obj (op (zeroIndex m)) ⟶ NFin.{u}) :=
    (hπ _).1.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory (rowSections π k I (zeroIndex m) : SSet.{u}) :=
    SectionKan.quasicategory_fullSections _ _ _
  have : Quasicategory (partSections π A (zeroIndex m) : SSet.{u}) :=
    SectionKan.quasicategory_fullSections _ _ _
  intro x e hx he
  obtain ⟨y, s, hs, hse⟩ := FieldTheoryResults.DefectTriple.exists_invertible_lift
    (S := NFin.{u}) (q := π.app (op (zeroIndex m))) A.ι rfl
    (fun _ hx _ => pre_mem_range_toZero h A hx)
    (fun _ _ hxy hx => mem_of_areNaturallyEquivalentOver hπ hxy hx) x (Edge.mk e hx rfl)
    (isInvertibleEdge_of_edge_eq (f := Edge.mk' e) rfl
      ((isInvertibleEdge_iff_isEquivalenceEdge (Edge.mk' e)).2 he))
  exact ⟨s.edge, s.src_eq, hse, (isInvertibleEdge_iff_isEquivalenceEdge _).1
    (isInvertibleEdge_of_edge_eq (f := s) rfl hs)⟩

end

section Rows

variable {B : Type u} [Bicategory.{w, v} B] {n : ℕ}
  {π : rows B ⟶ (Functor.const _).obj NFin.{max u v w}} {k : SegalGamma}
  (h : KeepsAlgebras π n k) {I : Fin n → SimplexCategory}
  (A : (algDomain.{max u v w} k I).Subcomplex) (l : Fin 1 → SimplexCategory)

/-- Equivalences of algebras in a row of a bicategory lift along restriction to any part of their
domain. -/
theorem liftsEquivalences_restrictPart (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l)) :
    LiftsEquivalences (restrictPart h A l) := by
  have : ∀ l, InnerFibration (π.app (op l) : (rows B).obj (op l) ⟶ NFin.{max u v w}) :=
    fun l => (hπ (op l)).1.1
  have hS : ∀ l, Quasicategory (rowSections π k I l : SSet) :=
    fun l => SectionKan.quasicategory_fullSections _ _ _
  have hT : ∀ l, Quasicategory (partSections π A l : SSet) :=
    fun l => SectionKan.quasicategory_fullSections _ _ _
  have : InnerFibration (restrictPart h A l) :=
    FieldTheoryResults.DefectTriple.innerFibration_restrict _ _ _
  refine liftsEquivalences_of_start (restrictPart_partMap h A (fromZero l)).symm
    (rlp_coreMap_start h) (determinesEquivalences_of_rlp ?_)
    (liftsEquivalences_restrictPart_zero h A hπ) fun b x' hx => ?_
  · exact rlp_coreMap_of_start (fun _ => id) (partMap_ι A (fromZero l)) (partMap_ι A (toZero l))
  · refine ⟨(rowSectionsMap h (𝟙 I) (toZero l)).app _ x', ?_, ?_⟩
    · exact congrArg (fun t => t.app (op ⦋0⦌) x') (rowSectionsMap_toZero_fromZero h l)
    · exact (congrArg (fun t => t.app (op ⦋0⦌) x') (restrictPart_partMap h A (toZero l))).symm.trans
        ((congrArg ((partMap A (toZero l)).app _) hx).trans (partMap_toZero_fromZero A l b))

end Rows

end ComparisonTheorems.TCPresentation
