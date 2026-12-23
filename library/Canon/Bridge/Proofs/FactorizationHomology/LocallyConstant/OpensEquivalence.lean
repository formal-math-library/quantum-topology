import Canon.Bridge.Proofs.Export.Higher.QuasicategoryEdges
import Canon.Bridge.Proofs.FactorizationHomology.BoxSlices.Families
import Canon.Bridge.Proofs.FactorizationHomology.BoxesIn.DiscLevels
import Canon.Bridge.Proofs.FactorizationHomology.LocallyConstant.CubesEquivalence
import Canon.Bridge.Proofs.InfinityCat.NervePart
import Canon.Bridge.Proofs.InfinityCat.RestrictionEquivalence

/-!
# Locally constant factorization algebras as algebras over families of boxes

The nerve of families of boxes is the part of the nerve of families of opens on the box vertices.
A family of algebras over boxes that invert renumberings extends, with the algebras as parameter,
to a family of locally constant factorization algebras, and such families are determined on
boxes.  So restriction is an equivalence between the two ∞-categories.

See more: Lurie, *Higher algebra*, Theorem 5.5.2.5; *Higher topos theory*, Proposition 4.3.2.15.

## Main results

* `FactorizationHomology.boxTuplesIso`: families of boxes as the part on box vertices.
* `FactorizationHomology.areNaturallyEquivalentOver_of_boxes`
* `FactorizationHomology.exists_isEquivalence_restriction_opens`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite TopologicalSpace
open InfinityCat InfinityCat.Rectification
open HomologyTheories (atVertex)

noncomputable section

namespace FactorizationHomology

variable {n : ℕ}

/-- Families of boxes as the part of the families of opens on box vertices. -/
def boxTuplesIso (n : ℕ) : boxTuples.{u} n ≅ boxPart.{u} (Set.univ : Set (RnBox n)) :=
  nervePartIso (BoxTuple.toOpenFam.{u} n) (P := {v | IsBoxVertex Set.univ v})
    (fun _ => ⟨fun ⟨s, h⟩ => ⟨s.obj, h⟩, fun ⟨s, h⟩ => ⟨⟨s, fun _ => trivial⟩, h⟩⟩)
    BoxTuple.injective_toOpenFam_obj ≪≫
      Subcomplex.eqToIso (Export.Higher.fullSubcomplex_eq _ _)

/-- A selection of boxes is an inert edge of families of boxes. -/
theorem isInertEdgeOver_boxTuplesEdge {U V : BoxTuple n} (f : U ⟶ V)
    (hf : BoxTuple.IsSelection f) :
    IsInertEdgeOver (boxTuplesProj.{u} n) (boxTuplesEdge f) := by
  refine ⟨hf.1, ?_⟩
  have hf' : ∀ b : Fin V.card, ∃! a : Fin U.card, f.1 a = some b := hf.1
  choose i hi _ using hf'
  rw [BoxTuple.boxTuplesProj_eq]
  exact isCoCartesianEdge_uliftFunctor _
    (BoxTuple.isCoCartesianEdge_of_keeps f i hi fun j => (hf.2 _ j (hi j)).symm)

/-- The edge of a morphism of boxes in the part on boxes. -/
theorem boxTuplesIso_inv_selectionEdge
    {U V : (BoxTuple.allIn (Set.univ : Set (RnBox n))).FullSubcategory} (f : U ⟶ V) :
    (boxTuplesIso n).inv.app _ (selectionEdge.{u} f) = boxTuplesEdge f.hom := by
  have h : selectionEdge.{u} f = (boxTuplesIso n).hom.app _ (boxTuplesEdge f.hom) :=
    Subtype.ext (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm)
  rw [h]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (boxTuplesIso n).hom_inv_id _) _

/-- All boxes form a basis. -/
theorem isBoxBasis_univ : IsBoxBasis (Set.univ : Set (RnBox n)) where
  lower := isLowerSet_univ
  exists_mem x :=
    have ⟨c, h, _⟩ := RnBox.exists_mem_subset isOpen_univ (Set.mem_univ x)
    ⟨c, trivial, h ▸ c.center_mem⟩

/-- Without flats an inclusion of discs is a weak equivalence of levels. -/
theorem isWeakEquivalence_level_of_homeomorph (S : Fin n → Finset ℝ) {U V : Opens (Fin n → ℝ)}
    (h : U ≤ V) (eU : U ≃ₜ (Fin n → ℝ)) (eV : V ≃ₜ (Fin n → ℝ)) (k : ℕ) :
    Canon.IsWeakEquivalence (BoxesInOne.levelMap S ∅ Set.univ h k) := by
  have key {V : Opens (Fin n → ℝ)} (e : V ≃ₜ (Fin n → ℝ)) {p : Fin n → ℝ} (hp : p ∈ V) :
      ConicalScaling S ∅ V p :=
    .ofConvex (e.trans (Homeomorph.Set.univ _).symm) convex_univ hp fun _ _ _ _ _ _ h => h.elim
  exact (key eU (eU.symm 0).2).isWeakEquivalence_level isBoxBasis_univ (fun _ _ _ h => h.elim)
    (key eV (h (eU.symm 0).2)) h U.isOpen V.isOpen k

variable {C : SymmetricMonoidalInfinityCategory.{u + 1}}
  {F F' : nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) ⟶ C.total}
  (hF : IsLocallyConstantFactorizationAlgebra n C F)

include hF

/-- Locally constant factorization algebras send the renumberings of boxes to coCartesian edges. -/
theorem isCoCartesianEdge_selectionEdge_of_isLocallyConstant
    {U V : (BoxTuple.allIn (Set.univ : Set (RnBox n))).FullSubcategory} (f : U ⟶ V)
    (hf : BoxTuple.reindexing f.hom) : IsCoCartesianEdge C.proj (F.app _ (selectionEdge f).1) :=
  isCoCartesianEdge_selectionEdge_of_reindexing hF.1.1 f hf fun _ _ _ => hF.2 _ _ _
    (RnBox.nonempty_openSet_homeomorph _) (RnBox.nonempty_openSet_homeomorph _)

/-- **Locally constant factorization algebras on `ℝⁿ` are determined by their values on families of
boxes.** -/
theorem areNaturallyEquivalentOver_of_boxes (hC : IsGood C.proj) (hF' : IsFactorizationAlgebra C F')
    (h : AreNaturallyEquivalentOver C.proj (boxTupleToOpens n ≫ F) (boxTupleToOpens n ≫ F')) :
    AreNaturallyEquivalentOver C.proj F F' :=
  areNaturallyEquivalentOver_of_boxPartι (boxTuplesIso n) (S := fun _ => ∅) (𝒯 := ∅) hC
    isBoxBasis_univ (fun _ _ _ h => h.elim) hF.1 hF'
    (fun _ _ f hf => isCoCartesianEdge_selectionEdge_of_isLocallyConstant hF f hf.1) h

omit hF

/-- **Locally constant factorization algebras on `ℝⁿ` are algebras over families of boxes.**
Restriction is an equivalence to the algebras over families of boxes that invert the
renumberings. -/
theorem exists_isEquivalence_restriction_opens (n : ℕ)
    (C : SymmetricMonoidalInfinityCategory.{u + 1}) (hC : IsGood C.proj) :
    ∃ R : (locallyConstantFactorizationAlgebras (ULift.{u + 1} (Fin n → ℝ)) n C :
          SSet.{u + 1}) ⟶ (boxTupleAlgebras n C : SSet.{u + 1}),
      R ≫ (boxTupleAlgebras n C).ι = (locallyConstantFactorizationAlgebras _ n C).ι ≫
        (pre (boxTupleToOpens.{u + 1} n)).app C.total ∧ IsEquivalence R := by
  let q : C.total ⟶ nerve FinPtd.{u + 1} := C.proj
  have hin : InnerFibration q := C.isSymmetricMonoidal.isCoCartesianFibration.1
  have : InnerFibration C.proj := hin
  have : Quasicategory C.total := SSet.quasicategory_of_innerFibration q
  let p : nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) ⟶ nerve FinPtd.{u + 1} := OpenFam.proj _
  let P : Set (((ihom (nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))))).obj C.total) _⦋0⦌) :=
    {x | IsOperadMap (OpenFam.proj _) C.proj ((homVertexEquiv _ C.total).symm x)} ∩
      {x | IsLocallyConstantFactorizationAlgebra n C ((homVertexEquiv _ C.total).symm x)}
  let Q : Set (((ihom (boxTuples.{u + 1} n)).obj C.total) _⦋0⦌) :=
    {x | IsOperadMap (boxTuplesProj n) C.proj ((homVertexEquiv _ C.total).symm x)} ∩
      {x | ∀ ⦃U V : BoxTuple n⦄ (f : U ⟶ V), BoxTuple.reindexing f →
        IsInvertibleEdge (Edge.mk' (((homVertexEquiv _ C.total).symm x).app _ (boxTuplesEdge f)))}
  have hM : locallyConstantFactorizationAlgebras (ULift.{u + 1} (Fin n → ℝ)) n C =
      fibre ((ihom _).map q) (homVertexEquiv _ _ p) ⊓ InfinityCat.fullSubcomplex _ P := by
    rw [locallyConstantFactorizationAlgebras, InfinityCat.operadAlgebras, inf_assoc,
      fullSubcomplex_inf]
    rfl
  have hT : boxTupleAlgebras n C = fibre ((ihom (boxTuples.{u + 1} n)).map q)
      (homVertexEquiv _ _ (boxTupleToOpens.{u + 1} n ≫ p)) ⊓
        InfinityCat.fullSubcomplex _ Q := by
    rw [boxTupleAlgebras, InfinityCat.operadAlgebras, inf_assoc, fullSubcomplex_inf]
    rfl
  rw [hM, hT]
  set T := fibre ((ihom (boxTuples.{u + 1} n)).map q)
    (homVertexEquiv _ _ (boxTupleToOpens.{u + 1} n ≫ p)) ⊓ InfinityCat.fullSubcomplex _ Q
  have : Quasicategory (T : SSet.{u + 1}) := quasicategory_inf_fullSubcomplex _ _
  have hTι : T.ι ≫ (ihom (boxTuples.{u + 1} n)).map q =
      SSet.const (homVertexEquiv _ _ (boxTupleToOpens.{u + 1} n ≫ p)) := by
    change (Subcomplex.homOfLE inf_le_left ≫ (fibre _ _).ι) ≫ _ = _
    rw [Category.assoc, fibre_ι_comp, SSet.comp_const]
  have hTq : uncurry T.ι ≫ q = fst _ _ ≫ boxTupleToOpens.{u + 1} n ≫ p := by
    rw [← uncurry_natural_right, hTι, ← HomologyTheories.curry_fst_comp, uncurry_curry]
  have hvT : ∀ c : (T : SSet.{u + 1}) _⦋0⦌,
      IsOperadMap (boxTuplesProj n) C.proj (atVertex c ≫ uncurry T.ι) ∧
        ∀ ⦃U V : BoxTuple n⦄ (f : U ⟶ V), BoxTuple.reindexing f →
          IsInvertibleEdge (Edge.mk' ((atVertex c ≫ uncurry T.ι).app _ (boxTuplesEdge f))) :=
    fun c => by
      rw [← homVertexEquiv_symm_app_eq_lift_comp_uncurry]
      exact (vertex_mem_fullSubcomplex_iff _).1 c.2.2
  obtain ⟨G, hGq, hG, hres⟩ := exists_factorizationAlgebras_of_boxBasis (S := fun _ => ∅) (𝒯 := ∅)
    (boxTuplesIso n) hC isBoxBasis_univ (fun _ _ _ h => h.elim) (uncurry T.ι) hTq
    (fun c _ _ f hf => by
      rw [boxTuplesIso_inv_selectionEdge]
      exact ((hvT c).1.2 _ (isInertEdgeOver_boxTuplesEdge f.hom hf)).2) fun c _ _ f hf => by
      rw [boxTuplesIso_inv_selectionEdge]
      exact isCoCartesianEdge_of_isInvertibleEdge (p := q) hin (Edge.mk' _)
        ((isInvertibleEdge_iff_edge _).1 ((hvT c).2 f.hom hf.1))
  refine exists_isEquivalence_of_extension (boxTupleToOpens.{u + 1} n) p P Q
    (fun φ _ hP => ?_) G hGq (fun c => ?_) hres ?_
  · have hP' : IsLocallyConstantFactorizationAlgebra n C φ := by
      simpa only [Set.mem_ofPred_eq, Equiv.symm_apply_apply] using hP.2
    refine ⟨?_, fun U V f hf => ?_⟩
    · show IsOperadMap _ _ _
      rw [Equiv.symm_apply_apply]
      exact ⟨(Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hP'.1.1.1),
        fun d hd => hP'.1.1.2 _ (isInertEdgeOver_boxTupleToOpens hd)⟩
    · rw [Equiv.symm_apply_apply]
      obtain ⟨e, he⟩ := hf
      refine isInvertibleEdge_of_edge_eq ?_ (isInvertibleEdge_app_of_members hP'.1.1
        ((BoxTuple.toOpenFam.{u + 1} n).map f) e he fun a => hP'.2 _ _ _
          (RnBox.nonempty_openSet_homeomorph _) (RnBox.nonempty_openSet_homeomorph _))
      exact congrArg (φ.app _)
        (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  · have h : IsLocallyConstantFactorizationAlgebra n C (atVertex c ≫ G) := by
      refine ⟨(hG c).1, fun U W hUW eU eW => ?_⟩
      obtain ⟨U, rfl⟩ := (BoxesIn.liftOpens.{u + 1} n).surjective U
      obtain ⟨W, rfl⟩ := (BoxesIn.liftOpens.{u + 1} n).surjective W
      have e : ∀ X : Opens (Fin n → ℝ), BoxesIn.liftOpens.{u + 1} n X ≃ₜ (Fin n → ℝ) →
          X ≃ₜ (Fin n → ℝ) := fun X =>
        ((Homeomorph.ulift.{u + 1, 0} (X := Fin n → ℝ)).symm.subtype fun _ => Iff.rfl).trans
      exact (hG c).2 ((BoxesIn.liftOpens n).le_iff_le.1 hUW)
        (isWeakEquivalence_level_of_homeomorph _ _ (e U eU.some) (e W eW.some))
    refine ⟨?_, ?_⟩
    · show IsOperadMap _ _ _
      rw [Equiv.symm_apply_apply]
      exact h.1.1
    · show IsLocallyConstantFactorizationAlgebra _ _ _
      rw [Equiv.symm_apply_apply]
      exact h
  · intro K _ G₁ G₂ h₁ h₂ hG₁ hG₂ e
    have hP : ∀ {G : (nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) : SSet.{u + 1}) ⊗ K ⟶ C.total},
        (∀ k, homVertexEquiv _ C.total (lift (𝟙 _) (SSet.const k) ≫ G) ∈ P) →
          ∀ k, IsLocallyConstantFactorizationAlgebra n C (atVertex k ≫ G) := fun h k => by
      have := (h k).2
      rwa [Set.mem_ofPred_eq, Equiv.symm_apply_apply] at this
    exact areNaturallyEquivalentOver_of_boxPart (boxTuplesIso n) (S := fun _ => ∅) (𝒯 := ∅) hC
      isBoxBasis_univ (fun _ _ _ h => h.elim) h₁ h₂ (fun k => (hP hG₁ k).1) (fun k => (hP hG₂ k).1)
      (fun k _ _ f hf => isCoCartesianEdge_selectionEdge_of_isLocallyConstant (hP hG₁ k) f hf.1) e

end FactorizationHomology

end
