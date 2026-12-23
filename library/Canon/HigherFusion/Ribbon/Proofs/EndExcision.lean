import Canon.HigherFusion.Ribbon.Proofs.EndContraction
import Canon.HigherFusion.Ribbon.Proofs.SubExcision
import Canon.Lemmas.HigherCat.CoherentYoneda
import Canon.TangleGeneral.Descent.Proofs.NoLabels
import Canon.TangleGeneral.Labels.Proofs.Excision.Levelwise
import Canon.TangleGeneral.Labels.Proofs.Excision.Opens
import Canon.TangleGeneral.Labels.Proofs.Excision.Transfer
import Canon.TangleGeneral.Labels.Proofs.Exhaustion.Opens
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Compactness.Lindelof
import Canon.TangleGeneral.Labels.Proofs.LabelTheories.Opens
import Canon.TangleGeneral.Descent.Proofs.LabelsDescent

/-!
# The transformations out of tangles forget where their labels end

For labels in an open subset of a finite-dimensional space the families of labelled tangles and
the pairs of a singular simplex of labels with a family ending on it have the same coherent
transformations into a Segal space of Kan complexes with contractible zeroth level.  Both are
glued along open sets of labels, and over a convex piece forgetting the simplex is a weak
equivalence.

## Main results

* `HigherFusion.isExcisive_memberMaps`, `HigherFusion.isExcisive_endMaps`
* `HigherFusion.isWeakEquivalence_precomp_endForget`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Set
  TopologicalSpace HigherCat HigherBord
open TangleGeneral TangleGeneral.Continuous TangleGeneral.Labels
open TangleGeneral.Local (Sub)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace HigherFusion

variable {k n : ℕ} {X : Type} [TopologicalSpace X] {C : NUpleSimplicialSpace.{0} (k + n)}

/-- The families with labels over the open sets. -/
theorem memberPieces_mono (π : C(X, Plane k n)) :
    Monotone fun U : Opens X ↦ memberLabelSub π (U : Set X) :=
  fun _ _ h _ _ _ hz s e z hw ↦ h (hz s e z hw)

/-- The pairs over the open sets. -/
theorem endPieces_mono (π : C(X, Plane k n)) :
    Monotone fun U : Opens X ↦ endSub π (U : Set X) :=
  fun _ _ h ↦ endSub_mono π h

/-- The transformations out of families with labels over open sets. -/
abbrev memberMaps (π : C(X, Plane k n)) (C : NUpleSimplicialSpace.{0} (k + n)) :=
  subMaps (fun U : Opens X ↦ memberLabelSub π (U : Set X)) (memberPieces_mono π) C

/-- The transformations out of pairs over open sets. -/
abbrev endMaps (π : C(X, Plane k n)) (C : NUpleSimplicialSpace.{0} (k + n)) :=
  subMaps (fun U : Opens X ↦ endSub π (U : Set X)) (endPieces_mono π) C

/-- Forgetting the simplex, on transformations. -/
abbrev endMapsMap (π : C(X, Plane k n)) (C : NUpleSimplicialSpace.{0} (k + n)) :
    memberMaps π C ⟶ endMaps π C :=
  subMapsMap (endPieces_mono π) (endFst π) (fun _ _ _ z h ↦
    mem_memberLabelSub_of_mem_endSub π z h) C

/-- The transformations out of the pairs over open sets are excisive. -/
theorem isExcisive_endMaps (π : C(X, Plane k n)) (hK : ∀ d, SSet.KanComplex (C.obj d)) :
    IsExcisive (endMaps π C) := by
  refine isExcisive_subMaps _ _ hK (fun U V _ _ z hU hV ↦ ⟨fun s ↦ ⟨hU.1 s, hV.1 s⟩, hU.2⟩)
    (fun U V h ↦ HigherCat.Bridge.isWeakEquivalence_precomp
      (isWeakEquivalence_union_endSub π U.2 V.2 h) hK) fun U hU h ↦ ?_
  have key : ∀ (W : Set X) (h : Sub.iUnion (fun m ↦ endSub π (U m : Set X)) ≤ endSub π W),
      (⋃ m, (U m : Set X)) = W →
        HigherCat.IsWeakEquivalence (coherentNat.precomp (Sub.homOfLE h) C) := by
    rintro _ h rfl
    exact HigherCat.Bridge.isWeakEquivalence_precomp
      (isWeakEquivalence_iUnion_endSub π (fun m ↦ (U m).2) (fun _ _ h ↦ hU h) h) hK
  exact key _ h (Opens.coe_iSup U).symm

/-- The transformations out of tangles with labels over open sets are excisive. -/
theorem isExcisive_openMaps (π : C(X, Plane k n)) (hK : ∀ d, SSet.KanComplex (C.obj d))
    (hS : IsNUpleSegal C) : IsExcisive (subMaps (openSub π) (openSub_mono π) C) := by
  refine isExcisive_subMaps _ _ hK (fun U V _ _ z hU hV q ↦ ⟨hU q, hV q⟩)
    (fun U V h ↦ ?_) fun U hU h ↦ ?_
  · exact (isLocal_homOfLE_union_labelSub π U.2 V.2).isWeakEquivalence_coherentNat_precomp hS hK
  · have key : ∀ (W : Set X) (h : Sub.iUnion (fun m ↦ openSub π (U m)) ≤
        labelSub (pathStart π) (pathLabels π W)), (⋃ m, (U m : Set X)) = W →
          HigherCat.IsWeakEquivalence (coherentNat.precomp (Sub.homOfLE h) C) := by
      rintro _ h rfl
      exact (isLocal_homOfLE_iUnion_labelSub π (fun m ↦ (U m).2)
        (fun i j ↦ ⟨max i j, hU (le_max_left i j), hU (le_max_right i j)⟩)
          ).isWeakEquivalence_coherentNat_precomp hS hK
    exact key _ h (Opens.coe_iSup U).symm

/-- The transformations out of families with labels over open sets are excisive. -/
theorem isExcisive_memberMaps (π : C(X, Plane k n)) (hK : ∀ d, SSet.KanComplex (C.obj d))
    (hS : IsNUpleSegal C) : IsExcisive (memberMaps π C) :=
  (isExcisive_openMaps π hK hS).of_levelwise
    (subMapsMap (openSub_mono π) (toLabelDiagram π) (fun U _ _ z h ↦
      mem_memberLabelSub_toLabelDiagram π (U : Set X) z h) C)
    (fun U ↦ HigherCat.Bridge.isWeakEquivalence_precomp
      (fun d ↦ (HigherCat.Bridge.isWeakEquivalence_iff _).1
        (isWeakEquivalence_toMemberLabelSub π (U : Set X) d)) hK)
    (fun _ ↦ HigherCat.Bridge.kanComplex_coherentNat _ hK)
    fun h ↦ HigherCat.Bridge.fibration_precomp (Sub.homOfLE (memberPieces_mono π h)) hK

/-- Pairs over the empty set do not exist. -/
theorem isEmpty_endSub_empty (π : C(X, Plane k n)) (d : (Fin (k + n) → SimplexCategory)ᵒᵖ)
    (L : SimplexCategoryᵒᵖ) : IsEmpty (((endSub π (∅ : Set X)).toDiagram.obj d).obj L) :=
  ⟨fun z ↦ z.2.1 (stdSimplex.vertex 0)⟩

/-- Transformations out of no pairs are a point. -/
theorem isIso_toUnit_mapSpace_endSub_empty (π : C(X, Plane k n)) (Z : Local.Diagram (k + n)) :
    IsIso (toUnit (Canon.mapSpace (endSub π (∅ : Set X)).toDiagram Z)) := by
  have hne := isEmpty_endSub_empty π
  have : ∀ L, IsIso ((toUnit (Canon.mapSpace (endSub π (∅ : Set X)).toDiagram Z)).app L) :=
    fun L ↦ (isIso_iff_bijective _).2
      ⟨fun f g _ ↦ NatTrans.ext (funext fun d ↦ SSet.hom_ext fun l ↦
          ConcreteCategory.hom_ext _ _ fun p ↦ (hne d l).elim p.1),
        fun _ ↦ ⟨
          { app := fun d ↦
              { app := fun l ↦ ↾fun p ↦ (hne d l).elim p.1
                naturality := fun l _ _ ↦
                  ConcreteCategory.hom_ext _ _ fun p ↦ (hne d l).elim p.1 }
            naturality := fun d _ _ ↦ SSet.hom_ext fun l ↦
              ConcreteCategory.hom_ext _ _ fun p ↦ (hne d l).elim p.1 }, Subsingleton.elim
                (α := PUnit) _ _⟩⟩
  exact NatIso.isIso_of_isIso_app _

/-- Families with labels over the empty set are, up to weak equivalence, the intervals. -/
theorem isWeakEquivalence_toUnit_memberLabelSub_empty (π : C(X, Plane k n))
    (d : (Fin (k + n) → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence (toUnit ((memberLabelSub π (∅ : Set X)).toDiagram.obj d)) := by
  have : IsEmpty ((∅ : Set X) : Type) := Set.isEmpty_coe_sort.2 rfl
  have := isIso_toPathLabelSub (r := 0) π (∅ : Set X)
  have := Descent.isIso_emptyLabelled_of_isEmpty (π.restrict (∅ : Set X))
  let φ : (IntN (k + n)).obj d ⟶ (memberLabelSub π (∅ : Set X)).toDiagram.obj d :=
    (emptyLabelled (pathStart (π.restrict (∅ : Set X))) ≫ toPathLabelSub π ∅).app d ≫
      (toMemberLabelSub π ∅).app d
  have hφ : HigherCat.IsWeakEquivalence φ := (HigherCat.isWeakEquivalence_of_isIso _).comp
    ((HigherCat.Bridge.isWeakEquivalence_iff _).1 (isWeakEquivalence_toMemberLabelSub π ∅ d))
  refine IsWeakEquivalence.of_comp_left hφ ?_
  rw [toUnit_unique (φ ≫ toUnit _) (toUnit _)]
  exact IntN.isWeakEquivalence_toUnit (k + n) d

/-- The universal element of the constant diagram at a point. -/
def zeroUniversal (N : ℕ) : UniversalElement
    ((Functor.const (Fin N → SimplexCategory)ᵒᵖ).obj PUnit.{1}) (op (zeroIndex N)) where
  elt := PUnit.unit
  arrow {d} _ := (toZero d.unop).op
  map_arrow _ := rfl
  arrow_map _ := Quiver.Hom.unop_inj (funext fun _ ↦ Subsingleton.elim _ _)

/-- Over no labels both sides are a point. -/
theorem isWeakEquivalence_endMapsMap_empty (π : C(X, Plane k n))
    (hK : ∀ d, SSet.KanComplex (C.obj d))
    (h₀ : HigherCat.IsWeakEquivalence (toUnit (C.obj (op (zeroIndex (k + n)))))) :
    HigherCat.IsWeakEquivalence (coherentNat.precomp (endForget π (∅ : Set X)) C) := by
  let P := (Functor.const (Fin (k + n) → SimplexCategory)ᵒᵖ).obj PUnit.{1}
  let u : (memberLabelSub π (∅ : Set X)).toDiagram ⟶ P ⋙ discrete :=
    { app := fun d => { app := fun _ => ↾fun _ => PUnit.unit, naturality := fun _ _ _ => rfl }
      naturality := fun _ _ _ => rfl }
  have hu : HigherCat.IsWeakEquivalence (coherentNat.precomp u C) :=
    HigherCat.Bridge.isWeakEquivalence_precomp (fun d ↦ by
      let e : (P ⋙ discrete).obj d ⟶ 𝟙_ SSet.{0} := toUnit _
      have : IsIso e :=
        ⟨{ app := fun _ => ↾fun _ => PUnit.unit, naturality := fun _ _ _ => rfl }, rfl,
          toUnit_unique _ _⟩
      refine IsWeakEquivalence.of_comp_right (isWeakEquivalence_of_isIso e) ?_
      rw [toUnit_unique (u.app d ≫ e) (toUnit _)]
      exact isWeakEquivalence_toUnit_memberLabelSub_empty π d) hK
  have hP : HigherCat.IsWeakEquivalence (toUnit (coherentNat (P ⋙ discrete) C)) := by
    rw [toUnit_unique (toUnit (coherentNat (P ⋙ discrete) C))
      (coherentNat.evalAt (F := P ⋙ discrete) (G := C) _ (zeroUniversal (k + n)).elt ≫ toUnit _)]
    exact ((zeroUniversal (k + n)).isWeakEquivalence_evalAt C).comp h₀
  have hM : HigherCat.IsWeakEquivalence
      (toUnit (coherentNat (memberLabelSub π (∅ : Set X)).toDiagram C)) :=
    hu.of_comp_left (by rwa [toUnit_unique (coherentNat.precomp u C ≫ toUnit _) (toUnit _)])
  have hE : IsIso (toUnit (coherentNat (endSub π (∅ : Set X)).toDiagram C)) := by
    have := isIso_toUnit_mapSpace_endSub_empty π (Canon.InjectiveReplacement.obj C)
    rw [toUnit_unique (toUnit (coherentNat (endSub π (∅ : Set X)).toDiagram C))
      ((HigherCat.Bridge.coherentNatIso _ C).hom ≫ toUnit _)]
    infer_instance
  refine IsWeakEquivalence.of_comp_right (isWeakEquivalence_of_isIso (toUnit _)) ?_
  rw [toUnit_unique (coherentNat.precomp (endForget π ∅) C ≫ toUnit _) (toUnit _)]
  exact hM

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Y : Set E}

/-- **For labels in an open subset of a finite-dimensional space forgetting where the labels
end is not seen by Segal spaces with contractible zeroth level.** -/
theorem isWeakEquivalence_precomp_endForget (hY : IsOpen Y) (π : C(Y, Plane k n))
    (hK : ∀ d, SSet.KanComplex (C.obj d)) (hS : IsNUpleSegal C)
    (h₀ : HigherCat.IsWeakEquivalence (toUnit (C.obj (op (zeroIndex (k + n)))))) :
    HigherCat.IsWeakEquivalence (coherentNat.precomp (endForget π (univ : Set Y)) C) := by
  have : Nonempty {U : Opens Y // Convex ℝ (Subtype.val '' (U : Set Y))} :=
    ⟨⟨⊥, by simp [convex_empty]⟩⟩
  have key : HigherCat.IsWeakEquivalence ((endMapsMap π C).app (op ⊤)) := by
    refine isWeakEquivalence_app_top_of_cover (endMapsMap π C)
      (W := fun U : {U : Opens Y // Convex ℝ (Subtype.val '' (U : Set Y))} ↦ U.1)
      (isExcisive_memberMaps π hK hS) (isExcisive_endMaps π hK) (fun z ↦ ?_) (fun U V ↦ ?_)
      fun U ↦ ?_
    · obtain ⟨R, hR, hRY⟩ := Metric.isOpen_iff.1 hY z.1 z.2
      refine ⟨⟨⟨Subtype.val ⁻¹' Metric.ball z.1 R, Metric.isOpen_ball.preimage
        continuous_subtype_val⟩, ?_⟩, Metric.mem_ball_self hR⟩
      simpa [Subtype.image_preimage_val, Set.inter_eq_left.2 hRY, Set.inter_eq_right.2 hRY]
        using convex_ball z.1 R
    · exact ⟨⟨U.1 ⊓ V.1, by simpa [Set.image_inter Subtype.val_injective] using U.2.inter V.2⟩,
        rfl⟩
    · rcases (U.1 : Set Y).eq_empty_or_nonempty with h | h
      · change HigherCat.IsWeakEquivalence (coherentNat.precomp (endForget π (U.1 : Set Y)) C)
        rw [h]
        exact isWeakEquivalence_endMapsMap_empty π hK h₀
      · have : ContractibleSpace (Subtype.val '' (U.1 : Set Y) : Set E) :=
          U.2.contractibleSpace (h.image _)
        have : ContractibleSpace ((U.1 : Set Y) : Type) :=
          ((Topology.IsEmbedding.subtypeVal.homeomorphImage _).toHomotopyEquiv).contractibleSpace
        exact HigherCat.Bridge.isWeakEquivalence_precomp
          (isWeakEquivalence_endForget_of_contractible π (U.1 : Set Y)) hK
  exact key

/-- **The families and the pairs have the same transformations** into a Segal space of Kan
complexes with contractible zeroth level. -/
theorem isWeakEquivalence_precomp_endProjection (hY : IsOpen Y) (π : C(Y, Plane k n))
    (hK : ∀ d, SSet.KanComplex (C.obj d)) (hS : IsNUpleSegal C)
    (h₀ : HigherCat.IsWeakEquivalence (toUnit (C.obj (op (zeroIndex (k + n)))))) :
    HigherCat.IsWeakEquivalence
      (coherentNat.precomp ((endSub π (univ : Set Y)).ι ≫ endFst π) C) := by
  have : IsIso (memberLabelSub π (univ : Set Y)).ι := by
    rw [show memberLabelSub π (univ : Set Y) = Sub.full _ from
      Sub.ext fun _ ↦ ⟨fun _ ↦ trivial, fun _ _ _ _ _ ↦ trivial⟩]
    exact Sub.isIso_ι_full _
  rw [show (endSub π (univ : Set Y)).ι ≫ endFst π =
      endForget π (univ : Set Y) ≫ (memberLabelSub π (univ : Set Y)).ι from rfl,
    coherentNat.precomp_comp]
  exact (HigherCat.Bridge.isWeakEquivalence_precomp
    (fun _ ↦ isWeakEquivalence_of_isIso _) hK).comp
      (isWeakEquivalence_precomp_endForget hY π hK hS h₀)

end HigherFusion

end
