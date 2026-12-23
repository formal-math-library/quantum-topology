import Canon.CobordismLow.DimensionTwo.Proofs.Small.Refinement
import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.PreorderExhaustion

/-!
# Colours become labels

A family coloured by allowed parts is obtained by forgetting colours from the family labelled by
its colours, whose images with one label are inside one allowed open set.  By the Segal condition
of `Γ` the families inside one allowed open set map locally into the coloured ones, and so into
the narrow ones.

## Main definitions

* `CobordismLow.Tower.singleSub hG`: the families inside one allowed open set.

## Main results

* `CobordismLow.Tower.isLocal_singleSub_le_narrowSub`: the locality.
-/

open CategoryTheory Opposite Set Canon Canon.Bordism HigherCat
open scoped Topology

noncomputable section

namespace CobordismLow.Tower

open Opens (fieldBord value fieldBord_map_apply)

variable {n : ℕ} {D : FieldType n} {G : PartProperty D}

/-- A family inside one allowed open set is coloured by every locally constant colouring. -/
theorem IsPartColouring.of_const {m : ℕ} {k : Fin n → ℕ} {a : SimplexCategory}
    {σ : StructuredFamily (fieldStructure D) m k a}
    (h : IsPartColouring G σ fun _ ↦ (0 : Fin 1)) {N : ℕ} {c : σ.family.total → Fin N}
    (hc : IsLocallyConstant c) : IsPartColouring G σ c := by
  obtain ⟨-, W, hW, hWc⟩ := h
  exact ⟨hc, fun _ ↦ W 0, fun _ ↦ hW 0, hWc⟩

/-- The families inside one allowed open set. -/
def singleSub (hG : IsPartProperty G) : Local.Sub (fieldBord D) :=
  Local.Sub.ofMem
    (fun {_ _} σ ↦ IsPartColouring G (σ : StructuredFamily (fieldStructure D) _ _ _)
      fun _ ↦ (0 : Fin 1))
    (fun f σ h ↦ h.piece hG (Stage.isPiece_simplicial 0 f σ))
    fun f _ σ h ↦ h.piece hG (Stage.isPiece_map 0 f σ)

/-- Inclusions of bar diagrams compose. -/
theorem barIncl_comp {N : ℕ} {X : Local.Diagram N} {P : Type} [PartialOrder P]
    {K : Local.Marking X P} {R R' R'' : Local.StableMarking X P}
    (h : ∀ {d : Local.Index N} {L : SimplexCategoryᵒᵖ} {y : (X.obj d).obj L} {S : P},
      R.Holds y S → R'.Holds y S)
    (h' : ∀ {d : Local.Index N} {L : SimplexCategoryᵒᵖ} {y : (X.obj d).obj L} {S : P},
      R'.Holds y S → R''.Holds y S) :
    Local.barIncl (G := K) (fun x ↦ h' (h x)) = Local.barIncl h ≫ Local.barIncl h' :=
  rfl

variable (hG : IsPartProperty G)

/-- The families inside one allowed open set contain with a family all its pieces. -/
theorem isHereditary_singleSub : Stage.IsHereditary (singleSub hG) 0 :=
  fun _ _ _ _ _ _ _ hτ h ↦ IsPartColouring.piece hG hτ h

/-- The parts of a family inside one allowed open set are allowed. -/
theorem splitMarking_of_singleSub {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    {σ : ((fieldBord D).obj d).obj L} {S : PUnit} (h : (singleSub hG).Mem σ) :
    (splitMarking hG).Holds σ S :=
  IsPartColouring.of_const h (isLocallyConstant_labelAt _)

/-- A family inside one allowed open set is the same as one with all points allowed, when the
property only sees the points of the family in an open set. -/
theorem mem_singleSub_iff {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    {σ : ((fieldBord D).obj d).obj L}
    (huniv : ∀ W, IsOpen W →
      (StructuredFamily.family (σ : StructuredFamily (fieldStructure D) _ _ _)).total ⊆ W →
        ((StructuredFamily.family (σ : StructuredFamily (fieldStructure D) _ _ _)).total.Nonempty →
          G (σ : StructuredFamily (fieldStructure D) _ _ _) W) →
        G (σ : StructuredFamily (fieldStructure D) _ _ _) univ) :
    (singleSub hG).Mem σ ↔ G (σ : StructuredFamily (fieldStructure D) _ _ _) univ := by
  refine ⟨fun ⟨_, W, hW, hWc⟩ ↦ huniv (W 0) (hW 0) (fun p hp ↦ (hWc ⟨p, hp⟩).1)
    fun ⟨p, hp⟩ ↦ (hWc ⟨p, hp⟩).2, fun h ↦ ?_⟩
  exact ⟨IsLocallyConstant.const _, fun _ ↦ univ, fun _ ↦ isOpen_univ, fun p ↦ ⟨mem_univ _, h⟩⟩

/-- A map with fewer labels and smaller spans has a smaller image. -/
theorem isPiece_map_of_le {r : ℕ} {k : Fin n → SimplexCategory} {d d' : Local.Index n}
    {L : SimplexCategoryᵒᵖ} (σ : ((fieldBord D).obj (Local.Index.mk r k)).obj L)
    (f : Local.Index.mk r k ⟶ d) (g : Local.Index.mk r k ⟶ d')
    (hlab : Local.labels f ⊆ Local.labels g)
    (hlo : ∀ i, Local.vertexMap g i 0 ≤ Local.vertexMap f i 0)
    (hhi : ∀ i, Local.vertexMap f i (Fin.last _) ≤ Local.vertexMap g i (Fin.last _)) :
    Stage.IsPiece 0
      (((fieldBord D).map g).app L σ : StructuredFamily (fieldStructure D) _ _ _)
      (((fieldBord D).map f).app L σ : StructuredFamily (fieldStructure D) _ _ _)
      (ContinuousMap.id _) := by
  refine (Stage.isPiece_map 0 g σ).of_le (Stage.isPiece_map 0 f σ) (fun p hp ↦ ?_)
    (fun j hj ↦ absurd hj (Nat.not_lt_zero _)) fun j s ↦ ?_
  · obtain ⟨γ, hγ⟩ := mem_iUnion.1 hp
    obtain ⟨hbox, β, hβ, hpβ⟩ := mem_part_map.1 hγ
    obtain ⟨δ, hδ⟩ := Fin.exists_succ_eq.2 (Local.mem_labels.1 (hlab (Local.mem_labels.2
      fun h0 ↦ Fin.succ_ne_zero γ (hβ.symm.trans h0))))
    refine mem_iUnion.2 ⟨δ, mem_part_map.2 ⟨?_, β, hδ.symm, hpβ⟩⟩
    rw [intervals_map] at hbox ⊢
    exact fun j ↦ ⟨lt_of_le_of_lt ((((StructuredFamily.family
        (σ : StructuredFamily (fieldStructure D) _ _ _)).intervals j).monotone_lo _) (hlo j))
        (hbox j).1,
      (hbox j).2.trans_le ((((StructuredFamily.family
        (σ : StructuredFamily (fieldStructure D) _ _ _)).intervals j).monotone_hi _) (hhi j))⟩
  · rw [intervals_map, intervals_map]
    exact ⟨((StructuredFamily.family
        (σ : StructuredFamily (fieldStructure D) _ _ _)).intervals j).monotone_lo _ (hlo j),
      ((StructuredFamily.family
        (σ : StructuredFamily (fieldStructure D) _ _ _)).intervals j).monotone_hi _ (hhi j)⟩

/-- The maps into the families inside one allowed open set are local when all parts are
allowed. -/
theorem isLocal_imageSub_singleSub {L : SimplexCategoryᵒᵖ}
    (x : Local.Marked (splitMarking hG) L) :
    Local.IsLocal (Local.imageSub (Local.subMarking (singleSub hG)) x).ι := by
  classical
  obtain ⟨⟨r, k⟩, σ, S, hσ⟩ := x
  refine Local.isLocal_of_slabs (r := r) (k := k.unop) _
    (fun f g hlab hlo hhi h ↦ isHereditary_singleSub hG _ _ _
      (isPiece_map_of_le σ f g hlab hlo hhi) h) fun {d l} f hcard _ ↦ ?_
  let τ : StructuredFamily (fieldStructure D) _ _ _ := ((fieldBord D).map f).app L σ
  obtain ⟨hc, W, hW, hWc⟩ := IsPartColouring.piece hG (Stage.isPiece_map 0 f σ) hσ
  change IsPartColouring G τ fun _ ↦ (0 : Fin 1)
  rcases isEmpty_or_nonempty τ.family.total with he | ⟨⟨p₀⟩⟩
  · exact ⟨IsLocallyConstant.const _, fun _ ↦ univ, fun _ ↦ isOpen_univ, fun p ↦ he.elim p⟩
  · have hmem : ∀ p : τ.family.total, labelAt (StructuredFamily.family
        (σ : StructuredFamily (fieldStructure D) _ _ _))
          ⟨p.1, (Stage.isPiece_map 0 f σ).mem_total p.1 p.2⟩ ∈ Local.labels f := fun p ↦ by
      obtain ⟨-, β, hβ, hp⟩ := mem_part_map.1 (mem_part_labelAt τ.family p)
      rw [labelAt_eq hp]
      exact Local.mem_labels.2 fun h0 ↦ Fin.succ_ne_zero _ (hβ.symm.trans h0)
    refine ⟨IsLocallyConstant.const _, fun _ ↦ W (labelAt (StructuredFamily.family
      (σ : StructuredFamily (fieldStructure D) _ _ _))
        ⟨p₀.1, (Stage.isPiece_map 0 f σ).mem_total p₀.1 p₀.2⟩), fun _ ↦ hW _, fun p ↦ ?_⟩
    have := hWc p
    dsimp only [ContinuousMap.id_apply] at this
    rwa [Finset.card_le_one.1 hcard _ (hmem p) _ (hmem p₀)] at this

/-- The marks on a family form a contractible nerve: there is one mark. -/
theorem isContractible_nerve_colouredMarking {d : Local.Index n} {m : ℕ}
    (σ : ((fieldBord D).obj d).obj (op (SimplexCategory.mk m))) (S : PUnit)
    (h : (colouredMarking hG).Holds σ S) :
    Canon.IsContractibleSSet
      (CategoryTheory.nerve {S : PUnit // (colouredMarking hG).Holds σ S}) :=
  isContractible_nerve_of_exhaustion (S := fun _ ↦ univ) monotone_const
    (fun _ ↦ ⟨0, trivial⟩) (p₀ := ⟨S, h⟩) trivial fun _ ↦ Relation.EqvGen.rel _ _ ⟨
      { app := fun _ ↦ homOfLE (le_of_eq (Subsingleton.elim _ _))
        naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }⟩

/-- Coloured families stay coloured after pulling back along maps of parameters. -/
theorem colouredMarking_pull {d : Local.Index n} {a b : ℕ}
    (u : C(Canon.TopologicalSimplex a, Canon.TopologicalSimplex b))
    {σ : ((fieldBord D).obj d).obj (op (SimplexCategory.mk b))} {S : PUnit}
    (h : (colouredMarking hG).Holds σ S) :
    (colouredMarking hG).Holds ((Stage.fieldPullbacks D).pull u σ) S :=
  isHereditary_partSub hG σ _ u (Stage.isPiece_pullField 0 _ u) h

/-- The families inside one allowed open set are narrow. -/
theorem singleSub_le_narrowSub : singleSub hG ≤ narrowSub hG :=
  fun _ _ σ h ↦ partSub_le_narrowSub hG σ ⟨1, _, h⟩

/-- **The Gamma step.** The families inside one allowed open set include locally in the narrow
families. -/
theorem isLocal_singleSub_le_narrowSub :
    Local.IsLocal (Local.Sub.homOfLE (singleSub_le_narrowSub hG)) := by
  let Y := singleSub hG
  let V := colouredMarking hG
  let top : PUnit := PUnit.unit
  have htop : ∀ S : PUnit, S ≤ top := fun _ ↦ le_rfl
  have hYG : ∀ {d : Local.Index n} {L : SimplexCategoryᵒᵖ} {y : ((fieldBord D).obj d).obj L},
      Y.Mem y → (splitMarking hG).Holds y top := fun h ↦ splitMarking_of_singleSub hG h
  have hYV : ∀ {d : Local.Index n} {L : SimplexCategoryᵒᵖ} {y : ((fieldBord D).obj d).obj L},
      Y.Mem y → V.Holds y top := fun h ↦ splitMarking_le hG (hYG (L := _) h)
  have hbar : Local.IsLocal (Local.diagonal.map (Local.imageToPoints (V := V) (Y := Y) top
      hYV)) := by
    refine (Local.isLocal_barToImage (G := splitMarking hG) (R := Local.topMarking Y top)
      (Y := Y) (fun h ↦ h.1) top htop hYG fun h ↦ ⟨h, rfl⟩).of_comp_left ?_
    rw [← CategoryTheory.Functor.map_comp, ← Local.barIncl_barToPoints
      (R := Local.topMarking Y top) (R' := Local.allMarking) top (fun h ↦ h.1) hYV
      (fun h ↦ h.2) (fun _ ↦ trivial) (splitMarking_le hG)]
    have e : Local.barIncl (G := splitMarking hG) (R := Local.topMarking Y top)
        (R' := Local.allMarking) (fun _ ↦ trivial) =
        Local.barIncl (R := Local.topMarking Y top) (R' := Local.subMarking Y) (fun h ↦ h.1) ≫
          Local.barIncl (fun _ ↦ trivial) :=
      barIncl_comp (R := Local.topMarking Y top) (R' := Local.subMarking Y) (fun h ↦ h.1)
        fun _ ↦ trivial
    rw [e, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    exact ((Local.isLocal_barIncl_top Y top htop hYG).comp
      (Local.isLocal_barIncl_sub Y fun _ x ↦ isLocal_imageSub_singleSub hG x)).comp
      (Local.isLocal_diagonal_map_of_levelwise _ fun L d ↦ isWeakEquivalence_toPoint hG L d)
  have hpull := @colouredMarking_pull _ _ _ hG
  have e : Local.Sub.homOfLE (singleSub_le_narrowSub hG) =
      (Local.degreesIso Y.toDiagram).inv ≫
        Local.diagonal.map (Local.imageToPoints (V := V) top hYV) ≫
          Local.pointsToMarks V ≫ Local.markToLocally V (Stage.fieldPullbacks D) hpull := rfl
  rw [e]
  exact (Local.isLocal_of_isIso _).comp (hbar.comp
    ((Local.isLocal_of_isIso (Local.pointsToMarks V)).comp (Local.isLocal_of_levelwise fun d ↦
      (HigherCat.Bridge.isWeakEquivalence_iff _).1 (Local.isWeakEquivalence_markToLocally V
        (Stage.fieldPullbacks D) hpull (isContractible_nerve_colouredMarking hG) d))))

end CobordismLow.Tower
