import Canon.CobordismSingularities.Proofs.Excision.LinkedSplitting

/-!
# The Gamma step for linked colourings

Let `C` be a class of families with a linkage: labels give linked points one label and splitting
along a linked colouring stays in the class.  Let `Y` consist of members of `C` inside one allowed
open set, contain the pieces in `C` of its members, and let every linked colouring of a member of
`C` be replaceable by one sorted for `Y`.  Then `Y` includes locally in the linked narrow members
of `C`.

## Main results

* `CobordismSingularities.Excision.isSorted_of_isLinkedColouring`: the tautological case.
* `CobordismSingularities.Excision.isLocal_le_linkedNarrowSub`: the Gamma step.
* `CobordismSingularities.Excision.isLocal_singleSub_le_linkedNarrowSub`: the case of one set.
-/

open CategoryTheory Opposite Set Canon Canon.Bordism HigherCat

noncomputable section

namespace CobordismSingularities.Excision

open CobordismLow
open CobordismLow.Opens (fieldBord)
open CobordismLow.Tower (PartProperty IsPartProperty IsPartColouring Splitting labelAt singleSub)

variable {n : ℕ} {D : FieldType n} {C Y : Local.Sub (fieldBord D)} {G : PartProperty D}
  {R : Linkage D} (hG : IsPartProperty G)

/-- For the families inside one allowed set every linked colouring is sorted. -/
theorem isSorted_of_isLinkedColouring {m : ℕ} {k : Fin n → ℕ} {a : SimplexCategory}
    {σ : StructuredFamily (fieldStructure D) m k a} {N : ℕ} {c : σ.family.total → Fin N}
    (h : IsLinkedColouring G R σ c) :
    IsSortedColouring C (Local.Sub.inter (singleSub hG) C) G R σ c := by
  refine ⟨h, fun {d L} τ u hτ hC hmono ↦ ⟨?_, hC⟩⟩
  let τ' : StructuredFamily (fieldStructure D) _ _ _ := τ
  obtain ⟨-, W, hW, hWc⟩ := h.1.piece hG hτ
  rcases isEmpty_or_nonempty τ'.family.total with he | ⟨⟨p₀⟩⟩
  · exact ⟨IsLocallyConstant.const _, fun _ ↦ univ, fun _ ↦ isOpen_univ, fun p ↦ he.elim p⟩
  · refine ⟨IsLocallyConstant.const _,
      fun _ ↦ W (c ⟨(p₀.1.1, u p₀.1.2), hτ.mem_total p₀.1 p₀.2⟩), fun _ ↦ hW _, fun p ↦ ?_⟩
    have := hWc p
    dsimp only at this
    rwa [hmono p p₀] at this

variable (hYC : Y ≤ Local.Sub.inter (singleSub hG) C)
  (hYpiece : ∀ {d d' : Local.Index n} {L L' : SimplexCategoryᵒᵖ}
    (σ : ((fieldBord D).obj d).obj L) (τ : ((fieldBord D).obj d').obj L')
    (u : C(Canon.TopologicalSimplex L'.unop.len, Canon.TopologicalSimplex L.unop.len)),
    Stage.IsPiece 0 (σ : StructuredFamily (fieldStructure D) _ _ _)
      (τ : StructuredFamily (fieldStructure D) _ _ _) u → Y.Mem σ → C.Mem τ → Y.Mem τ)
  (hlabel : ∀ {L : SimplexCategoryᵒᵖ} {d : Local.Index n}
    (σ : ((fieldBord D).obj d).obj L), C.Mem σ →
      IsLinkedConst R (σ : StructuredFamily (fieldStructure D) _ _ _)
        (labelAt (StructuredFamily.family (σ : StructuredFamily (fieldStructure D) _ _ _))))
  (hsplit : ∀ {L : SimplexCategoryᵒᵖ} {d : Local.Index n} (x : Splitting G L d),
    C.Mem x.fam → IsLinkedConst R (x.fam : StructuredFamily (fieldStructure D) _ _ _) x.colour →
      C.Mem (x.arrow hG).fam)
  (hrefine : ∀ {L : SimplexCategoryᵒᵖ} {d : Local.Index n}
    (σ : ((fieldBord D).obj d).obj L), C.Mem σ → (linkedPartSub R hG).Mem σ →
      ∃ (N : ℕ) (c : (StructuredFamily.family
        (σ : StructuredFamily (fieldStructure D) _ _ _)).total → Fin N),
          IsSortedColouring C Y G R (σ : StructuredFamily (fieldStructure D) _ _ _) c)
  (hpull : ∀ {d : Local.Index n} {l l' : ℕ}
    (u : C(Canon.TopologicalSimplex l', Canon.TopologicalSimplex l))
    {x : ((fieldBord D).obj d).obj (op (SimplexCategory.mk l))},
      C.Mem x → C.Mem ((Stage.fieldPullbacks D).pull u x))
  (hloc : Tower.IsLocalInParameter C)

include hYC hYpiece hlabel in
/-- The members of `Y` have sorted labels. -/
theorem sortedMarking_of_mem {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    {σ : ((fieldBord D).obj d).obj L} (h : Y.Mem σ) (S : PUnit) :
    (sortedMarking C Y R hG).Holds σ S :=
  ⟨(hYC _ h).2, ⟨IsPartColouring.of_const (hYC _ h).1 (Tower.isLocallyConstant_labelAt _),
    hlabel σ (hYC _ h).2⟩, fun τ u hτ hC _ ↦ hYpiece σ τ u hτ h hC⟩

include hYpiece in
/-- The maps into `Y` are local when all labels are sorted. -/
theorem isLocal_imageSub_sorted {L : SimplexCategoryᵒᵖ}
    (x : Local.Marked (sortedMarking C Y R hG) L) :
    Local.IsLocal (Local.imageSub (Local.subMarking Y) x).ι := by
  obtain ⟨⟨r, k⟩, σ, S, hσ⟩ := x
  refine Local.isLocal_of_slabs (r := r) (k := k.unop) _
    (fun f g hlab hlo hhi h ↦ hYpiece _ _ _ (Tower.isPiece_map_of_le σ f g hlab hlo hhi) h
      (C.mem_app f hσ.1)) fun {d l} f hcard _ ↦ ?_
  refine hσ.2.2 _ _ (Stage.isPiece_map 0 f σ) (C.mem_app f hσ.1) fun p q ↦ ?_
  have hmem : ∀ p, labelAt (StructuredFamily.family (σ : StructuredFamily (fieldStructure D) _ _ _))
      ⟨((p : (StructuredFamily.family (((fieldBord D).map f).app L σ :
        StructuredFamily (fieldStructure D) _ _ _)).total)).1,
        (Stage.isPiece_map 0 f σ).mem_total p.1 p.2⟩ ∈ Local.labels f := fun p ↦ by
    obtain ⟨-, β, hβ, hp⟩ := Tower.mem_part_map.1 (Tower.mem_part_labelAt
      (StructuredFamily.family (((fieldBord D).map f).app L σ :
        StructuredFamily (fieldStructure D) _ _ _)) p)
    rw [Tower.labelAt_eq hp]
    exact Local.mem_labels.2 fun h0 ↦ Fin.succ_ne_zero _ (hβ.symm.trans h0)
  exact Finset.card_le_one.1 hcard _ (hmem p) _ (hmem q)

variable (C R) in
/-- The marks on a family form a contractible nerve: there is one mark. -/
theorem isContractible_nerve_linkedMarking {d : Local.Index n} {m : ℕ}
    (σ : ((fieldBord D).obj d).obj (op (SimplexCategory.mk m))) (S : PUnit)
    (h : (linkedMarking C R hG).Holds σ S) :
    Canon.IsContractibleSSet
      (CategoryTheory.nerve {S : PUnit // (linkedMarking C R hG).Holds σ S}) :=
  isContractible_nerve_of_exhaustion (S := fun _ ↦ univ) monotone_const
    (fun _ ↦ ⟨0, trivial⟩) (p₀ := ⟨S, h⟩) trivial fun _ ↦ Relation.EqvGen.rel _ _ ⟨
      { app := fun _ ↦ homOfLE (le_of_eq (Subsingleton.elim _ _))
        naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }⟩

include hpull in
/-- Members of the class with linked colourings stay so under pullbacks. -/
theorem linkedMarking_pull {d : Local.Index n} {a b : ℕ}
    (u : C(Canon.TopologicalSimplex a, Canon.TopologicalSimplex b))
    {σ : ((fieldBord D).obj d).obj (op (SimplexCategory.mk b))} {S : PUnit}
    (h : (linkedMarking C R hG).Holds σ S) :
    (linkedMarking C R hG).Holds ((Stage.fieldPullbacks D).pull u σ) S :=
  ⟨isHereditary_linkedPartSub R hG σ _ u (Stage.isPiece_pullField 0 _ u) h.1, hpull u h.2⟩

include hpull hloc in
/-- The members marked near each parameter are the linked narrow members of the class. -/
theorem locallyMarked_linkedMarking :
    Local.locallyMarked (linkedMarking C R hG) (Stage.fieldPullbacks D) =
      Local.Sub.inter (linkedNarrowSub R hG) C := by
  refine Local.Sub.ext fun σ ↦ ⟨fun h ↦ ⟨fun x ↦ ?_, hloc σ fun x ↦ ?_⟩, fun h x ↦ ?_⟩
  · obtain ⟨S, O, hO, hx, hu⟩ := h x
    exact ⟨S, O, hO, hx, fun u hu' ↦ (hu u hu').1⟩
  · obtain ⟨S, O, hO, hx, hu⟩ := h x
    exact ⟨O, hO, hx, fun u hu' ↦ (hu u hu').2⟩
  · obtain ⟨S, O, hO, hx, hu⟩ := h.1 x
    exact ⟨S, O, hO, hx, fun u hu' ↦ ⟨hu u hu', hpull u h.2⟩⟩

include hYC in
/-- The members of `Y` are linked narrow. -/
theorem le_linkedNarrowSub_inter : Y ≤ Local.Sub.inter (linkedNarrowSub R hG) C :=
  fun _ _ σ h ↦ ⟨linkedPartSub_le_linkedNarrowSub R hG σ
    ⟨1, _, (hYC _ h).1, fun _ _ _ _ _ ↦ rfl⟩, (hYC _ h).2⟩

/-- Inclusions of bar diagrams compose. -/
theorem barIncl_trans {N : ℕ} {X : Local.Diagram N} {P : Type} [PartialOrder P]
    {G' : Local.Marking X P} {R₁ R₂ R₃ : Local.StableMarking X P}
    (h₁₂ : ∀ {d : Local.Index N} {L : SimplexCategoryᵒᵖ} {y : (X.obj d).obj L} {S : P},
      R₁.Holds y S → R₂.Holds y S)
    (h₂₃ : ∀ {d : Local.Index N} {L : SimplexCategoryᵒᵖ} {y : (X.obj d).obj L} {S : P},
      R₂.Holds y S → R₃.Holds y S)
    (h₁₃ : ∀ {d : Local.Index N} {L : SimplexCategoryᵒᵖ} {y : (X.obj d).obj L} {S : P},
      R₁.Holds y S → R₃.Holds y S) :
    Local.barIncl (G := G') h₁₃ = Local.barIncl h₁₂ ≫ Local.barIncl h₂₃ :=
  NatTrans.ext (funext fun _ ↦ NatTrans.ext (funext fun _ ↦
    nerveMap_comp (Local.MarkedArrow.incl h₁₂) (Local.MarkedArrow.incl h₂₃)))

include hYC hYpiece hlabel hsplit hrefine hpull hloc in
/-- **The Gamma step.** `Y` includes locally in the linked narrow members of the class. -/
theorem isLocal_le_linkedNarrowSub :
    Local.IsLocal (Local.Sub.homOfLE (le_linkedNarrowSub_inter (R := R) hG hYC)) := by
  let V := linkedMarking C R hG
  let top : PUnit := PUnit.unit
  have htop : ∀ S : PUnit, S ≤ top := fun _ ↦ le_rfl
  have hYG : ∀ {d : Local.Index n} {L : SimplexCategoryᵒᵖ} {y : ((fieldBord D).obj d).obj L},
      Y.Mem y → (sortedMarking C Y R hG).Holds y top :=
    fun h ↦ sortedMarking_of_mem hG hYC hYpiece hlabel h _
  have hYV : ∀ {d : Local.Index n} {L : SimplexCategoryᵒᵖ} {y : ((fieldBord D).obj d).obj L},
      Y.Mem y → V.Holds y top := fun h ↦ sortedMarking_le C Y R hG (hYG (L := _) h)
  have hbar : Local.IsLocal (Local.diagonal.map (Local.imageToPoints (V := V) (Y := Y) top
      hYV)) := by
    refine (Local.isLocal_barToImage (G := sortedMarking C Y R hG) (R := Local.topMarking Y top)
      (Y := Y) (fun h ↦ h.1) top htop hYG fun h ↦ ⟨h, rfl⟩).of_comp_left ?_
    rw [← CategoryTheory.Functor.map_comp, ← Local.barIncl_barToPoints
      (R := Local.topMarking Y top) (R' := Local.allMarking) top (fun h ↦ h.1) hYV
      (fun h ↦ h.2) (fun _ ↦ trivial) (sortedMarking_le C Y R hG)]
    have e : Local.barIncl (G := sortedMarking C Y R hG) (R := Local.topMarking Y top)
        (R' := Local.allMarking) (fun _ ↦ trivial) =
        Local.barIncl (R := Local.topMarking Y top) (R' := Local.subMarking Y) (fun h ↦ h.1) ≫
          Local.barIncl (fun _ ↦ trivial) := barIncl_trans _ _ _
    rw [e, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    exact ((Local.isLocal_barIncl_top Y top htop hYG).comp
      (Local.isLocal_barIncl_sub Y fun _ x ↦ isLocal_imageSub_sorted hG hYpiece x)).comp
      (Local.isLocal_diagonal_map_of_levelwise _ fun L d ↦
        isWeakEquivalence_toPoint_linked hG hsplit hlabel hrefine L d)
  have hV := @linkedMarking_pull _ _ C _ R hG hpull
  suffices ∀ T, T = Local.locallyMarked V (Stage.fieldPullbacks D) → ∀ h : Y ≤ T,
      Local.IsLocal (Local.Sub.homOfLE h) from
    this _ (locallyMarked_linkedMarking hG hpull hloc).symm _
  rintro T rfl h
  have e : Local.Sub.homOfLE h = (Local.degreesIso Y.toDiagram).inv ≫
        Local.diagonal.map (Local.imageToPoints (V := V) top hYV) ≫
          Local.pointsToMarks V ≫ Local.markToLocally V (Stage.fieldPullbacks D) hV := rfl
  rw [e]
  exact (Local.isLocal_of_isIso _).comp (hbar.comp
    ((Local.isLocal_of_isIso (Local.pointsToMarks V)).comp (Local.isLocal_of_levelwise fun d ↦
      (HigherCat.Bridge.isWeakEquivalence_iff _).1 (Local.isWeakEquivalence_markToLocally V
        (Stage.fieldPullbacks D) hV (isContractible_nerve_linkedMarking C R hG) d))))

include hlabel hsplit hpull hloc in
/-- **The Gamma step for one allowed set.** The members of the class inside one allowed open set
include locally in its linked narrow members. -/
theorem isLocal_singleSub_le_linkedNarrowSub
    (hle : Local.Sub.inter (singleSub hG) C ≤ Local.Sub.inter (linkedNarrowSub R hG) C) :
    Local.IsLocal (Local.Sub.homOfLE hle) :=
  isLocal_le_linkedNarrowSub hG le_rfl
    (fun σ τ u hτ h hC ↦ ⟨Tower.isHereditary_singleSub hG σ τ u hτ h.1, hC⟩) hlabel hsplit
    (fun _ _ ⟨N, c, h⟩ ↦ ⟨N, c, isSorted_of_isLinkedColouring hG h⟩) hpull hloc

end CobordismSingularities.Excision
