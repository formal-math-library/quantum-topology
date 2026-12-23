import Canon.CobordismLow.DimensionTwo.Proofs.Small.Gamma
import Canon.CobordismLow.Structured.Proofs.Assembly.Glue
import Canon.CobordismSingularities.Proofs.Excision.Linked
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Linked colours become labels

In a class `C` of families which is not hereditary a colouring gives the split family only when
linked points have one colour.  A colouring of a member of `C` is sorted for a subdiagram `Y`
when it is linked, by allowed open sets, and every piece in `C` of one colour lies in `Y`.  The
families of `C` with sorted labels map over every index by a weak equivalence to the members of
`C` with linked colourings, as soon as each linked colouring can be replaced by a sorted one.

## Main definitions

* `CobordismSingularities.Excision.IsSortedColouring C Y G R σ c`.
* `CobordismSingularities.Excision.sortedMarking`, `linkedMarking`: the two conditions.
* `CobordismSingularities.Excision.SortedSplitting`: the category of sorted splittings.

## Main results

* `CobordismSingularities.Excision.isWeakEquivalence_toPoint_linked`.
-/

open CategoryTheory Opposite Set Canon Canon.Bordism HigherCat
open scoped Topology

noncomputable section

namespace CobordismSingularities.Excision

open CobordismLow
open CobordismLow.Opens (fieldBord)
open CobordismLow.Tower (PartProperty IsPartProperty IsPartColouring Splitting labelAt splitField
  splitMarking isPiece_splitField)

variable {n : ℕ} {D : FieldType n} (C Y : Local.Sub (fieldBord D)) (G : PartProperty D)
  (R : Linkage D)

/-- A linked colouring by allowed parts whose one-coloured pieces in the class lie in `Y`. -/
def IsSortedColouring {m : ℕ} {k : Fin n → ℕ} {a : SimplexCategory}
    (σ : StructuredFamily (fieldStructure D) m k a) {N : ℕ} (c : σ.family.total → Fin N) : Prop :=
  IsLinkedColouring G R σ c ∧
    ∀ {d : Local.Index n} {L : SimplexCategoryᵒᵖ} (τ : ((fieldBord D).obj d).obj L)
      (u : C(Canon.TopologicalSimplex L.unop.len, Canon.TopologicalSimplex a.len))
      (hτ : Stage.IsPiece 0 σ (τ : StructuredFamily (fieldStructure D) _ _ _) u), C.Mem τ →
      (∀ p q : (StructuredFamily.family (τ : StructuredFamily (fieldStructure D) _ _ _)).total,
        c ⟨(p.1.1, u p.1.2), hτ.mem_total p.1 p.2⟩ =
          c ⟨(q.1.1, u q.1.2), hτ.mem_total q.1 q.2⟩) →
      Y.Mem τ

variable {C Y G R}

/-- Sorted colourings restrict to pieces. -/
theorem IsSortedColouring.piece (hG : IsPartProperty G) {m m' : ℕ} {k k' : Fin n → ℕ}
    {a b : SimplexCategory} {σ : StructuredFamily (fieldStructure D) m k a}
    {τ : StructuredFamily (fieldStructure D) m' k' b}
    {u : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)}
    (hτ : Stage.IsPiece 0 σ τ u) {N : ℕ} {c : σ.family.total → Fin N}
    (h : IsSortedColouring C Y G R σ c) :
    IsSortedColouring C Y G R τ fun p ↦ c ⟨(p.1.1, u p.1.2), hτ.mem_total p.1 p.2⟩ :=
  ⟨h.1.piece hG hτ, fun {_ _} ρ v hρ hC hmono ↦ h.2 ρ (u.comp v) (hτ.trans hρ) hC hmono⟩

/-- Equal families carry equal values at equal points. -/
theorem pointValue_congr {m : ℕ} {k : Fin n → ℕ} {a : SimplexCategory}
    {σ τ : StructuredFamily (fieldStructure D) m k a} (e : τ = σ) (p : τ.family.total)
    (q : σ.family.total) (h : p.1 = q.1) : pointValue τ p = pointValue σ q := by
  subst e
  rw [Subtype.ext h]

variable (C Y R) (hG : IsPartProperty G)

/-- The members of the class whose labels are sorted. -/
def sortedMarking : Local.Marking (fieldBord D) PUnit where
  Holds σ _ := C.Mem σ ∧ IsSortedColouring C Y G R (σ : StructuredFamily (fieldStructure D) _ _ _)
    (labelAt (StructuredFamily.family (σ : StructuredFamily (fieldStructure D) _ _ _)))
  pull {d L L'} f {σ} _ h := by
    have hf := Stage.isPiece_simplicial 0 f σ
    refine ⟨C.mem_map f h.1,
      (congrArg (IsSortedColouring C Y G R _) (funext fun p ↦ ?_)).mp (h.2.piece hG hf)⟩
    obtain ⟨-, β, hβ, hp⟩ := Tower.mem_part_labelAt _ p
    exact (Tower.labelAt_eq (σ := StructuredFamily.family
      (σ : StructuredFamily (fieldStructure D) _ _ _)) hp).trans (Option.some.inj hβ)

/-- The members of the class with linked colourings. -/
abbrev linkedMarking : Local.StableMarking (fieldBord D) PUnit :=
  Local.subMarking (Local.Sub.inter (linkedPartSub R hG) C)

variable {L : SimplexCategoryᵒᵖ} {d : Local.Index n}

/-- A sorted family has a linked colouring. -/
theorem sortedMarking_le {σ : ((fieldBord D).obj d).obj L} {S : PUnit}
    (h : (sortedMarking C Y R hG).Holds σ S) : (linkedMarking C R hG).Holds σ S :=
  ⟨⟨_, _, h.2.1⟩, h.1⟩

/-- The splittings of members of the class by sorted colourings. -/
def isSorted (L : SimplexCategoryᵒᵖ) (d : Local.Index n) :
    ObjectProperty (Splitting G L d) :=
  fun x ↦ C.Mem x.fam ∧
    IsSortedColouring C Y G R (x.fam : StructuredFamily (fieldStructure D) _ _ _) x.colour

/-- The category of sorted splittings. -/
abbrev SortedSplitting (G : PartProperty D) (L : SimplexCategoryᵒᵖ) (d : Local.Index n) : Type :=
  (isSorted C Y R (G := G) L d).FullSubcategory

variable {C Y R}

/-- Forgetting that the labels are sorted. -/
def forgetSorted : Local.MarkedArrow (sortedMarking C Y R hG) Local.allMarking L d ⥤
    Local.MarkedArrow (splitMarking hG) Local.allMarking L d where
  obj x := ⟨x.idx, x.fam, x.mark, x.out, x.source.2.1.1, trivial⟩
  map g := ⟨g.1, g.2⟩

/-- An arrow out of a sorted family gives a sorted splitting of its image. -/
theorem isSorted_ofArrow
    (x : Local.MarkedArrow (sortedMarking C Y R hG) Local.allMarking L d) :
    isSorted C Y R L d (Splitting.ofArrow hG ((forgetSorted hG).obj x)) :=
  ⟨C.mem_app x.out x.source.1, x.source.2.piece hG (Stage.isPiece_map 0 x.out x.fam)⟩

/-- Arrows to the sorted splittings of their images. -/
def ofSortedArrows :
    Local.MarkedArrow (sortedMarking C Y R hG) Local.allMarking L d ⥤ SortedSplitting C Y R G L d :=
  (isSorted C Y R L d).lift (forgetSorted hG ⋙ Splitting.ofArrows hG) (isSorted_ofArrow hG)

variable (hsplit : ∀ {L : SimplexCategoryᵒᵖ} {d : Local.Index n} (x : Splitting G L d),
    C.Mem x.fam → IsLinkedConst R (x.fam : StructuredFamily (fieldStructure D) _ _ _) x.colour →
      C.Mem (x.arrow hG).fam)

include hsplit in
/-- The family labelled by sorted colours has sorted labels. -/
theorem sortedMarking_arrow (x : SortedSplitting C Y R G L d) (S : PUnit) :
    (sortedMarking C Y R hG).Holds (x.obj.arrow hG).fam S := by
  let σ : StructuredFamily (fieldStructure D) _ _ _ := x.obj.fam
  refine ⟨hsplit x.obj x.property.1 x.property.2.1.2,
    (congrArg (IsSortedColouring C Y G R _) (funext fun p ↦ ?_)).mp
      (x.property.2.piece hG (isPiece_splitField σ x.obj.colour x.obj.isColouring.1))⟩
  exact (Tower.labelAt_eq ((Tower.mem_part_splitField σ _ x.obj.isColouring.1).2
    ⟨(Tower.mem_total_splitField σ _ x.obj.isColouring.1).1 p.2, rfl⟩)).symm

/-- Sorted splittings to the arrows out of the families labelled by their colours. -/
def toSortedArrows :
    SortedSplitting C Y R G L d ⥤
      Local.MarkedArrow (sortedMarking C Y R hG) Local.allMarking L d where
  obj x := ⟨(x.obj.arrow hG).idx, (x.obj.arrow hG).fam, PUnit.unit, (x.obj.arrow hG).out,
    sortedMarking_arrow hG hsplit x _, trivial⟩
  map η := ⟨((Splitting.toArrows hG).map η.hom).1, ((Splitting.toArrows hG).map η.hom).2⟩
  map_id x := Subtype.ext (congrArg Subtype.val ((Splitting.toArrows hG).map_id x.obj) :)
  map_comp η θ := Subtype.ext
    (congrArg Subtype.val ((Splitting.toArrows hG).map_comp η.hom θ.hom) :)

/-- An arrow maps to the split family of its image. -/
def toSortedSplit : 𝟭 (Local.MarkedArrow (sortedMarking C Y R hG) Local.allMarking L d) ⟶
    ofSortedArrows hG ⋙ toSortedArrows hG hsplit where
  app x := ⟨((Splitting.toSplit hG).app ((forgetSorted hG).obj x)).1,
    ((Splitting.toSplit hG).app ((forgetSorted hG).obj x)).2⟩
  naturality _ _ g := Subtype.ext
    (congrArg Subtype.val ((Splitting.toSplit hG).naturality ((forgetSorted hG).map g)) :)

/-- Sorted splittings to the members of the class with linked colourings. -/
def toLinkedPoints : SortedSplitting C Y R G L d ⥤
    Local.MarkedPoint (linkedMarking C R hG) L d where
  obj x := ⟨x.obj.fam, PUnit.unit, ⟨_, _, x.property.2.1⟩, x.property.1⟩
  map η := homOfLE ⟨η.hom.2.1, le_rfl⟩

variable (hlabel : ∀ {L : SimplexCategoryᵒᵖ} {d : Local.Index n}
    (σ : ((fieldBord D).obj d).obj L), C.Mem σ →
      IsLinkedConst R (σ : StructuredFamily (fieldStructure D) _ _ _)
        (labelAt (StructuredFamily.family (σ : StructuredFamily (fieldStructure D) _ _ _))))
  (hrefine : ∀ {L : SimplexCategoryᵒᵖ} {d : Local.Index n}
    (σ : ((fieldBord D).obj d).obj L), C.Mem σ → (linkedPartSub R hG).Mem σ →
      ∃ (N : ℕ) (c : (StructuredFamily.family
        (σ : StructuredFamily (fieldStructure D) _ _ _)).total → Fin N),
          IsSortedColouring C Y G R (σ : StructuredFamily (fieldStructure D) _ _ _) c)

include hrefine in
/-- A member of the class with a linked colouring has a sorted one. -/
theorem exists_sortedColouring (z : Local.MarkedPoint (linkedMarking C R hG) L d) :
    ∃ (N : ℕ) (c : (StructuredFamily.family
      (z.fam : StructuredFamily (fieldStructure D) _ _ _)).total → Fin N),
        IsSortedColouring C Y G R (z.fam : StructuredFamily (fieldStructure D) _ _ _) c :=
  hrefine z.fam z.holds.2 z.holds.1

/-- A chosen sorted splitting of a member of the class with a linked colouring. -/
def ofLinkedPoint (z : Local.MarkedPoint (linkedMarking C R hG) L d) :
    SortedSplitting C Y R G L d :=
  ⟨Splitting.ofColouring z.fam (exists_sortedColouring hG hrefine z).choose_spec.choose
      (exists_sortedColouring hG hrefine z).choose_spec.choose_spec.1.1, z.holds.2,
    by
      obtain ⟨hlink, hY⟩ := (exists_sortedColouring hG hrefine z).choose_spec.choose_spec
      refine ⟨⟨(Splitting.ofColouring z.fam _ hlink.1).isColouring, fun p q hpq htq hR ↦ ?_⟩,
        fun {_ _} τ u hτ hC hmono ↦ hY τ u hτ hC fun p q ↦
          congrArg Prod.snd (finProdFinEquiv.injective (hmono p q))⟩
      exact congrArg finProdFinEquiv
        (Prod.ext (hlabel z.fam z.holds.2 p q hpq htq hR) (hlink.2 p q hpq htq hR))⟩

/-- The chosen splittings, as a functor. -/
def ofLinkedPoints :
    Local.MarkedPoint (linkedMarking C R hG) L d ⥤ SortedSplitting C Y R G L d where
  obj := ofLinkedPoint hG (C := C) hlabel hrefine
  map g := eqToHom (congrArg (ofLinkedPoint hG hlabel hrefine)
    (Local.MarkedPoint.ext (leOfHom g).1 (Subsingleton.elim _ _)))
  map_id _ := eqToHom_refl _ _
  map_comp _ _ := (eqToHom_trans _ _).symm

/-- The pair of two sorted splittings of one family is sorted. -/
theorem isSorted_pair (x y : SortedSplitting C Y R G L d) (e : y.obj.fam = x.obj.fam) :
    isSorted C Y R L d (Splitting.pair x.obj y.obj e) := by
  obtain ⟨hC, ⟨⟨-, hlink⟩, hY⟩⟩ := x.property
  obtain ⟨-, ⟨⟨-, hlink'⟩, -⟩⟩ := y.property
  refine ⟨hC, ⟨(Splitting.pair x.obj y.obj e).isColouring, fun p q hpq htq hR ↦ ?_⟩,
    fun {_ _} τ u hτ hτC hmono ↦ hY τ u hτ hτC fun p q ↦
      congrArg Prod.fst (finProdFinEquiv.injective (hmono p q))⟩
  change finProdFinEquiv _ = finProdFinEquiv _
  rw [hlink p q hpq htq hR, hlink' (Splitting.samePoint x.obj y.obj e p)
    (Splitting.samePoint x.obj y.obj e q) hpq htq ?_]
  have hv : ∀ p, pointValue (y.obj.fam : StructuredFamily (fieldStructure D) _ _ _)
      (Splitting.samePoint x.obj y.obj e p) =
        pointValue (x.obj.fam : StructuredFamily (fieldStructure D) _ _ _) p := by
    intro p
    exact pointValue_congr e _ _ rfl
  exact ((hv p).symm ▸ (hv q).symm ▸ hR)

/-- Chosen sorted splittings of the families of sorted splittings. -/
abbrev chosen : SortedSplitting C Y R G L d ⥤ SortedSplitting C Y R G L d :=
  toLinkedPoints hG ⋙ ofLinkedPoints hG hlabel hrefine

/-- The refinement by the chosen sorted splitting. -/
def refineSorted : SortedSplitting C Y R G L d ⥤ SortedSplitting C Y R G L d where
  obj x := ⟨Splitting.pair x.obj ((chosen hG hlabel hrefine).obj x).obj rfl,
    isSorted_pair x ((chosen hG hlabel hrefine).obj x) rfl⟩
  map η := ObjectProperty.homMk
    (Splitting.pairMap η.hom ((chosen hG hlabel hrefine).map η).hom rfl rfl)
  map_id x := InducedCategory.hom_ext (Subtype.ext (by
    change Splitting.pairLabels _ _ = _
    rw [CategoryTheory.Functor.map_id]
    exact Splitting.pairLabels_id _ _))
  map_comp η θ := InducedCategory.hom_ext (Subtype.ext (by
    change Splitting.pairLabels _ _ = Splitting.pairLabels _ _ ≫ Splitting.pairLabels _ _
    rw [CategoryTheory.Functor.map_comp]
    exact Splitting.pairLabels_comp _ _ _ _))

/-- The refinements map to the splittings. -/
def refineSortedToId : refineSorted hG hlabel hrefine (L := L) (d := d) ⟶ 𝟭 _ where
  app _ := ObjectProperty.homMk (Splitting.fstHom _ _ _)
  naturality _ _ η := InducedCategory.hom_ext (Subtype.ext (Splitting.pairLabels_fst η.hom _))

/-- The refinements map to the chosen splittings. -/
def refineSortedToChosen :
    refineSorted hG hlabel hrefine (L := L) (d := d) ⟶ chosen hG hlabel hrefine where
  app _ := ObjectProperty.homMk (Splitting.sndHom _ _ _)
  naturality _ _ η := InducedCategory.hom_ext (Subtype.ext (Splitting.pairLabels_snd η.hom _))

/-- Nerves of the composites through a natural transformation of a refinement `F` to `P ⋙ Q`
and one to the identity are homotopic to the identity. -/
theorem homotopyClass_nerveMap_zigzag {J K M : Type} [SmallCategory J] [SmallCategory K]
    [SmallCategory M] (A : J ⥤ K) (T : K ⥤ J) (P : K ⥤ M) (Q : M ⥤ K) {F : K ⥤ K}
    (u : F ⟶ P ⋙ Q) (v : F ⟶ 𝟭 K) (w : 𝟭 J ⟶ A ⋙ T) :
    HomotopyClass.mk (nerveMap ((A ⋙ P) ⋙ (Q ⋙ T))) = HomotopyClass.mk (nerveMap (𝟭 J)) :=
  ((homotopyClass_nerveMap_eq (Functor.whiskerRight (Functor.whiskerLeft A u) T)).symm.trans
    (homotopyClass_nerveMap_eq (Functor.whiskerRight (Functor.whiskerLeft A v) T))).trans
    (homotopyClass_nerveMap_eq w).symm

include hsplit hlabel hrefine in
/-- **Linked colours become labels.** Over every index the arrows out of the sorted families of
the class map by a weak equivalence to its members with linked colourings. -/
theorem isWeakEquivalence_toPoint_linked (L : SimplexCategoryᵒᵖ) (d : Local.Index n) :
    HigherCat.IsWeakEquivalence (nerveMap (Local.toPoint (R := Local.allMarking) (L := L) (d := d)
      (sortedMarking_le C Y R hG))) := by
  let A := ofSortedArrows (C := C) (Y := Y) (R := R) hG (L := L) (d := d)
  let T := toSortedArrows (Y := Y) hG hsplit (L := L) (d := d)
  let s := ofLinkedPoints hG hlabel hrefine ⋙ T
  refine isWeakEquivalence_of_homotopyInverse _ (nerveMap s) ?_ ?_
  · rw [← nerveMap_comp, ← nerveMap_id]
    have e : A ⋙ toLinkedPoints hG = Local.toPoint (sortedMarking_le C Y R hG) :=
      Local.MarkedPoint.functor_ext (fun _ ↦ rfl) fun _ ↦ Subsingleton.elim _ _
    rw [← e]
    exact homotopyClass_nerveMap_zigzag A T (toLinkedPoints hG) (ofLinkedPoints hG hlabel hrefine)
      (refineSortedToChosen hG hlabel hrefine) (refineSortedToId hG hlabel hrefine)
      (toSortedSplit hG hsplit)
  · rw [← nerveMap_comp, ← nerveMap_id]
    refine congrArg (fun F ↦ HomotopyClass.mk (nerveMap F)) ?_
    exact Local.MarkedPoint.functor_ext (fun z ↦ Splitting.image_arrow hG _)
      fun _ ↦ Subsingleton.elim _ _

end CobordismSingularities.Excision
