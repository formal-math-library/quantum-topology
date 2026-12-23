/-
Algebras of subsets in the types with compatible tensor products.
-/
import Canon.InfinityCat.CompositeAlgebra
import Canon.Lemmas.InfinityCat.TypeFamiliesAlgebra
import Canon.InfinityCat.Models.TypeFamiliesSubfamily
import Canon.Lemmas.InfinityCat.ActCellBox
import Canon.Lemmas.InfinityCat.TruthValuesAlgebra
import Canon.Lemmas.InfinityCat.TruthValuesComposite

/-!
# Algebras of subsets in the types with compatible tensor products

In a pullback of the symmetric monoidal infinity-category of finite families of types, the
types with the disjoint union as tensor product, along the nerve of the cut functor from the
opposite of `Δⁿ`, a family of subsets of a type `S` indexed by the boxes of `I` and increasing
for the inclusion of boxes is an algebra over `Δⁿ_{/I}`: its value at an object over `I` is
the family of the subsets at the cells of the object, and all structure maps are inclusions.
Unlike the constant algebras it takes different values at different boxes.  Its value at a
morphism `ξ` from the corolla is the colimit of its values at the factorisations of `ξ` into
an active and a cellular morphism exactly when the subset at `ξ` is the union of the subsets
at the cells of the factorisations and, for every point, the cells whose subset contains the
point are connected.  For `n = 1` and `I = [2]` this says that the subset at `(0, 2)` is the
pushout of the subsets at `(0, 1)` and `(1, 2)` along the subset at `(1, 1)`: it is their
union, and their intersection is the subset at `(1, 1)`.

## Main definitions and results

* `InfinityCat.TypeFam.setAlg`, `InfinityCat.TypeFam.isDeltaAlg_setAlg`: the algebra of an
  increasing family of subsets.
* `InfinityCat.TypeFam.exists_composite_setAlg_iff`: the colimit over the factorisations of a
  morphism from the corolla.
* `InfinityCat.TypeFam.forall_setCellRel_two_iff`: the case `n = 1`, `I = [2]`.
* `InfinityCat.TypeFam.twoSets`: the family on the intervals of `[2]` given by four subsets.
-/

open CategoryTheory SSet Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

namespace TypeFam

section Box

variable {n : ℕ} {C : SSet.{1}} {t : C ⟶ nerve TypeFam} {p : C ⟶ NDelta.{1} n}
  (sq : IsPullback t p proj (NDelta.cut.{1} n)) (I : Fin n → SimplexCategory) {S : Type}
  (P : (DeltaN.corolla.{1} n ⟶ DeltaN.of I) → Set S)

/-- The subsets over an object `x` of `Δⁿ` over `I` given by a family of subsets of `S`
indexed by the morphisms from the corolla to `I`: the subset at a cell of `x` is the member of
the family at the restriction of `x` to this cell. -/
def boxSets (x : (Over (DeltaN.of.{1} I))ᵒᵖ)
    (a : Fin (((Over.forget (DeltaN.of.{1} I)).op ⋙ DeltaN.cut n).obj x).card) : Set S :=
  P (DeltaN.cellHom.{1} x.unop.left.shape ((DeltaN.cellEquiv x.unop.left.shape).symm a) ≫
    x.unop.hom)

variable {I P}

/-- The subsets of a family that increases for the inclusion of boxes increase along the
morphisms over `I`. -/
theorem boxSets_mono (hP : ∀ ξ ξ', DeltaN.BoxLE ξ ξ' → P ξ ⊆ P ξ')
    {x x' : (Over (DeltaN.of.{1} I))ᵒᵖ} (f : x ⟶ x')
    (a : Fin (((Over.forget (DeltaN.of.{1} I)).op ⋙ DeltaN.cut n).obj x).card)
    (a' : Fin (((Over.forget (DeltaN.of.{1} I)).op ⋙ DeltaN.cut n).obj x').card)
    (h : ((Over.forget (DeltaN.of.{1} I)).op ⋙ DeltaN.cut n).map f a = some a') :
    boxSets I P x a ⊆ boxSets I P x' a' := by
  obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv x.unop.left.shape).surjective a
  obtain ⟨c', rfl⟩ := (DeltaN.cellEquiv x'.unop.left.shape).surjective a'
  have hb := DeltaN.boxLE_of_cut_map_eq_some f.unop.left x.unop.hom c c' h
  have hw : f.unop.left ≫ x.unop.hom = x'.unop.hom := Over.w f.unop
  have hb' : DeltaN.BoxLE (DeltaN.cellHom.{1} x.unop.left.shape c ≫ x.unop.hom)
      (DeltaN.cellHom.{1} x'.unop.left.shape c' ≫ x'.unop.hom) :=
    (congrArg (fun y => DeltaN.BoxLE (DeltaN.cellHom.{1} x.unop.left.shape c ≫ x.unop.hom)
      (DeltaN.cellHom.{1} x'.unop.left.shape c' ≫ y)) hw).mp hb
  unfold boxSets
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact hP _ _ hb'

variable (I P)

/-- The map from the nerve of the opposite of `Δⁿ_{/I}` to a pullback of the finite families
of types along the nerve of the cut functor given by a family of subsets of `S` indexed by the
morphisms from the corolla to `I` and increasing for the inclusion of boxes: it sends `x` to
the family of the subsets at the cells of `x`. -/
noncomputable def setAlg (hP : ∀ ξ ξ', DeltaN.BoxLE ξ ξ' → P ξ ⊆ P ξ') :
    NDelta.over.{1} I ⟶ C :=
  subMap (Φ₀ := DeltaN.cut n) sq (Over.forget (DeltaN.of.{1} I)).op (boxSets I P)
    fun f a a' h => boxSets_mono hP f a a' h

variable {I P} (hP : ∀ ξ ξ', DeltaN.BoxLE ξ ξ' → P ξ ⊆ P ξ')

/-- The map of an increasing family of subsets is an algebra over `Δⁿ_{/I}`: along an inert
morphism the subset at a cell and the subset at its image are the same. -/
theorem isDeltaAlg_setAlg : IsDeltaAlg (NDelta.overProj I) p (setAlg sq I P hP) := by
  refine ⟨subMap_snd (Φ₀ := DeltaN.cut n) sq _ _ _, fun e _ hin => ?_⟩
  obtain ⟨x, x', f, rfl⟩ := ComposableArrows.mk₁_surjective e
  refine isCoCartesianEdge_subMap (Φ₀ := DeltaN.cut n) sq _ _ _ f
    (DeltaN.existsUnique_cut_map_eq_some_of_isInert hin) fun a a' ha => ?_
  obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv x.unop.left.shape).surjective a
  obtain ⟨c', rfl⟩ := (DeltaN.cellEquiv x'.unop.left.shape).surjective a'
  have he := DeltaN.cellHom_comp_eq_of_isInert hin c c' ha
  have hw : f.unop.left ≫ x.unop.hom = x'.unop.hom := Over.w f.unop
  unfold boxSets
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have e : DeltaN.cellHom.{1} x'.unop.left.shape c' ≫ x'.unop.hom =
      DeltaN.cellHom.{1} x.unop.left.shape c ≫ x.unop.hom :=
    (congrArg (DeltaN.cellHom.{1} x'.unop.left.shape c' ≫ ·) hw.symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ x.unop.hom) he))
  rw [e]

end Box

section Composite

variable {n : ℕ} {C : SSet.{1}} {t : C ⟶ nerve TypeFam} {p : C ⟶ NDelta.{1} n}
  (sq : IsPullback t p proj (NDelta.cut.{1} n)) {I : Fin n → SimplexCategory} {S : Type}
  {P : (DeltaN.corolla.{1} n ⟶ DeltaN.of I) → Set S}
  (hP : ∀ ξ ξ', DeltaN.BoxLE ξ ξ' → P ξ ⊆ P ξ') (ξ : DeltaN.corolla.{1} n ⟶ DeltaN.of I)

/-- The subset of a family at a cell of an object over `I`, for the number of the cell. -/
theorem mem_boxSets_cellEquiv_iff {X : DeltaN.{1} n} (x : X ⟶ DeltaN.of I)
    (c : DeltaN.Cell X.shape) (s : S) :
    s ∈ boxSets I P (op (Over.mk x)) (DeltaN.cellEquiv X.shape c) ↔
      s ∈ P (DeltaN.cellHom.{1} X.shape c ≫ x) :=
  iff_of_eq (congrArg (fun c' => s ∈ P (DeltaN.cellHom.{1} X.shape c' ≫ x))
    ((DeltaN.cellEquiv X.shape).symm_apply_apply c))

/-- The subset of a family at the cell of a morphism `ξ` from the corolla, seen as an object
over `I`, is the subset at `ξ`. -/
theorem mem_boxSets_mk_iff (i : Fin (DeltaN.numCells (DeltaN.corolla.{1} n).shape)) (s : S) :
    s ∈ boxSets I P (op (Over.mk ξ)) i ↔ s ∈ P ξ :=
  iff_of_eq (congrArg (fun ζ => s ∈ P ζ)
    ((congrArg (· ≫ ξ) (DeltaN.cellHom_corolla _)).trans (Category.id_comp ξ)))

variable (P) in
/-- The relation between the cells of the factorisations of `ξ` whose subset contains a point
`s`: such a cell is related to the cells to which it is related as a cell. -/
def SetCellRel (s : S) (q q' : (a : DeltaN.ActCell ξ) × DeltaN.Cell a.mid.shape) : Prop :=
  s ∈ P (DeltaN.cellHom.{1} q.1.mid.shape q.2 ≫ q.1.cell) ∧ DeltaN.ActCell.CellRel q q'

/-- The diagram of the families of subsets at the factorisations of `ξ`. -/
abbrev actFam : (DeltaN.ActCell ξ)ᵒᵖ ⥤ TypeFam :=
  (DeltaN.ActCell.toOver ξ).op ⋙
    subFam ((Over.forget (DeltaN.of.{1} I)).op ⋙ DeltaN.cut n) (boxSets I P)
      fun f a a' h => boxSets_mono hP f a a' h

/-- The morphisms of the factorisations of `ξ` relate the points of the families of subsets
as they relate the cells: a point of the subset at a cell is related to the same point of the
subset at a related cell. -/
theorem totalRel_actFam_iff (q q' : (a : DeltaN.ActCell ξ) × DeltaN.Cell a.mid.shape)
    (σ : ↥(boxSets I P (op (Over.mk q.1.cell)) (DeltaN.cellEquiv q.1.mid.shape q.2)))
    (σ' : ↥(boxSets I P (op (Over.mk q'.1.cell)) (DeltaN.cellEquiv q'.1.mid.shape q'.2))) :
    TotalRel (actFam hP ξ) ⟨op q.1, ⟨DeltaN.cellEquiv q.1.mid.shape q.2, σ⟩⟩
        ⟨op q'.1, ⟨DeltaN.cellEquiv q'.1.mid.shape q'.2, σ'⟩⟩ ↔
      DeltaN.ActCell.CellRel q q' ∧ (σ' : S) = σ := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨h1, h2⟩ := (subFam_map_eq_some_iff
      (Φ := (Over.forget (DeltaN.of.{1} I)).op ⋙ DeltaN.cut n)
      (fun f a a' h => boxSets_mono hP f a a' h) ((DeltaN.ActCell.toOver ξ).op.map f) _ _).1 hf
    exact ⟨⟨f.unop, (DeltaN.cut_map_eq_some_iff f.unop.1 q.2 q'.2).1 h1⟩, h2⟩
  · rintro ⟨⟨g, hg⟩, h2⟩
    exact ⟨g.op, (subFam_map_eq_some_iff (Φ := (Over.forget (DeltaN.of.{1} I)).op ⋙ DeltaN.cut n)
      (fun f a a' h => boxSets_mono hP f a a' h) ((DeltaN.ActCell.toOver ξ).op.map g.op) _ _).2
      ⟨(DeltaN.cut_map_eq_some_iff g.1 q.2 q'.2).2 hg, h2⟩⟩

/-- If the points of the families of subsets at two cells are joined by a chain of morphisms
of factorisations, they are the same point of `S`, and the cells are joined by a chain of
relations between cells whose subsets contain this point. -/
theorem eqvGen_setCellRel_of_eqvGen_totalRel
    (w w' : Σ j : (DeltaN.ActCell ξ)ᵒᵖ, Σ i : Fin (DeltaN.numCells j.unop.mid.shape),
      ↥(boxSets I P (op (Over.mk j.unop.cell)) i))
    (h : Relation.EqvGen (TotalRel (actFam hP ξ)) w w') :
    (w.2.2 : S) = w'.2.2 ∧ Relation.EqvGen (SetCellRel P ξ (w.2.2 : S))
      ⟨w.1.unop, (DeltaN.cellEquiv w.1.unop.mid.shape).symm w.2.1⟩
      ⟨w'.1.unop, (DeltaN.cellEquiv w'.1.unop.mid.shape).symm w'.2.1⟩ := by
  induction h with
  | rel w w' h =>
    obtain ⟨⟨a⟩, i, σ⟩ := w
    obtain ⟨⟨a'⟩, i', σ'⟩ := w'
    obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv a.mid.shape).surjective i
    obtain ⟨c', rfl⟩ := (DeltaN.cellEquiv a'.mid.shape).surjective i'
    obtain ⟨hrel, hs⟩ := (totalRel_actFam_iff hP ξ ⟨a, c⟩ ⟨a', c'⟩ σ σ').1 h
    refine ⟨hs.symm, Relation.EqvGen.rel _ _ ⟨?_, ?_⟩⟩
    · exact (mem_boxSets_cellEquiv_iff a.cell _ _).1
        ((congrArg (fun j => (σ : S) ∈ boxSets I P (op (Over.mk a.cell)) j)
          ((DeltaN.cellEquiv a.mid.shape).apply_symm_apply _).symm).mp σ.2)
    · rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact hrel
  | refl w => exact ⟨rfl, Relation.EqvGen.refl _⟩
  | symm w w' _ ih => exact ⟨ih.1.symm, ih.1 ▸ ih.2.symm⟩
  | trans w w' w'' _ _ ih₁ ih₂ => exact ⟨ih₁.1.trans ih₂.1, ih₁.2.trans _ _ _ (ih₁.1 ▸ ih₂.2)⟩

/-- If two cells are joined by a chain of relations between cells whose subsets contain a
point `s`, then `s` lies in the subset of one exactly when it lies in the subset of the other,
and then the two copies of `s` are joined by a chain of morphisms of factorisations. -/
theorem eqvGen_totalRel_of_eqvGen_setCellRel (s : S)
    (q q' : (a : DeltaN.ActCell ξ) × DeltaN.Cell a.mid.shape)
    (h : Relation.EqvGen (SetCellRel P ξ s) q q') :
    (s ∈ P (DeltaN.cellHom.{1} q.1.mid.shape q.2 ≫ q.1.cell) ↔
        s ∈ P (DeltaN.cellHom.{1} q'.1.mid.shape q'.2 ≫ q'.1.cell)) ∧
      ∀ (hs : s ∈ boxSets I P (op (Over.mk q.1.cell)) (DeltaN.cellEquiv q.1.mid.shape q.2))
        (hs' : s ∈ boxSets I P (op (Over.mk q'.1.cell))
          (DeltaN.cellEquiv q'.1.mid.shape q'.2)),
        Relation.EqvGen (TotalRel (actFam hP ξ))
          ⟨op q.1, ⟨DeltaN.cellEquiv q.1.mid.shape q.2, ⟨s, hs⟩⟩⟩
          ⟨op q'.1, ⟨DeltaN.cellEquiv q'.1.mid.shape q'.2, ⟨s, hs'⟩⟩⟩ := by
  induction h with
  | rel q q' h =>
    obtain ⟨hs, g, hg⟩ := h
    have hb := (congrArg (fun y => DeltaN.BoxLE
      (DeltaN.cellHom.{1} q.1.mid.shape q.2 ≫ q.1.cell)
      (DeltaN.cellHom.{1} q'.1.mid.shape q'.2 ≫ y)) g.2.2).mp
        (DeltaN.boxLE_of_cut_map_eq_some g.1 q.1.cell q.2 q'.2
          ((DeltaN.cut_map_eq_some_iff g.1 q.2 q'.2).2 hg))
    exact ⟨iff_of_true hs (hP _ _ hb hs), fun h1 h2 => Relation.EqvGen.rel _ _
      ((totalRel_actFam_iff hP ξ q q' ⟨s, h1⟩ ⟨s, h2⟩).2 ⟨⟨g, hg⟩, rfl⟩)⟩
  | refl q => exact ⟨Iff.rfl, fun _ _ => Relation.EqvGen.refl _⟩
  | symm q q' _ ih => exact ⟨ih.1.symm, fun h1 h2 => (ih.2 h2 h1).symm⟩
  | trans q q' q'' _ _ ih₁ ih₂ =>
    refine ⟨ih₁.1.trans ih₂.1, fun h1 h2 => ?_⟩
    have hmid : s ∈ boxSets I P (op (Over.mk q'.1.cell))
        (DeltaN.cellEquiv q'.1.mid.shape q'.2) :=
      (mem_boxSets_cellEquiv_iff q'.1.cell q'.2 s).2
        (ih₁.1.1 ((mem_boxSets_cellEquiv_iff q.1.cell q.2 s).1 h1))
    exact (ih₁.2 h1 hmid).trans _ _ _ (ih₂.2 hmid h2)

/-- The cut functor sends the leg of the cocone of the factorisations of `ξ` at a
factorisation to the map that sends every cell to the cell of the corolla. -/
theorem cut_map_cocone_eq_some (a : DeltaN.ActCell ξ) (i : Fin (DeltaN.numCells a.mid.shape))
    (i₀ : Fin (DeltaN.numCells (DeltaN.corolla.{1} n).shape)) :
    ((Over.forget (DeltaN.of.{1} I)).op ⋙ DeltaN.cut n).map
      ((DeltaN.ActCell.cocone ξ).ι.app (op a)) i = some i₀ := by
  obtain ⟨i', hi'⟩ := Option.ne_none_iff_exists'.1
    (DeltaN.cut_map_ne_none_of_isActive a.2.1 i)
  exact hi'.trans (congrArg some (DeltaN.eq_of_numCells_corolla.{1} i' i₀))

/-- The partial map of the family of subsets at the leg of the cocone of the factorisations
of `ξ` at a factorisation sends a point of the subset at a cell to the same point of the
subset at `ξ`. -/
theorem subFam_map_cocone_eq_some_iff (a : DeltaN.ActCell ξ)
    (y : Σ i : Fin (DeltaN.numCells a.mid.shape), ↥(boxSets I P (op (Over.mk a.cell)) i))
    (z : Σ i : Fin (DeltaN.numCells (DeltaN.corolla.{1} n).shape),
      ↥(boxSets I P (op (Over.mk ξ)) i)) :
    ((subFam ((Over.forget (DeltaN.of.{1} I)).op ⋙ DeltaN.cut n) (boxSets I P)
        fun f a a' h => boxSets_mono hP f a a' h).map
          ((DeltaN.ActCell.cocone ξ).ι.app (op a))).1.2 y = some z ↔ (z.2 : S) = y.2 :=
  (subFam_map_eq_some_iff (Φ := (Over.forget (DeltaN.of.{1} I)).op ⋙ DeltaN.cut n)
    (fun f a a' h => boxSets_mono hP f a a' h) ((DeltaN.ActCell.cocone ξ).ι.app (op a))
    y z).trans (and_iff_right (cut_map_cocone_eq_some ξ a y.1 z.1))

include sq in
/-- **The algebra of an increasing family of subsets is composite at `ξ` exactly when the
subset at `ξ` is the colimit of the subsets at the cells.**  In a pullback of the finite
families of types along the nerve of the cut functor, the values of the algebra of an
increasing family of subsets on the factorisations of a morphism `ξ` from the corolla into an
active and a cellular morphism, pushed forward to the underlying infinity-category, have a
colimit cocone with vertex the subset at `ξ`, in the form asked of a composite algebra, if and
only if every point of the subset at `ξ` lies in the subset at a cell of some factorisation,
and any two cells whose subsets contain a given point are joined by a chain of relations
between cells whose subsets contain the point. -/
theorem exists_composite_setAlg_iff :
    (∃ (G : nerve (DeltaN.ActCell ξ)ᵒᵖ ⊗ Δ[2] ⟶ C)
      (h : nerve (DeltaN.ActCell ξ)ᵒᵖ ⊗ Δ[1] ⟶ (deltaUnderlying n p : SSet.{1}))
      (x : (deltaUnderlying n p : SSet.{1}) _⦋0⦌),
      (_ ◁ stdSimplex.δ 1) ≫ G = nerveCocone (DeltaN.ActCell.cocone ξ) ≫ setAlg sq I P hP ∧
        IsActivePushforward p ((_ ◁ stdSimplex.δ 2) ≫ G) ∧
        (_ ◁ stdSimplex.δ 0) ≫ G = h ≫ (deltaUnderlying n p).ι ∧ IsColimitCocone h x) ↔
      (∀ s ∈ P ξ, ∃ (a : DeltaN.ActCell ξ) (c : DeltaN.Cell a.mid.shape),
        s ∈ P (DeltaN.cellHom.{1} a.mid.shape c ≫ a.cell)) ∧
      ∀ (s : S) (q q' : (a : DeltaN.ActCell ξ) × DeltaN.Cell a.mid.shape),
        s ∈ P (DeltaN.cellHom.{1} q.1.mid.shape q.2 ≫ q.1.cell) →
          s ∈ P (DeltaN.cellHom.{1} q'.1.mid.shape q'.2 ≫ q'.1.cell) →
            Relation.EqvGen (SetCellRel P ξ s) q q' := by
  have h₀ : 0 < DeltaN.numCells (DeltaN.corolla.{1} n).shape := by
    rw [DeltaN.numCells_corolla.{1} n]
    exact Nat.one_pos
  constructor
  · rintro ⟨G, h, x, h1, h2, h0, hcol⟩
    have : Nonempty (DeltaN.ActCell ξ)ᵒᵖ := ⟨op (DeltaN.ActCell.padded ξ)⟩
    have hG₁ : (nerve (DeltaN.ActCell ξ)ᵒᵖ ◁ stdSimplex.δ 1) ≫ G ≫ t =
        nerveHomotopy ((subFam ((Over.forget (DeltaN.of.{1} I)).op ⋙ DeltaN.cut n)
          (boxSets I P) fun f a a' h => boxSets_mono hP f a a' h).mapCocone
            (DeltaN.ActCell.cocone ξ)).ι :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ t) h1).trans
        ((Category.assoc _ _ _).trans ((congrArg (nerveCocone (DeltaN.ActCell.cocone ξ) ≫ ·)
          (subMap_fst (Φ₀ := DeltaN.cut n) sq _ _ _)).trans
            (nerveCocone_comp_nerveMap (DeltaN.ActCell.cocone ξ) _))))
    obtain ⟨hsurj, hconn⟩ := exists_and_eqvGen_totalRel_of_isColimitCocone
      (Φ₀ := DeltaN.cut n) sq _ (NDelta.cut_corolla n) hG₁
      (fun j => (h2 (nerveEquiv.symm j)).1) h0 hcol
    refine ⟨fun s hs => ?_, fun s q q' hs hs' => ?_⟩
    · obtain ⟨j, y, hy⟩ := hsurj ⟨⟨0, h₀⟩, ⟨s, (mem_boxSets_mk_iff ξ _ s).2 hs⟩⟩
      obtain ⟨i, σ⟩ : Σ i : Fin (DeltaN.numCells j.unop.mid.shape),
        ↥(boxSets I P (op (Over.mk j.unop.cell)) i) := y
      have hys : s = σ := (subFam_map_cocone_eq_some_iff hP ξ j.unop ⟨i, σ⟩ _).1 hy
      exact ⟨j.unop, (DeltaN.cellEquiv j.unop.mid.shape).symm i, hys.symm ▸ σ.2⟩
    · have hs₁ : s ∈ boxSets I P (op (Over.mk q.1.cell))
          (DeltaN.cellEquiv q.1.mid.shape q.2) := (mem_boxSets_cellEquiv_iff q.1.cell q.2 s).2 hs
      have hs₂ : s ∈ boxSets I P (op (Over.mk q'.1.cell))
          (DeltaN.cellEquiv q'.1.mid.shape q'.2) :=
        (mem_boxSets_cellEquiv_iff q'.1.cell q'.2 s).2 hs'
      have hs₀ : s ∈ boxSets I P (op (Over.mk ξ)) ⟨0, h₀⟩ :=
        boxSets_mono hP ((DeltaN.ActCell.cocone ξ).ι.app (op q.1)) _ _
          (cut_map_cocone_eq_some ξ q.1 _ ⟨0, h₀⟩) hs₁
      have key := (eqvGen_setCellRel_of_eqvGen_totalRel hP ξ
        ⟨op q.1, ⟨DeltaN.cellEquiv q.1.mid.shape q.2, ⟨s, hs₁⟩⟩⟩
        ⟨op q'.1, ⟨DeltaN.cellEquiv q'.1.mid.shape q'.2, ⟨s, hs₂⟩⟩⟩
        (hconn (op q.1) (op q'.1) ⟨DeltaN.cellEquiv q.1.mid.shape q.2, ⟨s, hs₁⟩⟩
          ⟨DeltaN.cellEquiv q'.1.mid.shape q'.2, ⟨s, hs₂⟩⟩ ⟨⟨0, h₀⟩, ⟨s, hs₀⟩⟩
          ((subFam_map_cocone_eq_some_iff hP ξ q.1 _ _).2 rfl)
          ((subFam_map_cocone_eq_some_iff hP ξ q'.1 _ _).2 rfl))).2
      simp only [Equiv.symm_apply_apply] at key
      exact key
  · rintro ⟨hsurj, hconn⟩
    obtain ⟨G, h, x, hG₁, hG₂, hG₀, hcol⟩ := exists_prism_subFam (Φ₀ := DeltaN.cut n) sq
      (Over.forget (DeltaN.of.{1} I)).op (boxSets I P)
      (fun f a a' h => boxSets_mono hP f a a' h) (DeltaN.ActCell.cocone ξ)
      (fun j x => Option.ne_none_iff_isSome.1
        (DeltaN.cut_map_ne_none_of_isActive j.unop.2.1 x))
      (DeltaN.numCells_corolla.{1} n)
      (fun z => by
        obtain ⟨i, σ⟩ : Σ i : Fin (DeltaN.numCells (DeltaN.corolla.{1} n).shape),
          ↥(boxSets I P (op (Over.mk ξ)) i) := z
        obtain ⟨a, c, hc⟩ := hsurj σ ((mem_boxSets_mk_iff ξ i _).1 σ.2)
        exact ⟨op a, ⟨DeltaN.cellEquiv a.mid.shape c,
          ⟨σ, (mem_boxSets_cellEquiv_iff a.cell c _).2 hc⟩⟩,
          (subFam_map_cocone_eq_some_iff hP ξ a _ ⟨i, σ⟩).2 rfl⟩)
      (fun j j' y y' z hy hy' => by
        obtain ⟨i, σ⟩ : Σ i : Fin (DeltaN.numCells j.unop.mid.shape),
          ↥(boxSets I P (op (Over.mk j.unop.cell)) i) := y
        obtain ⟨i', σ'⟩ : Σ i : Fin (DeltaN.numCells j'.unop.mid.shape),
          ↥(boxSets I P (op (Over.mk j'.unop.cell)) i) := y'
        obtain ⟨i₀, τ⟩ : Σ i : Fin (DeltaN.numCells (DeltaN.corolla.{1} n).shape),
          ↥(boxSets I P (op (Over.mk ξ)) i) := z
        have hys : (τ : S) = σ := (subFam_map_cocone_eq_some_iff hP ξ j.unop ⟨i, σ⟩ ⟨i₀, τ⟩).1 hy
        have hys' : (τ : S) = σ' :=
          (subFam_map_cocone_eq_some_iff hP ξ j'.unop ⟨i', σ'⟩ ⟨i₀, τ⟩).1 hy'
        obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv j.unop.mid.shape).surjective i
        obtain ⟨c', rfl⟩ := (DeltaN.cellEquiv j'.unop.mid.shape).surjective i'
        obtain ⟨s, hs⟩ := σ
        obtain ⟨s', hs'⟩ := σ'
        obtain rfl : s = s' := hys.symm.trans hys'
        exact (eqvGen_totalRel_of_eqvGen_setCellRel hP ξ s ⟨j.unop, c⟩ ⟨j'.unop, c'⟩
          (hconn s ⟨j.unop, c⟩ ⟨j'.unop, c'⟩ ((mem_boxSets_cellEquiv_iff j.unop.cell c s).1 hs)
            ((mem_boxSets_cellEquiv_iff j'.unop.cell c' s).1 hs'))).2 hs hs')
    refine ⟨G, h, x, hG₁, fun k => ?_, hG₀, hcol⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = nerveEquiv.symm j :=
      ⟨nerveEquiv k, (nerveEquiv.symm_apply_apply k).symm⟩
    exact ⟨(hG₂ j).1, (congrArg NDelta.IsActiveEdge (hG₂ j).2).mpr j.unop.2.1⟩

/-- For a cellular morphism `ξ` from the corolla the two conditions on an increasing family of
subsets hold: the factorisation of `ξ` through the corolla is initial, and its one cell has
the subset at `ξ`. -/
theorem setCellRel_of_isCellular (hξ : DeltaN.IsCellular ξ) :
    (∀ s ∈ P ξ, ∃ (a : DeltaN.ActCell ξ) (c : DeltaN.Cell a.mid.shape),
        s ∈ P (DeltaN.cellHom.{1} a.mid.shape c ≫ a.cell)) ∧
      ∀ (s : S) (q q' : (a : DeltaN.ActCell ξ) × DeltaN.Cell a.mid.shape),
        s ∈ P (DeltaN.cellHom.{1} q.1.mid.shape q.2 ≫ q.1.cell) →
          s ∈ P (DeltaN.cellHom.{1} q'.1.mid.shape q'.2 ≫ q'.1.cell) →
            Relation.EqvGen (SetCellRel P ξ s) q q' :=
  ⟨fun s hs => ⟨DeltaN.ActCell.ofCellular.{1} ξ hξ, fun _ => (0 : Fin 1),
      (congrArg (fun ζ => s ∈ P ζ) ((congrArg (· ≫ ξ) (DeltaN.cellHom_corolla _)).trans
        (Category.id_comp ξ))).mpr hs⟩,
    fun _ q q' hs hs' =>
      (Relation.EqvGen.rel _ _ ⟨hs, DeltaN.ActCell.cellRel_ofCellular hξ q⟩).trans _ _ _
        (Relation.EqvGen.rel _ _ ⟨hs', DeltaN.ActCell.cellRel_ofCellular hξ q'⟩).symm⟩

/-- In the types with `n` compatible tensor products, the value of the algebra of an
increasing family of subsets at a morphism `ξ` from the corolla, seen as an object over `I`,
is the subset at `ξ`. -/
theorem deltaVal_setAlg :
    deltaVal ((setAlg (isPullback_deltaProj n) I P hP).app (op ⦋0⦌)
      (nerveEquiv.symm (op (Over.mk ξ)))) = single.obj ↥(P ξ) :=
  ((Equiv.eq_symm_apply nerveEquiv).1
    (subMap_app_symm (Φ₀ := DeltaN.cut n) (isPullback_deltaProj n) _ _ _ (op (Over.mk ξ)))).trans
    ((congrArg (TypeFam.mk (DeltaN.numCells (DeltaN.corolla.{1} n).shape))
      (funext fun i => congrArg (fun T : Set S => (↥T : Type))
        (Set.ext fun s => mem_boxSets_mk_iff ξ i s))).trans
      (congrArg (fun k => (⟨k, fun _ => ↥(P ξ)⟩ : TypeFam)) (DeltaN.numCells_corolla.{1} n)))

end Composite

section Two

variable {S : Type} {P : (DeltaN.corolla.{1} 1 ⟶ DeltaN.of DeltaN.two) → Set S}
  (hP : ∀ ξ ξ', DeltaN.BoxLE ξ ξ' → P ξ ⊆ P ξ')

include hP in
/-- For `n = 1` and `I = [2]`, the two conditions on an increasing family of subsets at the
morphism `ξ` from `[1]` onto the end points of `[2]` say that the subset at `(0, 2)` is the
pushout of the subsets at `(0, 1)` and `(1, 2)` along the subset at `(1, 1)`: a point of the
subset at `(0, 2)` lies in the subset at `(0, 1)` or in the subset at `(1, 2)`, and a point of
both lies in the subset at `(1, 1)`. -/
theorem setCellRel_ends_iff (ξ : DeltaN.corolla.{1} 1 ⟶ DeltaN.of DeltaN.two)
    (h₀ : (ξ 0).toOrderHom 0 = 0) (h₁ : (ξ 0).toOrderHom 1 = 2) :
    ((∀ s ∈ P ξ, ∃ (a : DeltaN.ActCell ξ) (c : DeltaN.Cell a.mid.shape),
        s ∈ P (DeltaN.cellHom.{1} a.mid.shape c ≫ a.cell)) ∧
      ∀ (s : S) (q q' : (a : DeltaN.ActCell ξ) × DeltaN.Cell a.mid.shape),
        s ∈ P (DeltaN.cellHom.{1} q.1.mid.shape q.2 ≫ q.1.cell) →
          s ∈ P (DeltaN.cellHom.{1} q'.1.mid.shape q'.2 ≫ q'.1.cell) →
            Relation.EqvGen (SetCellRel P ξ s) q q') ↔
      P ξ ⊆ P (fun _ => SimplexCategory.mkOfLe (n := 2) 0 1 (by decide)) ∪
          P (fun _ => SimplexCategory.mkOfLe (n := 2) 1 2 (by decide)) ∧
        P (fun _ => SimplexCategory.mkOfLe (n := 2) 0 1 (by decide)) ∩
          P (fun _ => SimplexCategory.mkOfLe (n := 2) 1 2 (by decide)) ⊆
            P (fun _ => SimplexCategory.mkOfLe (n := 2) 1 1 (by decide)) := by
  have hk : ∀ k : Fin 1, k = 0 := fun k => Subsingleton.elim k 0
  -- the cells of the factorisation through `[2]` and the middle cell of the one through `[3]`
  have b₀ : ∀ s, s ∈ P (DeltaN.cellHom.{1} (DeltaN.ActCell.ofEnds.{1} ξ h₀ h₁).mid.shape
      (fun _ => (0 : Fin 2)) ≫ (DeltaN.ActCell.ofEnds.{1} ξ h₀ h₁).cell) ↔
      s ∈ P (fun _ => SimplexCategory.mkOfLe (n := 2) 0 1 (by decide)) := fun s =>
    ⟨fun h => hP _ _ ((DeltaN.boxLE_cellHom_comp_iff _ _ _).2 fun _ => ⟨le_refl _, le_refl _⟩) h,
      fun h => hP _ _ ((DeltaN.boxLE_iff_cellHom_comp _ _ _).2 fun _ =>
        ⟨le_refl _, le_refl _⟩) h⟩
  have b₁ : ∀ s, s ∈ P (DeltaN.cellHom.{1} (DeltaN.ActCell.ofEnds.{1} ξ h₀ h₁).mid.shape
      (fun _ => (1 : Fin 2)) ≫ (DeltaN.ActCell.ofEnds.{1} ξ h₀ h₁).cell) ↔
      s ∈ P (fun _ => SimplexCategory.mkOfLe (n := 2) 1 2 (by decide)) := fun s =>
    ⟨fun h => hP _ _ ((DeltaN.boxLE_cellHom_comp_iff _ _ _).2 fun _ => ⟨le_refl _, le_refl _⟩) h,
      fun h => hP _ _ ((DeltaN.boxLE_iff_cellHom_comp _ _ _).2 fun _ =>
        ⟨le_refl _, le_refl _⟩) h⟩
  have bm : ∀ s, s ∈ P (fun _ => SimplexCategory.mkOfLe (n := 2) 1 1 (by decide)) →
      s ∈ P (DeltaN.cellHom.{1} (DeltaN.ActCell.ofEndsBar.{1} ξ h₀ h₁).mid.shape
        (fun _ => (1 : Fin 3)) ≫ (DeltaN.ActCell.ofEndsBar.{1} ξ h₀ h₁).cell) := fun s h =>
    hP _ _ ((DeltaN.boxLE_iff_cellHom_comp _ _ _).2 fun _ => ⟨le_refl _, le_refl _⟩) h
  -- every cell whose subset contains `s` is related to a cell of the factorisation through `[2]`
  have hends : ∀ (s : S) (q : (a : DeltaN.ActCell ξ) × DeltaN.Cell a.mid.shape),
      s ∈ P (DeltaN.cellHom.{1} q.1.mid.shape q.2 ≫ q.1.cell) →
      (SetCellRel P ξ s q ⟨DeltaN.ActCell.ofEnds.{1} ξ h₀ h₁, fun _ => (0 : Fin 2)⟩ ∧
          s ∈ P (fun _ => SimplexCategory.mkOfLe (n := 2) 0 1 (by decide))) ∨
        (SetCellRel P ξ s q ⟨DeltaN.ActCell.ofEnds.{1} ξ h₀ h₁, fun _ => (1 : Fin 2)⟩ ∧
          s ∈ P (fun _ => SimplexCategory.mkOfLe (n := 2) 1 2 (by decide))) := by
    intro s q hs
    rcases DeltaN.ActCell.cellRel_ofEnds ξ h₀ h₁ q with h | h
    · exact Or.inl ⟨⟨hs, h⟩, (b₀ s).1 (hP _ _ (DeltaN.ActCell.boxLE_of_cellRel h) hs)⟩
    · exact Or.inr ⟨⟨hs, h⟩, (b₁ s).1 (hP _ _ (DeltaN.ActCell.boxLE_of_cellRel h) hs)⟩
  constructor
  · rintro ⟨hsurj, hconn⟩
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · obtain ⟨a, c, hc⟩ := hsurj s hs
      rcases hends s ⟨a, c⟩ hc with h | h
      · exact Or.inl h.2
      · exact Or.inr h.2
    · by_contra hne
      -- the first end point of the box of a cell is `0`: an invariant of the relation
      have hinv : ∀ q q' : (a : DeltaN.ActCell ξ) × DeltaN.Cell a.mid.shape,
          Relation.EqvGen (SetCellRel P ξ s) q q' →
            ((q.1.cell 0).toOrderHom (q.2 0).castSucc = 0 ↔
              (q'.1.cell 0).toOrderHom (q'.2 0).castSucc = 0) := by
        intro q q' h
        induction h with
        | rel q q' h =>
          obtain ⟨hsq, hrel⟩ := h
          obtain ⟨hlo, hhi⟩ := (DeltaN.boxLE_cellHom_comp_iff _ _ _).1
            (DeltaN.ActCell.boxLE_of_cellRel hrel) 0
          rw [DeltaN.cellHom_comp_toOrderHom_zero] at hlo
          rw [DeltaN.cellHom_comp_toOrderHom_one] at hhi
          have hcell : (((q'.1.cell 0).toOrderHom (q'.2 0).succ : Fin 3) : ℕ) ≤
              ((q'.1.cell 0).toOrderHom (q'.2 0).castSucc : Fin 3) + 1 := q'.1.2.2.1 0 (q'.2 0)
          have hmono : (q.1.cell 0).toOrderHom (q.2 0).castSucc ≤
              (q.1.cell 0).toOrderHom (q.2 0).succ :=
            (q.1.cell 0).toOrderHom.monotone (Fin.castSucc_le_succ _)
          rw [Fin.le_def] at hlo hhi hmono
          constructor
          · intro h
            rw [h] at hlo
            exact Fin.ext (Nat.le_zero.1 hlo)
          · intro h
            by_contra hq
            have hq' : (((q.1.cell 0).toOrderHom (q.2 0).castSucc : Fin 3) : ℕ) ≠ 0 :=
              fun h' => hq (Fin.ext h')
            have hd : (((q'.1.cell 0).toOrderHom (q'.2 0).castSucc : Fin 3) : ℕ) = 0 :=
              congrArg Fin.val h
            refine hne (hP _ _ ((DeltaN.boxLE_cellHom_comp_iff _ _ _).2 fun k => ?_) hsq)
            obtain rfl := hk k
            refine ⟨Fin.le_def.2 ?_, Fin.le_def.2 ?_⟩
            · change (1 : ℕ) ≤ ((q.1.cell 0).toOrderHom (q.2 0).castSucc : Fin 3)
              omega
            · change (((q.1.cell 0).toOrderHom (q.2 0).succ : Fin 3) : ℕ) ≤ 1
              omega
        | refl q => exact Iff.rfl
        | symm q q' _ ih => exact ih.symm
        | trans q q' q'' _ _ ih₁ ih₂ => exact ih₁.trans ih₂
      have h01 := hinv _ _ (hconn s ⟨DeltaN.ActCell.ofEnds.{1} ξ h₀ h₁, fun _ => (0 : Fin 2)⟩
        ⟨DeltaN.ActCell.ofEnds.{1} ξ h₀ h₁, fun _ => (1 : Fin 2)⟩ ((b₀ s).2 hs.1)
        ((b₁ s).2 hs.2))
      have h2 : (1 : Fin 3) = 0 := h01.1 rfl
      exact absurd h2 (by decide)
  · rintro ⟨hsub, hint⟩
    refine ⟨fun s hs => ?_, fun s q q' hs hs' => ?_⟩
    · rcases hsub hs with h | h
      · exact ⟨DeltaN.ActCell.ofEnds.{1} ξ h₀ h₁, fun _ => (0 : Fin 2), (b₀ s).2 h⟩
      · exact ⟨DeltaN.ActCell.ofEnds.{1} ξ h₀ h₁, fun _ => (1 : Fin 2), (b₁ s).2 h⟩
    · -- the two cells of the factorisation through `[2]` are joined through the middle cell
      have h01 : s ∈ P (fun _ => SimplexCategory.mkOfLe (n := 2) 0 1 (by decide)) →
          s ∈ P (fun _ => SimplexCategory.mkOfLe (n := 2) 1 2 (by decide)) →
          Relation.EqvGen (SetCellRel P ξ s)
            ⟨DeltaN.ActCell.ofEnds.{1} ξ h₀ h₁, fun _ => (0 : Fin 2)⟩
            ⟨DeltaN.ActCell.ofEnds.{1} ξ h₀ h₁, fun _ => (1 : Fin 2)⟩ := fun ha hb =>
        (Relation.EqvGen.rel _ _ ⟨bm s (hint ⟨ha, hb⟩),
          DeltaN.ActCell.cellRel_ofEndsBar_zero ξ h₀ h₁⟩).symm.trans _ _ _
          (Relation.EqvGen.rel _ _ ⟨bm s (hint ⟨ha, hb⟩),
            DeltaN.ActCell.cellRel_ofEndsBar_one ξ h₀ h₁⟩)
      rcases hends s q hs with h | h <;> rcases hends s q' hs' with h' | h'
      · exact (Relation.EqvGen.rel _ _ h.1).trans _ _ _ (Relation.EqvGen.rel _ _ h'.1).symm
      · exact (Relation.EqvGen.rel _ _ h.1).trans _ _ _
          ((h01 h.2 h'.2).trans _ _ _ (Relation.EqvGen.rel _ _ h'.1).symm)
      · exact (Relation.EqvGen.rel _ _ h.1).trans _ _ _
          ((h01 h'.2 h.2).symm.trans _ _ _ (Relation.EqvGen.rel _ _ h'.1).symm)
      · exact (Relation.EqvGen.rel _ _ h.1).trans _ _ _ (Relation.EqvGen.rel _ _ h'.1).symm

include hP in
/-- For `n = 1` and `I = [2]`, the two conditions on an increasing family of subsets hold at
every morphism from `[1]` to `[2]` exactly when the subset at `(0, 2)` is the pushout of the
subsets at `(0, 1)` and `(1, 2)` along the subset at `(1, 1)`: it is their union, and their
intersection is the subset at `(1, 1)`. -/
theorem forall_setCellRel_two_iff :
    (∀ ξ : DeltaN.corolla.{1} 1 ⟶ DeltaN.of DeltaN.two,
      (∀ s ∈ P ξ, ∃ (a : DeltaN.ActCell ξ) (c : DeltaN.Cell a.mid.shape),
        s ∈ P (DeltaN.cellHom.{1} a.mid.shape c ≫ a.cell)) ∧
      ∀ (s : S) (q q' : (a : DeltaN.ActCell ξ) × DeltaN.Cell a.mid.shape),
        s ∈ P (DeltaN.cellHom.{1} q.1.mid.shape q.2 ≫ q.1.cell) →
          s ∈ P (DeltaN.cellHom.{1} q'.1.mid.shape q'.2 ≫ q'.1.cell) →
            Relation.EqvGen (SetCellRel P ξ s) q q') ↔
      P (fun _ => SimplexCategory.mkOfLe (n := 2) 0 2 (by decide)) =
          P (fun _ => SimplexCategory.mkOfLe (n := 2) 0 1 (by decide)) ∪
            P (fun _ => SimplexCategory.mkOfLe (n := 2) 1 2 (by decide)) ∧
        P (fun _ => SimplexCategory.mkOfLe (n := 2) 0 1 (by decide)) ∩
          P (fun _ => SimplexCategory.mkOfLe (n := 2) 1 2 (by decide)) =
            P (fun _ => SimplexCategory.mkOfLe (n := 2) 1 1 (by decide)) := by
  have h01 : P (fun _ => SimplexCategory.mkOfLe (n := 2) 0 1 (by decide)) ⊆
      P (fun _ => SimplexCategory.mkOfLe (n := 2) 0 2 (by decide)) :=
    hP _ _ fun _ => ⟨le_refl _, show (1 : Fin 3) ≤ 2 by decide⟩
  have h12 : P (fun _ => SimplexCategory.mkOfLe (n := 2) 1 2 (by decide)) ⊆
      P (fun _ => SimplexCategory.mkOfLe (n := 2) 0 2 (by decide)) :=
    hP _ _ fun _ => ⟨show (0 : Fin 3) ≤ 1 by decide, le_refl _⟩
  have h11 : P (fun _ => SimplexCategory.mkOfLe (n := 2) 1 1 (by decide)) ⊆
      P (fun _ => SimplexCategory.mkOfLe (n := 2) 0 1 (by decide)) ∩
        P (fun _ => SimplexCategory.mkOfLe (n := 2) 1 2 (by decide)) := fun s hs =>
    ⟨hP (fun _ => SimplexCategory.mkOfLe (n := 2) 1 1 (by decide))
        (fun _ => SimplexCategory.mkOfLe (n := 2) 0 1 (by decide))
        (fun _ => ⟨show (0 : Fin 3) ≤ 1 by decide, le_refl _⟩) hs,
      hP (fun _ => SimplexCategory.mkOfLe (n := 2) 1 1 (by decide))
        (fun _ => SimplexCategory.mkOfLe (n := 2) 1 2 (by decide))
        (fun _ => ⟨le_refl _, show (1 : Fin 3) ≤ 2 by decide⟩) hs⟩
  constructor
  · intro h
    obtain ⟨hsub, hint⟩ := (setCellRel_ends_iff hP
      (fun _ => SimplexCategory.mkOfLe (n := 2) 0 2 (by decide)) rfl rfl).1 (h _)
    exact ⟨Set.Subset.antisymm hsub (Set.union_subset h01 h12), Set.Subset.antisymm hint h11⟩
  · rintro ⟨hun, hint⟩ ξ
    by_cases hξ : DeltaN.IsCellular ξ
    · exact setCellRel_of_isCellular ξ hξ
    · obtain ⟨h₀, h₁⟩ := DeltaN.ActCell.toOrderHom_eq_of_not_isCellular ξ hξ
      refine (setCellRel_ends_iff hP ξ h₀ h₁).2 ⟨fun s hs => ?_, hint.le⟩
      rw [← hun]
      refine hP _ _ (fun k => ?_) hs
      obtain rfl : k = 0 := Subsingleton.elim k 0
      exact ⟨Fin.zero_le _, Fin.le_last _⟩

/-- The family of subsets of `S` on the intervals of `[2]` given by four subsets: it has `W`
at the intervals of length zero, `W ∪ A` at `(0, 1)`, `W ∪ B` at `(1, 2)` and the union of all
four at `(0, 2)`. -/
def twoSets (A B W X : Set S) (ξ : DeltaN.corolla.{1} 1 ⟶ DeltaN.of DeltaN.two) : Set S :=
  {s | s ∈ W ∨
    (s ∈ A ∧ (((ξ 0).toOrderHom 0 : Fin 3) : ℕ) = 0 ∧ 1 ≤ (((ξ 0).toOrderHom 1 : Fin 3) : ℕ)) ∨
    (s ∈ B ∧ (((ξ 0).toOrderHom 0 : Fin 3) : ℕ) ≤ 1 ∧ (((ξ 0).toOrderHom 1 : Fin 3) : ℕ) = 2) ∨
    (s ∈ X ∧ (((ξ 0).toOrderHom 0 : Fin 3) : ℕ) = 0 ∧ (((ξ 0).toOrderHom 1 : Fin 3) : ℕ) = 2)}

/-- The family of four subsets increases for the inclusion of intervals. -/
theorem twoSets_mono (A B W X : Set S) (ξ ξ' : DeltaN.corolla.{1} 1 ⟶ DeltaN.of DeltaN.two)
    (h : DeltaN.BoxLE ξ ξ') : twoSets A B W X ξ ⊆ twoSets A B W X ξ' := by
  intro s hs
  have h1 : (((ξ' 0).toOrderHom 0 : Fin 3) : ℕ) ≤ ((ξ 0).toOrderHom 0 : Fin 3) :=
    Fin.le_def.1 (h 0).1
  have h2 : (((ξ 0).toOrderHom 1 : Fin 3) : ℕ) ≤ ((ξ' 0).toOrderHom 1 : Fin 3) :=
    Fin.le_def.1 (h 0).2
  have h3 : (((ξ' 0).toOrderHom 1 : Fin 3) : ℕ) < 3 := Fin.isLt _
  rcases hs with hs | ⟨hs, e1, e2⟩ | ⟨hs, e1, e2⟩ | ⟨hs, e1, e2⟩
  · exact Or.inl hs
  · exact Or.inr (Or.inl ⟨hs, by omega, by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hs, by omega, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hs, by omega, by omega⟩))

/-- The family of four subsets has the value `A` at `(0, 1)`, if `A` contains `W`. -/
theorem twoSets_zero_one {A B W X : Set S} (hW : W ⊆ A) :
    twoSets A B W X (fun _ => SimplexCategory.mkOfLe (n := 2) 0 1 (by decide)) = A := by
  ext s
  constructor
  · rintro (h | ⟨h, -, -⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩)
    · exact hW h
    · exact h
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  · exact fun h => Or.inr (Or.inl ⟨h, rfl, le_refl _⟩)

/-- The family of four subsets has the value `B` at `(1, 2)`, if `B` contains `W`. -/
theorem twoSets_one_two {A B W X : Set S} (hW : W ⊆ B) :
    twoSets A B W X (fun _ => SimplexCategory.mkOfLe (n := 2) 1 2 (by decide)) = B := by
  ext s
  constructor
  · rintro (h | ⟨-, h, -⟩ | ⟨h, -, -⟩ | ⟨-, h, -⟩)
    · exact hW h
    · exact absurd h (by decide)
    · exact h
    · exact absurd h (by decide)
  · exact fun h => Or.inr (Or.inr (Or.inl ⟨h, le_refl _, rfl⟩))

/-- The family of four subsets has the value `W` at `(1, 1)`. -/
theorem twoSets_one_one (A B W X : Set S) :
    twoSets A B W X (fun _ => SimplexCategory.mkOfLe (n := 2) 1 1 (by decide)) = W := by
  ext s
  constructor
  · rintro (h | ⟨-, h, -⟩ | ⟨-, -, h⟩ | ⟨-, h, -⟩)
    · exact h
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  · exact fun h => Or.inl h

/-- The family of four subsets has the value `X` at `(0, 2)`, if `X` contains the other
three. -/
theorem twoSets_zero_two {A B W X : Set S} (hW : W ⊆ X) (hA : A ⊆ X) (hB : B ⊆ X) :
    twoSets A B W X (fun _ => SimplexCategory.mkOfLe (n := 2) 0 2 (by decide)) = X := by
  ext s
  constructor
  · rintro (h | ⟨h, -, -⟩ | ⟨h, -, -⟩ | ⟨h, -, -⟩)
    · exact hW h
    · exact hA h
    · exact hB h
    · exact h
  · exact fun h => Or.inr (Or.inr (Or.inr ⟨h, rfl, rfl⟩))

end Two

end TypeFam

end InfinityCat
