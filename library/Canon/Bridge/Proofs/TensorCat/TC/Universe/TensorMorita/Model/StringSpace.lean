import Canon.Other.Proofs.HigherCategory.SegalSpace.NFold
import Canon.Bridge.Proofs.TensorCat.TC.Universe.Nerve.Core
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Invariance
import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.Strings

/-!
# The space of strings

A diagram of categories of strings gives a diagram of triple simplicial spaces: at `[c]` in the
last direction the nerve of the groupoid of chains of length `c`. Its levels are Kan complexes, it
is a Segal space in the second direction and a complete one in the last, which is constant where
the categories of strings are groupoids.
-/

universe w

open CategoryTheory Simplicial Opposite
open BraidedDualizability.BrTensModel.Universe

namespace Canon

variable {C : SimplexCategoryᵒᵖ ⥤ Cat.{w, w}}

/-- A simplicial category gives a simplicial space: the nerves of the groupoids of chains of a
fixed length. -/
abbrev columnSpace (C : SimplexCategoryᵒᵖ ⥤ Cat.{w, w}) (c : SimplexCategoryᵒᵖ) : SimplicialSpace :=
  C.prod' ((Functor.const SimplexCategoryᵒᵖ).obj c) ⋙ coreNerve'.{w}

namespace IsStringColumn

variable (hC : IsStringColumn C)

include hC

omit hC in
theorem restrictFunctor_frontIncl_last (m l : ℕ) :
    restrictFunctor C (SimplicialSpace.frontIncl m l) ⋙ stringVertex C (Fin.last m) =
      restrictFunctor C (SimplicialSpace.backIncl m l) ⋙ stringVertex C 0 := by
  rw [← restrictFunctor_comp, ← restrictFunctor_comp, SimplicialSpace.frontIncl_comp_last]

/-- Strings of length `m + l` form a categorical pullback. -/
theorem isCategoricalPullback (m l : ℕ) :
    IsCategoricalPullback (restrictFunctor C (SimplicialSpace.frontIncl m l))
      (restrictFunctor C (SimplicialSpace.backIncl m l)) (stringVertex C (Fin.last m))
      (stringVertex C 0) (restrictFunctor_frontIncl_last m l) where
  hom_ext := (hC.isStringGluing m l).hom_ext
  exists_hom _ _ s t _ := (hC.isStringGluing m l).exists_hom s t
  exists_obj x y e := by
    have := hC.isThin
    obtain ⟨z, ⟨ex⟩, ⟨ey⟩⟩ := (hC.isStringGluing m l).exists_obj x y ⟨e⟩
    exact ⟨z, ex, ey, Subsingleton.elim _ _⟩

/-- The space of chains in a category of strings is a Segal space. -/
theorem isSegalSpace_columnSpace (c : SimplexCategoryᵒᵖ) : (columnSpace C c).IsSegalSpace where
  isKan _ := kanComplex_coreNerve' _
  segal m l := isHomotopyPullback_nerveMap ((hC.isCategoricalPullback m l).chains c.unop.len).core

end IsStringColumn

/-- Changing the length of chains in a diagram of groupoids. -/
theorem isLevelwiseWeakEquivalence_columnSpaceMap (hg : ∀ b, IsGroupoid (C.obj b))
    {c c' : SimplexCategory} (θ : c' ⟶ c) :
    IsLevelwiseWeakEquivalence (Functor.whiskerRight
      (NatTrans.prod' (𝟙 C) ((Functor.const SimplexCategoryᵒᵖ).map θ.op)) coreNerve'.{w}) :=
  fun b ↦ by
    have := hg b
    exact isWeakEquivalence_classifyingSpace_map' (C.obj b) θ

/-- In a simplicial groupoid all of whose edges are invertible, every edge of the space of chains is
invertible. -/
theorem isInvertibleEdge_columnSpace (hg : ∀ b, IsGroupoid (C.obj b))
    (hinv : ∀ f, IsInvertibleString C f) (c : SimplexCategory)
    (y : ((columnSpace C (op c)) _⦋1⦌) _⦋0⦌) : (columnSpace C (op c)).IsInvertibleEdge y := by
  let X := columnSpace C (op ⦋0⦌)
  let F : X ⟶ columnSpace C (op c) := Functor.whiskerRight
    (NatTrans.prod' (𝟙 C) ((Functor.const SimplexCategoryᵒᵖ).map
      (SimplexCategory.const c ⦋0⦌ 0).op)) coreNerve'.{w}
  have hF : IsLevelwiseWeakEquivalence F := isLevelwiseWeakEquivalence_columnSpaceMap hg _
  obtain ⟨d, hd⟩ := (hF (op ⦋1⦌)).bijective_mapπ₀.2 (SSet.π₀.mk y)
  induction d with
  | mk x =>
    rw [SSet.mapπ₀_mk] at hd
    let point {b : SimplexCategoryᵒᵖ} (w : C.obj b) :
        ComposableArrows (Core (ComposableArrows (C.obj b) 0)) 0 :=
      ComposableArrows.mk₀ ⟨ComposableArrows.mk₀ w⟩
    let f : C.obj (op ⦋1⦌) := (ComposableArrows.obj' (show ComposableArrows
      (Core (ComposableArrows (C.obj (op ⦋1⦌)) 0)) 0 from x) 0).of.obj (0 : Fin 1)
    obtain ⟨⟨s, z, ⟨e⟩, ⟨e'⟩⟩, t, z', ⟨u⟩, ⟨u'⟩⟩ := hinv f
    have hx : X.IsInvertibleEdge x := by
      refine ⟨⟨point s, point z, ?_, ?_⟩, point t, point z', ?_, ?_⟩ <;>
        refine (π₀_mk_eq_iff_nonempty_iso _ _).2 ⟨Core.isoMk (ComposableArrows.isoMk₀ ?_)⟩
      · exact e
      · exact e'
      · exact u
      · exact u'
    obtain ⟨⟨s', w, hs, hw⟩, t', w', ht, hw'⟩ :=
      (SimplicialSpace.isInvertibleEdge_iff_of_levelwise hF).2 ⟨x, rfl, hx⟩
    exact ⟨⟨s', w, hs.trans hd, hw⟩, t', w', ht.trans hd, hw'⟩

/-- A map of chains along an isomorphism of groupoids. -/
theorem isWeakEquivalence_coreNerve_map {A B : Cat.{w, w}} (F : A ⟶ B) [IsIso F] [IsGroupoid A]
    {a b : SimplexCategory} (θ : b ⟶ a) :
    IsWeakEquivalence (coreNerve'.{w}.map (X := (A, op a)) (Y := (B, op b)) (F, θ.op)) := by
  let u : (A, op a) ⟶ (A, op b) := (𝟙 A, θ.op)
  let v : (A, op b) ⟶ (B, op b) := (F, 𝟙 (op b))
  have e : ((F, θ.op) : (A, op a) ⟶ (B, op b)) = u ≫ v :=
    CategoryTheory.Prod.hom_ext (Category.id_comp F).symm (Category.comp_id θ.op).symm
  rw [e, Functor.map_comp coreNerve'.{w}]
  have : IsIso v := by
    rw [isIso_prod_iff]
    exact ⟨inferInstanceAs (IsIso F), inferInstanceAs (IsIso (𝟙 (op b)))⟩
  have hi : IsIso (coreNerve'.{w}.map v) := Functor.map_isIso coreNerve'.{w} v
  exact (isWeakEquivalence_classifyingSpace_map' A θ).comp (@IsWeakEquivalence.of_isIso _ _ _ hi)

namespace TensorMoritaDiagram

variable (P : TensorMoritaDiagram.{w})

/-- The three indices of a string: the level, the first two directions and the length of a
chain. -/
abbrev stringIndex : SegalGamma × (MultiSimplex 3)ᵒᵖ ⥤
    (SegalGamma × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ) × SimplexCategoryᵒᵖ :=
  ((CategoryTheory.Prod.fst SegalGamma (MultiSimplex 3)ᵒᵖ).prod'
      ((CategoryTheory.Prod.snd SegalGamma (MultiSimplex 3)ᵒᵖ ⋙ (Pi.eval (fun _ : Fin 3 ↦
          SimplexCategory) 0).op).prod'
        (CategoryTheory.Prod.snd SegalGamma (MultiSimplex 3)ᵒᵖ ⋙
          (Pi.eval (fun _ : Fin 3 ↦ SimplexCategory) 1).op))).prod'
    (CategoryTheory.Prod.snd SegalGamma (MultiSimplex 3)ᵒᵖ ⋙ (Pi.eval (fun _ : Fin 3 ↦
        SimplexCategory) 2).op)

/-- The diagram of spaces of a diagram of categories of strings: at `(γ, [a], [b], [c])` the nerve
of the groupoid of chains of length `c` in the category of strings. -/
def stringSpace : GammaSpace.{w} 3 :=
  stringIndex ⋙ P.prod (𝟭 SimplexCategoryᵒᵖ) ⋙ coreNerve'.{w}

theorem kanComplex_stringSpace (j : SegalGamma × (MultiSimplex 3)ᵒᵖ) :
    SSet.KanComplex (P.stringSpace.obj j) :=
  kanComplex_coreNerve' _

/-- The second direction of the space of strings is the space of chains of a column. -/
def stringDirectionIso (m : ℕ) (k : MultiSimplex 3) :
    columnSpace (P.column (SegalGamma.mk m) (op (k 0))) (op (k 2)) ≅
      (P.stringSpace.level m).direction 1 k :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _)
    (fun {_ _} _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm)

/-- The last direction of the space of strings is the classifying diagram of a category of
strings. -/
def chainDirectionIso (m : ℕ) (k : MultiSimplex 3) :
    classifyingSpace' (P.obj (SegalGamma.mk m, op (k 0), op (k 1))) ≅
      (P.stringSpace.level m).direction 2 k :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {a b} f ↦
    ((Category.comp_id _).trans
      (congrArg (coreNerve'.{w}.map (X := (P.obj (SegalGamma.mk m, op (k 0), op (k 1)), a))
          (Y := (P.obj (SegalGamma.mk m, op (k 0), op (k 1)), b)))
        (show ((𝟙 _, f) : _ × _) = (P.map (𝟙 (SegalGamma.mk m, op (k 0), op (k 1))), f) from
          Prod.ext (P.map_id _).symm rfl))).trans (Category.id_comp _).symm

/-- An isomorphism of simplicial spaces is a levelwise weak equivalence. -/
theorem isLevelwiseWeakEquivalence_of_iso {X Y : SimplicialSpace.{w}} (e : X ≅ Y) :
    IsLevelwiseWeakEquivalence e.hom :=
  fun _ ↦ IsWeakEquivalence.of_isIso _

variable {P}

/-- The space of strings is a Segal space in the second direction. -/
theorem IsStringDiagram.isSegalSpace_direction (h : P.IsStringDiagram) (m : ℕ)
    (k : MultiSimplex 3) : ((P.stringSpace.level m).direction 1 k).IsSegalSpace :=
  ((h.isStringColumn _ _).isSegalSpace_columnSpace _).of_levelwise
    (isLevelwiseWeakEquivalence_of_iso (P.stringDirectionIso m k))
    fun _ ↦ P.kanComplex_stringSpace _

variable (P) in
/-- The space of strings is a complete Segal space in the last direction. -/
theorem isCompleteSegalSpace_direction (m : ℕ) (k : MultiSimplex 3) :
    ((P.stringSpace.level m).direction 2 k).IsCompleteSegalSpace :=
  (isCompleteSegalSpace_classifyingSpace' _).of_levelwise
    (isLevelwiseWeakEquivalence_of_iso (P.chainDirectionIso m k))
    fun _ ↦ P.kanComplex_stringSpace _

/-- Where a string has no points in one of the first two directions, the spaces of strings do not
depend on the length of chains. -/
theorem IsStringDiagram.isWeakEquivalence_map (h : P.IsStringDiagram) (m : ℕ)
    {k k' : MultiSimplex 3}
    (f : k' ⟶ k) [IsIso (f 0)] [IsIso (f 1)] (hk : k 0 = ⦋0⦌ ∨ k 1 = ⦋0⦌) :
    IsWeakEquivalence ((P.stringSpace.level m).map f.op) := by
  have : IsGroupoid (P.obj (SegalGamma.mk m, op (k 0), op (k 1))) := by
    rcases hk with hk | hk
    · rw [hk]
      exact h.isGroupoid _ _
    · rw [hk]
      exact (h.isStringColumn (SegalGamma.mk m) (op (k 0))).isGroupoid
  let j : (SegalGamma.mk m, op (k 0), op (k 1)) ⟶ (SegalGamma.mk m, op (k' 0), op (k' 1)) :=
    (𝟙 _, (f 0).op, (f 1).op)
  have : IsIso j := by
    rw [isIso_prod_iff]
    refine ⟨inferInstanceAs (IsIso (𝟙 _)), ?_⟩
    rw [isIso_prod_iff]
    exact ⟨inferInstanceAs (IsIso (f 0).op), inferInstanceAs (IsIso (f 1).op)⟩
  exact isWeakEquivalence_coreNerve_map (P.map j) (f 2)

/-- The last direction is essentially constant where the second index vanishes. -/
theorem IsStringDiagram.isWeakEquivalence_toZeroAbove (h : P.IsStringDiagram) (m : ℕ)
    (k : MultiSimplex 3) (hk : k 1 = ⦋0⦌) :
    IsWeakEquivalence ((P.stringSpace.level m).map (MultiSimplicialSpace.toZeroAbove 1 k).op) := by
  have hz : (MultiSimplicialSpace.zeroAbove 1 k) 1 = ⦋0⦌ := hk
  have : ∀ j : Fin 3, ¬ (1 : Fin 3) < j → IsIso (MultiSimplicialSpace.toZeroAbove 1 k j) :=
    fun j hj ↦ by
      rw [MultiSimplicialSpace.toZeroAbove, dif_neg hj]
      exact (eqToIso (if_neg hj).symm).isIso_hom
  have h₀ := this 0 (by decide)
  have h₁ := this 1 (by decide)
  exact h.isWeakEquivalence_map m _ (Or.inr hz)

/-- Over a point every edge of the space of strings is invertible. -/
theorem IsStringDiagram.isInvertibleEdge_point (h : P.IsStringDiagram) (m : ℕ)
    (c : SimplexCategory)
    (y : ((columnSpace (P.column (SegalGamma.mk m) (op ⦋0⦌)) (op c)) _⦋1⦌) _⦋0⦌) :
    (columnSpace (P.column (SegalGamma.mk m) (op ⦋0⦌)) (op c)).IsInvertibleEdge y :=
  isInvertibleEdge_columnSpace (fun b ↦ h.isGroupoid _ b) (h.isInvertibleString _) c y

end TensorMoritaDiagram

end Canon
