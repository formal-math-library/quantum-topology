/-
Tests for the foam complexes of diagrams.
-/
import Canon.FoamCategories.FoamComplex
import Canon.FoamCategories.FoamHomology.Sanity
import Canon.FoamCategories.LadderComplex.Sanity
import Canon.FoamCategories.NFoam.Sanity
import Canon.Lemmas.FoamCategories.Complexes.RightUnit
import Canon.Lemmas.FoamCategories.Foamation.NoNodes
import Canon.Lemmas.FoamCategories.Invariance.DivPowComposite
import Canon.Lemmas.FoamCategories.Invariance.FoamationKilled
import Canon.Lemmas.FoamCategories.Invariance.MoveReduction
import Canon.Lemmas.FoamCategories.Invariance.PathComplex
import Canon.Lemmas.FoamCategories.Invariance.SlideOperators
import Canon.Lemmas.FoamCategories.Invariance.WebTerms
import Canon.Lemmas.FoamCategories.Rickard.EmptyBlocks
import Canon.Lemmas.KhovanovStudies.TopWebs

/-!
# Tests for the foam complexes of diagrams

* The complex of a diagram is the composite of the complexes of its layers, and that of the empty
  diagram the identity in degree `0`.  Cutting a diagram gives the composite of the complexes of two
  tangles.
* It is a bounded complex of webs, which a summand of a web need not be.
* A foamation exists at every stage over every commutative ring, and all of them give a diagram the
  same complex up to isomorphism.
* The unknot of colour `a` is the closed web of the labels `a` and `n - a`; for `sl_2` its homology
  of foams is `K` in the bidegrees `(0, 1)`, `(0, -1)` and zero in the others.
* **Framing.**  A curl moves the complex of the unknot to the degree `-a` or `a` and shifts it.
  Before homotopy both webs of its crossing are there, and the differential between them is not
  zero.
* **The source's construction** of the whole diagram, from left-directed crossings, cups and caps
  alone, gives the same complex up to homotopy, whichever way the crossings are turned. -/

noncomputable section

namespace FoamCat.FoamComplexSanity

open CategoryTheory CategoryTheory.Bicategory LadderComplexSanity

universe u

variable {k : Type} [CommRing k] {n s : ℕ}
  {Φ : Pseudofunctor (CategorifiedGl k (2 * s)) (NFoam k n)}

/-- The complex of the empty diagram is the identity in degree `0`. -/
theorem foamComplex_empty (hΦ : IsFoamation n Φ) :
    foamComplex hΦ (⟨[], rfl⟩ : LinkDiagram n) =
      (identityComplex (completedObj Φ (stageWeight s ([] : List (Strand n))))).1 :=
  rfl

/-- The complex of a diagram is built from the complexes of its layers. -/
theorem foamComplex_path (hΦ : IsFoamation n Φ) (D : LinkDiagram n) :
    foamComplex hΦ D = (pathComplex (fun u => completedObj Φ (stageWeight s u))
      (layerUdotComplex hΦ) D.1 [] [] D.2).1 :=
  rfl

/-- The complex of a diagram is bounded. -/
theorem foamComplex_isBounded (hΦ : IsFoamation n Φ) (D : LinkDiagram n) :
    HomologicalComplex.IsBounded (foamComplex hΦ D) :=
  (ladderComplex hΦ D.1 D.2).2

/-- A foamation makes the images of the Rickard complexes bounded. -/
theorem rickardBounded_of_isFoamation (hΦ : IsFoamation n Φ) : RickardBounded Φ :=
  hΦ.rickardBounded

section Empty

/-- The complex of the empty diagram is the identity in degree `0` and zero elsewhere. -/
theorem foamComplex_empty_terms (hΦ : IsFoamation n Φ) :
    Nonempty ((foamComplex hΦ (⟨[], rfl⟩ : LinkDiagram n)).X 0 ≅
        𝟙 (completedObj Φ (stageWeight s ([] : List (Strand n))))) ∧
      ∀ i : ℤ, i ≠ 0 → Limits.IsZero ((foamComplex hΦ (⟨[], rfl⟩ : LinkDiagram n)).X i) :=
  ComplexCompositeSanity.identityComplex_terms _

/-- The identity of an object that is the empty sequence is not zero. -/
theorem not_isZero_identity [Nontrivial k] {a : NFoam k n}
    (ha : a = sumsOf (FoamTwoCategory.obj (some []))) :
    ¬ Limits.IsZero (𝟙 (LocalIdempotentCompletion.of a)) := by
  subst ha
  intro h
  let x : NFoamDiagrams k n := NFoamTest.seq false []
  let a : NFoam k n := sumsOf x
  have h' : 𝟙 (𝟙 a) = 0 :=
    congrArg Idempotents.Karoubi.Hom.f ((Limits.IsZero.iff_id_eq_zero _).1 h)
  refine (NFoamTest.empty_not_zero (k := k) (n := n)).1 ?_
  exact congrArg Subtype.val ((Mat_.id_apply_self (𝟙 a) PUnit.unit).symm.trans
    (congrFun (congrFun h' PUnit.unit) PUnit.unit))

/-- At the stage `0` a foamation exists, and for each the complex of the empty diagram has a
non-zero term in degree `0`. -/
theorem foamComplex_empty_example [Nontrivial k] :
    (∃ Φ₀ : Pseudofunctor (CategorifiedGl k (2 * 0)) (NFoam k n), IsFoamation n Φ₀) ∧
      ∀ (Φ₀ : Pseudofunctor (CategorifiedGl k (2 * 0)) (NFoam k n)) (hΦ : IsFoamation n Φ₀),
        ¬ Limits.IsZero ((foamComplex hΦ (⟨[], rfl⟩ : LinkDiagram n)).X 0) := by
  refine ⟨exists_isFoamation_of_le_one k n (by omega), fun Φ₀ hΦ h => ?_⟩
  refine not_isZero_identity ((hΦ.obj_weight _).trans ?_)
    (h.of_iso (foamComplex_empty_terms hΦ).1.some.symm)
  have hb : IsBounded n (stageWeight 0 ([] : List (Strand n))) := fun i => i.elim0
  simp [foamObj, hb]

end Empty

section Instance

/-- **The complex of a diagram is a bounded complex of webs**, not only of direct summands. -/
theorem isWebComplex_foamComplex (hΦ : IsFoamation n Φ) (D : LinkDiagram n) :
    IsWebComplex (foamComplex hΦ D) :=
  ⟨(ladderComplex hΦ D.1 D.2).2,
    hΦ.exists_iso_foamComplex_term (FurtherTheory.FoamBaseChange.respectsRelations k) D⟩

/-- A diagram fits every large stage, and over every commutative ring a foamation exists there. -/
theorem foamComplex_source_case (D : LinkDiagram n) : ∃ s₀, ∀ s, s₀ ≤ s →
    FitsStage s D.1 ∧
      ∃ Φ : Pseudofunctor (CategorifiedGl k (2 * s)) (NFoam k n), IsFoamation n Φ := by
  obtain ⟨s₀, h⟩ := exists_stage_fitsStage D.1
  exact ⟨s₀, fun s hs => ⟨h s hs, _, (FurtherTheory.FoamBaseChange.respectsRelations k).isFoamation⟩⟩

end Instance

section WebComplexes

open PresentedBicategory

variable {k : Type} [CommRing k] {n : ℕ}

/-- The empty sequence. -/
abbrev emptySeq (k : Type) [CommRing k] (n : ℕ) : NFoam k n :=
  sumsOf (FoamTwoCategory.obj (some []))

/-- No vertex fits the empty sequence. -/
theorem wordAct_empty {n : ℕ} {w : List WebStep} (hw : w ≠ []) :
    wordAct (webAct n) w (some []) = none := by
  induction w with
  | nil => exact (hw rfl).elim
  | cons l w ih =>
    rw [wordAct_cons]
    by_cases h : w = []
    · subst h
      obtain ⟨_ | _⟩ | ⟨_ | _, _⟩ := l <;> rfl
    · simp [ih h, webAct]

/-- A web on the empty sequence is the empty web or zero. -/
theorem eq_id_or_isZero
    (f : (FoamTwoCategory.obj (some []) : NFoamDiagrams k n) ⟶ FoamTwoCategory.obj (some [])) :
    f = 𝟙 _ ∨ Limits.IsZero f := by
  by_cases hf : FoamTwoCategory.word f = []
  · exact .inl (FoamTwoCategory.word_injective hf)
  · exact .inr (FoamTwoCategory.isZero_of_wordAct (wordAct_empty hf))

/-- A scalar that kills the empty web is zero. -/
theorem eq_zero_of_smul_web {c : k}
    (h : c • 𝟙 (𝟙 (FoamTwoCategory.obj (some []) : NFoamDiagrams k n)) = 0) : c = 0 := by
  rw [← FoamTwoCategory.foam_one, ← FoamTwoCategory.foam_smul c (one_mem_cells _ _),
    ← FoamTwoCategory.foam_zero, FoamTwoCategory.foam_eq_foam_iff
      (Submodule.smul_mem _ _ (one_mem_cells _ _)) (zero_mem _), sub_zero] at h
  simpa using congrArg NFoamTest.constPart
    (FurtherTheory.EmptyWeb.eq_zero_of_mem_ideal (fun o x y => Set.subset_union_left) h)

local instance (a b : NFoam k n) : Linear k (a ⟶ b) :=
  Shifted.formalSumsHomLinear k (NFoamDiagrams k n) smul_mem_foamDegree a b

/-- The summand of the identity web on the empty sequence that an idempotent scalar cuts out. -/
def scalarSummand {e : k} (he : e * e = e) :
    Idempotents.Karoubi (emptySeq k n ⟶ emptySeq k n) :=
  ⟨𝟙 _, e • 𝟙 _, by rw [Linear.smul_comp, Linear.comp_smul, smul_smul, he, Category.id_comp]⟩

/-- **A direct summand of a web need not be a sum of webs**: the summand that an idempotent scalar
other than `0` and `1` cuts out of the empty web is none. -/
theorem not_isWebComplex_scalarSummand {e : k} (he : e * e = e) (h₀ : e ≠ 0) (h₁ : e ≠ 1)
    {K : CochainComplex (Idempotents.Karoubi (emptySeq k n ⟶ emptySeq k n)) ℤ} (d : ℤ)
    (i : K.X d ≅ scalarSummand he) : ¬ IsWebComplex K := by
  intro ⟨_, h⟩
  obtain ⟨W, ⟨j⟩⟩ := h d
  replace i := j ≪≫ i
  let f : W ⟶ 𝟙 (emptySeq k n) := i.hom.f
  let g : 𝟙 (emptySeq k n) ⟶ W := i.inv.f
  have hf : f ≫ (e • 𝟙 _) = f := Idempotents.Karoubi.comp_p i.hom
  have hfg : f ≫ g = 𝟙 W := congrArg Idempotents.Karoubi.Hom.f i.hom_inv_id
  have hgf : g ≫ f = e • 𝟙 _ := congrArg Idempotents.Karoubi.Hom.f i.inv_hom_id
  rw [Linear.comp_smul, Category.comp_id] at hf
  by_cases hι : ∃ p, (W.X p).1 = 𝟙 (FoamTwoCategory.obj (some []) : NFoamDiagrams k n)
  · obtain ⟨p, hp⟩ := hι
    have hW : (1 - e) • 𝟙 W = 0 := by
      rw [← hfg, ← Linear.smul_comp, sub_smul, one_smul, hf, sub_self, Limits.zero_comp]
    refine h₁ (sub_eq_zero.1 (eq_zero_of_smul_web (n := n) ?_)).symm
    rw [← hp]
    exact (congrArg ((1 - e) • ·) (congrArg Subtype.val (Mat_.id_apply_self W p)).symm).trans
      (congrArg Subtype.val (congrFun (congrFun hW p) p))
  · refine h₀ (eq_zero_of_smul_web (n := n) ?_)
    have hz : f = 0 := funext fun p => funext fun q => Subtype.ext
      (((eq_id_or_isZero (W.X p).1).resolve_left fun h => hι ⟨p, h⟩).eq_of_src _ _)
    have hp : e • 𝟙 (𝟙 (emptySeq k n)) = 0 := by rw [← hgf, hz, Limits.comp_zero]
    exact (congrArg (e • ·) (congrArg Subtype.val
      (Mat_.id_apply_self (𝟙 (emptySeq k n)) PUnit.unit)).symm).trans
      (congrArg Subtype.val (congrFun (congrFun hp PUnit.unit) PUnit.unit))

/-- **A web complex is bounded**: the complex that is the empty web in every degree is none. -/
theorem not_isWebComplex_constant [Nontrivial k] :
    ¬ IsWebComplex ({ X := fun _ => (Idempotents.toKaroubi _).obj (𝟙 (emptySeq k n))
                      d := fun _ _ => 0
                      shape := fun _ _ _ => rfl
                      d_comp_d' := fun _ _ _ _ _ => Limits.zero_comp } :
      CochainComplex (Idempotents.Karoubi (emptySeq k n ⟶ emptySeq k n)) ℤ) := fun h => by
  refine Set.infinite_univ (h.finite.subset fun d _ hz => ?_)
  have h0 := congrArg Idempotents.Karoubi.Hom.f ((Limits.IsZero.iff_id_eq_zero _).1 hz)
  refine one_ne_zero (eq_zero_of_smul_web (k := k) (n := n) (c := 1) ?_)
  rw [one_smul]
  exact (congrArg Subtype.val (Mat_.id_apply_self (𝟙 (emptySeq k n)) PUnit.unit)).symm.trans
    (congrArg Subtype.val (congrFun (congrFun h0 PUnit.unit) PUnit.unit))

end WebComplexes

section Circle

open Diagram.Layered.Piece

/-- The unknot without crossings. -/
def circle (x : Strand n) : LinkDiagram n :=
  ⟨[([], cup x, []), ([], cap x.reverse, [])], by
    simp [Diagram.Layered.IsPath, Diagram.Layered.Layer.dom, Diagram.Layered.Layer.cod, cup, cap,
      Diagram.Layered.Piece.dom, Diagram.Layered.Piece.cod]⟩

/-- **The unknot** of any colour `a` is the closed web in which a label `n` splits into `a` and
`n - a` and merges again, not shifted, in degree `0`. -/
theorem foamComplex_circle (hΦ : IsFoamation n Φ) (x : Strand n) (hs : 1 ≤ s) :
    IsWeb (foamComplex hΦ (circle x)) 0 [.merge 0, .split 0 x.label] 0 := by
  have hx : Diagram.Layered.Layer.dom Strand.reverse PEmpty.elim
      (([], cap x.reverse, []) : LinkLayer n) = [x, x.reverse] := by
    simp [Diagram.Layered.Layer.dom, cap, Diagram.Layered.Piece.dom]
  have h₁ := layerUdotComplex_cup_web hΦ [] x [] (by simp) (by simp; omega)
  have h₂ := layerUdotComplex_cap_web hΦ [] x.reverse [] (by simp) (by simp; omega)
  exact h₁.hcomp
    (h₂.cast (congrArg (fun u => Φ.obj (glWeight k (stageWeight s u))) hx)).rightUnit

end Circle

section Degrees

open Diagram.Layered.Piece KacMoody PresentedBicategory

/-- The complex of a diagram lives between the sums of bounds for the complexes of its layers. -/
theorem foamComplex_degrees (hΦ : IsFoamation n Φ) (D : LinkDiagram n) (lo hi : LinkLayer n → ℤ)
    (hD : ∀ l ∈ D.1, ∀ i : ℤ, i < lo l ∨ hi l < i →
      Limits.IsZero ((layerUdotComplex hΦ l).1.X i))
    {i : ℤ} (h : i < (D.1.map lo).sum ∨ (D.1.map hi).sum < i) :
    Limits.IsZero ((foamComplex hΦ D).X i) :=
  pathComplex_degrees _ _ lo hi D.1 [] [] D.2 hD i h

/-- The complex of a diagram without crossings is zero outside degree `0`. -/
theorem foamComplex_of_no_crossing (hΦ : IsFoamation n Φ) (D : LinkDiagram n)
    (hD : ∀ l ∈ D.1, ∀ x y over, l.2.1 ≠ cross x y over) {i : ℤ} (hi : i ≠ 0) :
    Limits.IsZero ((foamComplex hΦ D).X i) :=
  pathComplex_degrees _ _ (fun _ => 0) (fun _ => 0) D.1 [] [] D.2
    (fun l hl j hj => by
      rw [layerUdotComplex_eq_layerComplex hΦ l fun x y over h => (hD l hl x y over h).elim]
      exact layerComplex_degree_zero hΦ l (hD l hl) (by omega)) i
    (by simpa using hi.lt_or_gt)

variable {Φ₂ : Pseudofunctor (CategorifiedGl k (2 * s)) (NFoam k 2)}

/-- The unknot with one curl, whose first strand is in front when `over` is true. -/
def curled (x : Strand n) (over : Bool) : LinkDiagram n :=
  ⟨[([], cup x, []), ([x], cup x, [x.reverse]), ([], cross x x over, [x.reverse, x.reverse]),
      ([x], cap x.reverse, [x.reverse]), ([], cap x.reverse, [])], by
    simp [Diagram.Layered.IsPath, Diagram.Layered.Layer.dom, Diagram.Layered.Layer.cod, cup, cap,
      cross, Diagram.Layered.Piece.dom, Diagram.Layered.Piece.cod]⟩

/-- The complex of the unknot of colour `1` for `sl_2` with one curl lives in the degrees `-1`, `0`
or `0`, `1`, by the sign of its crossing. -/
theorem foamComplex_curled_degrees (hΦ : IsFoamation 2 Φ₂) (over : Bool) (hs : 2 ≤ s) {i : ℤ}
    (hi : i < (bif over then 0 else -1) ∨ (bif over then 1 else 0) < i) :
    Limits.IsZero ((foamComplex hΦ (curled one over)).X i) := by
  let d (e : ℤ) (l : LinkLayer 2) : ℤ := match l.2.1 with
    | .inr (.inr (.inr _)) => e
    | _ => 0
  refine foamComplex_degrees hΦ (curled one over) (d (bif over then 0 else -1))
    (d (bif over then 1 else 0)) ?_ ?_
  · intro l hl j hj
    simp only [curled, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl
    rotate_left 2
    · let c : LinkLayer 2 := ([], cross one one over, [one.reverse, one.reverse])
      have := completedFunctor_additive Φ₂ hΦ.additive (stageWeight s (c.dom Strand.reverse
        PEmpty.elim)) (stageWeight s (c.cod Strand.reverse PEmpty.elim))
      change Limits.IsZero ((completedFunctor Φ₂ _ _).obj
        ((glLayerComplex (k := k) s c).X j))
      have hp : ([] : List (Strand 2)).length < 2 * s - 1 := by simp; omega
      rw [show glLayerComplex (k := k) s c =
        glCrossingComplex one one over ⟨0, hp⟩ _ _ from dif_pos hp]
      exact glCrossing_degrees hΦ over _ _ _ rfl
        (stageWeight_cross [] one one [one.reverse, one.reverse] hp) hj
    all_goals
      exact layerComplex_degree_zero hΦ _ (fun _ _ _ => by simp [cross])
        (show j ≠ 0 by simp [d, cup, cap] at hj; omega)
  · cases over <;> exact hi

end Degrees

section NonZero

open Diagram.Layered.Piece KacMoody PresentedBicategory

variable {K : Type} [Field K] [CharZero K] {n s : ℕ}

/-- A sum of shifted webs with a summand that does not leave the labels is not zero, also among the
images of idempotents. -/
theorem not_isZero_toKaroubi {a b : NFoam K n} (F : a ⟶ b) (p : F.ι)
    (hb : wordAct (webAct n) (FoamTwoCategory.word (F.X p).1)
      (eraseObject (FoamTwoCategory.label (underObj a))) ≠ none) :
    ¬ Limits.IsZero ((Idempotents.toKaroubi (a ⟶ b)).obj F) := fun hz => by
  have h' : 𝟙 F = 0 :=
    congrArg Idempotents.Karoubi.Hom.f ((Limits.IsZero.iff_id_eq_zero _).1 hz)
  exact NFoamDiagrams.id_ne_zero (F.X p).1 hb
    (congrArg Subtype.val ((Mat_.id_apply_self F p).symm.trans
      (congrFun (congrFun h' p) p)))

/-- The weight of the empty word is bounded by `n`. -/
theorem isBounded_stageWeight_nil : IsBounded n (stageWeight s ([] : List (Strand n))) :=
  fun i => by
    simp only [stageWeight, stageObject, List.map_nil, List.nil_append, List.length_nil,
      Nat.zero_div, Nat.sub_zero]
    refine ⟨by positivity, ?_⟩
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append, List.getElem?_replicate,
      List.length_replicate]
    split_ifs <;> simp

/-- At every stage and through every foamation the complex of the empty diagram has, over a field
of characteristic `0`, a non-zero term in degree `0`. -/
theorem not_isZero_foamComplex_empty
    {Φ₀ : Pseudofunctor (CategorifiedGl K (2 * s)) (NFoam K n)} (hΦ : IsFoamation n Φ₀) :
    ¬ Limits.IsZero ((foamComplex hΦ (⟨[], rfl⟩ : LinkDiagram n)).X 0) := by
  intro hz
  refine not_isZero_toKaroubi
    (𝟙 (Φ₀.obj (glWeight K (stageWeight s ([] : List (Strand n)))))) PUnit.unit ?_
    (hz.of_iso (foamComplex_empty_terms hΦ).1.some.symm)
  show eraseObject (FoamTwoCategory.label
    (underObj (Φ₀.obj (glWeight K (stageWeight s ([] : List (Strand n))))))) ≠ none
  rw [hΦ.obj_weight]
  simp only [foamObj, dif_pos isBounded_stageWeight_nil]
  exact Option.some_ne_none _

variable {Φ : Pseudofunctor (CategorifiedGl K (2 * 1)) (NFoam K 2)}

/-- The web of the digon on the two labels `2`, `0` of the stage `1`, not shifted. -/
abbrev digonSum (a : NFoam K 2) : a ⟶ a :=
  webSum a a [.merge 0, .split 0 1] 0

omit [CharZero K] in
/-- The object of the empty word at the stage `1` erases to the sequence `(2)`. -/
theorem eraseObject_stage_one
    {Φ : Pseudofunctor (CategorifiedGl K (2 * 1)) (NFoam K 2)} (hΦ : IsFoamation 2 Φ) :
    eraseObject (FoamTwoCategory.label
      (underObj (Φ.obj (glWeight K (stageWeight 1 ([] : List (Strand 2))))))) = some [2] := by
  rw [hΦ.obj_weight]
  simp only [foamObj, dif_pos (isBounded_stageWeight_nil (n := 2) (s := 1))]
  rfl

omit [CharZero K] in
/-- The digon on a sequence that erases to `(2)` leads from that sequence to itself. -/
theorem leadsTo_digon {a : NFoam K 2}
    (h : eraseObject (FoamTwoCategory.label (underObj a)) = some [2]) :
    LeadsTo a a [.merge 0, .split 0 1] := ⟨by rw [h]; rfl, by rw [h]; exact Option.some_ne_none _⟩

omit [CharZero K] in
/-- Morphisms into the image, by an additive functor, of a finite formal sum are families of
morphisms into the images of its summands. -/
theorem nonempty_hom_mat {C : Type*} [Category C] [Preadditive C] {D : Type*} [Category D]
    [Preadditive D] (G : Mat_ C ⥤ D) [G.Additive] (M : Mat_ C) (X : D) :
    Nonempty ((X ⟶ G.obj M) ≃+ ∀ i : M.ι, X ⟶ G.obj ((Mat_.embedding C).obj (M.X i))) := by
  classical
  let f := fun i : M.ι => (Mat_.embedding C).obj (M.X i)
  let e := M.isoBiproductEmbedding
  exact ⟨{ toFun := fun u i => u ≫ G.map (e.hom ≫ Limits.biproduct.π f i)
           invFun := fun w => ∑ i, w i ≫ G.map (Limits.biproduct.ι f i ≫ e.inv)
           left_inv := fun u => by
             have h : ∑ i, e.hom ≫ Limits.biproduct.π f i ≫ Limits.biproduct.ι f i ≫ e.inv =
                 𝟙 M := by
               simp_rw [← Category.assoc (Limits.biproduct.π f _)]
               rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, Limits.biproduct.total,
                 Category.id_comp, Iso.hom_inv_id]
             simp only [Category.assoc, ← G.map_comp, ← Preadditive.comp_sum, ← G.map_sum]
             rw [Preadditive.comp_sum] at *
             rw [h, G.map_id, Category.comp_id]
           right_inv := fun w => funext fun j => by
             dsimp only
             rw [Preadditive.sum_comp, Finset.sum_eq_single j]
             · simp [← Functor.map_comp, f]
             · intro i _ hij
               simp [← Functor.map_comp, Limits.biproduct.ι_π_ne f hij]
             · simp
           map_add' := fun u v => funext fun i => Preadditive.add_comp .. }⟩

omit [CharZero K] in
/-- Foams into the digon are pairs of foams into `q 1` and into `q⁻¹ 1`. -/
theorem nonempty_hom_digon {a : NFoam K 2}
    (h : eraseObject (FoamTwoCategory.label (underObj a)) = some [2])
    (X : Idempotents.Karoubi (bulletObj a ⟶ bulletObj a)) :
    Nonempty ((X ⟶ (toBullet a a).obj ((Idempotents.toKaroubi _).obj (digonSum a))) ≃+
      (X ⟶ (toBullet a a).obj (qIdentity a (-1))) ×
        (X ⟶ (toBullet a a).obj (qIdentity a 1))) := by
  let x : NFoamDiagrams K 2 := underObj a
  let N : a ⟶ a := ⟨Bool, fun b => Shifted.shift (𝟙 x) (if b then -1 else 1)⟩
  obtain ⟨e⟩ : Nonempty (digonSum a ≅ N) := by
    rw [digonSum, webSum_of_leadsTo 0 (leadsTo_digon h)]
    exact NFoamTest.digon_decomposition x h
  let G := Idempotents.toKaroubi (a ⟶ a) ⋙ toBullet a a
  obtain ⟨f⟩ := nonempty_hom_mat G N X
  exact ⟨({ (G.mapIso e).homToEquiv (Z := X) with
      map_add' := fun u v => Preadditive.add_comp .. } : (X ⟶ G.obj (digonSum a)) ≃+ _).trans
    (f.trans
      { toFun := fun w => (w false, w true)
        invFun := fun w b => match b with | false => w.1 | true => w.2
        left_inv := fun w => funext fun b => by cases b <;> rfl
        right_inv := fun w => rfl
        map_add' := fun u v => rfl })⟩

omit [CharZero K] in
/-- Isomorphic complexes have isomorphic homology of foams. -/
theorem nonempty_foamHomology_iso {a : NFoam K 2}
    {C C' : CochainComplex (Idempotents.Karoubi (a ⟶ a)) ℤ} (e : C ≅ C') (i j : ℤ) :
    Nonempty (foamHomology C i j ≅ foamHomology C' i j) := by
  let : ∀ x y : NFoamBullet K 2, Linear K (x ⟶ y) :=
    Shifted.formalSumsHomLinear K (NFoamBulletDiagrams K 2) smul_mem_bulletDegree
  let : Linear K (Idempotents.Karoubi (bulletObj a ⟶ bulletObj a)) := Idempotents.Karoubi.linear K
  exact ⟨(HomologicalComplex.homologyFunctor _ _ i).mapIso
    (((linearCoyoneda K (Idempotents.Karoubi (bulletObj a ⟶ bulletObj a))).obj
      (Opposite.op ((toBullet a a).obj (qIdentity a j)))).mapHomologicalComplex _ |>.mapIso
      (((toBullet a a).mapHomologicalComplex _).mapIso e))⟩

/-- **The homology of the unknot.** For `sl_2` at the stage `1`, over a field of characteristic
`0` and through every foamation, the complex of the unknot of colour `1` has the homology `K` in
the bidegrees `(0, 1)` and `(0, -1)`, and none in the others. -/
theorem foamHomology_circle
    {Φ : Pseudofunctor (CategorifiedGl K (2 * 1)) (NFoam K 2)} (hΦ : IsFoamation 2 Φ) :
    (∀ j : ℤ, j = 1 ∨ j = -1 →
      Nonempty ((foamHomology (foamComplex hΦ (circle one)) 0 j : ModuleCat K) ≃+ K)) ∧
      ∀ i j : ℤ, i ≠ 0 ∨ (j ≠ 1 ∧ j ≠ -1) →
        Subsingleton (foamHomology (foamComplex hΦ (circle one)) i j : ModuleCat K) := by
  let a := Φ.obj (glWeight K (stageWeight 1 ([] : List (Strand 2))))
  let C : CochainComplex (Idempotents.Karoubi (a ⟶ a)) ℤ := foamComplex hΦ (circle one)
  have h := eraseObject_stage_one hΦ
  have hz : ∀ p : ℤ, p ≠ 0 → Limits.IsZero (C.X p) := fun p hp =>
    foamComplex_of_no_crossing hΦ (circle one) (fun l hl x y o => by
      simp only [circle, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> simp [cup, cap, cross]) hp
  let := BulletHomologySanity.hasZeroObject_webs (k := K) a a
  let e : C ≅ (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (C.X 0) :=
    { hom := HomologicalComplex.mkHomToSingle (𝟙 _) fun p hp =>
        (hz p (by simp at hp; omega)).eq_of_src _ _
      inv := HomologicalComplex.mkHomFromSingle (𝟙 _) fun p hp =>
        (hz p (by simp at hp; omega)).eq_of_tgt _ _
      hom_inv_id := HomologicalComplex.hom_ext _ _ fun p => by
        by_cases hp : p = 0
        · subst hp; simp
        · exact (hz p hp).eq_of_src _ _
      inv_hom_id := HomologicalComplex.from_single_hom_ext (by simp) }
  obtain ⟨⟨-, ⟨g⟩⟩, -⟩ := foamComplex_circle hΦ one le_rfl
  replace g := g.symm
  have hs := hasScalarEnd_replicate (k := K) (n := 2) one_le_two 1
  have split : ∀ j : ℤ, Nonempty ((foamHomology C 0 j : ModuleCat K) ≃+
      (foamHomology ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
          (qIdentity a (-1))) 0 j : ModuleCat K) ×
        (foamHomology ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
          (qIdentity a 1)) 0 j : ModuleCat K)) := fun j => by
    obtain ⟨f⟩ := nonempty_foamHomology_iso e 0 j
    obtain ⟨u⟩ := FoamHomologySanity.foamHomology_single_self (C.X 0) 0 j
    obtain ⟨v⟩ := FoamHomologySanity.foamHomology_single_self (qIdentity a (-1)) 0 j
    obtain ⟨w⟩ := FoamHomologySanity.foamHomology_single_self (qIdentity a 1) 0 j
    obtain ⟨d⟩ := nonempty_hom_digon h ((toBullet a a).obj (qIdentity a j))
    let g' : ((toBullet a a).obj (qIdentity a j) ⟶ (toBullet a a).obj (C.X 0)) ≃+
        ((toBullet a a).obj (qIdentity a j) ⟶
          (toBullet a a).obj ((Idempotents.toKaroubi _).obj (digonSum a))) :=
      { ((toBullet a a).mapIso g.symm).homToEquiv
          (Z := (toBullet a a).obj (qIdentity a j)) with
        map_add' := fun x y => Preadditive.add_comp .. }
    exact ⟨f.toLinearEquiv.toAddEquiv.trans
      (u.trans (g'.trans (d.trans (v.symm.prodCongr w.symm))))⟩
  obtain ⟨hm, hm'⟩ := FoamHomologySanity.foamHomology_of_hasScalarEnd hs (a := a) h (-1)
  obtain ⟨hp, hp'⟩ := FoamHomologySanity.foamHomology_of_hasScalarEnd hs (a := a) h 1
  refine ⟨fun j hj => ?_, fun i j hij => ?_⟩
  · obtain ⟨f⟩ := split j
    rcases hj with rfl | rfl
    · obtain ⟨c⟩ := hp
      have := hm' 1 (by decide)
      let := uniqueOfSubsingleton (0 : (foamHomology ((HomologicalComplex.single _
        (ComplexShape.up ℤ) 0).obj (qIdentity a (-1))) 0 1 : ModuleCat K))
      exact ⟨(f.trans AddEquiv.uniqueProd).trans c⟩
    · obtain ⟨c⟩ := hm
      have := hp' (-1) (by decide)
      let := uniqueOfSubsingleton (0 : (foamHomology ((HomologicalComplex.single _
        (ComplexShape.up ℤ) 0).obj (qIdentity a 1)) 0 (-1) : ModuleCat K))
      exact ⟨(f.trans AddEquiv.prodUnique).trans c⟩
  · by_cases hi : i = 0
    · subst hi
      obtain ⟨f⟩ := split j
      have := hm' j (by omega)
      have := hp' j (by omega)
      exact f.toEquiv.subsingleton
    · obtain ⟨f⟩ := nonempty_foamHomology_iso e i j
      exact ModuleCat.subsingleton_of_isZero
        ((FoamHomologySanity.foamHomology_single (C.X 0) 0 i j hi).of_iso f)

end NonZero

section Independence

/-- **The complex of a diagram does not depend on the foamation**: it is the same, up to isomorphism
of complexes, for every one. -/
theorem foamComplex_independent {Ψ : Pseudofunctor (CategorifiedGl k (2 * s)) (NFoam k n)}
    (hΦ : IsFoamation n Φ) (hΨ : IsFoamation n Ψ) (D : LinkDiagram n) :
    Nonempty ((castHomComplex (hΦ.obj_eq hΨ (stageWeight s ([] : List (Strand n))))
        (hΦ.obj_eq hΨ (stageWeight s ([] : List (Strand n)))) (ladderComplex hΦ D.1 D.2)).1 ≅
      foamComplex hΨ D) :=
  ladderComplex_unique hΦ hΨ D.1 D.2

/-- At every large stage a diagram fits and has the complex of one foamation, to which that of
every other foamation is isomorphic: the complex belongs to the diagram and the stage. -/
theorem exists_foamation_forall_iso (D : LinkDiagram n) : ∃ s₀, ∀ s, s₀ ≤ s →
    FitsStage s D.1 ∧
      ∃ (Φ₀ : Pseudofunctor (CategorifiedGl k (2 * s)) (NFoam k n)) (hΦ₀ : IsFoamation n Φ₀),
        ∀ (Φ : Pseudofunctor (CategorifiedGl k (2 * s)) (NFoam k n)) (hΦ : IsFoamation n Φ),
          Nonempty ((castHomComplex (hΦ.obj_eq hΦ₀ (stageWeight s ([] : List (Strand n))))
              (hΦ.obj_eq hΦ₀ (stageWeight s ([] : List (Strand n))))
              (ladderComplex hΦ D.1 D.2)).1 ≅
            foamComplex hΦ₀ D) := by
  obtain ⟨s₀, h⟩ := foamComplex_source_case (k := k) D
  refine ⟨s₀, fun s hs => ⟨(h s hs).1, ?_⟩⟩
  obtain ⟨Φ₀, hΦ₀⟩ := (h s hs).2
  exact ⟨Φ₀, hΦ₀, fun Φ hΦ => foamComplex_independent hΦ hΦ₀ D⟩

end Independence

section SourceConstruction

open KacMoody Diagram.Layered.Piece FurtherTheory.TurnedCrossings FurtherTheory.ThickWebs

variable {K : Type} [Field K] {n s : ℕ}

/-- The diagram with every crossing built from left-directed ones, cups and caps. -/
def builtDiagram (way : Bool) (D : LinkDiagram n) : LinkDiagram n :=
  ⟨D.1.flatMap (builtLayer way), isTanglePath_flatMap _ (isTanglePath_builtLayer way) _ D.2⟩

variable {Φ₀ : Pseudofunctor (CategorifiedGl K (2 * s)) (NFoam K n)}

/-- The image of the shifted Rickard complex at a node, of the inverse one when `over` is true. -/
def rickardLayer (hΦ : IsFoamation n Φ₀) (i : Fin (2 * s - 1)) (lam : Fin (2 * s) → ℤ)
    (over : Bool) : BoundedHomComplex (completedObj Φ₀ lam) (completedObj Φ₀ (glReflect i lam)) :=
  haveI := completedFunctor_additive Φ₀ hΦ.additive lam (glReflect i lam)
  ⟨((completedFunctor Φ₀ lam (glReflect i lam)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (shiftedRickard i lam over),
    ((hΦ.rickardBounded i lam over _).preimage (add_left_injective _).injOn).subset fun _ h => h⟩

/-- The complexes that the source gives to its pieces.  A left-directed crossing has the image of
the shifted Rickard complex at its node.  A cup is one unshifted web: the label `n` passes the
strands behind, each by a merge and a split, and splits into the labels of the two legs; a cap is
the mirror web. -/
def sourceLayer (hΦ : IsFoamation n Φ₀) : ∀ l : LinkLayer n,
    BoundedHomComplex (completedObj Φ₀ (stageWeight s (l.dom Strand.reverse PEmpty.elim)))
      (completedObj Φ₀ (stageWeight s (l.cod Strand.reverse PEmpty.elim)))
  | (_, .inl f, _) => f.elim
  | (p, .inr (.inl _), q) => singleComplex ((Idempotents.toKaroubi _).obj (webSum _ _
      ((q.zipIdx p.length).reverse.flatMap
        (fun z => [.merge (z.2 + 1), .split z.2 z.1.label]) ++ [.merge p.length]) 0))
  | (p, .inr (.inr (.inl x)), q) => singleComplex ((Idempotents.toKaroubi _).obj (webSum _ _
      (.split p.length x.label :: (q.zipIdx p.length).flatMap
        fun z => [.merge z.2, .split (z.2 + 1) z.1.reverse.label]) 0))
  | (p, .inr (.inr (.inr (x, y, over))), q) =>
    if hp : p.length < 2 * s - 1 then
      castHomComplex rfl (congrArg (completedObj Φ₀) (stageWeight_cross p x y q hp))
        (rickardLayer hΦ ⟨p.length, hp⟩ (stageWeight s (p ++ [x, y] ++ q)) over)
    else layerComplex Φ₀ hΦ.additive hΦ.rickardBounded _

/-- The complex that the source gives to a diagram with left-directed crossings. -/
def sourceComplex (hΦ : IsFoamation n Φ₀) (D : LinkDiagram n) :
    CochainComplex (completedObj Φ₀ (stageWeight s ([] : List (Strand n))) ⟶
      completedObj Φ₀ (stageWeight s ([] : List (Strand n)))) ℤ :=
  (pathComplex (fun u => completedObj Φ₀ (stageWeight s u)) (sourceLayer hΦ) D.1 [] [] D.2).1

/-- At a left-directed crossing the shift of the complex is that of the shifted Rickard complex. -/
theorem image_crossing_forward (hΦ : IsFoamation n Φ₀) (x y : Strand n) (over : Bool)
    (hx : x.forward = true) (hy : y.forward = true) (i : Fin (2 * s - 1))
    (lam mu : Fin (2 * s) → ℤ) (h : glReflect i lam = mu) (ha : lam (leftUpright i) = x.colour)
    (hb : lam (rightUpright i) = y.colour) :
    haveI := completedFunctor_additive Φ₀ hΦ.additive lam mu
    ((completedFunctor Φ₀ lam mu).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (glCrossingComplex x y over i lam mu) =
      (castHomComplex rfl (congrArg (completedObj Φ₀) h) (rickardLayer hΦ i lam over)).1 := by
  subst h
  have hc : glCrossingComplex (k := K) x y over i lam (glReflect i lam) =
      shiftedRickard i lam over := by
    rw [glCrossingComplex, dif_pos rfl, shiftedRickard, ha, hb]
    cases over <;> simp [crossingShift, strandCrossingSign, hx, hy]
  rw [hc]
  rfl

/-- A cup, a cap and a left-directed crossing have the complexes of the source. -/
theorem nonempty_sourceLayer (hΦ : IsFoamation n Φ₀) (l : LinkLayer n)
    (he : Even (l.dom Strand.reverse PEmpty.elim).length) (hs : FitsStage s [l])
    (hl : ∀ x y over, l.2.1 = cross x y over → x.forward = true ∧ y.forward = true) :
    Nonempty (HomotopyEquiv (layerComplex Φ₀ hΦ.additive hΦ.rickardBounded l).1
      (sourceLayer hΦ l).1) := by
  have : ∀ a b : LocalIdempotentCompletion (NFoam K n), Limits.HasZeroObject (a ⟶ b) :=
    fun _ _ => Limits.hasZeroObject_of_hasFiniteBiproducts _
  obtain ⟨hs₁, hs₂⟩ := hs l (by simp)
  obtain ⟨p, f | x | x | ⟨x, y, over⟩, q⟩ := l
  · exact f.elim
  · have he' : Even (p.length + q.length) := by
      simp [Diagram.Layered.Layer.dom, Diagram.Layered.Piece.dom] at he
      grind
    have hs' : p.length + q.length + 2 ≤ 2 * s := by
      simp [Diagram.Layered.Layer.dom, Diagram.Layered.Piece.dom] at hs₁
      omega
    have hw : stageWeight s (p ++ [x.reverse, x] ++ q) + QuantumGroup.Udot.wtDiv (glRoot (2 * s))
        (nodeWord (2 * s) (capWord s p x q)) = stageWeight s (p ++ [] ++ q) := by
      simpa using stageWeight_cap p x q he' hs'
    obtain ⟨e⟩ := nonempty_layerComplex_word Φ₀ hΦ.additive hΦ.rickardBounded
      (l := ((p, cap x, q) : LinkLayer n)) rfl rfl rfl hw
    obtain ⟨-, ⟨e'⟩⟩ := nonempty_cap_iso hΦ p x q he' hs' rfl hw
    exact ⟨e.trans (.ofIso ((HomologicalComplex.single _ _ 0).mapIso e'))⟩
  · have he' : Even (p.length + q.length) := by
      simp [Diagram.Layered.Layer.dom, Diagram.Layered.Piece.dom] at he
      grind
    have hs' : p.length + q.length + 2 ≤ 2 * s := by
      simp [Diagram.Layered.Layer.cod, Diagram.Layered.Piece.cod] at hs₂
      omega
    have hw : stageWeight s (p ++ [] ++ q) + QuantumGroup.Udot.wtDiv (glRoot (2 * s))
        (nodeWord (2 * s) (cupWord s p x q)) = stageWeight s (p ++ [x, x.reverse] ++ q) := by
      simpa using stageWeight_cup p x q he' hs'
    obtain ⟨e⟩ := nonempty_layerComplex_word Φ₀ hΦ.additive hΦ.rickardBounded
      (l := ((p, cup x, q) : LinkLayer n)) rfl rfl rfl hw
    obtain ⟨-, ⟨e'⟩⟩ := nonempty_cup_iso hΦ p x q he' hs' (by simp) hw
    exact ⟨e.trans (.ofIso ((HomologicalComplex.single _ _ 0).mapIso e'))⟩
  · obtain ⟨hx, hy⟩ := hl x y over rfl
    have hp : p.length < 2 * s - 1 := by
      simp [Diagram.Layered.Layer.dom, Diagram.Layered.Piece.dom] at hs₁
      omega
    have := completedFunctor_additive Φ₀ hΦ.additive
      (stageWeight s (p ++ [x, y] ++ q)) (stageWeight s (p ++ [y, x] ++ q))
    refine ⟨.ofIso (eqToIso ?_)⟩
    refine Eq.trans ?_ ((image_crossing_forward hΦ x y over hx hy ⟨p.length, hp⟩
      (stageWeight s (p ++ [x, y] ++ q)) _ (stageWeight_cross p x y q hp) ?_ ?_).trans
        (congrArg Subtype.val ?_))
    · exact congrArg ((completedFunctor Φ₀ (stageWeight s (p ++ [x, y] ++ q))
        (stageWeight s (p ++ [y, x] ++ q))).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (dif_pos hp)
    · simp [stageWeight, stageObject, leftUpright, Strand.label, hx, List.getD]
    · simp [stageWeight, stageObject, rightUpright, Strand.label, hy, List.getD]
    · exact (dif_pos hp : sourceLayer hΦ ((p, cross x y over, q) : LinkLayer n) = _).symm

/-- **The source's construction.**  Build every crossing of a link diagram that is not left-directed
from left-directed ones with cups and caps, on either side, and give the left-directed crossings the
images of the shifted Rickard complexes and the cups and caps their webs: at all large stages the
result is, up to homotopy, the complex of the diagram. -/
theorem foamComplex_built (way : Bool) (D : LinkDiagram n) :
    (∀ l ∈ (builtDiagram way D).1, ∀ x y over, l.2.1 = cross x y over →
      x.forward = true ∧ y.forward = true) ∧
    ∃ s₀, ∀ s, s₀ ≤ s → ∀ (Φ : Pseudofunctor (CategorifiedGl K (2 * s)) (NFoam K n))
      (hΦ : IsFoamation n Φ),
      Nonempty (HomotopyEquiv (foamComplex hΦ D) (sourceComplex hΦ (builtDiagram way D))) := by
  have hfor : ∀ l ∈ (builtDiagram way D).1, ∀ x y over, l.2.1 = cross x y over →
      x.forward = true ∧ y.forward = true := fun l hl => by
    obtain ⟨l', -, h⟩ := List.mem_flatMap.1 hl
    exact builtLayer_forward way l' l h
  refine ⟨hfor, ?_⟩
  obtain ⟨s₁, h₁⟩ := exists_stage_fitsStage D.1
  obtain ⟨s₂, h₂⟩ := exists_stage_fitsStage (builtDiagram way D).1
  refine ⟨max (s₁ + 3) s₂, fun s hs Φ hΦ => ?_⟩
  obtain ⟨h, ⟨e⟩⟩ := sameComplex_flatMap hΦ (builtLayer way) D.1 D.2 (by simp) (fun l hl he => by
    obtain ⟨hd, -⟩ := h₁ (s - 3) (by omega) l hl
    obtain ⟨p, f | x | x | ⟨x, y, over⟩, q⟩ := l
    · exact f.elim
    · exact .refl _ _ _
    · exact .refl _ _ _
    · simp [Diagram.Layered.Layer.dom, Diagram.Layered.Piece.dom] at he hd
      exact sameComplex_builtCrossing hΦ way p x y over q (by grind) (by omega)) _ D.2
  obtain ⟨e'⟩ := nonempty_pathComplex_of_layers (fun u => completedObj Φ (stageWeight s u))
    (layerComplex Φ hΦ.additive hΦ.rickardBounded) (sourceLayer hΦ) _ _ _ h (by simp) fun l hl he =>
      nonempty_sourceLayer hΦ l he (fun l' hl' => by
        obtain rfl : l' = l := by simpa using hl'
        exact h₂ s (by omega) l' hl) (hfor l hl)
  obtain ⟨e₀⟩ := nonempty_ladderComplex_directComplex (hΦ := hΦ) D.2 (by simp)
    (h₁ (s - 3) (by omega))
  exact ⟨(e₀.trans e).trans e'⟩

end SourceConstruction

/-- The complex of a diagram that is cut into two tangles is, up to homotopy, the composite of
their complexes. -/
theorem foamComplex_append (hΦ : IsFoamation n Φ)
    (A B : List (LinkLayer n)) {w : List (Strand n)} (hA : IsTanglePath [] A w)
    (hB : IsTanglePath w B []) (h : IsTanglePath [] (A ++ B) []) :
    Nonempty (HomotopyEquiv (foamComplex hΦ (⟨A ++ B, h⟩ : LinkDiagram n))
      (hcompComplex (ladderComplex hΦ A hA) (ladderComplex hΦ B hB)).1) :=
  nonempty_pathComplex_append _ _ A B hA hB h

section Framing

open Diagram.Layered.Piece KacMoody PresentedBicategory

/-- **The complex sees the framing.**  The unknot of colour `a` with one curl of two left-directed
strands has up to homotopy the web of the circle alone, in the degree `-a` with the shift `a * (n -
a + 1)` if its crossing is positive, and in the opposite degree with the opposite shift if it is
negative. -/
theorem foamComplex_curled {k : Type} [Field k]
    {Φ : Pseudofunctor (CategorifiedGl k (2 * s)) (NFoam k n)} (hΦ : IsFoamation n Φ)
    (x : Strand n) (hx : x.forward = true) (over : Bool) (hs : 3 ≤ s) :
    ∃ L, Nonempty (HomotopyEquiv (foamComplex hΦ (curled x over)) L) ∧
      IsWeb L ((bif over then 1 else -1) * x.colour) [.merge 0, .split 0 x.label]
        ((bif over then -1 else 1) * (x.colour * (n - x.colour + 1))) := by
  let A : List (LinkLayer n) := [([], cup x, [])]
  let B : List (LinkLayer n) := [([], cup x, [x, x.reverse]),
    ([x], cross x.reverse x (!over), [x.reverse]), ([x], cap x.reverse, [x.reverse])]
  let C : List (LinkLayer n) := [([], cap x.reverse, [])]
  have hA : IsTanglePath [] A [x, x.reverse] := ⟨rfl, rfl⟩
  have hB : IsTanglePath [x, x.reverse] B [x, x.reverse] := by
    simp [B, Diagram.Layered.IsPath, Diagram.Layered.Layer.dom, Diagram.Layered.Layer.cod, cup, cap,
      cross, Diagram.Layered.Piece.dom, Diagram.Layered.Piece.cod]
  have hC : IsTanglePath [x, x.reverse] C [] := by
    simp [C, Diagram.Layered.IsPath, Diagram.Layered.Layer.dom, Diagram.Layered.Layer.cod, cap,
      Diagram.Layered.Piece.dom, Diagram.Layered.Piece.cod]
  have hslide : FurtherTheory.TurnedCrossings.SameComplex hΦ [x, x.reverse]
      [([x], cup x, [x.reverse]), ([], cross x x over, [x.reverse, x.reverse])]
      [([], cup x, [x, x.reverse]), ([x], cross x.reverse x (!over), [x.reverse])] := by
    refine .of_equiv (w' := [x, x, x.reverse, x.reverse]) (h := ⟨rfl, rfl, rfl⟩)
      (h' := ⟨rfl, rfl, rfl⟩)
      (nonempty_pathComplex_cupSlide hΦ x x over [] [x.reverse] _ _ _ _ (by simp) ?_)
    simp [FitsStage, Diagram.Layered.Layer.whisker, Diagram.Layered.Layer.dom,
      Diagram.Layered.Layer.cod, Diagram.Layered.Piece.dom, Diagram.Layered.Piece.cod, cup, cross]
    omega
  obtain ⟨h', ⟨e⟩⟩ := hslide.inside A
    [([x], cap x.reverse, [x.reverse]), ([], cap x.reverse, [])] hA _ (curled x over).2
  have hD : foamComplex hΦ (curled x over) = (directComplex hΦ _ (curled x over).2).1 :=
    congrArg Subtype.val (ladderComplex_eq_directComplex hΦ _ (by
      simp only [curled, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        cup, cap, cross]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro y z o h <;> simp at h
      obtain ⟨rfl, rfl, -⟩ := h
      exact ⟨hx, hx⟩))
  obtain ⟨e₁⟩ := nonempty_pathComplex_append (fun u => completedObj Φ (stageWeight s u))
    (layerComplex Φ hΦ.additive hΦ.rickardBounded) A (B ++ C) hA (hB.append hC) h'
  obtain ⟨e₂⟩ := nonempty_pathComplex_append (fun u => completedObj Φ (stageWeight s u))
    (layerComplex Φ hΦ.additive hΦ.rickardBounded) B C hB hC (hB.append hC)
  obtain ⟨L, ⟨f⟩, ⟨i⟩, hz⟩ := FurtherTheory.FoamCurls.exists_curl_web hΦ x (!over) [] [x.reverse]
    (by simp) (by simp; omega) hB
  have hL : {i : ℤ | ¬ Limits.IsZero (L.X i)}.Finite :=
    (Set.finite_singleton ((bif !over then -1 else 1) * (x.colour : ℤ))).subset fun i hi =>
      by_contra fun h => hi (hz i h)
  have b₁ : IsWeb (directComplex hΦ A hA).1 0 [.split 0 x.label] 0 :=
    (layerUdotComplex_cup_web hΦ [] x [] (by simp) (by simp; omega)).rightUnit
  have b₃ : IsWeb (directComplex hΦ C hC).1 0 [.merge 0] 0 :=
    ((layerUdotComplex_cap_web hΦ [] x.reverse [] (by simp) (by simp; omega)).cast
      (congrArg (fun u => Φ.obj (glWeight k (stageWeight s u))) hC.1.symm)).rightUnit
  have b₂ : IsWeb L ((bif !over then -1 else 1) * x.colour) []
      ((bif !over then 1 else -1) * (x.colour * (n - x.colour + 1))) :=
    ⟨⟨FurtherTheory.ThickWebs.leadsTo_nil hΦ (s := s) [x, x.reverse] (by simp)
      (by simp; omega), ⟨i⟩⟩, hz⟩
  refine ⟨(hcompComplex (directComplex hΦ A hA) (hcompComplex ⟨L, hL⟩ (directComplex hΦ C hC))).1,
    ⟨?_⟩, ?_⟩
  · rw [hD]
    exact e.trans (e₁.trans (hcompComplexHomotopyEquiv (.refl _) (e₂.trans
      (hcompComplexHomotopyEquiv f (.refl _)))))
  · have h := b₁.hcomp (IsWeb.hcomp (K := ⟨L, hL⟩) b₂ b₃)
    cases over <;> simp at h ⊢ <;> exact h

open KhovanovStudies.TopWebs in
/-- The terms of the complex of a negative crossing of two left-directed strands of colour `1`, at
any node. -/
theorem negative_terms {k : Type} [Field k] {m : ℕ}
    {Φ : Pseudofunctor (CategorifiedGl k m) (NFoam k 2)} (hΦ : IsFoamation 2 Φ) (i : Fin (m - 1))
    (lam : Fin m → ℤ) (h₀ : (QuantumGroup.ReductiveDatum.gl m).coroot i lam = 0) :
    let F := completedFunctor Φ lam (glReflect i lam)
    let K := glCrossingComplex (k := k) one one true i lam (glReflect i lam)
    Nonempty (F.obj (K.X 1) ≅ (Idempotents.toKaroubi _).obj (webSum _ _ [] (-1))) ∧
      Nonempty (F.obj (K.X 0) ≅
        (Idempotents.toKaroubi _).obj (webSum _ _ (rungWord 2 [(-1, i), (1, i)] lam) 0)) := by
  intro F K
  have hs : crossingShift one one true = -1 := by decide
  constructor
  · obtain ⟨-, ⟨e⟩⟩ := top_glCrossingComplex hΦ one one i lam _ rfl (-1) 0
      (by simp [rickardInvSign, h₀]) (by simp [h₀])
      (by simp [twoBlock, seqIdem, blockIdem, KacMoody.longCross, stairDots, plainWord])
      (d := 1) (t := -1) (by rw [hs]; rfl) (by rw [hs]; simp [divShift, twoBlock])
    exact ⟨e.symm⟩
  · have key : ∀ (ε : ℤˣ) (a b : ℕ) (s : ℤ), ε = -1 → a = 1 → b = 1 → s = 1 →
        ∀ hw : lam + QuantumGroup.Udot.wtDiv (glRoot m) (twoBlock ε i a b) = glReflect i lam,
        Nonempty (F.obj
            ((glShift lam (glReflect i lam) (-1)).obj (glDivPowObj (k := k) _ lam _ hw s)) ≅
          (Idempotents.toKaroubi _).obj (webSum (Φ.obj (glWeight k lam))
            (Φ.obj (glWeight k (glReflect i lam))) (rungWord 2 [(-1, i), (1, i)] lam) 0)) := by
      rintro ε a b s rfl rfl rfl rfl hw
      obtain ⟨e'⟩ := nonempty_glShift_divPow (k := k) _ lam _ hw 1 (-1)
      obtain ⟨e⟩ := nonempty_divPow_image hΦ _ lam _ hw
        (by simp [twoBlock, seqIdem, blockIdem_one]) (1 + -1)
      refine ⟨F.mapIso e' ≪≫ e ≪≫ eqToIso ?_⟩
      congr 2
    simp only [K, glCrossingComplex, dif_pos]
    exact key _ _ _ _ (by simp [rickardInvSign, h₀]) rfl (by simp [h₀]) rfl _

open KhovanovStudies.TopWebs in
/-- The terms of the complex of a positive crossing of two left-directed strands of colour `1`, at
any node. -/
theorem positive_terms {k : Type} [Field k] {m : ℕ}
    {Φ : Pseudofunctor (CategorifiedGl k m) (NFoam k 2)} (hΦ : IsFoamation 2 Φ) (i : Fin (m - 1))
    (lam : Fin m → ℤ) (h₀ : (QuantumGroup.ReductiveDatum.gl m).coroot i lam = 0) :
    let F := completedFunctor Φ lam (glReflect i lam)
    let K := glCrossingComplex (k := k) one one false i lam (glReflect i lam)
    Nonempty (F.obj (K.X (-1)) ≅ (Idempotents.toKaroubi _).obj (webSum _ _ [] 1)) ∧
      Nonempty (F.obj (K.X 0) ≅
        (Idempotents.toKaroubi _).obj (webSum _ _ (rungWord 2 [(-1, i), (1, i)] lam) 0)) := by
  intro F K
  have key : ∀ (ε : ℤˣ) (a b : ℕ) (s : ℤ), ε = -1 → a = b → b ≤ 1 → s = -b →
      ∀ hw : lam + QuantumGroup.Udot.wtDiv (glRoot m) (twoBlock ε i a b) = glReflect i lam,
      Nonempty (F.obj
          ((glShift lam (glReflect i lam) 1).obj (glDivPowObj (k := k) _ lam _ hw s)) ≅
        (Idempotents.toKaroubi _).obj (webSum (Φ.obj (glWeight k lam))
          (Φ.obj (glWeight k (glReflect i lam)))
          (rungWord 2 (List.replicate b (-1, i) ++ List.replicate b (1, i)) lam) (1 - b))) := by
    rintro ε a b s rfl rfl hb rfl hw
    obtain ⟨e'⟩ := nonempty_glShift_divPow (k := k) _ lam _ hw (-a) 1
    obtain ⟨e⟩ := nonempty_divPow_image hΦ _ lam _ hw
      (by simp [twoBlock, seqIdem, blockIdem_of_le_one k _ _ hb]) (-a + 1)
    refine ⟨F.mapIso e' ≪≫ e ≪≫ eqToIso ?_⟩
    congr 2
    · interval_cases a <;> rfl
    · interval_cases a <;> simp [divShift, twoBlock]
  simp only [K, glCrossingComplex, dif_pos]
  constructor
  · exact key _ _ _ _ (by simp [rickardSign, h₀]) (by simp [h₀]) (by simp) (by simp) _
  · exact key _ _ _ _ (by simp [rickardSign, h₀]) (by simp [h₀]) le_rfl rfl _

variable {k : Type} [Field k] {Φ : Pseudofunctor (CategorifiedGl k (2 * 3)) (NFoam k 2)}

/-- The negative crossing of the unknot of colour `1` for `sl_2` with one curl, at the stage `3`. -/
theorem negative_layer (hΦ : IsFoamation 2 Φ) :
    let K := layerUdotComplex hΦ
      (([], cross one one true, [one.reverse, one.reverse]) : LinkLayer 2)
    HasWeb K.1 0 [.split 0 1, .merge 0] 0 ∧ HasWeb K.1 1 [] (-1) := by
  intro K
  let lam : Fin (2 * 3) → ℤ := stageWeight 3 [one, one, one.reverse, one.reverse]
  let i : Fin (2 * 3 - 1) := 0
  have hb : IsBounded 2 lam := by intro j; fin_cases j <;> decide
  have hi : glReflect i lam = lam := by funext j; fin_cases j <;> rfl
  have h := negative_terms hΦ i lam (by decide)
  rw [hi] at h
  obtain ⟨⟨e₁⟩, ⟨e₀⟩⟩ := h
  have hr : rungWord 2 [(-1, i), (1, i)] lam = [.split 0 1, .merge 0] := by decide +kernel
  rw [hr] at e₀
  refine ⟨⟨?_, ⟨e₀⟩⟩, FurtherTheory.ThickWebs.leadsTo_nil hΦ
    [one, one, one.reverse, one.reverse] ⟨2, rfl⟩ (by simp), ⟨e₁⟩⟩
  change LeadsTo (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k lam)) _
  rw [hΦ.obj_weight]
  simp only [foamObj, dif_pos hb]
  refine (?_ : wordAct (webAct 2) _ (eraseObject (some _)) = eraseObject (some _) ∧
    eraseObject (some _) ≠ none)
  clear e₀ e₁ hr
  decide +kernel +revert

/-- **Both terms of the crossing survive.**  The unknot of colour `1` for `sl_2` with one negative
curl has in degree `0` and in degree `1` the closed webs of the two terms of its crossing. -/
theorem foamComplex_curled_terms (hΦ : IsFoamation 2 Φ) :
    ∃ V W : List WebStep, HasWeb (foamComplex hΦ (curled one true)) 0 V 0 ∧
      HasWeb (foamComplex hΦ (curled one true)) 1 W (-1) := by
  let c := layerUdotComplex hΦ (n := 2)
  have c₁ : IsWeb (c ([], cup one, [])).1 0 _ 0 :=
    layerUdotComplex_cup_web hΦ [] one [] (by simp) (by simp)
  have c₂ : IsWeb (c ([one], cup one, [one.reverse])).1 0 _ 0 :=
    layerUdotComplex_cup_web hΦ [one] one [one.reverse] (by simp) (by simp)
  have c₄ : IsWeb (c ([one], cap one.reverse, [one.reverse])).1 0 _ 0 :=
    layerUdotComplex_cap_web hΦ [one] one.reverse [one.reverse] (by simp) (by simp)
  have c₅ : IsWeb (c ([], cap one.reverse, [])).1 0 _ 0 :=
    layerUdotComplex_cap_web hΦ [] one.reverse [] (by simp) (by simp)
  have h₄ := c₄.hcomp c₅.rightUnit
  obtain ⟨h₃, h₃'⟩ := negative_layer hΦ
  have k₃ := h₃.hcomp h₄.1 (.inr h₄.2)
  have k₃' := h₃'.hcomp h₄.1 (.inr h₄.2)
  have k₂ := c₂.1.hcomp k₃ (.inl c₂.2)
  have k₂' := c₂.1.hcomp k₃' (.inl c₂.2)
  have k₁ := c₁.1.hcomp k₂ (.inl c₁.2)
  have k₁' := c₁.1.hcomp k₂' (.inl c₁.2)
  exact ⟨_, _, k₁, k₁'⟩

/-- The positive crossing of the unknot of colour `1` for `sl_2` with one curl, at the stage `3`:
two parallel strands in degree `-1`, the merge followed by the split in degree `0`. -/
theorem positive_layer (hΦ : IsFoamation 2 Φ) :
    let K := layerUdotComplex hΦ
      (([], cross one one false, [one.reverse, one.reverse]) : LinkLayer 2)
    HasWeb K.1 (-1) [] 1 ∧ HasWeb K.1 0 [.split 0 1, .merge 0] 0 := by
  intro K
  let lam : Fin (2 * 3) → ℤ := stageWeight 3 [one, one, one.reverse, one.reverse]
  let i : Fin (2 * 3 - 1) := 0
  have hb : IsBounded 2 lam := by intro j; fin_cases j <;> decide
  have hi : glReflect i lam = lam := by funext j; fin_cases j <;> rfl
  have h := positive_terms hΦ i lam (by decide)
  rw [hi] at h
  obtain ⟨⟨e₁⟩, ⟨e₀⟩⟩ := h
  have hr : rungWord 2 [(-1, i), (1, i)] lam = [.split 0 1, .merge 0] := by decide +kernel
  rw [hr] at e₀
  refine ⟨⟨FurtherTheory.ThickWebs.leadsTo_nil hΦ
    [one, one, one.reverse, one.reverse] ⟨2, rfl⟩ (by simp), ⟨e₁⟩⟩, ?_, ⟨e₀⟩⟩
  change LeadsTo (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k lam)) _
  rw [hΦ.obj_weight]
  simp only [foamObj, dif_pos hb]
  refine (?_ : wordAct (webAct 2) _ (eraseObject (some _)) = eraseObject (some _) ∧
    eraseObject (some _) ≠ none)
  clear e₀ e₁ hr
  decide +kernel +revert

/-- The unknot of colour `1` for `sl_2` with one positive curl has the closed webs of the two terms
of its crossing in the degrees `-1` and `0`. -/
theorem foamComplex_curled_positive_terms (hΦ : IsFoamation 2 Φ) :
    ∃ V W : List WebStep, HasWeb (foamComplex hΦ (curled one false)) (-1) V 1 ∧
      HasWeb (foamComplex hΦ (curled one false)) 0 W 0 := by
  let c := layerUdotComplex hΦ (n := 2)
  have c₁ : IsWeb (c ([], cup one, [])).1 0 _ 0 :=
    layerUdotComplex_cup_web hΦ [] one [] (by simp) (by simp)
  have c₂ : IsWeb (c ([one], cup one, [one.reverse])).1 0 _ 0 :=
    layerUdotComplex_cup_web hΦ [one] one [one.reverse] (by simp) (by simp)
  have c₄ : IsWeb (c ([one], cap one.reverse, [one.reverse])).1 0 _ 0 :=
    layerUdotComplex_cap_web hΦ [one] one.reverse [one.reverse] (by simp) (by simp)
  have c₅ : IsWeb (c ([], cap one.reverse, [])).1 0 _ 0 :=
    layerUdotComplex_cap_web hΦ [] one.reverse [] (by simp) (by simp)
  have h₄ := c₄.hcomp c₅.rightUnit
  obtain ⟨h₃, h₃'⟩ := positive_layer hΦ
  have k₂ := c₂.1.hcomp (h₃.hcomp h₄.1 (.inr h₄.2)) (.inl c₂.2)
  have k₂' := c₂.1.hcomp (h₃'.hcomp h₄.1 (.inr h₄.2)) (.inl c₂.2)
  exact ⟨_, _, c₁.1.hcomp k₂ (.inl c₁.2), c₁.1.hcomp k₂' (.inl c₁.2)⟩

/-- These webs are not zero: the curl keeps its crossing. -/
theorem not_isZero_foamComplex_curled [CharZero k] (hΦ : IsFoamation 2 Φ) :
    ¬ Limits.IsZero ((foamComplex hΦ (curled one true)).X 0) ∧
      ¬ Limits.IsZero ((foamComplex hΦ (curled one true)).X 1) :=
  let ⟨_, _, h, h'⟩ := foamComplex_curled_terms hΦ
  ⟨h.not_isZero, h'.not_isZero⟩

/-- A complex with zero differential that is homotopy equivalent to one without a term in degree `0`
has none there itself. -/
theorem isZero_of_homotopyEquiv {C : Type*} [Category C] [Preadditive C] {K L : CochainComplex C ℤ}
    (e : HomotopyEquiv K L) (hL : Limits.IsZero (L.X 0)) (h : Limits.IsZero (K.X (-1)))
    (hd : K.d 0 1 = 0) : Limits.IsZero (K.X 0) := by
  refine (Limits.IsZero.iff_id_eq_zero _).2 ?_
  have c := e.homotopyHomInvId.comm 0
  rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel 0 1 by simp),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 by simp), hd, h.eq_of_src (K.d (-1) 0) 0] at c
  simp only [HomologicalComplex.comp_f, hL.eq_of_tgt (e.hom.f 0) 0, Limits.zero_comp,
    Limits.comp_zero, zero_add, HomologicalComplex.id_f] at c
  exact c.symm

/-- **The differential is not lost**: the unknot of colour `1` for `sl_2` with one negative curl has
a non-zero differential from degree `0` to degree `1`. -/
theorem foamComplex_curled_d_ne_zero [CharZero k] (hΦ : IsFoamation 2 Φ) :
    (foamComplex hΦ (curled one true)).d 0 1 ≠ 0 := fun hd => by
  obtain ⟨L, ⟨e⟩, -, hz⟩ := foamComplex_curled hΦ one rfl true (by decide)
  exact (not_isZero_foamComplex_curled hΦ).1 (isZero_of_homotopyEquiv e (hz 0 (by simp))
    (foamComplex_curled_degrees hΦ true (by decide) (by simp)) hd)

end Framing

end FoamCat.FoamComplexSanity

namespace Supplements.FoamComplexSanity

open CategoryTheory CategoryTheory.Bicategory FoamCat

variable {k : Type} [CommRing k] {n : ℕ} {a b : NFoam k n}

/-- **Web complexes are the bounded complexes over the additive category of webs**: the images of
these, up to isomorphism, with their differentials. -/
theorem isWebComplex_iff (K : CochainComplex (Idempotents.Karoubi (a ⟶ b)) ℤ) :
    IsWebComplex K ↔ ∃ L : CochainComplex (a ⟶ b) ℤ, {i : ℤ | ¬ Limits.IsZero (L.X i)}.Finite ∧
      Nonempty (((Idempotents.toKaroubi (a ⟶ b)).mapHomologicalComplex _).obj L ≅ K) := by
  have zero : ∀ W : a ⟶ b, Limits.IsZero ((Idempotents.toKaroubi (a ⟶ b)).obj W) ↔
      Limits.IsZero W := fun W => by
    rw [Limits.IsZero.iff_id_eq_zero, Limits.IsZero.iff_id_eq_zero,
      ← (Idempotents.toKaroubi (a ⟶ b)).map_id, Functor.map_eq_zero_iff]
  constructor
  · rintro ⟨hf, h⟩
    choose W e using h
    let i := fun j => (e j).some
    let F := Idempotents.toKaroubi (a ⟶ b)
    refine ⟨{ X := W
              d := fun p q => F.preimage ((i p).hom ≫ K.d p q ≫ (i q).inv)
              shape := fun p q h => F.map_injective (by simp [K.shape p q h])
              d_comp_d' := fun p q r _ _ => F.map_injective (by simp) },
      hf.subset fun j hj hz => hj ((zero _).1 (hz.of_iso (i j))), ⟨?_⟩⟩
    refine HomologicalComplex.Hom.isoOfComponents i fun p q _ => ?_
    change (i p).hom ≫ K.d p q = F.map (F.preimage _) ≫ (i q).hom
    rw [F.map_preimage, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · rintro ⟨L, hf, ⟨e⟩⟩
    have i := fun j => (HomologicalComplex.eval _ _ j).mapIso e
    exact ⟨hf.subset fun j hj hz => hj (((zero _).2 hz).of_iso (i j).symm), fun j => ⟨L.X j, ⟨i j⟩⟩⟩

open FoamCat.FoamComplexSanity

open scoped ZeroObject

/-- **Web complexes are bounded on both sides**: with the empty web in the degrees of a set and zero
in the others, exactly if the set is finite. -/
theorem isWebComplex_degrees_iff [Nontrivial k] (S : Set ℤ) [DecidablePred (· ∈ S)] :
    IsWebComplex ({ X := fun i => (Idempotents.toKaroubi _).obj
                      (if i ∈ S then 𝟙 (emptySeq k n) else 0)
                    d := fun _ _ => 0
                    shape := fun _ _ _ => rfl
                    d_comp_d' := fun _ _ _ _ _ => Limits.zero_comp } :
      CochainComplex (Idempotents.Karoubi (emptySeq k n ⟶ emptySeq k n)) ℤ) ↔ S.Finite := by
  have h₁ : ¬ Limits.IsZero ((Idempotents.toKaroubi _).obj (𝟙 (emptySeq k n))) := fun hz => by
    have h0 := congrArg Idempotents.Karoubi.Hom.f ((Limits.IsZero.iff_id_eq_zero _).1 hz)
    refine one_ne_zero (eq_zero_of_smul_web (k := k) (n := n) (c := 1) ?_)
    rw [one_smul]
    exact (congrArg Subtype.val (Mat_.id_apply_self (𝟙 (emptySeq k n)) PUnit.unit)).symm.trans
      (congrArg Subtype.val (congrFun (congrFun h0 PUnit.unit) PUnit.unit))
  have h₂ : ∀ i : ℤ, ¬ Limits.IsZero ((Idempotents.toKaroubi (emptySeq k n ⟶ emptySeq k n)).obj
      (if i ∈ S then 𝟙 (emptySeq k n) else 0)) ↔ i ∈ S := fun i => by
    by_cases hi : i ∈ S
    · simpa [hi] using h₁
    · simpa [hi] using Functor.map_isZero (Idempotents.toKaroubi _) (Limits.isZero_zero _)
  exact ⟨fun h => h.finite.subset fun i hi => (h₂ i).2 hi,
    fun h => ⟨h.subset fun i hi => (h₂ i).1 hi, fun i => ⟨_, ⟨Iso.refl _⟩⟩⟩⟩

end Supplements.FoamComplexSanity

end
