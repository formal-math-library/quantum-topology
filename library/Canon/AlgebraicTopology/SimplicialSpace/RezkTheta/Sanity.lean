import Canon.AlgebraicTopology.SimplicialSpace.RezkTheta
import Mathlib.Tactic.FinCases
import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment

universe u v

open CategoryTheory Limits Opposite Simplicial HomotopicalAlgebra

noncomputable section

namespace CategoryTheory.RezkThetaSanity

open Theta

set_option quotPrecheck false in
/-- The discrete representable Θ_n-space (helper notation). -/
local notation "yΘ" => (yoneda ⋙ (Functor.whiskeringRight _ _ _).obj
  (Functor.const SimplexCategoryᵒᵖ) : Theta _ ⥤ (Theta _)ᵒᵖ ⥤ SSet.{0})

/-- Every morphism of `Θ_0` (a point) is an isomorphism.
Catalogue: qt-con-rezk-s-n-spaces. -/
theorem isIso_theta_zero {X Y : Theta 0} (f : X ⟶ Y) : IsIso f := by
  let X' : Discrete PUnit := X.unop
  let Y' : Discrete PUnit := Y.unop
  have hs : ∀ A B : Discrete PUnit, Subsingleton (A ⟶ B) := fun A B => inferInstance
  exact ⟨⟨Quiver.Hom.op (Discrete.eqToHom (Subsingleton.elim _ _) : X' ⟶ Y'),
    Quiver.Hom.unop_inj ((hs Y' Y').elim _ _), Quiver.Hom.unop_inj ((hs X' X').elim _ _)⟩⟩

/-- The Segal map restricts on `Θ[θ₂]` to the representable of `θ₂ → θ₄`.
Catalogue: qt-con-rezk-s-n-spaces. -/
theorem segalLocalizer_inl {n : ℕ} (sq : Square (Theta n)) :
    pushout.inl _ _ ≫ segalLocalizer sq = (yΘ).map sq.f₂₄ :=
  pushout.inl_desc _ _ _

/-- The Segal map restricts on `Θ[θ₃]` to the representable of `θ₃ → θ₄`.
Catalogue: qt-con-rezk-s-n-spaces. -/
theorem segalLocalizer_inr {n : ℕ} (sq : Square (Theta n)) :
    pushout.inr _ _ ≫ segalLocalizer sq = (yΘ).map sq.f₃₄ :=
  pushout.inr_desc _ _ _

/-- The completeness map restricts on the `j`-th representable to that of `F j → F(cone point)`.
Catalogue: qt-con-rezk-s-n-spaces. -/
theorem univalenceLocalizer_ι {n : ℕ}
    (F : WithTerminal (WalkingMultispan univalenceShape) ⥤ Theta n) (j) :
    colimit.ι _ j ≫ univalenceLocalizer F = (yΘ).map (F.map (WithTerminal.homFrom j)) :=
  colimit.ι_desc _ _

/-- The completeness map restricts on the `j`-th representable of the multispan diagram (ascribed:
the source is the colimit over the multispan, not a coproduct) to that of `F j → F(cone point)`.
Catalogue: qt-con-rezk-s-n-spaces. -/
theorem univalenceLocalizer_ι_multispan {n : ℕ}
    (F : WithTerminal (WalkingMultispan univalenceShape) ⥤ Theta n)
    (j : WalkingMultispan univalenceShape) :
    colimit.ι ((WithTerminal.incl ⋙ F) ⋙ yΘ) j ≫ univalenceLocalizer F =
      (yΘ).map (F.map (WithTerminal.homFrom j)) :=
  colimit.ι_desc _ _

/-- Degenerate case `n = 0`: every map of Rezk's localising set for Θ_0-spaces is an
isomorphism, so complete Θ_0-spaces are just spaces.
Catalogue: qt-con-rezk-s-n-spaces. -/
theorem rezkLocalizingMaps_zero_isIso ⦃A B : (Theta 0)ᵒᵖ ⥤ SSet.{0}⦄ (f : A ⟶ B)
    (hf : rezkLocalizingMaps 0 f) : IsIso f := by
  rcases hf with ⟨⟨sq, -⟩⟩ | ⟨⟨F, hF⟩⟩
  · have := isIso_theta_zero sq.f₁₃
    have := isIso_theta_zero sq.f₂₄
    exact IsIso.of_isIso_fac_left (segalLocalizer_inl sq)
  · exact hF.elim

/-- The Segal map of every Segal covering square is in Rezk's localising set.
Catalogue: qt-con-rezk-s-n-spaces. -/
theorem segalLocalizer_mem {n : ℕ} (sq : Square (Theta n)) (h : IsSegalCovering sq) :
    rezkLocalizingMaps n (segalLocalizer sq) :=
  Or.inl (MorphismProperty.ofHoms.mk
    (f := fun sq : {sq : Square (Theta n) // IsSegalCovering sq} => segalLocalizer sq.1) ⟨sq, h⟩)

/-- The completeness map of every univalence diagram is in Rezk's localising set.
Catalogue: qt-con-rezk-s-n-spaces. -/
theorem univalenceLocalizer_mem {n : ℕ}
    (F : WithTerminal (WalkingMultispan univalenceShape) ⥤ Theta n)
    (h : IsUnivalenceDiagram n F) : rezkLocalizingMaps n (univalenceLocalizer F) :=
  Or.inr (MorphismProperty.ofHoms.mk
    (f := fun F : {F // IsUnivalenceDiagram n F} => univalenceLocalizer F.1) ⟨F, h⟩)

/-- The Segal map of a Segal covering square is a weak equivalence of `Θ_n Sp`.
Catalogue: qt-con-rezk-s-n-spaces. -/
theorem segalLocalizer_weq {n : ℕ} (sq : Square (Theta n)) (h : IsSegalCovering sq) :
    rezkWeakEquivalences n (segalLocalizer sq) :=
  fun _ hZ => hZ.2 _ (segalLocalizer_mem sq h)

/-- The completeness map of a univalence diagram is a weak equivalence of `Θ_n Sp`.
Catalogue: qt-con-rezk-s-n-spaces. -/
theorem univalenceLocalizer_weq {n : ℕ}
    (F : WithTerminal (WalkingMultispan univalenceShape) ⥤ Theta n)
    (h : IsUnivalenceDiagram n F) : rezkWeakEquivalences n (univalenceLocalizer F) :=
  fun _ hZ => hZ.2 _ (univalenceLocalizer_mem F h)

/-- `g([1], [0]) = [1]([0])` is the 1-cell `c₁` of `Θ_2`.
Catalogue: qt-con-the-comparison-functor-from-multisimplices-to-rezk-s-d-and-i. -/
theorem fromMultisimplex_one_zero :
    (fromMultisimplex 2).obj (![⦋1⦌, ⦋0⦌] : Multisimplex 2) = cell 2 1 (by omega) :=
  rfl

/-- `g([1], [1]) = [1]([1])` is the 2-cell `c₂` of `Θ_2`.
Catalogue: qt-con-the-comparison-functor-from-multisimplices-to-rezk-s-d-and-i. -/
theorem fromMultisimplex_one_one :
    (fromMultisimplex 2).obj (![⦋1⦌, ⦋1⦌] : Multisimplex 2) = cell 2 2 le_rfl :=
  rfl

/-- The first coordinate is the outer one: `g([0], [1])` has base `[0]` (it is an object).
Catalogue: qt-con-the-comparison-functor-from-multisimplices-to-rezk-s-d-and-i. -/
theorem fromMultisimplex_zero_one_base :
    ((fromMultisimplex 2).obj (![⦋0⦌, ⦋1⦌] : Multisimplex 2)).unop.base = op ⦋0⦌ :=
  rfl

/-- For `d = 1`, `g` is the inclusion `Δ → Θ_1`, `[m] ↦ [m](c₀, …, c₀)`.
Catalogue: qt-con-the-comparison-functor-from-multisimplices-to-rezk-s-d-and-i. -/
theorem fromMultisimplex_one (m : Multisimplex 1) :
    (fromMultisimplex 1).obj m = (horizontal 0).obj (m 0) :=
  rfl

section CSS

variable {M : Type u} [Category.{v} M] [ModelCategory M] {c : SSet.{0} ⥤ M}
  {ι : M ⥤ SSet.{0}}

open MonoidalCategory in
/-- Isomorphisms of simplicial sets are weak equivalences.
Catalogue: qt-def-complete-segal-space-enriched-in-m. -/
theorem sSet_weakEquivalences_of_isIso {X Y : SSet.{0}} (f : X ⟶ Y) [IsIso f] :
    SSet.weakEquivalences f := by
  intro Z _
  refine ⟨fun g => ⟨inv f ≫ g, ?_⟩, fun h h' ⟨H⟩ => ?_⟩
  · simpa only [IsIso.hom_inv_id_assoc] using
      (⟨SSet.RelativeMorphism.Homotopy.refl _⟩ : Nonempty (SSet.Homotopy g g))
  · have H' : SSet.Homotopy (inv f ≫ f ≫ h) (inv f ≫ f ≫ h') :=
      { h := inv f ▷ Δ[1] ≫ H.h
        h₀ := by rw [SSet.ι₀_comp_assoc, SSet.Homotopy.h₀]; rfl
        h₁ := by rw [SSet.ι₁_comp_assoc, SSet.Homotopy.h₁]; rfl
        rel := by
          ext n ⟨⟨x, hx⟩, _⟩
          simp only [Subfunctor.bot_obj, Set.bot_eq_empty, Set.mem_empty_iff_false] at hx }
    simpa only [IsIso.inv_hom_id_assoc] using (⟨H'⟩ : Nonempty _)

/-- The mapping space into a levelwise terminal simplicial presheaf is terminal.
Catalogue: qt-def-complete-segal-space-enriched-in-m. -/
def isTerminalMappingSpace {J : Type} [SmallCategory J] (A R : J ⥤ SSet.{0})
    (hR : ∀ j, IsTerminal (R.obj j)) : IsTerminal (SimplicialPresheaf.mappingSpace A R) :=
  have h : ∀ i j, IsTerminal ((ihom (A.obj i)).obj (R.obj j)) := fun i j =>
    have := (ihom.adjunction (A.obj i)).rightAdjoint_preservesLimits.{0, 0}
    (hR j).isTerminalObj (ihom (A.obj i)) _
  IsTerminal.ofUniqueHom
    (fun W => end_.lift (fun j => (h j j).from W) (fun i j _ => (h i j).hom_ext _ _))
    (fun _ _ => end_.hom_ext fun j => (h j j).hom_ext _ _)

/-- A levelwise terminal simplicial presheaf is `S`-local for every `S`.
Catalogue: qt-def-complete-segal-space-enriched-in-m. -/
theorem isLocal_of_forall_isTerminal {J : Type} [SmallCategory J]
    (S : MorphismProperty (J ⥤ SSet.{0})) (R : J ⥤ SSet.{0}) (hR : ∀ j, IsTerminal (R.obj j)) :
    SimplicialPresheaf.IsLocal S R := by
  have hT : IsTerminal R := IsTerminal.ofUniqueHom
    (fun B => { app := fun j => (hR j).from _, naturality := fun _ _ _ => (hR _).hom_ext _ _ })
    (fun B m => NatTrans.ext (funext fun j => (hR j).hom_ext _ _))
  refine ⟨fun A B i _ => ⟨fun _ => ⟨⟨⟨hT.from B, hT.hom_ext _ _, terminal.hom_ext _ _⟩⟩⟩⟩,
    fun A B s _ => ?_⟩
  have hA := isTerminalMappingSpace A R hR
  have hB := isTerminalMappingSpace B R hR
  have : IsIso (SimplicialPresheaf.mappingSpacePrecomp s R) :=
    ⟨⟨hB.from _, hB.hom_ext _ _, hA.hom_ext _ _⟩⟩
  exact sSet_weakEquivalences_of_isIso _

/-- Every level `X_k` of a complete Segal space object is fibrant (`X_k → X₀` is a fibration and
`X₀` is fibrant), so all its levels are ⸢(∞,n-1)-categories⸣ of `M`.
Catalogue: qt-def-complete-segal-space-enriched-in-m. -/
theorem isFibrant_obj {adj : c ⊣ ι} {hadj} {X : SimplicialObject M}
    (h : X.IsCompleteSegalObject adj hadj) (k : ℕ) : IsFibrant (X.obj (op ⦋k⦌)) := by
  have := h.1
  have : Fibration (X.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ 0).op) :=
    (fibration_iff _).2 (h.2.1 k 0)
  exact isFibrant_of_fibration (X.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ 0).op)

/-- Degenerate case: the constant simplicial object at `⊤_M` is a complete Segal space object iff
the space of a point `c(Δ[0]) → ⊤_M` is a weak equivalence (all other clauses hold for it).
Catalogue: qt-def-complete-segal-space-enriched-in-m. -/
theorem isCompleteSegalObject_const_terminal_iff {adj : c ⊣ ι} {hadj} :
    SimplicialObject.IsCompleteSegalObject adj hadj
        ((Functor.const SimplexCategoryᵒᵖ).obj (⊤_ M)) ↔
      weakEquivalences M (terminal.from (c.obj Δ[0])) := by
  have hι : IsTerminal (ι.obj (⊤_ M)) := by
    have := adj.rightAdjoint_preservesLimits
    exact terminalIsTerminal.isTerminalObj ι _
  have e : IsIso (hι.from Δ[0]) :=
    ⟨⟨SSet.stdSimplex.isTerminalObj₀.from _, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _,
      hι.hom_ext _ _⟩⟩
  rw [Subsingleton.elim (terminal.from (c.obj Δ[0]))
    (c.map (hι.from Δ[0]) ≫ adj.counit.app (⊤_ M)),
    MorphismProperty.cancel_left_of_respectsIso (weakEquivalences M)]
  refine ⟨fun h => h.2.2.2.1, fun h => ⟨?_, fun k i => ?_, fun a b => ?_, h, ?_⟩⟩
  · exact ⟨@MorphismProperty.of_isIso M _ (fibrations M) _ _ _ _ _
      ⟨⟨𝟙 _, terminal.hom_ext _ _, terminal.hom_ext _ _⟩⟩⟩
  · exact MorphismProperty.of_isIso (fibrations M) (𝟙 (⊤_ M))
  · refine @MorphismProperty.of_isIso M _ (weakEquivalences M) _ _ _ _ _ ?_
    exact ⟨⟨pullback.fst _ _, terminal.hom_ext _ _,
      pullback.hom_ext (terminal.hom_ext _ _) (terminal.hom_ext _ _)⟩⟩
  · exact ⟨_, 𝟙 _, fun k => sSet_weakEquivalences_of_isIso _,
      isLocal_of_forall_isTerminal _ _ fun _ => hι⟩

end CSS

open NFoldSimplicialObject

/-- `1_0 = ([0], …, [0])`: 0-morphisms are the objects `X_{0,…,0}`.
Catalogue: qt-not-k-morphism-k-cell-of-an-n-fold-segal-space. -/
theorem cellIndex_zero (d : ℕ) : cellIndex d 0 = fun _ => op ⦋0⦌ := by
  funext i; simp [cellIndex]

/-- `1_d = ([1], …, [1])`.
Catalogue: qt-not-k-morphism-k-cell-of-an-n-fold-segal-space. -/
theorem cellIndex_self (d : ℕ) : cellIndex d d = fun _ => op ⦋1⦌ := by
  funext i; simp [cellIndex, i.isLt]

/-- In a 2-fold Segal space the 1-morphisms are the points of `X_{1,0}`.
Catalogue: qt-not-k-morphism-k-cell-of-an-n-fold-segal-space. -/
theorem cellIndex_two_one : cellIndex 2 1 = ![op ⦋1⦌, op ⦋0⦌] := by
  funext i; fin_cases i <;> rfl

/-- For `d = 1` the face `d¹_l` is Mathlib's `δ l` (so `d¹_1` is the source vertex `0`).
Catalogue: qt-not-k-morphism-k-cell-of-an-n-fold-segal-space. -/
theorem cellFace_dim_one (l : Fin 2) : (cellFace (d := 1) 0 l 0).unop = SimplexCategory.δ l := by
  fin_cases l <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => by
    fin_cases x; rfl))

/-- Off its direction the face is the identity: `d²_l` on the first coordinate of `1_2`.
Catalogue: qt-not-k-morphism-k-cell-of-an-n-fold-segal-space. -/
theorem cellFace_off_direction (l : Fin 2) : (cellFace (d := 2) 1 l 0).unop = 𝟙 _ :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => Fin.ext
    (show (if (0 : Fin 2).val = (1 : Fin 2).val then 1 - l.val else x.val) = x.val from
      if_neg (by decide))))

/-- Every `(p+1)`-morphism `f` is an arrow from its face `d_1 f` to its face `d_0 f`.
Catalogue: qt-not-k-morphism-k-cell-of-an-n-fold-segal-space. -/
theorem cellHom_of_faces {d : ℕ} (X : NFoldSimplicialObject d DeltaGenerated.{u}) (p : Fin d)
    (f : X.obj (cellIndex d (p.val + 1))) :
    Nonempty (CellHom X p ((X.map (cellFace p 1)).hom.hom f) ((X.map (cellFace p 0)).hom.hom f)) :=
  ⟨⟨f, rfl, rfl⟩⟩

/-- The degeneracy `1_p → 1_{p+1}` in direction `p`: `σ₀ : [1] → [0]` there.
Catalogue: qt-not-k-morphism-k-cell-of-an-n-fold-segal-space. -/
def cellDegeneracy {d : ℕ} (p : Fin d) : cellIndex d p.val ⟶ cellIndex d (p.val + 1) :=
  fun i => Quiver.Hom.op (SimplexCategory.mkHom
    ⟨fun x => ⟨if i.val = p.val then 0 else x.val, by
        have hx : x.val < (if i.val < p.val + 1 then 1 else 0) + 1 := x.isLt
        change _ < (if i.val < p.val then 1 else 0) + 1
        by_cases hip : i.val = p.val
        · rw [if_pos hip]; omega
        · rw [if_neg hip]
          have : (if i.val < p.val + 1 then 1 else 0) ≤ (if i.val < p.val then 1 else 0) := by
            split_ifs <;> omega
          omega⟩,
      fun x y h => by
        change (if i.val = p.val then 0 else x.val) ≤ (if i.val = p.val then 0 else y.val)
        split_ifs <;> first | (exact le_rfl) | (exact h)⟩)

/-- Every `p`-morphism `a` has an identity `(p+1)`-morphism `a → a` (the degenerate cell).
Catalogue: qt-not-k-morphism-k-cell-of-an-n-fold-segal-space. -/
theorem cellHom_id {d : ℕ} (X : NFoldSimplicialObject d DeltaGenerated.{u}) (p : Fin d)
    (a : X.obj (cellIndex d p.val)) : Nonempty (CellHom X p a a) := by
  have key : ∀ l, cellDegeneracy p ≫ cellFace p l = 𝟙 _ := fun l => funext fun i =>
    Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => by
      have hx : x.val < (if i.val < p.val then 1 else 0) + 1 := x.isLt
      refine Fin.ext ?_
      change (if i.val = p.val then 0 else (if i.val = p.val then 1 - l.val else x.val)) = x.val
      by_cases hip : i.val = p.val
      · rw [if_pos hip]; rw [if_neg (by omega)] at hx; omega
      · rw [if_neg hip, if_neg hip])))
  have e : ∀ l, (X.map (cellFace p l)).hom.hom ((X.map (cellDegeneracy p)).hom.hom a) = a :=
    fun l => congrArg (fun φ => φ.hom.hom a)
      ((X.map_comp _ _).symm.trans ((congrArg X.map (key l)).trans (X.map_id _)))
  exact ⟨⟨(X.map (cellDegeneracy p)).hom.hom a, e 1, e 0⟩⟩

/-- Agreement with the source for `n = 1`: `Cat` is enriched over itself through its cartesian
closed structure (`Cat.cartesianClosed`), and the enriched hom-object `hom(C, D)` of Mathlib's
self-enrichment `MonoidalClosed.enrichedCategorySelf` is the functor category `C ⥤ D`.
Catalogue: qt-con-ncat-is-enriched-over-itself. -/
theorem enrichedCategorySelf_cat_hom (C D : Type v) [Category.{v} C] [Category.{v} D] :
    (@MonoidalClosed.enrichedCategorySelf Cat.{v, v} _ _ Cat.cartesianClosed).Hom
      (Cat.of C) (Cat.of D) = Cat.of (C ⥤ D) :=
  rfl

end CategoryTheory.RezkThetaSanity
