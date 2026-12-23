import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal
import Canon.AlgebraicTopology.SimplicialSpace.SmoothDCategory.Multiple
import Canon.AlgebraicTopology.SimplicialSpace.SegalCategory
import Canon.CategoryTheory.Enriched.Functor
import Canon.AlgebraicTopology.SimplicialCategory.HomotopyHypothesis
import Canon.AlgebraicTopology.Theta.Basic

universe u v

open CategoryTheory Limits Opposite Simplicial SimplexCategory HomotopicalAlgebra

noncomputable section

namespace CategoryTheory.Theta

variable {n : ℕ}

set_option quotPrecheck false in
/-- The discrete representable Θ_n-space `T ↦ Θ_n(T, θ)`, functorially in `θ`. -/
local notation "yΘ" => (yoneda ⋙ (Functor.whiskeringRight _ _ _).obj
  (Functor.const SimplexCategoryᵒᵖ) : Theta _ ⥤ (Theta _)ᵒᵖ ⥤ SSet.{0})

/-- The Segal map of a Segal covering square `θ₁ → θ₂, θ₃ → θ₄` of `Θ_n`: the map
`Θ[θ₂] ⊔_{Θ[θ₁]} Θ[θ₃] → Θ[θ₄]` of discrete representable Θ_n-spaces at which Rezk localises.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §26.4, unnumbered.
Catalogue: qt-con-rezk-s-n-spaces. -/
def segalLocalizer (sq : Square (Theta n)) :
    pushout ((yΘ).map sq.f₁₂) ((yΘ).map sq.f₁₃) ⟶ (yΘ).obj sq.X₄ :=
  pushout.desc ((yΘ).map sq.f₂₄) ((yΘ).map sq.f₃₄) (by
    rw [← Functor.map_comp, ← Functor.map_comp, sq.fac])

/-- The completeness map of a univalence diagram `F` of `Θ_n`: the map from the colimit of the
discrete representables of the multispan of `F` to the representable of its cone point.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §26.4, unnumbered.
Catalogue: qt-con-rezk-s-n-spaces. -/
def univalenceLocalizer (F : WithTerminal (WalkingMultispan univalenceShape) ⥤ Theta n) :
    colimit ((WithTerminal.incl ⋙ F) ⋙ yΘ) ⟶ (yΘ).obj (F.obj .star) :=
  colimit.desc _ ((yΘ).mapCocone (WithTerminal.cocone F))

variable (n) in
/-- Rezk's localising set for complete Θ_n-spaces: the Segal maps of all Segal covering squares
and the completeness maps of all univalence diagrams.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §26.4, unnumbered.
Catalogue: qt-con-rezk-s-n-spaces. -/
def rezkLocalizingMaps : MorphismProperty ((Theta n)ᵒᵖ ⥤ SSet.{0}) :=
  MorphismProperty.ofHoms (fun sq : {sq : Square (Theta n) // IsSegalCovering sq} =>
      segalLocalizer sq.1) ⊔
    MorphismProperty.ofHoms (fun F : {F // IsUnivalenceDiagram n F} => univalenceLocalizer F.1)

variable (n) in
/-- `Θ_n Sp`, Rezk's model category of complete Θ_n-spaces: weak equivalences of the left Bousfield
localisation of the injective structure on `(Theta n)ᵒᵖ ⥤ SSet` at `rezkLocalizingMaps n`.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §26.4, unnumbered.
Catalogue: qt-con-rezk-s-n-spaces. -/
abbrev rezkWeakEquivalences : MorphismProperty ((Theta n)ᵒᵖ ⥤ SSet.{0}) :=
  SimplicialPresheaf.localWeakEquivalences (rezkLocalizingMaps n)

/-- The comparison functor `g : Δ^{×d} → Θ_d`: the point for `d = 0`, and
`g([m₁], …, [m_{d+1}]) = [m₁](g([m₂], …, [m_{d+1}]), …)` with `m₁` equal labels; on a morphism,
the first component is the base and `g` of the rest is every label component.
See more: Grady–Pavlov, Extended field theories are local, p. 12, prose (unnumbered construction).
Catalogue: qt-con-the-comparison-functor-from-multisimplices-to-rezk-s-d-and-i. -/
def fromMultisimplex (d : ℕ) : Multisimplex d ⥤ Theta d :=
  match d with
  | 0 => (Functor.const _).obj (op ⟨PUnit.unit⟩)
  | d + 1 =>
    { obj m := op (⟨op (m 0), fun _ => ((fromMultisimplex d).obj fun i => m i.succ).unop⟩ :
        Wreath _ (thetaOp d))
      map f := Quiver.Hom.op
        ⟨(f 0).op, fun _ _ _ => ((fromMultisimplex d).map fun i => f i.succ).unop⟩
      map_id _ := Quiver.Hom.unop_inj (Wreath.Hom.ext' rfl fun _ _ _ _ =>
        (congrArg Quiver.Hom.unop ((fromMultisimplex d).map_id _)).trans (eqToHom_refl _ rfl).symm)
      map_comp f g := Quiver.Hom.unop_inj (Wreath.Hom.ext' rfl fun _ _ _ _ =>
        congrArg Quiver.Hom.unop
          ((fromMultisimplex d).map_comp (fun i => f i.succ) fun i => g i.succ)) }

end CategoryTheory.Theta

namespace CategoryTheory.SimplicialObject

variable {M : Type u} [Category.{v} M] [ModelCategory M]

open SSet.modelCategoryQuillen in
/-- A complete Segal space object of `M` (an object of `CSS_M`), for `M` modelling
`(∞,n-1)`-categories with spaces `c : SSet ⥤ M` and underlying space `ι` (`c ⊣ ι`). The hypothesis
`hadj` asks that `M` be well behaved: `c ⊣ ι` is a Quillen adjunction (`ι` sends fibrations to Kan
fibrations and trivial fibrations to trivial Kan fibrations) and `c` is homotopically fully
faithful (for every fibrant replacement `w : c K ⟶ Y` the derived unit `K → ι Y` is a weak
equivalence). Conditions: `X₀` fibrant and every vertex map `X_k → X₀` a fibration (so the fibre
products below are homotopy fibre products); every Segal map `X_{a+b} → X_a ×_{X₀} X_b` a weak
equivalence; `X₀` a space (the counit `c(ι X₀) → X₀` a weak equivalence); and the simplicial space
`ι ∘ X` levelwise equivalent to a complete Segal space (local for Rezk's maps).
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §26.4, unnumbered.
Catalogue: qt-def-complete-segal-space-enriched-in-m. -/
@[nolint unusedArguments]
def IsCompleteSegalObject {c : SSet.{0} ⥤ M} {ι : M ⥤ SSet.{0}} (adj : c ⊣ ι)
    (_hadj : fibrations M ≤ (fibrations SSet.{0}).inverseImage ι ∧
      fibrations M ⊓ weakEquivalences M ≤
        (fibrations SSet.{0} ⊓ SSet.weakEquivalences).inverseImage ι ∧
      ∀ (K : SSet.{0}) (Y : M) (w : c.obj K ⟶ Y), weakEquivalences M w → IsFibrant Y →
        SSet.weakEquivalences (adj.unit.app K ≫ ι.map w))
    (X : SimplicialObject M) : Prop :=
  IsFibrant (X.obj (op ⦋0⦌)) ∧
    (∀ (k : ℕ) (i : Fin (k + 1)), fibrations M (X.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ i).op)) ∧
    (∀ a b : ℕ, weakEquivalences M (pullback.lift
      (f := X.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ (Fin.last a)).op)
      (g := X.map (SimplexCategory.const ⦋0⦌ ⦋b⦌ 0).op)
      (X.map (SimplexCategory.subinterval (n := a + b) 0 a (by omega)).op)
      (X.map (SimplexCategory.subinterval a b le_rfl).op) (by
        simp only [← Functor.map_comp, ← op_comp, SimplexCategory.const_subinterval_eq]
        congr 3; ext
        simp only [Fin.val_last, zero_add, Fin.coe_ofNat_eq_mod, Nat.zero_mod, add_zero]))) ∧
    weakEquivalences M (adj.counit.app (X.obj (op ⦋0⦌))) ∧
    ∃ (R : SimplexCategoryᵒᵖ ⥤ SSet.{0}) (j : X ⋙ ι ⟶ R),
      SimplicialPresheaf.injectiveWeakEquivalences _ j ∧
        SimplicialPresheaf.IsLocal SimplicialPresheaf.rezkLocalizingMaps R

end CategoryTheory.SimplicialObject

namespace CategoryTheory.NFoldSimplicialObject

variable {d : ℕ}

variable (d) in
/-- The multisimplex `1_j`: `[1]` in the directions `i < j` (Grady–Pavlov's `i ≤ j`, 1-based) and
`[0]` in the others; `1_0` is `([0], …, [0])`.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Notation 4.4.1.
Catalogue: qt-not-k-morphism-k-cell-of-an-n-fold-segal-space. -/
def cellIndex (j : ℕ) : Fin d → SimplexCategoryᵒᵖ :=
  fun i => op ⦋if i.val < j then 1 else 0⦌

/-- The face `d^{p+1}_l : 1_{p+1} → 1_p` in direction `p` (0-based): `δ_l : [0] → [1]`, which
misses the vertex `l`, in direction `p` and the identity in the other directions.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Notation 4.4.1.
Catalogue: qt-not-k-morphism-k-cell-of-an-n-fold-segal-space. -/
def cellFace (p : Fin d) (l : Fin 2) : cellIndex d (p.val + 1) ⟶ cellIndex d p.val :=
  fun i => Quiver.Hom.op (mkHom
    ⟨fun x => ⟨if i.val = p.val then 1 - l.val else x.val, by
        have hx : x.val < (if i.val < p.val then 1 else 0) + 1 := x.isLt
        have hl := l.isLt
        have e1 : (if i.val < p.val then 1 else 0) ≤ (if i.val < p.val + 1 then 1 else 0) := by
          split_ifs <;> omega
        have e2 : i.val = p.val → (if i.val < p.val + 1 then 1 else 0) = 1 :=
          fun h => if_pos (by omega)
        change _ < (if i.val < p.val + 1 then 1 else 0) + 1
        by_cases hip : i.val = p.val
        · rw [if_pos hip]; have := e2 hip; omega
        · rw [if_neg hip]; omega⟩,
      fun x y h => by
        change (if i.val = p.val then 1 - l.val else x.val) ≤
          (if i.val = p.val then 1 - l.val else y.val)
        split_ifs <;> first | (exact le_rfl) | (exact h)⟩)

/-- A `(p+1)`-morphism `f : a → b` of a d-fold simplicial space `X`, for `p`-morphisms `a`, `b`: a
point `f` of `X(1_{p+1})` with `d^{p+1}_1 f = a` and `d^{p+1}_0 f = b`.
See more: Grady–Pavlov, The geometric cobordism hypothesis, Notation 4.4.1.
Catalogue: qt-not-k-morphism-k-cell-of-an-n-fold-segal-space. -/
def CellHom (X : NFoldSimplicialObject d DeltaGenerated.{u}) (p : Fin d)
    (a b : X.obj (cellIndex d p.val)) : Type u :=
  {f : X.obj (cellIndex d (p.val + 1)) //
    (X.map (cellFace p 1)).hom.hom f = a ∧ (X.map (cellFace p 0)).hom.hom f = b}

end CategoryTheory.NFoldSimplicialObject
