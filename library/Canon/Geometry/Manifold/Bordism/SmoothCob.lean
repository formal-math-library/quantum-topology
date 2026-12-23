import Canon.Geometry.Manifold.Bordism.CobordismCategory.Construction
import Mathlib.CategoryTheory.Category.Basic

open Set Topology CategoryTheory Manifold ClosedOrientedManifold
open scoped Manifold ContDiff

noncomputable section

universe u

local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)

/-- The oriented bordism category `Cob(n + 1)` as a named type: an object is a closed oriented
`n`-manifold; a morphism is a class of oriented cobordisms (see the `Category` instance).
Composition is the class of a gluing chosen by choice (`Classical.choose`); two gluings of one
pair are diffeomorphic relative to the ends, so the class does not depend on the choice.
See more: Sawin, Direct sum decompositions and indecomposable TQFTs, §2, unnumbered.
See more: Lurie, On the classification of topological field theories, Definition 1.1.1.
See more: Carqueville–Runkel, Introductory lectures on TQFT, §2.2, unnumbered (eqs. 2.15–2.18).
See more: Freed, Remarks on Chern–Simons theory, §3, unnumbered, prose.
See more: Teleman, Five lectures on topological field theory, Definition 1.1, surrounding text.
See more: Freed–Hopkins–Teleman, Consistent orientation of moduli spaces, §1, unnumbered.
See more: Juhász, Defining and classifying TQFTs via surgery, Definition 2.1.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §2, unnumbered, p. 6.
See more: Freed, The cobordism hypothesis, Definition 2.5.
See more: Juhász, Defining and classifying TQFTs via surgery, Definition 2.4.
See more: Kock, Frobenius algebras and 2D topological quantum field theories, §1.2, unnumbered
(intro).
See more: Kock, Frobenius algebras and 2D topological quantum field theories, §1.2.6.
See more: Schommer-Pries, The classification of two-dimensional extended TFTs (thesis), p. xiii.
See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, §1, p. 3.
See more: Carqueville–Runkel, Introductory lectures on TQFT, §2.2, unnumbered (eqs. 2.15–2.16).
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §1, unnumbered.
See more: Freed, The cobordism hypothesis, Definition 2.4.
See more: Freed, Remarks on Chern–Simons theory, §2, unnumbered, prose.
See more: Kock, Frobenius algebras and 2D topological quantum field theories, §1.1.3.
See more: Schommer-Pries, The classification of two-dimensional extended TFTs (thesis), §3.1,
unnumbered.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §8, prose.
Catalogue: qt-def-oriented-n-dimensional-bordism-category. -/
structure SmoothCob (n : ℕ) where
  /-- The closed oriented `n`-manifold that the object is. -/
  toManifold : ClosedOrientedManifold.{u} n

namespace SmoothCob

variable {n : ℕ}

/-- Two gluings of one pair of cobordisms are diffeomorphic relative to the ends. -/
theorem uniqueP : BordismConstruction.Associativity.UniqueP.{u} n :=
  BordismConstruction.Associativity.uniqueP n (BordismConstruction.localDiffeo n)
    (BordismConstruction.SeamCollar.bicollarNE (n := n) (BordismConstruction.localDiffeo n)
      (BordismConstruction.retract n))
    (BordismConstruction.match_ (n := n) (BordismConstruction.localDiffeo n))

/-- Gluing is associative up to diffeomorphism relative to the ends. -/
theorem assocP : BordismConstruction.Associativity.AssocP.{u} n :=
  BordismConstruction.assoc (n := n) (BordismConstruction.localDiffeo n)
    (BordismConstruction.SeamCollar.bicollarNE (n := n) (BordismConstruction.localDiffeo n)
      (BordismConstruction.retract n))
    (BordismConstruction.match_ (n := n) (BordismConstruction.localDiffeo n))

/-- Every closed oriented manifold has a cobordism to itself that is a unit for gluing on both
sides. -/
theorem unitsP : BordismConstruction.Units.{u} n :=
  BordismConstruction.units (n := n)
    (BordismConstruction.collar1 (n := n) (BordismConstruction.localDiffeo n)
      (BordismConstruction.retract n))

/-- The identity class of `Y`: the class of a unit for gluing, chosen by choice. -/
def idClass (Y : ClosedOrientedManifold.{u} n) : CobordismClass Y Y :=
  (Classical.choose (unitsP Y)).toClass

/-- The composite of two classes: the class of a gluing of their chosen representatives, the
gluing chosen by choice. -/
def compClass {Y₀ Y₁ Y₂ : ClosedOrientedManifold.{u} n} (f : CobordismClass Y₀ Y₁)
    (g : CobordismClass Y₁ Y₂) : CobordismClass Y₀ Y₂ :=
  (Classical.choose (BordismConstruction.exists_isGluing n (Quot.out f) (Quot.out g))).toClass

open BordismConstruction.Associativity in
/-- The identity class is a left unit for composition. -/
theorem idClass_compClass {Y₀ Y₁ : ClosedOrientedManifold.{u} n} (f : CobordismClass Y₀ Y₁) :
    compClass (idClass Y₀) f = f := by
  induction f using Quot.ind with | _ W => ?_
  exact Quot.sound (uniqueP (gluing_pre (dif_out _) (dif_out W)
    (Classical.choose_spec (BordismConstruction.exists_isGluing n _ _)))
    ((Classical.choose_spec (unitsP _)).1 _ W))

open BordismConstruction.Associativity in
/-- The identity class is a right unit for composition. -/
theorem compClass_idClass {Y₀ Y₁ : ClosedOrientedManifold.{u} n} (f : CobordismClass Y₀ Y₁) :
    compClass f (idClass Y₁) = f := by
  induction f using Quot.ind with | _ W => ?_
  exact Quot.sound (uniqueP (gluing_pre (dif_out W) (dif_out _)
    (Classical.choose_spec (BordismConstruction.exists_isGluing n _ _)))
    ((Classical.choose_spec (unitsP _)).2 _ W))

open BordismConstruction.Associativity in
/-- Composition of classes is associative. -/
theorem compClass_assoc {Y₀ Y₁ Y₂ Y₃ : ClosedOrientedManifold.{u} n} (f : CobordismClass Y₀ Y₁)
    (g : CobordismClass Y₁ Y₂) (h : CobordismClass Y₂ Y₃) :
    compClass (compClass f g) h = compClass f (compClass g h) := by
  induction f using Quot.ind with | _ A => ?_
  induction g using Quot.ind with | _ B => ?_
  induction h using Quot.ind with | _ C => ?_
  exact Quot.sound (assocP
    (gluing_pre (dif_out A) (dif_out B)
      (Classical.choose_spec (BordismConstruction.exists_isGluing n _ _)))
    (gluing_pre (dif_out _) (dif_out C)
      (Classical.choose_spec (BordismConstruction.exists_isGluing n _ _)))
    (gluing_pre (dif_out B) (dif_out C)
      (Classical.choose_spec (BordismConstruction.exists_isGluing n _ _)))
    (gluing_pre (dif_out A) (dif_out _)
      (Classical.choose_spec (BordismConstruction.exists_isGluing n _ _))))

/-- The oriented bordism category `Cob(n + 1)`: morphisms `X ⟶ Y` are the classes of oriented
cobordisms from `X` to `Y`; the identity is the class of a unit for gluing (the cylinder).
Composition is the class of a gluing chosen by choice (`Classical.choose`); two gluings of one
pair are diffeomorphic relative to the ends, so the class does not depend on the choice.
See more: Sawin, Direct sum decompositions and indecomposable TQFTs, §2, unnumbered.
See more: Lurie, On the classification of topological field theories, Definition 1.1.1.
See more: Carqueville–Runkel, Introductory lectures on TQFT, §2.2, unnumbered (eqs. 2.15–2.18).
See more: Freed, Remarks on Chern–Simons theory, §3, unnumbered, prose.
See more: Teleman, Five lectures on topological field theory, Definition 1.1, surrounding text.
See more: Freed–Hopkins–Teleman, Consistent orientation of moduli spaces, §1, unnumbered.
See more: Juhász, Defining and classifying TQFTs via surgery, Definition 2.1.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs, §2, unnumbered, p. 6.
See more: Freed, The cobordism hypothesis, Definition 2.5.
See more: Juhász, Defining and classifying TQFTs via surgery, Definition 2.4.
See more: Kock, Frobenius algebras and 2D topological quantum field theories, §1.2, unnumbered
(intro).
See more: Kock, Frobenius algebras and 2D topological quantum field theories, §1.2.6.
See more: Schommer-Pries, The classification of two-dimensional extended TFTs (thesis), p. xiii.
See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, §1, p. 3.
See more: Carqueville–Runkel, Introductory lectures on TQFT, §2.2, unnumbered (eqs. 2.15–2.16).
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §1, unnumbered.
See more: Freed, The cobordism hypothesis, Definition 2.4.
See more: Freed, Remarks on Chern–Simons theory, §2, unnumbered, prose.
See more: Kock, Frobenius algebras and 2D topological quantum field theories, §1.1.3.
See more: Schommer-Pries, The classification of two-dimensional extended TFTs (thesis), §3.1,
unnumbered.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §8, prose.
Catalogue: qt-def-oriented-n-dimensional-bordism-category. -/
instance : Category (SmoothCob.{u} n) where
  Hom X Y := CobordismClass X.toManifold Y.toManifold
  id X := idClass X.toManifold
  comp f g := compClass f g
  id_comp f := idClass_compClass f
  comp_id f := compClass_idClass f
  assoc f g h := compClass_assoc f g h

/-- The morphisms `X ⟶ Y` are the classes of cobordisms from `X` to `Y`. -/
theorem hom_def (X Y : SmoothCob.{u} n) :
    (X ⟶ Y) = CobordismClass X.toManifold Y.toManifold := rfl

/-- The identity of `X` is the identity class of its manifold. -/
theorem id_def (X : SmoothCob.{u} n) : 𝟙 X = idClass X.toManifold := rfl

/-- Composition in `SmoothCob n` is `compClass`. -/
theorem comp_def {X Y Z : SmoothCob.{u} n} (f : X ⟶ Y) (g : Y ⟶ Z) :
    f ≫ g = compClass (Y₁ := Y.toManifold) f g := rfl

open BordismConstruction.Associativity in
/-- Every composite of classes of cobordisms is the class of a gluing of them. -/
theorem exists_isGluing {X Y Z : SmoothCob.{u} n} (W₁ : Cobordism X.toManifold Y.toManifold)
    (W₂ : Cobordism Y.toManifold Z.toManifold) :
    ∃ W : Cobordism X.toManifold Z.toManifold, W₁.IsGluing W₂ W ∧
      @Eq (X ⟶ Z) ((W₁.toClass : X ⟶ Y) ≫ (W₂.toClass : Y ⟶ Z)) W.toClass :=
  ⟨_, gluing_pre (dif_out W₁) (dif_out W₂)
    (Classical.choose_spec (BordismConstruction.exists_isGluing n _ _)), rfl⟩

/-- The composite of the classes of two cobordisms is the class of any gluing of them. -/
theorem comp_eq_of_isGluing {X Y Z : SmoothCob.{u} n} {W₁ : Cobordism X.toManifold Y.toManifold}
    {W₂ : Cobordism Y.toManifold Z.toManifold} {W : Cobordism X.toManifold Z.toManifold}
    (h : W₁.IsGluing W₂ W) :
    @Eq (X ⟶ Z) ((W₁.toClass : X ⟶ Y) ≫ (W₂.toClass : Y ⟶ Z)) W.toClass := by
  obtain ⟨V, hV, hc⟩ := exists_isGluing W₁ W₂
  rw [hc]
  exact Quot.sound (uniqueP hV h)

/-- The identity of `Y` is the class of any cobordism `U` that is a unit for gluing on the
right. -/
theorem id_eq_toClass (Y : SmoothCob.{u} n) (U : Cobordism Y.toManifold Y.toManifold)
    (hU : ∀ Y' (W : Cobordism Y' Y.toManifold), W.IsGluing U W) :
    𝟙 Y = (U.toClass : Y ⟶ Y) :=
  Quot.sound (uniqueP (hU _ _) ((Classical.choose_spec (unitsP Y.toManifold)).1 _ U))

open BordismConstruction in
attribute [local instance] cyl_fact in
/-- The identity of `Y` is the class of the cylinder `Y × [0, 1]`: a cobordism `U` with a
diffeomorphism `Y × [0, 1] ≅ U` restricting to the incoming end on `Y × 0` and to the outgoing
end on `Y × 1` (the empty cobordism when `Y` is empty). -/
theorem id_eq_cylinder (Y : SmoothCob.{u} n) :
    ∃ U : Cobordism Y.toManifold Y.toManifold,
      (∃ F : Diffeomorph (𝓑 n) (𝓑 n) (Y.toManifold × unitInterval) U.W ∞,
        (∀ y, F (y, 0) = U.inclIn y) ∧ ∀ y, F (y, 1) = U.inclOut (id y)) ∧
      (U.toClass : Y ⟶ Y) = 𝟙 Y := by
  rcases isEmpty_or_nonempty Y.toManifold with hY | hY
  · obtain ⟨U, hE, -, hU⟩ := empty_units (n := n) hY
    have := hE
    refine ⟨U, ⟨{ toEquiv := Equiv.equivOfIsEmpty _ _
                  contMDiff_toFun := fun x => isEmptyElim x.1
                  contMDiff_invFun := fun x => isEmptyElim x }, fun y => isEmptyElim y,
      fun y => isEmptyElim y⟩, (id_eq_toClass Y U hU).symm⟩
  · refine ⟨_, ⟨Diffeomorph.refl _ _ _, fun _ => rfl, fun _ => rfl⟩,
      (id_eq_toClass Y _ (cylinder_isUnit Y.toManifold).2).symm⟩

/-- The identity of an empty object is the class of the empty cobordism. -/
theorem id_eq_empty (Y : SmoothCob.{u} n) [IsEmpty Y.toManifold] :
    ∃ U : Cobordism Y.toManifold Y.toManifold, IsEmpty U.W ∧ (U.toClass : Y ⟶ Y) = 𝟙 Y := by
  obtain ⟨U, hE, -, hU⟩ := BordismConstruction.empty_units (n := n) (Y := Y.toManifold)
    inferInstance
  exact ⟨U, hE, (id_eq_toClass Y U hU).symm⟩

end SmoothCob
