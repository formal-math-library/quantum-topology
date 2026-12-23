import Canon.AlgebraicGeometry.IndCoh.SingularSupport
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

open CategoryTheory Limits Opposite Simplicial AlgebraicGeometry

namespace SingularSupportWidening.NonSurjectiveCech

/-- Pullback of families of `ℚ`-vector spaces along `g : X' → X`, `(M_x) ↦ (M_{g x'})`,
the pullback of quasi-coherent sheaves on discrete `ℚ`-schemes.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §7.5.6, unnumbered.
Catalogue: rt-con-cosimplicial-singular-support-bounded-indcoh-category-ech-ne. -/
def familyPullback {X X' : Type} (g : X' → X) :
    (X → ModuleCat.{0} ℚ) ⥤ (X' → ModuleCat.{0} ℚ) where
  obj M x := M (g x)
  map φ x := φ (g x)

/-- `Z ↦ ∏_X Vect_ℚ` on `Z = ⊔_X Spec ℚ`, as a nerve, with pullback `g^!`; it stands in
for `IndCoh(Z)` (an abelian 1-category, not stable: the construction does not ask for more).
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §7.5.6, unnumbered.
Catalogue: rt-con-cosimplicial-singular-support-bounded-indcoh-category-ech-ne. -/
def familyIndCoh : Typeᵒᵖ ⥤ SSet.{1} where
  obj X := nerve (X.unop → ModuleCat.{0} ℚ)
  map g := nerveMap (familyPullback g.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `Z ↦ Set X`, the closed subsets of `Sing(Z) = Z` for `Z = ⊔_X Spec ℚ` (smooth of
dimension `0`), with pullback the preimage.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §7.5.6, unnumbered.
Catalogue: rt-con-cosimplicial-singular-support-bounded-indcoh-category-ech-ne. -/
def subsetSing : Typeᵒᵖ ⥤ Type where
  obj X := Set X.unop
  map g := TypeCat.ofHom (Set.preimage g.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The support formalism on discrete `ℚ`-schemes (the category `Type`, a map of schemes
being a map of index sets): a family `M = (M_x)` has singular support in `Y ⊆ X` when `M_x = 0`
for every `x ∉ Y`. Not printed in the source.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §7.5.6, unnumbered.
Catalogue: rt-con-cosimplicial-singular-support-bounded-indcoh-category-ech-ne. -/
def supportFormalism : SingularSupportFormalism.{0, 1} Type where
  indCoh := familyIndCoh
  quasicategory _ := inferInstanceAs (SSet.Quasicategory (nerve _))
  sing := subsetSing
  order X := inferInstanceAs (PartialOrder (Set X.unop))
  orderTop X := inferInstanceAs (OrderTop (Set X.unop))
  bounded {X} Y M := ∀ x : X.unop, x ∉ (show Set X.unop from Y) → IsZero ((M.obj 0) x)
  bounded_mono h _ hM x hx := hM x fun hy ↦ hx (h hy)
  bounded_top _ _ hx := absurd (Set.mem_univ _) hx
  bounded_map g _ _ hM x hx := hM (g.unop x) hx

/-- The arrow `Spec ℚ → Spec ℚ ⊔ Spec ℚ` onto the point `true`, as a map of index sets
`PUnit → Bool`; it is not surjective.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §7.5.6, unnumbered.
Catalogue: rt-con-cosimplicial-singular-support-bounded-indcoh-category-ech-ne. -/
def pointToBool : Arrow Type := Arrow.mk (TypeCat.ofHom fun _ : PUnit ↦ true)

/-- The family `ℚ` at `true`, `0` at `false`, a vertex of `IndCoh(Spec ℚ ⊔ Spec ℚ)`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §7.5.6, unnumbered.
Catalogue: rt-con-cosimplicial-singular-support-bounded-indcoh-category-ech-ne. -/
def trueFamily : (familyIndCoh.obj (op Bool)) _⦋0⦌ :=
  ComposableArrows.mk₀ fun b ↦ cond b (ModuleCat.of ℚ ℚ) (ModuleCat.of ℚ PUnit)

/-- The family `ℚ` at `false`, `0` at `true`, a vertex of `IndCoh(Spec ℚ ⊔ Spec ℚ)`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §7.5.6, unnumbered.
Catalogue: rt-con-cosimplicial-singular-support-bounded-indcoh-category-ech-ne. -/
def falseFamily : (familyIndCoh.obj (op Bool)) _⦋0⦌ :=
  ComposableArrows.mk₀ fun b ↦ cond b (ModuleCat.of ℚ PUnit) (ModuleCat.of ℚ ℚ)

/-- Fact (1), the construction at the instance: `IndCoh_{Y^•}(Z^•)` over the Čech nerve of the
non-surjective `pointToBool`, with `Y = {true} ⊂ Sing(Spec ℚ ⊔ Spec ℚ)`, is formed, and its
augmentation level is `IndCoh_Y(Z₂)` as the print has it: the family `ℚ` at `true` is one of its
vertices, and the family `ℚ` at `false` is not.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §7.5.6, unnumbered.
Catalogue: rt-con-cosimplicial-singular-support-bounded-indcoh-category-ech-ne. -/
theorem cechIndCoh_left_vertices :
    (∃ M : (supportFormalism.cechIndCoh pointToBool (show Set Bool from {true})).left _⦋0⦌,
        (show ((familyIndCoh.obj (op Bool)).fullSubcomplex
          (supportFormalism.bounded (supportFormalism.cechBound pointToBool
            (show Set Bool from {true}) .star))).toSSet _⦋0⦌ from M).1 = trueFamily) ∧
      ∀ M : (supportFormalism.cechIndCoh pointToBool (show Set Bool from {true})).left _⦋0⦌,
        (show ((familyIndCoh.obj (op Bool)).fullSubcomplex
          (supportFormalism.bounded (supportFormalism.cechBound pointToBool
            (show Set Bool from {true}) .star))).toSSet _⦋0⦌ from M).1 ≠ falseFamily := by
  have hid : (SingularSupportFormalism.cechDiagram pointToBool).map
      (WithInitial.starInitial.to .star) = 𝟙 _ := by
    rw [WithInitial.starInitial.hom_ext (WithInitial.starInitial.to _) (𝟙 _)]
    exact CategoryTheory.Functor.map_id _ _
  have hmem (x : Bool) : x ∈ (show Set Bool from
      supportFormalism.cechBound pointToBool (show Set Bool from {true}) .star) ↔ x = true := by
    change ((SingularSupportFormalism.cechDiagram pointToBool).map
      (WithInitial.starInitial.to .star)).unop x ∈ ({true} : Set Bool) ↔ _
    rw [hid]
    rfl
  refine ⟨⟨⟨trueFamily, fun _ x hx ↦ ?_⟩, rfl⟩, fun M hM ↦ ?_⟩
  · cases x
    · exact ModuleCat.isZero_of_iff_subsingleton.2 (inferInstanceAs (Subsingleton PUnit))
    · exact absurd ((hmem true).2 rfl) hx
  · have h := M.2 (𝟙 _)
    rw [op_id, Functor.map_id_apply] at h
    have h0 := h false fun hf ↦ Bool.false_ne_true ((hmem false).1 hf)
    change IsZero (((show ((familyIndCoh.obj (op Bool)).fullSubcomplex
      (supportFormalism.bounded (supportFormalism.cechBound pointToBool
        (show Set Bool from {true}) .star))).toSSet _⦋0⦌ from M).1.obj 0) false) at h0
    rw [hM] at h0
    exact not_subsingleton ℚ (ModuleCat.isZero_of_iff_subsingleton.1 h0)

/-- Fact (2), the dropped assumption fails at the instance: the arrow `pointToBool` is not
surjective (the point `false` is not hit), so it is not a smooth cover as the source requires.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §7.5.6, unnumbered.
Catalogue: rt-con-cosimplicial-singular-support-bounded-indcoh-category-ech-ne. -/
theorem pointToBool_not_surjective : ¬ Function.Surjective pointToBool.hom := fun h ↦ by
  obtain ⟨_, hx⟩ := h false
  cases hx

end SingularSupportWidening.NonSurjectiveCech
