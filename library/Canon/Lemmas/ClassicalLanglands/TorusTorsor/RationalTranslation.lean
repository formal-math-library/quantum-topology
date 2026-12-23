import Canon.Lemmas.ClassicalLanglands.TorusTorsor.OfCocycle
import Canon.Lemmas.ClassicalLanglands.TorusTorsor.Orders

/-!
# Rational translations between sections of a torus torsor

Two sections of a torsor of a split torus on non-empty open subsets of an integral scheme differ,
over their common domain, by a point of the torus; its rational characters are the rational
translation from the first section to the second.  Translations compose, and do not change under
morphisms of torsors.

## Main results

* `AlgebraicGeometry.SplitTorus.ratTranslation`: the rational translation.
* `AlgebraicGeometry.SplitTorus.ratTranslation_mul`: its composition law.
* `AlgebraicGeometry.SplitTorus.ratTranslation_map`: its invariance.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace
open scoped MonObj

noncomputable section

namespace AlgebraicGeometry

/-- Two non-empty open subsets of an irreducible scheme meet. -/
theorem nonempty_inf {X : Scheme.{u}} [IrreducibleSpace X] (U V : X.Opens) [hU : Nonempty U]
    [hV : Nonempty V] : Nonempty (U ⊓ V : X.Opens) := by
  obtain ⟨x, hx⟩ := nonempty_preirreducible_inter U.isOpen V.isOpen
    (Set.nonempty_coe_sort.1 hU) (Set.nonempty_coe_sort.1 hV)
  exact ⟨⟨x, hx⟩⟩

namespace SplitTorus

variable {k : Type u} [CommRing k] {M : Type u} [AddCommGroup M]
  {P P' X : Over (Spec (CommRingCat.of k))} [IsIntegral X.left]
  [RightActObj (scheme k M) P] [RightActObj (scheme k M) P'] {π : P ⟶ X} {π' : P' ⟶ X}
  (hP : IsPullback (RightActObj.act (M := scheme k M) (X := P)) (fst P (scheme k M)) π π)
  {V V' V'' W : X.left.Opens} [Nonempty V] [Nonempty V'] [Nonempty V'']
  {σ : openOver V ⟶ P} {σ' : openOver V' ⟶ P} {σ'' : openOver V'' ⟶ P}
  (hσ : σ ≫ π = openι V) (hσ' : σ' ≫ π = openι V') (hσ'' : σ'' ≫ π = openι V'')

omit [IsIntegral X.left] [RightActObj (scheme k M) P] [Nonempty V] [Nonempty V'] in
include hσ hσ' in
/-- Two sections lie over the same point on a common open subset. -/
theorem openIncl_comp_eq (h : W ≤ V) (h' : W ≤ V') :
    (openIncl h ≫ σ) ≫ π = (openIncl h' ≫ σ') ≫ π := by
  rw [Category.assoc, hσ, Category.assoc, hσ', openIncl_ι, openIncl_ι]

/-- **The rational translation** from the section `σ` to the section `σ'`: the rational
characters of the point of the torus that carries `σ` to `σ'` over their common domain. -/
def ratTranslation : Multiplicative M →* X.left.functionFieldˣ :=
  haveI := nonempty_inf V V'
  genericChar (V ⊓ V') (RightActObj.existsUnique_translation hP _ _
    (openIncl_comp_eq hσ hσ' inf_le_left inf_le_right)).choose

/-- The rational translation can be computed on every non-empty common open subset. -/
theorem ratTranslation_eq [Nonempty W] (h : W ≤ V) (h' : W ≤ V')
    (g : openOver W ⟶ scheme k M)
    (hg : lift (openIncl h ≫ σ) g ≫ RightActObj.act = openIncl h' ≫ σ') :
    ratTranslation hP hσ hσ' = genericChar W g := by
  have := nonempty_inf V V'
  let t := RightActObj.existsUnique_translation hP _ _
    (openIncl_comp_eq hσ hσ' (inf_le_left : V ⊓ V' ≤ V) inf_le_right)
  have ht : g = openIncl (le_inf h h') ≫ t.choose := by
    refine (RightActObj.existsUnique_translation hP _ _ (openIncl_comp_eq hσ hσ' h h')).unique hg ?_
    have := congrArg (openIncl (le_inf h h') ≫ ·) t.choose_spec.1
    simp only [comp_lift_assoc] at this
    simp only [← Category.assoc (openIncl (le_inf h h')), openIncl_comp] at this
    exact this
  rw [ht, genericChar_comp _ (openIncl_ι _)]
  rfl

/-- On every common open subset some point of the torus carries one section to the other, with
the rational translation as its characters. -/
theorem exists_ratTranslation_eq [Nonempty W] (h : W ≤ V) (h' : W ≤ V') :
    ∃ g : openOver W ⟶ scheme k M,
      lift (openIncl h ≫ σ) g ≫ RightActObj.act = openIncl h' ≫ σ' ∧
        genericChar W g = ratTranslation hP hσ hσ' := by
  obtain ⟨g, hg, -⟩ := RightActObj.existsUnique_translation hP _ _ (openIncl_comp_eq hσ hσ' h h')
  exact ⟨g, hg, (ratTranslation_eq hP hσ hσ' h h' g hg).symm⟩

/-- The rational translation from a section to itself is trivial. -/
theorem ratTranslation_self : ratTranslation hP hσ hσ = 1 := by
  rw [ratTranslation_eq hP hσ hσ le_rfl le_rfl 1 (RightActObj.act_one _), map_one]

/-- **Rational translations compose.** -/
theorem ratTranslation_mul :
    ratTranslation hP hσ hσ' * ratTranslation hP hσ' hσ'' = ratTranslation hP hσ hσ'' := by
  have := nonempty_inf V V'
  have := nonempty_inf (V ⊓ V') V''
  obtain ⟨g, hg, hgc⟩ := exists_ratTranslation_eq hP hσ hσ'
    (inf_le_left.trans inf_le_left : V ⊓ V' ⊓ V'' ≤ V) (inf_le_left.trans inf_le_right)
  obtain ⟨g', hg', hgc'⟩ := exists_ratTranslation_eq hP hσ' hσ''
    (inf_le_left.trans inf_le_right : V ⊓ V' ⊓ V'' ≤ V') inf_le_right
  rw [← hgc, ← hgc', ← map_mul, ratTranslation_eq hP hσ hσ''
    (inf_le_left.trans inf_le_left : V ⊓ V' ⊓ V'' ≤ V) inf_le_right (g * g')]
  rw [RightActObj.act_mul, hg, hg']

/-- The rational translation back is the inverse. -/
theorem ratTranslation_inv : (ratTranslation hP hσ hσ')⁻¹ = ratTranslation hP hσ' hσ :=
  MonoidHom.ext fun m ↦ inv_eq_of_mul_eq_one_right <| DFunLike.congr_fun
    ((ratTranslation_mul hP hσ hσ' hσ).trans (ratTranslation_self hP hσ)) m

/-- The rational translation consists of units on the common domain. -/
theorem isRationalUnit_ratTranslation (m : Multiplicative M) :
    IsRationalUnit (V ⊓ V') (ratTranslation hP hσ hσ' m) :=
  haveI := nonempty_inf V V'
  isRationalUnit_genericChar _ _ m

/-- Translating a section by a point of the torus multiplies by its rational characters. -/
theorem ratTranslation_act (g : openOver V ⟶ scheme k M)
    (hσg : (lift σ g ≫ RightActObj.act) ≫ π = openι V) :
    ratTranslation hP hσ hσg = genericChar V g := by
  refine ratTranslation_eq hP hσ hσg le_rfl le_rfl g ?_
  have e : openIncl (le_refl V) = 𝟙 (openOver V) :=
    openι_cancel (by rw [openIncl_ι, Category.id_comp])
  rw [e, Category.id_comp, Category.id_comp]

variable
  (hP' : IsPullback (RightActObj.act (M := scheme k M) (X := P')) (fst P' (scheme k M)) π' π')

/-- **Rational translations are invariant** under equivariant morphisms over the base. -/
theorem ratTranslation_map (f : P ⟶ P')
    (hf : RightActObj.act ≫ f = lift (fst P (scheme k M) ≫ f) (snd P _) ≫ RightActObj.act)
    {τ : openOver V ⟶ P'} {τ' : openOver V' ⟶ P'} (hτ : τ ≫ π' = openι V)
    (hτ' : τ' ≫ π' = openι V') (e : σ ≫ f = τ) (e' : σ' ≫ f = τ') :
    ratTranslation hP' hτ hτ' = ratTranslation hP hσ hσ' := by
  have := nonempty_inf V V'
  obtain ⟨g, hg, hgc⟩ := exists_ratTranslation_eq hP hσ hσ' (inf_le_left : V ⊓ V' ≤ V) inf_le_right
  rw [← hgc]
  refine ratTranslation_eq hP' hτ hτ' inf_le_left inf_le_right g ?_
  rw [← e, ← e', ← Category.assoc _ σ' f, ← hg, Category.assoc _ _ f, hf, comp_lift_assoc]
  simp

end SplitTorus

end AlgebraicGeometry
