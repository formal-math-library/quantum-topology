import Canon.AlgebraicTopology.Quasicategory.RightFibration
import Canon.CategoryTheory.Comma.Final
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.CategoryTheory.Functor.Derived.Adjunction
import Mathlib.CategoryTheory.LocallyCartesianClosed.ExponentiableMorphism
import Canon.AlgebraicTopology.Quasicategory.Cocartesian
/-!
# Proper and smooth maps of simplicial sets

Proper and smooth maps, the homotopy categories of right and of left fibrations over a simplicial
set, the dependent product along a map, the derived adjunctions between these categories, and base
change.
-/

universe u

open CategoryTheory Limits Simplicial

namespace SSet

/-- `p : A → B` is *proper* if for all pullback squares `A'' → A' → A` over `B'' → B' → B`, the map
`u' : A'' → A'` is final whenever `v : B'' → B'` is final.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 4.4.1.
See more: Nguyen, Covariant & Contravariant Homotopy Theories, arXiv:1908.06879, 4.11 (and Definition
3.12).
Catalogue: ht-def-proper-morphism. -/
def properMorphisms : MorphismProperty SSet.{u} := fun A B p ↦
  ∀ ⦃A' B' A'' B'' : SSet.{u}⦄ (u : A' ⟶ A) (p' : A' ⟶ B') (w : B' ⟶ B) (u' : A'' ⟶ A')
    (p'' : A'' ⟶ B'') (v : B'' ⟶ B'), IsPullback u p' p w → IsPullback u' p'' p' v →
      finalMorphisms v → finalMorphisms u'

/-- `p : A → B` is *smooth* if `pᵒᵖ : Aᵒᵖ → Bᵒᵖ` is proper.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 4.4.15.
See more: Nguyen, Covariant & Contravariant Homotopy Theories, arXiv:1908.06879, 4.11.
Catalogue: ht-def-smooth-morphism. -/
def smoothMorphisms : MorphismProperty SSet.{u} := fun _ _ p ↦ properMorphisms (opFunctor.map p)

/-- The maps `f : X → Y` over `A` such that `Map_A(Y, W) → Map_A(X, W)` is a weak equivalence for
every `W → A` in `P`: for `P` the right (left) fibrations, the contravariant (covariant) ones.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.8.
See more: Stevenson, Covariant model structures and simplicial localization, arXiv:1512.04815, §2.2
(covariant form; contravariant is dual), R(B) before Theorem 2.7; Nguyen, Covariant & Contravariant
Homotopy Theories, arXiv:1908.06879, Definition 2.38.
Catalogue: ht-con-rfib-a-and-the-derived-adjunctions-p-rp-and-p-lp-rp-for-prop. -/
def weakEquivalencesOver (P : MorphismProperty SSet.{u}) (A : SSet.{u}) :
    MorphismProperty (Over A) := fun _ _ f ↦
  ∀ W : Over A, P W.hom → IsWeakEquivalence (relativeMappingSpaceOver.precomp f W)

/-- `sSet/A` localized at `weakEquivalencesOver P A`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.8.
See more: Stevenson, Covariant model structures and simplicial localization, arXiv:1512.04815, §2.2
(covariant form; contravariant is dual), R(B) before Theorem 2.7; Nguyen, Covariant & Contravariant
Homotopy Theories, arXiv:1908.06879, Definition 2.38.
Catalogue: ht-con-rfib-a-and-the-derived-adjunctions-p-rp-and-p-lp-rp-for-prop. -/
abbrev HoOver (P : MorphismProperty SSet.{u}) (A : SSet.{u}) :=
  (weakEquivalencesOver P A).Localization

/-- The right fibrations (contravariant fibrant objects).
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.8.
See more: Stevenson, Covariant model structures and simplicial localization, arXiv:1512.04815, §2.2
(covariant form; contravariant is dual), R(B) before Theorem 2.7; Nguyen, Covariant & Contravariant
Homotopy Theories, arXiv:1908.06879, Definition 2.38.
Catalogue: ht-con-rfib-a-and-the-derived-adjunctions-p-rp-and-p-lp-rp-for-prop. -/
abbrev rightFibrations : MorphismProperty SSet.{u} := fun _ _ p ↦ IsRightFibration p

/-- `RFib(A)`: the homotopy category of the contravariant model structure on `sSet/A`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.8.
See more: Stevenson, Covariant model structures and simplicial localization, arXiv:1512.04815, §2.2
(covariant form; contravariant is dual), R(B) before Theorem 2.7; Nguyen, Covariant & Contravariant
Homotopy Theories, arXiv:1908.06879, Definition 2.38.
Catalogue: ht-con-rfib-a-and-the-derived-adjunctions-p-rp-and-p-lp-rp-for-prop. -/
abbrev RFib (A : SSet.{u}) : Type (u + 1) := HoOver rightFibrations A

/-- The left fibrations (covariant fibrant objects).
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.19.
See more: Lurie, Higher Topos Theory (arXiv numbering), arXiv:math/0608040, Definition 2.1.4.5; Remark
2.1.4.12; Stevenson, Covariant model structures and simplicial localization, arXiv:1512.04815,
Theorem 2.1; Nguyen, Covariant & Contravariant Homotopy Theories, arXiv:1908.06879, Theorem 4.5.
Catalogue: ht-con-lfib-a-its-equivalence-with-rfib-a-op-and-the-derived-adjunc. -/
abbrev leftFibrationClass : MorphismProperty SSet.{u} := fun _ _ p ↦ IsLeftFibration p

/-- `LFib(A)`: the homotopy category of the covariant model structure on `sSet/A`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.19.
See more: Lurie, Higher Topos Theory (arXiv numbering), arXiv:math/0608040, Definition 2.1.4.5; Remark
2.1.4.12; Stevenson, Covariant model structures and simplicial localization, arXiv:1512.04815,
Theorem 2.1; Nguyen, Covariant & Contravariant Homotopy Theories, arXiv:1908.06879, Theorem 4.5.
Catalogue: ht-con-lfib-a-its-equivalence-with-rfib-a-op-and-the-derived-adjunc. -/
abbrev HoLFib (A : SSet.{u}) : Type (u + 1) := HoOver leftFibrationClass A

namespace OverPushforward

variable {A B : SSet.{u}} (p : A ⟶ B) (X : Over A)

/-- The maps `K → p_* X`: pairs of `b : K → B` and a map `K ×_B A → X` over `A`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853; Cavallo and Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
abbrev Sect (K : SSet.{u}) : Type u :=
  Σ b : K ⟶ B, (Over.pullback p).obj (Over.mk b) ⟶ X

variable {p X}

/-- Restriction of a section along `c : K' → K`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853; Cavallo and Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
noncomputable def Sect.pre {K K' : SSet.{u}} (c : K' ⟶ K) (x : Sect p X K) : Sect p X K' :=
  ⟨c ≫ x.1,
    (Over.pullback p).map (Over.homMk c rfl : Over.mk (c ≫ x.1) ⟶ Over.mk x.1) ≫ x.2⟩

/-- Evaluation of a section `x` of `p_* X` over `K` at a point `(c, a)` of `K ×_B A`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853; Cavallo and Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
noncomputable def eval {K L : SSet.{u}} (x : Sect p X K) (c : L ⟶ K) (a : L ⟶ A)
    (h : c ≫ x.1 = a ≫ p) : L ⟶ X.left :=
  pullback.lift c a h ≫ x.2.left

/-- The section of `p_* X` over `y : K → Y` given by `f : p^* Y → X`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853; Cavallo and Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
noncomputable def mkSect {Y : Over B} (f : (Over.pullback p).obj Y ⟶ X) {K : SSet.{u}}
    (y : K ⟶ Y.left) : Sect p X K :=
  ⟨y ≫ Y.hom, (Over.pullback p).map (Over.homMk y rfl : Over.mk (y ≫ Y.hom) ⟶ Y) ≫ f⟩

/-- Definition obligation of `OverPushforward.left`, `OverPushforward.toLeft`,
`OverPushforward.homEquiv` and `SSet.pushforward`: sections are equal when their maps to
`B` agree and the maps over `A` agree after transport.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
private lemma Sect.ext {K : SSet.{u}} {x y : Sect p X K} (h : x.1 = y.1)
    (h' : x.2 = (Over.pullback p).map (eqToHom (by rw [h])) ≫ y.2) : x = y := by
  obtain ⟨b, s⟩ := x
  obtain ⟨b', s'⟩ := y
  dsimp at h
  subst h
  dsimp only at h'
  rw [h', eqToHom_refl]
  exact Sigma.ext rfl (heq_of_eq (by rw [CategoryTheory.Functor.map_id, Category.id_comp]))

/-- Definition obligation of `OverPushforward.left` (`map_id`): restriction along the
identity.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853; Cavallo and Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
private lemma Sect.pre_id {K : SSet.{u}} (x : Sect p X K) : x.pre (𝟙 K) = x :=
  Sect.ext (Category.id_comp _) (by
    dsimp [pre]
    congr 1)

/-- Definition obligation of `OverPushforward.left` (`map_comp`): restriction along a
composite.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853; Cavallo and Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
private lemma Sect.pre_comp {K K' K'' : SSet.{u}} (c : K' ⟶ K) (d : K'' ⟶ K') (x : Sect p X K) :
    x.pre (d ≫ c) = (x.pre c).pre d :=
  Sect.ext (Category.assoc _ _ _) (by
    dsimp [pre]
    rw [← CategoryTheory.Functor.map_comp_assoc, ← CategoryTheory.Functor.map_comp_assoc]
    congr 2)

/-- Definition obligation of `OverPushforward.counitLeft` and `OverPushforward.homEquiv`: every map
`Δ[m] → Δ[n]` is `stdSimplex.map` of a map of `SimplexCategory`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
private lemma stdSimplex_map_objEquiv {m n : SimplexCategory}
    (c : stdSimplex.obj m ⟶ stdSimplex.obj n) :
    SSet.stdSimplex.map (stdSimplex.objEquiv (yonedaEquiv c)) = c := by
  apply yonedaEquiv.injective
  rw [yonedaEquiv_map, Equiv.symm_apply_apply]

/-- Definition obligation of `OverPushforward.counit`, `OverPushforward.toHom` and
`OverPushforward.homEquiv`: maps of simplicial sets agreeing on every simplex
`Δ[n] → S` are equal.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
private lemma hom_ext' {S T : SSet.{u}} {φ ψ : S ⟶ T}
    (h : ∀ (n : SimplexCategory) (w : stdSimplex.obj n ⟶ S), w ≫ φ = w ≫ ψ) :
    φ = ψ := by
  ext n z
  have := congrArg yonedaEquiv (h n.unop (yonedaEquiv.symm z))
  rwa [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply] at this

/-- Definition obligation of `OverPushforward.counitLeft` and `OverPushforward.homEquiv`:
congruence for `eval`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
private lemma eval_congr {K L : SSet.{u}} {x x' : Sect p X K} {c c' : L ⟶ K} {a a' : L ⟶ A}
    (hx : x = x') (hc : c = c') (ha : a = a') (h : c ≫ x.1 = a ≫ p) :
    eval x c a h = eval x' c' a' (by subst hx hc ha; exact h) := by
  subst hx hc ha
  rfl

/-- Definition obligation of `OverPushforward.counitLeft` and `OverPushforward.homEquiv`:
evaluation of a restricted section.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853; Cavallo and Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
private lemma eval_pre {K K' L : SSet.{u}} (x : Sect p X K) (c : K' ⟶ K) (d : L ⟶ K') (a : L ⟶ A)
    (h : d ≫ (x.pre c).1 = a ≫ p) :
    eval (x.pre c) d a h = eval x (d ≫ c) a (by rw [Category.assoc]; exact h) := by
  dsimp [eval, Sect.pre]
  rw [← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> simp only [Category.assoc] <;>
    repeat (first | erw [pullback.lift_fst_assoc] | erw [pullback.lift_fst] |
      erw [pullback.lift_snd_assoc] | erw [pullback.lift_snd])
  all_goals exact congrArg (d ≫ ·) (Over.homMk_left _ _)

/-- Definition obligation of `OverPushforward.counitLeft`: precomposition with an
evaluation.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853; Cavallo and Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
private lemma comp_eval {K L L' : SSet.{u}} (x : Sect p X K) (c : L ⟶ K) (a : L ⟶ A)
    (h : c ≫ x.1 = a ≫ p) (d : L' ⟶ L) :
    d ≫ eval x c a h = eval x (d ≫ c) (d ≫ a) (by simp only [Category.assoc, h]) := by
  dsimp [eval]
  rw [← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> simp only [Category.assoc] <;>
    repeat (first | erw [pullback.lift_fst_assoc] | erw [pullback.lift_fst] |
      erw [pullback.lift_snd_assoc] | erw [pullback.lift_snd])

/-- Definition obligation of `OverPushforward.counit`: an evaluation lies over the given
point of `A`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853; Cavallo and Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
private lemma eval_hom {K L : SSet.{u}} (x : Sect p X K) (c : L ⟶ K) (a : L ⟶ A)
    (h : c ≫ x.1 = a ≫ p) : eval x c a h ≫ X.hom = a := by
  rw [eval, Category.assoc, Over.w x.2]
  exact pullback.lift_snd _ _ _

/-- Definition obligation of `OverPushforward.toLeft`: restriction of `mkSect f y`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853; Cavallo and Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
private lemma pre_mkSect {Y : Over B} (f : (Over.pullback p).obj Y ⟶ X) {K K' : SSet.{u}}
    (y : K ⟶ Y.left) (c : K' ⟶ K) : (mkSect f y).pre c = mkSect f (c ≫ y) :=
  Sect.ext (Category.assoc _ _ _).symm (by
    dsimp [Sect.pre, mkSect]
    rw [← CategoryTheory.Functor.map_comp_assoc, ← CategoryTheory.Functor.map_comp_assoc]
    congr 2)

/-- Definition obligation of `SSet.pushforward` (through `toHom_naturality`):
`mkSect` of a composite with `p^* k`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853; Cavallo and Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
private lemma mkSect_comp {Y Y' : Over B} (k : Y' ⟶ Y) (f : (Over.pullback p).obj Y ⟶ X)
    {K : SSet.{u}} (y : K ⟶ Y'.left) :
    mkSect ((Over.pullback p).map k ≫ f) y = mkSect f (y ≫ k.left) :=
  Sect.ext (by simp only [mkSect, Category.assoc, Over.w]) (by
    dsimp [mkSect]
    rw [← CategoryTheory.Functor.map_comp_assoc, ← CategoryTheory.Functor.map_comp_assoc]
    congr 2
    ext : 1
    simp only [Over.comp_left, Over.homMk_left]
    erw [Over.eqToHom_left, eqToHom_refl, Category.id_comp])

/-- Definition obligation of `OverPushforward.homEquiv`: evaluation of `mkSect f y`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853; Cavallo and Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
private lemma eval_mkSect {Y : Over B} (f : (Over.pullback p).obj Y ⟶ X) {K L : SSet.{u}}
    (y : K ⟶ Y.left) (c : L ⟶ K) (a : L ⟶ A) (h : c ≫ (mkSect f y).1 = a ≫ p) :
    eval (mkSect f y) c a h =
      pullback.lift (c ≫ y) a (by simpa only [Category.assoc, mkSect] using h) ≫ f.left := by
  dsimp [eval, mkSect]
  rw [← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> simp only [Category.assoc] <;>
    repeat (first | erw [pullback.lift_fst_assoc] | erw [pullback.lift_fst] |
      erw [pullback.lift_snd_assoc] | erw [pullback.lift_snd])
  all_goals exact congrArg (c ≫ ·) (Over.homMk_left _ _)

variable (p X)

/-- The total space of `p_* X`: its `n`-simplices are `Sect p X Δ[n]`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853; Cavallo and Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
noncomputable def left : SSet.{u} where
  obj n := Sect p X (stdSimplex.obj n.unop)
  map θ := ↾(Sect.pre (SSet.stdSimplex.map θ.unop))
  map_id n := ConcreteCategory.hom_ext _ _ fun x ↦ by
    exact (congrArg (Sect.pre · x) (SSet.stdSimplex.map_id _)).trans x.pre_id
  map_comp θ θ' := ConcreteCategory.hom_ext _ _ fun x ↦ by
    exact (congrArg (Sect.pre · x) (SSet.stdSimplex.map_comp _ _)).trans (x.pre_comp _ _)

/-- The structure map `p_* X → B`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853; Cavallo and Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
noncomputable def hom : left p X ⟶ B where
  app n := ↾(fun x ↦ yonedaEquiv x.1)
  naturality _ _ θ := by ext x; exact (yonedaEquiv_naturality θ.unop x.1).symm

/-- `p_* X` as an object over `B`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853; Cavallo and Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
noncomputable abbrev obj : Over B := Over.mk (hom p X)

variable {p X}

/-- The underlying map `Y → p_* X` of `toHom f`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853; Cavallo and Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
noncomputable def toLeft {Y : Over B} (f : (Over.pullback p).obj Y ⟶ X) :
    Y.left ⟶ left p X where
  app n := ↾(fun y ↦ mkSect f (yonedaEquiv.symm y))
  naturality _ _ θ := by
    ext y
    exact (congrArg (mkSect f) (yonedaEquiv_symm_naturality_left θ.unop y).symm).trans
      (pre_mkSect f _ _).symm

/-- Definition obligation of `OverPushforward.counitLeft` (its simplexwise map `counitMap`) and
`OverPushforward.homEquiv`: the map to `B` of the simplex `g` of `p_* X` is `g` followed by
the structure map.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853; Cavallo and Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
private lemma yonedaEquiv_fst {n : SimplexCategory} (g : stdSimplex.obj n ⟶ left p X) :
    (yonedaEquiv g).1 = g ≫ hom p X := by
  apply yonedaEquiv.injective
  rw [yonedaEquiv_comp]
  rfl

/-- Definition obligation of `OverPushforward.counitLeft` and `OverPushforward.homEquiv`:
restricting a simplex of `p_* X` along `c : Δ[m] → Δ[n]`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853; Cavallo and Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
private lemma yonedaEquiv_comp_symm {m n : SimplexCategory}
    (c : stdSimplex.obj m ⟶ stdSimplex.obj n)
    (x : (left p X).obj (Opposite.op n)) :
    yonedaEquiv (c ≫ yonedaEquiv.symm x) = Sect.pre c x := by
  conv_lhs => rw [← stdSimplex_map_objEquiv c, ← yonedaEquiv_naturality, Equiv.apply_symm_apply]
  exact congrArg (Sect.pre · x) (stdSimplex_map_objEquiv c)

/-- Definition obligation of `OverPushforward.toHom`, `OverPushforward.homEquiv` and
`SSet.pushforward`: `toLeft f` on a simplex `y` is `mkSect f y`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853; Cavallo and Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
private lemma yonedaEquiv_comp_toLeft {Y : Over B} (f : (Over.pullback p).obj Y ⟶ X)
    {n : SimplexCategory} (y : stdSimplex.obj n ⟶ Y.left) :
    yonedaEquiv (y ≫ toLeft f) = mkSect f y := by
  rw [yonedaEquiv_comp]
  show mkSect f (yonedaEquiv.symm (yonedaEquiv y)) = _
  rw [Equiv.symm_apply_apply]

/-- The counit on a simplex `w` of `p^* p_* X`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853; Cavallo and Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
noncomputable def counitMap {n : SimplexCategory}
    (w : stdSimplex.obj n ⟶ pullback (hom p X) p) : stdSimplex.obj n ⟶ X.left :=
  eval (yonedaEquiv (w ≫ pullback.fst _ _)) (𝟙 _) (w ≫ pullback.snd _ _)
    (by rw [yonedaEquiv_fst, Category.id_comp, Category.assoc, Category.assoc, pullback.condition])

/-- The map `Y → p_* X` over `B` adjoint to `f : p^* Y → X`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853; Cavallo and Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
noncomputable def toHom {Y : Over B} (f : (Over.pullback p).obj Y ⟶ X) : Y ⟶ obj p X :=
  Over.homMk (toLeft f) (hom_ext' fun n y ↦ by
    apply yonedaEquiv.injective
    rw [← Category.assoc, yonedaEquiv_comp, yonedaEquiv_comp_toLeft]
    rfl)

/-- Definition obligation of `OverPushforward.counitLeft` (`naturality`): naturality
of `counitMap`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853; Cavallo and Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
private lemma counitMap_comp {m n : SimplexCategory} (d : stdSimplex.obj m ⟶ stdSimplex.obj n)
    (w : stdSimplex.obj n ⟶ pullback (hom p X) p) :
    counitMap (d ≫ w) = d ≫ counitMap w := by
  have hx : yonedaEquiv ((d ≫ w) ≫ pullback.fst _ _) =
      (yonedaEquiv (w ≫ pullback.fst _ _)).pre d := by
    rw [Category.assoc, ← yonedaEquiv_comp_symm, Equiv.symm_apply_apply]
  exact (eval_congr hx rfl (Category.assoc _ _ _) _).trans ((eval_pre _ _ _ _ _).trans
    ((eval_congr rfl (by simp only [Category.id_comp, Category.comp_id]) rfl _).trans
      (comp_eval _ _ _ _ _).symm))

variable (p X)

/-- The underlying map of the counit `p^* p_* X → X`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853; Cavallo and Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
noncomputable def counitLeft : pullback (hom p X) p ⟶ X.left where
  app n := ↾(fun z ↦ yonedaEquiv (counitMap (yonedaEquiv.symm z)))
  naturality m n θ := by
    ext z
    exact (congrArg (fun w ↦ yonedaEquiv (counitMap w))
      (yonedaEquiv_symm_naturality_left θ.unop z).symm).trans
        ((congrArg yonedaEquiv (counitMap_comp _ _)).trans (yonedaEquiv_naturality θ.unop _).symm)

variable {p X}

/-- Definition obligation of `OverPushforward.counit` and `OverPushforward.homEquiv`:
the counit on a simplex.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853; Cavallo and Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
private lemma comp_counitLeft {n : SimplexCategory} (w : stdSimplex.obj n ⟶ pullback (hom p X) p) :
    w ≫ counitLeft p X = counitMap w := by
  apply yonedaEquiv.injective
  rw [yonedaEquiv_comp]
  show yonedaEquiv (counitMap (yonedaEquiv.symm (yonedaEquiv w))) = _
  rw [Equiv.symm_apply_apply]

/-- Definition obligation of `SSet.pushforward` (`Adjunction.rightAdjointOfEquiv`):
naturality of `toHom` in the object over `B`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853; Cavallo and Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
private lemma toHom_naturality {Y Y' : Over B} (k : Y' ⟶ Y) (f : (Over.pullback p).obj Y ⟶ X) :
    toHom ((Over.pullback p).map k ≫ f) = k ≫ toHom f := by
  ext : 1
  refine hom_ext' fun n y ↦ yonedaEquiv.injective ?_
  exact (yonedaEquiv_comp_toLeft _ _).trans ((mkSect_comp _ _ _).trans
    ((yonedaEquiv_comp_toLeft _ _).symm.trans (congrArg yonedaEquiv (Category.assoc _ _ _))))

variable (p X)

/-- The counit `p^* p_* X → X` over `A`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853; Cavallo and Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
noncomputable def counit : (Over.pullback p).obj (obj p X) ⟶ X :=
  Over.homMk (counitLeft p X) (hom_ext' fun n w ↦ by
    rw [← Category.assoc, comp_counitLeft, counitMap]
    exact eval_hom _ _ _ _)

variable {p X}

variable (p) in
/-- The bijection `(p^* Y → X) ≃ (Y → p_* X)`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853; Cavallo and Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
noncomputable def homEquiv (Y : Over B) (X : Over A) :
    ((Over.pullback p).obj Y ⟶ X) ≃ (Y ⟶ obj p X) where
  toFun := toHom
  invFun g := (Over.pullback p).map g ≫ counit p X
  left_inv f := by
    ext : 1
    refine hom_ext' fun n w ↦ ?_
    rw [Over.comp_left, ← Category.assoc]
    simp only [counit, Over.homMk_left]
    rw [comp_counitLeft, counitMap]
    have hx : yonedaEquiv ((w ≫ ((Over.pullback p).map (toHom f)).left) ≫
        pullback.fst _ _) = mkSect f (w ≫ pullback.fst _ _) := by
      rw [← yonedaEquiv_comp_toLeft]
      congr 1
      erw [Category.assoc, pullback.lift_fst, Category.assoc]
      rfl
    refine (eval_congr hx rfl rfl _).trans ((eval_mkSect _ _ _ _ _).trans ?_)
    refine congrArg (· ≫ f.left) (pullback.hom_ext ?_ ?_)
    · erw [pullback.lift_fst, Category.id_comp]
    · erw [pullback.lift_snd, Category.assoc, pullback.lift_snd]
  right_inv g := by
    ext : 1
    refine hom_ext' fun n y ↦ yonedaEquiv.injective ?_
    erw [yonedaEquiv_comp_toLeft]
    have hy : y ≫ g.left = yonedaEquiv.symm (yonedaEquiv (y ≫ g.left)) :=
      (Equiv.symm_apply_apply _ _).symm
    refine Sect.ext ((congrArg (y ≫ ·) (Over.w g).symm).trans
      ((Category.assoc _ _ _).symm.trans (yonedaEquiv_fst _).symm)) ?_
    ext : 1
    refine hom_ext' fun m w ↦ ?_
    simp only [mkSect, Over.comp_left, counit, Over.homMk_left]
    have e1 : w ≫ (((Over.pullback p).map (Over.homMk y rfl :
        Over.mk (y ≫ Y.hom) ⟶ Y)).left ≫ ((Over.pullback p).map g).left) ≫ counitLeft p X =
        counitMap (w ≫ ((Over.pullback p).map (Over.homMk y rfl :
          Over.mk (y ≫ Y.hom) ⟶ Y)).left ≫ ((Over.pullback p).map g).left) := by
      rw [← comp_counitLeft, Category.assoc]
    refine e1.trans (Eq.trans ?_ (Category.assoc _ _ _))
    have hx : yonedaEquiv ((w ≫ ((Over.pullback p).map (Over.homMk y rfl :
        Over.mk (y ≫ Y.hom) ⟶ Y)).left ≫ ((Over.pullback p).map g).left) ≫
          pullback.fst _ _) =
          (yonedaEquiv (y ≫ g.left)).pre (w ≫ pullback.fst _ _) := by
      rw [← yonedaEquiv_comp_symm, ← hy]
      congr 1
      exact congrArg (w ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ g.left) (pullback.lift_fst _ _ _)).trans (Category.assoc _ _ _)))))
    refine (eval_congr hx rfl rfl _).trans ((eval_pre _ _ _ _ _).trans ?_)
    refine ((eval_congr rfl (Category.id_comp _) rfl _).trans ?_)
    refine congrArg (· ≫ _) (pullback.hom_ext ?_ ?_)
    · erw [pullback.lift_fst, Category.assoc, pullback.lift_fst, Over.eqToHom_left, eqToHom_refl,
        Category.comp_id]
      rfl
    · erw [pullback.lift_snd]
      exact (congrArg (w ≫ ·) ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (pullback.lift_snd _ _ _)).trans (pullback.lift_snd _ _ _)))).trans
          ((Category.assoc _ _ _).trans (congrArg (w ≫ ·) (pullback.lift_snd _ _ _))).symm

end OverPushforward

variable {A B : SSet.{u}}

/-- `p_* : sSet/A → sSet/B`, the dependent product along `p`: the `n`-simplices of `p_* X` over
`b : Δ[n] → B` are the maps `Δ[n] ×_B A → X` over `A` (`OverPushforward.left`).
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853; Cavallo and Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
noncomputable def pushforward (p : A ⟶ B) : Over A ⥤ Over B :=
  Adjunction.rightAdjointOfEquiv (G_obj := OverPushforward.obj p)
    (fun Y X ↦ OverPushforward.homEquiv p Y X)
    (fun _ _ _ k f ↦ OverPushforward.toHom_naturality k f)

/-- The adjunction `p^* ⊣ p_*`, from the bijection `(p^* Y → X) ≃ (Y → p_* X)`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853; Cavallo and Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
noncomputable def pullbackPushforwardAdj (p : A ⟶ B) : Over.pullback p ⊣ pushforward p :=
  Adjunction.adjunctionOfEquivRight _ _

/-- `p_*` as Mathlib's `ExponentiableMorphism p` for the pullback `Over.pullback p`
(`ChosenPullbacksAlong.ofHasPullbacksAlong p`): pushforward `pushforward p`, adjunction
`pullbackPushforwardAdj p`. A def, not an instance, so that no second global
`ChosenPullbacksAlong` instance path is introduced.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.5.
See more: Lurie, Kerodon, Notation 5.3.7.7 (Tag 02UH); Proposition 5.3.7.10 (Tag 02UL); Riehl and
Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853; Cavallo and Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-pullback-pushforward-adjoint-triple-on-slices-of-simplicial. -/
@[instance_reducible]
noncomputable def exponentiableMorphism (p : A ⟶ B) :
    letI := ChosenPullbacksAlong.ofHasPullbacksAlong p; ExponentiableMorphism p :=
  letI := ChosenPullbacksAlong.ofHasPullbacksAlong p
  ⟨pushforward p, pullbackPushforwardAdj p⟩

namespace HoOver

variable (P : MorphismProperty SSet.{u}) {A B : SSet.{u}} (p : A ⟶ B)

set_option hygiene false in
local notation "𝒲" => weakEquivalencesOver P

/-- `Lp_! : Ho(sSet/A) → Ho(sSet/B)`, the total left derived functor of `p_!`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.8.
See more: Goerss and Schemmerhorn, Model Categories and Simplicial Methods, arXiv:math/0609537,
Definition 2.16; Riehl, Homotopical categories: from model categories to (∞,1)-categories,
arXiv:1904.00886, Theorem 4.3.4; Shulman, Homotopy limits and colimits and enriched homotopy theory,
arXiv:math/0610194, Definition 2.4.
Catalogue: ht-con-rfib-a-and-the-derived-adjunctions-p-rp-and-p-lp-rp-for-prop. -/
noncomputable abbrev lowerShriek [(Over.map p ⋙ (𝒲 B).Q).HasLeftDerivedFunctor (𝒲 A)] :
    HoOver P A ⥤ HoOver P B :=
  (Over.map p ⋙ (𝒲 B).Q).totalLeftDerived (𝒲 A).Q (𝒲 A)

/-- `Rp^* : Ho(sSet/B) → Ho(sSet/A)`, the total right derived functor of `p^*`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.8.
See more: Goerss and Schemmerhorn, Model Categories and Simplicial Methods, arXiv:math/0609537,
Definition 2.16; Riehl, Homotopical categories: from model categories to (∞,1)-categories,
arXiv:1904.00886, Theorem 4.3.4; Shulman, Homotopy limits and colimits and enriched homotopy theory,
arXiv:math/0610194, Definition 2.4.
Catalogue: ht-con-rfib-a-and-the-derived-adjunctions-p-rp-and-p-lp-rp-for-prop. -/
noncomputable abbrev upperStar [(Over.pullback p ⋙ (𝒲 A).Q).HasRightDerivedFunctor (𝒲 B)] :
    HoOver P B ⥤ HoOver P A :=
  (Over.pullback p ⋙ (𝒲 A).Q).totalRightDerived (𝒲 B).Q (𝒲 B)

/-- The hypotheses under which `p_! ⊣ p^*` derives to `Lp_! ⊣ Rp^*`: both derived functors exist
and are absolute in the sense of `Adjunction.derived`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.8.
See more: Goerss and Schemmerhorn, Model Categories and Simplicial Methods, arXiv:math/0609537,
Definition 2.16; Riehl, Homotopical categories: from model categories to (∞,1)-categories,
arXiv:1904.00886, Theorem 4.3.4; Shulman, Homotopy limits and colimits and enriched homotopy theory,
arXiv:math/0610194, Definition 2.4.
Catalogue: ht-con-rfib-a-and-the-derived-adjunctions-p-rp-and-p-lp-rp-for-prop. -/
class HasDerivedPushPull : Prop where
  /-- The total left derived functor `Lp_!` exists. -/
  [hasLeft : (Over.map p ⋙ (𝒲 B).Q).HasLeftDerivedFunctor (𝒲 A)]
  /-- The total right derived functor `Rp^*` exists. -/
  [hasRight : (Over.pullback p ⋙ (𝒲 A).Q).HasRightDerivedFunctor (𝒲 B)]
  /-- `Lp_! ⋙ Rp^*` is a left derived functor of `p_! ⋙ Rp^*` (absoluteness of `Lp_!`). -/
  isLeftDerived : (lowerShriek P p ⋙ upperStar P p).IsLeftDerivedFunctor
    ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight
      ((Over.map p ⋙ (𝒲 B).Q).totalLeftDerivedCounit (𝒲 A).Q (𝒲 A)) (upperStar P p)) (𝒲 A)
  /-- `Rp^* ⋙ Lp_!` is a right derived functor of `p^* ⋙ Lp_!` (absoluteness of `Rp^*`). -/
  isRightDerived : (upperStar P p ⋙ lowerShriek P p).IsRightDerivedFunctor
    (Functor.whiskerRight ((Over.pullback p ⋙ (𝒲 A).Q).totalRightDerivedUnit (𝒲 B).Q (𝒲 B))
      (lowerShriek P p) ≫ (Functor.associator _ _ _).hom) (𝒲 B)

attribute [instance] HasDerivedPushPull.hasLeft HasDerivedPushPull.hasRight
  HasDerivedPushPull.isLeftDerived HasDerivedPushPull.isRightDerived

/-- The derived adjunction `Lp_! ⊣ Rp^*`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.8.
See more: Goerss and Schemmerhorn, Model Categories and Simplicial Methods, arXiv:math/0609537,
Definition 2.16; Riehl, Homotopical categories: from model categories to (∞,1)-categories,
arXiv:1904.00886, Theorem 4.3.4; Shulman, Homotopy limits and colimits and enriched homotopy theory,
arXiv:math/0610194, Definition 2.4.
Catalogue: ht-con-rfib-a-and-the-derived-adjunctions-p-rp-and-p-lp-rp-for-prop. -/
noncomputable def lowerShriekAdj [HasDerivedPushPull P p] : lowerShriek P p ⊣ upperStar P p :=
  (Over.mapPullbackAdj p).derived (𝒲 A) (𝒲 B)
    ((Over.map p ⋙ (𝒲 B).Q).totalLeftDerivedCounit (𝒲 A).Q (𝒲 A))
    ((Over.pullback p ⋙ (𝒲 A).Q).totalRightDerivedUnit (𝒲 B).Q (𝒲 B))

/-- `Lp^* : Ho(sSet/B) → Ho(sSet/A)`, the total left derived functor of `p^*`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.8.
See more: Goerss and Schemmerhorn, Model Categories and Simplicial Methods, arXiv:math/0609537,
Definition 2.16; Riehl, Homotopical categories: from model categories to (∞,1)-categories,
arXiv:1904.00886, Theorem 4.3.4; Shulman, Homotopy limits and colimits and enriched homotopy theory,
arXiv:math/0610194, Definition 2.4.
Catalogue: ht-con-rfib-a-and-the-derived-adjunctions-p-rp-and-p-lp-rp-for-prop. -/
noncomputable abbrev upperStarL [(Over.pullback p ⋙ (𝒲 A).Q).HasLeftDerivedFunctor (𝒲 B)] :
    HoOver P B ⥤ HoOver P A :=
  (Over.pullback p ⋙ (𝒲 A).Q).totalLeftDerived (𝒲 B).Q (𝒲 B)

/-- `Rp_* : Ho(sSet/A) → Ho(sSet/B)`, the total right derived functor of `p_*`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.8.
See more: Goerss and Schemmerhorn, Model Categories and Simplicial Methods, arXiv:math/0609537,
Definition 2.16; Riehl, Homotopical categories: from model categories to (∞,1)-categories,
arXiv:1904.00886, Theorem 4.3.4; Shulman, Homotopy limits and colimits and enriched homotopy theory,
arXiv:math/0610194, Definition 2.4.
Catalogue: ht-con-rfib-a-and-the-derived-adjunctions-p-rp-and-p-lp-rp-for-prop. -/
noncomputable abbrev lowerStar [(pushforward p ⋙ (𝒲 B).Q).HasRightDerivedFunctor (𝒲 A)] :
    HoOver P A ⥤ HoOver P B :=
  (pushforward p ⋙ (𝒲 B).Q).totalRightDerived (𝒲 A).Q (𝒲 A)

/-- The derived adjunction `Lp^* ⊣ Rp_*` of `p^* ⊣ p_*` (`pullbackPushforwardAdj p`), for `p`
proper (contravariant) or smooth (covariant).
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.8.
See more: Goerss and Schemmerhorn, Model Categories and Simplicial Methods, arXiv:math/0609537,
Definition 2.16; Riehl, Homotopical categories: from model categories to (∞,1)-categories,
arXiv:1904.00886, Theorem 4.3.4; Shulman, Homotopy limits and colimits and enriched homotopy theory,
arXiv:math/0610194, Definition 2.4.
Catalogue: ht-con-rfib-a-and-the-derived-adjunctions-p-rp-and-p-lp-rp-for-prop. -/
noncomputable def upperStarAdj [(Over.pullback p ⋙ (𝒲 A).Q).HasLeftDerivedFunctor (𝒲 B)]
    [(pushforward p ⋙ (𝒲 B).Q).HasRightDerivedFunctor (𝒲 A)]
    [(upperStarL P p ⋙ lowerStar P p).IsLeftDerivedFunctor ((Functor.associator _ _ _).inv ≫
      Functor.whiskerRight ((Over.pullback p ⋙ (𝒲 A).Q).totalLeftDerivedCounit (𝒲 B).Q (𝒲 B))
        (lowerStar P p)) (𝒲 B)]
    [(lowerStar P p ⋙ upperStarL P p).IsRightDerivedFunctor (Functor.whiskerRight
      ((pushforward p ⋙ (𝒲 B).Q).totalRightDerivedUnit (𝒲 A).Q (𝒲 A))
        (upperStarL P p) ≫ (Functor.associator _ _ _).hom) (𝒲 A)] :
    upperStarL P p ⊣ lowerStar P p :=
  (pullbackPushforwardAdj p).derived (𝒲 B) (𝒲 A)
    ((Over.pullback p ⋙ (𝒲 A).Q).totalLeftDerivedCounit (𝒲 B).Q (𝒲 B))
    ((pushforward p ⋙ (𝒲 B).Q).totalRightDerivedUnit (𝒲 A).Q (𝒲 A))

variable {P} {p} {A' B' X Y Z : SSet.{u}} {u : A' ⟶ A} {q : A' ⟶ B'} {v : B' ⟶ B}
  [HasDerivedPushPull P u] [HasDerivedPushPull P p]
  [HasDerivedPushPull P q] [HasDerivedPushPull P v]

/-- The counit `Q ⋙ Lf_! ⋙ Lg_! ⟶ f_! ⋙ g_! ⋙ Q` of a composite of two derived pushforwards.
Original citation: Cisinski, Higher Categories and Homotopical Algebra.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, §4.1.2, paragraph before Proposition
4.1.2.10.
Catalogue: ht-con-base-change-map-3. -/
noncomputable def compCounit (f : X ⟶ Y) (g : Y ⟶ Z) [HasDerivedPushPull P f]
    [HasDerivedPushPull P g] : (𝒲 X).Q ⋙ (lowerShriek P f ⋙ lowerShriek P g) ⟶
      Over.map f ⋙ Over.map g ⋙ (𝒲 Z).Q :=
  (Functor.associator _ _ _).inv ≫ Functor.whiskerRight
    ((Over.map f ⋙ (𝒲 Y).Q).totalLeftDerivedCounit (𝒲 X).Q (𝒲 X)) (lowerShriek P g) ≫
      (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft (Over.map f)
          ((Over.map g ⋙ (𝒲 Z).Q).totalLeftDerivedCounit (𝒲 Y).Q (𝒲 Y))

/-- For `u ≫ p = q ≫ v`, the comparison `Lu_! ⋙ Lp_! ⟶ Lq_! ⋙ Lv_!` induced by `(up)_! = (vq)_!`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, §4.1.2, paragraph before Proposition
4.1.2.10.
Catalogue: ht-con-base-change-map-3. -/
noncomputable def pushforwardComparison (sq : u ≫ p = q ≫ v)
    [(lowerShriek P q ⋙ lowerShriek P v).IsLeftDerivedFunctor (compCounit q v) (𝒲 A')] :
    lowerShriek P u ⋙ lowerShriek P p ⟶ lowerShriek P q ⋙ lowerShriek P v :=
  (lowerShriek P q ⋙ lowerShriek P v).leftDerivedLift (compCounit q v) (𝒲 A') _
    (compCounit u p ≫ (Functor.associator _ _ _).inv ≫ Functor.whiskerRight
      ((Over.mapComp u p).symm ≪≫ Over.mapCongr _ _ sq ≪≫ Over.mapComp q v).hom (𝒲 B).Q ≫
        (Functor.associator _ _ _).hom)

/-- The base change map `Lq_! Ru^*(X) ⟶ Rv^* Lp_!(X)` of a square `u ≫ p = q ≫ v`: the mate of
`Lq_! ⋙ Lv_! ⟶ Lu_! ⋙ Lp_!` under `Lu_! ⊣ Ru^*` and `Lv_! ⊣ Rv^*`.
See more: Lurie, Higher Topos Theory (arXiv numbering), arXiv:math/0608040, §4.1.2, paragraph before
Proposition 4.1.2.10; Shulman, Comparing composites of left and right derived functors,
arXiv:0706.2868, Example 3.5; Shulman, Framed bicategories and monoidal fibrations, arXiv:0706.1286,
Definition 13.21.
Original citation: Cisinski, Higher Categories and Homotopical Algebra.
See more: Lurie, Higher Topos Theory (arXiv numbering), arXiv:math/0608040, §4.1.2, paragraph before
Proposition 4.1.2.10; Shulman, Comparing composites of left and right derived functors,
arXiv:0706.2868, Example 3.5; Shulman, Framed bicategories and monoidal fibrations, arXiv:0706.1286,
Definition 13.21.
Catalogue: ht-con-base-change-map-3. -/
noncomputable def baseChange (sq : u ≫ p = q ≫ v)
    [(lowerShriek P u ⋙ lowerShriek P p).IsLeftDerivedFunctor (compCounit u p) (𝒲 A')] :
    upperStar P u ⋙ lowerShriek P q ⟶ lowerShriek P p ⋙ upperStar P v :=
  mateEquiv (lowerShriekAdj P u) (lowerShriekAdj P v) (pushforwardComparison sq.symm)

/-- The base change map `Lu_! Rq^*(Y') ⟶ Rp^* Lv_!(Y')` of a square `u ≫ p = q ≫ v`: the mate of
`Lu_! ⋙ Lp_! ⟶ Lq_! ⋙ Lv_!` under `Lq_! ⊣ Rq^*` and `Lp_! ⊣ Rp^*`.
See more: Lurie, Higher Topos Theory (arXiv numbering), arXiv:math/0608040, §4.1.2, paragraph before
Proposition 4.1.2.10; Shulman, Comparing composites of left and right derived functors,
arXiv:0706.2868, Example 3.5; Shulman, Framed bicategories and monoidal fibrations, arXiv:0706.1286,
Definition 13.21.
Original citation: Cisinski, Higher Categories and Homotopical Algebra.
See more: Lurie, Higher Topos Theory (arXiv numbering), arXiv:math/0608040, §4.1.2, paragraph before
Proposition 4.1.2.10; Shulman, Comparing composites of left and right derived functors,
arXiv:0706.2868, Example 3.5; Shulman, Framed bicategories and monoidal fibrations, arXiv:0706.1286,
Definition 13.21.
Catalogue: ht-con-base-change-map-4. -/
noncomputable def baseChange' (sq : u ≫ p = q ≫ v)
    [(lowerShriek P q ⋙ lowerShriek P v).IsLeftDerivedFunctor (compCounit q v) (𝒲 A')] :
    upperStar P q ⋙ lowerShriek P u ⟶ lowerShriek P v ⋙ upperStar P p :=
  mateEquiv (lowerShriekAdj P q) (lowerShriekAdj P p) (pushforwardComparison sq)

end HoOver

/-- `RFib(Aᵒᵖ) → LFib(A)`, the total left derived functor of `X ↦ Xᵒᵖ`; the equivalence itself
is `RFib.opEquivLFib`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.19.
See more: Lurie, Higher Topos Theory (arXiv numbering), arXiv:math/0608040, Definition 2.1.4.5; Remark
2.1.4.12; Stevenson, Covariant model structures and simplicial localization, arXiv:1512.04815,
Theorem 2.1; Nguyen, Covariant & Contravariant Homotopy Theories, arXiv:1908.06879, Theorem 4.5.
Catalogue: ht-con-lfib-a-its-equivalence-with-rfib-a-op-and-the-derived-adjunc. -/
noncomputable abbrev RFib.opToLFib (A : SSet.{u})
    [(Over.post opFunctor ⋙ Over.map (opFunctorCompOpFunctorIso.hom.app A) ⋙
      (weakEquivalencesOver leftFibrationClass A).Q).HasLeftDerivedFunctor
        (weakEquivalencesOver rightFibrations A.op)] : RFib A.op ⥤ HoLFib A :=
  (Over.post opFunctor ⋙ Over.map (opFunctorCompOpFunctorIso.hom.app A) ⋙
    (weakEquivalencesOver leftFibrationClass A).Q).totalLeftDerived
      (weakEquivalencesOver rightFibrations A.op).Q (weakEquivalencesOver rightFibrations A.op)

/-- The isomorphism of categories `sSet/Aᵒᵖ ≌ sSet/A`, `(X → Aᵒᵖ) ↦ (Xᵒᵖ → Aᵒᵖᵒᵖ ≅ A)`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.19.
See more: Lurie, Higher Topos Theory (arXiv numbering), arXiv:math/0608040, Definition 2.1.4.5; Remark
2.1.4.12; Stevenson, Covariant model structures and simplicial localization, arXiv:1512.04815,
Theorem 2.1; Nguyen, Covariant & Contravariant Homotopy Theories, arXiv:1908.06879, Theorem 4.5.
Catalogue: ht-con-lfib-a-its-equivalence-with-rfib-a-op-and-the-derived-adjunc. -/
noncomputable def overOpEquiv (A : SSet.{u}) : Over A.op ≌ Over A :=
  (Over.postEquiv A.op opEquivalence).trans (Over.mapIso (opFunctorCompOpFunctorIso.app A))

/-- The canonical equivalence `RFib(Aᵒᵖ) ≌ LFib(A)`, induced on localizations by `X ↦ Xᵒᵖ`
(`overOpEquiv A`), under the hypothesis `h` that `X ↦ Xᵒᵖ` carries the contravariant
equivalences over `Aᵒᵖ` onto the covariant equivalences over `A` (the usual Quillen
equivalence, a result).
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.19.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, Definition 2.1.4.5; Remark 2.1.4.12.
Catalogue: ht-con-lfib-a-its-equivalence-with-rfib-a-op-and-the-derived-adjunc. -/
noncomputable def RFib.opEquivLFib (A : SSet.{u})
    (h : (weakEquivalencesOver rightFibrations A.op).map (overOpEquiv A).functor =
      weakEquivalencesOver leftFibrationClass A) : RFib A.op ≌ HoLFib A :=
  letI Φ : LocalizerMorphism (weakEquivalencesOver rightFibrations A.op)
      (weakEquivalencesOver leftFibrationClass A) :=
    ⟨(overOpEquiv A).functor, fun _ _ _ hf ↦ h ▸ MorphismProperty.map_mem_map _ _ _ hf⟩
  haveI : Φ.IsLocalizedEquivalence :=
    LocalizerMorphism.IsLocalizedEquivalence.of_equivalence Φ h.ge
  haveI := Φ.catCommSq (weakEquivalencesOver rightFibrations A.op).Q
    (weakEquivalencesOver leftFibrationClass A).Q
  haveI := Φ.isEquivalence (weakEquivalencesOver rightFibrations A.op).Q
    (weakEquivalencesOver leftFibrationClass A).Q
    (Φ.localizedFunctor (weakEquivalencesOver rightFibrations A.op).Q
      (weakEquivalencesOver leftFibrationClass A).Q)
  (Φ.localizedFunctor (weakEquivalencesOver rightFibrations A.op).Q
    (weakEquivalencesOver leftFibrationClass A).Q).asEquivalence

/-- The integral `∫_X F = Lp_!(F) ∈ LFib(Δ⁰) = ho(sSet)`, `p : X → Δ⁰` the structural map.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 4.4.21.
See more: Riehl, Homotopical categories, arXiv:1904.00886, Remark 5.2.4; Dugger, A primer on homotopy
colimits, 9.1; Lurie, Kerodon.
Catalogue: ht-con-the-integral-a-f-and-the-identification-ho-sset-lfib-rfib. -/
noncomputable def HoLFib.integral (X : SSet.{u})
    [(Over.map (stdSimplex.isTerminalObj₀.from X) ⋙
      (weakEquivalencesOver leftFibrationClass Δ[0]).Q).HasLeftDerivedFunctor
        (weakEquivalencesOver leftFibrationClass X)] (F : HoLFib X) : HoLFib Δ[0] :=
  (HoOver.lowerShriek leftFibrationClass (stdSimplex.isTerminalObj₀.from X)).obj F

/-- A right fibration `X → A` is *locally constant* if for every edge `u : a → b` of `A` the
restriction `u^* : Rb^*(X) → Ra^*(X)` is a weak equivalence.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 4.6.8.
See more: Lurie, Kerodon, Theorem 5.2.2.19 (3) (Tag 01A2).
Catalogue: ht-def-locally-constant-object-of-rfib-a. -/
def RightFibrantOver.IsLocallyConstant {A : SSet.{u}} (X : RightFibrantOver A) : Prop :=
  ∀ (u : Δ[1] ⟶ A) (s : RestrictionSection X u), IsWeakEquivalence s.map

end SSet
