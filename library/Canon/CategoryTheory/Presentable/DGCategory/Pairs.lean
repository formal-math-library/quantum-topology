import Canon.AlgebraicTopology.Quasicategory.Presentable.Basic
import Canon.CategoryTheory.Monoidal.Module.Presentable
import Canon.CategoryTheory.Monoidal.Fusion.BrauerPicard.Bimodule
import Canon.CategoryTheory.Presentable.DGCategory.TensorProduct
import Mathlib.CategoryTheory.Monoidal.Action.End
import Mathlib.CategoryTheory.Monoidal.Action.Opposites
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Bimodule morphisms, functors linear along a monoidal functor, and dualization

The notions of the source, read for ordinary categories. The source has DG categories and functors
that commute with colimits, and here neither a linear structure nor colimits are asked. The
docstrings say what is left out.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction Functor
  Functor.LaxLeftLinear Functor.LaxRightLinear Functor.OplaxRightLinear Functor.LaxMonoidal

namespace CategoryTheory

attribute [local instance] endofunctorMonoidalCategory

set_option linter.checkUnivs false in
/-- An `(O₂, O₁)`-bimodule category `M`, for monoidal categories `O₁` and `O₂`.

This is less than a 1-morphism `O₁ → O₂` of `DGCat^{Mon,ext}`. In the source `M` is a DG category
with all colimits and both actions commute with colimits. Here `M` is an ordinary category, which
need be neither linear nor cocomplete, and the actions satisfy the laws of a bimodule and nothing
more. So a set of two points, with only the identity maps and with trivial actions, is such a
bimodule as well.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.2.2, unnumbered.
Catalogue: ht-def-the-infinity-2-category-dgcatmon-ext-of-bimodule-categories. -/
structure BimoduleHom (O₁ O₂ : Type u₁) [Category.{v₁} O₁] [MonoidalCategory O₁]
    [Category.{v₁} O₂] [MonoidalCategory O₂] where
  /-- The bimodule category. -/
  M : Type u₃
  [cat : Category.{v₃} M]
  [left : MonoidalLeftAction O₂ M]
  [right : MonoidalRightAction O₁ M]
  [bimodule : BimoduleAction O₂ O₁ M]

attribute [instance] BimoduleHom.cat BimoduleHom.left BimoduleHom.right BimoduleHom.bimodule

/-- A 2-morphism `s ⟶ t` of `DGCat^{Mon,ext}`: a map of bimodules `t.M ⥤ s.M` (reversed), i.e. a
library `(O₂, O₁)`-bimodule functor `M^t → M^s` (`MonoidalCategory.BimoduleFunctor`).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.2.2, unnumbered.
Catalogue: ht-def-the-infinity-2-category-dgcatmon-ext-of-bimodule-categories. -/
abbrev BimoduleHom.TwoCell {O₁ O₂ : Type u₁} [Category.{v₁} O₁] [MonoidalCategory O₁]
    [Category.{v₁} O₂] [MonoidalCategory O₂] (s t : BimoduleHom.{v₁, v₃, u₁, u₃} O₁ O₂) :=
  MonoidalCategory.BimoduleFunctor O₂ O₁ t.M s.M

/-- The identity 2-morphism of a bimodule `s`: `𝟭 : M ⥤ M` with identity lineators
(`BimoduleFunctor.id`).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.2.2, unnumbered.
Catalogue: ht-def-the-infinity-2-category-dgcatmon-ext-of-bimodule-categories. -/
abbrev BimoduleHom.TwoCell.id {O₁ O₂ : Type u₁} [Category.{v₁} O₁] [MonoidalCategory O₁]
    [Category.{v₁} O₂] [MonoidalCategory O₂] (s : BimoduleHom.{v₁, v₃, u₁, u₃} O₁ O₂) :
    s.TwoCell s :=
  MonoidalCategory.BimoduleFunctor.id O₂ O₁ s.M

/-- Vertical composition of 2-morphisms `s ⟶ t ⟶ u` of `DGCat^{Mon,ext}`: the composite map of
bimodules `M^u → M^t → M^s`, with the composite lineators (`BimoduleFunctor.comp σ τ`).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.2.2, unnumbered.
Catalogue: ht-def-the-infinity-2-category-dgcatmon-ext-of-bimodule-categories. -/
abbrev BimoduleHom.TwoCell.vcomp {O₁ O₂ : Type u₁} [Category.{v₁} O₁] [MonoidalCategory O₁]
    [Category.{v₁} O₂] [MonoidalCategory O₂] {s t u : BimoduleHom.{v₁, v₃, u₁, u₃} O₁ O₂}
    (τ : s.TwoCell t) (σ : t.TwoCell u) : s.TwoCell u :=
  MonoidalCategory.BimoduleFunctor.comp σ τ

variable {K A B X Y : Type*} [Category* K] [MonoidalCategory K] [Category* A] [MonoidalCategory A]
  [Category* B] [MonoidalCategory B] [Category* X] [Category* Y] [MonoidalLeftAction A X]
  [MonoidalLeftAction B Y]

/-- `R : X ⥤ Y` is linear along monoidal functors `P : K ⥤ A`, `Q : K ⥤ B` (a map of
`K`-modules, `K` acting through `P` and `Q`): `Q k ⊙ R x ≅ R (P k ⊙ x)`, coherently.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.3.1, unnumbered.
Catalogue: ht-def-dgcatmon-mod-cont-the-infinity-1-category-of-pairs-with-cova. -/
structure Functor.LinearAlong (R : X ⥤ Y) (P : K ⥤ A) [P.Monoidal] (Q : K ⥤ B) [Q.Monoidal] where
  /-- The lineator `Q k ⊙ R x ≅ R (P k ⊙ x)`. -/
  iso : Q ⋙ MonoidalLeftAction.curriedAction B Y ⋙ (whiskeringLeft X Y Y).obj R ≅
    P ⋙ MonoidalLeftAction.curriedAction A X ⋙ (whiskeringRight X X Y).obj R
  assoc (k k' : K) (x : X) : (αₗ (Q.obj k) (Q.obj k') (R.obj x)).inv ≫ μ Q k k' ⊵ₗ R.obj x ≫
      (iso.hom.app (k ⊗ k')).app x = Q.obj k ⊴ₗ (iso.hom.app k').app x ≫
      (iso.hom.app k).app (P.obj k' ⊙ₗ x) ≫ R.map ((αₗ (P.obj k) (P.obj k') x).inv ≫ μ P k k' ⊵ₗ x)
  unit (x : X) : (λₗ (R.obj x)).inv ≫ ε Q ⊵ₗ R.obj x ≫ (iso.hom.app (𝟙_ K)).app x =
    R.map ((λₗ x).inv ≫ ε P ⊵ₗ x)

section LinearAlong

variable {E Z : Type*} [Category* E] [MonoidalCategory E] [Category* Z] [MonoidalLeftAction E Z]

namespace Functor.LinearAlong

variable {P : K ⥤ A} [P.Monoidal] {Q : K ⥤ B} [Q.Monoidal] {R : X ⥤ Y}

/-- The lineator `Q k ⊙ R x ≅ R (P k ⊙ x)` at `(k, x)`, with its types unfolded.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.3.1, unnumbered.
Catalogue: ht-def-dgcatmon-mod-cont-the-infinity-1-category-of-pairs-with-cova. -/
def app (h : R.LinearAlong P Q) (k : K) (x : X) : Q.obj k ⊙ₗ R.obj x ≅ R.obj (P.obj k ⊙ₗ x) :=
  (h.iso.app k).app x

/-- A `LinearAlong` structure from its lineator components and the laws.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.3.1, unnumbered.
Catalogue: ht-def-dgcatmon-mod-cont-the-infinity-1-category-of-pairs-with-cova. -/
def ofComponents (app : ∀ k x, Q.obj k ⊙ₗ R.obj x ≅ R.obj (P.obj k ⊙ₗ x))
    (nat_left : ∀ {k k' : K} (f : k ⟶ k') (x : X),
      Q.map f ⊵ₗ R.obj x ≫ (app k' x).hom = (app k x).hom ≫ R.map (P.map f ⊵ₗ x))
    (nat_right : ∀ (k : K) {x x' : X} (g : x ⟶ x'),
      Q.obj k ⊴ₗ R.map g ≫ (app k x').hom = (app k x).hom ≫ R.map (P.obj k ⊴ₗ g))
    (assoc : ∀ k k' x, (αₗ (Q.obj k) (Q.obj k') (R.obj x)).inv ≫ μ Q k k' ⊵ₗ R.obj x ≫
      (app (k ⊗ k') x).hom = Q.obj k ⊴ₗ (app k' x).hom ≫ (app k (P.obj k' ⊙ₗ x)).hom ≫
        R.map ((αₗ (P.obj k) (P.obj k') x).inv ≫ μ P k k' ⊵ₗ x))
    (unit : ∀ x, (λₗ (R.obj x)).inv ≫ ε Q ⊵ₗ R.obj x ≫ (app (𝟙_ K) x).hom =
      R.map ((λₗ x).inv ≫ ε P ⊵ₗ x)) :
    R.LinearAlong P Q where
  iso := NatIso.ofComponents (fun k => NatIso.ofComponents (app k) (nat_right k))
    (fun f => by ext x; exact nat_left f x)
  assoc := assoc
  unit := unit

/-- The components of `ofComponents`; serves `LinearAlong.ofComponents`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.3.1, unnumbered.
Catalogue: ht-def-dgcatmon-mod-cont-the-infinity-1-category-of-pairs-with-cova. -/
@[simp]
private lemma ofComponents_app (app : ∀ k x, Q.obj k ⊙ₗ R.obj x ≅ R.obj (P.obj k ⊙ₗ x)) nl nr a u
    (k : K) (x : X) : (ofComponents (R := R) app nl nr a u).app k x = app k x := rfl

variable (h : R.LinearAlong P Q)

/-- Naturality of the lineator in `k`; serves `LinearAlong.comp`, `compOp`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.3.1, unnumbered.
Catalogue: ht-def-dgcatmon-mod-cont-the-infinity-1-category-of-pairs-with-cova. -/
@[reassoc]
private lemma naturality_left {k k' : K} (f : k ⟶ k') (x : X) :
    Q.map f ⊵ₗ R.obj x ≫ (h.app k' x).hom = (h.app k x).hom ≫ R.map (P.map f ⊵ₗ x) :=
  congrArg (fun t => NatTrans.app t x) (h.iso.hom.naturality f)

/-- Naturality of the lineator in `x`; serves `LinearAlong.comp`, `compOp`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.3.1, unnumbered.
Catalogue: ht-def-dgcatmon-mod-cont-the-infinity-1-category-of-pairs-with-cova. -/
@[reassoc]
private lemma naturality_right (k : K) {x x' : X} (g : x ⟶ x') :
    Q.obj k ⊴ₗ R.map g ≫ (h.app k x').hom = (h.app k x).hom ≫ R.map (P.obj k ⊴ₗ g) :=
  (h.iso.hom.app k).naturality g

/-- The associativity law of the lineator, types unfolded; serves `comp`, `compOp`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.3.1, unnumbered.
Catalogue: ht-def-dgcatmon-mod-cont-the-infinity-1-category-of-pairs-with-cova. -/
@[reassoc]
private lemma app_assoc (k k' : K) (x : X) :
    (αₗ (Q.obj k) (Q.obj k') (R.obj x)).inv ≫ μ Q k k' ⊵ₗ R.obj x ≫ (h.app (k ⊗ k') x).hom =
      Q.obj k ⊴ₗ (h.app k' x).hom ≫ (h.app k (P.obj k' ⊙ₗ x)).hom ≫
        R.map ((αₗ (P.obj k) (P.obj k') x).inv ≫ μ P k k' ⊵ₗ x) :=
  h.assoc k k' x

/-- The unit law of the lineator, types unfolded; serves `comp`, `compOp`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.3.1, unnumbered.
Catalogue: ht-def-dgcatmon-mod-cont-the-infinity-1-category-of-pairs-with-cova. -/
@[reassoc]
private lemma app_unit (x : X) :
    (λₗ (R.obj x)).inv ≫ ε Q ⊵ₗ R.obj x ≫ (h.app (𝟙_ K) x).hom =
      R.map ((λₗ x).inv ≫ ε P ⊵ₗ x) :=
  h.unit x

omit [P.Monoidal] in
/-- The identity `𝟭 X`, linear along `(P, P)` with identity lineator.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.3.1, unnumbered.
Catalogue: ht-def-dgcatmon-mod-cont-the-infinity-1-category-of-pairs-with-cova. -/
def id (P : K ⥤ A) [P.Monoidal] : (𝟭 X).LinearAlong P P :=
  ofComponents (fun k x => Iso.refl (P.obj k ⊙ₗ x))
    (fun f x => by simp only [id_obj, Iso.refl_hom, Category.comp_id, id_map, Category.id_comp])
    (fun k x x' g => by
      simp only [id_obj, id_map, Iso.refl_hom, Category.comp_id, Category.id_comp])
    (fun k k' x => by
      simp only [id_obj, Iso.refl_hom, Category.comp_id, MonoidalLeftAction.actionHomRight_id,
        id_map, Category.id_comp])
    (fun x => by simp only [id_obj, Iso.refl_hom, Category.comp_id, id_map])

variable {S : B ⥤ E} [S.Monoidal] {R' : Y ⥤ Z}

/-- Composite of `R` linear along `(P, Q)` and `R'` linear along `(𝟭, S)`: `R ⋙ R'` is linear
along `(P, Q ⋙ S)`, lineator `S (Q k) ⊙ R' R x ≅ R' (Q k ⊙ R x) ≅ R' R (P k ⊙ x)`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.3.1, unnumbered.
Catalogue: ht-def-dgcatmon-mod-cont-the-infinity-1-category-of-pairs-with-cova. -/
def comp (h : R.LinearAlong P Q) (h' : R'.LinearAlong (𝟭 B) S) :
    (R ⋙ R').LinearAlong P (Q ⋙ S) :=
  ofComponents (fun k x => h'.app (Q.obj k) (R.obj x) ≪≫ R'.mapIso (h.app k x))
    (fun f x => by
      simp only [comp_obj, comp_map, Iso.trans_hom, mapIso_hom, Category.assoc]
      rw [h'.naturality_left_assoc, ← R'.map_comp, ← R'.map_comp, id_map, h.naturality_left])
    (fun k x x' g => by
      simp only [comp_obj, comp_map, Iso.trans_hom, mapIso_hom, Category.assoc]
      rw [h'.naturality_right_assoc, ← R'.map_comp, ← R'.map_comp]
      exact congrArg _ (congrArg R'.map (h.naturality_right k g)))
    (fun k k' x => by
      simp only [comp_obj, comp_map, Iso.trans_hom, mapIso_hom, Category.assoc, comp_μ,
        MonoidalLeftAction.comp_actionHomLeft, MonoidalLeftAction.actionHomRight_comp]
      rw [h'.naturality_left_assoc, h'.app_assoc_assoc, h'.naturality_right_assoc]
      simp only [id_obj, id_map, LaxMonoidal.id_μ, MonoidalLeftAction.id_actionHomLeft,
        Category.id_comp, ← R'.map_comp, Category.assoc, h.app_assoc])
    (fun x => by
      simp only [comp_obj, comp_map, Iso.trans_hom, mapIso_hom, Category.assoc, comp_ε,
        MonoidalLeftAction.comp_actionHomLeft]
      rw [h'.naturality_left_assoc, h'.app_unit_assoc]
      simp only [id_obj, id_map, LaxMonoidal.id_ε, MonoidalLeftAction.id_actionHomLeft,
        Category.id_comp, ← R'.map_comp, Category.assoc, h.app_unit])

/-- Composite of `R` linear along `(P, 𝟭)` and `R'` linear along `(Q, S)`: `R ⋙ R'` is linear
along `(Q ⋙ P, S)`, lineator `S k ⊙ R' R x ≅ R' (Q k ⊙ R x) ≅ R' R (P (Q k) ⊙ x)`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.3.3, unnumbered.
Catalogue: ht-def-dgcat-monop-mod-cont-the-infinity-1-category-of-pairs-with-c. -/
def compOp {P : B ⥤ A} [P.Monoidal] {Q : K ⥤ B} [Q.Monoidal] {S : K ⥤ E} [S.Monoidal]
    (h : R.LinearAlong P (𝟭 B)) (h' : R'.LinearAlong Q S) :
    (R ⋙ R').LinearAlong (Q ⋙ P) S :=
  ofComponents (fun k x => h'.app k (R.obj x) ≪≫ R'.mapIso (h.app (Q.obj k) x))
    (fun f x => by
      simp only [comp_obj, comp_map, Iso.trans_hom, mapIso_hom, Category.assoc]
      rw [h'.naturality_left_assoc, ← R'.map_comp, ← R'.map_comp, ← h.naturality_left, id_map])
    (fun k x x' g => by
      simp only [comp_obj, comp_map, Iso.trans_hom, mapIso_hom, Category.assoc]
      rw [h'.naturality_right_assoc, ← R'.map_comp, ← R'.map_comp]
      exact congrArg _ (congrArg R'.map (h.naturality_right (Q.obj k) g)))
    (fun k k' x => by
      simp only [comp_obj, comp_map, Iso.trans_hom, mapIso_hom, Category.assoc, comp_μ,
        MonoidalLeftAction.comp_actionHomLeft, MonoidalLeftAction.actionHomRight_comp]
      rw [h'.app_assoc_assoc, h'.naturality_right_assoc]
      have e₁ := h.naturality_left (μ Q k k') x
      have e₂ := h.app_assoc (Q.obj k) (Q.obj k') x
      simp only [id_map, id_obj, LaxMonoidal.id_μ, MonoidalLeftAction.id_actionHomLeft,
        Category.id_comp] at e₁ e₂
      simp only [← R'.map_comp, Category.assoc, e₁, reassoc_of% e₂, R.map_comp])
    (fun x => by
      simp only [comp_obj, comp_map, Iso.trans_hom, mapIso_hom, comp_ε,
        MonoidalLeftAction.comp_actionHomLeft]
      rw [h'.app_unit_assoc]
      have e₁ := h.naturality_left (ε Q) x
      have e₂ := h.app_unit x
      simp only [id_map, id_obj, LaxMonoidal.id_ε, MonoidalLeftAction.id_actionHomLeft,
        Category.id_comp] at e₁ e₂
      simp only [← R'.map_comp, Category.assoc, e₁, reassoc_of% e₂, R.map_comp])

end Functor.LinearAlong

end LinearAlong

variable {P : K ⥤ A} [P.Monoidal] {Q : K ⥤ B} [Q.Monoidal] {R : X ⥤ Y}

/-- `R` has a right adjoint `G` in `K-mod_{2-Cat}`: the mate
`P k ⊙ G y → G R (P k ⊙ G y) ≅ G (Q k ⊙ R G y) → G (Q k ⊙ y)` is invertible.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.2.1, unnumbered.
Catalogue: ht-def-adjointable-full-subcategories-of-dgcatmon-mod-cont-and-dgca. -/
def Functor.LinearAlong.HasLinearRightAdjoint (h : R.LinearAlong P Q) : Prop :=
  ∃ (G : Y ⥤ X) (adj : R ⊣ G), ∀ k y, IsIso (adj.unit.app (P.obj k ⊙ₗ G.obj y) ≫
    G.map ((h.iso.inv.app k).app (G.obj y)) ≫ G.map (Q.obj k ⊴ₗ adj.counit.app y))

/-- `R` has a left adjoint `L` in `K-mod_{2-Cat}`: the mate
`L (Q k ⊙ y) → L (Q k ⊙ R L y) ≅ L R (P k ⊙ L y) → P k ⊙ L y` is invertible.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §2.2.1, unnumbered.
Catalogue: ht-def-adjointable-full-subcategories-of-dgcatmon-mod-cont-and-dgca. -/
def Functor.LinearAlong.HasLinearLeftAdjoint (h : R.LinearAlong P Q) : Prop :=
  ∃ (L : Y ⥤ X) (adj : L ⊣ R), ∀ k y, IsIso (L.map (Q.obj k ⊴ₗ adj.unit.app y) ≫
    L.map ((h.iso.hom.app k).app (L.obj y)) ≫ adj.counit.app (P.obj k ⊙ₗ L.obj y))

/-- The dualizable objects (the library's `dualizableObjects`, objects with a right dual) are
closed under `⊗` (`(X ⊗ Y)ᘁ = Yᘁ ⊗ Xᘁ`) and contain `𝟙_`, so `O^dualizable` is a monoidal
subcategory.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §4.2.1, unnumbered.
Catalogue: ht-con-dualization-as-a-symmetric-monoidal-anti-involution-naturali. -/
instance MonoidalCategory.dualizableObjects_isMonoidal (C : Type u₁) [Category.{v₁} C]
    [MonoidalCategory C] : (dualizableObjects C).IsMonoidal where
  prop_unit := ⟨inferInstance⟩
  prop_tensor X Y hX hY := ⟨@hasRightDualTensor _ _ _ X Y hX.some hY.some⟩

/-- Dualization `(O^dualizable)ᵒᵖ → O^dualizable`, `o ↦ o^∨`, `φ ↦ φ^∨` (right adjoint mate), for
`O` symmetric monoidal (the dual of `o^∨` is `o`, by the symmetry).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §4.2.1, unnumbered.
Catalogue: ht-con-dualization-as-a-symmetric-monoidal-anti-involution-naturali. -/
noncomputable def MonoidalCategory.dualization (C : Type u₁) [Category.{v₁} C]
    [MonoidalCategory C] [SymmetricCategory C] :
    (dualizableObjects C).FullSubcategoryᵒᵖ ⥤ (dualizableObjects C).FullSubcategory :=
  letI (X : (dualizableObjects C).FullSubcategory) : HasRightDual X.obj := X.property.some
  { obj X := ⟨X.unop.objᘁ,
      ⟨{ rightDual := X.unop.obj, exact := BraidedCategory.exactPairing_swap _ _ }⟩⟩
    map f := ObjectProperty.homMk (rightAdjointMate f.unop.hom)
    map_id X := by ext; exact rightAdjointMate_id
    map_comp f g := by ext; exact comp_rightAdjointMate }

section DualizationMonoidal

open MonoidalOpposite Opposite

section

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- Maps into a right dual are determined by their evaluations; serves
`MonoidalCategory.dualizationMopCoreMonoidal`, `MonoidalCategory.dualizationInvolutionIso`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §4.2.1, unnumbered.
Catalogue: ht-con-dualization-as-a-symmetric-monoidal-anti-involution-naturali. -/
private lemma dualization_eval_ext {X Y A : C} [ExactPairing X Y] {f g : A ⟶ Y}
    (h : f ▷ X ≫ ε_ X Y = g ▷ X ≫ ε_ X Y) : f = g := by
  have key : ∀ f : A ⟶ Y, f = (ρ_ A).inv ≫ A ◁ η_ X Y ≫ (α_ A X Y).inv ≫
      (f ▷ X ≫ ε_ X Y) ▷ Y ≫ (λ_ Y).hom := by
    intro f
    calc f = f ⊗≫ (Y ◁ η_ X Y ⊗≫ ε_ X Y ▷ Y) ⊗≫ 𝟙 _ := by
          rw [ExactPairing.coevaluation_evaluation'']; monoidal
      _ = 𝟙 _ ⊗≫ (A ◁ η_ X Y ≫ f ▷ (X ⊗ Y)) ⊗≫ ε_ X Y ▷ Y ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; monoidal
      _ = _ := by monoidal
  rw [key f, key g, h]

/-- `rightDualIso` against evaluation; serves
`MonoidalCategory.dualizationMopCoreMonoidal`, `MonoidalCategory.dualizationInvolutionIso`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §4.2.1, unnumbered.
Catalogue: ht-con-dualization-as-a-symmetric-monoidal-anti-involution-naturali. -/
private lemma dualization_rightDualIso_eval {X Y₁ Y₂ : C} (p₁ : ExactPairing X Y₁)
    (p₂ : ExactPairing X Y₂) :
    (rightDualIso p₁ p₂).hom ▷ X ≫ @ExactPairing.evaluation _ _ _ X Y₂ p₂ =
      @ExactPairing.evaluation _ _ _ X Y₁ p₁ := by
  have := @rightAdjointMate_comp_evaluation C _ _ X X ⟨Y₂⟩ ⟨Y₁⟩ (𝟙 X)
  simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp] at this
  exact this

/-- `yᘁ ⊗ xᘁ → (x ⊗ y)ᘁ`, comparing the tensor pairing with the chosen dual; serves
`MonoidalCategory.dualizationMopCoreMonoidal`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §4.2.1, unnumbered.
Catalogue: ht-con-dualization-as-a-symmetric-monoidal-anti-involution-naturali. -/
private noncomputable abbrev dualTensorHom (x y : C) [HasRightDual x] [HasRightDual y]
    [HasRightDual (x ⊗ y)] :
    yᘁ ⊗ xᘁ ⟶ (x ⊗ y)ᘁ :=
  (rightDualIso ExactPairing.tensor HasRightDual.exact).hom

/-- `dualTensorHom` against evaluation is the tensor-pairing evaluation; serves
`MonoidalCategory.dualizationMopCoreMonoidal`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §4.2.1, unnumbered.
Catalogue: ht-con-dualization-as-a-symmetric-monoidal-anti-involution-naturali. -/
private lemma dualTensorHom_eval (x y : C) [HasRightDual x] [HasRightDual y]
    [HasRightDual (x ⊗ y)] :
    dualTensorHom x y ▷ (x ⊗ y) ≫ ε_ (x ⊗ y) (x ⊗ y)ᘁ =
      𝟙 _ ⊗≫ (yᘁ : C) ◁ (ε_ x xᘁ ▷ y) ⊗≫ ε_ y yᘁ :=
  dualization_rightDualIso_eval _ _

/-- Naturality of `dualTensorHom` in the first variable; serves
`MonoidalCategory.dualizationMopCoreMonoidal`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §4.2.1, unnumbered.
Catalogue: ht-con-dualization-as-a-symmetric-monoidal-anti-involution-naturali. -/
private lemma dualTensorHom_natural_left {x y z : C} [HasRightDual x] [HasRightDual y]
    [HasRightDual z]
    [HasRightDual (x ⊗ z)] [HasRightDual (y ⊗ z)] (g : y ⟶ x) :
    (zᘁ : C) ◁ gᘁ ≫ dualTensorHom y z = dualTensorHom x z ≫ (g ▷ z)ᘁ := by
  apply dualization_eval_ext (X := y ⊗ z)
  calc (zᘁ ◁ gᘁ ≫ dualTensorHom y z) ▷ (y ⊗ z) ≫ ε_ (y ⊗ z) (y ⊗ z)ᘁ
      = (zᘁ ◁ gᘁ) ▷ (y ⊗ z) ≫ (𝟙 _ ⊗≫ (zᘁ : C) ◁ (ε_ y yᘁ ▷ z) ⊗≫ ε_ z zᘁ) := by
        rw [comp_whiskerRight, Category.assoc, dualTensorHom_eval]
    _ = 𝟙 _ ⊗≫ (zᘁ : C) ◁ ((gᘁ ▷ y ≫ ε_ y yᘁ) ▷ z) ⊗≫ ε_ z zᘁ := by monoidal
    _ = 𝟙 _ ⊗≫ (zᘁ : C) ◁ ((xᘁ ◁ g ≫ ε_ x xᘁ) ▷ z) ⊗≫ ε_ z zᘁ := by
        rw [rightAdjointMate_comp_evaluation]
    _ = ((zᘁ : C) ⊗ xᘁ) ◁ (g ▷ z) ≫ (𝟙 _ ⊗≫ (zᘁ : C) ◁ (ε_ x xᘁ ▷ z) ⊗≫ ε_ z zᘁ) := by monoidal
    _ = (dualTensorHom x z ≫ (g ▷ z)ᘁ) ▷ (y ⊗ z) ≫ ε_ (y ⊗ z) (y ⊗ z)ᘁ := by
        rw [comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation,
          ← whisker_exchange_assoc, dualTensorHom_eval]

/-- Naturality of `dualTensorHom` in the second variable; serves
`MonoidalCategory.dualizationMopCoreMonoidal`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §4.2.1, unnumbered.
Catalogue: ht-con-dualization-as-a-symmetric-monoidal-anti-involution-naturali. -/
private lemma dualTensorHom_natural_right {x a b : C} [HasRightDual x] [HasRightDual a]
    [HasRightDual b]
    [HasRightDual (x ⊗ a)] [HasRightDual (x ⊗ b)] (g : b ⟶ a) :
    gᘁ ▷ xᘁ ≫ dualTensorHom x b = dualTensorHom x a ≫ (x ◁ g)ᘁ := by
  apply dualization_eval_ext (X := x ⊗ b)
  calc (gᘁ ▷ xᘁ ≫ dualTensorHom x b) ▷ (x ⊗ b) ≫ ε_ (x ⊗ b) (x ⊗ b)ᘁ
      = (gᘁ ▷ xᘁ) ▷ (x ⊗ b) ≫ (𝟙 _ ⊗≫ (bᘁ : C) ◁ (ε_ x xᘁ ▷ b) ⊗≫ ε_ b bᘁ) := by
        rw [comp_whiskerRight, Category.assoc, dualTensorHom_eval]
    _ = 𝟙 _ ⊗≫ (gᘁ ▷ (((xᘁ : C) ⊗ x) ⊗ b) ≫ (bᘁ : C) ◁ (ε_ x xᘁ ▷ b)) ⊗≫ ε_ b bᘁ := by monoidal
    _ = 𝟙 _ ⊗≫ ((aᘁ : C) ◁ (ε_ x xᘁ ▷ b) ≫ gᘁ ▷ (𝟙_ C ⊗ b)) ⊗≫ ε_ b bᘁ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (aᘁ : C) ◁ (ε_ x xᘁ ▷ b) ⊗≫ (gᘁ ▷ b ≫ ε_ b bᘁ) := by monoidal
    _ = 𝟙 _ ⊗≫ (aᘁ : C) ◁ (ε_ x xᘁ ▷ b) ⊗≫ (aᘁ ◁ g ≫ ε_ a aᘁ) := by
        rw [rightAdjointMate_comp_evaluation]
    _ = 𝟙 _ ⊗≫ (aᘁ : C) ◁ (ε_ x xᘁ ▷ b ≫ 𝟙_ C ◁ g) ⊗≫ ε_ a aᘁ := by monoidal
    _ = 𝟙 _ ⊗≫ (aᘁ : C) ◁ (((xᘁ : C) ⊗ x) ◁ g ≫ ε_ x xᘁ ▷ a) ⊗≫ ε_ a aᘁ := by
        rw [whisker_exchange]
    _ = ((aᘁ : C) ⊗ xᘁ) ◁ (x ◁ g) ≫ (𝟙 _ ⊗≫ (aᘁ : C) ◁ (ε_ x xᘁ ▷ a) ⊗≫ ε_ a aᘁ) := by monoidal
    _ = (dualTensorHom x a ≫ (x ◁ g)ᘁ) ▷ (x ⊗ b) ≫ ε_ (x ⊗ b) (x ⊗ b)ᘁ := by
        rw [comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation,
          ← whisker_exchange_assoc, dualTensorHom_eval]

/-- Associativity of `dualTensorHom`; serves `MonoidalCategory.dualizationMopCoreMonoidal`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §4.2.1, unnumbered.
Catalogue: ht-con-dualization-as-a-symmetric-monoidal-anti-involution-naturali. -/
private lemma dualTensorHom_assoc {x y z : C} [HasRightDual x] [HasRightDual y] [HasRightDual z]
    [HasRightDual (x ⊗ y)] [HasRightDual (y ⊗ z)] [HasRightDual ((x ⊗ y) ⊗ z)]
    [HasRightDual (x ⊗ (y ⊗ z))] :
    (zᘁ : C) ◁ dualTensorHom x y ≫ dualTensorHom (x ⊗ y) z ≫ ((α_ x y z).inv)ᘁ =
      (α_ zᘁ yᘁ xᘁ).inv ≫ dualTensorHom y z ▷ xᘁ ≫ dualTensorHom x (y ⊗ z) := by
  apply dualization_eval_ext (X := x ⊗ (y ⊗ z))
  calc (zᘁ ◁ dualTensorHom x y ≫ dualTensorHom (x ⊗ y) z ≫ ((α_ x y z).inv)ᘁ) ▷ (x ⊗ (y ⊗ z)) ≫
        ε_ (x ⊗ (y ⊗ z)) (x ⊗ (y ⊗ z))ᘁ
      = (zᘁ ◁ dualTensorHom x y) ▷ (x ⊗ (y ⊗ z)) ≫ ((zᘁ : C) ⊗ (x ⊗ y)ᘁ) ◁ (α_ x y z).inv ≫
          (𝟙 _ ⊗≫ (zᘁ : C) ◁ (ε_ (x ⊗ y) (x ⊗ y)ᘁ ▷ z) ⊗≫ ε_ z zᘁ) := by
        rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
          rightAdjointMate_comp_evaluation, ← whisker_exchange_assoc, dualTensorHom_eval]
    _ = 𝟙 _ ⊗≫ (zᘁ : C) ◁ ((dualTensorHom x y ▷ (x ⊗ y) ≫ ε_ (x ⊗ y) (x ⊗ y)ᘁ) ▷ z) ⊗≫ ε_ z zᘁ := by
        monoidal
    _ = 𝟙 _ ⊗≫ (zᘁ : C) ◁ ((𝟙 _ ⊗≫ (yᘁ : C) ◁ (ε_ x xᘁ ▷ y) ⊗≫ ε_ y yᘁ) ▷ z) ⊗≫ ε_ z zᘁ := by
        rw [dualTensorHom_eval]
    _ = 𝟙 _ ⊗≫ ((zᘁ : C) ⊗ yᘁ) ◁ ε_ x xᘁ ▷ (y ⊗ z) ⊗≫
          (𝟙 (((zᘁ : C) ⊗ yᘁ) ⊗ (y ⊗ z)) ⊗≫ (zᘁ : C) ◁ (ε_ y yᘁ ▷ z) ⊗≫ ε_ z zᘁ) := by
        monoidal
    _ = 𝟙 _ ⊗≫ ((zᘁ : C) ⊗ yᘁ) ◁ ε_ x xᘁ ▷ (y ⊗ z) ⊗≫
          (dualTensorHom y z ▷ (y ⊗ z) ≫ ε_ (y ⊗ z) (y ⊗ z)ᘁ) := by rw [dualTensorHom_eval]
    _ = 𝟙 _ ⊗≫ (((zᘁ : C) ⊗ yᘁ) ◁ ε_ x xᘁ ≫ dualTensorHom y z ▷ 𝟙_ C) ▷ (y ⊗ z) ⊗≫
          ε_ (y ⊗ z) (y ⊗ z)ᘁ := by monoidal
    _ = 𝟙 _ ⊗≫ (dualTensorHom y z ▷ ((xᘁ : C) ⊗ x) ≫ ((y ⊗ z)ᘁ : C) ◁ ε_ x xᘁ) ▷ (y ⊗ z) ⊗≫
          ε_ (y ⊗ z) (y ⊗ z)ᘁ := by rw [whisker_exchange]
    _ = ((α_ zᘁ yᘁ xᘁ).inv ≫ dualTensorHom y z ▷ xᘁ) ▷ (x ⊗ (y ⊗ z)) ≫
          (dualTensorHom x (y ⊗ z) ▷ (x ⊗ (y ⊗ z)) ≫ ε_ (x ⊗ (y ⊗ z)) (x ⊗ (y ⊗ z))ᘁ) := by
        rw [dualTensorHom_eval]; monoidal
    _ = _ := by simp only [comp_whiskerRight, Category.assoc]

/-- Left unitality of `dualTensorHom`; serves
`MonoidalCategory.dualizationMopCoreMonoidal`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §4.2.1, unnumbered.
Catalogue: ht-con-dualization-as-a-symmetric-monoidal-anti-involution-naturali. -/
private lemma dualTensorHom_left_unitality {x : C} [HasRightDual x] [HasRightDual (𝟙_ C)]
    [HasRightDual (𝟙_ C ⊗ x)] :
    (ρ_ xᘁ).hom = (xᘁ : C) ◁ (rightDualIso exactPairingUnit HasRightDual.exact).hom ≫
      dualTensorHom (𝟙_ C) x ≫ ((λ_ x).inv)ᘁ := by
  apply dualization_eval_ext (X := x)
  symm
  calc (xᘁ ◁ (rightDualIso exactPairingUnit HasRightDual.exact).hom ≫ dualTensorHom (𝟙_ C) x ≫
        ((λ_ x).inv)ᘁ) ▷ x ≫ ε_ x xᘁ
      = (xᘁ ◁ (rightDualIso exactPairingUnit HasRightDual.exact).hom) ▷ x ≫
          ((xᘁ : C) ⊗ (𝟙_ C)ᘁ) ◁ (λ_ x).inv ≫
          (𝟙 _ ⊗≫ (xᘁ : C) ◁ (ε_ (𝟙_ C) (𝟙_ C)ᘁ ▷ x) ⊗≫ ε_ x xᘁ) := by
        rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
          rightAdjointMate_comp_evaluation, ← whisker_exchange_assoc, dualTensorHom_eval]
    _ = 𝟙 _ ⊗≫ (xᘁ : C) ◁ (((rightDualIso exactPairingUnit HasRightDual.exact).hom ▷ 𝟙_ C ≫
          ε_ (𝟙_ C) (𝟙_ C)ᘁ) ▷ x) ⊗≫ ε_ x xᘁ := by monoidal
    _ = 𝟙 _ ⊗≫ (xᘁ : C) ◁ ((ρ_ (𝟙_ C)).hom ▷ x) ⊗≫ ε_ x xᘁ := by
        rw [dualization_rightDualIso_eval]; rfl
    _ = _ := by monoidal

/-- Right unitality of `dualTensorHom`; serves
`MonoidalCategory.dualizationMopCoreMonoidal`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §4.2.1, unnumbered.
Catalogue: ht-con-dualization-as-a-symmetric-monoidal-anti-involution-naturali. -/
private lemma dualTensorHom_right_unitality {x : C} [HasRightDual x] [HasRightDual (𝟙_ C)]
    [HasRightDual (x ⊗ 𝟙_ C)] :
    (λ_ xᘁ).hom = (rightDualIso exactPairingUnit HasRightDual.exact).hom ▷ xᘁ ≫
      dualTensorHom x (𝟙_ C) ≫ ((ρ_ x).inv)ᘁ := by
  apply dualization_eval_ext (X := x)
  symm
  calc ((rightDualIso exactPairingUnit HasRightDual.exact).hom ▷ xᘁ ≫ dualTensorHom x (𝟙_ C) ≫
        ((ρ_ x).inv)ᘁ) ▷ x ≫ ε_ x xᘁ
      = ((rightDualIso exactPairingUnit HasRightDual.exact).hom ▷ xᘁ) ▷ x ≫
          (((𝟙_ C)ᘁ : C) ⊗ xᘁ) ◁ (ρ_ x).inv ≫
          (𝟙 _ ⊗≫ ((𝟙_ C)ᘁ : C) ◁ (ε_ x xᘁ ▷ 𝟙_ C) ⊗≫ ε_ (𝟙_ C) (𝟙_ C)ᘁ) := by
        rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
          rightAdjointMate_comp_evaluation, ← whisker_exchange_assoc, dualTensorHom_eval]
    _ = 𝟙 _ ⊗≫ ((rightDualIso exactPairingUnit HasRightDual.exact).hom ▷ ((xᘁ : C) ⊗ x) ≫
          ((𝟙_ C)ᘁ : C) ◁ ε_ x xᘁ) ⊗≫ ε_ (𝟙_ C) (𝟙_ C)ᘁ := by monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ ε_ x xᘁ ≫
          (rightDualIso exactPairingUnit HasRightDual.exact).hom ▷ 𝟙_ C) ⊗≫
          ε_ (𝟙_ C) (𝟙_ C)ᘁ := by rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ ε_ x xᘁ ⊗≫ ((rightDualIso exactPairingUnit HasRightDual.exact).hom ▷ 𝟙_ C ≫
          ε_ (𝟙_ C) (𝟙_ C)ᘁ) := by monoidal
    _ = 𝟙 _ ⊗≫ ε_ x xᘁ ⊗≫ (ρ_ (𝟙_ C)).hom := by
        rw [dualization_rightDualIso_eval]; rfl
    _ = _ := by monoidal

end

/-- `(fᘁ)ᘁ` against the canonical `xᘁᘁ ≅ x` of a braided category; serves
`MonoidalCategory.dualizationInvolutionIso`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §4.2.1, unnumbered.
Catalogue: ht-con-dualization-as-a-symmetric-monoidal-anti-involution-naturali. -/
private lemma dualization_dual_dual_natural {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    [BraidedCategory C]
    {x y : C} [HasRightDual x] [HasRightDual y] [HasRightDual xᘁ] [HasRightDual yᘁ]
    (f : x ⟶ y) :
    (fᘁ)ᘁ ≫ (rightDualIso HasRightDual.exact (BraidedCategory.exactPairing_swap y yᘁ)).hom =
      (rightDualIso HasRightDual.exact (BraidedCategory.exactPairing_swap x xᘁ)).hom ≫ f := by
  apply @dualization_eval_ext _ _ _ _ _ _ (BraidedCategory.exactPairing_swap y yᘁ)
  rw [comp_whiskerRight, Category.assoc, dualization_rightDualIso_eval,
    rightAdjointMate_comp_evaluation]
  change _ = ((rightDualIso HasRightDual.exact (BraidedCategory.exactPairing_swap x xᘁ)).hom ≫ f) ▷
    yᘁ ≫ (β_ y yᘁ).hom ≫ ε_ y yᘁ
  rw [comp_whiskerRight, Category.assoc, BraidedCategory.braiding_naturality_left_assoc,
    ← rightAdjointMate_comp_evaluation f, ← BraidedCategory.braiding_naturality_right_assoc,
    ← whisker_exchange_assoc]
  congr 1
  exact (dualization_rightDualIso_eval _ (BraidedCategory.exactPairing_swap x xᘁ)).symm

section

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [SymmetricCategory C]

/-- A pairing `e` after the braiding `β_{b,a}`, moved past it by the symmetry; serves
`MonoidalCategory.dualization_braided`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §4.2.1, unnumbered.
Catalogue: ht-con-dualization-as-a-symmetric-monoidal-anti-involution-naturali. -/
private lemma dualization_braiding_pairing_left {A a b : C} (e : A ⊗ a ⟶ 𝟙_ C) :
    A ◁ (β_ b a).hom ≫ (α_ A a b).inv ≫ e ▷ b = (α_ A b a).inv ≫ (β_ A b).hom ▷ a ≫
      (α_ b A a).hom ≫ b ◁ e ≫ (ρ_ b).hom ≫ (λ_ b).inv := by
  rw [← cancel_mono (β_ (𝟙_ C) b).hom, Category.assoc, Category.assoc,
    BraidedCategory.braiding_naturality_left, BraidedCategory.braiding_tensor_left_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    SymmetricCategory.symmetry, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    braiding_tensorUnit_left, Iso.hom_inv_id, Category.comp_id]

/-- A pairing `f` after the braiding `β_{B,A}`, moved past it by naturality; serves
`MonoidalCategory.dualization_braided`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §4.2.1, unnumbered.
Catalogue: ht-con-dualization-as-a-symmetric-monoidal-anti-involution-naturali. -/
private lemma dualization_braiding_pairing_right {A B b : C} (f : B ⊗ b ⟶ 𝟙_ C) :
    (β_ B A).hom ▷ b ≫ (α_ A B b).hom ≫ A ◁ f = (α_ B A b).hom ≫ B ◁ (β_ A b).hom ≫
      (α_ B b A).inv ≫ f ▷ A ≫ (λ_ A).hom ≫ (ρ_ A).inv := by
  rw [← cancel_mono (β_ A (𝟙_ C)).hom, Category.assoc, Category.assoc,
    BraidedCategory.braiding_naturality_right, BraidedCategory.braiding_tensor_right_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
    SymmetricCategory.symmetry, id_whiskerRight, Category.id_comp, braiding_tensorUnit_right,
    Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id]

/-- The nested pairing of `(B ⊗ A) ⊗ (a ⊗ b)` after swapping `b, a` equals the nested
pairing of `(A ⊗ B) ⊗ (b ⊗ a)` after swapping `B, A`; serves
`MonoidalCategory.dualization_braided`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §4.2.1, unnumbered.
Catalogue: ht-con-dualization-as-a-symmetric-monoidal-anti-involution-naturali. -/
private lemma dualization_braiding_nested_pairing {A a B b : C} (e : A ⊗ a ⟶ 𝟙_ C)
    (f : B ⊗ b ⟶ 𝟙_ C) :
    (B ⊗ A) ◁ (β_ b a).hom ≫ (𝟙 _ ⊗≫ B ◁ (e ▷ b) ⊗≫ f) =
      (β_ B A).hom ▷ (b ⊗ a) ≫ (𝟙 _ ⊗≫ A ◁ (f ▷ a) ⊗≫ e) := by
  calc (B ⊗ A) ◁ (β_ b a).hom ≫ (𝟙 _ ⊗≫ B ◁ (e ▷ b) ⊗≫ f)
      = 𝟙 _ ⊗≫ B ◁ (A ◁ (β_ b a).hom ≫ (α_ A a b).inv ≫ e ▷ b) ⊗≫ f := by monoidal
    _ = 𝟙 _ ⊗≫ B ◁ ((β_ A b).hom ▷ a) ⊗≫ ((B ⊗ b) ◁ e ≫ f ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
        rw [dualization_braiding_pairing_left]; monoidal
    _ = 𝟙 _ ⊗≫ B ◁ ((β_ A b).hom ▷ a) ⊗≫ (f ▷ (A ⊗ a) ≫ 𝟙_ C ◁ e) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ ((β_ B A).hom ▷ b ≫ (α_ A B b).hom ≫ A ◁ f) ▷ a ⊗≫ e := by
        rw [dualization_braiding_pairing_right]; monoidal
    _ = _ := by monoidal

/-- `dualTensorHom` commutes with the braidings, `(yᘁ ⊗ xᘁ → (x ⊗ y)ᘁ → (y ⊗ x)ᘁ) =
(yᘁ ⊗ xᘁ → xᘁ ⊗ yᘁ → (y ⊗ x)ᘁ)`; serves `MonoidalCategory.dualization_braided`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §4.2.1, unnumbered.
Catalogue: ht-con-dualization-as-a-symmetric-monoidal-anti-involution-naturali. -/
private lemma dualTensorHom_braiding (x y : C) [HasRightDual x] [HasRightDual y]
    [HasRightDual (x ⊗ y)] [HasRightDual (y ⊗ x)] :
    dualTensorHom x y ≫ ((β_ y x).hom)ᘁ = (β_ yᘁ xᘁ).hom ≫ dualTensorHom y x := by
  apply dualization_eval_ext (X := y ⊗ x)
  rw [comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation,
    ← whisker_exchange_assoc, dualTensorHom_eval, comp_whiskerRight, Category.assoc,
    dualTensorHom_eval]
  exact dualization_braiding_nested_pairing _ _

end

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] [SymmetricCategory C]

/-- Dualization as a functor to `(O^dualizable)ᴹᵒᵖ` is monoidal without the braiding,
`μ : Yᘁ ⊗ Xᘁ ≅ (X ⊗ Y)ᘁ` (Mathlib's `rightDualTensorIso`, inverted), `ε : 𝟙_ ≅ 𝟙_ᘁ`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §4.2.1, unnumbered.
Catalogue: ht-con-dualization-as-a-symmetric-monoidal-anti-involution-naturali. -/
noncomputable def MonoidalCategory.dualizationMopCoreMonoidal :
    (dualization C ⋙ mopFunctor (dualizableObjects C).FullSubcategory).CoreMonoidal where
  εIso := (ObjectProperty.isoMk _ (rightDualIso exactPairingUnit
    (𝟙_ (dualizableObjects C).FullSubcategory).property.some.exact)).mop
  μIso X Y := (ObjectProperty.isoMk _ (rightDualIso
    (@ExactPairing.tensor _ _ _ _ _ _ _ X.unop.property.some.exact Y.unop.property.some.exact)
    (X.unop ⊗ Y.unop).property.some.exact)).mop
  μIso_hom_natural_left {X Y} f Z := by
    exact MonoidalOpposite.hom_ext (ObjectProperty.hom_ext _
    (@dualTensorHom_natural_left C _ _ X.unop.obj Y.unop.obj Z.unop.obj X.unop.property.some
      Y.unop.property.some Z.unop.property.some (X.unop ⊗ Z.unop).property.some
      (Y.unop ⊗ Z.unop).property.some f.unop.hom))
  μIso_hom_natural_right {X Y} Z f := by
    exact MonoidalOpposite.hom_ext (ObjectProperty.hom_ext _
    (@dualTensorHom_natural_right C _ _ Z.unop.obj X.unop.obj Y.unop.obj Z.unop.property.some
      X.unop.property.some Y.unop.property.some (Z.unop ⊗ X.unop).property.some
      (Z.unop ⊗ Y.unop).property.some f.unop.hom))
  associativity X Y Z := by
    exact MonoidalOpposite.hom_ext (ObjectProperty.hom_ext _
    (@dualTensorHom_assoc C _ _ X.unop.obj Y.unop.obj Z.unop.obj X.unop.property.some
      Y.unop.property.some Z.unop.property.some (X.unop ⊗ Y.unop).property.some
      (Y.unop ⊗ Z.unop).property.some ((X.unop ⊗ Y.unop) ⊗ Z.unop).property.some
      (X.unop ⊗ (Y.unop ⊗ Z.unop)).property.some))
  left_unitality X := by
    exact MonoidalOpposite.hom_ext (ObjectProperty.hom_ext _
    (@dualTensorHom_left_unitality C _ _ X.unop.obj X.unop.property.some
      (𝟙_ (dualizableObjects C).FullSubcategory).property.some
      (𝟙_ (dualizableObjects C).FullSubcategory ⊗ X.unop).property.some))
  right_unitality X := by
    exact MonoidalOpposite.hom_ext (ObjectProperty.hom_ext _
    (@dualTensorHom_right_unitality C _ _ X.unop.obj X.unop.property.some
      (𝟙_ (dualizableObjects C).FullSubcategory).property.some
      (X.unop ⊗ 𝟙_ (dualizableObjects C).FullSubcategory).property.some))

/-- `dualization ⋙ mopFunctor` is monoidal. Not an instance: Mathlib's composite
`Functor.Monoidal.instComp` of `dualization_monoidal` with the monoidal `mopFunctor` also applies
to this term and is not definitionally equal to it; it is bound explicitly where it is used.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §4.2.1, unnumbered.
Catalogue: ht-con-dualization-as-a-symmetric-monoidal-anti-involution-naturali. -/
@[instance_reducible]
noncomputable def MonoidalCategory.dualizationMop_monoidal :
    (dualization C ⋙ mopFunctor (dualizableObjects C).FullSubcategory).Monoidal :=
  (MonoidalCategory.dualizationMopCoreMonoidal C).toMonoidal

/-- Dualization `(O^dualizable)ᵒᵖ → O^dualizable` is a monoidal functor,
`(o₁ ⊗ o₂)^∨ ≅ o₂^∨ ⊗ o₁^∨ ≅ o₁^∨ ⊗ o₂^∨` (`rightDualTensorIso`, then the braiding through
Mathlib's monoidal `unmopFunctor`), `𝟙_^∨ ≅ 𝟙_`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §4.2.1, unnumbered.
Catalogue: ht-con-dualization-as-a-symmetric-monoidal-anti-involution-naturali. -/
noncomputable instance MonoidalCategory.dualization_monoidal : (dualization C).Monoidal :=
  letI := MonoidalCategory.dualizationMop_monoidal C
  inferInstanceAs ((dualization C ⋙ mopFunctor (dualizableObjects C).FullSubcategory) ⋙
    unmopFunctor _).Monoidal

/-- Dualization `(O^dualizable)ᵒᵖ → O^dualizable` is a symmetric monoidal functor: over
`dualization_monoidal`, `μ` commutes with the braidings of `(O^dualizable)ᵒᵖ` and
`O^dualizable`. The braided law holds on `dualization ⋙ mopFunctor` (the dual tensor map against
`(β_{y,x})^∨`, by the symmetry) and passes through Mathlib's braided `unmopFunctor`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §4.2.1, unnumbered.
Catalogue: ht-con-dualization-as-a-symmetric-monoidal-anti-involution-naturali. -/
noncomputable instance MonoidalCategory.dualization_braided : (dualization C).Braided :=
  letI : (dualization C ⋙ mopFunctor (dualizableObjects C).FullSubcategory).Braided :=
    { MonoidalCategory.dualizationMop_monoidal C with
      braided X Y := MonoidalOpposite.hom_ext (ObjectProperty.hom_ext _
        (@dualTensorHom_braiding C _ _ _ X.unop.obj Y.unop.obj X.unop.property.some
          Y.unop.property.some (X.unop ⊗ Y.unop).property.some
          (Y.unop ⊗ X.unop).property.some)) }
  inferInstanceAs ((dualization C ⋙ mopFunctor (dualizableObjects C).FullSubcategory) ⋙
    unmopFunctor _).Braided

/-- Dualization is an involution: `(o^∨)^∨ ≅ o` naturally, the dual of `o^∨` being `o` through
the braiding (`exactPairing_swap`).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §4.2.1, unnumbered.
Catalogue: ht-con-dualization-as-a-symmetric-monoidal-anti-involution-naturali. -/
noncomputable def MonoidalCategory.dualizationInvolutionIso :
    (dualization C).rightOp ⋙ dualization C ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun X => ObjectProperty.isoMk _ (@rightDualIso _ _ _ ((dualization C).obj (op X)).obj _ _
      ((dualization C).obj (op X)).property.some.exact
      (@BraidedCategory.exactPairing_swap _ _ _ _ X.obj ((dualization C).obj (op X)).obj
        X.property.some.exact)))
    (fun {X Y} f => by
      apply ObjectProperty.hom_ext
      exact @dualization_dual_dual_natural C _ _ _ X.obj Y.obj X.property.some Y.property.some
        ((dualization C).obj (op X)).property.some ((dualization C).obj (op Y)).property.some
        f.hom)

end DualizationMonoidal

section RevDualHom

open MonoidalOpposite

section

variable {A B : Type*} [Category* A] [MonoidalCategory A] [Category* B] [MonoidalCategory B]

/-- `F^{rev} : Aᴹᵒᵖ ⥤ Bᴹᵒᵖ`, `mop a ↦ mop (F a)` (a monoidal `F` on the reversed
multiplications).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §4.1.3, eq. (4.1).
Catalogue: ht-con-the-dualization-functor-o-c-to-o-rev-mult-c-dual. -/
@[simps]
def Functor.revMult (F : A ⥤ B) : Aᴹᵒᵖ ⥤ Bᴹᵒᵖ where
  obj X := mop (F.obj (unmop X))
  map f := (F.map f.unmop).mop
  map_id X := by simp only [unmop_id, Functor.map_id]; rfl
  map_comp f g := by simp only [unmop_comp, Functor.map_comp]; rfl

/-- The monoidal structure of `F^{rev}`, `μ = mop (μ_F b a)`, `ε = mop ε_F`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §4.1.3, eq. (4.1).
Catalogue: ht-con-the-dualization-functor-o-c-to-o-rev-mult-c-dual. -/
def Functor.revMultCoreMonoidal (F : A ⥤ B) [F.Monoidal] : F.revMult.CoreMonoidal where
  εIso := (Monoidal.εIso F).mop
  μIso X Y := (Monoidal.μIso F (unmop Y) (unmop X)).mop
  μIso_hom_natural_left f _ := MonoidalOpposite.hom_ext (μ_natural_right F _ f.unmop)
  μIso_hom_natural_right _ f := MonoidalOpposite.hom_ext (μ_natural_left F f.unmop _)
  associativity _ _ _ := MonoidalOpposite.hom_ext (associativity_inv F _ _ _)
  left_unitality _ := MonoidalOpposite.hom_ext (right_unitality F _)
  right_unitality _ := MonoidalOpposite.hom_ext (left_unitality F _)

/-- `F^{rev}` is monoidal.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §4.1.3, eq. (4.1).
Catalogue: ht-con-the-dualization-functor-o-c-to-o-rev-mult-c-dual. -/
instance Functor.revMult_monoidal (F : A ⥤ B) [F.Monoidal] : F.revMult.Monoidal :=
  (Functor.revMultCoreMonoidal F).toMonoidal

end

end RevDualHom

end CategoryTheory
