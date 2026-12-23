import Canon.CategoryTheory.Monoidal.Rigid.Tensor.DistinguishedObject.ExistsUnique
import Canon.CategoryTheory.Monoidal.Fusion.Distinguished
import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.InternalHom.Rigid

universe w v₁ u₁ v₃ u₃

namespace CategoryTheory

open MonoidalCategory MonoidalCategory.MonoidalLeftAction

open scoped RightMod

namespace Functor.LeftLinear

section Transport

variable {C : Type*} [Category C] [MonoidalCategory C] {D : Type*} [Category D]
  {D' : Type*} [Category D'] [MonoidalLeftAction C D] [MonoidalLeftAction C D']
  (F : D ⥤ D') [F.LeftLinear C] (d : D)

open Functor.LaxLeftLinear Functor.OplaxLeftLinear

/-- Transport along a strong module functor `F` of a map `g : c ⊙ d ⟶ c' ⊙ d`:
`c ⊙ F d ≅ F (c ⊙ d) ⟶ F (c' ⊙ d) ≅ c' ⊙ F d`, through the lineator `μ` and its inverse `δ`.
EGNO's `ρ_V` is the transport of `(V ⊠ 1) ∘ 1 = V = (1 ⊠ V) ∘ 1` along `Hom(1, -)`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Proposition 7.18.5, proof of (a),
pdf p. 190.

Catalogue: qt-def-spherical-structure-2. -/
def lineatorTransport (c c' : C) (g : c ⊙ₗ d ⟶ c' ⊙ₗ d) : c ⊙ₗ F.obj d ⟶ c' ⊙ₗ F.obj d :=
  μₗ F c d ≫ F.map g ≫ δₗ F c' d

/-- Transports compose: the transport of `g ≫ g'` is the composite of the transports.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Proposition 7.18.5, proof of (a),
pdf p. 190.

Catalogue: qt-def-spherical-structure-2. -/
theorem lineatorTransport_comp (c c' c'' : C) (g : c ⊙ₗ d ⟶ c' ⊙ₗ d)
    (g' : c' ⊙ₗ d ⟶ c'' ⊙ₗ d) :
    lineatorTransport F d c c' g ≫ lineatorTransport F d c' c'' g' =
      lineatorTransport F d c c'' (g ≫ g') := by
  simp [lineatorTransport]

/-- Acting by `f : c ⟶ c'` before a transport is the transport of `(f ⊙ d) ≫ g`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Proposition 7.18.5, proof of (a),
pdf p. 190.

Catalogue: qt-def-spherical-structure-2. -/
theorem actionHomLeft_comp_lineatorTransport {c c' : C} (f : c ⟶ c') (c'' : C)
    (g : c' ⊙ₗ d ⟶ c'' ⊙ₗ d) :
    f ⊵ₗ F.obj d ≫ lineatorTransport F d c' c'' g =
      lineatorTransport F d c c'' (f ⊵ₗ d ≫ g) := by
  simp [lineatorTransport]

/-- Acting by `f : c' ⟶ c''` after a transport is the transport of `g ≫ (f ⊙ d)`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Proposition 7.18.5, proof of (a),
pdf p. 190.

Catalogue: qt-def-spherical-structure-2. -/
theorem lineatorTransport_comp_actionHomLeft (c : C) {c' c'' : C} (g : c ⊙ₗ d ⟶ c' ⊙ₗ d)
    (f : c' ⟶ c'') :
    lineatorTransport F d c c' g ≫ f ⊵ₗ F.obj d =
      lineatorTransport F d c c'' (g ≫ f ⊵ₗ d) := by
  simp [lineatorTransport]

/-- Acting by `c` on a transport is, up to the associators, the transport of `c ⊙ g`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Proposition 7.18.5 (b), pdf p. 190.

Catalogue: qt-def-spherical-structure-2. -/
theorem actionHomRight_lineatorTransport (c a b : C) (g : a ⊙ₗ d ⟶ b ⊙ₗ d) :
    c ⊴ₗ lineatorTransport F d a b g =
      (αₗ c a (F.obj d)).inv ≫
        lineatorTransport F d (c ⊗ a) (c ⊗ b) ((αₗ c a d).hom ≫ c ⊴ₗ g ≫ (αₗ c b d).inv) ≫
        (αₗ c b (F.obj d)).hom := by
  simp only [lineatorTransport, Functor.map_comp, Category.assoc, δₗ_associativity,
    Iso.map_inv_hom_id_assoc]
  rw [← μₗ_associativity_inv_assoc]
  simp only [Iso.map_inv_hom_id_assoc]
  rw [← μₗ_naturality_right_assoc, μₗ_comp_δₗ_assoc]
  simp only [actionHomRight_comp]

end Transport

end Functor.LeftLinear

namespace EnvelopingCategory

variable {k : Type w} [Field k] {T : Type u₁} [Category.{v₁} T] [Preadditive T] [Linear k T]
  [MonoidalCategory T] [MonoidalPreadditive T] [MonoidalLinear k T]
  {P : Type u₃} [Category.{v₃} P] [Abelian P] [Linear k P] [MonoidalCategory P]
  [MonoidalPreadditive P] [MonoidalLinear k P] {E : EnvelopingCategory k T P}
  [MonoidalLeftAction P T]

section ActionUnit

variable (φ : E.tensor ⋙ (Functor.whiskeringRight T P (T ⥤ T)).obj (curriedAction P T) ≅
      curriedTensor T ⋙ Functor.whiskeringLeft T T T ⋙
        (Functor.whiskeringLeft T (T ⥤ T) (T ⥤ T)).obj (curriedTensor T).flip)

/-- EGNO's identification `(V ⊠ 1) ∘ 1 = V` in the bimodule action of `C ⊠ Cᵒᵖ` on `C`: the
component `(V ⊠ 1) ⊙ₗ 1 ≅ (V ⊗ 1) ⊗ 1` of the bimodule-action isomorphism `φ`, followed by the
right unitors. `φ` is supplied (the natural isomorphism of the action by tensoring on the two sides); the
iso depends on it.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Proposition 7.18.5, proof of (a)
(`Hom(1, V) = Hom(1, (V ⊠ 1) ◦ 1)`), pdf p. 190.

Catalogue: qt-def-spherical-structure-2. -/
def leftActionUnitIso (V : T) : (E.tensor.obj V).obj (𝟙_ T) ⊙ₗ 𝟙_ T ≅ V :=
  ((φ.app V).app (𝟙_ T)).app (𝟙_ T) ≪≫ ρ_ _ ≪≫ ρ_ V

/-- EGNO's identification `(1 ⊠ V) ∘ 1 = V` in the bimodule action of `C ⊠ Cᵒᵖ` on `C`: the
component `(1 ⊠ V) ⊙ₗ 1 ≅ (1 ⊗ 1) ⊗ V` of the bimodule-action isomorphism `φ`, followed by the
left unitors. `φ` is supplied; the iso depends on it.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Proposition 7.18.5, proof of (a)
(`Hom(1, V) = Hom(1, (1 ⊠ V) ◦ 1)`), pdf p. 190.

Catalogue: qt-def-spherical-structure-2. -/
def rightActionUnitIso (V : T) : (E.tensor.obj (𝟙_ T)).obj V ⊙ₗ 𝟙_ T ≅ V :=
  ((φ.app (𝟙_ T)).app V).app (𝟙_ T) ≪≫ whiskerRightIso (λ_ (𝟙_ T)) V ≪≫ λ_ V

/-- `(V ⊠ 1) ∘ 1 = V` is natural in `V`: for `f : V ⟶ W`, acting by `f ⊠ 1` on `1` and
identifying is identifying and then applying `f`. It is the naturality of `φ` in its first
variable.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Proposition 7.18.5 (b), "natural
isomorphism" of (7.55), pdf p. 190.

Catalogue: qt-def-spherical-structure-2. -/
theorem leftActionUnitIso_naturality {V W : T} (f : V ⟶ W) :
    (E.tensor.map f).app (𝟙_ T) ⊵ₗ 𝟙_ T ≫ (leftActionUnitIso φ W).hom =
      (leftActionUnitIso φ V).hom ≫ f := by
  have h := congr_arg (fun t => (t.app (𝟙_ T)).app (𝟙_ T)) (φ.hom.naturality f)
  dsimp at h
  change ((curriedAction P T).map ((E.tensor.map f).app (𝟙_ T))).app (𝟙_ T) ≫
      ((φ.hom.app W).app (𝟙_ T)).app (𝟙_ T) ≫ (ρ_ (W ⊗ 𝟙_ T)).hom ≫ (ρ_ W).hom =
    (((φ.hom.app V).app (𝟙_ T)).app (𝟙_ T) ≫ (ρ_ (V ⊗ 𝟙_ T)).hom ≫ (ρ_ V).hom) ≫ f
  rw [reassoc_of% h]
  simp

/-- `(1 ⊠ V) ∘ 1 = V` is natural in `V`: for `f : V ⟶ W`, acting by `1 ⊠ f` on `1` and
identifying is identifying and then applying `f`. It is the naturality of `φ` in its second
variable.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Proposition 7.18.5 (b), "natural
isomorphism" of (7.55), pdf p. 190.

Catalogue: qt-def-spherical-structure-2. -/
theorem rightActionUnitIso_naturality {V W : T} (f : V ⟶ W) :
    (E.tensor.obj (𝟙_ T)).map f ⊵ₗ 𝟙_ T ≫ (rightActionUnitIso φ W).hom =
      (rightActionUnitIso φ V).hom ≫ f := by
  have h := congr_arg (fun t => t.app (𝟙_ T)) ((φ.hom.app (𝟙_ T)).naturality f)
  dsimp at h
  change ((curriedAction P T).map ((E.tensor.obj (𝟙_ T)).map f)).app (𝟙_ T) ≫
      ((φ.hom.app (𝟙_ T)).app W).app (𝟙_ T) ≫ (λ_ (𝟙_ T)).hom ▷ W ≫ (λ_ W).hom =
    (((φ.hom.app (𝟙_ T)).app V).app (𝟙_ T) ≫ (λ_ (𝟙_ T)).hom ▷ V ≫ (λ_ V).hom) ≫ f
  rw [reassoc_of% h]
  simp only [Category.assoc]
  rw [whisker_exchange_assoc, leftUnitor_naturality]

/-- At `V = 1` the two identifications `(1 ⊠ 1) ∘ 1 = 1` agree: both are the component of `φ`
at `(1, 1, 1)` followed by a unitor `(1 ⊗ 1) ⊗ 1 ≅ 1`, and the two unitors agree by coherence.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Proposition 7.18.5 (b), "isomorphism
of tensor functors" (its unit clause), pdf p. 190.

Catalogue: qt-def-spherical-structure-2. -/
theorem leftActionUnitIso_unit :
    leftActionUnitIso φ (𝟙_ T) = rightActionUnitIso φ (𝟙_ T) := by
  ext
  change ((φ.hom.app (𝟙_ T)).app (𝟙_ T)).app (𝟙_ T) ≫
      (ρ_ (𝟙_ T ⊗ 𝟙_ T)).hom ≫ (ρ_ (𝟙_ T)).hom =
    ((φ.hom.app (𝟙_ T)).app (𝟙_ T)).app (𝟙_ T) ≫ (λ_ (𝟙_ T)).hom ▷ 𝟙_ T ≫ (λ_ (𝟙_ T)).hom
  congr 1
  monoidal

end ActionUnit

section FreeSwap

variable [MonoidalLeftAction.HasInternalHom P T] [RightRigidCategory P]
  (φ : E.tensor ⋙ (Functor.whiskeringRight T P (T ⥤ T)).obj (curriedAction P T) ≅
      curriedTensor T ⋙ Functor.whiskeringLeft T T T ⋙
        (Functor.whiskeringLeft T (T ⥤ T) (T ⥤ T)).obj (curriedTensor T).flip)

attribute [local instance] internalHomModFunctorLeftLinear

/-- EGNO's isomorphism `ρ_V : (V ⊠ 1) ⊗ A ≅ (1 ⊠ V) ⊗ A` of right `A`-modules (Hopf bimodules),
`A = Hom(1, 1)` the canonical algebra: the composite
`(V ⊠ 1) ⊗ A ≅ Hom(1, (V ⊠ 1) ∘ 1) ≅ Hom(1, V) ≅ Hom(1, (1 ⊠ V) ∘ 1) ≅ (1 ⊠ V) ⊗ A`
of the lineator of `Hom(1, -)` (EGNO Lemma 7.9.4, an isomorphism of right `A`-modules over
right-rigid `P`) and the identifications `leftActionUnitIso`, `rightActionUnitIso`, as in
EGNO's proof of Proposition 7.18.5 (a). Here `(V ⊠ 1) ⊗ A` is `(V ⊠ 1) ⊙ₗ Hom(1, 1)`, the free
right module. It depends on the supplied bimodule-action isomorphism `φ`. Proved below: natural
in `V`, the identity at `V = 1`, and, under the associativity clause `hφ` of the bimodule action,
tensorial in the form of diagram (7.57) (`hopfFreeSwapIso_tensor`).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Proposition 7.18.5 (b), formula
(7.55), pdf p. 190; proof of (a), same page.

Catalogue: qt-def-spherical-structure-2. -/
noncomputable def hopfFreeSwapIso (V : T) :
    (E.tensor.obj V).obj (𝟙_ T) ⊙ₗ (internalHomModFunctor P (𝟙_ T)).obj (𝟙_ T) ≅
      (E.tensor.obj (𝟙_ T)).obj V ⊙ₗ (internalHomModFunctor P (𝟙_ T)).obj (𝟙_ T) :=
  Functor.LeftLinear.μₗIso (internalHomModFunctor P (𝟙_ T)) _ _ ≪≫
    (internalHomModFunctor P (𝟙_ T)).mapIso
      (leftActionUnitIso φ V ≪≫ (rightActionUnitIso φ V).symm) ≪≫
    (Functor.LeftLinear.μₗIso (internalHomModFunctor P (𝟙_ T)) _ _).symm

/-- The map underlying `ρ_V`: the lineator `μ` of `Hom(1, -)` at `V ⊠ 1`, then `Hom(1, -)` of
`(V ⊠ 1) ∘ 1 ≅ V ≅ (1 ⊠ V) ∘ 1`, then the inverse lineator `δ` at `1 ⊠ V`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Proposition 7.18.5, proof of (a),
pdf p. 190.

Catalogue: qt-def-spherical-structure-2. -/
theorem hopfFreeSwapIso_hom (V : T) :
    (hopfFreeSwapIso φ V).hom =
      Functor.LaxLeftLinear.μₗ (internalHomModFunctor P (𝟙_ T)) _ _ ≫
        (internalHomModFunctor P (𝟙_ T)).map
          (leftActionUnitIso φ V ≪≫ (rightActionUnitIso φ V).symm).hom ≫
        Functor.OplaxLeftLinear.δₗ (internalHomModFunctor P (𝟙_ T)) _ _ :=
  rfl

/-- `ρ_V` is natural in `V` (EGNO: ⸢a natural isomorphism⸣ (7.55)): for `f : V ⟶ W`,
`((f ⊠ 1) ⊗ id_A) ≫ ρ_W = ρ_V ≫ ((1 ⊠ f) ⊗ id_A)`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Proposition 7.18.5 (b), formula
(7.55), pdf p. 190.

Catalogue: qt-def-spherical-structure-2. -/
theorem hopfFreeSwapIso_naturality {V W : T} (f : V ⟶ W) :
    (E.tensor.map f).app (𝟙_ T) ⊵ₗ (internalHomModFunctor P (𝟙_ T)).obj (𝟙_ T) ≫
        (hopfFreeSwapIso φ W).hom =
      (hopfFreeSwapIso φ V).hom ≫
        (E.tensor.obj (𝟙_ T)).map f ⊵ₗ (internalHomModFunctor P (𝟙_ T)).obj (𝟙_ T) := by
  have h₁ : (E.tensor.map f).app (𝟙_ T) ⊵ₗ 𝟙_ T ≫
      (leftActionUnitIso φ W ≪≫ (rightActionUnitIso φ W).symm).hom =
      (leftActionUnitIso φ V ≪≫ (rightActionUnitIso φ V).symm).hom ≫
        (E.tensor.obj (𝟙_ T)).map f ⊵ₗ 𝟙_ T := by
    have h₂ : f ≫ (rightActionUnitIso φ W).inv =
        (rightActionUnitIso φ V).inv ≫ (E.tensor.obj (𝟙_ T)).map f ⊵ₗ 𝟙_ T := by
      rw [Iso.comp_inv_eq, Category.assoc, rightActionUnitIso_naturality,
        Iso.inv_hom_id_assoc]
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [reassoc_of% (leftActionUnitIso_naturality φ f), h₂]
  rw [hopfFreeSwapIso_hom, hopfFreeSwapIso_hom, Category.assoc,
    Functor.LaxLeftLinear.μₗ_naturality_left_assoc, ← Functor.map_comp_assoc, h₁,
    Functor.map_comp_assoc, Functor.OplaxLeftLinear.δₗ_naturality_left, Category.assoc]

/-- `ρ_1` is the identity of `(1 ⊠ 1) ⊗ A`: this is the unit clause of formula (7.55) in EGNO
(the source's name for these functors is only partly preserved here: "... functors").
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Proposition 7.18.5 (b), formula
(7.55).

Catalogue: qt-def-spherical-structure-2. -/
theorem hopfFreeSwapIso_unit : hopfFreeSwapIso φ (𝟙_ T) = Iso.refl _ := by
  ext
  simp only [hopfFreeSwapIso, leftActionUnitIso_unit, Iso.self_symm_id, Functor.mapIso_refl,
    Iso.refl_hom, Iso.trans_hom, Iso.symm_hom]
  simp

end FreeSwap

section Tensor

/-- The multiplication `(X ⊠ Y) ⊗ (X' ⊠ Y') ≅ (X ⊗ X') ⊠ (Y' ⊗ Y)` of the envelope: the monoidal
structure `E.tensorMonoidal` of `⊠ : T × Tᴹᵒᵖ ⥤ P` at `(X, Y)` and `(X', Y')`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Proposition 7.18.5 (b), diagram
(7.57) (its unlabelled arrows), pdf p. 190.

Catalogue: qt-def-spherical-structure-2. -/
noncomputable def boxMulIso (E : EnvelopingCategory k T P) (X Y X' Y' : T) :
    (E.tensor.obj X).obj Y ⊗ (E.tensor.obj X').obj Y' ≅ (E.tensor.obj (X ⊗ X')).obj (Y' ⊗ Y) :=
  letI := E.tensorMonoidal
  Functor.Monoidal.μIso (Functor.prod (𝟭 T) (unmopFunctor T) ⋙ Functor.uncurry.obj E.tensor)
    (X, MonoidalOpposite.mop Y) (X', MonoidalOpposite.mop Y')

/-- The commutation `(V ⊠ 1) ⊗ (1 ⊠ W) ⟶ (1 ⊠ W) ⊗ (V ⊠ 1)` of (7.57): multiply to
`(V ⊗ 1) ⊠ (W ⊗ 1)`, pass to `(1 ⊗ V) ⊠ (1 ⊗ W)` by unitors, and divide by the multiplication.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Remark 7.18.6, diagram (7.57) (the
arrow `(V ⊠ 1) ⊗ (1 ⊠ W) ⟶ (1 ⊠ W) ⊗ (V ⊠ 1)`), pdf p. 190.

Catalogue: qt-def-spherical-structure-2. -/
noncomputable def boxCommute (E : EnvelopingCategory k T P) (V W : T) :
    (E.tensor.obj V).obj (𝟙_ T) ⊗ (E.tensor.obj (𝟙_ T)).obj W ⟶
      (E.tensor.obj (𝟙_ T)).obj W ⊗ (E.tensor.obj V).obj (𝟙_ T) :=
  (boxMulIso E V (𝟙_ T) (𝟙_ T) W).hom ≫
    (E.tensor.map ((ρ_ V).hom ≫ (λ_ V).inv)).app (W ⊗ 𝟙_ T) ≫
    (E.tensor.obj (𝟙_ T ⊗ V)).map ((ρ_ W).hom ≫ (λ_ W).inv) ≫
    (boxMulIso E (𝟙_ T) W V (𝟙_ T)).inv

variable (φ : E.tensor ⋙ (Functor.whiskeringRight T P (T ⥤ T)).obj (curriedAction P T) ≅
      curriedTensor T ⋙ Functor.whiskeringLeft T T T ⋙
        (Functor.whiskeringLeft T (T ⥤ T) (T ⥤ T)).obj (curriedTensor T).flip)

/-- The component `(X ⊠ Y) ∘ Z ⟶ (X ⊗ Z) ⊗ Y` of the bimodule-action isomorphism `φ`, with its
source and target written as objects of `T`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §7.18, the action
`(X, V) ↦ X ◦ V` of `C ⊠ Cᵒᵖ` on `C`, pdf p. 189.

Catalogue: qt-def-spherical-structure-2. -/
abbrev bimoduleComponent (X Y Z : T) : (E.tensor.obj X).obj Y ⊙ₗ Z ⟶ (X ⊗ Z) ⊗ Y :=
  ((φ.hom.app X).app Y).app Z

/-- Naturality of `φ` in `X`.
A helper of the library's own: the naturality of `φ.hom` in its first variable, read at `Y` and `Z`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §7.18, pdf p. 189.

Catalogue: qt-def-spherical-structure-2. -/
@[reassoc]
theorem bimoduleComponent_natX {X X' : T} (f : X ⟶ X') (Y Z : T) :
    (E.tensor.map f).app Y ⊵ₗ Z ≫ bimoduleComponent φ X' Y Z =
      bimoduleComponent φ X Y Z ≫ (f ▷ Z) ▷ Y := by
  have h := congr_arg (fun t => (t.app Y).app Z) (φ.hom.naturality f)
  dsimp at h
  exact h

/-- Naturality of `φ` in `Y`.
A helper of the library's own: the naturality of `φ.hom.app X` in `Y`, read at `Z`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §7.18, pdf p. 189.

Catalogue: qt-def-spherical-structure-2. -/
@[reassoc]
theorem bimoduleComponent_natY (X : T) {Y Y' : T} (f : Y ⟶ Y') (Z : T) :
    (E.tensor.obj X).map f ⊵ₗ Z ≫ bimoduleComponent φ X Y' Z =
      bimoduleComponent φ X Y Z ≫ (X ⊗ Z) ◁ f := by
  have h := congr_arg (fun t => t.app Z) ((φ.hom.app X).naturality f)
  dsimp at h
  exact h

/-- Naturality of `φ` in `Z`.
A helper of the library's own: the naturality of `(φ.hom.app X).app Y` in `Z`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §7.18, pdf p. 189.

Catalogue: qt-def-spherical-structure-2. -/
@[reassoc]
theorem bimoduleComponent_natZ (X Y : T) {Z Z' : T} (f : Z ⟶ Z') :
    (E.tensor.obj X).obj Y ⊴ₗ f ≫ bimoduleComponent φ X Y Z' =
      bimoduleComponent φ X Y Z ≫ (X ◁ f) ▷ Y := by
  have h := ((φ.hom.app X).app Y).naturality f
  dsimp at h
  exact h

/-- `(V ⊠ 1) ∘ 1 = V` through the component of `φ` and the right unitors.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Proposition 7.18.5, proof of (a),
pdf p. 190.

Catalogue: qt-def-spherical-structure-2. -/
theorem leftActionUnitIso_hom_eq (U : T) :
    (leftActionUnitIso φ U).hom =
      bimoduleComponent φ U (𝟙_ T) (𝟙_ T) ≫ (ρ_ _).hom ≫ (ρ_ U).hom := rfl

/-- `(1 ⊠ V) ∘ 1 = V` through the component of `φ` and the left unitors.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Proposition 7.18.5, proof of (a),
pdf p. 190.

Catalogue: qt-def-spherical-structure-2. -/
theorem rightActionUnitIso_hom_eq (U : T) :
    (rightActionUnitIso φ U).hom =
      bimoduleComponent φ (𝟙_ T) U (𝟙_ T) ≫ (λ_ (𝟙_ T)).hom ▷ U ≫ (λ_ U).hom := rfl

/-- The inverse of `(1 ⊠ V) ∘ 1 = V` followed by the component of `φ` is a unitor.
Not stated in the source; it follows from `rightActionUnitIso_hom_eq` by cancelling the
inverse.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Proposition 7.18.5, proof of (a),
pdf p. 190.

Catalogue: qt-def-spherical-structure-2. -/
@[reassoc]
theorem rightActionUnitIso_inv_bimoduleComponent (U : T) :
    (rightActionUnitIso φ U).inv ≫ bimoduleComponent φ (𝟙_ T) U (𝟙_ T) =
      (λ_ U).inv ≫ (λ_ (𝟙_ T)).inv ▷ U := by
  rw [Iso.inv_comp_eq, rightActionUnitIso_hom_eq]
  simp

/-- `rightActionUnitIso_inv_bimoduleComponent`, acted on by `c`.
Not in the source: that lemma under `c ⊴ₗ -`, by `actionHomRight_comp`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Proposition 7.18.5, proof of (a),
pdf p. 190.

Catalogue: qt-def-spherical-structure-2. -/
@[reassoc]
theorem actionHomRight_rightActionUnitIso_inv_bimoduleComponent (c : P) (U : T) :
    c ⊴ₗ (rightActionUnitIso φ U).inv ≫ c ⊴ₗ bimoduleComponent φ (𝟙_ T) U (𝟙_ T) =
      c ⊴ₗ (λ_ U).inv ≫ c ⊴ₗ (λ_ (𝟙_ T)).inv ▷ U := by
  rw [← actionHomRight_comp, rightActionUnitIso_inv_bimoduleComponent, actionHomRight_comp]

variable {φ} in
/-- The associativity clause of the bimodule action, solved for the multiplication:
`((X ⊠ Y) ⊗ (X' ⊠ Y')) ∘ Z ⟶ ((X ⊗ X') ⊠ (Y' ⊗ Y)) ∘ Z ⟶ ((X ⊗ X') ⊗ Z) ⊗ (Y' ⊗ Y)` equals
`αₗ`, then `φ` inside, then `φ` outside, then associators of `T`.
A helper of the library's own: it is the hypothesis `hφ` with the associators of `T` moved across.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §7.18, pdf p. 189 (`C` as a
`C ⊠ Cᵒᵖ`-module category).

Catalogue: qt-def-spherical-structure-2. -/
@[reassoc]
theorem boxMulIso_hom_bimoduleComponent
    (hφ : ∀ X Y X' Y' V : T,
      (boxMulIso E X Y X' Y').hom ⊵ₗ V ≫ ((φ.hom.app (X ⊗ X')).app (Y' ⊗ Y)).app V ≫
        (α_ ((X ⊗ X') ⊗ V) Y' Y).inv ≫ ((α_ X X' V).hom ▷ Y' ≫ (α_ X (X' ⊗ V) Y').hom) ▷ Y =
      (αₗ ((E.tensor.obj X).obj Y) ((E.tensor.obj X').obj Y') V).hom ≫
        (E.tensor.obj X).obj Y ⊴ₗ ((φ.hom.app X').app Y').app V ≫
        ((φ.hom.app X).app Y).app ((X' ⊗ V) ⊗ Y'))
    (X Y X' Y' Z : T) :
    (boxMulIso E X Y X' Y').hom ⊵ₗ Z ≫ bimoduleComponent φ (X ⊗ X') (Y' ⊗ Y) Z =
      (αₗ ((E.tensor.obj X).obj Y) ((E.tensor.obj X').obj Y') Z).hom ≫
        (E.tensor.obj X).obj Y ⊴ₗ bimoduleComponent φ X' Y' Z ≫
        bimoduleComponent φ X Y ((X' ⊗ Z) ⊗ Y') ≫
        ((α_ X (X' ⊗ Z) Y').inv ≫ (α_ X X' Z).inv ▷ Y') ▷ Y ≫ (α_ ((X ⊗ X') ⊗ Z) Y' Y).hom := by
  have h : (boxMulIso E X Y X' Y').hom ⊵ₗ Z ≫ bimoduleComponent φ (X ⊗ X') (Y' ⊗ Y) Z ≫
        (α_ ((X ⊗ X') ⊗ Z) Y' Y).inv ≫ ((α_ X X' Z).hom ▷ Y' ≫ (α_ X (X' ⊗ Z) Y').hom) ▷ Y =
      (αₗ ((E.tensor.obj X).obj Y) ((E.tensor.obj X').obj Y') Z).hom ≫
        (E.tensor.obj X).obj Y ⊴ₗ bimoduleComponent φ X' Y' Z ≫
        bimoduleComponent φ X Y ((X' ⊗ Z) ⊗ Y') :=
    hφ X Y X' Y' Z
  have hS : ((α_ X (X' ⊗ Z) Y').inv ≫ (α_ X X' Z).inv ▷ Y') ▷ Y ≫
      (α_ ((X ⊗ X') ⊗ Z) Y' Y).hom ≫ (α_ ((X ⊗ X') ⊗ Z) Y' Y).inv ≫
        ((α_ X X' Z).hom ▷ Y' ≫ (α_ X (X' ⊗ Z) Y').hom) ▷ Y = 𝟙 _ := by
    monoidal
  rw [← cancel_mono ((α_ ((X ⊗ X') ⊗ Z) Y' Y).inv ≫
    ((α_ X X' Z).hom ▷ Y' ≫ (α_ X (X' ⊗ Z) Y').hom) ▷ Y)]
  simp only [Category.assoc]
  rw [h, hS, Category.comp_id]

variable {φ} in
/-- The associativity clause of the bimodule action, read from right to left.
A helper of the library's own: it is the hypothesis `hφ`, reversed, in terms of `bimoduleComponent`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §7.18, pdf p. 189.

Catalogue: qt-def-spherical-structure-2. -/
@[reassoc]
theorem actionAssocIso_hom_bimoduleComponent
    (hφ : ∀ X Y X' Y' V : T,
      (boxMulIso E X Y X' Y').hom ⊵ₗ V ≫ ((φ.hom.app (X ⊗ X')).app (Y' ⊗ Y)).app V ≫
        (α_ ((X ⊗ X') ⊗ V) Y' Y).inv ≫ ((α_ X X' V).hom ▷ Y' ≫ (α_ X (X' ⊗ V) Y').hom) ▷ Y =
      (αₗ ((E.tensor.obj X).obj Y) ((E.tensor.obj X').obj Y') V).hom ≫
        (E.tensor.obj X).obj Y ⊴ₗ ((φ.hom.app X').app Y').app V ≫
        ((φ.hom.app X).app Y).app ((X' ⊗ V) ⊗ Y'))
    (X Y X' Y' Z : T) :
    (αₗ ((E.tensor.obj X).obj Y) ((E.tensor.obj X').obj Y') Z).hom ≫
        (E.tensor.obj X).obj Y ⊴ₗ bimoduleComponent φ X' Y' Z ≫
        bimoduleComponent φ X Y ((X' ⊗ Z) ⊗ Y') =
      (boxMulIso E X Y X' Y').hom ⊵ₗ Z ≫ bimoduleComponent φ (X ⊗ X') (Y' ⊗ Y) Z ≫
        (α_ ((X ⊗ X') ⊗ Z) Y' Y).inv ≫ ((α_ X X' Z).hom ▷ Y' ≫ (α_ X (X' ⊗ Z) Y').hom) ▷ Y :=
  (hφ X Y X' Y' Z).symm

variable {φ} in
/-- The equation in `T` behind (7.57): on `((V ⊠ 1) ⊗ (W ⊠ 1)) ∘ 1`, multiplying and then
identifying `((V ⊗ W) ⊠ 1) ∘ 1 = (1 ⊠ (V ⊗ W)) ∘ 1` agrees with identifying `W` inside,
commuting, identifying `V` inside, and multiplying. Both sides reduce, by the associativity
clause `hφ` (four times) and the naturality of `φ`, to `φ` applied twice followed by structure
maps of `T`, which agree by coherence.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Proposition 7.18.5 (b) and
Remark 7.18.6, diagram (7.57), pdf p. 190.

Catalogue: qt-def-spherical-structure-2. -/
theorem hopfFreeSwap_tensor_actionUnit
    (hφ : ∀ X Y X' Y' V : T,
      (boxMulIso E X Y X' Y').hom ⊵ₗ V ≫ ((φ.hom.app (X ⊗ X')).app (Y' ⊗ Y)).app V ≫
        (α_ ((X ⊗ X') ⊗ V) Y' Y).inv ≫ ((α_ X X' V).hom ▷ Y' ≫ (α_ X (X' ⊗ V) Y').hom) ▷ Y =
      (αₗ ((E.tensor.obj X).obj Y) ((E.tensor.obj X').obj Y') V).hom ≫
        (E.tensor.obj X).obj Y ⊴ₗ ((φ.hom.app X').app Y').app V ≫
        ((φ.hom.app X).app Y).app ((X' ⊗ V) ⊗ Y'))
    (V W : T) :
    ((boxMulIso E V (𝟙_ T) W (𝟙_ T)).hom ≫ (E.tensor.obj (V ⊗ W)).map (λ_ (𝟙_ T)).hom) ⊵ₗ 𝟙_ T ≫
        (leftActionUnitIso φ (V ⊗ W) ≪≫ (rightActionUnitIso φ (V ⊗ W)).symm).hom =
      ((αₗ _ _ (𝟙_ T)).hom ≫ (E.tensor.obj V).obj (𝟙_ T) ⊴ₗ
          (leftActionUnitIso φ W ≪≫ (rightActionUnitIso φ W).symm).hom ≫ (αₗ _ _ (𝟙_ T)).inv) ≫
        boxCommute E V W ⊵ₗ 𝟙_ T ≫
        ((αₗ _ _ (𝟙_ T)).hom ≫ (E.tensor.obj (𝟙_ T)).obj W ⊴ₗ
          (leftActionUnitIso φ V ≪≫ (rightActionUnitIso φ V).symm).hom ≫
          (αₗ _ _ (𝟙_ T)).inv) ≫
        ((boxMulIso E (𝟙_ T) W (𝟙_ T) V).hom ≫ (E.tensor.map (λ_ (𝟙_ T)).hom).app (V ⊗ W)) ⊵ₗ
          𝟙_ T := by
  rw [← cancel_mono (rightActionUnitIso φ (V ⊗ W)).hom]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  simp only [actionHomRight_comp, comp_actionHomLeft, boxCommute, Category.assoc,
    leftActionUnitIso_hom_eq, rightActionUnitIso_hom_eq]
  rw [bimoduleComponent_natY_assoc, boxMulIso_hom_bimoduleComponent_assoc hφ]
  conv_rhs =>
    rw [bimoduleComponent_natX_assoc, boxMulIso_hom_bimoduleComponent_assoc hφ,
      Iso.inv_hom_id_assoc, actionHomRight_rightActionUnitIso_inv_bimoduleComponent_assoc,
      bimoduleComponent_natZ_assoc, bimoduleComponent_natZ_assoc, bimoduleComponent_natZ_assoc,
      bimoduleComponent_natZ_assoc, actionAssocIso_hom_bimoduleComponent_assoc hφ,
      inv_hom_actionHomLeft_assoc, bimoduleComponent_natY_assoc, bimoduleComponent_natX_assoc,
      boxMulIso_hom_bimoduleComponent_assoc hφ, Iso.inv_hom_id_assoc,
      actionHomRight_rightActionUnitIso_inv_bimoduleComponent_assoc,
      bimoduleComponent_natZ_assoc, bimoduleComponent_natZ_assoc, bimoduleComponent_natZ_assoc,
      bimoduleComponent_natZ_assoc]
  congr 1
  congr 1
  congr 1
  monoidal

section Free

variable [MonoidalLeftAction.HasInternalHom P T] [RightRigidCategory P]

attribute [local instance] internalHomModFunctorLeftLinear

variable {φ} in
/-- EGNO (7.57), the tensoriality of `ρ` (Proposition 7.18.5 (b), Remark 7.18.6): the two ways
from `(V ⊠ 1) ⊗ (W ⊠ 1) ⊗ A` to `(1 ⊠ (V ⊗ W)) ⊗ A` agree: multiply to `((V ⊗ W) ⊠ 1) ⊗ A` and
apply `ρ_{V ⊗ W}`; or apply `ρ_W`, commute `(V ⊠ 1) ⊗ (1 ⊠ W) ⟶ (1 ⊠ W) ⊗ (V ⊠ 1)`
(`boxCommute`), apply `ρ_V`, and multiply to `(1 ⊠ (V ⊗ W)) ⊗ A`. The arrows EGNO leave
unlabelled are read as the multiplication of `E.tensorMonoidal` and unitors. `hφ` is the
associativity clause of the action by tensoring on the two sides for the supplied `φ`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Proposition 7.18.5 (b) and
Remark 7.18.6, diagram (7.57), pdf p. 190.

Catalogue: qt-def-spherical-structure-2. -/
theorem hopfFreeSwapIso_tensor
    (hφ : ∀ X Y X' Y' V : T,
      (boxMulIso E X Y X' Y').hom ⊵ₗ V ≫ ((φ.hom.app (X ⊗ X')).app (Y' ⊗ Y)).app V ≫
        (α_ ((X ⊗ X') ⊗ V) Y' Y).inv ≫ ((α_ X X' V).hom ▷ Y' ≫ (α_ X (X' ⊗ V) Y').hom) ▷ Y =
      (αₗ ((E.tensor.obj X).obj Y) ((E.tensor.obj X').obj Y') V).hom ≫
        (E.tensor.obj X).obj Y ⊴ₗ ((φ.hom.app X').app Y').app V ≫
        ((φ.hom.app X).app Y).app ((X' ⊗ V) ⊗ Y'))
    (V W : T) :
    (αₗ ((E.tensor.obj V).obj (𝟙_ T)) ((E.tensor.obj W).obj (𝟙_ T))
          ((internalHomModFunctor P (𝟙_ T)).obj (𝟙_ T))).inv ≫
        ((boxMulIso E V (𝟙_ T) W (𝟙_ T)).hom ≫ (E.tensor.obj (V ⊗ W)).map (λ_ (𝟙_ T)).hom) ⊵ₗ
          (internalHomModFunctor P (𝟙_ T)).obj (𝟙_ T) ≫
        (hopfFreeSwapIso φ (V ⊗ W)).hom =
      (E.tensor.obj V).obj (𝟙_ T) ⊴ₗ (hopfFreeSwapIso φ W).hom ≫
        (αₗ ((E.tensor.obj V).obj (𝟙_ T)) ((E.tensor.obj (𝟙_ T)).obj W)
          ((internalHomModFunctor P (𝟙_ T)).obj (𝟙_ T))).inv ≫
        boxCommute E V W ⊵ₗ (internalHomModFunctor P (𝟙_ T)).obj (𝟙_ T) ≫
        (αₗ ((E.tensor.obj (𝟙_ T)).obj W) ((E.tensor.obj V).obj (𝟙_ T))
          ((internalHomModFunctor P (𝟙_ T)).obj (𝟙_ T))).hom ≫
        (E.tensor.obj (𝟙_ T)).obj W ⊴ₗ (hopfFreeSwapIso φ V).hom ≫
        (αₗ ((E.tensor.obj (𝟙_ T)).obj W) ((E.tensor.obj (𝟙_ T)).obj V)
          ((internalHomModFunctor P (𝟙_ T)).obj (𝟙_ T))).inv ≫
        ((boxMulIso E (𝟙_ T) W (𝟙_ T) V).hom ≫ (E.tensor.map (λ_ (𝟙_ T)).hom).app (V ⊗ W)) ⊵ₗ
          (internalHomModFunctor P (𝟙_ T)).obj (𝟙_ T) := by
  have hρ : ∀ U : T, (hopfFreeSwapIso φ U).hom =
      Functor.LeftLinear.lineatorTransport (internalHomModFunctor P (𝟙_ T)) (𝟙_ T) _ _
        (leftActionUnitIso φ U ≪≫ (rightActionUnitIso φ U).symm).hom := fun U => rfl
  simp only [hρ, Functor.LeftLinear.actionHomRight_lineatorTransport,
    Functor.LeftLinear.actionHomLeft_comp_lineatorTransport, Category.assoc,
    Iso.hom_inv_id_assoc, Functor.LeftLinear.lineatorTransport_comp_actionHomLeft,
    Functor.LeftLinear.lineatorTransport_comp, Iso.cancel_iso_inv_left]
  congr 1
  simpa only [Category.assoc] using hopfFreeSwap_tensor_actionUnit hφ V W

end Free

end Tensor

end EnvelopingCategory

end CategoryTheory
